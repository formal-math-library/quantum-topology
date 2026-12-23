import Canon.Lemmas.LanglandsTheory.DetRatio.PushedSquare
import Canon.Lemmas.LanglandsTheory.DetRatio.RunReadingBijective
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareId

/-!
# Readings for the pulled back ideal of a run

The sections at a node below a run modulo the stage for the image of the ideal above are read in
the classes of the square with the pulled back ideal.  Maps of sections over a map of the discs
follow the maps of sides into that square, and reduction to the stage for the ideal of the graphs
follows the identities to the square of the run.

## Main definitions

* `LanglandsTheory.pushedReading`, `LanglandsTheory.pushedReadingFst`

## Main results

* `LanglandsTheory.isClassReading_pushedReading`, `LanglandsTheory.isClassReading_pushedReadingFst`
* `LanglandsTheory.discSections_sideOfWithIdeal`, `LanglandsTheory.pushedReading_top`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.DetCohomology
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Identity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  {c : DiscSquare H (X ⊗ testScheme R)} {I : (X ⊗ testScheme R).left.IdealSheafData}
  (hI : IsDiscAlong c.j I) (hs : I.support.compl = c.I.support.compl) (hle : I ≤ c.I)

/-- Sections on the disc are kept by the identities. -/
theorem discSections_sideOfWithIdeal (F : c.Side)
    (x : Γ(F.Q.associatedBundle (adjointComodule k H),
      (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1)) :
    discSections (sideOfWithIdeal hI hs hle F) x = x :=
  (comparisonHom_eq_res (adjointComodule k H) rfl _ rfl
    (discBase_le (ofWithIdeal hI hs hle) le_top) le_rfl x).trans (Scheme.Modules.res_self _)

omit [Algebra.FiniteType k H] in
/-- A map of values corresponds to itself along the identities. -/
theorem carries_sideOfWithIdeal {L : StackLine (bunStack X (hopfGroup k H))} {F G : c.Side}
    (a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)) :
    L.Carries (sideMap (sideOfWithIdeal hI hs hle F)) (sideMap (sideOfWithIdeal hI hs hle G))
      a a := fun x => by
  rw [show sideMap (sideOfWithIdeal hI hs hle F) = 𝟙 (sideObj F) from BunPoint.Hom.ext rfl rfl,
    show sideMap (sideOfWithIdeal hI hs hle G) = 𝟙 (sideObj G) from BunPoint.Hom.ext rfl rfl,
    L.map_id, L.map_id]

end Identity

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {B B' : ColourChain.{u, w} X (hopfGroup k H)}
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {L' : Set (FactorisationOperation.Label B'.chain.operation)}
  (d : runDisc B.chain L ⟶ runDisc B'.chain L')
  (hcov : ∀ p ∈ (runDisc B.chain L).points, testHom d.map ≫ p ∈ (runDisc B'.chain L').points)
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B) (f' : CrossChain A' B')
  (n₀ : ChainNode B.chain.operation) {n n' n₀' : ChainNode B'.chain.operation}
  (hL' : L'.Nonempty) (h : ChainNode.AgreesOff n n₀' L') (h' : ChainNode.AgreesOff n' n₀' L')

/-- The class of a section for the pulled back ideal over the whole base. -/
def pushedClass (e : ℕ) (t : B'.chain.SectionsOn L' n') :
    ClassModule (pushedSquare d hcov f' n₀') (pushedSide d hcov f' hL' h)
      (pushedSide d hcov f' hL' h') (adjointComodule k H) e (runBase B') :=
  classMk (pushedSquare d hcov f' n₀') (pushedSide d hcov f' hL' h) (pushedSide d hcov f' hL' h')
    (adjointComodule k H) e (runBase B') (runBaseSection f' hL' h' t)

include f n₀ in
/-- It vanishes on the stage alone. -/
theorem pushedClass_eq_zero (hn : ChainNode.AgreesOff n n' L') (e : ℕ)
    (t : B'.chain.SectionsOn L' n') :
    pushedClass d hcov f' hL' h h' e t = 0 ↔
      t ∈ (powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
        (B'.chain.agreeing hn) e).map (LinearMap.snd _ _ _) := by
  refine Iff.trans ?_ (runGlobal_mem_pushed_image_iff d hcov f f' n₀ (hL' := hL') h h' hn e t)
  exact classMk_eq_zero

/-- The class of a multiple is the multiple of the class. -/
theorem pushedClass_smul (e : ℕ) (a : B'.chain.algebra) (t : B'.chain.SectionsOn L' n') :
    pushedClass d hcov f' hL' h h' e (a • t) =
      runParamHom B' a • pushedClass d hcov f' hL' h h' e t := by
  refine Eq.trans ?_ (smul_classMk (c := pushedSquare d hcov f' n₀')
    (F := pushedSide d hcov f' hL' h)
    (G := pushedSide d hcov f' hL' h') (M := e) (adjointComodule k H) (W := runBase B')
    (runParamHom B' a) (runBaseSection f' hL' h' t)).symm
  refine congrArg (classMk (pushedSquare d hcov f' n₀') (pushedSide d hcov f' hL' h)
    (pushedSide d hcov f' hL' h') (adjointComodule k H) e (runBase B')) ?_
  exact (runGlobal_smul f' (hL := hL') h' ((runDisc B'.chain L').baseHom a) t).trans
    (congrArg (fun r : Γ((runDiscSquare f' L' n₀').D.left,
        (⊤ : (runDiscSquare f' L' n₀').D.left.Opens)) => r • runGlobal f' hL' h' t)
      (discBaseHom_runParamHom f' L' n₀' a).symm)

set_option maxHeartbeats 400000 in -- terms of the two-chart complex
/-- The class of a sum. -/
theorem pushedClass_add (e : ℕ) (s t : B'.chain.SectionsOn L' n') :
    pushedClass d hcov f' hL' h h' e (s + t) =
      pushedClass d hcov f' hL' h h' e s + pushedClass d hcov f' hL' h h' e t :=
  (classMk (pushedSquare d hcov f' n₀') (pushedSide d hcov f' hL' h) (pushedSide d hcov f' hL' h')
    (adjointComodule k H) e (runBase B')).map_add (runBaseSection f' hL' h' s)
    (runBaseSection f' hL' h' t)

/-- The class, semilinearly over the algebra. -/
def pushedClassLinear (e : ℕ) : B'.chain.SectionsOn L' n' →ₛₗ[runParamHom B']
    ClassModule (pushedSquare d hcov f' n₀') (pushedSide d hcov f' hL' h)
      (pushedSide d hcov f' hL' h') (adjointComodule k H) e (runBase B') where
  toFun := pushedClass d hcov f' hL' h h' e
  map_add' := pushedClass_add d hcov f' hL' h h' e
  map_smul' := pushedClass_smul d hcov f' hL' h h' e

/-- The class over an open of the base, semilinearly. -/
def pushedClassOn (e : ℕ) (W : (testScheme B'.chain.algebra).left.affineOpens) :
    B'.chain.SectionsOn L' n' →ₛₗ[openParam B'.chain.algebra W]
      ClassModule (pushedSquare d hcov f' n₀') (pushedSide d hcov f' hL' h)
        (pushedSide d hcov f' hL' h') (adjointComodule k H) e W where
  toFun t := classRes (pushedSide d hcov f' hL' h) (pushedSide d hcov f' hL' h') e (W := runBase B')
    (W' := W) (le_top : W.1 ≤ ⊤) (pushedClassLinear d hcov f' hL' h h' e t)
  map_add' s t := by rw [map_add, map_add]
  map_smul' a t := by
    rw [LinearMap.map_smulₛₗ, classRes_smul]
    rfl

variable (hn : ChainNode.AgreesOff n n' L')

include f n₀ in
/-- The sections at a node modulo the second members of the stage for the image of the ideal
above, read over an open. -/
def pushedReading (e : ℕ) (W : (testScheme B'.chain.algebra).left.affineOpens) :
    (B'.chain.SectionsOn L' n' ⧸ (powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
      (B'.chain.agreeing hn) e).map (LinearMap.snd _ _ _)) →ₛₗ[openParam B'.chain.algebra W]
      ClassModule (pushedSquare d hcov f' n₀') (pushedSide d hcov f' hL' h)
        (pushedSide d hcov f' hL' h') (adjointComodule k H) e W :=
  quotientReading _ (pushedClassOn d hcov f' hL' h h' e W) fun z hz => by
    show classRes (pushedSide d hcov f' hL' h) (pushedSide d hcov f' hL' h') e (W := runBase B')
      (W' := W) le_top (pushedClass d hcov f' hL' h h' e z) = 0
    rw [(pushedClass_eq_zero d hcov f f' n₀ hL' h h' hn e z).2 hz, map_zero]

include f n₀ in
/-- The sections at the first node modulo the first members, read over an open. -/
def pushedReadingFst (e : ℕ) (W : (testScheme B'.chain.algebra).left.affineOpens) :
    (B'.chain.SectionsOn L' n ⧸ (powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
      (B'.chain.agreeing hn) e).map (LinearMap.fst _ _ _)) →ₛₗ[openParam B'.chain.algebra W]
      ClassModule (pushedSquare d hcov f' n₀') (pushedSide d hcov f' hL' h)
        (pushedSide d hcov f' hL' h) (adjointComodule k H) e W :=
  quotientReading _ (pushedClassOn d hcov f' hL' h h e W) fun z hz => by
    show classRes (pushedSide d hcov f' hL' h) (pushedSide d hcov f' hL' h) e (W := runBase B')
      (W' := W) le_top (pushedClass d hcov f' hL' h h e z) = 0
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hz
    exact (congrArg _ ((pushedClass_eq_zero d hcov f f' n₀ hL' h h (agreesOff_refl n L') e p.1).2
      ⟨(p.1, p.1), ⟨rfl, hp.2⟩, rfl⟩)).trans (map_zero _)

include f n₀ in
/-- The quotient at the second node is read in classes. -/
theorem isClassReading_pushedReading (e : ℕ) :
    IsClassReading (pushedReading d hcov f f' n₀ hL' h h' hn e) where
  bijective := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      exact (Submodule.Quotient.mk_eq_zero _).2 ((pushedClass_eq_zero d hcov f f' n₀ hL' h h' hn
        e z).1 ((classRes_self (E := pushedSide d hcov f' hL' h) (W := runBase B') le_top
          (pushedClass d hcov f' hL' h h' e z)).symm.trans ht))
    · obtain ⟨x, rfl⟩ := classMk_surjective y
      obtain ⟨z, rfl⟩ := surjective_runGlobal f' (hL := hL') h' x
      exact ⟨Submodule.Quotient.mk z, classRes_self (E := pushedSide d hcov f' hL' h)
        (W := runBase B') le_top (pushedClass d hcov f' hL' h h' e z)⟩
  classRes_apply {W W'} hW t := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    exact classRes_classRes (W := runBase B') (W' := W) (W'' := W') le_top hW
      (pushedClass d hcov f' hL' h h' e z)

include f n₀ in
/-- The quotient at the first node is read in classes when all multiples have partners. -/
theorem isClassReading_pushedReadingFst [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (e : ℕ)
    (hfst : (powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
        (B'.chain.agreeing hn) e).map (LinearMap.fst _ _ _) =
      (B.chain.graphsSumIdeal L).map (functionsRingHom d) ^ e • ⊤) :
    IsClassReading (pushedReadingFst d hcov f f' n₀ hL' h hn e) where
  bijective := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      refine (Submodule.Quotient.mk_eq_zero _).2 (hfst.ge ?_)
      obtain ⟨p, hp, hpz⟩ := Submodule.mem_map.1 ((pushedClass_eq_zero d hcov f f' n₀ hL' h h
        (agreesOff_refl n L') e z).1 ((classRes_self (E := pushedSide d hcov f' hL' h)
          (W := runBase B') le_top (pushedClass d hcov f' hL' h h e z)).symm.trans ht))
      have hd : ((p.1 - z, 0) : B'.chain.SectionsOn L' n × B'.chain.SectionsOn L' n) ∈
          B'.chain.agreeing (agreesOff_refl n L') := by
        have e₁ := Submodule.sub_mem _ hp.1
          (show (z, z) ∈ B'.chain.agreeing (agreesOff_refl n L') from rfl)
        rwa [show p - (z, z) = (p.1 - z, 0) from
          Prod.ext rfl (sub_eq_zero.2 hpz)] at e₁
      have hpz' : p.1 = z := sub_eq_zero.1 (congrArg Prod.fst
        ((eq_zero_of_mem_agreeing hH B'.chain (agreesOff_refl n L')).2 _ hd rfl))
      exact hpz' ▸ hp.2
    · obtain ⟨x, rfl⟩ := classMk_surjective y
      obtain ⟨z, rfl⟩ := surjective_runGlobal f' (hL := hL') h x
      exact ⟨Submodule.Quotient.mk z, classRes_self (E := pushedSide d hcov f' hL' h)
        (W := runBase B') le_top (pushedClass d hcov f' hL' h h e z)⟩
  classRes_apply {W W'} hW t := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    exact classRes_classRes (W := runBase B') (W' := W) (W'' := W') le_top hW
      (pushedClass d hcov f' hL' h h e z)

include f n₀ in
/-- The reading at the top open of a class at the second node is the class of a section. -/
theorem pushedReading_top (e : ℕ) (z : B'.chain.SectionsOn L' n') :
    pushedReading d hcov f f' n₀ hL' h h' hn e (runBase B') (Submodule.Quotient.mk z) =
      pushedClass d hcov f' hL' h h' e z :=
  classRes_self (E := pushedSide d hcov f' hL' h) (W := runBase B') le_top
    (pushedClassLinear d hcov f' hL' h h' e z)

include f n₀ in
/-- The reading at the top open of a class at the first node is the class of a section. -/
theorem pushedReadingFst_top (e : ℕ) (z : B'.chain.SectionsOn L' n) :
    pushedReadingFst d hcov f f' n₀ hL' h hn e (runBase B') (Submodule.Quotient.mk z) =
      pushedClass d hcov f' hL' h h e z :=
  classRes_self (E := pushedSide d hcov f' hL' h) (W := runBase B') le_top
    (pushedClassLinear d hcov f' hL' h h e z)

end LanglandsTheory

end
