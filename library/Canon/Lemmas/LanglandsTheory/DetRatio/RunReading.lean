import Canon.Lemmas.LanglandsTheory.DetRatio.RatioCarries
import Canon.Lemmas.LanglandsTheory.DetRatio.RunShrink

/-!
# The quotients by stages of a run read in the classes

The quotient of the sections at a node by the second members of the stage at an exponent is read
in the classes of the lattice over every open of the base.  So maps at the stages of two exponents
that are the ratios of one map of the values of a line are carried in the relative determinant.

## Main definitions

* `LanglandsTheory.quotientReading`, `LanglandsTheory.classResLinear`, `LanglandsTheory.runReading`

## Main results

* `LanglandsTheory.carries_of_isSquareRatio`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module exteriorPower

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Quotient

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A] [Algebra R A] {σ : R →+* S}
  {N V : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] [AddCommGroup V]
  [Module S V]

/-- A semilinear map vanishing on a submodule over a larger ring, on the quotient. -/
def quotientReading (K : Submodule A N) (g : N →ₛₗ[σ] V) (hK : ∀ z ∈ K, g z = 0) :
    (N ⧸ K) →ₛₗ[σ] V where
  toFun := QuotientAddGroup.lift K.toAddSubgroup g.toAddMonoidHom hK
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective K x
    exact g.map_smulₛₗ r z

/-- It is the map on representatives. -/
theorem quotientReading_mk (K : Submodule A N) (g : N →ₛₗ[σ] V) (hK : ∀ z ∈ K, g z = 0) (z : N) :
    quotientReading K g hK (Submodule.Quotient.mk z) = g z :=
  rfl

/-- A class killed by the map to a smaller quotient comes from the larger submodule. -/
theorem mem_of_mk_mem_ker_factor {K K' : Submodule A N}
    (h : K ≤ K') {z : N}
    (hz : Submodule.Quotient.mk z ∈ LinearMap.ker ((Submodule.factor h).restrictScalars R)) :
    z ∈ K' :=
  (Submodule.Quotient.mk_eq_zero K').1 hz

end Quotient

section Stages

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ : Type u} [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J : Ideal A} {Γ K₁ K₂ : Submodule A (N₀ × N₁)}

/-- The pairs between two stages identify the two kernels, and maps carried along these kernels
are carried between the stages. -/
theorem exists_kerEquiv_carries {r m : ℕ} (h₁ : IsStage R J Γ K₁ r)
    (h₂ : IsStage R J Γ K₂ (r + m)) (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0) (hle : K₂ ≤ K₁) :
    ∃ ε : LinearMap.ker ((Submodule.factor
        (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hle)).restrictScalars R) ≃ₗ[R]
      LinearMap.ker ((Submodule.factor
        (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) hle)).restrictScalars R),
      (∀ p ∈ K₁, ∀ a : LinearMap.ker ((Submodule.factor
          (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hle)).restrictScalars R),
        (a : N₀ ⧸ K₂.map (LinearMap.fst A N₀ N₁)) = Submodule.Quotient.mk p.1 →
          (ε a : N₁ ⧸ K₂.map (LinearMap.snd A N₀ N₁)) = Submodule.Quotient.mk p.2) ∧
      ∀ φ ψ, CarriesWedge ((Submodule.factor
          (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hle)).restrictScalars R)
          ((Submodule.factor
            (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) hle)).restrictScalars R) ε φ ψ →
        Carries (⟨(K₁, r), h₁⟩ : Stage R J Γ) ⟨(K₂, r + m), h₂⟩ φ ψ := by
  obtain ⟨ε, hε⟩ := exists_kerEquiv hΓ₀ hΓ₁ (s := (⟨(K₁, r), h₁⟩ : Stage R J Γ))
    (t := ⟨(K₂, r + m), h₂⟩) hle
  exact ⟨ε, hε, fun φ ψ hc =>
    (carries_iff_carriesWedge (s := (⟨(K₁, r), h₁⟩ : Stage R J Γ)) h₂ hle ε hε φ ψ).2 hc⟩

end Stages

section Restriction

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)} (E F : c.Side) (M : ℕ)

/-- Restriction of classes is semilinear over the restriction of functions. -/
theorem classRes_smul {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1)
    (r : Γ((testScheme R).left, W.1)) (t : ClassModule c E F (adjointComodule k H) M W) :
    classRes E F M h (r • t) =
      (testScheme R).left.presheaf.map (homOfLE h).op r • classRes E F M h t := by
  obtain ⟨x, rfl⟩ := classMk_surjective t
  rw [smul_classMk, classRes_classMk, classRes_classMk, smul_classMk, Scheme.Modules.res_smul]
  congr 2
  simp only [discBaseHom, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.map_appLE]

/-- Restriction of classes, semilinearly. -/
def classResLinear {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1) :
    ClassModule c E F (adjointComodule k H) M W →ₛₗ[((testScheme R).left.presheaf.map
      (homOfLE h).op).hom] ClassModule c E F (adjointComodule k H) M W' where
  toFun := classRes E F M h
  map_add' := map_add _
  map_smul' := classRes_smul E F M h

end Restriction

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {n n' n₀ : ChainNode B.chain.operation} (hL : L.Nonempty)
  (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀ L) {e e₂ : ℕ}

/-- The class of a section over an open of the base, semilinearly over the algebra. -/
def runClassOn (e : ℕ) (W : (testScheme B.chain.algebra).left.affineOpens) :
    B.chain.SectionsOn L n' →ₛₗ[openParam B.chain.algebra W]
      ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e
        W where
  toFun t := classRes (runSide f hL h) (runSide f hL h') e (W := runBase B) (W' := W)
    (le_top : W.1 ≤ ⊤) (runClassLinear f hL h h' e t)
  map_add' s t := by rw [map_add, map_add]
  map_smul' a t := by
    rw [LinearMap.map_smulₛₗ, classRes_smul]
    rfl

/-- The sections at a node modulo the second members of a stage, read over an open. -/
def runReading (hn : ChainNode.AgreesOff n n' L) (e : ℕ)
    (W : (testScheme B.chain.algebra).left.affineOpens) :
    (B.chain.SectionsOn L n' ⧸ (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e).map
      (LinearMap.snd _ _ _)) →ₛₗ[openParam B.chain.algebra W]
      ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e
        W :=
  quotientReading _ (runClassOn f hL h h' e W) fun z hz => by
    show classRes (runSide f hL h) (runSide f hL h') e (W := runBase B) (W' := W) le_top
      (runClassLinear f hL h h' e z) = 0
    rw [runClassLinear_apply, (runClass_eq_zero f (hL := hL) h h' hn e z).2 hz, map_zero]

/-- The sections at the first node modulo the first members of a stage, read over an open. -/
def runReadingFst (hn : ChainNode.AgreesOff n n' L) (e : ℕ)
    (W : (testScheme B.chain.algebra).left.affineOpens) :
    (B.chain.SectionsOn L n ⧸ (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e).map
      (LinearMap.fst _ _ _)) →ₛₗ[openParam B.chain.algebra W]
      ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h) (adjointComodule k H) e
        W :=
  quotientReading _ (runClassOn f hL h h e W) fun z hz => by
    show classRes (runSide f hL h) (runSide f hL h) e (W := runBase B) (W' := W) le_top
      (runClassLinear f hL h h e z) = 0
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hz
    have h0 := (runClass_eq_zero f (hL := hL) h h (agreesOff_refl n L) e p.1).2
      ⟨(p.1, p.1), ⟨rfl, hp.2⟩, rfl⟩
    rw [runClassLinear_apply]
    exact (congrArg _ h0).trans (map_zero _)

/-- Two sections that agree off the labels are read, over every open, in partners. -/
theorem exists_partners_runReading (hn : ChainNode.AgreesOff n n' L) (e : ℕ)
    {p : B.chain.SectionsOn L n × B.chain.SectionsOn L n'} (hp : p ∈ B.chain.agreeing hn)
    (W : (testScheme B.chain.algebra).left.affineOpens) :
    ∃ s t, (s, t) ∈ partners (runSide f hL h).d (runSide f hL h').d (adjointComodule k H)
        (discBase (runDiscSquare f L n₀) W).1 ∧
      runReadingFst f hL h hn e W (Submodule.Quotient.mk p.1) =
        classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h) (adjointComodule k H) e W
          s ∧
      runReading f hL h h' hn e W (Submodule.Quotient.mk p.2) =
        classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e W
          t := by
  have hpart : (runBaseSection f hL h p.1, runBaseSection f hL h' p.2) ∈
      partners (runSide f hL h).d (runSide f hL h').d (adjointComodule k H)
        (discBase (runDiscSquare f L n₀) (runBase B)).1 :=
    (runGlobal_mem_partners_iff f (hL := hL) h h' hn p.1 p.2).2 hp
  refine ⟨_, _, partners_res (adjointComodule k H)
    (discBase_mono (c := runDiscSquare f L n₀) (W := runBase B) (W' := W) le_top) hpart, ?_, ?_⟩
  · show classRes (runSide f hL h) (runSide f hL h) e (W := runBase B) (W' := W) le_top
      (runClassLinear f hL h h e p.1) = _
    rw [runClassLinear_apply]
    exact classRes_classMk _ _ _ _ _
  · show classRes (runSide f hL h) (runSide f hL h') e (W := runBase B) (W' := W) le_top
      (runClassLinear f hL h h' e p.2) = _
    rw [runClassLinear_apply]
    exact classRes_classMk _ _ _ _ _

/-- The readings at two exponents commute with the maps to the classes at the smaller one. -/
theorem runReading_factor (hn : ChainNode.AgreesOff n n' L) (he : e ≤ e₂)
    (W : (testScheme B.chain.algebra).left.affineOpens) (t) :
    runReading f hL h h' hn e W (((Submodule.factor (Submodule.map_mono
        (f := LinearMap.snd _ (B.chain.SectionsOn L n) (B.chain.SectionsOn L n'))
        (powerStage_anti he hn))).restrictScalars B.chain.algebra) t) =
      classFactor (runSide f hL h) (runSide f hL h') (adjointComodule k H) W he
        (runReading f hL h h' hn e₂ W t) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rfl

/-- The readings at two exponents on the first node commute with the maps to the classes. -/
theorem runReadingFst_factor (hn : ChainNode.AgreesOff n n' L) (he : e ≤ e₂)
    (W : (testScheme B.chain.algebra).left.affineOpens) (t) :
    runReadingFst f hL h hn e W (((Submodule.factor (Submodule.map_mono
        (f := LinearMap.fst _ (B.chain.SectionsOn L n) (B.chain.SectionsOn L n'))
        (powerStage_anti he hn))).restrictScalars B.chain.algebra) t) =
      classFactor (runSide f hL h) (runSide f hL h) (adjointComodule k H) W he
        (runReadingFst f hL h hn e₂ W t) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rfl

/-- Classes identified by agreeing pairs are read, over every open, in partners. -/
theorem exists_partners_kerEquiv (hn : ChainNode.AgreesOff n n' L) (he : e ≤ e₂)
    {ε : LinearMap.ker ((Submodule.factor (Submodule.map_mono
          (f := LinearMap.fst _ (B.chain.SectionsOn L n) (B.chain.SectionsOn L n'))
          (powerStage_anti he hn))).restrictScalars B.chain.algebra) ≃ₗ[B.chain.algebra]
      LinearMap.ker ((Submodule.factor (Submodule.map_mono
          (f := LinearMap.snd _ (B.chain.SectionsOn L n) (B.chain.SectionsOn L n'))
          (powerStage_anti he hn))).restrictScalars B.chain.algebra)}
    (hε : ∀ p ∈ powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e,
      ∀ x : LinearMap.ker ((Submodule.factor (Submodule.map_mono
          (f := LinearMap.fst _ (B.chain.SectionsOn L n) (B.chain.SectionsOn L n'))
          (powerStage_anti he hn))).restrictScalars B.chain.algebra),
        x.1 = Submodule.Quotient.mk p.1 → (ε x).1 = Submodule.Quotient.mk p.2)
    (x) (W : (testScheme B.chain.algebra).left.affineOpens) :
    ∃ s t, (s, t) ∈ partners (runSide f hL h).d (runSide f hL h').d (adjointComodule k H)
        (discBase (runDiscSquare f L n₀) W).1 ∧
      runReadingFst f hL h hn e₂ W x.1 =
        classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h) (adjointComodule k H) e₂ W
          s ∧
      runReading f hL h h' hn e₂ W (ε x).1 =
        classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e₂ W
          t := by
  refine (Submodule.Quotient.mk_surjective _ x.1).elim fun z hz => ?_
  have hx : Submodule.Quotient.mk z ∈ LinearMap.ker ((Submodule.factor (Submodule.map_mono
      (f := LinearMap.fst _ (B.chain.SectionsOn L n) (B.chain.SectionsOn L n'))
      (powerStage_anti he hn))).restrictScalars B.chain.algebra) := hz.symm ▸ x.2
  refine (Submodule.mem_map.1 (mem_of_mk_mem_ker_factor _ hx)).elim fun p hpp => ?_
  have hp := hpp.1
  have hpz : p.1 = z := hpp.2
  refine (exists_partners_runReading f hL h h' hn e₂ hp.1 W).elim fun u hu' => hu'.elim
    fun v huv' => ?_
  have hu := huv'.2.1
  have hv := huv'.2.2
  refine ⟨u, v, huv'.1, ?_, ?_⟩
  · rw [← hz, ← hpz]
    exact hu
  · rw [hε p hp x (hz.symm.trans (by rw [hpz]))]
    exact hv

variable {Lb : StackLine (bunStack X (hopfGroup k H))}
  {U₀ U₁ : X.left.affineOpens}

/-- **Ratios of one map of values at the stages of two exponents are carried.** -/
theorem carries_of_isSquareRatio (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval Lb U₀ U₁)
    (hn : ChainNode.AgreesOff n n' L) (hΓ₀ : ∀ p ∈ B.chain.agreeing hn, p.1 = 0 → p = 0)
    (hΓ₁ : ∀ p ∈ B.chain.agreeing hn, p.2 = 0 → p = 0) (he : e ≤ e₂) {e' e₂' : ℕ}
    (hl : (runSide f hL h).IsLattice (runSide f hL h') (adjointComodule k H) e e')
    (hl₂ : (runSide f hL h).IsLattice (runSide f hL h') (adjointComodule k H) e₂ e₂') {r m : ℕ}
    (hs : IsStage B.chain.algebra (B.chain.graphsSumIdeal L) (B.chain.agreeing hn)
      (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e) r)
    (ht : IsStage B.chain.algebra (B.chain.graphsSumIdeal L) (B.chain.agreeing hn)
      (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e₂) (r + m))
    {ι : Type*} (Wi : ι → (testScheme B.chain.algebra).left.affineOpens)
    (hbc : ∀ i, (openParam B.chain.algebra (Wi i)).IsBaseChangeMap
      (runReading f hL h h' hn e₂ (Wi i)).toAddMonoidHom)
    (hsep : ∀ a, (∀ i, openParam B.chain.algebra (Wi i) a = 0) → a = 0)
    (hloc : ∀ i, Nonempty (
      Basis (Fin m) Γ((testScheme B.chain.algebra).left, (Wi i).1)
          (LinearMap.ker (classFactor (runSide f hL h) (runSide f hL h) (adjointComodule k H)
            (Wi i) he)) ×
        Basis (Fin r) Γ((testScheme B.chain.algebra).left, (Wi i).1)
          (ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h)
            (adjointComodule k H) e (Wi i)) ×
        Basis (Fin r) Γ((testScheme B.chain.algebra).left, (Wi i).1)
          (ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h')
            (adjointComodule k H) e (Wi i)) ×
        Basis (Fin (r + m)) Γ((testScheme B.chain.algebra).left, (Wi i).1)
          (ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h)
            (adjointComodule k H) e₂ (Wi i)) ×
        Basis (Fin (r + m)) Γ((testScheme B.chain.algebra).left, (Wi i).1)
          (ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h')
            (adjointComodule k H) e₂ (Wi i)) ×
        _root_.DetCohomology.Res (latticeDiff (runDiscSquare f L n₀) (runSide f hL h)
          (adjointComodule k H) e (Wi i) U₀ U₁) ×
        _root_.DetCohomology.Res (latticeDiff (runDiscSquare f L n₀) (runSide f hL h)
          (adjointComodule k H) e₂ (Wi i) U₀ U₁) ×
        _root_.DetCohomology.Res (pairDiff (bundle (runSide f hL h) (adjointComodule k H))
          (Wi i).1 U₀.1 U₁.1) ×
        _root_.DetCohomology.Res (pairDiff (bundle (runSide f hL h') (adjointComodule k H))
          (Wi i).1 U₀.1 U₁.1)))
    (a : Lb.module (sideObj (runSide f hL h)) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f hL h'))) {φ ψ}
    (hφ : IsSquareRatio hcov ev (isLattice_self (runSide f hL h) (adjointComodule k H) e) hl
      (runReadingFst f hL h hn e) (runReading f hL h h' hn e) r a φ)
    (hψ : IsSquareRatio hcov ev (isLattice_self (runSide f hL h) (adjointComodule k H) e₂) hl₂
      (runReadingFst f hL h hn e₂) (runReading f hL h h' hn e₂) (r + m) a ψ) :
    Carries (⟨(_, r), hs⟩ : Stage B.chain.algebra (B.chain.graphsSumIdeal L)
      (B.chain.agreeing hn)) ⟨(_, r + m), ht⟩ φ ψ := by
  have hx₀ := exists_kerEquiv_carries hs ht hΓ₀ hΓ₁ (powerStage_anti he hn)
  refine Exists.elim hx₀ fun ε hεc => hεc.2 φ ψ ?_
  have hε := hεc.1
  have hfin := ht.2.2.1.1
  have hproj := ht.2.2.1.2.1
  have hrank := ht.2.2.1.2.2
  exact carriesWedge_of_isSquareRatio hcov ev hl hl₂ he _ _ _ _
    (runReadingFst_factor f hL h hn he) (runReading_factor f hL h h' hn he) ε Wi hrank hbc hsep
    (fun x i => exists_partners_kerEquiv f hL h h' hn he hε x (Wi i)) hloc a hφ hψ

end LanglandsTheory

end
