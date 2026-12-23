import Canon.Lemmas.LanglandsTheory.DetRatio.RunReading
import Canon.Lemmas.LanglandsSpectral.HK.DiscStages

/-!
# The readings of a run are readings in classes

The quotients of the sections at the two nodes by the stage at an exponent are, over the whole
base, the classes of the lattices, so they are read in the classes over every open.

## Main results

* `LanglandsTheory.isClassReading_runReading`, `LanglandsTheory.isClassReading_runReadingFst`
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

section Restriction

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)} {E F : c.Side} {M : ℕ}

/-- Restriction of classes to the same open changes nothing. -/
theorem classRes_self {W : (testScheme R).left.affineOpens} (h : W.1 ≤ W.1)
    (t : ClassModule c E F (adjointComodule k H) M W) : classRes E F M h t = t := by
  obtain ⟨x, rfl⟩ := classMk_surjective t
  rw [classRes_classMk]
  exact congrArg _ (Scheme.Modules.res_self x)

/-- Restricting twice is restricting. -/
theorem classRes_classRes {W W' W'' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1)
    (h' : W''.1 ≤ W'.1) (t : ClassModule c E F (adjointComodule k H) M W) :
    classRes E F M h' (classRes E F M h t) = classRes E F M (h'.trans h) t := by
  obtain ⟨x, rfl⟩ := classMk_surjective t
  rw [classRes_classMk, classRes_classMk, classRes_classMk]
  exact congrArg _ (Scheme.Modules.res_res _ _ _)

end Restriction

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {n n' n₀ : ChainNode B.chain.operation} (hL : L.Nonempty)
  (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀ L) {e : ℕ}
  (hn : ChainNode.AgreesOff n n' L)

/-- The quotient of the sections at the second node is read in classes. -/
theorem isClassReading_runReading : IsClassReading (runReading f hL h h' hn e) where
  bijective := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      refine (Submodule.Quotient.mk_eq_zero _).2 ((runClass_eq_zero f (hL := hL) h h' hn e z).1 ?_)
      exact (classRes_self (W := runBase B) le_top _).symm.trans ht
    · obtain ⟨z, hz⟩ := surjective_runClass f (hL := hL) h h' e y
      exact ⟨Submodule.Quotient.mk z, (classRes_self (W := runBase B) le_top _).trans hz⟩
  classRes_apply {W W'} hW t := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    exact classRes_classRes (W := runBase B) (W' := W) (W'' := W') le_top hW (runClassLinear f hL h h' e z)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- The quotient of the sections at the first node is read in classes when all multiples by the
power of the ideal have partners. -/
theorem isClassReading_runReadingFst (hH : IsReductive k H)
    (hfst : (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e).map
        (LinearMap.fst _ (B.chain.SectionsOn L n) (B.chain.SectionsOn L n')) =
      B.chain.graphsSumIdeal L ^ e • ⊤) :
    IsClassReading (runReadingFst f hL h hn e) where
  bijective := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      refine (Submodule.Quotient.mk_eq_zero _).2 (hfst.ge ?_)
      obtain ⟨p, hp, hpz⟩ := Submodule.mem_map.1
        ((runClass_eq_zero f (hL := hL) h h (agreesOff_refl n L) e z).1
          ((classRes_self (W := runBase B) le_top _).symm.trans ht))
      have hd : ((p.1 - z, 0) : B.chain.SectionsOn L n × B.chain.SectionsOn L n) ∈
          B.chain.agreeing (agreesOff_refl n L) := by
        have e₁ := Submodule.sub_mem _ hp.1
          (show (z, z) ∈ B.chain.agreeing (agreesOff_refl n L) from rfl)
        rwa [show p - (z, z) = (p.1 - z, 0) from
          Prod.ext rfl (sub_eq_zero.2 hpz)] at e₁
      have hpz' : p.1 = z := sub_eq_zero.1 (congrArg Prod.fst
        ((eq_zero_of_mem_agreeing hH B.chain (agreesOff_refl n L)).2 _ hd rfl))
      exact hpz' ▸ hp.2
    · obtain ⟨z, hz⟩ := surjective_runClass f (hL := hL) h h e y
      exact ⟨Submodule.Quotient.mk z, (classRes_self (W := runBase B) le_top _).trans hz⟩
  classRes_apply {W W'} hW t := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    exact classRes_classRes (W := runBase B) (W' := W) (W'' := W') le_top hW (runClassLinear f hL h h e z)

end LanglandsTheory

end
