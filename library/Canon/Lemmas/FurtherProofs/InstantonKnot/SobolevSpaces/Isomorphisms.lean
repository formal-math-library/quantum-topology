/-
Isomorphisms of bundles act on the weighted Sobolev spaces over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Conjugation
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SectionMaps

/-!
# Isomorphisms of bundles

An isomorphism of bundles over a closed 3-manifold rotates the frames.  On the sections over the
cylinder it is a change of sections, so it carries framings, relative signs and transports of the
operators on the weighted Sobolev spaces.

## Main definition

* `FurtherProofs.InstantonKnot.Official.conjugateEquiv`: conjugation by rotations.

## Main results

* `FurtherProofs.InstantonKnot.Official.transport_conjugate_congr`: carried borders depend only on
  the rotations in the charts.
* `FurtherProofs.InstantonKnot.Official.exists_isSectionChange_conjugate`: the change of sections.
-/

open scoped ContDiff
open Set MeasureTheory InstantonWeb InstantonFloer.Admissible
open FarTopology.Excision.FrameHolonomy (isBundleIso_star mul_star_of_isRotation)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P Q : BifoldBundle A} {τ τ' : FrameZeroForm A} {u v : FramePairPath A}
  {b : Border (FramePairPath A) (FramePairPath A)}

/-- Test forms depend only on the values in the charts. -/
theorem testForms_congr_of_eqOn {q : FramePairPath A → ℝ} (hq : q ∈ testForms A)
    (h : ∀ i, EqOn (valueAt u i) (valueAt v i) (univ ×ˢ A.domain i)) : q u = q v :=
  testForms_induction (p := fun q => q u = q v) (fun i φ hφ => integral_congr_ae
    (.of_forall fun p => by
      by_cases hp : p ∈ tsupport φ
      · exact congrArg (φ p) (h i (hφ.tsupport_subset hp))
      · simp [image_eq_zero_of_notMem_tsupport hp])) rfl
    (fun q r hq hr => congrArg₂ (· + ·) hq hr) (fun c q hq => congrArg (c • ·) hq) hq

/-- Sections carried by rotations of the frames depend only on the rotations in the charts. -/
private theorem conjugate_congr (hu : u ∈ testSections P)
    (h : ∀ i, EqOn (τ i) (τ' i) (A.domain i)) : conjugate τ u = conjugate τ' u := by
  refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;> by_cases hx : x ∈ A.domain i
  · simp only [conjugate, h i hx]
  · simp [conjugate, (hu.1 t).1.2.1 i x hx]
  · simp only [conjugate, h i hx]
  · simp [conjugate, congrFun ((hu.1 t).2.2.1 i x hx) μ]

/-- **Borders carried by rotations** of the frames depend only on the rotations in the charts. -/
theorem transport_conjugate_congr (hb : IsTestBorder P b)
    (h : ∀ i, EqOn (τ i) (τ' i) (A.domain i)) :
    b.transport (conjugate τ) (conjugate fun i x => star (τ i x)) =
      b.transport (conjugate τ') (conjugate fun i x => star (τ' i x)) := by
  obtain ⟨m, n, ψ, q, N⟩ := b
  have h1 (u : FramePairPath A) : q (conjugate (fun i x => star (τ i x)) u) =
      q (conjugate (fun i x => star (τ' i x)) u) := funext fun k =>
    testForms_congr_of_eqOn (hb.2 k) fun i p hp => by simp only [valueAt, conjugate, h i hp.2]
  exact congrArg₂ (fun ψ q => (⟨m, n, ψ, q, N⟩ : Border (FramePairPath A) (FramePairPath A)))
    (funext fun j => conjugate_congr (hb.1 j) h) (funext h1)

open Classical in
/-- The rotations `τ` of the frames, continued by the identity outside the charts. -/
private def continued (τ : FrameZeroForm A) : FrameZeroForm A :=
  fun i x => if x ∈ A.domain i then τ i x else 1

private theorem eqOn_continued (τ : FrameZeroForm A) (i : A.Index) :
    EqOn (τ i) (continued τ i) (A.domain i) :=
  fun _ hx => (if_pos hx).symm

private theorem isBundleIso_continued (hτ : P.IsBundleIso Q τ) :
    P.IsBundleIso Q (continued τ) := by
  refine ⟨fun i => (hτ.1 i).congr (eqOn_continued τ i).symm, fun i x hx => ?_,
    fun i j x y hx hy h => ?_⟩
  · rw [← eqOn_continued τ i hx]
    exact hτ.2.1 i x hx
  · rw [← eqOn_continued τ i hx.1, ← eqOn_continued τ j hy.1]
    exact hτ.2.2 i j x y hx hy h

private theorem isRotation_continued (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x)) (i : A.Index)
    (x : Coord 3) : IsRotation (continued τ i x) := by
  by_cases hx : x ∈ A.domain i
  · exact eqOn_continued τ i hx ▸ hτ i x hx
  · rw [continued, if_neg hx]
    exact FlatModel.isRotation_one

/-- Two conjugations are one. -/
theorem conjugate_conjugate (σ τ : FrameZeroForm A) (u : FramePairPath A) :
    conjugate σ (conjugate τ u) = conjugate (fun i x => σ i x * τ i x) u := by
  refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  simp only [conjugate, star_mul, mul_assoc]

theorem conjugate_one (u : FramePairPath A) : conjugate (fun _ _ => 1) u = u := by
  refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  simp [conjugate]

/-- Conjugation by rotations as a linear equivalence. -/
def conjugateEquiv (h : ∀ i x, IsRotation (τ i x)) : FramePairPath A ≃ₗ[ℝ] FramePairPath A :=
  { conjugateLinear τ with
    invFun := conjugate fun i x => star (τ i x)
    left_inv := fun u => by
      refine (conjugate_conjugate _ _ u).trans ?_
      simp only [(h _ _).1, conjugate_one]
    right_inv := fun u => by
      refine (conjugate_conjugate _ _ u).trans ?_
      simp only [mul_star_of_isRotation (h _ _), conjugate_one] }

/-- **An isomorphism of bundles** by rotations of all frames changes the sections over the
cylinder. -/
theorem isSectionChange_conjugateEquiv (hτ : P.IsBundleIso Q τ) (h : ∀ i x, IsRotation (τ i x)) :
    IsSectionChange P Q (conjugateEquiv h) :=
  have h' := isBundleIso_star hτ
  ⟨(actsOnValues_conjugate hτ.1).isSectionMap (F := (conjugateEquiv h).toLinearMap)
      fun _ => conjugate_mem_testSections hτ,
    (actsOnValues_conjugate h'.1).isSectionMap (F := (conjugateEquiv h).symm.toLinearMap)
      fun _ => conjugate_mem_testSections h'⟩

/-- **An isomorphism of bundles** changes the sections over the cylinder and the borders. -/
theorem exists_isSectionChange_conjugate (hτ : P.IsBundleIso Q τ) :
    ∃ F, IsSectionChange P Q F ∧ (∀ u ∈ testSections P, F u = conjugate τ u) ∧
      ∀ b, IsTestBorder P b → b.transport F F.symm =
        b.transport (conjugate τ) (conjugate fun i x => star (τ i x)) :=
  ⟨_, isSectionChange_conjugateEquiv (isBundleIso_continued hτ) (isRotation_continued hτ.2.1),
    fun _ hu => (conjugate_congr hu (eqOn_continued τ)).symm,
    fun _ hb => (transport_conjugate_congr hb (eqOn_continued τ)).symm⟩

end FurtherProofs.InstantonKnot.Official
