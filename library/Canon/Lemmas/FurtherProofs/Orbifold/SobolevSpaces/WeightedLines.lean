/-
The determinant line of an orientation operator over a bifold on weighted Sobolev spaces.
-/
import Canon.Lemmas.Supplements.DeterminantLine.ComparedOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Framings

/-!
# Determinant lines on weighted Sobolev spaces

The orientation operators over the cylinder on a closed bifold act on smooth sections which decay
late and grow slowly early, and on Sobolev spaces with a small exponential weight.  Each framing by
vectors and functions with compact support orients the determinant lines of both.  This identifies
the orientations of the two lines.

## Main results

* `FurtherProofs.Orbifold.existsUnique_equiv_ray_of_relSign_eq`: maps whose framings have the same
  relative signs have the same orientations.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.eventually_existsUnique_equiv_ray`: the
  orientations of the determinant line on smooth sections are those on the Sobolev spaces.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module InstantonWeb InstantonFloer.Admissible
open Supplements.DeterminantLine (IsInducedBy Line existsUnique_smul_eq exists_isInducedBy
  isInducedBy_smul_iff)
open FurtherProofs.InstantonKnot.Official (sobolevSubmodule)
open SingularInstanton (Border relSign)

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Two maps have the same orientations** of their determinant lines, if they have framings with
the same relative signs. -/
theorem existsUnique_equiv_ray_of_relSign_eq {X U T U' T' : Type*} [Nonempty X]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] [AddCommGroup U'] [Module ℝ U']
    [AddCommGroup T'] [Module ℝ T'] {D : U → T} {D' : U' → T'} {U0 : Submodule ℝ U}
    {T0 : Submodule ℝ T} {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0 : Set (U → ℝ)}
    {Q0' : Set (U' → ℝ)} (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) {b : X → Border U T} {b' : X → Border U' T'}
    (hb : ∀ x, (b x).IsFraming D U0 T0 Q0) (hb' : ∀ x, (b' x).IsFraming D' U0' T0' Q0')
    (h : ∀ x y, relSign D' U0' T0' Q0' (b' x) (b' y) = relSign D U0 T0 Q0 (b x) (b y)) :
    ∃! e : Ray ℝ (Line hD T0) ≃ Ray ℝ (Line hD' T0'),
      ∀ x o, IsInducedBy (b x) o ↔ IsInducedBy (b' x) (e o) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : (b x₀).IsFraming D U0 T0 univ := ⟨(hb x₀).1, fun _ => trivial, (hb x₀).2.2⟩
  have h1' : (b' x₀).IsFraming D' U0' T0' univ := ⟨(hb' x₀).1, fun _ => trivial, (hb' x₀).2.2⟩
  obtain ⟨o, ho⟩ := exists_isInducedBy (hD := hD) h1
  obtain ⟨o', ho'⟩ := exists_isInducedBy (hD := hD') h1'
  let E : ℤˣ ≃ Ray ℝ (Line hD T0) :=
    .ofBijective (· • o) ((Function.bijective_iff_existsUnique _).2 (existsUnique_smul_eq h1 o))
  let E' : ℤˣ ≃ Ray ℝ (Line hD' T0') :=
    .ofBijective (· • o') ((Function.bijective_iff_existsUnique _).2 (existsUnique_smul_eq h1' o'))
  refine ⟨E.symm.trans E', fun x p => ?_, fun e he => ?_⟩
  · obtain ⟨σ, rfl⟩ := E.surjective p
    rw [Equiv.trans_apply, E.symm_apply_apply]
    exact (isInducedBy_smul_iff (hb x₀) (hb x) ho σ).trans ((Eq.congr_left (h x₀ x)).symm.trans
      (isInducedBy_smul_iff (hb' x₀) (hb' x) ho' σ).symm)
  · have h2 : ∀ f : Equiv.Perm ℤˣ, f 1 = 1 → ∀ σ, f σ = σ := by decide
    have h3 : e (E 1) = E' 1 := IsInducedBy.unique (hb' x₀)
      ((he x₀ _).1 ((congrArg (IsInducedBy (b x₀)) (one_smul ℤˣ o)).mpr ho))
      ((congrArg (IsInducedBy (b' x₀)) (one_smul ℤˣ o')).mpr ho')
    refine Equiv.ext fun p => ?_
    obtain ⟨σ, rfl⟩ := E.surjective p
    rw [Equiv.trans_apply, E.symm_apply_apply]
    exact E'.symm_apply_eq.1 (h2 (E.trans (e.trans E'.symm)) (E'.symm_apply_eq.2 h3) σ)

namespace Official.IsSlidingFamily

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, UniformSpace.Completion (SmoothPair g ho hA hB) →L[ℝ]
    UniformSpace.Completion (SmoothPair g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A} [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- **The determinant line on the Sobolev spaces** has the same orientations as that on the smooth
sections, for all small weights: there is exactly one bijection for which the orientations that each
framing induces correspond. -/
theorem eventually_existsUnique_equiv_ray (h : IsSlidingFamily g ho hA hB K D) (p q : EReal)
    (L : IsLinearMap ℝ fun u : orientingSubmodule P => D p q u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ L' : IsLinearMap ℝ fun u : sobolevSubmodule P ε 1 => extend P ε (D p q) u,
      ∃! e : Ray ℝ (Line L (orientingSubmodule P)) ≃ Ray ℝ (Line L' (sobolevSubmodule P ε 0)),
        ∀ b, IsFraming P (D p q) b → ∀ o, IsInducedBy b o ↔ IsInducedBy (classBorder b) (e o) := by
  have : Nonempty {b // IsFraming P (D p q) b} := let ⟨b, hb⟩ := h.exists_isFraming p q; ⟨b, hb⟩
  have h1 (b : {b // IsFraming P (D p q) b}) := (h.isFraming_iff p q).1 b.2
  filter_upwards [h.eventually_realises, h.eventually_isFraming_iff, h.eventually_relSign_eq]
    with ε h2 h3 h4
  exact ⟨(h2 p q).2.isLinearMap, (existsUnique_congr fun e => ⟨fun h b hb => h ⟨b, hb⟩,
    fun h (b : {b // IsFraming P (D p q) b}) => h b.1 b.2⟩).1
      (existsUnique_equiv_ray_of_relSign_eq L _ (fun b => (h1 b).2)
        (fun b => (h3 p q (h1 b).1).2 (h1 b).2) fun b c => h4 p q (h1 b).1 (h1 c).1)⟩

end Official.IsSlidingFamily

end FurtherProofs.Orbifold
