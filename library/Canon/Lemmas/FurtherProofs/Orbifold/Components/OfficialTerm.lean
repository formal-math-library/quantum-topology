/-
The perturbations of bifolds do not mix the components.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Averages
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm

/-!
# The perturbations of bifolds are local

The solid tori of a cylinder function agree near a disc, so they lie in one component of the bifold.
So the gradient of a finite sum of cylinder functions does not mix the components.

## Main result

* `FurtherProofs.Orbifold.Official.IsTermOf.isLocal`.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FurtherProofs.InstantonKnot (Avoids)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] {K : Set M}
  {A : BifoldAtlas 3 I M K} {U w : Set M}

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] in
/-- The solid tori of a cylinder function lie in one component. -/
theorem avoids_or_avoids_compl (D : CylinderDatum A U w) {C : Set M} (hC : IsClopen C) :
    Avoids D Cᶜ ∨ Avoids D C := by
  rcases isEmpty_or_nonempty (Fin D.l) with hl | ⟨⟨k₀⟩⟩
  · exact .inl fun k => isEmptyElim k
  have h1 (k : Fin D.l) : D.q k 0 0 = D.q k₀ 0 0 := by
    have h2 := Filter.Germ.coe_eq.1 (D.base_q k k₀ 0 (by simp))
    exact h2.eq_of_nhdsWithin (by simp)
  have h2 (k : Fin D.l) : IsPreconnected ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) => D.q k p.1 p.2) ''
      (univ ×ˢ Metric.closedBall 0 1)) :=
    (isPreconnected_univ.prod (convex_closedBall _ _).isPreconnected).image _
      (D.contMDiff_q k).continuous.continuousOn
  have h3 {C : Set M} (hC : IsClopen C) (h0 : D.q k₀ 0 0 ∈ C) (k : Fin D.l) (t : ℝ)
      (y : EuclideanSpace ℝ (Fin 2)) (hy : ‖y‖ ≤ 1) : D.q k t y ∈ C :=
    (h2 k).subset_isClopen hC ⟨D.q k 0 0, ⟨(0, 0), by simp, rfl⟩, by rwa [h1]⟩
      ⟨(t, y), ⟨mem_univ _, by simpa using hy⟩, rfl⟩
  by_cases h0 : D.q k₀ 0 0 ∈ C
  · exact .inl fun k t y hy h' => h' (h3 hC h0 k t y hy)
  · exact .inr fun k t y hy h' => h3 hC.compl h0 k t y hy h'

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
  (L : SpinLift P (U \ (K ∪ w)))

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
/-- Perturbations are the functions of local slice terms. -/
private theorem exists_isLocal_eval (π : InstantonWeb.Perturbation A U w) :
    ∃ Q : SliceTerm (quaternionBundle g ho hA hB), Q.IsLocal ∧
      ∀ a, (quaternionBundle g ho hA hB).IsConnection a →
        Q.function a = π.eval L (B + ofForm g hA P a) := by
  induction π with
  | nil => exact ⟨0, SliceTerm.isLocal_zero, fun a _ => rfl⟩
  | cons t π ih =>
    obtain ⟨S, hSs, hS⟩ := exists_sliceTerm_cylinder g ho hA hB L t.2
    obtain ⟨Q, hQs, hQ⟩ := ih
    have h1 : S.IsLocal := SliceTerm.isLocal_of_dependsOn fun C hC =>
      (avoids_or_avoids_compl t.2 hC).imp (fun h => (compl_compl (C : Set M)).subst
        (motive := fun C : Set M => DependsOn S.majorant.toFun C) (hSs.2 _ h)) (hSs.2 _)
    refine ⟨t.1 • S + Q, (h1.smul t.1).add hQs, fun a ha => ?_⟩
    rw [SliceTerm.add_function, SliceTerm.smul_function, hS a ha, hQ a ha]
    exact (List.sum_cons ..).symm

variable {g ho hA hB L}

/-- **The gradient of a perturbation** does not mix the components. -/
theorem IsTermOf.isLocal {π : InstantonWeb.Perturbation A U w}
    {Q : SliceTerm (quaternionBundle g ho hA hB)} (hQ : IsTermOf g ho hA π L hB Q) : Q.IsLocal := by
  obtain ⟨Q', hl, hQ'⟩ := exists_isLocal_eval g ho hA hB L π
  have h1 := isTermOf_smul g ho hA π L hB hQ'
  have h2 {a : Bifold A → PiLp 2 fun _ : Fin 3 => Quaternion ℝ}
      (ha : (quaternionBundle g ho hA hB).IsConnection a) :
      Q.toFun a = ((1 / 4 : ℝ) • Q').toFun a := by
    have h3 := GaugeAnalysis.isConnection_add hB (isOneForm_ofForm g ho hA hB ha.1)
    have h4 := (hQ _ h3).trans (h1 _ h3).symm
    rwa [add_sub_cancel_left, toForm_ofForm g hA P ha.2] at h4
  intro C hC a b ha hb hab
  rw [h2 ha, h2 hb]
  exact hl.smul _ hC ha hb hab

end FurtherProofs.Orbifold.Official
