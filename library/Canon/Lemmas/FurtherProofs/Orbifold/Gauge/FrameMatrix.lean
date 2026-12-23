/-
The derivative of a map of orbifolds read along identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LiftMatrix

/-!
# The derivative along identifications

If a map of orbifolds is read along identifications of open parts with other orbifolds, then at
regular points its derivative in the frames does not change.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.derivMatrix_eq`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M''] {n : ℕ}

/-- The derivative of a composite in the frames. -/
private theorem derivMatrix_trans (T : InstantonKnot.MetricFrame I M n)
    (T' : InstantonKnot.MetricFrame I' M' n) (T'' : InstantonKnot.MetricFrame I'' M'' n)
    {r : M' → M} {s : M'' → M'} {x : M''} (hr : MDifferentiableAt I' I r (s x))
    (hs : MDifferentiableAt I'' I' s x) :
    T''.derivMatrix T (r ∘ s) x = T''.derivMatrix T' s x * T'.derivMatrix T r (s x) := by
  refine T.eq_of_sum_smul_frame_eq (x := r (s x)) fun i => ?_
  refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'' T (r ∘ s) x i).symm.trans ?_
  rw [InstantonKnot.sum_mul_smul, mfderiv_comp x hr hs]
  refine (congrArg (mfderiv I' I r (s x))
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'' T' s x i)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
    (congrArg _ (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T' T r (s x) l))

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I₁ Y]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {Y' : Type*}
  [TopologicalSpace Y'] [OrbifoldSpace I₂ Y'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {S : MetricFrame I₁ Y n} {S' : MetricFrame I₂ Y' n}

private theorem mdifferentiableAt_lift {j : OpenPartialHomeomorph X' X} {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (h : OrbifoldSpace.IsLift j x e) :
    MDifferentiableAt I' I e (lift x) :=
  (h.contMDiffAt h.lift_mem_source).mdifferentiableAt (by simp)

/-- The derivative of an identification is the identity in the frames. -/
theorem MetricFrame.IsLift.derivMatrix_eq_one {j : OpenPartialHomeomorph X' X} {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (h : T'.IsLift T j x e) :
    T'.cover.derivMatrix T.cover e (lift x) = 1 :=
  T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ e _ i).symm.trans
      ((h.mfderiv_frame i h.lift_mem_source (mem_insert _ _)).trans (by simp [Matrix.one_apply]))

/-- **At regular points** the derivative does not change if the map is read along
identifications. -/
theorem MetricFrame.IsIdentification.derivMatrix_eq {φ : OpenPartialHomeomorph Y' X'}
    {ψ : OpenPartialHomeomorph Y X} (hφ : S'.IsIdentification T' φ) (hψ : S.IsIdentification T ψ)
    {j : OpenPartialHomeomorph X' X} {g : OpenPartialHomeomorph Y' Y} {y : Y'}
    {d : OpenPartialHomeomorph (Cover I₂ Y') (Cover I₁ Y)} (hd : OrbifoldSpace.IsLift g y d)
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : OrbifoldSpace.IsLift j (φ y) e)
    (hy : y ∈ φ.source) (hy' : g y ∈ ψ.source) (h : j ∘ φ =ᶠ[𝓝 y] ψ ∘ g)
    (hr : lift y ∈ (regular : Set (Cover I₂ Y'))) :
    T'.cover.derivMatrix T.cover e (lift (φ y)) = S'.cover.derivMatrix S.cover d (lift y) := by
  obtain ⟨a, ha⟩ := hφ y hy
  obtain ⟨b, hb⟩ := hψ (g y) hy'
  have h1 := ha.toIsLift.trans he
  have h2 := hd.trans hb.toIsLift
  -- the two composites are lifts of the same map near the point
  obtain ⟨s, hs, hso, hys⟩ := eventually_nhds_iff.1 (h.and (((φ.trans j).open_source.eventually_mem
    (h1.mem_source)).and ((g.trans ψ).open_source.eventually_mem h2.mem_source)))
  have hs' := hso.preimage (continuous_proj (I := I₂) (X := Y'))
  have h3 : OrbifoldSpace.IsLift (φ.trans j) y ((d.trans b).restrOpen _ hs') :=
    (h2.restr hs' (by rwa [mem_preimage, proj_lift])).congr fun z hz =>
      ⟨(hs _ hz.2).2.1, (hs _ hz.2).1⟩
  have h4 := h1.derivMatrix_eq S' T h1.lift_mem_source hr (e₁ := (d.trans b).restrOpen _ hs')
    (by rwa [proj_lift])
  rw [proj_lift] at h4
  have h5 : S'.cover.derivMatrix T.cover (a.trans e) (lift y) =
      T'.cover.derivMatrix T.cover e (lift (φ y)) := by
    refine (derivMatrix_trans T.cover T'.cover S'.cover (r := e) (s := a) ?_
      (mdifferentiableAt_lift ha.toIsLift)).trans ?_
    · rw [ha.apply_lift]
      exact mdifferentiableAt_lift he
    · rw [ha.derivMatrix_eq_one, one_mul, ha.apply_lift]
  have h6 : S'.cover.derivMatrix T.cover ((d.trans b).restrOpen _ hs') (lift y) =
      S'.cover.derivMatrix S.cover d (lift y) := by
    refine (derivMatrix_trans T.cover S.cover S'.cover (r := b) (s := d) ?_
      (mdifferentiableAt_lift hd)).trans ?_
    · rw [hd.apply_lift]
      exact mdifferentiableAt_lift hb.toIsLift
    · rw [hd.apply_lift, hb.derivMatrix_eq_one, mul_one]
  exact h5.symm.trans (h4.trans h6)

end FurtherProofs.Orbifold
