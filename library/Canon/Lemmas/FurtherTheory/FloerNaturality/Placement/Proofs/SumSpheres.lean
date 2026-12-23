/-
No spheres pass through the generators of a connected sum with a long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SumData
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SumRigid
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.TorusPoint
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.Proofs.MarkedRecord
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface

/-!
# Spheres in the symmetric product of a connected sum

When the points of every generator of a diagram are rigid, no non-constant sphere passes through a
generator of the connected sum with a torus, provided the neck is long.

## Main results

* `FurtherTheory.FloerNaturality.Placement.isOfType_sum`: the genus of the sum.
* `FurtherTheory.FloerNaturality.Placement.eventually_sphere_eq`: there are no spheres.
-/

open Set Topology Function Metric Filter HeegaardFloer FloerAnalysis
  FloerAnalysis.StabilisationExample FloerTheory.StageEdges SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- The connected sum with a torus has one more handle. -/
theorem isOfType_sum {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {z : OpenPartialHomeomorph S ℂ}
    {ε : ℝ} {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph AngleTorus S'} {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hε : ε ∈ Ioc (0 : ℝ) (1 / 16))
    (h : IsPlumbing z torusCoordinate ε e₁ e₂) : Surface.IsOfType S' (g + 1) 0 0 := by
  obtain ⟨F, -⟩ := exists_modelSum hzm hz hε h
  exact (Stab.isOfType_modelSurface _ hS).of_homeomorph F

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}
  {z : OpenPartialHomeomorph D.Surface ℂ}

/-- **No sphere passes through a generator of the sum** when the neck is long. -/
theorem eventually_sphere_eq (hrig : ∀ q ∈ crossingTuples D, IsRigid q)
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint})) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
      [RiemannSurface S'] [Nonempty S'] {e₁ : OpenPartialHomeomorph D.Surface S'}
      {e₂ : OpenPartialHomeomorph AngleTorus S'}, IsPlumbing z torusCoordinate ε e₁ e₂ →
      ∀ u v : ℂ → SymmetricProductSpace S' (D.genus + 1 - 1 + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1 + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1 + 1) → ℂ) v →
        (∀ a : ℂ, a ≠ 0 → u a = v a⁻¹) →
        u 0 ∈ torus (range ∘ sumCircles e₁ e₂ D.lower newLower) ∩
          torus (range ∘ sumCircles e₁ e₂ D.upper newUpper) → ∀ a, u a = u 0 := by
  have hD := FloerTheory.GradingDefect.isOfType_surface D
  have := hD.compactSpace
  have hwm : torusCoordinate ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus :=
    IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)
  set c : AngleTorus := AngleTorus.mk (Circle.exp π) (Circle.exp π) with hc
  have hcc : range newLower ∩ range newUpper = {c} := range_newLower_inter_range_newUpper
  have hcd : c ∉ torusCoordinate.symm '' closedBall 0 1 := fun hm =>
    disjoint_left.1 disjoint_disc_circles hm (Or.inl (hcc.ge rfl).1)
  have hl : ∀ i, Disjoint (z.symm '' closedBall 0 1) (range (D.lower i)) := fun i =>
    hdisj.mono_right fun x hx => Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩))
  have hu : ∀ i, Disjoint (z.symm '' closedBall 0 1) (range (D.upper i)) := fun i =>
    hdisj.mono_right fun x hx => Or.inl (Or.inr (mem_iUnion.2 ⟨i, hx⟩))
  have hqz : ∀ q ∈ crossingTuples D, ∀ i, q i ∉ z.symm '' closedBall 0 1 := fun q hq i hm => by
    obtain ⟨⟨p, hp, hpq⟩, -⟩ := hq
    obtain ⟨τ, hτ⟩ := (mk_eq_mk_iff q p).1 hpq.symm
    have hi := hp (τ.symm i)
    rw [hτ, comp_apply, comp_apply, τ.apply_symm_apply] at hi
    exact disjoint_left.1 (hl _) hm hi
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ crossingTuples D, ∀ {S' : Type} [TopologicalSpace S']
      [ChartedSpace ℂ S'] [RiemannSurface S'] {e₁ : OpenPartialHomeomorph D.Surface S'}
      {e₂ : OpenPartialHomeomorph AngleTorus S'}, IsPlumbing z torusCoordinate ε e₁ e₂ →
      IsRigid (Sum.elim (e₁ ∘ q) (e₂ ∘ fun _ : Fin 1 => c)) := by
    refine (eventually_all_finite (finite_crossingTuples D)).2 fun q hq => ?_
    obtain ⟨ε₀, hε₀, h⟩ := exists_isRigid_sum hzm hwm hz closedBall_subset_target
      (injective_of_mem_crossingTuples D hq) (injective_of_subsingleton fun _ : Fin 1 => c)
      (hqz q hq) (fun _ => hcd) (hrig q hq) (isRigid_torusPoint _)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using h ε hε.1 hε.2
  filter_upwards [hev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with ε hr hε S' _ _ _ _ e₁
    e₂ h u v hu' hv' huv h0
  have hS' := isOfType_sum hD hzm hz ⟨hε.1, hε.2.le⟩ h
  have := hS'.compactSpace
  have := hS'.connectedSpace
  have hε' : ε ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hε.1, hε.2.trans (by norm_num)⟩
  have hsq : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 (by linarith [hε.2])
  have hout : ∀ T : Set D.Surface, Disjoint (z.symm '' closedBall 0 1) T →
      T ⊆ (outerPart e₁ hz hε').source := fun T hT x hx => by
    rw [outerPart_source hz hε' h]
    exact fun hm => disjoint_left.1 hT (image_mono (closedBall_subset_closedBall hsq) hm) hx
  have hside : ∀ T ⊆ range newLower ∪ range newUpper, e₂ '' T ⊆ torusSide torusCoordinate ε e₂ :=
    fun T hT => image_mono fun y hy hm => disjoint_left.1 disjoint_disc_circles
      (image_mono (closedBall_subset_closedBall hsq) hm) (hT hy)
  have hcs : c ∈ e₂.source := (mem_source_of_notMem hε' h).2 fun hm =>
    hcd (image_mono (closedBall_subset_closedBall hsq) hm)
  have hns : range newLower ∪ range newUpper ⊆ e₂.source := fun y hy =>
    (mem_source_of_notMem hε' h).2 fun hm => disjoint_left.1 disjoint_disc_circles
      (image_mono (closedBall_subset_closedBall hsq) hm) hy
  have hgen := Stab.torus_cons_inter (d := D.genus + 1 - 1)
    (disjoint_outerPart_torusSide hz hε' h)
    (fun k => hout _ (hl k)) (fun k => hout _ (hu k)) (hside _ subset_union_left)
    (hside _ subset_union_right) (c := e₂ c) (by
      rw [← e₂.injOn.image_inter (subset_union_left.trans hns) (subset_union_right.trans hns), hcc,
        image_singleton])
  rw [range_comp_sumCircles, range_comp_sumCircles, Stab.torus_snoc, Stab.torus_snoc] at h0
  obtain ⟨x, hx, hxu⟩ := hgen.le h0
  obtain ⟨q, rfl⟩ := mk_surjective x
  have hq : q ∈ crossingTuples D := hx
  replace hxu := (Stab.gluePoint_mk q (e₂ c)).symm.trans hxu
  have hqs : ∀ i, q i ∈ e₁.source := fun i => (mem_source_of_notMem hε' h).1 fun hm =>
    hqz q hq i (image_mono (closedBall_subset_closedBall hsq) hm)
  have hrigid : IsRigid (Fin.cons (e₂ c) (e₁ ∘ q) : Fin (D.genus + 1 - 1 + 1) → S') := by
    have := (hr q hq h).comp_surjective (σ := (Fin.cons (Sum.inr 0) Sum.inl :
      Fin (D.genus + 1 - 1 + 1) → Fin (D.genus + 1 - 1) ⊕ Fin 1)) ?_
    · convert this using 1
      funext i
      refine i.cases ?_ fun k => ?_ <;> simp
    · rintro (k | k)
      · exact ⟨k.succ, by simp⟩
      · exact ⟨0, by simp [Subsingleton.elim k 0]⟩
  refine hrigid.sphere_eq (Fin.cons_injective_iff.2 ⟨?_, fun i j hij =>
    injective_of_mem_crossingTuples D hq (e₁.injOn (hqs i) (hqs j) hij)⟩) hu' hv' huv hxu.symm
  rintro ⟨i, hi⟩
  exact hqz q hq i (mem_disc_of_eq h hε.1 (hqs i) hcs hi).1

end FurtherTheory.FloerNaturality.Placement

end
