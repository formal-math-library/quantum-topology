/-
The surgery seen at the crossings of the orbits past a saddle of index one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.BeltSphere
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The surgery at a saddle of index one

Descending along the orbits is a diffeomorphism from the upper section less the belt onto the
lower one less the core, and it exhibits the upper section as the surgery of the lower one along
the framed zero-sphere of the saddle.

## Main results

* `HandleCalculus.IsSaddleBetween.image_descent`, `HandleCalculus.IsSaddleBetween.isSurgery`.
-/

open Set Function Filter Metric Module Manifold Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HandleCalculus

/-- The three-dimensional model space. -/
private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The zero-sphere. -/
private abbrev S0 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace V3 N₀] [IsManifold (𝓡 3) ∞ N₀]
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace V3 N₁] [IsManifold (𝓡 3) ∞ N₁]

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : ℝ × V3 → M}
  {Φ₀ : ℝ × N₀ → M} {Φ₁ : ℝ × N₁ → M} {δ : ℝ} {oM : Manifold.Orientation (𝓡 4) M}
  {o₀ : Manifold.Orientation (𝓡 3) N₀} {o₁ : Manifold.Orientation (𝓡 3) N₁}

namespace IsSaddleBetween

variable (h : IsSaddleBetween X φ c Φ₀ Φ₁ δ oM o₀ o₁)
include h

variable [Nonempty N₀] [T2Space N₀]

omit [T2Space N₀] in
/-- The descent is a smooth map with bijective differential, of positive sign, off the belt. -/
theorem descent_props {y : N₁} (hy : y ∉ beltSet Φ₀ Φ₁) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (descent Φ₀ Φ₁) y ∧
      Bijective (mfderiv (𝓡 3) (𝓡 3) (descent Φ₀ Φ₁) y) ∧
      o₁.PreservesAt o₀ (descent Φ₀ Φ₁) y := by
  have hp : Φ₁ (0, y) ∈ range Φ₀ := not_not.1 hy
  have hQ : ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun z => Φ₁ (0, z)) y :=
    (h.isLocalDiffeomorph_high.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) y
  have he : (fun q : ℝ × N₁ => φ q.1 (Φ₁ (0, q.2))) = Φ₁ := funext fun q => by
    rw [h.flow_high, add_zero]
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
      (fun q : ℝ × N₁ => φ q.1 (Φ₁ (0, q.2))) (0, y) := by
    rw [he]; exact (h.isLocalDiffeomorph_high _).mdifferentiableAt (by simp)
  have hb : Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
      (fun q : ℝ × N₁ => φ q.1 (Φ₁ (0, q.2))) (0, y)) := by
    rw [he]
    exact ((h.isLocalDiffeomorph_high _).mfderivToContinuousLinearEquiv (by simp)).bijective
  exact ⟨contMDiffAt_crossing_comp h.isLocalDiffeomorph_low h.injective_low hQ hp,
    bijective_mfderiv_crossing_comp h.isLocalDiffeomorph_low h.injective_low h.flow_low hQ hp hd hb,
    preservesAt_crossing_comp h.isLocalDiffeomorph_low h.injective_low h.flow_low hQ hp hd hb
      h.preserves_low (by rw [he]; exact h.preserves_high (0, y))⟩

omit h in
omit [T2Space N₀] [IsManifold (𝓡 3) ∞ N₀] [IsManifold (𝓡 3) ∞ N₁] [Nonempty N₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [TopologicalSpace N₀]
  [ChartedSpace V3 N₀] [ChartedSpace V3 N₁] in
/-- The belt is closed. -/
theorem _root_.HandleCalculus.isClosed_beltSet (h₀ : IsOpen (range Φ₀)) (h₁ : Continuous Φ₁) :
    IsClosed (beltSet Φ₀ Φ₁) :=
  (h₀.preimage (h₁.comp (Continuous.prodMk_right 0))).isClosed_compl

omit [T2Space N₀] in
/-- The descent is a diffeomorphism onto its image off the belt. -/
theorem isLocalDiffeomorphOn_descent :
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (descent Φ₀ Φ₁) (beltSet Φ₀ Φ₁)ᶜ := fun y => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (h.descent_props y.2).2.1
  filter_upwards [(isClosed_beltSet h.isLocalDiffeomorph_low.isOpenMap.isOpen_range
    h.isLocalDiffeomorph_high.contMDiff.continuous).isOpen_compl.mem_nhds y.2] with z hz
  exact (h.descent_props hz).1

omit [T2Space N₀] in
/-- Off the belt the descent is injective. -/
theorem injOn_descent : InjOn (descent Φ₀ Φ₁) (beltSet Φ₀ Φ₁)ᶜ := fun y hy y' hy' he => by
  obtain ⟨s, hs⟩ := exists_eq_crossing (not_not.1 hy : Φ₁ (0, y) ∈ range Φ₀)
  obtain ⟨s', hs'⟩ := exists_eq_crossing (not_not.1 hy' : Φ₁ (0, y') ∈ range Φ₀)
  have e : φ (s' - s) (Φ₁ (0, y)) = Φ₁ (0, y') := by
    rw [← hs, ← hs', h.flow_low, sub_add_cancel]
    exact congrArg Φ₀ (Prod.ext rfl he)
  rw [h.flow_high] at e
  exact (Prod.ext_iff.1 (h.injective_high e)).2

/-- The descent maps the complement of the belt onto that of the core. -/
theorem image_descent {S : FramedSphere.Embedding o₀ 0 3}
    (hS : ∀ (u : S0) (w : closedBall (0 : V3) 1),
      S.toFun (u, w) = crossing Φ₀ (c (footPoint δ (u, w.1)))) :
    descent Φ₀ Φ₁ '' (beltSet Φ₀ Φ₁)ᶜ = S.coreᶜ := by
  have hδ := h.pos
  have hbox : ∀ u : S0, ((δ * u.1 0, 0) : ℝ × V3) ∈ boxDomain := fun u => by
    rcases coe_sphere_zero_apply_eq_one_or u with e | e <;>
      simp [boxDomain, e, abs_of_pos hδ] <;> linarith [h.le_one]
  have hlow : ∀ u : S0, c (δ * u.1 0, 0) ∈ range Φ₀ := fun u => by
    refine (h.mem_low_iff _ (hbox u)).2 ?_
    rcases coe_sphere_zero_apply_eq_one_or u with e | e <;> simp [e, hδ.ne']
  have hzero := h.isFlow.map_zero
  have hadd := h.isFlow.map_add
  ext z
  simp only [mem_compl_iff, FramedSphere.Embedding.core, mem_range, hS, footPoint, smul_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩ ⟨u, hu⟩
    obtain ⟨s, hs⟩ := exists_eq_crossing (not_not.1 hy : Φ₁ (0, y) ∈ range Φ₀)
    obtain ⟨s', hs'⟩ := exists_eq_crossing (hlow u)
    refine ((h.mem_high_iff _ (hbox u)).1 ⟨(s' - s + 0, y), ?_⟩) rfl
    rw [← h.flow_high, ← hs, ← hs', h.flow_low, sub_add_cancel, hu]
    rfl
  · intro hz
    by_cases hh : Φ₀ (0, z) ∈ range Φ₁
    · obtain ⟨⟨t, y⟩, hy⟩ := hh
      have e : Φ₁ (0, y) = Φ₀ (-t, z) := by
        rw [← add_zero (-t), ← h.flow_low, ← hy, h.flow_high, neg_add_cancel]
      exact ⟨y, fun hn => hn ⟨_, e.symm⟩, by rw [descent, e, crossing_apply h.injective_low]⟩
    exfalso
    obtain ⟨t, q, hq, hq2, he⟩ := h.exists_of_notMem_high _ hh
    have hq1 : q.1 ≠ 0 :=
      (h.mem_low_iff q hq).1 (he ▸ (flow_mem_range_iff h.flow_low hadd hzero t).2 ⟨_, rfl⟩)
    set σ : ℝ := q.1 / |q.1| with hσdef
    have hσ : |σ| = 1 := by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hq1)]
    let u : S0 := ⟨EuclideanSpace.single 0 σ, by simp [hσ]⟩
    have hpos := abs_pos.2 hq1
    have hflow : boxFlow (Real.log (|q.1| / δ)) q = ((δ * u.1 0, 0) : ℝ × V3) := by
      rw [boxFlow_apply, hq2, smul_zero, Real.exp_neg, Real.exp_log (div_pos hpos hδ)]
      refine Prod.ext ?_ rfl
      simp only [u, PiLp.single_apply, ↓reduceIte, hσdef, smul_eq_mul]
      field_simp
    refine hz ⟨u, ?_⟩
    rw [← hflow, h.crossing_boxFlow hq (hflow ▸ hbox u) hq1, ← he, h.flow_low,
      crossing_apply h.injective_low]

/-- **The surgery at a saddle.**  The upper section is the surgery of the lower one along the
framed zero-sphere of the saddle. -/
theorem isSurgery [T2Space N₁] [Nonempty N₁] {S : FramedSphere.Embedding o₀ 0 3}
    (hS : ∀ (u : S0) (w : closedBall (0 : V3) 1),
      S.toFun (u, w) = crossing Φ₀ (c (footPoint δ (u, w.1)))) : S.IsSurgery o₁ :=
  ⟨descent Φ₀ Φ₁, beltSet Φ₀ Φ₁, h.isBeltSphere hS, h.isLocalDiffeomorphOn_descent,
    h.injOn_descent, fun _ hy => (h.descent_props hy).2.2, h.image_descent hS⟩

end IsSaddleBetween

end HandleCalculus

end
