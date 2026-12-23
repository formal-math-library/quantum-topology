/-
Drillings of a symmetric system of sites: outer sites and rays towards the axes of tubes.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Equivariant
import Mathlib.Topology.Order.IntermediateValue

/-!
# Drillings of a system of sites

A drilling of a symmetric system of sites marks an invariant set of outer sites and, on a region
of the open cone that contains every point with another minimiser, a homogeneous projection to
axes. On each ray from an axis the linear form of an outer minimiser falls faster than that of
any other minimiser. So the outer minimisers begin at exactly one point of each ray, and the
points with both kinds of minimisers are a graph over the axes.

## Main results

* `Hyperbolic.SiteCells.Sites.Action.Drilling`: the data.
* `Drilling.eq_one_of_mixed`, `Drilling.exists_mixed_ray`: one mixed point on each ray.
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise

namespace Hyperbolic.SiteCells.Sites.Action

variable {ι G : Type*} [Group G] [MulAction G ι] {S : Sites ι}

/-- An invariant set of outer sites and, on a region around the other sites, a projection to axes
along whose rays the outer sites take over. -/
structure Drilling (ρ : S.Action G) where
  /-- The outer sites. -/
  outer : Set ι
  smul_mem_outer : ∀ (g : G) (a : ι), g • a ∈ outer ↔ a ∈ outer
  /-- The region of the tubes. -/
  region : Set Space
  isOpen_region : IsOpen region
  region_subset : region ⊆ future
  smul_mem_region : ∀ c : ℝ, 0 < c → ∀ x ∈ region, c • x ∈ region
  rep_mem_region : ∀ g, ∀ x ∈ region, ρ.rep g x ∈ region
  /-- The projection to the axes. -/
  base : Space → Space
  base_smul : ∀ c : ℝ, 0 < c → ∀ x ∈ region, base (c • x) = c • base x
  base_rep : ∀ g, ∀ x ∈ region, base (ρ.rep g x) = ρ.rep g (base x)
  continuousOn_base : ContinuousOn base region
  segment_mem_region : ∀ x ∈ region, ∀ c ∈ Icc (0 : ℝ) 1, base x + c • (x - base x) ∈ region
  base_segment : ∀ x ∈ region, ∀ c ∈ Icc (0 : ℝ) 1, base (base x + c • (x - base x)) = base x
  mem_region_of_isMin : ∀ x ∈ future, ∀ w ∉ outer, S.IsMin x w → x ∈ region
  value_lt : ∀ x ∈ region, ∀ q ∈ outer, S.IsMin x q → ∀ c : ℝ, 0 ≤ c →
    base x + c • (x - base x) ∈ region → base (base x + c • (x - base x)) = base x → ∀ w ∉ outer,
    S.IsMin (base x + c • (x - base x)) w →
      S.value q (x - base x) < S.value w (x - base x)
  exists_isMin_outer : ∀ x ∈ region, base x ≠ x → ∃ c : ℝ, 0 < c ∧
    base x + c • (x - base x) ∈ region ∧ base (base x + c • (x - base x)) = base x ∧
      ∃ q ∈ outer, S.IsMin (base x + c • (x - base x)) q
  not_isMin_of_base_eq : ∀ x ∈ region, base x = x → ∀ q ∈ outer, ¬ S.IsMin x q

namespace Drilling

variable {ρ : S.Action G} (D : Drilling ρ)

/-- The point of the ray of a point at a parameter. -/
def ray (x : Space) (c : ℝ) : Space := D.base x + c • (x - D.base x)

/-- The point has an outer minimiser. -/
def IsKept (x : Space) : Prop := ∃ q ∈ D.outer, S.IsMin x q

/-- The point has a minimiser that is not outer. -/
def IsDeep (x : Space) : Prop := ∃ w ∉ D.outer, S.IsMin x w

/-- The set of sites has outer members and others. -/
def IsMixed (A : Finset ι) : Prop := (∃ q ∈ A, q ∈ D.outer) ∧ ∃ w ∈ A, w ∉ D.outer

/-- The ray passes through its point at one. -/
@[simp]
theorem ray_one (x : Space) : D.ray x 1 = x := by simp [ray]

/-- The ray starts on the axis. -/
@[simp]
theorem ray_zero (x : Space) : D.ray x 0 = D.base x := by simp [ray]

/-- The values along a ray are affine. -/
theorem value_ray (a : ι) (x : Space) (c : ℝ) :
    S.value a (D.ray x c) = S.value a (D.base x) + c * S.value a (x - D.base x) := by
  simp [ray, mul_sub]

/-- A point with a minimiser that is not outer lies in the region. -/
theorem IsDeep.mem_region {D : Drilling ρ} {x : Space} (h : D.IsDeep x) (hx : x ∈ future) :
    x ∈ D.region :=
  let ⟨w, hw, hmin⟩ := h
  D.mem_region_of_isMin x hx w hw hmin

/-- A point that is not kept is deep. -/
theorem isKept_or_isDeep {x : Space} (hx : x ∈ future) : D.IsKept x ∨ D.IsDeep x := by
  obtain ⟨a, ha⟩ := S.exists_isMin hx
  by_cases h : a ∈ D.outer
  exacts [.inl ⟨a, h, ha⟩, .inr ⟨a, h, ha⟩]

/-- The ray of a point of a ray with the same foot is that ray. -/
theorem ray_ray {x : Space} {c : ℝ} (hb : D.base (D.ray x c) = D.base x) (d : ℝ) :
    D.ray (D.ray x c) d = D.ray x (c * d) := by
  rw [ray, hb, ray, ray, add_sub_cancel_left, smul_smul, mul_comm]

/-- Rays lie in the region, with one foot, below any of their points in it with that foot. -/
theorem ray_mem_region {x : Space} {c d : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c)
    (hc : D.ray x c ∈ D.region) (hb : D.base (D.ray x c) = D.base x) :
    D.ray x d ∈ D.region ∧ D.base (D.ray x d) = D.base x := by
  rcases (hd.trans hdc).eq_or_lt with rfl | hc0
  · rw [le_antisymm hdc hd]
    exact ⟨hc, hb⟩
  have hI : d / c ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hd hc0.le, (div_le_one hc0).2 hdc⟩
  have e : D.ray (D.ray x c) (d / c) = D.ray x d := by
    rw [D.ray_ray hb, mul_div_cancel₀ _ hc0.ne']
  constructor
  · have := D.segment_mem_region _ hc _ hI
    change D.ray (D.ray x c) (d / c) ∈ D.region at this
    rwa [e] at this
  · have := D.base_segment _ hc _ hI
    change D.base (D.ray (D.ray x c) (d / c)) = D.base (D.ray x c) at this
    rwa [e, hb] at this

/-- A deep point of a ray is not beyond a kept one. -/
theorem le_of_isKept_of_isDeep {x : Space} (hx : x ∈ D.region) (hk : D.IsKept x) {c : ℝ}
    (hc : 0 ≤ c) (hcx : D.ray x c ∈ D.region) (hb : D.base (D.ray x c) = D.base x)
    (hd : D.IsDeep (D.ray x c)) : c ≤ 1 := by
  obtain ⟨q, hq, hqmin⟩ := hk
  obtain ⟨w, hw, hwmin⟩ := hd
  have hlt := D.value_lt x hx q hq hqmin c hc hcx hb w hw hwmin
  have h1 : S.value q (D.ray x 1) ≤ S.value w (D.ray x 1) := by simpa using hqmin w
  have h2 : S.value w (D.ray x c) ≤ S.value q (D.ray x c) := hwmin q
  simp only [D.value_ray] at h1 h2
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_left hlt (sub_pos.2 h)]

/-- **One mixed point on each ray.** -/
theorem eq_one_of_mixed {x : Space} (hx : x ∈ D.region) (hk : D.IsKept x) (hd : D.IsDeep x)
    {c : ℝ} (hc : 0 < c) (hcx : D.ray x c ∈ D.region) (hb : D.base (D.ray x c) = D.base x)
    (hck : D.IsKept (D.ray x c)) (hcd : D.IsDeep (D.ray x c)) : c = 1 := by
  refine le_antisymm (D.le_of_isKept_of_isDeep hx hk hc.le hcx hb hcd) ?_
  have e : D.ray (D.ray x c) c⁻¹ = x := by
    rw [D.ray_ray hb, mul_inv_cancel₀ hc.ne', D.ray_one]
  have h := D.le_of_isKept_of_isDeep hcx hck (inv_nonneg.2 hc.le)
    (by rw [e]; exact hx) (by rw [e]; exact hb.symm) (by rw [e]; exact hd)
  exact (inv_le_one₀ hc).1 h

/-- Beyond a kept point of a ray all minimisers are outer. -/
theorem not_isDeep_of_lt {x : Space} (hx : x ∈ D.region) (hk : D.IsKept x) {c : ℝ} (hc : 1 < c)
    (hcx : D.ray x c ∈ D.region) (hb : D.base (D.ray x c) = D.base x) :
    ¬ D.IsDeep (D.ray x c) := fun h =>
  (D.le_of_isKept_of_isDeep hx hk (by linarith) hcx hb h).not_gt hc

/-- Kept points are off the axes. -/
theorem base_ne_of_isKept {x : Space} (hx : x ∈ D.region) (hk : D.IsKept x) : D.base x ≠ x :=
  fun h => let ⟨q, hq, hmin⟩ := hk; D.not_isMin_of_base_eq x hx h q hq hmin

/-- Near a point that is not kept no point is kept. -/
theorem eventually_not_isKept {x : Space} (hx : x ∈ future) (h : ¬ D.IsKept x) :
    ∀ᶠ y in 𝓝 x, ¬ D.IsKept y := by
  filter_upwards [S.eventually_minimisers_subset hx, isOpen_future.mem_nhds hx] with y hy hyf hk
  obtain ⟨q, hq, hmin⟩ := hk
  exact h ⟨q, hq, (S.mem_minimisers hx).1 (hy ((S.mem_minimisers hyf).2 hmin))⟩

/-- **The ray of a point that is not kept meets the mixed points** beyond it, unless the point is
on its axis. -/
theorem exists_mixed_ray {x : Space} (hx : x ∈ D.region) (hk : ¬ D.IsKept x) (hne : D.base x ≠ x) :
    ∃ c : ℝ, 1 < c ∧ D.ray x c ∈ D.region ∧ D.base (D.ray x c) = D.base x ∧
      D.IsKept (D.ray x c) ∧ D.IsDeep (D.ray x c) := by
  obtain ⟨c₀, hc₀, hmem, hb₀, hkc⟩ := D.exists_isMin_outer x hx hne
  change D.ray x c₀ ∈ D.region at hmem
  change D.base (D.ray x c₀) = D.base x at hb₀
  change D.IsKept (D.ray x c₀) at hkc
  have hdeep : D.IsDeep x := (D.isKept_or_isDeep (D.region_subset hx)).resolve_left hk
  have h1 : 1 < c₀ := by
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact hk (by simpa using hkc)
    · have e : D.ray (D.ray x c₀) c₀⁻¹ = x := by
        rw [D.ray_ray hb₀, mul_inv_cancel₀ hc₀.ne', D.ray_one]
      have h := D.le_of_isKept_of_isDeep hmem hkc (inv_nonneg.2 hc₀.le)
        (by rw [e]; exact hx) (by rw [e]; exact hb₀.symm) (by rw [e]; exact hdeep)
      exact hlt.not_ge ((inv_le_one₀ hc₀).1 h)
  have hmem' : ∀ d ∈ Icc 1 c₀, D.ray x d ∈ D.region := fun d hd =>
    (D.ray_mem_region (by linarith [hd.1]) hd.2 hmem hb₀).1
  have hcont : Continuous (D.ray x) := by unfold ray; fun_prop
  set T := Icc 1 c₀ ∩ {d | D.IsKept (D.ray x d)} with hT
  have hclosed : IsClosed T := by
    refine isClosed_of_closure_subset fun d hd => ?_
    have hdI : d ∈ Icc 1 c₀ :=
      isClosed_Icc.closure_subset_iff.2 subset_rfl (closure_mono inter_subset_left hd)
    refine ⟨hdI, by_contra fun hn => ?_⟩
    obtain ⟨d', h, h'⟩ := mem_closure_iff_nhds.1 hd _ (hcont.continuousAt.eventually
      (D.eventually_not_isKept (D.region_subset (hmem' d hdI)) hn))
    exact h h'.2
  obtain ⟨⟨hc1, hc0⟩, hkept⟩ :=
    hclosed.csInf_mem ⟨c₀, ⟨h1.le, le_rfl⟩, hkc⟩ ⟨1, fun d hd => hd.1.1⟩
  set c := sInf T
  have hlt : 1 < c := hc1.lt_of_ne fun h => hk (by simpa [← h] using hkept)
  refine ⟨c, hlt, hmem' c ⟨hc1, hc0⟩, (D.ray_mem_region (by linarith) hc0 hmem hb₀).2, hkept,
    by_contra fun hnd => ?_⟩
  have hf := D.region_subset (hmem' c ⟨hc1, hc0⟩)
  have hev : ∀ᶠ d in 𝓝[<] c, D.IsKept (D.ray x d) ∧ 1 < d := by
    refine ((hcont.continuousAt.eventually ((S.eventually_minimisers_subset hf).and
      (isOpen_future.mem_nhds hf))).filter_mono nhdsWithin_le_nhds |>.and
      ((eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds)).mono ?_
    rintro d ⟨⟨hsub, hdf⟩, hd1⟩
    refine ⟨?_, hd1⟩
    obtain ⟨a, ha⟩ := S.exists_isMin hdf
    have := (S.mem_minimisers hf).1 (hsub ((S.mem_minimisers hdf).2 ha))
    exact ⟨a, by_contra fun h => hnd ⟨a, h, this⟩, ha⟩
  obtain ⟨d, ⟨hdk, hd1⟩, hdc⟩ := (hev.and self_mem_nhdsWithin).exists
  have hdc' : d < c := hdc
  exact hdc'.not_ge (csInf_le ⟨1, fun e he => he.1.1⟩ ⟨⟨hd1.le, hdc'.le.trans hc0⟩, hdk⟩)

/-- The minimisers of a point with both kinds form a mixed set. -/
theorem isMixed_minimisers {x : Space} (hx : x ∈ future) (hk : D.IsKept x) (hd : D.IsDeep x) :
    D.IsMixed (S.minimisers x) :=
  let ⟨q, hq, hqm⟩ := hk
  let ⟨w, hw, hwm⟩ := hd
  ⟨⟨q, (S.mem_minimisers hx).2 hqm, hq⟩, w, (S.mem_minimisers hx).2 hwm, hw⟩

/-- A mixed set has several members. -/
theorem IsMixed.one_lt_card {D : Drilling ρ} {A : Finset ι} (h : D.IsMixed A) : 1 < A.card :=
  let ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩ := h
  Finset.one_lt_card.2 ⟨q, hq, w, hw, fun e => hwo (e ▸ hqo)⟩

/-- A kind of minimiser is invariant under the group. -/
theorem isKept_rep {g : G} {x : Space} : D.IsKept (ρ.rep g x) ↔ D.IsKept x := by
  constructor
  · rintro ⟨q, hq, hmin⟩
    refine ⟨g⁻¹ • q, (D.smul_mem_outer _ _).2 hq, fun t => ?_⟩
    have := hmin (g • t)
    rwa [← smul_inv_smul g q, ρ.value_rep, ρ.value_rep] at this
  · rintro ⟨q, hq, hmin⟩
    refine ⟨g • q, (D.smul_mem_outer _ _).2 hq, fun t => ?_⟩
    rw [ρ.value_rep, ← smul_inv_smul g t, ρ.value_rep]
    exact hmin _

/-- The rays are equivariant. -/
theorem ray_rep (g : G) {x : Space} (hx : x ∈ D.region) (c : ℝ) :
    D.ray (ρ.rep g x) c = ρ.rep g (D.ray x c) := by
  simp [ray, D.base_rep g x hx]

end Drilling

end Hyperbolic.SiteCells.Sites.Action
