/-
The Gromov boundary in the compactification of a hyperbolic group.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.BoundarySequences
import Canon.FurtherNotions.AnosovFlow.GromovBoundary
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The Gromov boundary by rays

The geodesic rays of a word-hyperbolic group, up to bounded distance, are the common limit points of
the two copies of the group in a compact metric space, as topological spaces with an action of the
group.

## Main results

* `FurtherNotions.FlowSpace.IsTwinCompactification.exists_homeomorph`
-/

open Set Filter Topology FockGoncharov
open Metric.FourPoint

namespace FurtherNotions.FlowSpace

section Topology

variable {G : Type*} [Group G] {S : Set G}

/-- Nearby rays agree at each time. -/
theorem eventually_eq_ray (r : GeodesicRay S) (i : ℕ) : ∀ᶠ r' in 𝓝 r, r'.1 i = r.1 i := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h1 : Continuous fun r : GeodesicRay S => r.1 i :=
    (continuous_apply i).comp continuous_induced_dom
  exact (h1.tendsto r).eventually (p := (· = r.1 i)) (mem_nhds_discrete.2 rfl)

/-- The rays from `1` are a compact space. -/
theorem isCompact_ray (hfin : ∀ n, {g : G | wordLength S g ≤ n}.Finite) :
    IsCompact {r : GeodesicRay S | r.1 0 = 1} := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h1 : IsInducing fun r : GeodesicRay S => r.1 := ⟨rfl⟩
  have hcont (P : G → G → Prop) (i j : ℕ) : IsClosed {f : ℕ → G | P (f i) (f j)} := by
    have h : Continuous fun f : ℕ → G => (f i, f j) := by fun_prop
    exact (isClosed_discrete {x : G × G | P x.1 x.2}).preimage h
  rw [h1.isCompact_iff]
  refine (isCompact_univ_pi fun i => (hfin i).isCompact).of_isClosed_subset (?_ : IsClosed _) ?_
  · convert (hcont (fun x _ => x = 1) 0 0).inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      hcont (fun x y => wordLength S (x⁻¹ * y) = j) i (i + j)) using 1
    ext f
    simp [GeodesicRay, and_comm]
  · rintro _ ⟨r, hr, rfl⟩ i -
    have := r.2 0 i
    rw [show r.1 0 = 1 from hr, inv_one, one_mul, zero_add] at this
    exact this.le

end Topology

variable {G : Type*} [Group G] [PseudoMetricSpace G] {S : Set G} {δ : ℝ}

theorem dist_ray (hd : ∀ g h : G, dist g h = wordLength S (g⁻¹ * h)) (r : GeodesicRay S) (i j : ℕ) :
    dist (r.1 i) (r.1 j) = |(i : ℝ) - j| := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, abs_sub_comm, this j i (le_of_not_ge hij)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [hd, r.2, Nat.cast_add, sub_add_cancel_left, abs_neg, Nat.abs_cast]

/-- Two rays that are close at the time `N` have a product of almost `N`. -/
theorem le_product_ray (hd : ∀ g h : G, dist g h = wordLength S (g⁻¹ * h)) (r r' : GeodesicRay S)
    {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) :
    N - (dist 1 (r.1 0) + dist 1 (r'.1 0) + dist (r.1 N) (r'.1 N)) / 2 ≤
      product 1 (r.1 m) (r'.1 n) := by
  have h1 := dist_triangle (r.1 0) 1 (r.1 m)
  have h2 := dist_triangle (r'.1 0) 1 (r'.1 n)
  have h3 := dist_triangle4 (r.1 m) (r.1 N) (r'.1 N) (r'.1 n)
  have hm' : (N : ℝ) ≤ m := Nat.cast_le.2 hm
  have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
  rw [dist_ray hd, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast, dist_comm _ 1] at h1 h2
  rw [dist_ray hd, dist_ray hd, abs_of_nonneg (sub_nonneg.2 hm'), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hn')] at h3
  rw [product]
  linarith

/-- Rays at a bounded distance have products that tend to infinity. -/
theorem tendsto_product_ray (hd : ∀ g h : G, dist g h = wordLength S (g⁻¹ * h))
    (r r' : GeodesicRay S) {C : ℝ} (hC : ∀ n, dist (r.1 n) (r'.1 n) ≤ C) :
    Tendsto (fun p : ℕ × ℕ => product 1 (r.1 p.1) (r'.1 p.2)) (atTop ×ˢ atTop) atTop := by
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (a + (dist 1 (r.1 0) + dist 1 (r'.1 0) + C) / 2)
  filter_upwards [prod_mem_prod (Ici_mem_atTop N) (Ici_mem_atTop N)] with p hp
  have := le_product_ray hd r r' hp.1 hp.2
  linarith [hC N]

namespace IsTwinCompactification

variable {Z : Type*} [MetricSpace Z] [MulAction G Z] {ι κ : G → Z}

/-- The limit of a ray. -/
theorem exists_tendsto_ray [CompactSpace Z] (hZ : IsTwinCompactification ι κ)
    (hd : ∀ g h : G, dist g h = wordLength S (g⁻¹ * h)) (r : GeodesicRay S) :
    ∃ z ∈ boundary ι κ, Tendsto (ι ∘ r.1) atTop (𝓝 z) ∧ Tendsto (κ ∘ r.1) atTop (𝓝 z) :=
  hZ.exists_tendsto (tendsto_product_ray hd r r fun _ => (dist_self _).le)

/-- Rays with the same limit are at a bounded distance. -/
theorem exists_dist_le_ray (hZ : IsTwinCompactification ι κ) (hG : IsHyperbolicMetric G δ)
    (hd : ∀ g h : G, dist g h = wordLength S (g⁻¹ * h)) {r r' : GeodesicRay S} {z : Z}
    (hr : Tendsto (ι ∘ r.1) atTop (𝓝 z)) (hr' : Tendsto (κ ∘ r'.1) atTop (𝓝 z)) :
    ∃ C : ℝ, ∀ n, dist (r.1 n) (r'.1 n) ≤ C := by
  have h := (hZ.tendsto_product hr hr').eventually_ge_atTop
  refine ⟨4 * dist 1 (r.1 0) + 4 * dist 1 (r'.1 0) + 2 * δ, fun i => ?_⟩
  obtain ⟨⟨m, n⟩, h1, h2⟩ := ((h i).and (prod_mem_prod (Ici_mem_atTop i) (Ici_mem_atTop i))).exists
  have h3 := le_product_ray hd r r le_rfl h2.1
  have h4 := le_product_ray hd r' r' h2.2 le_rfl
  have h5 := min_product_le hG.fourPoint 1 (r.1 i) (r.1 m) (r'.1 n)
  have h6 := min_product_le hG.fourPoint 1 (r.1 i) (r'.1 n) (r'.1 i)
  have h7 := dist_triangle 1 (r.1 0) (r.1 i)
  have h8 := dist_triangle 1 (r'.1 0) (r'.1 i)
  have h9 : 2 * product 1 (r.1 i) (r'.1 i) =
      dist 1 (r.1 i) + dist 1 (r'.1 i) - dist (r.1 i) (r'.1 i) := by rw [product]; ring
  rw [dist_ray hd, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at h7 h8
  rw [dist_self] at h3 h4
  have h0 := dist_nonneg (x := (1 : G)) (y := r.1 0)
  have h0' := dist_nonneg (x := (1 : G)) (y := r'.1 0)
  have hδ := delta_nonneg hG.fourPoint (1 : G)
  rcases min_le_iff.1 h5 with h5 | h5 <;> rcases min_le_iff.1 h6 with h6 | h6 <;> linarith

/-- Every boundary point is the limit of a ray from `1`. -/
theorem exists_ray [CompactSpace Z] (hZ : IsTwinCompactification ι κ) (hG : IsHyperbolicMetric G δ)
    (hd : ∀ g h : G, dist g h = wordLength S (g⁻¹ * h)) {z : Z} (hz : z ∈ boundary ι κ) :
    ∃ r : GeodesicRay S, r.1 0 = 1 ∧ Tendsto (ι ∘ r.1) atTop (𝓝 z) := by
  obtain ⟨x, hx, -, hxz⟩ := hZ.exists_seq hG hz
  choose n c h0 hn hc using fun a => hG.exists_segment 1 (x a)
  have h1n (a : ℕ) : dist 1 (x a) = n a := by
    rw [← h0 a, ← hn a, hc a 0 (Nat.zero_le _) _ le_rfl, Nat.cast_zero, zero_sub, abs_neg,
      Nat.abs_cast]
  have hbig (i : ℕ) : ∀ᶠ a in atTop, i ≤ n a := by
    obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.1 (hx.eventually_ge_atTop i)
    filter_upwards [hs, ht] with a ha ha'
    have h1 : (i : ℝ) ≤ product 1 (x a) (x a) := h (mk_mem_prod ha ha')
    have h2 := (h1.trans (product_le_dist 1 (x a) (x a))).trans_eq (h1n a)
    exact_mod_cast h2
  -- the `i`-th points of the segments take one value for most of them
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU {P : ℕ → Prop} (h : ∀ᶠ a in atTop, P a) : ∀ᶠ a in U, P a := Ultrafilter.of_le atTop h
  have h1 (i : ℕ) : ∃ g, ∀ᶠ a in U, c a i = g := by
    have h2 : ∀ᶠ a in U, ∃ g ∈ {g | dist 1 g ≤ i}, c a i = g := by
      filter_upwards [hU (hbig i)] with a ha
      refine ⟨_, ?_, rfl⟩
      show dist 1 (c a i) ≤ i
      rw [← h0 a, hc a 0 (Nat.zero_le _) _ ha, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
    obtain ⟨g, -, hg⟩ := (Ultrafilter.eventually_exists_mem_iff (hG.finite i)).1 h2
    exact ⟨g, hg⟩
  choose r hr using h1
  have hray (i j : ℕ) : dist (r i) (r j) = |(i : ℝ) - j| := by
    obtain ⟨a, h2, h3, h4, h5⟩ :=
      ((hr i).and ((hr j).and ((hU (hbig i)).and (hU (hbig j))))).exists
    rw [← h2, ← h3, hc a i h4 j h5]
  let R : GeodesicRay S := ⟨r, fun i j => by
    have := hray i (i + j)
    rw [hd, Nat.cast_add, sub_add_cancel_left, abs_neg, Nat.abs_cast] at this
    exact_mod_cast this⟩
  obtain ⟨a, ha⟩ := (hr 0).exists
  obtain ⟨w, -, hw, -⟩ := hZ.exists_tendsto_ray hd R
  refine ⟨R, ha.symm.trans (h0 a), ?_⟩
  suffices w = z by rwa [← this]
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨ρ, hρ⟩ := hZ.exists_dist_le hε
  refine hρ w z atTop U r x hw (hxz.mono_left (Ultrafilter.of_le atTop)) fun h2 => ?_
  obtain ⟨i, h3, h4⟩ := (h2.curry.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop ρ)).exists
  obtain ⟨a, h5, h6, h7⟩ := (h3.and ((hr i).and (hU (hbig i)))).exists
  refine h5 (h4.trans (le_of_eq ?_))
  have h8 := hc a 0 (Nat.zero_le _) i h7
  have h9 := hc a i h7 _ le_rfl
  rw [h0, h6, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at h8
  rw [h6, hn, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h7))] at h9
  rw [product, h8, h9, h1n]
  ring

/-- The Gromov boundary of a hyperbolic group is the boundary in its compactification. -/
theorem exists_homeomorph [CompactSpace Z] [ContinuousConstSMul G Z]
    (hZ : IsTwinCompactification ι κ) (hG : IsHyperbolicMetric G δ)
    (hd : ∀ g h : G, dist g h = wordLength S (g⁻¹ * h)) :
    ∃ Φ : GromovBoundary S ≃ₜ boundary ι κ, (∀ (g : G) x, (Φ (g • x) : Z) = g • (Φ x : Z)) ∧
      ∀ r : GeodesicRay S, Tendsto (ι ∘ r.1) atTop (𝓝 (Φ (Quot.mk _ r))) ∧
        Tendsto (κ ∘ r.1) atTop (𝓝 (Φ (Quot.mk _ r))) := by
  choose f hf hι hκ using hZ.exists_tendsto_ray hd
  have hwell (r r' : GeodesicRay S) (h : ∃ C, ∀ n, wordLength S ((r.1 n)⁻¹ * r'.1 n) ≤ C) :
      (⟨f r, hf r⟩ : boundary ι κ) = ⟨f r', hf r'⟩ := by
    obtain ⟨C, hC⟩ := h
    exact Subtype.ext (hZ.eq_of_tendsto_product (tendsto_product_ray hd r r' (C := C) fun n => by
      rw [hd]; exact_mod_cast hC n) (hι r) (hκ r'))
  let F : GromovBoundary S → boundary ι κ := Quot.lift (fun r => ⟨f r, hf r⟩) hwell
  have hinj : Function.Injective F := by
    rintro ⟨r⟩ ⟨r'⟩ h
    have h1 : f r = f r' := congrArg Subtype.val h
    obtain ⟨C, hC⟩ := hZ.exists_dist_le_ray hG hd (hι r) (h1 ▸ hκ r')
    refine Quot.sound ⟨⌊C⌋₊, fun n => Nat.le_floor ?_⟩
    rw [← hd]
    exact hC n
  have hsurj (z : boundary ι κ) : ∃ r : GeodesicRay S, r.1 0 = 1 ∧ F (Quot.mk _ r) = z := by
    obtain ⟨r, h0, hr⟩ := hZ.exists_ray hG hd z.2
    exact ⟨r, h0, Subtype.ext (tendsto_nhds_unique (hι r) hr)⟩
  have hcont : Continuous F := by
    refine continuous_quot_lift _ ?_
    refine continuous_iff_continuousAt.2 fun r => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨ρ, hρ⟩ := hZ.exists_dist_le (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_ge (ρ + dist 1 (r.1 0))
    filter_upwards [eventually_eq_ray r 0, eventually_eq_ray r N] with r' h0 h1
    refine (hρ _ _ atTop atTop _ _ (hι r') (hκ r) (Eventually.frequently ?_)).trans_lt
      (half_lt_self hε)
    filter_upwards [prod_mem_prod (Ici_mem_atTop N) (Ici_mem_atTop N)] with p hp
    have := le_product_ray hd r' r hp.1 hp.2
    rw [h0, h1, dist_self] at this
    linarith
  have hcomp : CompactSpace (GromovBoundary S) := by
    have h1 := (isCompact_ray (S := S) fun n => (hG.finite n).subset fun g hg => by
      show dist 1 g ≤ n
      rw [hd, inv_one, one_mul]
      exact_mod_cast hg).image (continuous_quot_mk (r := fun r r' : GeodesicRay S =>
        ∃ C, ∀ n, wordLength S ((r.1 n)⁻¹ * r'.1 n) ≤ C))
    refine ⟨h1.of_isClosed_subset isClosed_univ fun x _ => ?_⟩
    obtain ⟨r, h0, hr⟩ := hsurj (F x)
    exact ⟨r, h0, hinj hr⟩
  let Φ : GromovBoundary S ≃ₜ boundary ι κ := hcont.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F ⟨hinj, fun z => let ⟨r, _, h⟩ := hsurj z; ⟨Quot.mk _ r, h⟩⟩)
  refine ⟨Φ, fun g x => ?_, fun r => ⟨hι r, hκ r⟩⟩
  induction x using Quot.ind with
  | mk r =>
    refine tendsto_nhds_unique (hι (g • r))
      (((continuous_const_smul g).tendsto _).comp (hι r) |>.congr fun n => ?_)
    exact (hZ.left_mul g (r.1 n)).symm

end IsTwinCompactification

end FurtherNotions.FlowSpace
