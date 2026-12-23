/-
The boundary map of a Borel–Anosov representation.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.LimitFlag
import Canon.FurtherNotions.AnosovFlow.GromovBoundary

/-!
# The boundary map

Let the singular values of a representation of a word-hyperbolic group separate linearly in the word
length.  Its limit flags along geodesic rays are a continuous equivariant map from the boundary of
the group to the flags.

## Main definitions

* `FurtherNotions.FlowSpace.boundaryFlag ρ`: this map.

## Main results

* `FurtherNotions.FlowSpace.continuous_boundaryFlag`
* `FurtherNotions.FlowSpace.boundaryFlag_smul`
-/

open Matrix FockGoncharov Topology Filter
open SimpleGraph (mulCayley connected_mulCayley)
open scoped MatrixGroups Matrix.Norms.L2Operator

namespace FurtherNotions.FlowSpace

variable {G : Type*} [Group G] {S : Set G} {m : ℕ} {ρ : G →* RealPGL m}

/-! ### Geodesic rays -/

theorem wordLength_inv_mul (hS : Subgroup.closure S = ⊤) (g h : G) :
    wordLength S (g⁻¹ * h) = (mulCayley S).dist g h := by
  rw [← dist_one_eq_wordLength hS, SimpleGraph.dist_mulCayley_eq_dist_one hS g h]

theorem dist_ray_of_le (hS : Subgroup.closure S = ⊤) (r : GeodesicRay S) {i j : ℕ} (h : i ≤ j) :
    (mulCayley S).dist (r.1 i) (r.1 j) = j - i := by
  have h1 := r.2 i (j - i)
  rwa [wordLength_inv_mul hS, Nat.add_sub_cancel' h] at h1

theorem le_dist_ray (hS : Subgroup.closure S = ⊤) (r : GeodesicRay S) (i : ℕ) :
    i ≤ (mulCayley S).dist 1 (r.1 i) + (mulCayley S).dist 1 (r.1 0) := by
  have h1 := dist_ray_of_le hS r i.zero_le
  have h2 := (connected_mulCayley hS).dist_triangle (u := r.1 0) (v := 1) (w := r.1 i)
  rw [SimpleGraph.dist_comm (u := r.1 0) (v := 1)] at h2
  omega

/-- Two rays that stay close to each other go to infinity together. -/
theorem goTogether_ray (hS : Subgroup.closure S = ⊤) {r r' : GeodesicRay S} {C : ℕ}
    (h : ∀ n, wordLength S ((r.1 n)⁻¹ * r'.1 n) ≤ C) :
    GoTogether S (atTop.map r.1) (atTop.map r'.1) := fun N => by
  rw [prod_map_map_eq, eventually_map]
  have hc := connected_mulCayley hS
  have hn := eventually_ge_atTop (N + C + (mulCayley S).dist 1 (r.1 0))
  filter_upwards [hn.prod_mk hn] with q hq
  have h1 := le_dist_ray hS r q.1
  have h2 := le_dist_ray hS r q.2
  have h3 := h q.2
  rw [wordLength_inv_mul hS] at h3
  have h4 := hc.dist_triangle (u := r.1 q.1) (v := r.1 q.2) (w := r'.1 q.2)
  have h5 := hc.dist_triangle (u := 1) (v := r'.1 q.2) (w := r.1 q.2)
  rw [SimpleGraph.dist_comm (u := r'.1 q.2)] at h5
  rcases le_total q.1 q.2 with h6 | h6
  · have h7 := dist_ray_of_le hS r h6
    show 2 * N + (mulCayley S).dist (r.1 q.1) (r'.1 q.2) ≤ (mulCayley S).dist 1 (r.1 q.1) +
      (mulCayley S).dist 1 (r'.1 q.2)
    omega
  · have h7 := dist_ray_of_le hS r h6
    rw [SimpleGraph.dist_comm] at h7
    show 2 * N + (mulCayley S).dist (r.1 q.1) (r'.1 q.2) ≤ (mulCayley S).dist 1 (r.1 q.1) +
      (mulCayley S).dist 1 (r'.1 q.2)
    omega

theorem goTogether_ray_self (hS : Subgroup.closure S = ⊤) (r : GeodesicRay S) :
    GoTogether S (atTop.map r.1) (atTop.map r.1) :=
  goTogether_ray hS (C := 0) fun n => by rw [wordLength_inv_mul hS, SimpleGraph.dist_self]

/-- Elements that go to infinity near a ray go to its end. -/
theorem goTogether_of_near_ray (hS : Subgroup.closure S = ⊤) {r : GeodesicRay S} {c : ℕ → G}
    {L : ℕ} (hc : Tendsto (fun n => (mulCayley S).dist 1 (c n)) atTop atTop)
    (h : ∀ n, ∃ k, (mulCayley S).dist (c n) (r.1 k) ≤ L) :
    GoTogether S (atTop.map c) (atTop.map r.1) := fun N => by
  rw [prod_map_map_eq, eventually_map]
  have hc' := connected_mulCayley hS
  filter_upwards [(hc.eventually_ge_atTop (N + 2 * L + 2 * (mulCayley S).dist 1 (r.1 0))).prod_mk
    (eventually_ge_atTop (N + L + (mulCayley S).dist 1 (r.1 0)))] with q hq
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨k, hk⟩ := h q.1
  have h3 := le_dist_ray hS r k
  have h4 := le_dist_ray hS r q.2
  have h5 := hc'.dist_triangle (u := c q.1) (v := r.1 k) (w := r.1 q.2)
  have h6 := hc'.dist_triangle (u := 1) (v := c q.1) (w := r.1 k)
  have h7 := hc'.dist_triangle (u := 1) (v := r.1 k) (w := c q.1)
  have h8 := hc'.dist_triangle (u := 1) (v := r.1 0) (w := r.1 k)
  have h9 := dist_ray_of_le hS r k.zero_le
  rw [SimpleGraph.dist_comm (u := r.1 k)] at h7
  show 2 * N + (mulCayley S).dist (c q.1) (r.1 q.2) ≤ (mulCayley S).dist 1 (c q.1) +
    (mulCayley S).dist 1 (r.1 q.2)
  rcases le_total k q.2 with h10 | h10
  · have h11 := dist_ray_of_le hS r h10
    omega
  · have h11 := dist_ray_of_le hS r h10
    rw [SimpleGraph.dist_comm] at h11
    omega

/-! ### The map -/

/-- The limit flags along the rays: the **boundary map** of a Borel–Anosov representation. -/
noncomputable def boundaryFlag (S : Set G) (ρ : G →* RealPGL m) (x : GromovBoundary S) :
    RealFlag m :=
  chainFlag (limitProj ρ (atTop.map (Quot.out x).1))

theorem boundaryFlag_mk (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ)
    (r : GeodesicRay S) :
    boundaryFlag S ρ (Quot.mk _ r) = chainFlag (limitProj ρ (atTop.map r.1)) := by
  let f : GromovBoundary S → ℕ → Matrix (Fin m) (Fin m) ℝ :=
    Quot.lift (fun r => limitProj ρ (atTop.map r.1)) fun r r' ⟨_, hC⟩ =>
      (goTogether_ray_self h.2.1 r).limitProj_eq hG h (goTogether_ray_self h.2.1 r')
        (goTogether_ray h.2.1 hC)
  exact congrArg chainFlag (congrArg f (Quot.out_eq (Quot.mk _ r)))

/-- **The boundary map is continuous.** -/
theorem continuous_boundaryFlag (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) :
    Continuous (boundaryFlag S ρ) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨c, K, hc, -, H⟩ := exists_norm_limitProj_sub_le hG h
  have h1 : ∀ p, Continuous fun r : GeodesicRay S => limitProj ρ (atTop.map r.1) p := fun p => by
    refine continuous_iff_continuousAt.2 fun r₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := ((tendsto_exp_neg_mul hc K).eventually_lt_const hε).exists
    -- the rays that agree with `r₀` for a long time
    have h2 : ∀ n, ∀ᶠ r : GeodesicRay S in 𝓝 r₀, r.1 n = r₀.1 n := fun n =>
      ((continuous_apply n).comp continuous_induced_dom).continuousAt.eventually
        ((isOpen_discrete {r₀.1 n}).mem_nhds rfl)
    filter_upwards [h2 0, h2 (N + (mulCayley S).dist 1 (r₀.1 0))] with r hr0 hr
    rw [dist_eq_norm]
    refine (H _ _ (goTogether_ray_self h.2.1 r₀) (goTogether_ray_self h.2.1 r) N ?_ p).trans_lt hN
    rw [prod_map_map_eq, frequently_map]
    refine Eventually.frequently ?_
    have hn := eventually_ge_atTop (N + (mulCayley S).dist 1 (r₀.1 0))
    filter_upwards [hn.prod_mk hn] with q hq
    have h3 := dist_ray_of_le h.2.1 r₀ hq.1
    have h4 := dist_ray_of_le h.2.1 r hq.2
    have h5 := (connected_mulCayley h.2.1).dist_triangle (u := r₀.1 q.1)
      (v := r₀.1 (N + (mulCayley S).dist 1 (r₀.1 0))) (w := r.1 q.2)
    have h6 := le_dist_ray h.2.1 r₀ q.1
    have h7 := le_dist_ray h.2.1 r q.2
    rw [hr] at h4
    rw [hr0] at h7
    rw [SimpleGraph.dist_comm] at h3
    have hq1 : _ ≤ q.1 := hq.1
    have hq2 : _ ≤ q.2 := hq.2
    show 2 * N + (mulCayley S).dist (r₀.1 q.1) (r.1 q.2) ≤ (mulCayley S).dist 1 (r₀.1 q.1) +
      (mulCayley S).dist 1 (r.1 q.2)
    omega
  have h2 := continuous_lineFlag (fun r : GeodesicRay S => (isProjChain_limitProj hG h
    (goTogether_ray_self h.2.1 r)).isLineSplitting) fun i => (h1 _).sub (h1 _)
  exact isQuotientMap_quot_mk.continuous_iff.2 (h2.congr fun r => (boundaryFlag_mk hG h r).symm)

/-- **The boundary map is equivariant.** -/
theorem boundaryFlag_smul (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) {g : G}
    {A : GL (Fin m) ℝ} (hA : (A : RealPGL m) = ρ g) (x : GromovBoundary S) :
    boundaryFlag S ρ (g • x) = A • boundaryFlag S ρ x := by
  induction x using Quot.ind with
  | mk r =>
    have h1 := chainFlag_limitProj_map_mul hG h (goTogether_ray_self h.2.1 r) hA
    rw [Filter.map_map] at h1
    rw [boundaryFlag_mk hG h, ← h1]
    exact boundaryFlag_mk hG h (g • r)

end FurtherNotions.FlowSpace
