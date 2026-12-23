/-
A map of the model that is exact at the joints.
-/
import Canon.Lemmas.Knot.RectSurface.Rail
import Canon.Lemmas.Knot.RectSurface.Surface.Bump
import Canon.Lemmas.Knot.RectSurface.Surface.Joint

/-!
# Sign framed data made exact at the joints

The normal field of sign framed rectilinear data can be turned near every joint into the
horizontal field of the exact form, and the map realising it can be changed without changing its
derivatives along the spine so that it is exact near the joints
(`Knot.SpineModel.exists_exact`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail}

/-- The vector of the exact form at the joint `i` of the circle `k`. -/
def jointVec (a : ℕ → ℝ) (d : SpineData) (r : ℕ → Rail) (k : ℕ) (i : ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  (jointSpeed a k ((r k).τ i))⁻¹ • !₂[d.ν k ((r k).τ i) 0, d.ν k ((r k).τ i) 1, 0]

theorem jointSpeed_add_int_mul (a : ℕ → ℝ) (k : ℕ) (θ : ℝ) (n : ℤ) :
    jointSpeed a k (θ + n * (2 * π)) = jointSpeed a k θ := by
  rw [jointSpeed, jointSpeed, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- The times of a rail are those of one period, shifted. -/
theorem Rail.IsRailOf.exists_period_eq {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : r.IsRailOf c) (i : ℤ) :
    ∃ i₀ ∈ Finset.range (2 * r.m), ∃ n : ℤ, i = (i₀ : ℤ) + n * (2 * r.m) ∧
      r.τ i = r.τ i₀ + n * (2 * π) := by
  have hm : (0 : ℤ) < 2 * r.m := by have := h.pos; omega
  refine ⟨(i % (2 * r.m)).toNat, Finset.mem_range.2 (by
      have := Int.emod_lt_of_pos i hm; omega), i / (2 * r.m), ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')]
    linarith [Int.emod_add_mul_ediv i (2 * r.m), mul_comm (i / (2 * r.m : ℤ)) (2 * r.m : ℤ)]
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne'), ← h.period_int]
    congr 1
    linarith [Int.emod_add_mul_ediv i (2 * r.m), mul_comm (i / (2 * r.m : ℤ)) (2 * r.m : ℤ)]

/-- A joint lies outside the windows. -/
theorem IsRectilinear.window_lt (h : IsRectilinear g a δ d r) {k : ℕ} (hk : k < 2 * g) (i : ℤ) :
    (k + 1 < 2 * g → δ < |(loopX a k ((r k).τ i)).re - a (k + 1)|) ∧
      (0 < k → δ < |(loopX a k ((r k).τ i)).re - a k|) := by
  refine ⟨fun hk1 => not_le.1 fun hle => ?_, fun hk0 => not_le.1 fun hle => ?_⟩
  · obtain ⟨q, h1, h2⟩ := h.window_fst k hk1 _ hle
    have e1 := (h.rail k hk).strictMono.lt_iff_lt.1 h1
    have e2 := (h.rail k hk).strictMono.lt_iff_lt.1 h2
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨q, h1, h2⟩ := h.window_snd j hk _ hle
    have e1 := (h.rail (j + 1) hk).strictMono.lt_iff_lt.1 h1
    have e2 := (h.rail (j + 1) hk).strictMono.lt_iff_lt.1 h2
    omega

/-- The radius of the exact zones: everything wanted near the joints holds within twice it. -/
theorem IsRectilinear.exists_radius (hr : IsRoots g a)
    (h : IsRectilinear g a δ d r) (hf : IsSignFramed g d r) :
    ∃ ρ > 0, 2 * ρ < π ∧ ∀ k < 2 * g, ∀ i : ℤ, (4 * ρ < (r k).τ (i + 1) - (r k).τ i) ∧
      ∀ s : ℝ, |s - (r k).τ i| ≤ 2 * ρ →
        (0 < jointSpeed a k s * jointVec a d r k i 0 * d.ν k s 0 ∧
          0 < jointSpeed a k s * jointVec a d r k i 1 * d.ν k s 1) ∧
        ((k + 1 < 2 * g → δ < |(loopX a k s).re - a (k + 1)|) ∧
          (0 < k → δ < |(loopX a k s).re - a k|)) ∧
        loopX a k s ∈ jointDomain a k ∧
        (jointExact a k ((r k).τ i) (d.c k) (jointVec a d r k i) (loopX a k s) = d.c k s ∧
          fderiv ℝ (fun ζ => jointExact a k ((r k).τ i) (d.c k) (jointVec a d r k i)
              (loopX a k ζ)) s =
            tangentMap (deriv (d.c k) s) (jointSpeed a k s • jointVec a d r k i)) := by
  classical
  set P : ℕ → ℤ → ℝ → Prop := fun k i s =>
    (0 < jointSpeed a k s * jointVec a d r k i 0 * d.ν k s 0 ∧
      0 < jointSpeed a k s * jointVec a d r k i 1 * d.ν k s 1) ∧
    ((k + 1 < 2 * g → δ < |(loopX a k s).re - a (k + 1)|) ∧
      (0 < k → δ < |(loopX a k s).re - a k|)) ∧
    loopX a k s ∈ jointDomain a k ∧
    (jointExact a k ((r k).τ i) (d.c k) (jointVec a d r k i) (loopX a k s) = d.c k s ∧
      fderiv ℝ (fun ζ => jointExact a k ((r k).τ i) (d.c k) (jointVec a d r k i)
          (loopX a k ζ)) s =
        tangentMap (deriv (d.c k) s) (jointSpeed a k s • jointVec a d r k i)) with hP
  have hev : ∀ k < 2 * g, ∀ i, ∀ᶠ s in 𝓝 ((r k).τ i), P k i s := by
    intro k hk i
    have hsin : Real.sin ((r k).τ i) ≠ 0 := fun h0 => by
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
      exact h.joint_ne k hk i n hn.symm
    have hjt := eventually_jointTime hr hk hsin
    have hν : d.ν k ((r k).τ i) 0 ≠ 0 ∧ d.ν k ((r k).τ i) 1 ≠ 0 := by
      rcases Int.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [← two_mul]
        refine ⟨hf.vertical k hk q _ (left_mem_Icc.2 ((h.rail k hk).strictMono.monotone (by omega))),
          hf.horizontal k hk (q - 1) _ ?_⟩
        rw [show 2 * q = 2 * (q - 1) + 2 by ring]
        exact right_mem_Icc.2 ((h.rail k hk).strictMono.monotone (by omega))
      · exact ⟨hf.vertical k hk q _ (right_mem_Icc.2 ((h.rail k hk).strictMono.monotone (by omega))),
          hf.horizontal k hk q _ (left_mem_Icc.2 ((h.rail k hk).strictMono.monotone (by omega)))⟩
    have hsp : jointSpeed a k ((r k).τ i) ≠ 0 :=
      jointSpeed_ne_zero hr hk hsin hjt.self_of_nhds.2.2
    have hspc : ContinuousAt (jointSpeed a k) ((r k).τ i) := by
      have hx := hjt.self_of_nhds.2.2
      unfold jointSpeed
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (Real.sqrt_pos.2 ?_).ne'
      nlinarith [hx.1, hx.2]
    have hcoord : ∀ l : Fin 3, ContinuousAt (fun s => d.ν k s l) ((r k).τ i) := fun l =>
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp (h.data.smooth_ν k).continuous).continuousAt
    have hv : jointVec a d r k i 0 = (jointSpeed a k ((r k).τ i))⁻¹ * d.ν k ((r k).τ i) 0 ∧
        jointVec a d r k i 1 = (jointSpeed a k ((r k).τ i))⁻¹ * d.ν k ((r k).τ i) 1 := by
      simp [jointVec]
    have hre : ContinuousAt (fun s : ℝ => (loopX a k s).re) ((r k).τ i) := by
      unfold loopX
      fun_prop
    have h0 : 0 < jointSpeed a k ((r k).τ i) * jointVec a d r k i 0 * d.ν k ((r k).τ i) 0 := by
      rw [hv.1, mul_inv_cancel_left₀ hsp]
      exact mul_self_pos.2 hν.1
    have h1 : 0 < jointSpeed a k ((r k).τ i) * jointVec a d r k i 1 * d.ν k ((r k).τ i) 1 := by
      rw [hv.2, mul_inv_cancel_left₀ hsp]
      exact mul_self_pos.2 hν.2
    obtain ⟨hw1, hw2⟩ := h.window_lt hk i
    filter_upwards [((hspc.mul continuousAt_const).mul (hcoord 0)).eventually (eventually_gt_nhds h0),
      ((hspc.mul continuousAt_const).mul (hcoord 1)).eventually (eventually_gt_nhds h1),
      hjt, hasFDerivAt_jointExact_comp_loop hr hk hsin (h.data.smooth_c k) (jointVec a d r k i),
      (Filter.eventually_all.2 fun hk1 : k + 1 < 2 * g =>
        ((hre.sub continuousAt_const).abs).eventually (eventually_gt_nhds (hw1 hk1))),
      (Filter.eventually_all.2 fun hk0 : 0 < k =>
        ((hre.sub continuousAt_const).abs).eventually (eventually_gt_nhds (hw2 hk0)))]
      with s a0 a1 a2 a3 a4 a5
    exact ⟨⟨a0, a1⟩, ⟨a4, a5⟩, a2.1, a3⟩
  have hall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (2 * g), ∀ i₀ ∈ Finset.range (2 * (r k).m),
      4 * ρ < (r k).τ ((i₀ : ℤ) + 1) - (r k).τ i₀ ∧
        ∀ s, |s - (r k).τ i₀| ≤ 2 * ρ → P k i₀ s := by
    refine (Finset.eventually_all _).2 fun k hk => (Finset.eventually_all _).2 fun i₀ _ => ?_
    have hk' := Finset.mem_range.1 hk
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev k hk' i₀)
    have hgap : 0 < (r k).τ ((i₀ : ℤ) + 1) - (r k).τ i₀ :=
      sub_pos.2 ((h.rail k hk').strictMono (lt_add_one _))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < min (ε / 2)
      (((r k).τ ((i₀ : ℤ) + 1) - (r k).τ i₀) / 4) from lt_min (by positivity) (by positivity)))]
      with ρ hρ
    obtain ⟨hρ1, hρ2⟩ := lt_min_iff.1 (mem_Iio.1 hρ)
    refine ⟨by linarith, fun s hs => hball ?_⟩
    rw [Real.dist_eq]
    linarith
  obtain ⟨ρ, ⟨hρP, hρπ⟩, hρ⟩ := ((hall.and (mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (half_pos Real.pi_pos)))).and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ, by linarith [hρπ], fun k hk i => ?_⟩
  obtain ⟨i₀, hi₀, n, hi, hτ⟩ := (h.rail k hk).exists_period_eq i
  obtain ⟨hgap, hPs⟩ := hρP k (Finset.mem_range.2 hk) i₀ hi₀
  have hτ' : (r k).τ (i + 1) = (r k).τ ((i₀ : ℤ) + 1) + n * (2 * π) := by
    rw [← (h.rail k hk).period_int, hi]
    ring_nf
  refine ⟨by linarith, fun s hs => ?_⟩
  have hs' : |s - n * (2 * π) - (r k).τ i₀| ≤ 2 * ρ := by
    rwa [show s - n * (2 * π) - (r k).τ i₀ = s - (r k).τ i by rw [hτ]; ring]
  have hperν : ∀ (x : ℝ) (m : ℤ), d.ν k (x + m * (2 * π)) = d.ν k x := fun x m => by
    simpa using (h.data.periodic_ν k).int_mul m x
  have hperc : ∀ (x : ℝ) (m : ℤ), d.c k (x + m * (2 * π)) = d.c k x := fun x m => by
    simpa using (h.data.periodic_c k).int_mul m x
  have hvec : jointVec a d r k i = jointVec a d r k i₀ := by
    rw [jointVec, jointVec, hτ, jointSpeed_add_int_mul, hperν]
  have hloop : ∀ ζ : ℂ, loopX a k (ζ + n * (2 * π)) = loopX a k ζ := fun ζ => by
    rw [loopX, loopX, Complex.cos_add_int_mul_two_pi]
  have hexact : jointExact a k ((r k).τ i) (d.c k) (jointVec a d r k i) =
      jointExact a k ((r k).τ i₀) (d.c k) (jointVec a d r k i₀) := by
    funext x
    rw [hvec, jointExact, jointExact]
    congr 1
    rw [hτ, jointTime, jointTime, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
      add_right_comm, hperc]
  obtain ⟨⟨b0, b1⟩, b2, b3, b4, b5⟩ := hPs (s - n * (2 * π)) hs'
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + n * (2 * π) := ⟨s - n * (2 * π), by ring⟩
  simp only [add_sub_cancel_right] at b0 b1 b2 b3 b4 b5
  have hcast : ((s' + n * (2 * π) : ℝ) : ℂ) = (s' : ℂ) + n * (2 * π) := by push_cast; ring
  rw [hexact, hvec, jointSpeed_add_int_mul, hperν, hperc, hcast, hloop]
  refine ⟨⟨b0, b1⟩, b2, b3, b4, ?_⟩
  have hd : deriv (d.c k) (s' + n * (2 * π)) = deriv (d.c k) s' := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f s') (funext fun x => hperc x n)
  rw [hd, ← b5, ← fderiv_comp_add_right]
  simp only [hloop]

/-- The zone of the circle `k` outside the windows. -/
def edgeZone (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) : Set ℝ :=
  {x | (k = 0 ∨ a k + δ ≤ x) ∧ (k + 1 = 2 * g ∨ x ≤ a (k + 1) - δ)}

/-- On the zone of a circle its weight is one and the other weights vanish. -/
theorem weights_of_mem_edgeZone (hr : IsRoots g a) (hδ : IsWindow g a δ) {k : ℕ} (hk : k < 2 * g)
    {x : ℝ} (hx : x ∈ edgeZone g a δ k) :
    edgeWeight g a δ k x = 1 ∧ (∀ l < 2 * g, l ≠ k → edgeWeight g a δ l x = 0) ∧
      ∀ l, l + 1 < 2 * g → vertexWeight g a δ l x = 0 := by
  have hd := hδ.1
  have hlo : ∀ j ≤ k, 0 < j → a j + δ ≤ x := fun j hj hj0 => by
    linarith [hr.le hj hk.le, hx.1.resolve_left (by omega)]
  have hhi : ∀ j, k + 1 ≤ j → j < 2 * g → x ≤ a j - δ := fun j hj hj2 => by
    linarith [hr.le hj hj2.le, hx.2.resolve_left (by omega)]
  refine ⟨?_, fun l hl hlk => edgeWeight_eq_zero hδ fun hmem => ?_, fun l hl => ?_⟩
  · simp only [edgeWeight, leftCut, rightCut]
    split_ifs with h0 h1 h1
    · exact one_mul 1
    · rw [one_mul, Real.smoothTransition.one_of_one_le]
      rw [le_sub_iff_add_le, le_div_iff₀ hd]
      linarith [hhi (k + 1) le_rfl (by omega)]
    · rw [mul_one, Real.smoothTransition.one_of_one_le]
      rw [le_sub_iff_add_le, le_div_iff₀ hd]
      linarith [hlo k le_rfl (by omega)]
    · rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
      · rw [le_sub_iff_add_le, le_div_iff₀ hd]
        linarith [hhi (k + 1) le_rfl (by omega)]
      · rw [le_sub_iff_add_le, le_div_iff₀ hd]
        linarith [hlo k le_rfl (by omega)]
  · rcases hlk.lt_or_gt with hlt | hlt
    · rcases hmem.2 with h2 | h2
      · omega
      · linarith [hlo (l + 1) (by omega) (by omega)]
    · rcases hmem.1 with h1 | h1
      · omega
      · linarith [hhi l (by omega) hl]
  · refine vertexWeight_eq_zero hδ hl ?_
    rcases le_or_gt (l + 1) k with hlt | hlt
    · linarith [hlo (l + 1) hlt (by omega), le_abs_self (x - a (l + 1))]
    · linarith [hhi (l + 1) (by omega) hl, neg_le_abs (x - a (l + 1))]

/-- Near a vertex all weights of circles vanish. -/
theorem edgeWeight_eq_zero_of_abs_lt (hr : IsRoots g a) (hδ : IsWindow g a δ) {k l : ℕ}
    (hk : k + 1 < 2 * g) (hl : l < 2 * g) {x : ℝ} (hx : |x - a (k + 1)| < δ / 2) :
    edgeWeight g a δ l x = 0 := by
  rw [abs_lt] at hx
  refine edgeWeight_eq_zero hδ fun hmem => ?_
  rcases le_or_gt l k with hle | hle
  · rcases hmem.2 with h2 | h2
    · omega
    · linarith [hr.le (show l + 1 ≤ k + 1 by omega) hk.le]
  · rcases hmem.1 with h1 | h1
    · omega
    · linarith [hr.le (show k + 1 ≤ l by omega) hl.le]

/-- The change of the realisation that makes it exact at the joints. -/
def exactChange (g : ℕ) (a : ℕ → ℝ) (δ ρ : ℝ) (d : SpineData) (r : ℕ → Rail)
    (N : ℕ → ℤ → EuclideanSpace ℝ (Fin 3)) (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  ∑ k ∈ Finset.range (2 * g), ∑ i ∈ Finset.range (2 * (r k).m),
    (edgeWeight g a δ k q.1.re * circleBump ρ ((r k).τ i) (eta g a k q)) •
      (jointExact a k ((r k).τ i) (d.c k) (N k i) q.1 - ring (d.c k) (d.ν k) (eta g a k q))

/-- The normal field turned horizontal at the joints. -/
def turnedNormal (g : ℕ) (a : ℕ → ℝ) (ρ : ℝ) (d : SpineData) (r : ℕ → Rail) (k : ℕ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  d.ν k θ + if k < 2 * g then ∑ i ∈ Finset.range (2 * (r k).m),
    circleBump ρ ((r k).τ i) (exp (θ * I)) • (jointSpeed a k θ • jointVec a d r k i - d.ν k θ)
    else 0

/-- At most one bump is positive at a direction. -/
theorem IsRectilinear.eq_of_cos_lt (h : IsRectilinear g a δ d r) {ρ : ℝ} (hρ : 0 < ρ)
    (hρπ : 2 * ρ < π) {k : ℕ} (hk : k < 2 * g)
    (hgap : ∀ i : ℤ, 4 * ρ < (r k).τ (i + 1) - (r k).τ i) {θ : ℝ} {i j : ℕ}
    (hi : i ∈ Finset.range (2 * (r k).m)) (hj : j ∈ Finset.range (2 * (r k).m))
    (h1 : Real.cos (2 * ρ) ≤ Real.cos (θ - (r k).τ i))
    (h2 : Real.cos (2 * ρ) ≤ Real.cos (θ - (r k).τ j)) : i = j := by
  obtain ⟨n, hn⟩ := exists_abs_sub_le_of_cos_le (by linarith) hρπ.le h1
  obtain ⟨m, hm⟩ := exists_abs_sub_le_of_cos_le (by linarith) hρπ.le h2
  rw [sub_sub] at hn hm
  rw [← (h.rail k hk).period_int] at hn hm
  set u : ℤ := (i : ℤ) + n * (2 * (r k).m)
  set v : ℤ := (j : ℤ) + m * (2 * (r k).m)
  have hclose : |(r k).τ u - (r k).τ v| ≤ 4 * ρ := by
    rw [abs_le] at hn hm ⊢
    constructor <;> linarith
  have huv : u = v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hgap u
      have := (h.rail k hk).strictMono.monotone (show u + 1 ≤ v by omega)
      linarith [neg_le_abs ((r k).τ u - (r k).τ v)]
    · have := hgap v
      have := (h.rail k hk).strictMono.monotone (show v + 1 ≤ u by omega)
      linarith [le_abs_self ((r k).τ u - (r k).τ v)]
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  have e : ((i : ℤ) - j) = (m - n) * (2 * (r k).m) := by linarith [huv]
  have hz : m - n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · nlinarith [show (i : ℤ) - j > -(2 * (r k).m : ℤ) by omega]
    · nlinarith [show (i : ℤ) - j < (2 * (r k).m : ℤ) by omega]
  rw [hz, zero_mul] at e
  omega

/-- What is known about the exact form at a time is known at its translates by periods. -/
theorem exact_shift {k : ℕ} {τ : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : Function.Periodic c (2 * π)) (N : EuclideanSpace ℝ (Fin 3)) {θ : ℝ} (n : ℤ)
    (hdom : loopX a k ((θ - n * (2 * π) : ℝ) : ℂ) ∈ jointDomain a k)
    (hval : jointExact a k τ c N (loopX a k ((θ - n * (2 * π) : ℝ) : ℂ)) = c (θ - n * (2 * π)))
    (hder : fderiv ℝ (fun ζ => jointExact a k τ c N (loopX a k ζ)) ((θ - n * (2 * π) : ℝ) : ℂ) =
      tangentMap (deriv c (θ - n * (2 * π))) (jointSpeed a k (θ - n * (2 * π)) • N)) :
    loopX a k θ ∈ jointDomain a k ∧ jointExact a k τ c N (loopX a k θ) = c θ ∧
      fderiv ℝ (fun ζ => jointExact a k τ c N (loopX a k ζ)) θ =
        tangentMap (deriv c θ) (jointSpeed a k θ • N) := by
  have hshift : ∀ ζ : ℂ, loopX a k (ζ + (-n : ℤ) * (2 * π)) = loopX a k ζ := fun ζ => by
    rw [loopX, loopX, Complex.cos_add_int_mul_two_pi]
  have hcast : ((θ - n * (2 * π) : ℝ) : ℂ) = (θ : ℂ) + (-n : ℤ) * (2 * π) := by
    push_cast; ring
  rw [hcast, hshift] at hdom hval
  have hperc : ∀ (x : ℝ) (m : ℤ), c (x + m * (2 * π)) = c x := fun x m => by
    simpa using hper.int_mul m x
  have e1 : c (θ - n * (2 * π)) = c θ := by
    conv_rhs => rw [← sub_add_cancel θ ((n : ℝ) * (2 * π)), hperc]
  have e2 : deriv c (θ - n * (2 * π)) = deriv c θ := by
    conv_rhs => rw [← sub_add_cancel θ ((n : ℝ) * (2 * π)), ← deriv_comp_add_const,
      funext fun x => hperc x n]
  have e3 : jointSpeed a k (θ - n * (2 * π)) = jointSpeed a k θ := by
    conv_rhs => rw [← sub_add_cancel θ ((n : ℝ) * (2 * π)), jointSpeed_add_int_mul]
  refine ⟨hdom, hval.trans e1, ?_⟩
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun ζ => jointExact a k τ c N (loopX a k ζ))
    (x := (θ : ℂ)) ((-n : ℤ) * (2 * π))
  simp only [hshift] at h1
  rw [h1, ← hcast, hder, e2, e3]

/-- One term of the exact change has no value and no derivative along the spine. -/
theorem hasFDerivAt_exactTerm (hr : IsRoots g a) (hδ : IsWindow g a δ) {k l : ℕ} (hk : k < 2 * g)
    (hl : l < 2 * g) {σ : ℝ} (hσ : 0 < σ) (hσπ : 2 * σ < π) {c ν : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) (hν : ContDiff ℝ ∞ ν) (hcp : Function.Periodic c (2 * π))
    (hνp : Function.Periodic ν (2 * π)) {τ : ℝ} {N : EuclideanSpace ℝ (Fin 3)}
    (hex : ∀ φ : ℝ, Real.cos (2 * σ) ≤ Real.cos (φ - τ) → loopX a l φ ∈ jointDomain a l ∧
      jointExact a l τ c N (loopX a l φ) = c φ ∧
      fderiv ℝ (fun ζ => jointExact a l τ c N (loopX a l ζ)) φ = tangentMap (deriv c φ) (ν φ))
    (θ : ℝ) :
    (edgeWeight g a δ l (loop g a k θ).1.re * circleBump σ τ (eta g a l (loop g a k θ))) •
        (jointExact a l τ c N (loop g a k θ).1 - ring c ν (eta g a l (loop g a k θ))) = 0 ∧
      HasFDerivAt (fun ζ => (edgeWeight g a δ l (loop g a k ζ).1.re *
          circleBump σ τ (eta g a l (loop g a k ζ))) •
        (jointExact a l τ c N (loop g a k ζ).1 - ring c ν (eta g a l (loop g a k ζ))))
        (0 : ℂ →L[ℝ] _) (θ : ℂ) := by
  set F : ℂ → EuclideanSpace ℝ (Fin 3) := fun ζ => (edgeWeight g a δ l (loop g a k ζ).1.re *
    circleBump σ τ (eta g a l (loop g a k ζ))) •
    (jointExact a l τ c N (loop g a k ζ).1 - ring c ν (eta g a l (loop g a k ζ))) with hFdef
  show F θ = 0 ∧ HasFDerivAt F (0 : ℂ →L[ℝ] _) (θ : ℂ)
  have hzero : (∀ᶠ ζ in 𝓝 (θ : ℂ), F ζ = 0) →
      F θ = 0 ∧ HasFDerivAt F (0 : ℂ →L[ℝ] _) (θ : ℂ) := fun hF =>
    ⟨hF.self_of_nhds, (hasFDerivAt_const 0 _).congr_of_eventuallyEq hF⟩
  have hcont : ContinuousAt (fun ζ : ℂ => (loop g a k ζ).1.re) θ := by
    show ContinuousAt (fun ζ : ℂ => (loopX a k ζ).re) θ
    unfold loopX
    fun_prop
  rcases eq_or_ne l k with rfl | hlk
  swap
  · refine hzero ?_
    have hx : (loop g a k θ).1.re ∈ Icc (a k) (a (k + 1)) := re_loopX_mem hr hk θ
    rcases hlk.lt_or_gt with hlt | hlt
    · have h1 : a (l + 1) - δ / 2 < (loop g a k θ).1.re := by
        linarith [hr.le (Nat.succ_le_of_lt hlt) hk.le, hx.1, hδ.1]
      filter_upwards [continuousAt_const.eventually_lt hcont h1] with ζ hζ
      simp only [hFdef]
      rw [edgeWeight_eq_zero hδ fun hm => ?_, zero_mul, zero_smul]
      rcases hm.2 with h2 | h2
      · omega
      · linarith
    · have h1 : (loop g a k θ).1.re < a l + δ / 2 := by
        linarith [hr.le (Nat.succ_le_of_lt hlt) hl.le, hx.2, hδ.1]
      filter_upwards [hcont.eventually_lt continuousAt_const h1] with ζ hζ
      simp only [hFdef]
      rw [edgeWeight_eq_zero hδ fun hm => ?_, zero_mul, zero_smul]
      rcases hm.1 with h2 | h2
      · omega
      · linarith
  by_cases hcσ : Real.cos (2 * σ) ≤ Real.cos (θ - τ)
  swap
  · refine hzero ?_
    have hcc : ContinuousAt (fun ζ : ℂ => angleCos τ (exp (ζ * I))) θ :=
      ContinuousAt.comp (g := angleCos τ) (f := fun ζ : ℂ => exp (ζ * I))
        (contDiffAt_angleCos _ (exp_ne_zero _)).continuousAt (by fun_prop)
    filter_upwards [hcc.eventually_lt (continuousAt_const (y := Real.cos (2 * σ)))
      (by simpa [angleCos_exp_mul_I] using hcσ)] with ζ hζ
    simp only [hFdef]
    rw [eta_loop hr hk, circleBump_eq_zero hσ hσπ hζ.le, mul_zero, zero_smul]
  obtain ⟨hdom, hval, hder⟩ := hex θ hcσ
  have hR : HasFDerivAt (fun ζ : ℂ => ring c ν (eta g a l (loop g a l ζ)))
      (tangentMap (deriv c θ) (ν θ)) θ := by
    have he : (fun ζ : ℂ => ring c ν (eta g a l (loop g a l ζ))) =
        fun ζ => c ζ.re + ζ.im • ν ζ.re := funext fun ζ => by
      rw [eta_loop hr hk, ring_exp _ _ hcp hνp]
    rw [he]
    have hre : HasFDerivAt (fun ζ : ℂ => ζ.re) reCLM (θ : ℂ) := reCLM.hasFDerivAt
    have h1 : HasFDerivAt (fun ζ : ℂ => c ζ.re) (reCLM.smulRight (deriv c θ)) θ := by
      refine (HasFDerivAt.comp (g := c) (θ : ℂ)
        ((hc.differentiable (by simp)) _).hasFDerivAt hre).congr_fderiv ?_
      ext z
      simp
    have h2 : HasFDerivAt (fun ζ : ℂ => ζ.im • ν ζ.re) (imCLM.smulRight (ν θ)) θ := by
      have hν2 : HasFDerivAt (fun ζ : ℂ => ν ζ.re) _ (θ : ℂ) :=
        HasFDerivAt.comp (g := ν) (θ : ℂ) ((hν.differentiable (by simp)) _).hasFDerivAt hre
      refine (imCLM.hasFDerivAt.smul hν2).congr_fderiv ?_
      simp
    exact h1.add h2
  have hlX : DifferentiableAt ℂ (loopX a l) θ :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_cos)
  have hE : HasFDerivAt (fun ζ : ℂ => jointExact a l τ c N (loopX a l ζ))
      (tangentMap (deriv c θ) (ν θ)) θ :=
    hder ▸ (((contDiffAt_jointExact _ hc _ hdom).differentiableAt (by simp)).comp _
      (hlX.restrictScalars ℝ)).hasFDerivAt
  have hv0 : jointExact a l τ c N (loopX a l θ) - ring c ν (eta g a l (loop g a l θ)) = 0 := by
    rw [hval, eta_loop hr hk, ring_exp _ _ hcp hνp]
    simp
  refine ⟨?_, ?_⟩
  · simp only [hFdef]
    rw [show (loop g a l θ).1 = loopX a l θ from rfl, hv0, smul_zero]
  have hw : DifferentiableAt ℝ (fun ζ : ℂ => edgeWeight g a δ l (loopX a l ζ).re *
      circleBump σ τ (exp (ζ * I))) θ := by
    have hA : DifferentiableAt ℝ (fun ζ : ℂ => (loopX a l ζ).re) θ :=
      reCLM.differentiableAt.comp (θ : ℂ) (hlX.restrictScalars ℝ)
    refine DifferentiableAt.mul ?_ ?_
    · exact DifferentiableAt.comp (g := edgeWeight g a δ l) (f := fun ζ => (loopX a l ζ).re) _
        ((contDiff_edgeWeight g a δ l).differentiable (by simp) _) hA
    · exact DifferentiableAt.comp (g := circleBump σ τ) (f := fun ζ : ℂ => exp (ζ * I)) _
        ((contDiffAt_circleBump σ _ (exp_ne_zero _)).differentiableAt (by simp)) (by fun_prop)
  have hw' : (fun ζ : ℂ => edgeWeight g a δ l (loop g a l ζ).1.re *
      circleBump σ τ (eta g a l (loop g a l ζ))) =
        fun ζ => edgeWeight g a δ l (loopX a l ζ).re * circleBump σ τ (exp (ζ * I)) :=
    funext fun ζ => by rw [eta_loop hr hk]; rfl
  rw [← hw'] at hw
  have h3 := hw.hasFDerivAt.smul (hE.sub hR)
  rw [Pi.sub_apply, hv0, ContinuousLinearMap.smulRight_zero, add_zero] at h3
  refine h3.congr_fderiv ?_
  rw [sub_self, smul_zero]

/-- **Sign framed data made exact at the joints.** -/
theorem exists_exact (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hf : IsSignFramed g d r) :
    ∃ (ν' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)) (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3))
      (O : Set (ℂ × ℂ)) (ρ : ℝ) (N : ℕ → ℤ → EuclideanSpace ℝ (Fin 3)),
      IsRectilinear g a δ { d with ν := ν' } r ∧ IsSignFramed g { d with ν := ν' } r ∧
      IsOpen O ∧ spine g a ⊆ O ∧ ContDiffOn ℝ ∞ f O ∧ 0 < ρ ∧ 2 * ρ < π ∧
      SpineIsotopic g a (realise g a δ d) f ∧
      (∀ k < 2 * g, ∀ i, ν' k ((r k).τ i) = !₂[d.ν k ((r k).τ i) 0, d.ν k ((r k).τ i) 1, 0]) ∧
      (∀ k < 2 * g, ∀ θ : ℝ, f (loop g a k θ) = d.c k θ ∧
        fderiv ℝ (f ∘ loop g a k) θ = tangentMap (deriv (d.c k) θ) (ν' k θ)) ∧
      (∀ k < 2 * g, ∀ i ∈ Finset.range (2 * (r k).m), ∀ θ : ℝ, |θ - (r k).τ i| ≤ ρ →
        (loopX a k θ).re ∈ edgeZone g a δ k ∧ N k i 2 = 0 ∧
          ν' k θ = jointSpeed a k θ • N k i) ∧
      (∀ k < 2 * g, ∀ i ∈ Finset.range (2 * (r k).m), ∀ q ∈ O, q.1.re ∈ edgeZone g a δ k →
        Real.cos ρ ≤ angleCos ((r k).τ i) (eta g a k q) →
          f q = jointExact a k ((r k).τ i) (d.c k) (N k i) q.1) ∧
      ∀ k, k + 1 < 2 * g → ∀ q ∈ O, |q.1.re - a (k + 1)| < δ / 2 →
        f q = vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k q := by
  classical
  obtain ⟨ρ, hρ, hρπ, hP⟩ := h.exists_radius hr hf
  have hsmall : ∀ k < 2 * g, ∀ (i : ℕ) (θ : ℝ),
      Real.cos (2 * ρ) ≤ Real.cos (θ - (r k).τ i) →
      ∃ n : ℤ, |θ - n * (2 * π) - (r k).τ i| ≤ 2 * ρ := fun k _ i θ hc => by
    obtain ⟨n, hn⟩ := exists_abs_sub_le_of_cos_le (by linarith) hρπ.le hc
    exact ⟨n, by rwa [sub_right_comm]⟩
  have hperν : ∀ k (x : ℝ) (m : ℤ), d.ν k (x + m * (2 * π)) = d.ν k x := fun k x m => by
    simpa using (h.data.periodic_ν k).int_mul m x
  -- the signs and the speeds on the supports
  have hsign : ∀ k < 2 * g, ∀ (i : ℕ) (θ : ℝ), Real.cos (2 * ρ) ≤ Real.cos (θ - (r k).τ i) →
      0 < jointSpeed a k θ * jointVec a d r k i 0 * d.ν k θ 0 ∧
        0 < jointSpeed a k θ * jointVec a d r k i 1 * d.ν k θ 1 := fun k hk i θ hc => by
    obtain ⟨n, hn⟩ := hsmall k hk i θ hc
    obtain ⟨h0, -⟩ := (hP k hk i).2 _ hn
    rwa [← jointSpeed_add_int_mul a k (θ - n * (2 * π)) n, ← hperν k (θ - n * (2 * π)) n,
      sub_add_cancel] at h0
  -- the turned normal field
  set ν' := turnedNormal g a ρ d r with hν'
  have hbump0 : ∀ k (i : ℕ) (θ : ℝ), circleBump ρ ((r k).τ i) (exp (θ * I)) ≠ 0 →
      Real.cos (2 * ρ) ≤ Real.cos (θ - (r k).τ i) := fun k i θ hb => by
    by_contra hc
    rw [← angleCos_exp_mul_I] at hc
    exact hb (circleBump_eq_zero hρ hρπ (le_of_not_ge hc))
  have hone : ∀ k < 2 * g, ∀ i ∈ Finset.range (2 * (r k).m), ∀ θ : ℝ,
      Real.cos (2 * ρ) ≤ Real.cos (θ - (r k).τ i) →
      ∀ j ∈ Finset.range (2 * (r k).m), j ≠ i → circleBump ρ ((r k).τ j) (exp (θ * I)) = 0 :=
    fun k hk i hi θ hc j hj hji => by
      by_contra hb
      exact hji (h.eq_of_cos_lt hρ hρπ hk (fun i => (hP k hk i).1) hj hi (hbump0 k j θ hb) hc)
  -- the turned field is on the segment to the horizontal one
  have hturn : ∀ k < 2 * g, ∀ θ : ℝ, ν' k θ = d.ν k θ ∨ ∃ i ∈ Finset.range (2 * (r k).m),
      Real.cos (2 * ρ) ≤ Real.cos (θ - (r k).τ i) ∧
      ν' k θ = d.ν k θ + circleBump ρ ((r k).τ i) (exp (θ * I)) •
        (jointSpeed a k θ • jointVec a d r k i - d.ν k θ) := by
    intro k hk θ
    by_cases hex : ∃ i ∈ Finset.range (2 * (r k).m),
        circleBump ρ ((r k).τ i) (exp (θ * I)) ≠ 0
    · obtain ⟨i, hi, hb⟩ := hex
      refine Or.inr ⟨i, hi, hbump0 k i θ hb, ?_⟩
      simp only [hν', turnedNormal, if_pos hk]
      rw [Finset.sum_eq_single_of_mem i hi]
      intro j hj hji
      rw [hone k hk i hi θ (hbump0 k i θ hb) j hj hji, zero_smul]
    · push Not at hex
      refine Or.inl ?_
      simp only [hν', turnedNormal, if_pos hk]
      rw [Finset.sum_eq_zero fun i hi => by rw [hex i hi, zero_smul], add_zero]
  have hmix : ∀ k < 2 * g, ∀ θ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ l : Fin 3, l ≠ 2 → d.ν k θ l ≠ 0 →
      ((1 - t) • d.ν k θ + t • ν' k θ) l ≠ 0 := by
    intro k hk θ t ht l hl hne
    rcases hturn k hk θ with e | ⟨i, hi, hc, e⟩
    · rw [e, ← add_smul, sub_add_cancel, one_smul]
      exact hne
    · obtain ⟨h0, h1⟩ := hsign k hk i θ hc
      have hb := mul_nonneg ht.1 (Real.smoothTransition.nonneg ((angleCos ((r k).τ i)
        (exp (θ * I)) - Real.cos (2 * ρ)) / (Real.cos ρ - Real.cos (2 * ρ))))
      have hb1 : t * circleBump ρ ((r k).τ i) (exp (θ * I)) ≤ 1 :=
        mul_le_one₀ ht.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      change 0 ≤ t * circleBump ρ ((r k).τ i) (exp (θ * I)) at hb
      set b := t * circleBump ρ ((r k).τ i) (exp (θ * I))
      have he : ((1 - t) • d.ν k θ + t • ν' k θ) l =
          (1 - b) * d.ν k θ l + b * (jointSpeed a k θ * jointVec a d r k i l) := by
        rw [e]
        simp only [b, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [he]
      intro hz
      have hpos : 0 < jointSpeed a k θ * jointVec a d r k i l * d.ν k θ l := by
        fin_cases l
        exacts [h0, h1, absurd rfl hl]
      have h2 := mul_self_pos.2 hne
      nlinarith [mul_nonneg (sub_nonneg.2 hb1) h2.le, mul_nonneg hb hpos.le,
        congrArg (· * d.ν k θ l) hz]
  have hdata : IsData g a δ { d with ν := ν' } := by
    have hwin : ∀ k < 2 * g, ∀ θ : ℝ,
        ((k + 1 < 2 * g ∧ |(loopX a k θ).re - a (k + 1)| ≤ δ) ∨
          (0 < k ∧ |(loopX a k θ).re - a k| ≤ δ)) → ν' k θ = d.ν k θ := by
      intro k hk θ hw
      rcases hturn k hk θ with e | ⟨i, hi, hc, -⟩
      · exact e
      · obtain ⟨n, hn⟩ := hsmall k hk i θ hc
        obtain ⟨-, ⟨w1, w2⟩, -⟩ := (hP k hk i).2 _ hn
        have hx : (loopX a k (θ - n * (2 * π) : ℝ)).re = (loopX a k θ).re := by
          rw [loopX_ofReal, loopX_ofReal, Real.cos_sub_int_mul_two_pi]
        rw [hx] at w1 w2
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [absurd h2 (not_le.2 (w1 h1)), absurd h2 (not_le.2 (w2 h1))]
    refine ⟨h.data.smooth_c, fun k => ?_, h.data.periodic_c, fun k θ => ?_,
      fun k hk θ hθ => ?_, fun k hk θ hθ => ?_⟩
    · show ContDiff ℝ ∞ (turnedNormal g a ρ d r k)
      unfold turnedNormal
      by_cases hk : k < 2 * g
      · simp only [if_pos hk]
        refine (h.data.smooth_ν k).add (ContDiff.sum fun i _ => ?_)
        have hb : ContDiff ℝ ∞ fun θ : ℝ => circleBump ρ ((r k).τ i) (exp (θ * I)) :=
          contDiff_iff_contDiffAt.2 fun θ => ContDiffAt.comp (g := circleBump ρ ((r k).τ i))
            (f := fun s : ℝ => exp (s * I)) θ (contDiffAt_circleBump ρ _ (exp_ne_zero _))
            ((ofRealCLM.contDiff.mul contDiff_const).cexp).contDiffAt
        refine contDiff_iff_contDiffAt.2 fun θ => ?_
        by_cases hc : Real.cos (2 * ρ) ≤ Real.cos (θ - (r k).τ i)
        · obtain ⟨n, hn⟩ := hsmall k hk i θ hc
          obtain ⟨-, -, ⟨hd1, -, -⟩, -⟩ := (hP k hk i).2 _ hn
          rw [loopX_ofReal, Real.cos_sub_int_mul_two_pi] at hd1
          simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hd1
          have hsp : ContDiffAt ℝ ∞ (jointSpeed a k) θ :=
            ((contDiff_const.mul Real.contDiff_sin).neg.contDiffAt).div
              ((contDiffAt_const.sub (ContDiff.contDiffAt (by fun_prop))).sqrt hd1.ne')
              (Real.sqrt_pos.2 hd1).ne'
          exact hb.contDiffAt.smul ((hsp.smul (contDiffAt_const (c := jointVec a d r k i))).sub
            (h.data.smooth_ν k).contDiffAt)
        · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
          filter_upwards [((Real.continuous_cos.comp (continuous_id.sub
            continuous_const)).continuousAt.eventually_lt continuousAt_const (not_le.1 hc))]
            with s hs
          rw [circleBump_eq_zero hρ hρπ (by rw [angleCos_exp_mul_I]; exact le_of_lt hs),
            zero_smul]
      · simp only [if_neg hk, add_zero]
        exact h.data.smooth_ν k
    · show turnedNormal g a ρ d r k (θ + 2 * π) = turnedNormal g a ρ d r k θ
      have e1 : exp (((θ + 2 * π : ℝ) : ℂ) * I) = exp (θ * I) := by
        push_cast
        rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
      have e2 := jointSpeed_add_int_mul a k θ 1
      push_cast at e2
      rw [one_mul] at e2
      simp only [turnedNormal, e1, e2, h.data.periodic_ν k θ]
    · obtain ⟨c1, c2⟩ := h.data.compat_fst k hk θ hθ
      exact ⟨c1, c2.trans (congrArg (tangentMap _) (hwin k (by omega) θ (Or.inl ⟨hk, hθ⟩)).symm)⟩
    · obtain ⟨c1, c2⟩ := h.data.compat_snd k hk θ hθ
      exact ⟨c1,
        c2.trans (congrArg (tangentMap _) (hwin (k + 1) hk θ (Or.inr ⟨by omega, hθ⟩)).symm)⟩
  have hrect : IsRectilinear g a δ { d with ν := ν' } r := { h with data := hdata }
  have hframe : IsSignFramed g { d with ν := ν' } r :=
    ⟨fun k hk q θ hθ => by
      simpa using hmix k hk θ 1 ⟨zero_le_one, le_rfl⟩ 0 (by decide) (hf.vertical k hk q θ hθ),
    fun k hk q θ hθ => by
      simpa using hmix k hk θ 1 ⟨zero_le_one, le_rfl⟩ 1 (by decide) (hf.horizontal k hk q θ hθ)⟩
  have hiso : SpineIsotopic g a (realise g a δ d) (realise g a δ { d with ν := ν' }) := by
    refine spineIsotopic_realise_lerp hr hδ h.data hdata (h.isEmbedded hf)
      (hrect.isEmbedded hframe) (fun k hk j hj θ φ hne t _ h0 => hne (h.inj hk hj ?_))
      fun k hk θ t ht => ?_
    · rw [← sub_eq_zero]
      simp only [← add_smul, sub_add_cancel, one_smul] at h0
      exact h0
    · have hf' : IsSignFramed g
          { d with ν := fun k θ => (1 - t) • d.ν k θ + t • ν' k θ } r :=
        ⟨fun k hk q θ hθ => hmix k hk θ t ⟨ht.1.le, ht.2.le⟩ 0 (by decide)
          (hf.vertical k hk q θ hθ),
        fun k hk q θ hθ => hmix k hk θ t ⟨ht.1.le, ht.2.le⟩ 1 (by decide)
          (hf.horizontal k hk q θ hθ)⟩
      have hd' : IsData g a δ { d with ν := fun k θ => (1 - t) • d.ν k θ + t • ν' k θ } := by
        have := h.data.lerp hr hdata t
        simpa [SpineData.lerp, ← add_smul] using this
      have := IsRectilinear.independent (d := { d with
        ν := fun k θ => (1 - t) • d.ν k θ + t • ν' k θ }) { h with data := hd' } hf' hk θ
      simpa [← add_smul] using this
  -- the exact map
  set N : ℕ → ℤ → EuclideanSpace ℝ (Fin 3) := jointVec a d r with hN
  set d' : SpineData := { d with ν := ν' } with hd'
  set σ : ℝ := ρ / 2 with hσdef
  have hσ : 0 < σ := half_pos hρ
  have hσπ : 2 * σ < π := by linarith [Real.pi_pos]
  have hσρ : Real.cos (2 * ρ) ≤ Real.cos (2 * σ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hρπ.le (by linarith)
  set O : Set (ℂ × ℂ) := {q ∈ realiseDomain g a δ | ∀ k < 2 * g,
    ∀ i ∈ Finset.range (2 * (r k).m), q.1.re ∈ edgeSupport g a δ k →
      Real.cos (2 * ρ) ≤ angleCos ((r k).τ i) (eta g a k q) → q.1 ∈ jointDomain a k} with hO
  have hOopen : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq, hqi⟩
    have hScl : ∀ k, IsClosed (edgeSupport g a δ k) := fun k =>
      (isClosed_const.union (isClosed_le continuous_const continuous_id)).inter
        (isClosed_const.union (isClosed_le continuous_id continuous_const))
    suffices hloc : ∀ k ∈ Finset.range (2 * g), ∀ i ∈ Finset.range (2 * (r k).m),
        ∀ᶠ y : ℂ × ℂ in 𝓝 q, y.1.re ∈ edgeSupport g a δ k →
          Real.cos (2 * ρ) ≤ angleCos ((r k).τ i) (eta g a k y) → y.1 ∈ jointDomain a k by
      filter_upwards [(isOpen_realiseDomain hr).mem_nhds hq, (Finset.eventually_all _).2
        fun k hk => (Finset.eventually_all _).2 (hloc k hk)] with y hy hyi
      exact ⟨hy, fun k hk i hi => hyi k (Finset.mem_range.2 hk) i hi⟩
    intro k hk i hi
    have hk' := Finset.mem_range.1 hk
    by_cases hs : q.1.re ∈ edgeSupport g a δ k
    · obtain ⟨hd1, hd2⟩ := hq k hk' hs
      by_cases hc : Real.cos (2 * ρ) ≤ angleCos ((r k).τ i) (eta g a k q)
      · filter_upwards [continuousAt_fst.preimage_mem_nhds
          ((isOpen_jointDomain a k).mem_nhds (hqi k hk' i hi hs hc))] with y hy _ _ using hy
      · filter_upwards [(((contDiffAt_angleCos _ hd2).continuousAt.comp
          (contDiffAt_eta hr hk' hd1).continuousAt)).eventually_lt continuousAt_const
          (not_le.1 hc)] with y hy _ hy'
        exact absurd hy' (not_le.2 hy)
    · filter_upwards [((hScl k).preimage (f := fun q : ℂ × ℂ => q.1.re)
        (by fun_prop)).isOpen_compl.mem_nhds hs] with y hy hy'
      exact absurd hy' hy
  have hsO : spine g a ⊆ O := by
    intro q hq
    refine ⟨spine_subset_realiseDomain hr hδ hq, fun k hk i hi hs hc => ?_⟩
    obtain ⟨θ, rfl⟩ := exists_loop_eq_of_re hr hk hq.1 hq.2.1
      (mem_Icc_of_mem_edgeSupport hr hδ hq.2.2 hs)
    rw [eta_loop hr hk, angleCos_exp_mul_I] at hc
    obtain ⟨n, hn⟩ := hsmall k hk i θ hc
    obtain ⟨-, -, hdom, -⟩ := (hP k hk i).2 _ hn
    rw [loopX_ofReal, Real.cos_sub_int_mul_two_pi, ← loopX_ofReal] at hdom
    exact hdom
  have hreal : ContDiffOn ℝ ∞ (realise g a δ d') O := by
    have h1 := contDiffOn_realise hr hδ (d := fun _ => d')
      { smooth_c := fun k => (hdata.smooth_c k).comp contDiff_snd
        smooth_ν := fun k => (hdata.smooth_ν k).comp contDiff_snd
        periodic_c := fun k _ => hdata.periodic_c k
        periodic_ν := fun k _ => hdata.periodic_ν k
        smooth_p := fun _ => contDiff_const
        smooth_A := fun _ => contDiff_const
        smooth_B := fun _ => contDiff_const
        smooth_D := fun _ => contDiff_const }
    exact ContDiffOn.comp (g := uncurry fun (_ : ℝ) => realise g a δ d')
      (f := fun q => ((0 : ℝ), q)) h1 (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ _, hq.1⟩
  have hchange : ContDiffOn ℝ ∞ (exactChange g a δ σ d' r N) O := by
    rintro q ⟨hq, hqi⟩
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.sum fun k hk => ContDiffAt.sum fun i hi => ?_)
    have hk' := Finset.mem_range.1 hk
    by_cases hs : q.1.re ∈ edgeSupport g a δ k
    swap
    · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
      have hScl : IsClosed (edgeSupport g a δ k) :=
        (isClosed_const.union (isClosed_le continuous_const continuous_id)).inter
          (isClosed_const.union (isClosed_le continuous_id continuous_const))
      filter_upwards [(hScl.preimage (f := fun q : ℂ × ℂ => q.1.re)
        (by fun_prop)).isOpen_compl.mem_nhds hs] with y hy
      rw [edgeWeight_eq_zero hδ hy, zero_mul, zero_smul]
    obtain ⟨hd1, hd2⟩ := hq k hk' hs
    have he : ContDiffAt ℝ ∞ (eta g a k) q :=
      ((contDiffAt_eta hr hk' hd1).restrict_scalars ℝ).of_le (by simp)
    by_cases hc : Real.cos (2 * σ) ≤ angleCos ((r k).τ i) (eta g a k q)
    · have hw : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ =>
          edgeWeight g a δ k y.1.re * circleBump σ ((r k).τ i) (eta g a k y)) q :=
        (((contDiff_edgeWeight g a δ k).comp (reCLM.contDiff.comp contDiff_fst)).contDiffAt).mul
          (ContDiffAt.comp (g := circleBump σ ((r k).τ i)) q (contDiffAt_circleBump σ _ hd2) he)
      have hE : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ =>
          jointExact a k ((r k).τ i) (d'.c k) (N k i) y.1) q :=
        ContDiffAt.comp (g := jointExact a k ((r k).τ i) (d'.c k) (N k i)) q
          (contDiffAt_jointExact _ (hdata.smooth_c k) _ (hqi k hk' i hi hs (hσρ.trans hc)))
          contDiffAt_fst
      have hR : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => ring (d'.c k) (d'.ν k) (eta g a k y)) q :=
        ContDiffAt.comp (g := fun p : ℝ × ℂ => ring (d'.c k) (d'.ν k) p.2)
          (f := fun y => ((0 : ℝ), eta g a k y)) q
          (contDiffAt_ring (c := fun _ => d'.c k) (ν := fun _ => d'.ν k)
            ((hdata.smooth_c k).comp contDiff_snd) ((hdata.smooth_ν k).comp contDiff_snd)
            (fun _ => hdata.periodic_c k) (fun _ => hdata.periodic_ν k) hd2 0)
          (contDiffAt_const.prodMk he)
      exact hw.smul (hE.sub hR)
    · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
      filter_upwards [(((contDiffAt_angleCos ((r k).τ i) hd2).continuousAt.comp
        he.continuousAt)).eventually_lt continuousAt_const (not_le.1 hc)] with y hy
      rw [circleBump_eq_zero hσ hσπ (le_of_lt hy), mul_zero, zero_smul]
  have hexact : ∀ l < 2 * g, ∀ i ∈ Finset.range (2 * (r l).m), ∀ θ : ℝ,
      Real.cos (2 * σ) ≤ Real.cos (θ - (r l).τ i) → loopX a l θ ∈ jointDomain a l ∧
      jointExact a l ((r l).τ i) (d.c l) (N l i) (loopX a l θ) = d.c l θ ∧
      fderiv ℝ (fun ζ => jointExact a l ((r l).τ i) (d.c l) (N l i) (loopX a l ζ)) θ =
        tangentMap (deriv (d.c l) θ) (ν' l θ) := by
    intro l hl i hi θ hcσ
    have hc : Real.cos (2 * ρ) ≤ Real.cos (θ - (r l).τ i) := hσρ.trans hcσ
    obtain ⟨n, hn⟩ := hsmall l hl i θ hc
    obtain ⟨-, -, hdom, hval, hder⟩ := (hP l hl i).2 _ hn
    have hν : ν' l θ = jointSpeed a l θ • N l i := by
      simp only [hν', turnedNormal, if_pos hl]
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by
        rw [hone l hl i hi θ hc j hj hji, zero_smul]]
      rw [circleBump_eq_one hρ hρπ (by
        rw [angleCos_exp_mul_I]
        rwa [hσdef, mul_div_cancel₀ ρ two_ne_zero] at hcσ), one_smul, add_sub_cancel]
    obtain ⟨g1, g2, g3⟩ := exact_shift (h.data.periodic_c l) (N l i) n hdom hval hder
    exact ⟨g1, g2, g3.trans (by rw [hν])⟩
  -- the derivatives along the spine
  have hjet : ∀ k < 2 * g, ∀ θ : ℝ, exactChange g a δ σ d' r N (loop g a k θ) = 0 ∧
      HasFDerivAt (exactChange g a δ σ d' r N ∘ loop g a k) (0 : ℂ →L[ℝ] _) (θ : ℂ) := by
    intro k hk θ
    have key := fun (l : ℕ) (hl : l ∈ Finset.range (2 * g)) (i : ℕ)
      (hi : i ∈ Finset.range (2 * (r l).m)) =>
      hasFDerivAt_exactTerm hr hδ hk (Finset.mem_range.1 hl) hσ hσπ (hdata.smooth_c l)
        (hdata.smooth_ν l) (hdata.periodic_c l) (hdata.periodic_ν l) (τ := (r l).τ i)
        (N := N l i) (fun φ hc => hexact l (Finset.mem_range.1 hl) i hi φ hc) θ
    refine ⟨?_, ?_⟩
    · simp only [exactChange]
      exact Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun i hi => (key l hl i hi).1
    · have h1 := HasFDerivAt.fun_sum (u := Finset.range (2 * g))
        (fun l hl => HasFDerivAt.fun_sum (u := Finset.range (2 * (r l).m))
          fun i hi => (key l hl i hi).2)
      simp only [Finset.sum_const_zero] at h1
      exact h1
  set f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3) := fun q =>
    realise g a δ d' q + exactChange g a δ σ d' r N q with hfdef
  have hjetf : ∀ k < 2 * g, ∀ θ : ℝ, f (loop g a k θ) = realise g a δ d' (loop g a k θ) ∧
      HasFDerivAt (f ∘ loop g a k) (tangentMap (deriv (d.c k) θ) (ν' k θ)) (θ : ℂ) := by
    intro k hk θ
    obtain ⟨z0, z1⟩ := hjet k hk θ
    refine ⟨by simp only [hfdef, z0, add_zero], ?_⟩
    have := (hasFDerivAt_realise_comp_loop hr hδ hdata hk θ).2.add z1
    rwa [add_zero] at this
  have hfs : ContDiffOn ℝ ∞ f O := hreal.add hchange
  have hone' : ∀ k < 2 * g, ∀ i ∈ Finset.range (2 * (r k).m), ∀ θ : ℝ, |θ - (r k).τ i| ≤ ρ →
      ν' k θ = jointSpeed a k θ • N k i := by
    intro k hk i hi θ hθ
    have hc : Real.cos ρ ≤ Real.cos (θ - (r k).τ i) := by
      rw [← Real.cos_abs (θ - _)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ
    have hc2 : Real.cos (2 * ρ) ≤ Real.cos (θ - (r k).τ i) :=
      (cos_two_mul_lt_cos hρ hρπ).le.trans hc
    simp only [hν', turnedNormal, if_pos hk]
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by
        rw [hone k hk i hi θ hc2 j hj hji, zero_smul],
      circleBump_eq_one hρ hρπ (by rwa [angleCos_exp_mul_I]), one_smul, add_sub_cancel]
  refine ⟨ν', f, O, σ, N, hrect, hframe, hOopen, hsO, hfs, hσ, hσπ, hiso.trans ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact spineIsotopic_of_jets hr hOopen hsO hreal hfs
      (isSpineEmbedding_realise hr hδ hdata (hrect.isEmbedded hframe)) fun k hk θ =>
        ⟨(hjetf k hk θ).1, by
          rw [(hjetf k hk θ).2.fderiv, (hasFDerivAt_realise_comp_loop hr hδ hdata hk θ).2.fderiv]⟩
  · intro k hk i
    obtain ⟨i₀, hi₀, n, hi, hτ⟩ := (h.rail k hk).exists_period_eq i
    have e := hone' k hk i₀ hi₀ ((r k).τ i₀) (by simp [hρ.le])
    have hp : ∀ (x : ℝ) (m : ℤ), ν' k (x + m * (2 * π)) = ν' k x := fun x m => by
      simpa using (hdata.periodic_ν k).int_mul m x
    rw [hτ, hp, hperν, e, hN, jointVec, smul_smul, mul_inv_cancel₀ ?_, one_smul]
    intro h0
    obtain ⟨⟨hpos, -⟩, -⟩ := (hP k hk i₀).2 ((r k).τ i₀) (by simp [hρ.le])
    simp [h0] at hpos
  · intro k hk θ
    refine ⟨?_, (hjetf k hk θ).2.fderiv⟩
    rw [(hjetf k hk θ).1, (hasFDerivAt_realise_comp_loop hr hδ hdata hk θ).1]
  · intro k hk i hi θ hθ
    obtain ⟨-, ⟨w1, w2⟩, -⟩ := (hP k hk i).2 θ (by linarith [half_lt_self hρ])
    refine ⟨?_, by simp [hN, jointVec], hone' k hk i hi θ (hθ.trans (half_le_self hρ.le))⟩
    have hx := re_loopX_mem hr hk θ
    refine ⟨or_iff_not_imp_left.2 fun h0 => ?_, or_iff_not_imp_left.2 fun h1 => ?_⟩
    · have := w2 (Nat.pos_of_ne_zero h0)
      rw [abs_of_nonneg (sub_nonneg.2 hx.1)] at this
      linarith
    · have := w1 (by omega)
      rw [abs_of_nonpos (sub_nonpos.2 hx.2)] at this
      linarith
  · intro k hk i hi q hq hz hc
    obtain ⟨w1, w0, wv⟩ := weights_of_mem_edgeZone hr hδ hk hz
    have hk' := Finset.mem_range.2 hk
    have hother : ∀ j ∈ Finset.range (2 * (r k).m), j ≠ i →
        circleBump σ ((r k).τ j) (eta g a k q) = 0 := by
      intro j hj hji
      obtain ⟨hd1, hd2⟩ := hq.1 k hk (by
        refine ⟨hz.1.imp_right fun h1 => by linarith [hδ.1],
          hz.2.imp_right fun h1 => by linarith [hδ.1]⟩)
      refine circleBump_eq_zero hσ hσπ (le_of_not_ge fun hcj => hji ?_)
      have e : ∀ t, angleCos t (eta g a k q) = Real.cos ((eta g a k q).arg - t) := fun t => by
        rw [angleCos, Real.cos_sub, cos_arg hd2, sin_arg]
        ring
      rw [e] at hcj hc
      exact h.eq_of_cos_lt hρ hρπ hk (fun i => (hP k hk i).1) hj hi (hσρ.trans hcj)
        (hσρ.trans ((cos_two_mul_lt_cos hσ hσπ).le.trans hc))
    simp only [hfdef, realise, exactChange]
    rw [Finset.sum_eq_single_of_mem k hk' fun l hl hlk => by
        rw [w0 l (Finset.mem_range.1 hl) hlk, zero_smul],
      Finset.sum_eq_zero (fun l hl => by
        rw [wv l (by have := Finset.mem_range.1 hl; omega), zero_smul]),
      Finset.sum_eq_single_of_mem (s := Finset.range (2 * g)) (f := fun l => ∑ j ∈ _, _) k hk'
        (fun l hl hlk => Finset.sum_eq_zero fun j _ => by
          rw [w0 l (Finset.mem_range.1 hl) hlk, zero_mul, zero_smul]),
      Finset.sum_eq_single_of_mem i hi (fun j hj hji => by rw [hother j hj hji, mul_zero, zero_smul]),
      w1, circleBump_eq_one hσ hσπ hc, one_mul, one_smul, one_smul, add_zero,
      add_sub_cancel]
  · intro k hk q _ hx
    have w0 : ∀ l ∈ Finset.range (2 * g), edgeWeight g a δ l q.1.re = 0 := fun l hl =>
      edgeWeight_eq_zero_of_abs_lt hr hδ hk (Finset.mem_range.1 hl) hx
    simp only [hfdef, realise, exactChange]
    rw [Finset.sum_eq_zero fun l hl => by rw [w0 l hl, zero_smul],
      Finset.sum_eq_zero (s := Finset.range (2 * g)) (f := fun l => ∑ j ∈ _, _) fun l hl =>
        Finset.sum_eq_zero fun j _ => by rw [w0 l hl, zero_mul, zero_smul],
      zero_add, add_zero]
    have hsum := sum_weights hr hδ q.1.re
    rw [Finset.sum_eq_zero w0, zero_add] at hsum
    have hothers : ∀ l ∈ Finset.range (2 * g - 1), l ≠ k →
        vertexWeight g a δ l q.1.re = 0 := by
      intro l hl hlk
      have hl' : l + 1 < 2 * g := by have := Finset.mem_range.1 hl; omega
      refine vertexWeight_eq_zero hδ hl' ?_
      rw [abs_lt] at hx
      rcases hlk.lt_or_gt with hlt | hlt
      · linarith [hr.le (show l + 1 ≤ k by omega) (by omega : k ≤ 2 * g), hδ.2 k (by omega),
          le_abs_self (q.1.re - a (l + 1)), hδ.1]
      · linarith [hr.le (show k + 2 ≤ l + 1 by omega) hl'.le, hδ.2 (k + 1) hk,
          neg_le_abs (q.1.re - a (l + 1)), hδ.1]
    have hkv : k ∈ Finset.range (2 * g - 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single_of_mem k hkv hothers] at hsum
    rw [Finset.sum_eq_single_of_mem k hkv fun l hl hlk => by
      rw [hothers l hl hlk, zero_smul], hsum, one_smul]

end Knot.SpineModel

end
