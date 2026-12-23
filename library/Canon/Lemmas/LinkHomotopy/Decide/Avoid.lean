/-
A link homotopy in the 3-sphere can avoid a point.
-/
import Canon.Lemmas.LinkHomotopy.Decide.GridChain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Module

/-!
# Missing a point during a link homotopy

Sample a link homotopy in the 3-sphere on a fine grid and move the sampled polygons one vertex at
a time.  Every point of this homotopy, before it is pushed radially to the sphere, lies in the
span of three samples.  Finitely many such spans do not fill an open set of directions, so the
homotopy misses points of every nonempty open set of the sphere.

## Main results

* `LinkHomotopy.exists_avoiding`: a link homotopy moved a little misses a point of a given open
  set.
* `LinkHomotopy.exists_linkHomotopic_avoiding`: when the ends miss the open set, they are
  link-homotopic in the complement of a point of it.
-/

open Set AffineMap Real Filter Metric

noncomputable section

namespace LinkHomotopy



/-- The space `ℂ²` around the 3-sphere. -/
abbrev SphereSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- The 3-sphere in `ℂ²`. -/
abbrev ThreeSphere : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The value at the time `y` of a counter that rises by one during each of the intervals
`[rK + k, rK + k + 1]`, `r < Q`. -/
def counter (K Q k : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ Finset.range Q, min 1 (max 0 (y - ((r * K + k : ℕ) : ℝ)))

/-- Away from its intervals the counter is a natural number. -/
theorem exists_counter_eq_natCast {K Q k : ℕ} (hk : k < K) {y : ℝ} (hy : 0 ≤ y)
    (h : ⌊y⌋₊ % K ≠ k) : ∃ j : ℕ, counter K Q k y = j := by
  refine ⟨((Finset.range Q).filter fun r => ((r * K + k : ℕ) : ℝ) + 1 ≤ y).card, ?_⟩
  rw [Finset.natCast_card_filter, counter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  · have : y ≤ ((r * K + k : ℕ) : ℝ) := by
      by_contra hlt
      rw [not_le] at hlt hr
      refine h ?_
      rw [(Nat.floor_eq_iff hy).2 ⟨hlt.le, hr⟩, Nat.mul_add_mod', Nat.mod_eq_of_lt hk]
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]

/-- The counter lags behind the time by less than one round. -/
theorem counter_mem {K Q k : ℕ} (hk : k < K) {y : ℝ} (hy : 0 ≤ y) (hyQ : y ≤ (Q * K : ℕ)) :
    0 ≤ counter K Q k y ∧ counter K Q k y ≤ Q ∧ |counter K Q k y - y / K| ≤ 1 := by
  have hK : (0 : ℝ) < K := by
    have : 0 < K := by omega
    positivity
  have hterm : ∀ r : ℕ, 0 ≤ min 1 (max 0 (y - ((r * K + k : ℕ) : ℝ))) ∧
      min 1 (max 0 (y - ((r * K + k : ℕ) : ℝ))) ≤ 1 := fun r =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have h0 : 0 ≤ counter K Q k y := Finset.sum_nonneg fun r _ => (hterm r).1
  have hQ : counter K Q k y ≤ Q := by
    refine (Finset.sum_le_sum fun r _ => (hterm r).2).trans_eq ?_
    simp
  refine ⟨h0, hQ, ?_⟩
  have hd : 0 ≤ y / K := by positivity
  set R := ⌊y / K⌋₊
  have hR1 := Nat.floor_le hd
  have hR2 := Nat.lt_floor_add_one (y / K)
  rw [le_div_iff₀ hK] at hR1
  rw [div_lt_iff₀ hK] at hR2
  have hlow : ((R : ℝ)) ≤ counter K Q k y := by
    have hRQ : R ≤ Q := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hK]
      exact_mod_cast hyQ
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 hRQ) fun r _ _ => (hterm r).1)
    rw [Finset.sum_congr rfl fun r hr => show _ = (1 : ℝ) by
      have h1 : (r : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.1 hr
      have h2 : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
      have h3 := mul_le_mul_of_nonneg_right h1 hK.le
      push_cast
      rw [max_eq_right (by nlinarith), min_eq_left (by nlinarith)]]
    simp
  have hhigh : counter K Q k y ≤ R + 1 := by
    rcases le_or_gt Q (R + 1) with h | h
    · exact hQ.trans (by exact_mod_cast h)
    · obtain ⟨d, rfl⟩ : ∃ d, Q = R + 1 + d := ⟨Q - (R + 1), by omega⟩
      rw [counter, Finset.sum_range_add]
      refine (add_le_add (Finset.sum_le_sum fun r _ => (hterm r).2)
        (le_of_eq (Finset.sum_eq_zero fun r _ => ?_))).trans_eq (by simp)
      push_cast
      rw [max_eq_left (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r),
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]), min_eq_right zero_le_one]
  have e1 : (R : ℝ) ≤ y / K := by rw [le_div_iff₀ hK]; exact hR1
  have e2 : y / K ≤ R + 1 := by rw [div_le_iff₀ hK]; exact hR2.le
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A point of the polygonal line through the first `Q + 1` values lies on one of its edges. -/
theorem exists_polyLine_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : ℕ}
    (hQ : Q ≠ 0) (v : ℕ → V) {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ Q) :
    ∃ j < Q, ∃ t ∈ Icc (0 : ℝ) 1, |(j : ℝ) - y| ≤ 1 ∧ |((j + 1 : ℕ) : ℝ) - y| ≤ 1 ∧
      polyLine Q v y = lineMap (v j) (v (j + 1)) t := by
  refine ⟨min ⌊y⌋₊ (Q - 1), by omega, y - (min ⌊y⌋₊ (Q - 1) : ℕ), ?_⟩
  set j := min ⌊y⌋₊ (Q - 1)
  have h1 : (j : ℝ) ≤ y :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)
  have h2 : y ≤ j + 1 := by
    rcases min_choice ⌊y⌋₊ (Q - 1) with e | e
    · rw [show j = ⌊y⌋₊ from e]; exact (Nat.lt_floor_add_one y).le
    · rw [show j = Q - 1 from e, Nat.cast_sub (by omega)]; push_cast; linarith
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, polyLine_eq v (by omega) h1 h2⟩ <;>
    rw [abs_le] <;> push_cast <;> constructor <;> linarith

/-- At an integer the polygonal line is the vertex. -/
theorem polyLine_natCast {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : ℕ} (hQ : Q ≠ 0)
    (v : ℕ → V) {j : ℕ} (hj : j ≤ Q) : polyLine Q v j = v j := by
  rcases hj.lt_or_eq with h | rfl
  · simp [polyLine_eq v h le_rfl (by linarith)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hQ
    rw [polyLine_eq v d.lt_succ_self (by push_cast; linarith) (by push_cast; linarith)]
    simp

/-- The closed polygon depends linearly, so continuously, on its vertices. -/
theorem continuous_closedPoly_family {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] {m : ℕ} (hm : m ≠ 0) {v : X → ℕ → V} (hv : ∀ k, Continuous fun x => v x k)
    {θ : X → ℝ} (hθ : Continuous θ) : Continuous fun x => closedPoly m (v x) (θ x) := by
  have hlin : ∀ (w : ℕ → V) (t : ℝ), closedPoly m w t =
      ∑ k ∈ Finset.range m, closedPoly m (fun l => if l = k then (1 : ℝ) else 0) t • w k := by
    intro w t
    have hlt : ∀ l, l % m < m := fun l => Nat.mod_lt l (Nat.pos_of_ne_zero hm)
    simp only [closedPoly, lineMap_apply_module, smul_eq_mul, add_smul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_range, hlt,
      if_true]
  rw [show (fun x => closedPoly m (v x) (θ x)) = fun x => ∑ k ∈ Finset.range m,
    closedPoly m (fun l => if l = k then (1 : ℝ) else 0) (θ x) • v x k from funext fun x => hlin _
        _]
  exact continuous_finsetSum _ fun k _ => ((continuous_closedPoly _).comp hθ).smul (hv k)

/-- Finitely many proper subspaces of a finite-dimensional space leave a point in every nonempty
open set. -/
theorem exists_mem_forall_notMem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Finset (Submodule ℝ V)) (hs : ∀ p ∈ s, p ≠ ⊤) {W : Set V}
    (hW : IsOpen W) (hne : W.Nonempty) : ∃ x ∈ W, ∀ p ∈ s, x ∉ p := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  | insert p s _ ih =>
    have hne' : (W \ (p : Set V)).Nonempty := by
      rw [sdiff_nonempty]
      intro hsub
      refine hs p (Finset.mem_insert_self _ _) (p.eq_top_of_nonempty_interior' ?_)
      exact hne.mono (hW.subset_interior_iff.2 hsub)
    obtain ⟨x, ⟨hx, hxp⟩, h⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      (hW.sdiff p.closed_of_finiteDimensional) hne'
    exact ⟨x, hx, Finset.forall_mem_insert _ _ _ |>.2 ⟨hxp, h⟩⟩

/-- Three vectors do not span the space of the 3-sphere over the reals. -/
theorem span_triple_ne_top (a b c : SphereSpace) : Submodule.span ℝ ({a, b, c} : Set SphereSpace) ≠
    ⊤ := by
  intro h
  have h4 : Module.finrank ℝ SphereSpace = 4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ SphereSpace, Complex.finrank_real_complex,
        finrank_euclideanSpace_fin]
  classical
  have h3 := finrank_span_finset_le_card (R := ℝ) ({a, b, c} : Finset SphereSpace)
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, Set.finrank, h, finrank_top,
    h4] at h3
  have := Finset.card_le_three (a := a) (b := b) (c := c)
  omega

/-- The radial projection to the sphere. -/
def radial (x : SphereSpace) (hx : x ≠ 0) : ThreeSphere :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

/-- The radial projection of a point near the sphere is near it. -/
theorem dist_radial_le {x : SphereSpace} (hx : x ≠ 0) (z : ThreeSphere) {ε : ℝ} (h : dist x z ≤ ε) :
    dist (radial x hx) z ≤ 2 * ε := by
  rw [Subtype.dist_eq]
  refine (dist_triangle _ x _).trans ?_
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hz : ‖(z : SphereSpace)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  have h1 : dist ((radial x hx : ThreeSphere) : SphereSpace) x = |1 - ‖x‖| := by
    rw [dist_eq_norm, show ((radial x hx : ThreeSphere) : SphereSpace) = ‖x‖⁻¹ • x from rfl,
      show ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, show |‖x‖⁻¹ - 1| * ‖x‖ = |(‖x‖⁻¹ - 1) * ‖x‖| by rw [abs_mul, abs_norm],
      sub_mul, inv_mul_cancel₀ hn, one_mul]
  have h2 : |1 - ‖x‖| ≤ dist x z := by
    have := abs_norm_sub_norm_le (z : SphereSpace) x
    rwa [hz, ← dist_eq_norm, dist_comm] at this
  linarith

/-- A point near the sphere is not zero. -/
theorem ne_zero_of_dist_lt {x : SphereSpace} (z : ThreeSphere) (h : dist x z < 1) : x ≠ 0 := by
  rintro rfl
  rw [dist_zero_left, mem_sphere_zero_iff_norm.1 z.2] at h
  exact lt_irrefl _ h

/-- A radial projection is continuous in the point. -/
theorem continuous_radial {X : Type*} [TopologicalSpace X] {f : X → SphereSpace} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => radial (f x) (h x) :=
  ((hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x)).smul hf).subtype_mk _

/-- Two families of curves near each other are link-homotopic, by a homotopy staying near. -/
theorem exists_homotopy_of_dist_le {m : ℕ} {c d : Fin m → ℝ → ThreeSphere} (hc : ∀ i, Continuous (c
    i))
    (hd : ∀ i, Continuous (d i)) (hcp : ∀ i, Function.Periodic (c i) (2 * π))
    (hdp : ∀ i, Function.Periodic (d i) (2 * π)) {ε : ℝ} (hε : ε < 1)
    (h : ∀ i t, dist (d i t) (c i t) ≤ ε) :
    ∃ F : Fin m → ℝ × ℝ → ThreeSphere, (∀ i, Continuous (F i)) ∧
      (∀ i u t, F i (u, t + 2 * π) = F i (u, t)) ∧ (∀ i t, F i (0, t) = c i t) ∧
      (∀ i t, F i (1, t) = d i t) ∧ ∀ i u t, dist (F i (u, t)) (c i t) ≤ 2 * ε := by
  let mid : Fin m → ℝ × ℝ → SphereSpace := fun i w =>
    lineMap (c i w.2 : SphereSpace) (d i w.2 : SphereSpace) (projIcc 0 1 zero_le_one w.1 : ℝ)
  have hnear : ∀ i w, dist (mid i w) (c i w.2 : SphereSpace) ≤ ε := fun i w => mem_closedBall.1 <|
    (convex_closedBall (c i w.2 : SphereSpace) ε).lineMap_mem
      (mem_closedBall_self (dist_nonneg.trans (h i w.2))) (mem_closedBall.2 (h i w.2))
      (projIcc 0 1 zero_le_one w.1).2
  have h0 : ∀ i w, mid i w ≠ 0 := fun i w =>
    ne_zero_of_dist_lt (c i w.2) ((hnear i w).trans_lt hε)
  have hrad : ∀ {z : ThreeSphere} {x : SphereSpace} (hx : x ≠ 0), x = z → radial x hx = z := fun {z
      x} hx e => by
    subst e
    exact Subtype.ext (by simp [radial, mem_sphere_zero_iff_norm.1 z.2])
  have hmid : ∀ i, Continuous (mid i) := fun i => by
    have := hc i; have := hd i
    simp only [mid, lineMap_apply_module]
    fun_prop
  refine ⟨fun i w => radial (mid i w) (h0 i w), fun i => continuous_radial (hmid i) _,
    fun i u t => ?_, fun i t => hrad _ ?_, fun i t => hrad _ ?_,
    fun i u t => dist_radial_le _ _ (hnear i (u, t))⟩
  · simp only [mid, hcp i t, hdp i t]
  · simp [mid]
  · simp [mid]

/-- **A link homotopy in the 3-sphere can be moved off a point of a given open set.**  The new
homotopy runs in the complement of the point and its ends are near the given ends. -/
theorem exists_avoiding {m : ℕ} {c c' : Fin m → ℝ → ThreeSphere} (h : Knot.LinkHomotopic c c') {V :
    Set ThreeSphere}
    (hV : IsOpen V) (hne : V.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ V, ∃ d d' : Fin m → ℝ → ↥({q}ᶜ : Set ThreeSphere), Knot.LinkHomotopic d d' ∧
      (∀ i t, dist (d i t : ThreeSphere) (c i t) ≤ ε) ∧ ∀ i t, dist (d' i t : ThreeSphere) (c' i t)
          ≤ ε := by
  classical
  obtain ⟨F, hF, hper, hF0, hF1, hdisj⟩ := h
  -- separation, and the size of the grid
  have hsep : ∀ i j, ∃ δ > 0, i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
      δ ≤ dist (F i (u, s)) (F j (u, t)) := fun i j => by
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_dist (f := fun u t => F i (u, t))
        (g := fun u t => F j (u, t)) (hF i) (hF j) fun u hu => hdisj u hu i j hij
      refine ⟨δ, hδ, fun _ u hu s t => ?_⟩
      have h2π : 0 < 2 * π := by positivity
      obtain ⟨s', hs', es⟩ := (show Function.Periodic (fun t => F i (u, t)) (2 * π) from
        fun t => hper i u t).exists_mem_Ico₀ h2π s
      obtain ⟨t', ht', et⟩ := (show Function.Periodic (fun t => F j (u, t)) (2 * π) from
        fun t => hper j u t).exists_mem_Ico₀ h2π t
      rw [show F i (u, s) = F i (u, s') from es, show F j (u, t) = F j (u, t') from et]
      exact hle u hu s' (Ico_subset_Icc_self hs') t' (Ico_subset_Icc_self ht')
  choose δ hδ hsep using hsep
  have hev : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), (∀ i j, e ≤ δ i j / 9) ∧ 4 * e ≤ ε ∧ 4 * e < 1 := by
    refine Eventually.and ?_ ((eventually_le_nhds (show 0 < ε / 4 by positivity)).filter_mono
      nhdsWithin_le_nhds |>.and ((eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)).filter_mono
        nhdsWithin_le_nhds) |>.mono fun e he => ⟨by linarith [he.1], by linarith [he.2]⟩)
    simp only [eventually_all]
    exact fun i j => nhdsWithin_le_nhds (eventually_le_nhds (div_pos (hδ i j) (by norm_num)))
  obtain ⟨e, ⟨heδ, heε, he1⟩, he0⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨Q, hQ, hQ2⟩ := ((eventually_all.2 fun i => eventually_dist_le
    (F := fun w => (F i w : SphereSpace)) (continuous_subtype_val.comp (hF i))
    (fun u t => congrArg Subtype.val (hper i u t)) (show 0 < e by exact he0)).and
    (eventually_ge_atTop 2)).exists
  set K := Q
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hK : K ≠ 0 := by omega
  -- the samples and the moving vertices
  let smp : Fin m → ℕ → ℕ → SphereSpace := fun i k r => (F i ((r : ℝ) / Q, k / K * (2 * π)) :
      SphereSpace)
  let time : ℝ → ℝ := fun u => (projIcc 0 1 zero_le_one u : ℝ) * (Q * K : ℕ)
  have htime : ∀ u, 0 ≤ time u ∧ time u ≤ (Q * K : ℕ) := fun u =>
    ⟨mul_nonneg (projIcc 0 1 zero_le_one u).2.1 (Nat.cast_nonneg _),
      mul_le_of_le_one_left (Nat.cast_nonneg _) (projIcc 0 1 zero_le_one u).2.2⟩
  let vert : Fin m → ℝ → ℕ → SphereSpace := fun i u k => polyLine Q (smp i k) (counter K Q k (time
      u))
  let G : Fin m → ℝ × ℝ → SphereSpace := fun i w => closedPoly K (vert i w.1) w.2
  have hclose : ∀ i u θ, dist (G i (u, θ)) (F i (projIcc 0 1 zero_le_one u, θ) : SphereSpace) ≤ 2 *
      e := by
    intro i u θ
    set u' : ℝ := (projIcc 0 1 zero_le_one u : ℝ)
    have hu' : u' ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one u).2
    rw [two_mul e]
    refine dist_closedPoly_le_of_near _ hK (g := fun θ => (F i (u', θ) : SphereSpace))
      (fun θ => congrArg Subtype.val (hper i u' θ)) (fun s t hst =>
        hQ i u' hu' u' hu' s t (by rw [sub_self, abs_zero]; positivity) hst) (fun k hk => ?_) θ
    obtain ⟨h1, h2, h3⟩ := counter_mem hk (htime u).1 (htime u).2
    obtain ⟨j, hj, t, ht, hj1, hj2, ej⟩ := exists_polyLine_eq (by omega : Q ≠ 0) (smp i k) h1 h2
    show dist (polyLine Q (smp i k) (counter K Q k (time u))) _ ≤ e
    rw [ej]
    have hy : time u / K = u' * Q := by
      simp only [time, u']; push_cast; field_simp
    have near : ∀ l : ℕ, l ≤ Q → |(l : ℝ) - counter K Q k (time u)| ≤ 1 →
        smp i k l ∈ closedBall ((F i (u', k / K * (2 * π)) : SphereSpace)) e := fun l hl hle => by
      refine mem_closedBall.2 (hQ i _ ⟨by positivity, (div_le_one hQ0).2 (by exact_mod_cast hl)⟩
        u' hu' _ _ ?_ (by rw [sub_self, abs_zero]; positivity))
      rw [show (l : ℝ) / Q - u' = ((l : ℝ) - u' * Q) / Q by field_simp, abs_div, abs_of_pos hQ0]
      refine div_le_div_of_nonneg_right ?_ hQ0.le
      rw [hy] at h3
      obtain ⟨a1, a2⟩ := abs_le.1 hle
      obtain ⟨b1, b2⟩ := abs_le.1 h3
      exact abs_le.2 ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    exact mem_closedBall.1 ((convex_closedBall _ _).lineMap_mem (near j hj.le hj1)
      (near (j + 1) hj hj2) ht)
  have hG0 : ∀ i w, G i w ≠ 0 := fun i w => ne_zero_of_dist_lt
    (F i (projIcc 0 1 zero_le_one w.1, w.2)) ((hclose i w.1 w.2).trans_lt (by linarith))
  -- a point off all spans of three samples
  let T := Fin m × (Fin K × Fin (Q + 1)) × (Fin K × Fin (Q + 1)) × (Fin K × Fin (Q + 1))
  let span3 : T → Submodule ℝ SphereSpace := fun z => Submodule.span ℝ
    {smp z.1 z.2.1.1 z.2.1.2, smp z.1 z.2.2.1.1 z.2.2.1.2, smp z.1 z.2.2.2.1 z.2.2.2.2}
  let W : Set SphereSpace := {x | ∃ hx : x ≠ 0, radial x hx ∈ V}
  have hWo : IsOpen W := by
    have hopen : IsOpen {x : SphereSpace | x ≠ 0} := isOpen_ne
    have hc : Continuous fun x : {x : SphereSpace | x ≠ 0} => radial (x : SphereSpace) x.2 :=
      continuous_radial continuous_subtype_val fun x => x.2
    convert hopen.isOpenMap_subtype_val _ (hV.preimage hc) using 1
    ext x
    simp [W]
  have hWne : W.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    have hv0 : (v : SphereSpace) ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.1 v.2
    refine ⟨v, hv0, ?_⟩
    rwa [show radial (v : SphereSpace) hv0 = v from Subtype.ext (by
      simp [radial, mem_sphere_zero_iff_norm.1 v.2])]
  obtain ⟨x, ⟨hx0, hxV⟩, hx⟩ := exists_mem_forall_notMem (Finset.univ.image span3)
    (by simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rintro _ ⟨z, rfl⟩
        exact span_triple_ne_top _ _ _) hWo hWne
  set q := radial x hx0 with hq
  have hqspan : ∀ i u θ, ∃ z : T, G i (u, θ) ∈ span3 z := by
    intro i u θ
    obtain ⟨k, hk, t, -, et⟩ := exists_closedPoly_eq (vert i u) hK θ
    set k' := (k + 1) % K with hk'def
    have hk' : k' < K := Nat.mod_lt _ (by omega)
    have hkk : k ≠ k' := fun e => by
      rw [hk'def] at e
      rcases Nat.lt_or_ge (k + 1) K with h | h
      · rw [Nat.mod_eq_of_lt h] at e; omega
      · rw [show k + 1 = K by omega, Nat.mod_self] at e; omega
    -- one of the two vertices does not move at this time
    have key : ∀ a b, a < K → b < K → ⌊time u⌋₊ % K ≠ b →
        ∃ z : T, vert i u a ∈ span3 z ∧ vert i u b ∈ span3 z := by
      intro a b ha hb hab
      obtain ⟨h1, h2, -⟩ := counter_mem ha (htime u).1 (htime u).2
      obtain ⟨j, hj, s, -, -, -, ej⟩ := exists_polyLine_eq (by omega : Q ≠ 0) (smp i a) h1 h2
      obtain ⟨l, hl⟩ := exists_counter_eq_natCast (Q := Q) hb (htime u).1 hab
      have hlQ : l ≤ Q := by exact_mod_cast hl ▸ (counter_mem hb (htime u).1 (htime u).2).2.1
      refine ⟨(i, (⟨a, ha⟩, ⟨j, by omega⟩), (⟨a, ha⟩, ⟨j + 1, by omega⟩), (⟨b, hb⟩, ⟨l, by omega⟩)),
        ?_, ?_⟩
      · show polyLine Q (smp i a) (counter K Q a (time u)) ∈ _
        rw [ej, lineMap_apply_module]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · show polyLine Q (smp i b) (counter K Q b (time u)) ∈ _
        rw [hl, polyLine_natCast (by omega) _ hlQ]
        exact Submodule.subset_span (by simp)
    obtain ⟨z, hz, hz'⟩ : ∃ z : T, vert i u k ∈ span3 z ∧ vert i u k' ∈ span3 z := by
      by_cases h : ⌊time u⌋₊ % K = k'
      · obtain ⟨z, h1, h2⟩ := key k' k hk' hk (h ▸ hkk.symm)
        exact ⟨z, h2, h1⟩
      · exact key k k' hk hk' h
    refine ⟨z, ?_⟩
    show closedPoly K (vert i u) θ ∈ _
    rw [et, lineMap_apply_module]
    exact add_mem (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hz')
  have hne_q : ∀ i w, radial (G i w) (hG0 i w) ≠ q := fun i w hwq => by
    obtain ⟨z, hz⟩ := hqspan i w.1 w.2
    refine hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ z)) ?_
    have e2 : x = ‖x‖ • ((q : ThreeSphere) : SphereSpace) := by
      simp [hq, radial, smul_smul, norm_ne_zero_iff.2 hx0]
    rw [e2, ← hwq]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz)
  have hnear : ∀ i u θ, dist (radial (G i (u, θ)) (hG0 i (u, θ)))
      (F i (projIcc 0 1 zero_le_one u, θ)) ≤ 4 * e := fun i u θ =>
    (dist_radial_le _ _ (hclose i u θ)).trans_eq (by ring)
  refine ⟨q, hxV, fun i t => ⟨radial (G i (0, t)) (hG0 i (0, t)), hne_q i (0, t)⟩,
    fun i t => ⟨radial (G i (1, t)) (hG0 i (1, t)), hne_q i (1, t)⟩,
    ⟨fun i w => ⟨radial (G i w) (hG0 i w), hne_q i w⟩, fun i => ?_, fun i u t => ?_,
      fun i t => rfl, fun i t => rfl, fun u hu i j hij s t hst => ?_⟩,
    fun i t => ((hnear i 0 t).trans_eq' (by rw [projIcc_left, ← hF0])).trans heε,
    fun i t => ((hnear i 1 t).trans_eq' (by rw [projIcc_right, ← hF1])).trans heε⟩
  · refine (continuous_radial ?_ (hG0 i)).subtype_mk _
    refine continuous_closedPoly_family hK (v := fun w : ℝ × ℝ => vert i w.1) (fun k => ?_)
      continuous_snd
    refine (continuous_polyLine Q (smp i k)).comp ?_
    simp only [counter, time]
    fun_prop
  · refine Subtype.ext (Subtype.ext ?_)
    simp only [radial, G, closedPoly_add_two_pi]
  · have h1 := hnear i u s
    have h2 := hnear j u t
    rw [show radial (G i (u, s)) (hG0 i (u, s)) = radial (G j (u, t)) (hG0 j (u, t)) from
      congrArg Subtype.val hst] at h1
    rw [projIcc_of_mem _ hu] at h1 h2
    have h3 := hsep i j hij u hu s t
    have h4 := heδ i j
    have h5 := dist_triangle_left (F i (u, s)) (F j (u, t)) (radial (G j (u, t)) (hG0 j (u, t)))
    have h6 := hδ i j
    linarith

/-- **Families link-homotopic in the 3-sphere that miss an open set are link-homotopic in the
complement of a point of it.** -/
theorem exists_linkHomotopic_avoiding {m : ℕ} {c c' : Fin m → ℝ → ThreeSphere}
    (h : Knot.LinkHomotopic c c') {V : Set ThreeSphere} (hV : IsOpen V) (hne : V.Nonempty)
    (hc : ∀ i t, c i t ∉ V) (hc' : ∀ i t, c' i t ∉ V) :
    ∃ q ∈ V, ∃ (hq : ∀ i t, c i t ≠ q) (hq' : ∀ i t, c' i t ≠ q),
      Knot.LinkHomotopic (M := ↥({q}ᶜ : Set ThreeSphere)) (fun i t => ⟨c i t, hq i t⟩)
        fun i t => ⟨c' i t, hq' i t⟩ := by
  obtain ⟨hcc, hcp, hcd⟩ := h.left_props
  obtain ⟨hcc', hcp', hcd'⟩ := h.symm.left_props
  obtain ⟨v, hv⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV v hv
  -- the separation of the components at the two ends
  have hsepc : ∀ {f : Fin m → ℝ → ThreeSphere}, (∀ i, Continuous (f i)) →
      (∀ i, Function.Periodic (f i) (2 * π)) → (∀ i j, i ≠ j → ∀ s t, f i s ≠ f j t) →
      ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), ∀ i j, i ≠ j → ∀ s t, e < dist (f i s) (f j t) := by
    intro f hf hfp hfd
    simp only [eventually_all]
    intro i j hij
    have hcomp : ∀ l, IsCompact (range (f l)) := fun l => by
      rw [← (hfp l).image_Icc (by positivity) 0]
      exact isCompact_Icc.image (hf l)
    obtain ⟨δ, hδ, hle⟩ := ((hcomp i).prod (hcomp j)).exists_forall_le'
      (f := fun w : ThreeSphere × ThreeSphere => dist w.1 w.2) continuous_dist.continuousOn (a :=
          0) fun w hw => by
        obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hw
        rw [dist_pos, ← hs, ← ht]
        exact hfd i j hij s t
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with e he s t
    exact he.trans_le (hle (f i s, f j t) ⟨mem_range_self s, mem_range_self t⟩)
  obtain ⟨e, ⟨⟨he1, he2⟩, he3, he4⟩, he0⟩ := ((((hsepc hcc hcp hcd).and (hsepc hcc' hcp' hcd')).and
    (((eventually_lt_nhds (show 0 < ρ / 2 by positivity)).filter_mono nhdsWithin_le_nhds).and
      ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds))).and
          self_mem_nhdsWithin).exists
  obtain ⟨q, hq, d, d', hdd, hd1, hd2⟩ := exists_avoiding h (V := ball v (ρ / 2)) isOpen_ball
    ⟨v, mem_ball_self (by positivity)⟩ (show 0 < e / 4 from div_pos he0 four_pos)
  have he0' : 0 < e := he0
  -- the ends are near the new ends, and a little move between them misses `q`
  have glue : ∀ {f : Fin m → ℝ → ThreeSphere} {g : Fin m → ℝ → ↥({q}ᶜ : Set ThreeSphere)} (hf : ∀ i
      t, f i t ∉ V),
      (∀ i, Continuous (f i)) → (∀ i, Function.Periodic (f i) (2 * π)) →
      (∀ i j, i ≠ j → ∀ s t, e < dist (f i s) (f j t)) → (∀ i, Continuous (g i)) →
      (∀ i, Function.Periodic (g i) (2 * π)) → (∀ i t, dist (g i t : ThreeSphere) (f i t) ≤ e / 4) →
      ∃ hfq : ∀ i t, f i t ≠ q,
        Knot.LinkHomotopic (fun i t => (⟨f i t, hfq i t⟩ : ↥({q}ᶜ : Set ThreeSphere))) g := by
    intro f g hf hfc hfp hfe hgc hgp hfg
    have far : ∀ i t, ρ / 2 ≤ dist (f i t) q := fun i t => by
      by_contra hlt
      refine hf i t (hball (mem_ball.2 ?_))
      have := dist_triangle (f i t) q v
      linarith [mem_ball.1 hq]
    obtain ⟨G, hG, hGp, hG0, hG1, hGd⟩ := exists_homotopy_of_dist_le (d := fun i t => (g i t :
        ThreeSphere))
      hfc (fun i => continuous_subtype_val.comp (hgc i)) hfp
      (fun i t => congrArg Subtype.val (hgp i t)) (show e / 4 < 1 by linarith) hfg
    have hGq : ∀ i w, G i w ≠ q := fun i w hw => by
      have h1 := hGd i w.1 w.2
      rw [hw] at h1
      have h2 := far i w.2
      rw [dist_comm] at h2
      linarith
    refine ⟨fun i t => hG0 i t ▸ hGq i (0, t),
      ⟨fun i w => ⟨G i w, hGq i w⟩, fun i => (hG i).subtype_mk _,
        fun i u t => Subtype.ext (hGp i u t), fun i t => Subtype.ext (hG0 i t),
        fun i t => Subtype.ext (hG1 i t), fun u _ i j hij s t hst => ?_⟩⟩
    have h1 := hGd i u s
    have h2 := hGd j u t
    rw [show G i (u, s) = G j (u, t) from congrArg Subtype.val hst] at h1
    have := hfe i j hij s t
    linarith [dist_triangle_left (f i s) (f j t) (G j (u, t))]
  obtain ⟨hdc, hdp, -⟩ := hdd.left_props
  obtain ⟨hdc', hdp', -⟩ := hdd.symm.left_props
  obtain ⟨hq1, g1⟩ := glue hc hcc hcp he1 hdc hdp hd1
  obtain ⟨hq2, g2⟩ := glue hc' hcc' hcp' he2 hdc' hdp' hd2
  exact ⟨q, hball (ball_subset_ball (by linarith) hq), hq1, hq2, (g1.trans hdd).trans g2.symm⟩

/-- **Every family of disjoint closed curves in the 3-sphere is link-homotopic to one that misses
a point of a given open set.** -/
theorem exists_linkHomotopic_missing {m : ℕ} {c : Fin m → ℝ → ThreeSphere} (hc : ∀ i, Continuous (c
    i))
    (hp : ∀ i, Function.Periodic (c i) (2 * π)) (hd : ∀ i j, i ≠ j → ∀ s t, c i s ≠ c j t)
    {V : Set ThreeSphere} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ q ∈ V, ∃ d : Fin m → ℝ → ThreeSphere, Knot.LinkHomotopic c d ∧ ∀ i t, d i t ≠ q := by
  have hrefl := Knot.LinkHomotopic.refl hc hp hd
  have hcomp : ∀ l, IsCompact (range (c l)) := fun l => by
    rw [← (hp l).image_Icc (by positivity) 0]
    exact isCompact_Icc.image (hc l)
  have hsep : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), ∀ i j, i ≠ j → ∀ s t, e < dist (c i s) (c j t) := by
    simp only [eventually_all]
    intro i j hij
    obtain ⟨δ, hδ, hle⟩ := ((hcomp i).prod (hcomp j)).exists_forall_le'
      (f := fun w : ThreeSphere × ThreeSphere => dist w.1 w.2) continuous_dist.continuousOn (a :=
          0) fun w hw => by
        obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hw
        rw [dist_pos, ← hs, ← ht]
        exact hd i j hij s t
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with e he s t
    exact he.trans_le (hle (c i s, c j t) ⟨mem_range_self s, mem_range_self t⟩)
  obtain ⟨e, ⟨he1, he2⟩, he0⟩ := ((hsep.and ((eventually_lt_nhds one_pos).filter_mono
      nhdsWithin_le_nhds)).and
    self_mem_nhdsWithin).exists
  have he0' : 0 < e := he0
  obtain ⟨q, hq, d, d', hdd, hd1, -⟩ :=
    exists_avoiding hrefl hV hne (show 0 < e / 4 by positivity)
  obtain ⟨hdc, hdp, -⟩ := hdd.left_props
  obtain ⟨G, hG, hGp, hG0, hG1, hGd⟩ := exists_homotopy_of_dist_le (d := fun i t => (d i t :
      ThreeSphere))
    hc (fun i => continuous_subtype_val.comp (hdc i)) hp
    (fun i t => congrArg Subtype.val (hdp i t)) (show e / 4 < 1 by linarith) hd1
  refine ⟨q, hq, fun i t => d i t, ⟨G, hG, hGp, hG0, hG1, fun u _ i j hij s t hst => ?_⟩,
    fun i t => (d i t).2⟩
  have h1 := hGd i u s
  have h2 := hGd j u t
  rw [hst] at h1
  linarith [he1 i j hij s t, dist_triangle_left (c i s) (c j t) (G j (u, t))]

end LinkHomotopy

end
