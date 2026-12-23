/-
An inscribed polygon of a link off a meridian circle.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.NearPush
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.RegularProjection

/-!
# The first polygon

A link off `obstacle a ε` that passes the half-plane of angle zero counterclockwise only has an
inscribed polygonal link in general position off the obstacle, whose clockwise edges miss that
half-plane and whose class is the image of the link.

## Main results

* `FloerLinks.GrigsbyNi.Braiding.exists_start_polygon`: the polygon.
-/

open Knot PolyLink Set Real
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {n : ℕ} {a ε : ℝ}

/-- A coordinate of a differentiable curve has the coordinate of the velocity as derivative. -/
theorem hasDerivAt_coord (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (j : Fin 3)
    (t : ℝ) : HasDerivAt (fun s => L i s j) (deriv (L i) t j) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt

/-- Near the half-plane of angle zero a link that passes it counterclockwise only moves
counterclockwise, uniformly. -/
theorem exists_crossing_margin (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hup : ∀ i t, L i t 1 = 0 → 0 ≤ L i t 0 → 0 < deriv (L i) t 1) :
    ∃ m, 0 < m ∧ ∀ i t, |L i t 1| < m → -m < L i t 0 → m ≤ deriv (L i) t 1 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin n → ℝ, ∀ i, 0 < m i ∧
      ∀ t, m i ≤ max |L i t 1| (max (-L i t 0) (deriv (L i) t 1)) := by
    suffices h : ∀ i, ∃ m : ℝ, 0 < m ∧
        ∀ t, m ≤ max |L i t 1| (max (-L i t 0) (deriv (L i) t 1)) by
      choose m hm using h
      exact ⟨m, hm⟩
    intro i
    have hc : Continuous (deriv (L i)) := (L.contDiff i).continuous_deriv (by simp)
    have hL := (L.contDiff i).continuous
    obtain ⟨m, hm, H⟩ := Perturbation.exists_pos_le_of_periodic Real.two_pi_pos
      (f := fun t => max |L i t 1| (max (-L i t 0) (deriv (L i) t 1))) (by fun_prop)
      (fun t => by simp [L.periodic i t, Perturbation.periodic_deriv (L.periodic i) t])
      (fun t => by
        by_contra h
        simp only [lt_max_iff, not_or, not_lt, abs_nonpos_iff, neg_nonpos] at h
        exact absurd (hup i t h.1 h.2.1) (not_lt.2 h.2.2))
    exact ⟨m, hm, H⟩
  obtain ⟨c, hc, hcle⟩ := exists_pos_forall_le_of_finite m fun i => (hm i).1
  refine ⟨c, hc, fun i t h1 h0 => ?_⟩
  rcases le_max_iff.1 ((hcle i).trans ((hm i).2 t)) with h | h
  · exact absurd h (not_le.2 h1)
  rcases le_max_iff.1 h with h | h
  · linarith
  · exact h

/-- **The first polygon.** -/
theorem exists_start_polygon (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hup : ∀ i t, L i t 1 = 0 → 0 ≤ L i t 0 → 0 < deriv (L i) t 1)
    (hoff : ∀ i t, L i t ∉ obstacle a ε) {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hK : ∀ i t, K i t = pushMap a ε (L i t)) :
    ∃ (P : PolyLink n) (B : Fin n → Set ℝ) (γ : ℝ) (q : Fin n → ℝ → R3),
      Realises P B γ q ∧ P.Embedded ∧ P.Generic ∧ (∀ x ∈ P.carrier, x ∉ obstacle a ε) ∧
      (∀ e ∈ P.edges, cross2 e.1 e.2 < 0 → ∀ x ∈ segment ℝ e.1 e.2, x 1 = 0 → x 0 < 0) ∧
      NearPush a ε q K := by
  obtain ⟨m₀, hm₀, δ₁, hδ₁, hspeed, -, hrate⟩ := L.exists_speed_rate
  obtain ⟨mc, hmc, hcross⟩ := exists_crossing_margin L hup
  obtain ⟨η₁, hη₁, hmargin⟩ := exists_margin (a := a) (ε := ε) (p := fun _ i t => L i t)
    (fun i => (L.contDiff i).continuous.comp continuous_snd) (fun _ i => L.periodic i)
    (fun _ _ => hoff)
  have hoffL : ∀ i t x, ‖x - L i t‖ < η₁ → x ∉ obstacle a ε :=
    hmargin 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨c, hc, hfar'⟩ := exists_farSep (K := Unit) (fun _ i t => L i t)
    (fun i => (L.contDiff i).continuous.comp continuous_snd) (fun _ i => L.periodic i)
    (fun _ i j s t h => L.injective h) (half_pos hδ₁)
  have hfar := hfar' ()
  obtain ⟨d, hd, hdc, hdm, hdη⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ c / 8 ∧ d ≤ mc / 4 ∧ d ≤ η₁ / 4 :=
    ⟨min (min (c / 8) (mc / 4)) (η₁ / 4), lt_min (lt_min (by linarith) (by linarith))
      (by linarith), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨η, hη, hηL⟩ : ∃ η, 0 < η ∧ ∀ i x y, |y - x| < η → ‖L i y - L i x‖ ≤ d := by
    choose η hη0 hη using fun i => exists_forall_norm_sub_le_of_periodic
      (L.contDiff i).continuous (L.periodic i) hd
    obtain ⟨η₀, h0, hle⟩ := exists_pos_forall_le_of_finite η hη0
    exact ⟨η₀, h0, fun i x y h => hη i x y (h.trans_le (hle i))⟩
  have hπ := Real.pi_pos
  obtain ⟨N, hN3, hNδ, hNη⟩ : ∃ N : ℕ, 3 ≤ N ∧ 2 * π / N ≤ δ₁ / 8 ∧ 2 * π / N < η := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max 3 (max (2 * π / (δ₁ / 8)) (4 * π / η)))
    simp only [max_le_iff] at hN
    have hN' : (0 : ℝ) < N := by linarith [hN.1]
    refine ⟨N, by exact_mod_cast hN.1, ?_, ?_⟩
    · rw [div_le_iff₀ hN']
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < δ₁ / 8)).1 hN.2.1
      linarith
    · rw [div_lt_iff₀ hN']
      have := (div_le_iff₀ hη).1 hN.2.2
      linarith
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  set h := 2 * π / N with hhdef
  have hh : 0 < h := by positivity
  obtain ⟨ν, hν, hνd, hνm, hνc⟩ : ∃ ν : ℝ, 0 < ν ∧ ν ≤ d ∧ 2 * ν ≤ m₀ / 4 * h ∧
      2 * ν ≤ mc / 2 * h :=
    ⟨min d (min (m₀ / 8 * h) (mc / 4 * h)), lt_min hd (lt_min (by positivity) (by positivity)),
      min_le_left _ _,
      by linarith [(min_le_right d (min (m₀ / 8 * h) (mc / 4 * h))).trans (min_le_left _ _)],
      by linarith [(min_le_right d (min (m₀ / 8 * h) (mc / 4 * h))).trans (min_le_right _ _)]⟩
  have hlen₀ : ∀ i : Fin n,
      (List.ofFn fun k : Fin N => L i (2 * π * ((k : ℕ) : ℝ) / N)).length = N :=
    fun i => List.length_ofFn
  obtain ⟨P, hPP₀, hgen⟩ := exists_generic_near
    (fun i => List.ofFn fun k : Fin N => L i (2 * π * ((k : ℕ) : ℝ) / N))
    (fun i => by rw [hlen₀ i]; exact hN3) hν
  have hlen : ∀ i, (P i).length = N := fun i => (hPP₀ i).length_eq.trans (hlen₀ i)
  set v : Fin n → ℤ → R3 := fun i => listCycle (P i) with hvdef
  have hv : ∀ i (k : ℤ), ‖v i k - L i (2 * π * k / N)‖ ≤ ν := fun i k => by
    obtain ⟨r, hr, h1, -, m, hm⟩ := exists_listCycle_eq (P i) (by rw [hlen i]; exact hN0) k
    have h2 := ((hPP₀ i).get hr (by rw [hlen₀ i, ← hlen i]; exact hr)).1
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, dist_eq_norm] at h2
    have hk : 2 * π * (k : ℝ) / N = 2 * π * (r : ℝ) / N + m * (2 * π) := by
      rw [hm, hlen i]
      push_cast
      field_simp
    simp only [hvdef]
    rw [h1, hk, (L.periodic i).int_mul m]
    exact h2.le
  set q : Fin n → ℝ → R3 := fun i => polyPath N (v i) with hqdef
  have hqper : ∀ i, Function.Periodic (q i) (2 * π) := fun i => periodic_polyPath _ fun k => by
    have h1 := listCycle_add_length (P i) k
    rwa [hlen i] at h1
  have hqcont : ∀ i, Continuous (q i) := fun i => (isPLPath_polyPath hN0 (v i)).continuous hh
  have hnext : ∀ k : ℤ, 2 * π * ((k + 1 : ℤ) : ℝ) / N = 2 * π * k / N + h := fun k => by
    push_cast
    rw [hhdef]
    ring
  have hedge : ∀ i (k : ℤ), ‖(v i (k + 1) - v i k) -
      (L i (2 * π * k / N + h) - L i (2 * π * k / N))‖ ≤ 2 * ν := fun i k => by
    rw [show (v i (k + 1) - v i k) - (L i (2 * π * k / N + h) - L i (2 * π * k / N)) =
      (v i (k + 1) - L i (2 * π * k / N + h)) - (v i k - L i (2 * π * k / N)) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hnext k ▸ hv i (k + 1), hv i k])
  -- an edge stays close to the link
  have hclose : ∀ i (k : ℤ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ τ,
      τ ∈ Icc (2 * π * k / N) (2 * π * k / N + h) →
      ‖v i k + s • (v i (k + 1) - v i k) - L i τ‖ ≤ 2 * d := by
    intro i k s hs τ hτ
    have h0 : ‖v i k - L i τ‖ ≤ 2 * d := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (L i (2 * π * k / N)) _).trans ?_
      linarith [(hv i k).trans hνd, hηL i τ (2 * π * k / N) (by rw [abs_lt]; constructor <;>
        linarith [hτ.1, hτ.2])]
    have h1 : ‖v i (k + 1) - L i τ‖ ≤ 2 * d := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (L i (2 * π * k / N + h)) _).trans ?_
      linarith [(hnext k ▸ hv i (k + 1)).trans hνd, hηL i τ (2 * π * k / N + h)
        (by rw [abs_lt]; constructor <;> linarith [hτ.1, hτ.2])]
    rw [show v i k + s • (v i (k + 1) - v i k) - L i τ =
      (1 - s) • (v i k - L i τ) + s • (v i (k + 1) - L i τ) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2), Real.norm_of_nonneg hs.1]
    nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hs.2),
      mul_le_mul_of_nonneg_left h1 hs.1]
  have hqL : ∀ i t, ‖q i t - L i t‖ ≤ 2 * d := fun i t => by
    obtain ⟨k, hk1, hk2⟩ := exists_vertex_le_lt hN0 t
    have hk3 : t ≤ 2 * π * k / N + h :=
      hk2.le.trans (le_of_eq (by rw [hhdef]; ring))
    rw [hqdef]
    simp only
    rw [polyPath_of_mem_Icc hN0 (v i) k hk1 hk2.le]
    refine hclose i k _ ⟨div_nonneg (by linarith) hh.le, ?_⟩ t ⟨hk1, hk3⟩
    rw [div_le_one hh]
    linarith
  -- the polygon advances with the link
  have hPL : ∀ i s, MonoRate (q i) (deriv (L i) s) (m₀ ^ 2 / 2) (s - δ₁ / 2) (s + δ₁ / 2) := by
    intro i s
    refine monoRate_of_local (hqcont i) fun x hxlo hxhi => ?_
    obtain ⟨k, hk1, hk2⟩ := exists_vertex_le_lt hN0 x
    have hk3 : 2 * π * ((k : ℝ) + 1) / N = 2 * π * k / N + h := by rw [hhdef]; ring
    refine ⟨2 * π * (k + 1) / N - x, by linarith, fun y hxy hy => ?_⟩
    have hchord : q i y - q i x = ((y - x) / h) • (v i (k + 1) - v i k) := by
      simp only [hqdef]
      rw [polyPath_of_mem_Icc hN0 (v i) k (hk1.trans hxy) (by linarith),
        polyPath_of_mem_Icc hN0 (v i) k hk1 hk2.le, add_sub_add_left_eq_sub, ← sub_smul, ← hhdef]
      congr 1
      ring
    have hb : m₀ ^ 2 / 2 * h ≤ ⟪v i (k + 1) - v i k, deriv (L i) s⟫_ℝ := by
      have hL := hrate i s (2 * π * k / N) (2 * π * k / N + h) (by linarith) (by linarith)
        (by linarith)
      rw [add_sub_cancel_left] at hL
      have herr := neg_le_of_abs_le ((abs_real_inner_le_norm
        ((v i (k + 1) - v i k) - (L i (2 * π * k / N + h) - L i (2 * π * k / N)))
        (deriv (L i) s)).trans
          (mul_le_mul_of_nonneg_right ((hedge i k).trans hνm) (norm_nonneg _)))
      rw [inner_sub_left] at herr
      have hw : m₀ * (h / 2 * m₀) ≤ ‖deriv (L i) s‖ * (h / 2 * m₀) :=
        mul_le_mul_of_nonneg_right (hspeed i s) (by positivity)
      linarith
    rw [hchord, real_inner_smul_left]
    calc m₀ ^ 2 / 2 * (y - x) = (y - x) / h * (m₀ ^ 2 / 2 * h) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (div_nonneg (by linarith) hh.le)
  have hLL : ∀ i s, MonoRate (L i) (deriv (L i) s) (m₀ ^ 2 / 2) (s - δ₁ / 2) (s + δ₁ / 2) :=
    fun i s x y hx hxy hy => le_trans (mul_le_mul_of_nonneg_right
      (by nlinarith [hspeed i s]) (sub_nonneg.2 hxy))
      (hrate i s x y (by linarith) hxy (by linarith))
  have hmix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, MonoRate (fun t => (1 - u) • L i t + u • q i t)
      (deriv (L i) s) (m₀ ^ 2 / 2) (s - δ₁ / 2) (s + δ₁ / 2) := by
    intro u hu i s x y hx hxy hy
    rw [show ((1 - u) • L i y + u • q i y) - ((1 - u) • L i x + u • q i x) =
      (1 - u) • (L i y - L i x) + u • (q i y - q i x) by module, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left (hLL i s x y hx hxy hy) (sub_nonneg.2 hu.2),
      mul_le_mul_of_nonneg_left (hPL i s x y hx hxy hy) hu.1]
  have hnearu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ‖(1 - u) • L i t + u • q i t - L i t‖ ≤ 2 * d := by
    intro u hu i t
    rw [show (1 - u) • L i t + u • q i t - L i t = u • (q i t - L i t) by module, norm_smul,
      Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hqL i t)
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - u) • L i s + u • q i s = (1 - u) • L j t + u • q j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := fun u hu =>
    eq_of_farSep_of_close (g := fun i t => (1 - u) • L i t + u • q i t) hfar
      (fun i t => by simp only [L.periodic i t, hqper i t])
      (fun i t => (hnearu u hu i t).trans_lt (by linarith))
      (fun i s t hst ht => (hmix u hu i s).ne (by positivity) (by linarith) hst ht)
  have hinjq : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) :=
    fun i j s t h => hinj 1 (right_mem_Icc.2 zero_le_one) i j s t (by simpa using h)
  have hR := realises_polyPath hN3 P hlen hinjq
  have hE := embedded_of_polyPath hN3 P hlen hinjq
  refine ⟨P, _, _, q, hR, hE, hgen, fun x hx => ?_, fun e he hneg x hx h1 => ?_, ?_⟩
  · rw [← hR.iUnion_range] at hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact hoffL i t _ ((hqL i t).trans_lt (by linarith))
  · by_contra h0
    rw [not_lt] at h0
    obtain ⟨i, hei⟩ := he
    obtain ⟨a₀, b₀, hg, ha₀, hb₀⟩ := hR.edge_mem i e hei
    obtain ⟨k, rfl, rfl⟩ := exists_of_isGap_vertices hN0 hg
    have hA : e.1 = v i k := by rw [← ha₀]; exact polyPath_vertex hN0 _ k
    have hB : e.2 = v i (k + 1) := by
      rw [← hb₀, show (2 * π * ((k : ℝ) + 1) / N) = 2 * π * ((k + 1 : ℤ) : ℝ) / N by
        push_cast; ring]
      exact polyPath_vertex hN0 _ _
    rw [hA, hB, mem_segment_iff] at hx
    obtain ⟨s, hs0, hs1, hxs⟩ := hx
    rw [hA, hB] at hneg
    have hpos : ∀ τ ∈ Icc (2 * π * k / N) (2 * π * k / N + h), mc ≤ deriv (L i) τ 1 := by
      intro τ hτ
      have hτd := hclose i k s ⟨hs0, hs1⟩ τ hτ
      rw [← hxs] at hτd
      have e1 := abs_le.1 ((Knot.RegularProjection.abs_coord_le_norm _ 1).trans hτd)
      have e0 := abs_le.1 ((Knot.RegularProjection.abs_coord_le_norm _ 0).trans hτd)
      simp only [PiLp.sub_apply] at e1 e0
      exact hcross i τ (by rw [abs_lt]; constructor <;> linarith [e1.1, e1.2])
        (by linarith [e0.1, e0.2])
    have hmvt := (convex_Icc (2 * π * k / N) (2 * π * k / N + h)).mul_sub_le_image_sub_of_le_deriv
      (f := fun t => L i t 1) (C := mc)
      (fun t _ => (hasDerivAt_coord L i 1 t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_coord L i 1 t).differentiableAt.differentiableWithinAt)
      (fun t ht => (hasDerivAt_coord L i 1 t).deriv.symm ▸ hpos t (interior_subset ht))
      (2 * π * k / N) (left_mem_Icc.2 (by linarith)) (2 * π * k / N + h)
      (right_mem_Icc.2 (by linarith)) (by linarith)
    rw [add_sub_cancel_left] at hmvt
    have herr := abs_le.1 ((Knot.RegularProjection.abs_coord_le_norm _ 1).trans ((hedge i k).trans hνc))
    simp only [PiLp.sub_apply] at herr
    have hrise : 0 ≤ v i (k + 1) 1 - v i k 1 := by
      nlinarith [herr.1, hmvt, mul_pos hmc hh]
    have hc2 : cross2 (v i k) (v i (k + 1)) =
        x 0 * (v i (k + 1) 1 - v i k 1) - x 1 * (v i (k + 1) 0 - v i k 0) := by
      rw [hxs]
      simp only [cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hc2, h1, zero_mul, sub_zero] at hneg
    linarith [mul_nonneg h0 hrise]
  · refine NearPush.of_segment (p₀ := fun i => L i) (fun i => (L.contDiff i).continuous) hqcont
      L.periodic hqper (δ' := δ₁ / 2) (half_pos hδ₁) hinj
      (fun u hu i s => ⟨deriv (L i) s, m₀ ^ 2 / 2, by positivity,
        (hmix u hu i s).mono (by linarith) le_rfl⟩)
      (fun u hu i t => hoffL i t _ ((hnearu u hu i t).trans_lt (by linarith))) ?_
    -- the link as its own base path
    have hδc : min (c / 3) (η₁ / 2) < c / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hδη : min (c / 3) (η₁ / 2) < η₁ := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨δ₁ / 4, by linarith, min (c / 3) (η₁ / 2), lt_min (by linarith) (by linarith),
      fun M hM => ⟨fun i t => hoffL i t _ ((hM.1 i t).trans_lt hδη), fun K' hK' => ?_⟩⟩
    refine annularIsotopic_of_isNear_segment (p := fun _ i t => L i t) (δ' := δ₁) (by linarith) hδ₁
      (fun _ _ => hfar) (fun _ _ i s => ⟨deriv (L i) s, 3 / 4 * m₀ * ‖deriv (L i) s‖, ?_,
        (hrate i s).mono (by linarith) le_rfl⟩) (fun u hu => hmargin u hu) hδc hδη M L
      (fun u hu => hM.segment ⟨fun i t => ?_, fun i x w m hm hw => ?_⟩
        (fun i => (M.contDiff i).differentiable (by simp))
        (fun i => (L.contDiff i).differentiable (by simp)) hu) hK' hK
    · have := lt_of_lt_of_le hm₀ (hspeed i s)
      positivity
    · simpa using (lt_min (by linarith : (0 : ℝ) < c / 3) (by linarith : (0 : ℝ) < η₁ / 2)).le
    · have hd : HasDerivAt (fun y => ⟪L i y, w⟫_ℝ - m * y) (⟪deriv (L i) x, w⟫_ℝ - m * 1) x := by
        have h1 := (((L.contDiff i).differentiable (by simp) x).hasDerivAt.inner ℝ
          (hasDerivAt_const x w))
        simp only [inner_zero_right, zero_add] at h1
        exact h1.sub ((hasDerivAt_id x).const_mul m)
      have hmono : MonotoneOn (fun y => ⟪L i y, w⟫_ℝ - m * y) (Icc (x - δ₁ / 4) (x + δ₁ / 4)) :=
        fun y hy z hz hyz => by
          have := hw y z hy.1 hyz hz.2
          rw [inner_sub_left] at this
          linarith
      have := hmono.derivWithin_nonneg (x := x)
      rw [(hd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc (by linarith) x
        ⟨by linarith, by linarith⟩)] at this
      linarith

end FloerLinks.GrigsbyNi.Braiding

end
