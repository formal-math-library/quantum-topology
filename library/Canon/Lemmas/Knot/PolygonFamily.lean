/-
Continuous families of simple closed polygons keep the class of the nearby smooth knots.
-/
import Canon.Lemmas.Diagram.PolygonSmooth
import Canon.Lemmas.Knot.Isotopy

/-!
# Families of simple closed polygons

Let the vertices of a closed polygon of `ℝ³` move continuously while the polygon stays simple.
Then the smooth knots near the polygon stay in one isotopy class: for two nearby times, one
direction serves both paths on every short interval, so the straight segment between knots near
the two of them consists of knots.

## Main results

* `Knot.isotopic_of_nearIso_polygonLoop`: the class of a simple polygon is one isotopy class.
* `Knot.nearIso_polygonLoop_of_continuousOn`: the class is constant along a family.
* `Knot.nearIso_polygonLoop_of_forall_lineMap`: the class is kept by a straight motion of the
  vertices through simple polygons.
-/

open scoped Manifold ContDiff RealInnerProductSpace

open Set Diagram

namespace Knot

variable {m : ℕ}

/-- A simple closed polygon as a one-component polygonal link. -/
theorem injOn_polygonPoint_single {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    InjOn (polygonPoint fun _ : Fin 1 => v) (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨⟨i, a⟩, s⟩ ⟨-, hs⟩ ⟨⟨j, b⟩, t⟩ ⟨-, ht⟩ h
  obtain rfl : i = j := Subsingleton.elim i j
  have h' := hv (mk_mem_prod (mem_univ a) hs) (mk_mem_prod (mem_univ b) ht) h
  simp only [Prod.mk.injEq] at h'
  rw [h'.1, h'.2]

/-- Some smooth knot is in the class of a simple closed polygon, at any scale and distance. -/
theorem exists_isNear_polygonLoop {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, IsNear
      (fun _ : Fin 1 => polygonLoop v) ρ ε L := by
  have hinj := injOn_polygonPoint_single hv
  obtain ⟨δ, hδ, hloc⟩ := exists_locDir_polygonLoop hinj
  exact Link.exists_isNear (fun _ => continuous_polygonLoop v) (fun _ => polygonLoop_periodic v)
    hδ (polygonLoop_injective hinj) hloc hρ hε

/-- The smooth knots in the class of a simple closed polygon are isotopic. -/
theorem isotopic_of_nearIso_polygonLoop {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1))
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : NearIso (fun _ : Fin 1 => polygonLoop v) L)
    (h' : NearIso (fun _ : Fin 1 => polygonLoop v) L') : L.IsotopicB L' := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := h
  obtain ⟨ρ', hρ', ε', hε', H'⟩ := h'
  obtain ⟨M, hM⟩ := exists_isNear_polygonLoop hv (lt_min hρ hρ') (lt_min hε hε')
  exact (H M (hM.mono (min_le_left _ _) (min_le_left _ _))).symm.trans
    (H' M (hM.mono (min_le_right _ _) (min_le_right _ _)))

/-- A simple closed polygon has a class. -/
theorem exists_nearIso_polygonLoop {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, NearIso
      (fun _ : Fin 1 => polygonLoop v) L := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ :=
    PD.exists_forall_isotopic_of_isNear_polygonLoop (injOn_polygonPoint_single hv)
  obtain ⟨L, hL⟩ := exists_isNear_polygonLoop hv hρ hε
  exact ⟨L, ρ, hρ, ε, hε, fun L' hL' => H L' L hL' hL⟩

/-- The path of a polygon is linear in the vertices. -/
theorem polygonLoop_sub (u v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    polygonLoop (u - v) θ = polygonLoop u θ - polygonLoop v θ := by
  simp only [polygonLoop, polygonRun, polygonPath, AffineMap.lineMap_apply_module, Pi.sub_apply]
  module

/-- The path of a polygon stays within the largest norm of its vertices. -/
theorem norm_polygonLoop_le (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (θ : ℝ) : ‖polygonLoop u θ‖ ≤ ‖u‖ := by
  rw [polygonLoop, polygonRun, polygonPath, AffineMap.lineMap_apply_module]
  set t := θ * ((m : ℝ) + 1) / (2 * Real.pi)
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0]
  have ha := norm_le_pi_norm u (polygonEdgeAt m t)
  have hb := norm_le_pi_norm u (polygonEdgeAt m t + 1)
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hb h0]

/-- The speed of the path of a polygon is at most twice the largest norm of its vertices over the
time of one edge, on an interval no longer than that time. -/
theorem norm_polygonLoop_sub_le (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) {a b : ℝ}
    (hab : a ≤ b)
    (hlen : b - a ≤ 2 * Real.pi / ((m : ℝ) + 1)) :
    ‖polygonLoop u b - polygonLoop u a‖ ≤
      2 * ‖u‖ / (2 * Real.pi / ((m : ℝ) + 1)) * (b - a) := by
  have hc : 0 < 2 * Real.pi / ((m : ℝ) + 1) := div_pos Real.two_pi_pos (by positivity)
  refine (isPLPath_polygonLoop u).norm_sub_le_of_edges hlen (fun x y _ hxy _ hfree => ?_) le_rfl
    hab le_rfl
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  -- the free interval lies within one edge
  set f : ℝ → ℝ := fun θ => θ * ((m : ℝ) + 1) / (2 * Real.pi) with hf
  have hfy : f y ≤ ⌊f x⌋ + 1 := by
    by_contra hcon
    have hmem : polygonAngle m ((⌊f x⌋ + 1 : ℤ) : ℝ) ∈ Ioo x y ∩ polygonBreaks m := by
      refine ⟨⟨?_, ?_⟩, _, rfl⟩
      · have := polygonAngle_strictMono m
          (show f x < ((⌊f x⌋ + 1 : ℤ) : ℝ) by push_cast; exact Int.lt_floor_add_one _)
        rwa [hf, polygonAngle_mul_div] at this
      · have := polygonAngle_strictMono m
          (show ((⌊f x⌋ + 1 : ℤ) : ℝ) < f y by push_cast; linarith)
        rwa [hf, polygonAngle_mul_div] at this
    rw [hfree] at hmem
    exact hmem
  have hfxy : f x ≤ f y := by
    simp only [hf]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlt.le (by positivity)) Real.two_pi_pos.le
  have e : polygonLoop u y - polygonLoop u x =
      (f y - f x) • (u (polygonEdgeAt m (f x) + 1) - u (polygonEdgeAt m (f x))) := by
    show polygonRun u (f y) - polygonRun u (f x) = _
    rw [polygonRun_of_floor_le u (f x) ((Int.floor_le _).trans hfxy) hfy,
      polygonRun_of_floor_le u (f x) (Int.floor_le _) (Int.lt_floor_add_one _).le,
      AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    module
  rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hfxy)]
  have h2 : ‖u (polygonEdgeAt m (f x) + 1) - u (polygonEdgeAt m (f x))‖ ≤ 2 * ‖u‖ :=
    (norm_sub_le _ _).trans (by
      linarith [norm_le_pi_norm u (polygonEdgeAt m (f x) + 1),
        norm_le_pi_norm u (polygonEdgeAt m (f x))])
  have e2 : f y - f x = (y - x) / (2 * Real.pi / ((m : ℝ) + 1)) := by
    simp only [hf]
    field_simp
  calc (f y - f x) * ‖u (polygonEdgeAt m (f x) + 1) - u (polygonEdgeAt m (f x))‖
      ≤ (f y - f x) * (2 * ‖u‖) := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hfxy)
    _ = _ := by rw [e2]; ring

/-- **Common directions.**  Near a simple closed polygon, one direction serves the path of the
polygon and the paths of the nearby polygons on every short interval. -/
theorem exists_common_monoRate {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ δ > 0, ∃ η > 0, ∀ u : Fin (m + 1) → EuclideanSpace ℝ (Fin 3), ‖u - v‖ ≤ η → ∀ lo, ∃ w μ,
      0 < μ ∧
      MonoRate (polygonLoop v) w μ lo (lo + δ) ∧ MonoRate (polygonLoop u) w μ lo (lo + δ) := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast two_le_of_injOn_polygonPath hv
  set γ := 2 * Real.pi / ((m : ℝ) + 1) with hγdef
  have hγ : 0 < γ := div_pos Real.two_pi_pos (by positivity)
  have hγπ : γ < Real.pi := by
    rw [hγdef, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hloc := (isPLPath_polygonLoop v).locDir hγ hγπ fun s t h =>
    (polygonLoop_injective (injOn_polygonPoint_single hv) 0 0 s t h).2
  choose w μ hμ hmono using fun k : Fin (8 * (m + 1)) => hloc ((k : ℕ) * (γ / 8))
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le_of_finite
    (fun k => μ k * γ / (4 * (‖w k‖ + 1))) fun k => by have := hμ k; positivity
  refine ⟨γ / 4, by positivity, η, hη, fun u hu lo => ?_⟩
  -- the window of a marked start that contains the interval
  set j : ℤ := ⌊lo / (γ / 8)⌋ with hj
  have hj1 : (j : ℝ) * (γ / 8) ≤ lo := (le_div_iff₀ (by positivity)).1 (Int.floor_le _)
  have hj2 : lo < ((j : ℝ) + 1) * (γ / 8) :=
    (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one _)
  have hN : (0 : ℤ) < 8 * ((m : ℤ) + 1) := by positivity
  set k : Fin (8 * (m + 1)) := ⟨(j % (8 * ((m : ℤ) + 1))).toNat, by
    have h1 := Int.emod_nonneg j hN.ne'
    have h2 := Int.emod_lt_of_pos j hN
    omega⟩ with hk
  set z : ℤ := j / (8 * ((m : ℤ) + 1)) with hz
  have hshift : lo - z * (2 * Real.pi) - (k : ℕ) * (γ / 8) = lo - j * (γ / 8) := by
    have h1 : ((k : ℕ) : ℤ) + 8 * ((m : ℤ) + 1) * z = j := by
      rw [hk, hz]
      show ((j % (8 * ((m : ℤ) + 1))).toNat : ℤ) + _ = _
      rw [Int.toNat_of_nonneg (Int.emod_nonneg j hN.ne')]
      exact Int.emod_add_mul_ediv j _
    have h2 : ((k : ℕ) : ℝ) + 8 * ((m : ℝ) + 1) * z = j := by exact_mod_cast h1
    have h3 : ((m : ℝ) + 1) * γ = 2 * Real.pi := by rw [hγdef]; field_simp
    linear_combination (-(γ / 8)) * h2 + (z : ℝ) * h3
  -- the rate for both paths on the shifted interval
  have hper : ∀ x : Fin (m + 1) → EuclideanSpace ℝ (Fin 3), ∀ θ,
      polygonLoop x (θ - z * (2 * Real.pi)) = polygonLoop x θ := fun x θ =>
    (polygonLoop_periodic x).sub_int_mul_eq z
  refine ⟨w k, μ k / 2, half_pos (hμ k), fun a b ha hab hb => ?_, fun a b ha hab hb => ?_⟩
  · have h := hmono k (a - z * (2 * Real.pi)) (b - z * (2 * Real.pi))
      (by linarith) (by linarith) (by linarith)
    rw [hper, hper] at h
    have : 0 ≤ μ k * (b - a) := mul_nonneg (hμ k).le (sub_nonneg.2 hab)
    nlinarith
  · have h := hmono k (a - z * (2 * Real.pi)) (b - z * (2 * Real.pi))
      (by linarith) (by linarith) (by linarith)
    rw [hper, hper] at h
    have hd := norm_polygonLoop_sub_le (u - v) hab (by linarith : b - a ≤ γ)
    rw [polygonLoop_sub, polygonLoop_sub] at hd
    have hs : |⟪(polygonLoop u b - polygonLoop v b) - (polygonLoop u a - polygonLoop v a), w k⟫|
        ≤ 2 * η / γ * (b - a) * ‖w k‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      refine hd.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hab))
      gcongr
    have hηk : 2 * η / γ * ‖w k‖ ≤ μ k / 2 := by
      have h4 := (le_div_iff₀ (by positivity)).1 (hηle k)
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right hηk (sub_nonneg.2 hab)
    have h6 := neg_le_of_abs_le hs
    simp only [inner_sub_left] at h h6 ⊢
    nlinarith

/-- The class of a simple closed polygon is the class of every nearby simple polygon. -/
theorem exists_forall_nearIso_polygonLoop {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ η > 0, ∀ u : Fin (m + 1) → EuclideanSpace ℝ (Fin 3), ‖u - v‖ ≤ η →
      ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      NearIso (fun _ : Fin 1 => polygonLoop v) L → NearIso (fun _ : Fin 1 => polygonLoop u) L := by
  obtain ⟨δ, hδ, η, hη, hcommon⟩ := exists_common_monoRate hv
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ _ => polygonLoop v)
    (fun _ => (continuous_polygonLoop v).comp continuous_snd) (fun _ _ => polygonLoop_periodic v)
    (fun _ => polygonLoop_injective (injOn_polygonPoint_single hv))
    (show (0 : ℝ) < δ / 4 by positivity)
  refine ⟨min η (c / 6), lt_min hη (by positivity), fun u hu L hL => ?_⟩
  obtain ⟨ρ, hρ, ε, hε, H⟩ := hL
  obtain ⟨M, hM⟩ := exists_isNear_polygonLoop hv
    (lt_min hρ (show (0 : ℝ) < δ / 4 by positivity))
    (lt_min hε (show (0 : ℝ) < c / 6 by positivity))
  refine ⟨δ / 4, by positivity, c / 6, by positivity, fun M' hM' => ?_⟩
  refine Link.IsotopicB.trans ?_ (H M (hM.mono (min_le_left _ _) (min_le_left _ _)))
  have hd : ∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 1),
      Differentiable ℝ (K i) := fun K i =>
    (K.contDiff i).differentiable (by simp)
  -- a direction for both knots between two parameters
  have hdir : ∀ s t, s ≤ t → t ≤ s + δ / 4 → ∃ w, ∀ τ ∈ Icc s t, ∀ i,
      0 < ⟪deriv (M' i) τ, w⟫ ∧ 0 < ⟪deriv (M i) τ, w⟫ := by
    intro s t hst ht
    obtain ⟨w, μ, hμ, h1, h2⟩ := hcommon u (hu.trans (min_le_left _ _)) (s - δ / 4)
    refine ⟨w, fun τ hτ i => ⟨hM'.2 i τ w μ hμ (h2.mono ?_ ?_),
      hM.2 i τ w μ hμ (h1.mono ?_ ?_)⟩⟩ <;>
      linarith [hτ.1, hτ.2, min_le_right ρ (δ / 4)]
  have hsum : ∀ a ∈ Icc (0 : ℝ) 1, ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < (1 - a) * x + a * y := by
    intro a ha x y hx hy
    nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hx.le, mul_nonneg ha.1 hy.le, ha.1, ha.2]
  refine Link.isotopic_of_segment M' M (fun a ha i t h0 => ?_) (fun a ha i j s t h => ?_)
  · obtain ⟨w, hw⟩ := hdir t t le_rfl (by linarith)
    obtain ⟨h1, h2⟩ := hw t ⟨le_rfl, le_rfl⟩ i
    have h3 := hsum a ha h1 h2
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, h0,
      inner_zero_left] at h3
    exact lt_irrefl _ h3
  · refine eq_of_farSep_of_close (hfar ())
      (g := fun i t => (1 - a) • M' i t + a • M i t)
      (fun i t => ?_) (fun i t => ?_) (fun i s t hst ht => ?_) i j s t h
    · show (1 - a) • M' i (t + 2 * Real.pi) + a • M i (t + 2 * Real.pi) = _
      rw [M'.periodic i t, M.periodic i t]
    · have e : (1 - a) • M' i t + a • M i t - polygonLoop v t =
          (1 - a) • ((M' i t - polygonLoop u t) + polygonLoop (u - v) t) +
            a • (M i t - polygonLoop v t) := by
        rw [polygonLoop_sub]
        module
      rw [e]
      have h1 : ‖(M' i t - polygonLoop u t) + polygonLoop (u - v) t‖ ≤ c / 6 + c / 6 :=
        (norm_add_le _ _).trans (add_le_add (hM'.1 i t)
          ((norm_polygonLoop_le _ _).trans (hu.trans (min_le_right _ _))))
      have h2 : ‖M i t - polygonLoop v t‖ ≤ c / 6 + c / 6 :=
        ((hM.1 i t).trans (min_le_right _ _)).trans (by linarith)
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ha.2),
        Real.norm_of_nonneg ha.1]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ha.2),
        mul_le_mul_of_nonneg_left h2 ha.1]
    · obtain ⟨w, hw⟩ := hdir s t hst.le ht
      refine ne_of_inner_deriv_pos (w := w) (g := fun t => (1 - a) • M' i t + a • M i t)
        (((hd M' i).const_smul (1 - a)).add ((hd M i).const_smul a)) hst
        (fun τ hτ => ?_)
      have hD : HasDerivAt (fun t => (1 - a) • M' i t + a • M i t)
          ((1 - a) • deriv (M' i) τ + a • deriv (M i) τ) τ :=
        ((hd M' i τ).hasDerivAt.const_smul (1 - a)).add ((hd M i τ).hasDerivAt.const_smul a)
      rw [hD.deriv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact hsum a ha (hw τ hτ i).1 (hw τ hτ i).2

/-- **Families of simple polygons.**  While the vertices of a closed polygon move continuously
and the polygon stays simple, the class of the nearby smooth knots stays the same. -/
theorem nearIso_polygonLoop_of_continuousOn {v : ℝ → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hc : ContinuousOn v (Icc 0 1))
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (polygonPath (v s)) (univ ×ˢ Ico (0 : ℝ) 1))
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    NearIso (fun _ : Fin 1 => polygonLoop (v 0)) L ↔
      NearIso (fun _ : Fin 1 => polygonLoop (v 1)) L := by
  refine isPreconnected_Icc.induction₂' (fun a b => ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1,
    NearIso (fun _ : Fin 1 => polygonLoop (v a)) L ↔
      NearIso (fun _ : Fin 1 => polygonLoop (v b)) L) ?_ ?_ (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) L
  · intro a ha
    obtain ⟨η, hη, h⟩ := exists_forall_nearIso_polygonLoop (hv a ha)
    filter_upwards [hc a ha (Metric.closedBall_mem_nhds (v a) hη), self_mem_nhdsWithin]
      with b hb hb'
    rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hb
    have key : ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        NearIso (fun _ : Fin 1 => polygonLoop (v a)) L ↔
        NearIso (fun _ : Fin 1 => polygonLoop (v b)) L := by
      refine fun L => ⟨h _ hb L, fun hL => ?_⟩
      obtain ⟨M, hM⟩ := exists_nearIso_polygonLoop (hv a ha)
      exact hM.isotopic (isotopic_of_nearIso_polygonLoop (hv b hb') (h _ hb M hM) hL)
    exact ⟨key, fun L => (key L).symm⟩
  · intro a b c _ _ _ h1 h2 L
    exact (h1 L).trans (h2 L)

/-- A straight motion of the vertices through simple polygons keeps the class. -/
theorem nearIso_polygonLoop_of_forall_lineMap {u v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      InjOn (polygonPath (AffineMap.lineMap u v s)) (univ ×ˢ Ico (0 : ℝ) 1))
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    NearIso (fun _ : Fin 1 => polygonLoop u) L ↔ NearIso (fun _ : Fin 1 => polygonLoop v) L := by
  simpa using nearIso_polygonLoop_of_continuousOn (v := fun s => AffineMap.lineMap u v s)
    AffineMap.lineMap_continuous.continuousOn h (L := L)

end Knot
