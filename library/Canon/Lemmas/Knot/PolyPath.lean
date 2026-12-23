/-
The closed polygon through a periodic sequence of points, and the polygons inscribed in a link.
-/
import Canon.Lemmas.Knot.PLPath
import Canon.Lemmas.Knot.Mollify
import Canon.Lemmas.Knot.Perturbation

/-!
# Polygons inscribed in a link

* `Knot.polyPath N v`: the closed polygon through the points `v k`, `k : ℤ`, that passes `v k` at
  the parameter `2πk/N`; it is a piecewise linear path (`Knot.isPLPath_polyPath`).
* `Knot.monoRate_of_local`: a continuous path that advances locally in a direction at a given rate
  advances in that direction at that rate on the whole interval.
* `Knot.Link.exists_nearIso_polyPath`: for a link `L` and all large `N`, every polygon with `N`
  vertices per component close enough to the points `L i (2πk/N)` is injective, and the links
  near it are isotopic to `L`.
-/

open scoped Manifold ContDiff InnerProductSpace

namespace Knot

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The closed polygon through the points `v k`: the path that runs from `v k` to `v (k + 1)` at
constant speed while the parameter runs from `2πk/N` to `2π(k+1)/N`. -/
noncomputable def polyPath (N : ℕ) (v : ℤ → E) (t : ℝ) : E :=
  v ⌊N * t / (2 * Real.pi)⌋ + Int.fract (N * t / (2 * Real.pi)) •
    (v (⌊N * t / (2 * Real.pi)⌋ + 1) - v ⌊N * t / (2 * Real.pi)⌋)

/-- The polygon on the edge from `v k` to `v (k + 1)`. -/
theorem polyPath_of_mem_Icc {N : ℕ} (hN : 0 < N) (v : ℤ → E) (k : ℤ) {t : ℝ}
    (h1 : 2 * Real.pi * k / N ≤ t) (h2 : t ≤ 2 * Real.pi * (k + 1) / N) :
    polyPath N v t =
      v k + ((t - 2 * Real.pi * k / N) / (2 * Real.pi / N)) • (v (k + 1) - v k) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx1 : (k : ℝ) ≤ N * t / (2 * Real.pi) := by
    rw [le_div_iff₀ hπ]
    rw [div_le_iff₀ hN'] at h1
    linarith
  have hx2 : N * t / (2 * Real.pi) ≤ k + 1 := by
    rw [div_le_iff₀ hπ]
    rw [le_div_iff₀ hN'] at h2
    linarith
  have hcoef : (t - 2 * Real.pi * k / N) / (2 * Real.pi / N) = N * t / (2 * Real.pi) - k := by
    field_simp
  rw [hcoef]
  unfold polyPath
  rcases hx2.lt_or_eq with hlt | heq
  · have hfl : ⌊N * t / (2 * Real.pi)⌋ = k := Int.floor_eq_iff.2 ⟨hx1, hlt⟩
    rw [Int.fract, hfl]
  · have hfl : ⌊N * t / (2 * Real.pi)⌋ = k + 1 := by
      rw [heq]
      exact_mod_cast Int.floor_intCast (k + 1)
    have hfr : Int.fract (N * t / (2 * Real.pi)) = 0 := by
      rw [Int.fract, hfl, heq]
      push_cast
      ring
    rw [hfr, hfl, heq]
    simp

/-- The polygon passes the point `v k` at the parameter `2πk/N`. -/
theorem polyPath_vertex {N : ℕ} (hN : 0 < N) (v : ℤ → E) (k : ℤ) :
    polyPath N v (2 * Real.pi * k / N) = v k := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [polyPath_of_mem_Icc hN v k le_rfl
    (div_le_div_of_nonneg_right (by nlinarith [Real.two_pi_pos]) hN'.le)]
  simp

/-- The polygon through an `N`-periodic sequence of points is a closed curve of period `2π`. -/
theorem periodic_polyPath {N : ℕ} (v : ℤ → E) (hv : ∀ k, v (k + N) = v k) :
    Function.Periodic (polyPath N v) (2 * Real.pi) := by
  intro t
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have e : (N : ℝ) * (t + 2 * Real.pi) / (2 * Real.pi) = N * t / (2 * Real.pi) + N := by
    field_simp
  unfold polyPath
  rw [e, Int.floor_add_natCast, Int.fract_add_natCast, hv,
    show ⌊(N : ℝ) * t / (2 * Real.pi)⌋ + (N : ℤ) + 1 = ⌊(N : ℝ) * t / (2 * Real.pi)⌋ + 1 + N by ring,
    hv]

/-- An affine function of one real variable is determined by its values at two points. -/
theorem affine_two_point (c d : E) (t₀ h a b x : ℝ) (hab : a ≠ b) (hh : h ≠ 0) :
    c + ((x - t₀) / h) • d = (c + ((a - t₀) / h) • d) +
      ((x - a) / (b - a)) • ((c + ((b - t₀) / h) • d) - (c + ((a - t₀) / h) • d)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have key : (x - t₀) / h = (a - t₀) / h + (x - a) / (b - a) * ((b - t₀) / h - (a - t₀) / h) := by
    field_simp
    ring
  rw [key]
  module

/-- The polygon through the points `v k` is piecewise linear, with break points `2πk/N`. -/
theorem isPLPath_polyPath {N : ℕ} (hN : 0 < N) (v : ℤ → E) :
    IsPLPath {x : ℝ | ∃ k : ℤ, x = 2 * Real.pi * k / N} (2 * Real.pi / N) (polyPath N v) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · rintro b ⟨k, rfl⟩ b' ⟨k', rfl⟩ hbb'
    have hkk' : k < k' := by
      by_contra hcon
      push Not at hcon
      have : (k' : ℝ) ≤ k := by exact_mod_cast hcon
      have : 2 * Real.pi * k' / N ≤ 2 * Real.pi * k / N :=
        div_le_div_of_nonneg_right (by nlinarith) hN'.le
      linarith
    have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
    have e : 2 * Real.pi * k' / N - 2 * Real.pi * k / N = 2 * Real.pi * (k' - k) / N := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) hN'.le
  · intro a b hab hfree x hx
    set k := ⌊N * a / (2 * Real.pi)⌋ with hk
    have hka : 2 * Real.pi * k / N ≤ a := by
      rw [div_le_iff₀ hN']
      have := Int.floor_le (N * a / (2 * Real.pi))
      rw [le_div_iff₀ hπ] at this
      linarith
    have hak : a < 2 * Real.pi * (k + 1) / N := by
      rw [lt_div_iff₀ hN']
      have := Int.lt_floor_add_one (N * a / (2 * Real.pi))
      rw [div_lt_iff₀ hπ] at this
      linarith
    have hbk : b ≤ 2 * Real.pi * (k + 1) / N := by
      by_contra hcon
      push Not at hcon
      have hmem : 2 * Real.pi * (k + 1) / N ∈ Set.Ioo a b ∩
          {x : ℝ | ∃ k : ℤ, x = 2 * Real.pi * k / N} :=
        ⟨⟨hak, hcon⟩, k + 1, by push_cast; ring⟩
      rw [hfree] at hmem
      exact hmem
    rw [polyPath_of_mem_Icc hN v k (hka.trans hx.1) (hx.2.trans hbk),
      polyPath_of_mem_Icc hN v k hka (hab.le.trans hbk),
      polyPath_of_mem_Icc hN v k (hka.trans hab.le) hbk]
    exact affine_two_point _ _ _ _ a b x hab.ne (div_pos hπ hN').ne'

/-- Every parameter lies on an edge of the polygon: between two consecutive break points. -/
theorem exists_vertex_le_lt {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ∃ k : ℤ, 2 * Real.pi * k / N ≤ x ∧ x < 2 * Real.pi * (k + 1) / N := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨⌊N * x / (2 * Real.pi)⌋, ?_, ?_⟩
  · rw [div_le_iff₀ hN']
    have := Int.floor_le (N * x / (2 * Real.pi))
    rw [le_div_iff₀ hπ] at this
    linarith
  · rw [lt_div_iff₀ hN']
    have := Int.lt_floor_add_one (N * x / (2 * Real.pi))
    rw [div_lt_iff₀ hπ] at this
    linarith

end Module

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- **From local to global rates.**  A continuous path that, from every parameter `x` of an
interval, advances in the direction `w` at rate at least `m` for a short while, advances in the
direction `w` at rate at least `m` on the whole interval. -/
theorem monoRate_of_local {q : ℝ → F} (hq : Continuous q) {w : F} {m lo hi : ℝ}
    (hloc : ∀ x, lo ≤ x → x < hi → ∃ r, 0 < r ∧ ∀ y, x ≤ y → y ≤ x + r →
      m * (y - x) ≤ ⟪q y - q x, w⟫_ℝ) : MonoRate q w m lo hi := by
  intro a b ha hab hb
  have hφ : Continuous fun t => ⟪q t, w⟫_ℝ - m * t :=
    (hq.inner continuous_const).sub (continuous_const.mul continuous_id)
  have hsub : Set.Icc a b ⊆ {y | ⟪q a, w⟫_ℝ - m * a ≤ ⟪q y, w⟫_ℝ - m * y} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · exact (isClosed_le continuous_const hφ).inter isClosed_Icc
    · exact le_refl (⟪q a, w⟫_ℝ - m * a)
    · intro x hx y hy
      obtain ⟨r, hr, H⟩ := hloc x (ha.trans hx.2.1) (lt_of_lt_of_le hx.2.2 hb)
      have hxy : x < y := hy
      refine ⟨min y (x + r), ?_, lt_min hxy (by linarith), min_le_left _ _⟩
      have h1 := H (min y (x + r)) (le_min hxy.le (by linarith)) (min_le_right _ _)
      rw [inner_sub_left] at h1
      have hxs : ⟪q a, w⟫_ℝ - m * a ≤ ⟪q x, w⟫_ℝ - m * x := hx.1
      show ⟪q a, w⟫_ℝ - m * a ≤ ⟪q (min y (x + r)), w⟫_ℝ - m * min y (x + r)
      linarith
  have h2 : ⟪q a, w⟫_ℝ - m * a ≤ ⟪q b, w⟫_ℝ - m * b := hsub ⟨hab, le_rfl⟩
  rw [inner_sub_left]
  linarith

namespace Link

/-- **Speed and direction of a link.**  For a link `L` in an inner product space there are
`m₀ > 0` and `δ₁ > 0` such that the speed of every component is at least `m₀`, and over every
interval of radius `δ₁` around a parameter `s` the component advances in the direction of its
velocity at `s`, at rate at least `3/4 * m₀ * ‖deriv (L i) s‖`. -/
theorem exists_speed_rate (L : Link 𝓘(ℝ, F) F n) :
    ∃ m₀, 0 < m₀ ∧ ∃ δ₁, 0 < δ₁ ∧ (∀ i t, m₀ ≤ ‖deriv (L i) t‖) ∧
      (∀ i s τ, |τ - s| ≤ δ₁ →
        3 / 4 * m₀ * ‖deriv (L i) s‖ ≤ ⟪deriv (L i) τ, deriv (L i) s⟫_ℝ) ∧
      ∀ i s, MonoRate (L i) (deriv (L i) s) (3 / 4 * m₀ * ‖deriv (L i) s‖) (s - δ₁) (s + δ₁) := by
  have hdc : ∀ i, Continuous (deriv (L i)) := fun i => (L.contDiff i).continuous_deriv (by simp)
  have hdper : ∀ i, Function.Periodic (deriv (L i)) (2 * Real.pi) := fun i =>
    Perturbation.periodic_deriv (L.periodic i)
  have hm : ∀ i, ∃ m, 0 < m ∧ ∀ t, m ≤ ‖deriv (L i) t‖ := fun i => by
    obtain ⟨m, hm, H⟩ := Perturbation.exists_pos_le_of_periodic Real.two_pi_pos (hdc i).norm
      (fun t => by simp [hdper i t]) (fun t => norm_pos_iff.2 (L.deriv_ne_zero i t))
    exact ⟨m, hm, H⟩
  choose m hm0 hmle using hm
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_of_finite m hm0
  have hη : ∀ i, ∃ η, 0 < η ∧ ∀ x y, |y - x| < η → ‖deriv (L i) y - deriv (L i) x‖ ≤ m₀ / 4 :=
    fun i => exists_forall_norm_sub_le_of_periodic (hdc i) (hdper i) (by linarith)
  choose η hη0 hηle using hη
  obtain ⟨η₀, hη₀, hη₀le⟩ := exists_pos_forall_le_of_finite η hη0
  have hspeed : ∀ i t, m₀ ≤ ‖deriv (L i) t‖ := fun i t => (hm₀le i).trans (hmle i t)
  have hpt : ∀ i s τ, |τ - s| ≤ η₀ / 2 →
      3 / 4 * m₀ * ‖deriv (L i) s‖ ≤ ⟪deriv (L i) τ, deriv (L i) s⟫_ℝ := by
    intro i s τ hτ
    have h1 : ‖deriv (L i) τ - deriv (L i) s‖ ≤ m₀ / 4 :=
      hηle i s τ (lt_of_le_of_lt hτ (by linarith [hη₀le i]))
    have h2 : ⟪deriv (L i) τ, deriv (L i) s⟫_ℝ =
        ‖deriv (L i) s‖ ^ 2 + ⟪deriv (L i) τ - deriv (L i) s, deriv (L i) s⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have h3 := neg_le_of_abs_le
      (abs_real_inner_le_norm (deriv (L i) τ - deriv (L i) s) (deriv (L i) s))
    have h4 := hspeed i s
    have h5 : ‖deriv (L i) τ - deriv (L i) s‖ * ‖deriv (L i) s‖ ≤ m₀ / 4 * ‖deriv (L i) s‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [h2]
    nlinarith [norm_nonneg (deriv (L i) s)]
  refine ⟨m₀, hm₀, η₀ / 2, by linarith, hspeed, hpt, fun i s => ?_⟩
  intro a b ha hab hb
  have hd : ∀ τ, HasDerivAt (fun x => ⟪L i x, deriv (L i) s⟫_ℝ)
      ⟪deriv (L i) τ, deriv (L i) s⟫_ℝ τ := by
    intro τ
    have h1 := (((L.contDiff i).differentiable (by simp)) τ).hasDerivAt.inner ℝ
      (hasDerivAt_const τ (deriv (L i) s))
    simpa using h1
  have key := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (s - η₀ / 2) (s + η₀ / 2))
    (f := fun x => ⟪L i x, deriv (L i) s⟫_ℝ) (C := 3 / 4 * m₀ * ‖deriv (L i) s‖)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      exact hpt i s x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩ hab
  rw [inner_sub_left]
  exact key

/-- **Polygons inscribed in a link.**  For a link `L` in an inner product space there are `N₀`
and `ε₁ > 0` such that, for every `N ≥ N₀` and all `N`-periodic sequences of points `v i k` within
`ε₁ / N` of the points `L i (2πk/N)` of the link, the closed polygons through these points form
an injective family, and every link near this family of polygons is isotopic to `L`. -/
theorem exists_nearIso_polyPath (L : Link 𝓘(ℝ, F) F n) :
    ∃ N₀ : ℕ, ∃ ε₁, 0 < ε₁ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ v : Fin n → ℤ → F,
      (∀ i k, v i (k + N) = v i k) →
      (∀ i k, ‖v i k - L i (2 * Real.pi * k / N)‖ ≤ ε₁ / N) →
        NearIso (fun i => polyPath N (v i)) L ∧
          ∀ i j s t, polyPath N (v i) s = polyPath N (v j) t →
            i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨m₀, hm₀, δ₁, hδ₁, hspeed, hpt, hrate⟩ := L.exists_speed_rate
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ i t => L i t)
    (fun i => ((L.contDiff i).continuous).comp continuous_snd) (fun _ i => L.periodic i)
    (fun _ i j s t h => L.injective h) (half_pos hδ₁)
  have hfar' : FarSep (fun i t => L i t) (δ₁ / 2) c := hfar ()
  have hη : ∀ i, ∃ η, 0 < η ∧ ∀ x y, |y - x| < η → ‖L i y - L i x‖ ≤ c / 8 := fun i =>
    exists_forall_norm_sub_le_of_periodic (L.contDiff i).continuous (L.periodic i) (by linarith)
  choose η hη0 hηle using hη
  obtain ⟨η₀, hη₀, hη₀le⟩ := exists_pos_forall_le_of_finite η hη0
  have hh₀pos : 0 < min (δ₁ / 8) (η₀ / 2) := lt_min (by linarith) (by linarith)
  have hπ := Real.two_pi_pos
  have hπ' := Real.pi_pos
  refine ⟨⌈2 * Real.pi / min (δ₁ / 8) (η₀ / 2)⌉₊ + 1, min (c / 8) (Real.pi * m₀ / 4),
    lt_min (by linarith) (by positivity), ?_⟩
  intro N hN v hv hclose
  have hNpos : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hhpos : 0 < 2 * Real.pi / N := div_pos hπ hN'
  have hhle : 2 * Real.pi / N ≤ min (δ₁ / 8) (η₀ / 2) := by
    have h1 : 2 * Real.pi / min (δ₁ / 8) (η₀ / 2) ≤ N := by
      have h2 := Nat.le_ceil (2 * Real.pi / min (δ₁ / 8) (η₀ / 2))
      have h3 : ((⌈2 * Real.pi / min (δ₁ / 8) (η₀ / 2)⌉₊ : ℕ) : ℝ) + 1 ≤ N := by
        exact_mod_cast hN
      linarith
    rw [div_le_iff₀ hN']
    rw [div_le_iff₀ hh₀pos] at h1
    linarith
  have hhδ : 2 * Real.pi / N ≤ δ₁ / 8 := hhle.trans (min_le_left _ _)
  have hhη : 2 * Real.pi / N < η₀ := lt_of_le_of_lt (hhle.trans (min_le_right _ _)) (by linarith)
  have hε₁pos : 0 < min (c / 8) (Real.pi * m₀ / 4) := lt_min (by linarith) (by positivity)
  have hε₁c : min (c / 8) (Real.pi * m₀ / 4) / N ≤ c / 8 :=
    (div_le_self hε₁pos.le h1N).trans (min_le_left _ _)
  have hε₁m : 2 * (min (c / 8) (Real.pi * m₀ / 4) / N) ≤ m₀ / 4 * (2 * Real.pi / N) := by
    have h1 : min (c / 8) (Real.pi * m₀ / 4) / N ≤ Real.pi * m₀ / 4 / N :=
      div_le_div_of_nonneg_right (min_le_right _ _) hN'.le
    have e : m₀ / 4 * (2 * Real.pi / N) = 2 * (Real.pi * m₀ / 4 / N) := by ring
    rw [e]
    linarith
  have hstep : ∀ k : ℤ, 2 * Real.pi * (k + 1) / N = 2 * Real.pi * k / N + 2 * Real.pi / N := by
    intro k
    ring
  have hPL : ∀ i, IsPLPath {x : ℝ | ∃ k : ℤ, x = 2 * Real.pi * k / N} (2 * Real.pi / N)
      (polyPath N (v i)) := fun i => isPLPath_polyPath hNpos (v i)
  have hpc : ∀ i, Continuous (polyPath N (v i)) := fun i => (hPL i).continuous hhpos
  have hpper : ∀ i, Function.Periodic (polyPath N (v i)) (2 * Real.pi) := fun i =>
    periodic_polyPath (v i) (hv i)
  -- the polygon advances in the direction of the velocity of the link
  have hP : ∀ i s lo hi, s - δ₁ + 2 * Real.pi / N ≤ lo → hi ≤ s + δ₁ - 2 * Real.pi / N →
      MonoRate (polyPath N (v i)) (deriv (L i) s) (m₀ ^ 2 / 2) lo hi := by
    intro i s lo hi hlo hhi
    refine monoRate_of_local (hpc i) (fun x hxlo hxhi => ?_)
    obtain ⟨k, hk1, hk2⟩ := exists_vertex_le_lt hNpos x
    refine ⟨2 * Real.pi * (k + 1) / N - x, by linarith, fun y hxy hy => ?_⟩
    have hy' : y ≤ 2 * Real.pi * (k + 1) / N := by linarith
    have hchord : polyPath N (v i) y - polyPath N (v i) x =
        ((y - x) / (2 * Real.pi / N)) • (v i (k + 1) - v i k) := by
      rw [polyPath_of_mem_Icc hNpos (v i) k (hk1.trans hxy) hy',
        polyPath_of_mem_Icc hNpos (v i) k hk1 hk2.le, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      ring
    have hedge : m₀ ^ 2 / 2 * (2 * Real.pi / N) ≤ ⟪v i (k + 1) - v i k, deriv (L i) s⟫_ℝ := by
      have e : v i (k + 1) - v i k =
          (L i (2 * Real.pi * (k + 1) / N) - L i (2 * Real.pi * k / N)) +
            ((v i (k + 1) - L i (2 * Real.pi * (k + 1) / N)) -
              (v i k - L i (2 * Real.pi * k / N))) := by
        abel
      have hL := hrate i s (2 * Real.pi * k / N) (2 * Real.pi * (k + 1) / N)
        (by rw [hstep] at hk2; linarith) (by rw [hstep]; linarith) (by rw [hstep]; linarith)
      have hc0 := hclose i k
      have hc1 := hclose i (k + 1)
      push_cast at hc1
      have hn : ‖(v i (k + 1) - L i (2 * Real.pi * (k + 1) / N)) -
          (v i k - L i (2 * Real.pi * k / N))‖ ≤ 2 * (min (c / 8) (Real.pi * m₀ / 4) / N) :=
        (norm_sub_le _ _).trans (by linarith)
      have herr := neg_le_of_abs_le (abs_real_inner_le_norm
        ((v i (k + 1) - L i (2 * Real.pi * (k + 1) / N)) - (v i k - L i (2 * Real.pi * k / N)))
        (deriv (L i) s))
      have hwn := hspeed i s
      have hw0 := norm_nonneg (deriv (L i) s)
      have hprod : ‖(v i (k + 1) - L i (2 * Real.pi * (k + 1) / N)) -
          (v i k - L i (2 * Real.pi * k / N))‖ * ‖deriv (L i) s‖ ≤
          m₀ / 4 * (2 * Real.pi / N) * ‖deriv (L i) s‖ :=
        mul_le_mul_of_nonneg_right (hn.trans hε₁m) hw0
      have hstep' : 2 * Real.pi * (k + 1) / N - 2 * Real.pi * k / N = 2 * Real.pi / N := by
        rw [hstep]
        ring
      rw [hstep'] at hL
      have h6 : m₀ * (2 * Real.pi / N) * m₀ ≤ m₀ * (2 * Real.pi / N) * ‖deriv (L i) s‖ :=
        mul_le_mul_of_nonneg_left hwn (by positivity)
      rw [e, inner_add_left]
      linarith
    rw [hchord, real_inner_smul_left]
    have hfrac : 0 ≤ (y - x) / (2 * Real.pi / N) := div_nonneg (by linarith) hhpos.le
    calc m₀ ^ 2 / 2 * (y - x) = (y - x) / (2 * Real.pi / N) * (m₀ ^ 2 / 2 * (2 * Real.pi / N)) := by
          field_simp
      _ ≤ (y - x) / (2 * Real.pi / N) * ⟪v i (k + 1) - v i k, deriv (L i) s⟫_ℝ :=
          mul_le_mul_of_nonneg_left hedge hfrac
  -- the polygon is close to the link
  have hpL : ∀ i t, ‖polyPath N (v i) t - L i t‖ ≤ c / 4 := by
    intro i t
    obtain ⟨k, hk1, hk2⟩ := exists_vertex_le_lt hNpos t
    have hk2' := hk2
    rw [hstep] at hk2'
    have hvk : ‖v i k - L i t‖ ≤ c / 4 := by
      have e : v i k - L i t = (v i k - L i (2 * Real.pi * k / N)) +
          (L i (2 * Real.pi * k / N) - L i t) := by abel
      rw [e]
      have h2 : ‖L i (2 * Real.pi * k / N) - L i t‖ ≤ c / 8 :=
        hηle i t _ (by rw [abs_lt]; constructor <;> linarith [hη₀le i])
      exact (norm_add_le _ _).trans (by linarith [(hclose i k).trans hε₁c])
    have hvk1 : ‖v i (k + 1) - L i t‖ ≤ c / 4 := by
      have e : v i (k + 1) - L i t = (v i (k + 1) - L i (2 * Real.pi * (k + 1) / N)) +
          (L i (2 * Real.pi * (k + 1) / N) - L i t) := by abel
      rw [e]
      have h2 : ‖L i (2 * Real.pi * (k + 1) / N) - L i t‖ ≤ c / 8 :=
        hηle i t _ (by rw [abs_lt, hstep]; constructor <;> linarith [hη₀le i])
      have hc1 := hclose i (k + 1)
      push_cast at hc1
      exact (norm_add_le _ _).trans (by linarith [hc1.trans hε₁c])
    have hl0 : 0 ≤ (t - 2 * Real.pi * k / N) / (2 * Real.pi / N) :=
      div_nonneg (by linarith) hhpos.le
    have hl1 : (t - 2 * Real.pi * k / N) / (2 * Real.pi / N) ≤ 1 := by
      rw [div_le_one hhpos]
      linarith
    have e : polyPath N (v i) t - L i t =
        (1 - (t - 2 * Real.pi * k / N) / (2 * Real.pi / N)) • (v i k - L i t) +
          ((t - 2 * Real.pi * k / N) / (2 * Real.pi / N)) • (v i (k + 1) - L i t) := by
      rw [polyPath_of_mem_Icc hNpos (v i) k hk1 hk2.le]
      module
    rw [e]
    calc ‖(1 - (t - 2 * Real.pi * k / N) / (2 * Real.pi / N)) • (v i k - L i t) +
          ((t - 2 * Real.pi * k / N) / (2 * Real.pi / N)) • (v i (k + 1) - L i t)‖
        ≤ ‖(1 - (t - 2 * Real.pi * k / N) / (2 * Real.pi / N)) • (v i k - L i t)‖ +
          ‖((t - 2 * Real.pi * k / N) / (2 * Real.pi / N)) • (v i (k + 1) - L i t)‖ :=
          norm_add_le _ _
      _ = (1 - (t - 2 * Real.pi * k / N) / (2 * Real.pi / N)) * ‖v i k - L i t‖ +
          (t - 2 * Real.pi * k / N) / (2 * Real.pi / N) * ‖v i (k + 1) - L i t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hl0,
            Real.norm_of_nonneg (sub_nonneg.2 hl1)]
      _ ≤ (1 - (t - 2 * Real.pi * k / N) / (2 * Real.pi / N)) * (c / 4) +
          (t - 2 * Real.pi * k / N) / (2 * Real.pi / N) * (c / 4) :=
          add_le_add (mul_le_mul_of_nonneg_left hvk (sub_nonneg.2 hl1))
            (mul_le_mul_of_nonneg_left hvk1 hl0)
      _ = c / 4 := by ring
  -- the polygon is injective
  have hinj : ∀ i j s t, polyPath N (v i) s = polyPath N (v j) t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    eq_of_farSep_of_close hfar' hpper (fun i t => lt_of_le_of_lt (hpL i t) (by linarith))
      (fun i s t hst ht => (hP i s s t (by linarith) (by linarith)).ne (by positivity)
        le_rfl hst le_rfl)
  refine ⟨?_, hinj⟩
  -- the links near the polygon are isotopic to `L`, by the straight-line isotopy
  refine ⟨δ₁ / 8, by linarith, c / 8, by linarith, fun M hM => ?_⟩
  have hd : ∀ (K : Link 𝓘(ℝ, F) F n) (i : Fin n), Differentiable ℝ (K i) := fun K i =>
    (K.contDiff i).differentiable (by simp)
  have hMdir : ∀ i s τ, s ≤ τ → τ ≤ s + δ₁ / 2 →
      0 < ⟪deriv (M i) τ, deriv (L i) s⟫_ℝ := by
    intro i s τ h1 h2
    exact hM.2 i τ _ (m₀ ^ 2 / 2) (by positivity)
      (hP i s (τ - δ₁ / 8) (τ + δ₁ / 8) (by linarith) (by linarith))
  have hLdir : ∀ i s τ, s ≤ τ → τ ≤ s + δ₁ / 2 →
      0 < ⟪deriv (L i) τ, deriv (L i) s⟫_ℝ := by
    intro i s τ h1 h2
    have h3 := hpt i s τ (abs_le.2 ⟨by linarith, by linarith⟩)
    have h4 := hspeed i s
    have h5 : 0 < 3 / 4 * m₀ * ‖deriv (L i) s‖ := by
      have : 0 < ‖deriv (L i) s‖ := lt_of_lt_of_le hm₀ h4
      positivity
    linarith
  have hcomb : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i s τ, s ≤ τ → τ ≤ s + δ₁ / 2 →
      0 < ⟪(1 - a) • deriv (M i) τ + a • deriv (L i) τ, deriv (L i) s⟫_ℝ := by
    intro a ha i s τ h1 h2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hx := hMdir i s τ h1 h2
    have hy := hLdir i s τ h1 h2
    rcases ha.2.lt_or_eq with hlt | heq
    · have h3 : 0 < (1 - a) * ⟪deriv (M i) τ, deriv (L i) s⟫_ℝ := mul_pos (sub_pos.2 hlt) hx
      have h4 : 0 ≤ a * ⟪deriv (L i) τ, deriv (L i) s⟫_ℝ := mul_nonneg ha.1 hy.le
      linarith
    · rw [heq]
      simpa using hy
  refine isotopic_of_segment M L (fun a ha i t => ?_) (fun a ha i j s t heq => ?_)
  · intro h0
    have h1 := hcomb a ha i t t le_rfl (by linarith)
    rw [h0, inner_zero_left] at h1
    exact lt_irrefl _ h1
  · refine eq_of_farSep_of_close hfar' (g := fun i t => (1 - a) • M i t + a • L i t)
      (fun i t => ?_) (fun i t => ?_) (fun i s t hst ht => ?_) i j s t heq
    · show (1 - a) • M i (t + 2 * Real.pi) + a • L i (t + 2 * Real.pi) = _
      rw [M.periodic i t, L.periodic i t]
    · have e : (1 - a) • M i t + a • L i t - L i t = (1 - a) • (M i t - L i t) := by module
      have hML : ‖M i t - L i t‖ ≤ c / 8 + c / 4 := by
        have e2 : M i t - L i t = (M i t - polyPath N (v i) t) + (polyPath N (v i) t - L i t) := by
          abel
        rw [e2]
        exact (norm_add_le _ _).trans (add_le_add (hM.1 i t) (hpL i t))
      show ‖(1 - a) • M i t + a • L i t - L i t‖ < c / 2
      rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ha.2)]
      calc (1 - a) * ‖M i t - L i t‖ ≤ 1 * (c / 8 + c / 4) :=
            mul_le_mul (by linarith [ha.1]) hML (norm_nonneg _) zero_le_one
        _ < c / 2 := by linarith
    · have hdiff : Differentiable ℝ (fun t => (1 - a) • M i t + a • L i t) :=
        ((hd M i).const_smul _).add ((hd L i).const_smul _)
      refine ne_of_inner_deriv_pos hdiff hst (w := deriv (L i) s) (fun τ hτ => ?_)
      rw [Link.deriv_segment M L a i τ]
      exact hcomb a ha i s τ hτ.1 (hτ.2.trans ht)

end Link

end Knot
