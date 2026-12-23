/-
Rounded integer polygons are carried to the polygons by homeomorphisms of space.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.PolygonFrame
import Canon.Lemmas.FurtherProofs.HaydenSundberg.SegmentHomeomorph

/-!
# Roundings and homeomorphisms

A rounding of integer polygons stays on the line of the edges at a vertex where the polygon runs
straight on.  A homeomorphism of space carries the polygons to a rounding with short corners, and it
fixes a given set if the polygon runs straight on at all vertices near this set.

## Main results

* `FurtherProofs.HaydenSundberg.exists_smul_of_straight`
* `FurtherProofs.HaydenSundberg.exists_homeomorph_of_isRounding`
-/

noncomputable section

open Set Knot Diagram Diagram.IntPolygons
open FarFloer.HaydenSundberg (edgeVector inner_deriv_pos_near_vertex)
open scoped Manifold InnerProductSpace

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A vector that lies on the same side as `e` of every plane is a multiple of `e`. -/
theorem exists_smul_of_forall_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e x : F} (he : e ≠ 0) (h : ∀ w, 0 < ⟪e, w⟫_ℝ → 0 ≤ ⟪x, w⟫_ℝ) : ∃ c ≥ (0 : ℝ), x = c • e := by
  have he' : 0 < ⟪e, e⟫_ℝ := real_inner_self_pos.2 he
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪x, e⟫_ℝ / ⟪e, e⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x - c • e := ⟨_, rfl⟩
  have hey : ⟪e, y⟫_ℝ = 0 := by
    rw [hy, inner_sub_right, real_inner_smul_right, hc, real_inner_comm, div_mul_cancel₀ _ he'.ne',
      sub_self]
  refine ⟨c, hc ▸ div_nonneg (h e he') he'.le, ?_⟩
  by_contra hne
  have hy0 : 0 < ⟪y, y⟫_ℝ := real_inner_self_pos.2 (hy ▸ sub_ne_zero.2 hne)
  have hxy : ⟪x, y⟫_ℝ = ⟪y, y⟫_ℝ := by
    have : x = y + c • e := by rw [hy, sub_add_cancel]
    rw [this, inner_add_left, real_inner_smul_left, hey, mul_zero, add_zero]
  have h1 := h (e - ((⟪x, e⟫_ℝ + 1) / ⟪y, y⟫_ℝ) • y)
    (by rwa [inner_sub_right, real_inner_smul_right, hey, mul_zero, sub_zero])
  rw [inner_sub_right, real_inner_smul_right, hxy, div_mul_cancel₀ _ hy0.ne'] at h1
  linarith

section Curves

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Two curves that run straight between the same ends have the same points. -/
theorem exists_apply_eq_of_straight {f g : ℝ → F} {a b : ℝ} {e : F} (he : e ≠ 0)
    (hg : ContinuousOn g (Icc a b)) (hfa : f a = g a) (hfb : f b = g b)
    (hf : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∃ c ≥ (0 : ℝ), f t - f s = c • e)
    (hg' : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∃ c ≥ (0 : ℝ), g t - g s = c • e)
    {x : ℝ} (hx : x ∈ Icc a b) : ∃ y ∈ Icc a b, g y = f x := by
  have hab := hx.1.trans hx.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hee : 0 < ⟪e, e⟫_ℝ := real_inner_self_pos.2 he
  obtain ⟨c, hc, h1⟩ := hf a ha x hx hx.1
  obtain ⟨c', hc', h2⟩ := hf x hx b hb hx.2
  obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc hab (f := fun y => ⟪g y - g a, e⟫_ℝ)
    ((hg.sub continuousOn_const).inner continuousOn_const) (show c * ⟪e, e⟫_ℝ ∈ _ by
      have h3 : g b - g a = (c + c') • e := by
        rw [← hfa, ← hfb, add_smul, ← h1, ← h2]
        abel
      simp only [sub_self, inner_zero_left, h3, real_inner_smul_left]
      exact ⟨by positivity, by nlinarith⟩)
  obtain ⟨c'', -, h3⟩ := hg' a ha y hy hy.1
  simp only [h3, real_inner_smul_left] at hyx
  refine ⟨y, hy, ?_⟩
  rw [← sub_left_inj (a := g a), h3, mul_right_cancel₀ hee.ne' hyx, ← h1, hfa]

omit [InnerProductSpace ℝ F] in
/-- Points near one that is far from `x` are not close to `x`. -/
theorem le_norm_sub_of_close {v x y z : F} {d : ℝ} (h : d ≤ ‖v - x‖) (h₁ : ‖y - v‖ ≤ d / 4)
    (h₂ : ‖z - y‖ ≤ d / 4) : d / 4 ≤ ‖z - x‖ := by
  have h3 := norm_add₃_le (a := v - y) (b := y - z) (c := z - x)
  rw [sub_add_sub_cancel, sub_add_sub_cancel, norm_sub_rev v y, norm_sub_rev y z] at h3
  linarith [norm_nonneg (y - v)]

end Curves

variable {k : ℕ} {m : Fin k → ℕ} {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}
  {L : Link 𝓘(ℝ, E3) E3 k} {ρ η r : ℝ}

/-- **Straight runs.**  Where successive edges have one direction, a curve near the polygons runs in
this direction. -/
theorem exists_smul_of_straight (hnear : IsNear (fun j => polygonLoop (vertices 1 u j)) ρ η L)
    (i : Fin k) (hρ : ρ * ((m i : ℝ) + 1) / (2 * Real.pi) ≤ 1 / 4) {a b : ℤ} {e : E3} (he : e ≠ 0)
    (hab : a ≤ b) (hflat : ∀ z : ℤ, a - 1 ≤ z → z ≤ b →
      ∃ c : ℝ, 0 < c ∧ edgeVector u ⟨i, polygonEdgeAt (m i) z⟩ = c • e) {s t : ℝ}
    (hs : a - 3 / 4 ≤ s) (hst : s < t) (ht : t ≤ b + 3 / 4) :
    ∃ c : ℝ, 0 < c ∧ L i (polygonAngle (m i) t) - L i (polygonAngle (m i) s) = c • e := by
  have hd : Differentiable ℝ (L i) := (L.contDiff i).differentiable (by simp)
  have key : ∀ w, 0 < ⟪e, w⟫_ℝ →
      0 < ⟪L i (polygonAngle (m i) t) - L i (polygonAngle (m i) s), w⟫_ℝ := by
    intro w hw
    rw [inner_sub_left, sub_pos]
    refine inner_lt_inner_of_deriv_pos hd (polygonAngle_strictMono _ hst) fun θ hθ => ?_
    obtain ⟨τ, rfl⟩ : ∃ τ, polygonAngle (m i) τ = θ := ⟨_, polygonAngle_mul_div (m i) θ⟩
    have hτ : s ≤ τ ∧ τ ≤ t := ⟨(polygonAngle_strictMono _).le_iff_le.1 hθ.1,
      (polygonAngle_strictMono _).le_iff_le.1 hθ.2⟩
    obtain ⟨z, hz1, hz2, hz⟩ : ∃ z : ℤ, a ≤ z ∧ z ≤ b ∧ |τ - z| ≤ 3 / 4 := by
      rcases le_total τ a with h | h
      · exact ⟨a, le_rfl, hab, abs_le.2 ⟨by linarith, by linarith⟩⟩
      rcases le_total (b : ℝ) τ with h' | h'
      · exact ⟨b, hab, le_rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
      have h1 := Int.floor_le (τ + 1 / 2)
      have h2 := Int.lt_floor_add_one (τ + 1 / 2)
      refine ⟨⌊τ + 1 / 2⌋, Int.le_floor.2 (by linarith), ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
      rw [← Int.lt_add_one_iff, Int.floor_lt]
      push_cast
      linarith
    have hpos : ∀ z : ℤ, a - 1 ≤ z → z ≤ b →
        0 < ⟪edgeVector u ⟨i, polygonEdgeAt (m i) z⟩, w⟫_ℝ := fun z h1 h2 => by
      obtain ⟨c, hc, h⟩ := hflat z h1 h2
      rw [h, real_inner_smul_left]
      exact mul_pos hc hw
    refine inner_deriv_pos_near_vertex hnear i (z := z) (by linarith) ?_ (hpos z (by omega) hz2)
    have := hpos (z - 1) (by omega) (by omega)
    rwa [Int.cast_sub, Int.cast_one, polygonEdgeAt_sub_one] at this
  obtain ⟨c, hc, h⟩ := exists_smul_of_forall_inner he fun w hw => (key w hw).le
  refine ⟨c, lt_of_le_of_ne hc fun h0 => ?_, h⟩
  have := key e (real_inner_self_pos.2 he)
  rw [h, ← h0, zero_smul, inner_zero_left] at this
  exact lt_irrefl _ this

/-- The polygon runs straight on at the first vertex of the edge `p`. -/
def IsStraight (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (p : Σ j : Fin k, Fin (m j + 1)) :
    Prop :=
  ∃ c : ℝ, 0 < c ∧ edgeVector u p = c • edgeVector u ⟨p.1, p.2 - 1⟩

open Classical in
/-- The polygons, with the parameters of the link `L` near the vertices at which they run
straight on. -/
def reparam (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (L : Link 𝓘(ℝ, E3) E3 k) (j : Fin k)
    (θ : ℝ) : E3 :=
  if IsStraight u ⟨j, polygonEdgeAt (m j) (θ * ((m j : ℝ) + 1) / (2 * Real.pi) + 1 / 2)⟩ then L j θ
  else polygonLoop (vertices 1 u j) θ

/-- A time at a distance from all whole times is on a straight part. -/
theorem apply_eq_of_abs (hL : IsRounding (vertices 1 u) L r) (j : Fin k) {z : ℤ} {t : ℝ}
    (h₁ : r ≤ |t - z|) (h₂ : |t - z| ≤ 1 - r) :
    L j (polygonAngle (m j) t) = polygonLoop (vertices 1 u j) (polygonAngle (m j) t) := by
  refine hL.apply_eq j t ?_
  have hr := hL.pos
  rcases le_total (z : ℝ) t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at h₁ h₂
    have : ⌊t⌋ = z := Int.floor_eq_iff.2 ⟨h, by linarith⟩
    rw [Int.fract, this]
    exact ⟨h₁, h₂⟩
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at h₁ h₂
    have : ⌊t⌋ = z - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [Int.fract, this]
    push_cast
    constructor <;> linarith

open Classical in
/-- In the window of a vertex the curve is the link or the polygon. -/
theorem reparam_eq (hL : IsRounding (vertices 1 u) L r) (j : Fin k) {z : ℤ} {t : ℝ}
    (h : |t - z| ≤ 3 / 4) :
    reparam u L j (polygonAngle (m j) t) = if IsStraight u ⟨j, polygonEdgeAt (m j) z⟩ then
      L j (polygonAngle (m j) t) else polygonLoop (vertices 1 u j) (polygonAngle (m j) t) := by
  rw [reparam, polygonAngle_mul_div']
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  have hz := abs_le.1 h
  have hr := hL.lt
  rcases lt_trichotomy ⌊t + 1 / 2⌋ z with hy | hy | hy
  · have hy' : (⌊t + 1 / 2⌋ : ℝ) + 1 ≤ z := by exact_mod_cast hy
    rw [apply_eq_of_abs hL j (z := z) (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by linarith), ite_self, ite_self]
  · rw [polygonEdgeAt_of_floor_eq (n := m j) (hy.trans (Int.floor_intCast z).symm)]
  · have hy' : (z : ℝ) + 1 ≤ ⌊t + 1 / 2⌋ := by exact_mod_cast hy
    rw [apply_eq_of_abs hL j (z := z) (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by linarith), ite_self, ite_self]

/-- The curves are closed. -/
theorem periodic_reparam (L : Link 𝓘(ℝ, E3) E3 k) (j : Fin k) :
    Function.Periodic (reparam u L j) (2 * Real.pi) := fun θ => by
  have e : (θ + 2 * Real.pi) * ((m j : ℝ) + 1) / (2 * Real.pi) + 1 / 2 =
      θ * ((m j : ℝ) + 1) / (2 * Real.pi) + 1 / 2 + ((m j : ℝ) + 1) := by
    field_simp
    ring
  rw [reparam, reparam, e, polygonEdgeAt_add_period, L.periodic j θ, polygonLoop_periodic _ θ]

/-- The polygon itself runs straight at such a vertex. -/
theorem exists_polygonRun_sub (j : Fin k) {z : ℤ} (h : IsStraight u ⟨j, polygonEdgeAt (m j) z⟩)
    {s t : ℝ} (hs : z - 1 ≤ s) (hst : s ≤ t) (ht : t ≤ z + 1) :
    ∃ c ≥ (0 : ℝ), polygonRun (vertices 1 u j) t - polygonRun (vertices 1 u j) s =
      c • edgeVector u ⟨j, polygonEdgeAt (m j) z - 1⟩ := by
  obtain ⟨a, ha, hae⟩ := h
  set e := edgeVector u ⟨j, polygonEdgeAt (m j) z - 1⟩ with he
  have h1 : ∀ x : ℝ, z - 1 ≤ x → x ≤ z →
      polygonRun (vertices 1 u j) x = vertices 1 u j (polygonEdgeAt (m j) z) + (x - z) • e := by
    intro x hx hx'
    have hf : ⌊(z : ℝ) - 1⌋ = z - 1 := by rw [Int.floor_sub_one, Int.floor_intCast]
    rw [polygonRun_of_floor_le _ ((z : ℝ) - 1) (by rw [hf]; push_cast; exact hx)
      (by rw [hf]; push_cast; linarith), hf, polygonEdgeAt_sub_one, sub_add_cancel,
      AffineMap.lineMap_apply_module', he, edgeVector, sub_add_cancel]
    push_cast
    module
  have h2 : ∀ x : ℝ, z ≤ x → x ≤ z + 1 →
      polygonRun (vertices 1 u j) x =
        vertices 1 u j (polygonEdgeAt (m j) z) + (a * (x - z)) • e := by
    intro x hx hx'
    have hf : ⌊(z : ℝ)⌋ = z := Int.floor_intCast z
    rw [polygonRun_of_floor_le _ (z : ℝ) (by rw [hf]; exact hx) (by rw [hf]; exact hx'), hf,
      AffineMap.lineMap_apply_module', mul_comm, mul_smul, ← hae, edgeVector]
    module
  rcases le_total t z with h | h
  · refine ⟨t - s, sub_nonneg.2 hst, ?_⟩
    rw [h1 t (hs.trans hst) h, h1 s hs (hst.trans h)]
    module
  rcases le_total (z : ℝ) s with h' | h'
  · refine ⟨a * (t - s), mul_nonneg ha.le (sub_nonneg.2 hst), ?_⟩
    rw [h2 t h ht, h2 s h' (hst.trans ht)]
    module
  · refine ⟨a * (t - z) + (z - s), add_nonneg (mul_nonneg ha.le (sub_nonneg.2 h))
      (sub_nonneg.2 h'), ?_⟩
    rw [h2 t h ht, h1 s hs h']
    module

/-- The curves have the points of the polygons. -/
theorem range_reparam (hL : IsRounding (vertices 1 u) L r)
    (hnear : IsNear (fun j => polygonLoop (vertices 1 u j)) ρ η L) (j : Fin k)
    (hρ : ρ * ((m j : ℝ) + 1) / (2 * Real.pi) ≤ 1 / 4)
    (hne : ∀ p, edgeVector u p ≠ 0) :
    range (reparam u L j) = range (polygonLoop (vertices 1 u j)) := by
  have hr := hL.lt
  -- one window of a straight vertex
  have key : ∀ z : ℤ, IsStraight u ⟨j, polygonEdgeAt (m j) z⟩ →
      ∀ t ∈ Icc ((z : ℝ) - 1 / 2) (z + 1 / 2),
        (∃ x ∈ Icc ((z : ℝ) - 1 / 2) (z + 1 / 2),
          polygonLoop (vertices 1 u j) (polygonAngle (m j) x) = L j (polygonAngle (m j) t)) ∧
        ∃ x ∈ Icc ((z : ℝ) - 1 / 2) (z + 1 / 2), L j (polygonAngle (m j) x) =
          polygonLoop (vertices 1 u j) (polygonAngle (m j) t) := by
    intro z hz t ht
    have hP : ∀ s ∈ Icc ((z : ℝ) - 1 / 2) (z + 1 / 2), ∀ t ∈ Icc ((z : ℝ) - 1 / 2) (z + 1 / 2),
        s ≤ t → ∃ c ≥ (0 : ℝ), polygonLoop (vertices 1 u j) (polygonAngle (m j) t) -
          polygonLoop (vertices 1 u j) (polygonAngle (m j) s) =
            c • edgeVector u ⟨j, polygonEdgeAt (m j) z - 1⟩ := fun s hs t ht hst => by
      rw [polygonLoop_polygonAngle, polygonLoop_polygonAngle]
      exact exists_polygonRun_sub j hz (by linarith [hs.1]) hst (by linarith [ht.2])
    have hL' : ∀ s ∈ Icc ((z : ℝ) - 1 / 2) (z + 1 / 2), ∀ t ∈ Icc ((z : ℝ) - 1 / 2) (z + 1 / 2),
        s ≤ t → ∃ c ≥ (0 : ℝ), L j (polygonAngle (m j) t) - L j (polygonAngle (m j) s) =
            c • edgeVector u ⟨j, polygonEdgeAt (m j) z - 1⟩ := fun s hs t ht hst => by
      rcases hst.eq_or_lt with rfl | hst
      · exact ⟨0, le_rfl, by rw [sub_self, zero_smul]⟩
      have hstr : ∀ y : ℤ, z - 1 ≤ y → y ≤ z → ∃ c : ℝ, 0 < c ∧
          edgeVector u ⟨j, polygonEdgeAt (m j) y⟩ =
            c • edgeVector u ⟨j, polygonEdgeAt (m j) z - 1⟩ := fun y h1 h2 => by
        obtain rfl | rfl : y = z - 1 ∨ y = z := by omega
        · refine ⟨1, one_pos, ?_⟩
          rw [Int.cast_sub, Int.cast_one, polygonEdgeAt_sub_one, one_smul]
        · exact hz
      obtain ⟨c, hc, h⟩ := exists_smul_of_straight hnear j hρ (hne _) le_rfl hstr
        (by linarith [hs.1]) hst (by linarith [ht.2])
      exact ⟨c, hc.le, h⟩
    have ha := apply_eq_of_abs hL j (z := z) (t := (z : ℝ) - 1 / 2)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
    have hb := apply_eq_of_abs hL j (z := z) (t := (z : ℝ) + 1 / 2)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hcA : Continuous (polygonAngle (m j)) := by
      unfold polygonAngle
      fun_prop
    exact ⟨exists_apply_eq_of_straight (f := fun t => L j (polygonAngle (m j) t))
        (g := fun t => polygonLoop (vertices 1 u j) (polygonAngle (m j) t)) (hne _)
        ((continuous_polygonLoop _).comp hcA).continuousOn ha hb hL' hP ht,
      exists_apply_eq_of_straight (g := fun t => L j (polygonAngle (m j) t))
        (f := fun t => polygonLoop (vertices 1 u j) (polygonAngle (m j) t)) (hne _)
        (((L.contDiff j).continuous).comp hcA).continuousOn ha.symm hb.symm hP hL' ht⟩
  have hwin : ∀ θ, ∃ (z : ℤ) (t : ℝ), polygonAngle (m j) t = θ ∧
      t ∈ Icc ((z : ℝ) - 1 / 2) (z + 1 / 2) := fun θ => by
    refine ⟨⌊θ * ((m j : ℝ) + 1) / (2 * Real.pi) + 1 / 2⌋, _, polygonAngle_mul_div (m j) θ, ?_, ?_⟩
    · linarith [Int.floor_le (θ * ((m j : ℝ) + 1) / (2 * Real.pi) + 1 / 2)]
    · linarith [Int.lt_floor_add_one (θ * ((m j : ℝ) + 1) / (2 * Real.pi) + 1 / 2)]
  have hab : ∀ {z : ℤ} {t : ℝ}, t ∈ Icc ((z : ℝ) - 1 / 2) (z + 1 / 2) → |t - z| ≤ 3 / 4 :=
    fun ht => abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨z, t, rfl, ht⟩ := hwin θ
    rw [reparam_eq hL j (hab ht)]
    split_ifs with hz
    · obtain ⟨x, -, hx⟩ := (key z hz t ht).1
      exact ⟨_, hx⟩
    · exact ⟨_, rfl⟩
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨z, t, rfl, ht⟩ := hwin θ
    by_cases hz : IsStraight u ⟨j, polygonEdgeAt (m j) z⟩
    · obtain ⟨x, hx, hxt⟩ := (key z hz t ht).2
      exact ⟨polygonAngle (m j) x, by rw [reparam_eq hL j (hab hx), if_pos hz, hxt]⟩
    · exact ⟨polygonAngle (m j) t, by rw [reparam_eq hL j (hab ht), if_neg hz]⟩

/-- **Roundings and homeomorphisms.**  A homeomorphism of space carries embedded integer polygons to
each rounding with short corners.  It fixes a set if the polygons run straight on at the vertices
near this set. -/
theorem exists_homeomorph_of_isRounding
    (hv : InjOn (polygonPoint (vertices 1 u)) (univ ×ˢ Ico (0 : ℝ) 1)) {Q : Set E3} {d : ℝ}
    (hd : 0 < d) (hQ : ∀ p : Σ j : Fin k, Fin (m j + 1),
      IsStraight u p ∨ ∀ x ∈ Q, d ≤ ‖vertices 1 u p.1 p.2 - x‖) :
    ∃ r₀ > 0, ∃ ρ > 0, ∃ η > 0, ∀ r ≤ r₀, ∀ L : Link 𝓘(ℝ, E3) E3 k,
      IsRounding (vertices 1 u) L r → IsNear (fun j => polygonLoop (vertices 1 u j)) ρ η L →
      ∃ H : E3 ≃ₜ E3, H '' (⋃ j, range (polygonLoop (vertices 1 u j))) = L.carrier ∧
        ∀ x ∈ Q, H x = x := by
  have hπ := Real.two_pi_pos
  -- the edges and their longest one
  have hne : ∀ p, edgeVector u p ≠ 0 := fun p h => by
    have h1 : polygonPoint (vertices 1 u) (p, 0) = polygonPoint (vertices 1 u) (p, 1 / 2) := by
      rw [edgeVector, sub_eq_zero] at h
      simp only [polygonPoint, polygonPath, h, AffineMap.lineMap_same, AffineMap.const_apply]
    have := congrArg Prod.snd (hv ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩ h1)
    norm_num at this
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ p, ‖edgeVector u p‖ ≤ Λ := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun p => ‖edgeVector u p‖).bddAbove
    exact ⟨max 0 M, le_max_left _ _, fun p => (hM (mem_range_self p)).trans (le_max_right _ _)⟩
  -- the scale of the windows
  obtain ⟨δ₁, hδ₁, hloc⟩ := exists_locDir_polygonLoop hv
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := exists_pos_forall_le_of_finite
    (fun j => 2 * Real.pi / ((m j : ℝ) + 1) / 4) fun j => by positivity
  obtain ⟨δ, hδ, hδ₁', hδ₂''⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₁ / 4 ∧ δ ≤ δ₂ :=
    ⟨min (δ₁ / 4) δ₂, lt_min (by positivity) hδ₂, min_le_left _ _, min_le_right _ _⟩
  have hscale : ∀ j, δ * ((m j : ℝ) + 1) / (2 * Real.pi) ≤ 1 / 4 := fun j => by
    have h1 := hδ₂''.trans (hδ₂' j)
    rw [div_div, le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hπ]
    linarith
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ j => polygonLoop (vertices 1 u j))
    (fun j => (continuous_polygonLoop _).comp continuous_snd) (fun _ j => polygonLoop_periodic _)
    (fun _ => polygonLoop_injective hv) hδ
  refine ⟨d / 4 / (Λ + 1), by positivity, δ, hδ, min (c / 3) (d / 4), by positivity,
    fun r hr L hL hnear => ?_⟩
  have hL8 := hL.lt
  have hη := min_le_left (c / 3) (d / 4)
  have hη' := min_le_right (c / 3) (d / 4)
  set η := min (c / 3) (d / 4)
  choose K' hK0' hK' using fun j => exists_norm_sub_le_of_periodic (L.contDiff j) (L.periodic j)
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ j x y, ‖L j x - L j y‖ ≤ K * |x - y| := by
    obtain ⟨M, hM⟩ := (Set.finite_range K').bddAbove
    exact ⟨max 0 M, le_max_left _ _, fun j x y => (hK' j y x).trans (mul_le_mul_of_nonneg_right
      ((hM (mem_range_self j)).trans (le_max_right _ _)) (abs_nonneg _))⟩
  -- on every window the curve is the link or the polygon
  have hcase : ∀ j θ, (∀ x, |x - θ| ≤ δ → reparam u L j x = L j x) ∨
      ∀ x, |x - θ| ≤ δ → reparam u L j x = polygonLoop (vertices 1 u j) x := by
    intro j θ
    have h1 := Int.floor_le (θ * ((m j : ℝ) + 1) / (2 * Real.pi) + 1 / 2)
    have h2 := Int.lt_floor_add_one (θ * ((m j : ℝ) + 1) / (2 * Real.pi) + 1 / 2)
    generalize ⌊θ * ((m j : ℝ) + 1) / (2 * Real.pi) + 1 / 2⌋ = z at h1 h2
    have hx : ∀ x, |x - θ| ≤ δ → |x * ((m j : ℝ) + 1) / (2 * Real.pi) - z| ≤ 3 / 4 := by
      intro x hx
      have h3 : |(x - θ) * ((m j : ℝ) + 1) / (2 * Real.pi)| ≤ 1 / 4 := by
        rw [abs_div, abs_mul, abs_of_pos hπ, abs_of_pos (by positivity : (0 : ℝ) < (m j : ℝ) + 1)]
        refine le_trans ?_ (hscale j)
        gcongr
      have h4 : x * ((m j : ℝ) + 1) / (2 * Real.pi) = θ * ((m j : ℝ) + 1) / (2 * Real.pi) +
          (x - θ) * ((m j : ℝ) + 1) / (2 * Real.pi) := by ring
      obtain ⟨h5, h6⟩ := abs_le.1 h3
      rw [h4]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    by_cases hz : IsStraight u ⟨j, polygonEdgeAt (m j) z⟩
    · refine .inl fun x h => ?_
      have := reparam_eq hL j (hx x h)
      rwa [if_pos hz, polygonAngle_mul_div] at this
    · refine .inr fun x h => ?_
      have := reparam_eq hL j (hx x h)
      rwa [if_neg hz, polygonAngle_mul_div] at this
  have hqP : ∀ j θ, ‖reparam u L j θ - polygonLoop (vertices 1 u j) θ‖ ≤ η := fun j θ => by
    rcases hcase j θ with h | h <;> rw [h θ (by simpa using hδ.le)]
    · exact hnear.1 j θ
    · rw [sub_self, norm_zero]
      positivity
  have hclose : ∀ a ∈ Icc (0 : ℝ) 1, ∀ j θ, ‖(1 - a) • reparam u L j θ + a • L j θ -
      polygonLoop (vertices 1 u j) θ‖ ≤ η := fun a ha j θ => by
    have e : (1 - a) • reparam u L j θ + a • L j θ - polygonLoop (vertices 1 u j) θ =
        (1 - a) • (reparam u L j θ - polygonLoop (vertices 1 u j) θ) +
          a • (L j θ - polygonLoop (vertices 1 u j) θ) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg (sub_nonneg.2 ha.2)]
    nlinarith [mul_le_mul_of_nonneg_left (hqP j θ) (sub_nonneg.2 ha.2),
      mul_le_mul_of_nonneg_left (hnear.1 j θ) ha.1]
  -- common directions
  have hdir : ∀ j θ, ∃ w μ, 0 < μ ∧ MonoRate (reparam u L j) w μ (θ - δ) (θ + δ) ∧
      MonoRate (L j) w μ (θ - δ) (θ + δ) := by
    intro j θ
    obtain ⟨w, μ, hμ, h1⟩ := hloc j (θ - δ₁ / 2)
    obtain ⟨μ', hμ', h2⟩ := exists_monoRate_of_deriv_pos (w := w) (lo := θ - δ) (hi := θ + δ)
      (L.contDiff j) fun x hx => hnear.2 j x w μ hμ
        (h1.mono (by linarith [hx.1]) (by linarith [hx.2]))
    have h1' : MonoRate (polygonLoop (vertices 1 u j)) w μ (θ - δ) (θ + δ) :=
      h1.mono (by linarith) (by linarith)
    have hmin : ∀ {g : ℝ → E3} {ν}, min μ μ' ≤ ν → MonoRate g w ν (θ - δ) (θ + δ) →
        MonoRate g w (min μ μ') (θ - δ) (θ + δ) := fun hν h a b ha hab hb =>
      (mul_le_mul_of_nonneg_right hν (sub_nonneg.2 hab)).trans (h a b ha hab hb)
    refine ⟨w, min μ μ', lt_min hμ hμ', fun a b ha hab hb => ?_, hmin (min_le_right _ _) h2⟩
    have hab' : |a - θ| ≤ δ ∧ |b - θ| ≤ δ :=
      ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    rcases hcase j θ with h | h <;> rw [h a hab'.1, h b hab'.2]
    · exact hmin (min_le_right _ _) h2 a b ha hab hb
    · exact hmin (min_le_left _ _) h1' a b ha hab hb
  have hqc : ∀ j, Continuous (reparam u L j) := fun j => continuous_iff_continuousAt.2 fun θ => by
    have hnhds : Metric.closedBall θ δ ∈ nhds θ := Metric.closedBall_mem_nhds θ hδ
    rcases hcase j θ with h | h
    · exact (L.contDiff j).continuous.continuousAt.congr
        (Filter.eventually_of_mem hnhds fun x hx => (h x hx).symm)
    · exact (continuous_polygonLoop _).continuousAt.congr
        (Filter.eventually_of_mem hnhds fun x hx => (h x hx).symm)
  have hLip : ∀ j x y, |x - y| ≤ δ → ‖L j x - reparam u L j x - (L j y - reparam u L j y)‖ ≤
      (K + Λ / (4 * δ)) * |x - y| := by
    intro j x y hxy
    have hy : |y - y| ≤ δ := by simpa using hδ.le
    rcases hcase j y with h | h <;> rw [h x hxy, h y hy]
    · rw [sub_self, sub_self, sub_self, norm_zero]
      positivity
    have h1 : |x * ((m j : ℝ) + 1) / (2 * Real.pi) - y * ((m j : ℝ) + 1) / (2 * Real.pi)| ≤
        1 / (4 * δ) * |x - y| := by
      have e : x * ((m j : ℝ) + 1) / (2 * Real.pi) - y * ((m j : ℝ) + 1) / (2 * Real.pi) =
          ((m j : ℝ) + 1) / (2 * Real.pi) * (x - y) := by ring
      rw [e, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := hscale j
      rw [le_div_iff₀ (by positivity)]
      calc ((m j : ℝ) + 1) / (2 * Real.pi) * (4 * δ) =
          4 * (δ * ((m j : ℝ) + 1) / (2 * Real.pi)) := by ring
        _ ≤ 1 := by linarith
    have h2 : ‖polygonLoop (vertices 1 u j) x - polygonLoop (vertices 1 u j) y‖ ≤
        Λ / (4 * δ) * |x - y| := by
      refine (norm_polygonRun_sub_le_abs (vertices 1 u j) (fun i => hΛ ⟨j, i⟩) (h1.trans ?_)).trans
        ?_
      · rw [one_div, inv_mul_le_iff₀ (by positivity)]
        linarith
      · rw [div_eq_mul_one_div Λ, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 hΛ0
    have e : L j x - polygonLoop (vertices 1 u j) x - (L j y - polygonLoop (vertices 1 u j) y) =
        L j x - L j y - (polygonLoop (vertices 1 u j) x - polygonLoop (vertices 1 u j) y) := by
      abel
    rw [e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hK j x y) h2)
  suffices h : ∃ H : E3 ≃ₜ E3, (∀ j θ, H (reparam u L j θ) = L j θ) ∧ ∀ x ∈ Q, H x = x by
    obtain ⟨H, hH, hHQ⟩ := h
    refine ⟨H, ?_, hHQ⟩
    rw [Link.carrier, image_iUnion]
    refine iUnion_congr fun j => ?_
    rw [← range_reparam hL hnear j (hscale j) hne, ← range_comp]
    exact congrArg range (funext (hH j))
  refine exists_homeomorph_of_segment hδ (show 0 < d / 4 by positivity) hqc
    (fun j => (L.contDiff j).continuous) (periodic_reparam L) L.periodic (fun a ha => ?_) hdir hLip
    fun j θ => ?_
  · -- the stages are embedded
    refine eq_of_farSep_of_close (hfar ()) (fun j θ => ?_)
      (fun j θ => (hclose a ha j θ).trans_lt (by linarith)) fun j s t hst ht h => ?_
    · simp only [periodic_reparam L j θ, L.periodic j θ]
    · obtain ⟨w, μ, hμ, h1, h2⟩ := hdir j s
      have h3 := h1 s t (by linarith) hst.le ht
      have h4 := h2 s t (by linarith) hst.le ht
      have e : (1 - a) * ⟪reparam u L j t - reparam u L j s, w⟫_ℝ +
          a * ⟪L j t - L j s, w⟫_ℝ = 0 := by
        rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
        have : (1 - a) • (reparam u L j t - reparam u L j s) + a • (L j t - L j s) =
            (1 - a) • reparam u L j t + a • L j t - ((1 - a) • reparam u L j s + a • L j s) := by
          module
        rw [this, ← h, sub_self, inner_zero_left]
      have h5 := mul_pos hμ (sub_pos.2 hst)
      nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 ha.2),
        mul_le_mul_of_nonneg_left h4 ha.1]
  · -- the moving points are near the corners
    obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m j) t = θ := ⟨_, polygonAngle_mul_div (m j) θ⟩
    have h1 := Int.floor_le (t + 1 / 2)
    have h2 := Int.lt_floor_add_one (t + 1 / 2)
    generalize ⌊t + 1 / 2⌋ = z at h1 h2
    have hz : |t - z| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hq := reparam_eq hL j (hz.trans (by norm_num))
    rcases hQ ⟨j, polygonEdgeAt (m j) z⟩ with h | h
    · exact .inl (by rw [hq, if_pos h])
    rcases le_or_gt r |t - z| with h3 | h3
    · exact .inl (by rw [hq, apply_eq_of_abs hL j h3 (by linarith), ite_self])
    refine .inr fun a ha x hx => ?_
    have h4 : ‖polygonLoop (vertices 1 u j) (polygonAngle (m j) t) -
        vertices 1 u j (polygonEdgeAt (m j) z)‖ ≤ d / 4 := by
      have e : vertices 1 u j (polygonEdgeAt (m j) z) = polygonRun (vertices 1 u j) z := by
        rw [polygonRun_eq, Int.fract_intCast, AffineMap.lineMap_apply_zero]
      rw [polygonLoop_polygonAngle, e]
      refine (norm_polygonRun_sub_le_abs (vertices 1 u j) (fun i => hΛ ⟨j, i⟩)
        (by linarith)).trans ?_
      rw [le_div_iff₀ (by positivity)] at hr
      nlinarith [abs_nonneg (t - z)]
    exact le_norm_sub_of_close (h x hx) h4 (hclose a ha j _ |>.trans hη')

end FurtherProofs.HaydenSundberg

end
