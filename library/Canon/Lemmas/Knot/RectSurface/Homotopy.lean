/-
Linear homotopies of data along the spine.
-/
import Canon.Lemmas.Knot.RectSurface.Realise

/-!
# Linear homotopies of spine data

Data on two ends of a segment on which they stay embedded give isotopic knots
(`Knot.SpineModel.spineIsotopic_realise_lerp`).  If only the curves are given, the normal field is
carried along the segment by the rotations that take the old velocities to the new ones
(`Knot.SpineModel.exists_carried`): this needs the velocities to stay nonzero and never to turn
around.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology RealInnerProductSpace

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

/-- The data on the segment from `d` to `d'`. -/
def SpineData.lerp (d d' : SpineData) (t : ℝ) : SpineData where
  c k θ := (1 - t) • d.c k θ + t • d'.c k θ
  ν k θ := (1 - t) • d.ν k θ + t • d'.ν k θ
  p k := (1 - t) • d.p k + t • d'.p k
  A k := (1 - t) • d.A k + t • d'.A k
  B k := (1 - t) • d.B k + t • d'.B k
  D k := (1 - t) • d.D k + t • d'.D k

theorem SpineData.lerp_zero (d d' : SpineData) : d.lerp d' 0 = d := by
  simp [SpineData.lerp]

theorem SpineData.lerp_one (d d' : SpineData) : d.lerp d' 1 = d' := by
  simp [SpineData.lerp]

theorem SpineData.deriv_lerp {d d' : SpineData} (hd : IsData g a δ d) (hd' : IsData g a δ d')
    (t : ℝ) (k : ℕ) (θ : ℝ) :
    deriv ((d.lerp d' t).c k) θ = (1 - t) • deriv (d.c k) θ + t • deriv (d'.c k) θ :=
  (((((hd.smooth_c k).differentiable (by simp)) θ).hasDerivAt.const_smul (1 - t)).add
    ((((hd'.smooth_c k).differentiable (by simp)) θ).hasDerivAt.const_smul t)).deriv

theorem tangentMap_lerp (t : ℝ) (v v' w w' : EuclideanSpace ℝ (Fin 3)) :
    tangentMap ((1 - t) • v + t • v') ((1 - t) • w + t • w') =
      (1 - t) • tangentMap v w + t • tangentMap v' w' := by
  ext z : 1
  simp only [add_apply, smul_apply, tangentMap_apply, smul_add, smul_comm z.re, smul_comm z.im]
  abel

theorem vertexMap_lerp (t : ℝ) (p A B D p' A' B' D' : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (q :
    ℂ × ℂ) :
    vertexMap ((1 - t) • p + t • p') ((1 - t) • A + t • A') ((1 - t) • B + t • B')
        ((1 - t) • D + t • D') k q =
      (1 - t) • vertexMap p A B D k q + t • vertexMap p' A' B' D' k q := by
  simp only [vertexMap, smul_add, smul_smul, mul_comm _ (1 - t), mul_comm _ t]
  abel

theorem differentiableAt_vertexMap_comp_loop (hr : IsRoots g a) {k l : ℕ} (hl : l < 2 * g)
    (p A B D : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : DifferentiableAt ℝ
      (vertexMap p A B D k ∘ loop g a l) θ :=
  (((contDiff_vertexMap k).comp ((contDiff_const (c := (p, A, B, D))).prodMk
    contDiff_id)).differentiable (by simp) _).comp _
      (((contDiffAt_loop (ofReal_mem_loopDomain hr hl θ)).differentiableAt
        (by simp)).restrictScalars ℝ)

/-- The segment between two families of data consists of data. -/
theorem IsData.lerp (hr : IsRoots g a) {d d' : SpineData} (hd : IsData g a δ d)
    (hd' : IsData g a δ d') (t : ℝ) : IsData g a δ (d.lerp d' t) where
  smooth_c k := ((hd.smooth_c k).const_smul (1 - t)).add ((hd'.smooth_c k).const_smul t)
  smooth_ν k := ((hd.smooth_ν k).const_smul (1 - t)).add ((hd'.smooth_ν k).const_smul t)
  periodic_c k θ := by
    show (1 - t) • d.c k (θ + 2 * π) + t • d'.c k (θ + 2 * π) = _
    rw [hd.periodic_c k θ, hd'.periodic_c k θ]
    rfl
  periodic_ν k θ := by
    show (1 - t) • d.ν k (θ + 2 * π) + t • d'.ν k (θ + 2 * π) = _
    rw [hd.periodic_ν k θ, hd'.periodic_ν k θ]
    rfl
  compat_fst k hk θ hθ := by
    obtain ⟨h1, h2⟩ := hd.compat_fst k hk θ hθ
    obtain ⟨h1', h2'⟩ := hd'.compat_fst k hk θ hθ
    refine ⟨?_, ?_⟩
    · simp only [SpineData.lerp, vertexMap_lerp, h1, h1']
    · rw [SpineData.deriv_lerp hd hd']
      simp only [SpineData.lerp]
      rw [tangentMap_lerp, ← h2, ← h2']
      have hfun : vertexMap ((1 - t) • d.p k + t • d'.p k) ((1 - t) • d.A k + t • d'.A k)
          ((1 - t) • d.B k + t • d'.B k) ((1 - t) • d.D k + t • d'.D k) k ∘ loop g a k =
          fun z => (1 - t) • (vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k ∘ loop g a k) z +
            t • (vertexMap (d'.p k) (d'.A k) (d'.B k) (d'.D k) k ∘ loop g a k) z :=
        funext fun z => vertexMap_lerp t _ _ _ _ _ _ _ _ k _
      rw [hfun]
      exact (((differentiableAt_vertexMap_comp_loop hr (by omega) _ _ _ _ θ).hasFDerivAt.const_smul
        (1 - t)).add ((differentiableAt_vertexMap_comp_loop hr (by omega) _ _ _ _
          θ).hasFDerivAt.const_smul t)).fderiv
  compat_snd k hk θ hθ := by
    obtain ⟨h1, h2⟩ := hd.compat_snd k hk θ hθ
    obtain ⟨h1', h2'⟩ := hd'.compat_snd k hk θ hθ
    refine ⟨?_, ?_⟩
    · simp only [SpineData.lerp, vertexMap_lerp, h1, h1']
    · rw [SpineData.deriv_lerp hd hd']
      simp only [SpineData.lerp]
      rw [tangentMap_lerp, ← h2, ← h2']
      have hfun : vertexMap ((1 - t) • d.p k + t • d'.p k) ((1 - t) • d.A k + t • d'.A k)
          ((1 - t) • d.B k + t • d'.B k) ((1 - t) • d.D k + t • d'.D k) k ∘ loop g a (k + 1) =
          fun z => (1 - t) • (vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k ∘ loop g a (k + 1)) z +
            t • (vertexMap (d'.p k) (d'.A k) (d'.B k) (d'.D k) k ∘ loop g a (k + 1)) z :=
        funext fun z => vertexMap_lerp t _ _ _ _ _ _ _ _ k _
      rw [hfun]
      exact (((differentiableAt_vertexMap_comp_loop hr hk _ _ _ _ θ).hasFDerivAt.const_smul
        (1 - t)).add ((differentiableAt_vertexMap_comp_loop hr hk _ _ _ _
          θ).hasFDerivAt.const_smul t)).fderiv

theorem isSmoothData_lerp {d d' : SpineData} (hd : IsData g a δ d) (hd' : IsData g a δ d') :
    IsSmoothData (d.lerp d') where
  smooth_c k := ((contDiff_const.sub contDiff_fst).smul ((hd.smooth_c k).comp contDiff_snd)).add
    (contDiff_fst.smul ((hd'.smooth_c k).comp contDiff_snd))
  smooth_ν k := ((contDiff_const.sub contDiff_fst).smul ((hd.smooth_ν k).comp contDiff_snd)).add
    (contDiff_fst.smul ((hd'.smooth_ν k).comp contDiff_snd))
  periodic_c k t θ := by
    show (1 - t) • d.c k (θ + 2 * π) + t • d'.c k (θ + 2 * π) = _
    rw [hd.periodic_c k θ, hd'.periodic_c k θ]
    rfl
  periodic_ν k t θ := by
    show (1 - t) • d.ν k (θ + 2 * π) + t • d'.ν k (θ + 2 * π) = _
    rw [hd.periodic_ν k θ, hd'.periodic_ν k θ]
    rfl
  smooth_p k := ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)
  smooth_A k := ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)
  smooth_B k := ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)
  smooth_D k := ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)

/-- A vector with a positive component keeps one on the segment towards a vector with a nonnegative
component, short of its end. -/
theorem lerp_ne_zero_of_inner {l u w : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hu : 0 < ⟪l, u⟫)
    (hw : 0 ≤ ⟪l, w⟫) : (1 - t) • u + t • w ≠ 0 := fun h => by
  have h1 : ⟪l, (1 - t) • u + t • w⟫ = 0 := by rw [h, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h1
  nlinarith [mul_pos (sub_pos.2 ht.2) hu, mul_nonneg ht.1 hw]

/-- **Data joined by a segment of embedded data give isotopic knots.** -/
theorem spineIsotopic_realise_lerp (hr : IsRoots g a) (hδ : IsWindow g a δ) {d d' : SpineData}
    (hd : IsData g a δ d) (hd' : IsData g a δ d') (he : IsEmbedded g a d)
    (he' : IsEmbedded g a d')
    (hsep : ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, loop g a k θ ≠ loop g a j φ →
      ∀ t ∈ Ioo (0 : ℝ) 1,
        (1 - t) • (d.c k θ - d.c j φ) + t • (d'.c k θ - d'.c j φ) ≠ 0)
    (hind : ∀ k < 2 * g, ∀ θ : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      Injective (tangentMap ((1 - t) • deriv (d.c k) θ + t • deriv (d'.c k) θ)
        ((1 - t) • d.ν k θ + t • d'.ν k θ))) :
    SpineIsotopic g a (realise g a δ d) (realise g a δ d') := by
  have h := spineIsotopic_realise_of_family hr hδ (isSmoothData_lerp hd hd') fun t ht =>
    ⟨hd.lerp hr hd' t, ?_⟩
  · rwa [SpineData.lerp_zero, SpineData.lerp_one] at h
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · rwa [SpineData.lerp_zero]
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · rwa [SpineData.lerp_one]
  refine ⟨fun k hk j hj θ φ h => by_contra fun hne => hsep k hk j hj θ φ hne t ⟨h0, h1⟩ ?_,
    fun k hk θ => ?_⟩
  · have e : (1 - t) • d.c k θ + t • d'.c k θ - ((1 - t) • d.c j φ + t • d'.c j φ) = 0 :=
      sub_eq_zero.2 h
    rw [← e]
    simp only [smul_sub]
    abel
  · rw [SpineData.deriv_lerp hd hd']
    exact hind k hk θ t ⟨h0, h1⟩

/-! ### Carrying the normal field -/

/-- The rotation in the plane of two unit vectors taking the first to the second. -/
def turn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u w x : E) : E :=
  x - (⟪u + w, x⟫ / (1 + ⟪u, w⟫)) • (u + w) + (2 * ⟪u, x⟫) • w

theorem turn_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E}
    (hu : ‖u‖ = 1) (x : E) : turn u u x = x := by
  have h : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [turn, h, inner_add_left, ← two_smul ℝ u, smul_smul]
  norm_num
  module

theorem turn_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u w : E}
    (hu : ‖u‖ = 1) (h : 1 + ⟪u, w⟫ ≠ 0) : turn u w u = w := by
  have h1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [turn, inner_add_left, h1, real_inner_comm u w, div_self h]
  module

theorem norm_turn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u w : E}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : 1 + ⟪u, w⟫ ≠ 0) (x : E) : ‖turn u w x‖ = ‖x‖ := by
  have h1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h2 : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have e : ⟪turn u w x, turn u w x⟫ = ⟪x, x⟫ := by
    simp only [turn, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u w, real_inner_comm u x,
      real_inner_comm w x, h1, h2]
    field_simp
    ring
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e

theorem turn_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u w x y : E)
    (r s : ℝ) : turn u w (r • x + s • y) = r • turn u w x + s • turn u w y := by
  simp only [turn, inner_add_right, real_inner_smul_right]
  module

/-- A vector carried by the rotation from the direction of `v₀` to that of `v`. -/
def carry (v₀ v x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := turn (‖v₀‖⁻¹ • v₀)
    (‖v‖⁻¹ • v) x

theorem carry_self {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    carry v v x = x :=
  turn_self (norm_smul_inv_norm hv) x

theorem one_add_inner_pos {v₀ v : EuclideanSpace ℝ (Fin 3)} (h0 : v₀ ≠ 0) (hv : v ≠ 0)
    (h : 0 < ‖v₀‖ * ‖v‖ + ⟪v₀, v⟫) : 0 < 1 + ⟪‖v₀‖⁻¹ • v₀, ‖v‖⁻¹ • v⟫ := by
  have h1 := norm_pos_iff.2 h0
  have h2 := norm_pos_iff.2 hv
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp
  linarith

/-- Short of turning around, a velocity on the segment to a vector with a nonnegative component
is never opposite to the old one. -/
theorem norm_mul_add_inner_pos {l u w : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hw : w ≠ 0)
    (hl : 0 < ⟪l, u⟫) (hl' : 0 ≤ ⟪l, w⟫) :
    (1 - t) • u + t • w ≠ 0 ∧
      0 < ‖u‖ * ‖(1 - t) • u + t • w‖ + ⟪u, (1 - t) • u + t • w⟫ := by
  have hne : (1 - t) • u + t • w ≠ 0 := by
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · simpa using hw
    · exact lerp_ne_zero_of_inner ⟨ht.1, h1⟩ hl hl'
  refine ⟨hne, ?_⟩
  rcases (neg_le_of_abs_le (abs_real_inner_le_norm u ((1 - t) • u + t • w))).lt_or_eq with h | h
  · linarith
  have h0 : u ≠ 0 := fun h0 => by rw [h0, inner_zero_right] at hl; exact lt_irrefl _ hl
  obtain ⟨-, r, hr0, hr1⟩ := (real_inner_div_norm_mul_norm_eq_neg_one_iff _ _).1
    (show ⟪u, (1 - t) • u + t • w⟫ / (‖u‖ * ‖(1 - t) • u + t • w‖) = -1 by
      rw [← h, neg_div, div_self (by positivity)])
  have h2 : ⟪l, (1 - t) • u + t • w⟫ = r * ⟪l, u⟫ := by rw [hr1, real_inner_smul_right]
  simp only [inner_add_right, real_inner_smul_right] at h2
  nlinarith [mul_nonneg ht.1 hl', mul_nonneg (sub_nonneg.2 ht.2) hl.le,
    mul_neg_of_neg_of_pos hr0 hl]

/-- The carried normal is independent of the new velocity. -/
theorem injective_tangentMap_carry {v₀ v x : EuclideanSpace ℝ (Fin 3)} (h : Injective
    (tangentMap v₀ x)) (h0 : v₀ ≠ 0)
    (hv : v ≠ 0) (hpos : 0 < ‖v₀‖ * ‖v‖ + ⟪v₀, v⟫) :
    Injective (tangentMap v (carry v₀ v x)) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have hu0 : ‖‖v₀‖⁻¹ • v₀‖ = 1 := norm_smul_inv_norm h0
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv
  have hne := (one_add_inner_pos h0 hv hpos).ne'
  have hv' : (z.re * ‖v‖) • (‖v‖⁻¹ • v) = z.re • v := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), mul_one]
  have e : tangentMap v (carry v₀ v x) z = turn (‖v₀‖⁻¹ • v₀) (‖v‖⁻¹ • v)
      ((z.re * ‖v‖) • (‖v₀‖⁻¹ • v₀) + z.im • x) := by
    rw [turn_add_smul, turn_apply hu0 hne, hv', tangentMap_apply, carry]
  rw [e, ← norm_eq_zero, norm_turn hu0 hu hne, norm_eq_zero, smul_smul] at hz
  have h2 := (injective_iff_map_eq_zero _).1 h
    (((z.re * ‖v‖ * ‖v₀‖⁻¹ : ℝ) : ℂ) + z.im * I) (by simpa [tangentMap_apply] using hz)
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp [norm_ne_zero_iff.2 hv, norm_ne_zero_iff.2 h0] at h3 h4
  exact Complex.ext h3 h4

theorem contDiff_carry {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f h x : T → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (hx :
      ContDiff ℝ ∞ x)
    (hne : ∀ p, f p ≠ 0 ∧ h p ≠ 0 ∧ 0 < ‖f p‖ * ‖h p‖ + ⟪f p, h p⟫) :
    ContDiff ℝ ∞ fun p => carry (f p) (h p) (x p) := by
  have hN : ∀ {f : T → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ f → (∀ p, f p ≠ 0) →
      ContDiff ℝ ∞ fun p => ‖f p‖⁻¹ • f p := fun hf h0 =>
    ((hf.norm ℝ h0).inv fun p => norm_ne_zero_iff.2 (h0 p)).smul hf
  have h1 := hN hf fun p => (hne p).1
  have h2 := hN hh fun p => (hne p).2.1
  unfold carry turn
  exact (hx.sub ((((h1.add h2).inner ℝ hx).div (contDiff_const.add (h1.inner ℝ h2))
    fun p => (one_add_inner_pos (hne p).1 (hne p).2.1 (hne p).2.2).ne').smul (h1.add h2))).add
    ((contDiff_const.mul (h1.inner ℝ hx)).smul h2)

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f : ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hf : Periodic f c) : Periodic
    (deriv f) c :=
  fun θ => by rw [← deriv_comp_add_const, funext hf]

/-- **The normal field is carried along a segment of curves**: if the segment from the curves of
`d` to the curves `c'`, equal on the windows, has velocities that are never zero and never
opposite to the old ones, and separates the points of the spine, then some normal field on `c'`,
equal to the old one where the velocity is kept, gives an isotopic knot. -/
theorem exists_carried (hr : IsRoots g a) (hδ : IsWindow g a δ) {d : SpineData}
    (hd : IsData g a δ d) (he : IsEmbedded g a d) {c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hs : ∀ k, ContDiff ℝ ∞ (c' k)) (hp : ∀ k, Periodic (c' k) (2 * π))
    (hfst : ∀ k, k + 1 < 2 * g → ∀ θ : ℝ, |(loopX a k θ).re - a (k + 1)| ≤ δ →
      c' k θ = d.c k θ ∧ deriv (c' k) θ = deriv (d.c k) θ)
    (hsnd : ∀ k, k + 1 < 2 * g → ∀ θ : ℝ, |(loopX a (k + 1) θ).re - a (k + 1)| ≤ δ →
      c' (k + 1) θ = d.c (k + 1) θ ∧ deriv (c' (k + 1)) θ = deriv (d.c (k + 1)) θ)
    (hvel : ∀ k < 2 * g, ∀ θ : ℝ, deriv (c' k) θ ≠ 0 ∧
      ∃ l, 0 < ⟪l, deriv (d.c k) θ⟫ ∧ 0 ≤ ⟪l, deriv (c' k) θ⟫)
    (hinj : ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, c' k θ = c' j φ →
      loop g a k θ = loop g a j φ)
    (hsep : ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, loop g a k θ ≠ loop g a j φ →
      ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • (d.c k θ - d.c j φ) + t • (c' k θ - c' j φ) ≠ 0) :
    ∃ ν' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3), IsData g a δ { d with c := c', ν := ν' } ∧
      IsEmbedded g a { d with c := c', ν := ν' } ∧
      SpineIsotopic g a (realise g a δ d) (realise g a δ { d with c := c', ν := ν' }) ∧
      ∀ k θ, deriv (c' k) θ = deriv (d.c k) θ → ν' k θ = d.ν k θ := by
  classical
  have hv0 : ∀ k < 2 * g, ∀ θ : ℝ, deriv (d.c k) θ ≠ 0 := fun k hk θ h0 => by
    obtain ⟨-, l, hl, -⟩ := hvel k hk θ
    rw [h0, inner_zero_right] at hl
    exact lt_irrefl _ hl
  set s : ℝ → ℝ := Real.smoothTransition with hsdef
  have hsI : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let v : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun k t θ =>
    (1 - s t) • deriv (d.c k) θ + s t • deriv (c' k) θ
  have hv : ∀ k < 2 * g, ∀ t θ, deriv (d.c k) θ ≠ 0 ∧ v k t θ ≠ 0 ∧
      0 < ‖deriv (d.c k) θ‖ * ‖v k t θ‖ + ⟪deriv (d.c k) θ, v k t θ⟫ := fun k hk t θ => by
    obtain ⟨hne, l, hl, hl'⟩ := hvel k hk θ
    exact ⟨hv0 k hk θ, norm_mul_add_inner_pos (hsI t) hne hl hl'⟩
  let N : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun k t θ =>
    if k < 2 * g then carry (deriv (d.c k) θ) (v k t θ) (d.ν k θ) else d.ν k θ
  let F : ℝ → SpineData := fun t =>
    { d with c := fun k θ => (1 - s t) • d.c k θ + s t • c' k θ, ν := fun k θ => N k t θ }
  have hder : ∀ t k θ, deriv ((F t).c k) θ = v k t θ := fun t k θ =>
    (((((hd.smooth_c k).differentiable (by simp)) θ).hasDerivAt.const_smul (1 - s t)).add
      ((((hs k).differentiable (by simp)) θ).hasDerivAt.const_smul (s t))).deriv
  have hs' : ContDiff ℝ ∞ fun p : ℝ × ℝ => s p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hsN : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => N k p.1 p.2 := fun k => by
    have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (d.c k) p.2 :=
      (contDiff_infty_iff_deriv.1 (hd.smooth_c k)).2.comp contDiff_snd
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => v k p.1 p.2 :=
      ((contDiff_const.sub hs').smul h0).add
        (hs'.smul ((contDiff_infty_iff_deriv.1 (hs k)).2.comp contDiff_snd))
    by_cases hk : k < 2 * g
    · simp only [N, hk, if_true]
      exact contDiff_carry h0 h1 ((hd.smooth_ν k).comp contDiff_snd) fun p => hv k hk p.1 p.2
    · simp only [N, hk, if_false]
      exact (hd.smooth_ν k).comp contDiff_snd
  have hF : IsSmoothData F :=
    { smooth_c := fun k => ((contDiff_const.sub hs').smul ((hd.smooth_c k).comp contDiff_snd)).add
        (hs'.smul ((hs k).comp contDiff_snd))
      smooth_ν := hsN
      periodic_c := fun k t θ => by
        show (1 - s t) • d.c k (θ + 2 * π) + s t • c' k (θ + 2 * π) = _
        rw [hd.periodic_c k θ, hp k θ]
      periodic_ν := fun k t θ => by
        show N k t (θ + 2 * π) = N k t θ
        simp only [N, v, periodic_deriv (hd.periodic_c k) θ, periodic_deriv (hp k) θ,
          hd.periodic_ν k θ]
      smooth_p := fun _ => contDiff_const
      smooth_A := fun _ => contDiff_const
      smooth_B := fun _ => contDiff_const
      smooth_D := fun _ => contDiff_const }
  have hveq : ∀ k t θ, deriv (c' k) θ = deriv (d.c k) θ → v k t θ = deriv (d.c k) θ :=
    fun k t θ h => by simp only [v, h, ← add_smul, sub_add_cancel, one_smul]
  have hkeep : ∀ k t θ, deriv (c' k) θ = deriv (d.c k) θ → N k t θ = d.ν k θ := fun k t θ h => by
    simp only [N, hveq k t θ h]
    split_ifs with hk
    · exact carry_self (hv0 k hk θ) _
    · rfl
  have hdata : ∀ t, IsData g a δ (F t) := fun t =>
    { smooth_c := fun k => ContDiff.comp (g := fun p : ℝ × ℝ => (F p.1).c k p.2)
        (f := fun θ : ℝ => (t, θ)) (hF.smooth_c k) (contDiff_const.prodMk contDiff_id)
      smooth_ν := fun k => ContDiff.comp (g := fun p : ℝ × ℝ => (F p.1).ν k p.2)
        (f := fun θ : ℝ => (t, θ)) (hF.smooth_ν k) (contDiff_const.prodMk contDiff_id)
      periodic_c := fun k => hF.periodic_c k t
      periodic_ν := fun k => hF.periodic_ν k t
      compat_fst := fun k hk θ hθ => by
        obtain ⟨e1, e2⟩ := hfst k hk θ hθ
        rw [hder, hveq k t θ e2, show (F t).ν k θ = _ from hkeep k t θ e2,
          show (F t).c k θ = d.c k θ by simp only [F, e1, ← add_smul, sub_add_cancel, one_smul]]
        exact hd.compat_fst k hk θ hθ
      compat_snd := fun k hk θ hθ => by
        obtain ⟨e1, e2⟩ := hsnd k hk θ hθ
        rw [hder, hveq (k + 1) t θ e2, show (F t).ν (k + 1) θ = _ from hkeep (k + 1) t θ e2,
          show (F t).c (k + 1) θ = d.c (k + 1) θ by
            simp only [F, e1, ← add_smul, sub_add_cancel, one_smul]]
        exact hd.compat_snd k hk θ hθ }
  have hemb : ∀ t, IsEmbedded g a (F t) := fun t => by
    refine ⟨fun k hk j hj θ φ h => ?_, fun k hk θ => ?_⟩
    · by_contra hne
      rcases eq_or_lt_of_le (hsI t).1 with h0 | h0
      · exact hne (he.inj k hk j hj θ φ (by simpa [F, ← h0] using h))
      rcases eq_or_lt_of_le (hsI t).2 with h1 | h1
      · exact hne (hinj k hk j hj θ φ (by simpa [F, h1] using h))
      refine hsep k hk j hj θ φ hne (s t) ⟨h0, h1⟩ ?_
      have e := sub_eq_zero.2 h
      simp only [F] at e
      rw [← e]
      simp only [smul_sub]
      abel
    · rw [hder, show (F t).ν k θ = carry (deriv (d.c k) θ) (v k t θ) (d.ν k θ) from if_pos hk]
      obtain ⟨h0, h1, h2⟩ := hv k hk t θ
      exact injective_tangentMap_carry (he.independent k hk θ) h0 h1 h2
  have hone : F 1 = { d with c := c', ν := fun k θ => N k 1 θ } := by
    simp [F, hsdef, Real.smoothTransition.one]
  have hzero : F 0 = d := by
    have hν : (fun k θ => N k 0 θ) = d.ν := funext₂ fun k θ => by
      have : v k 0 θ = deriv (d.c k) θ := by simp [v, hsdef, Real.smoothTransition.zero]
      simp only [N, this]
      split_ifs with hk
      · exact carry_self (hv0 k hk θ) _
      · rfl
    obtain ⟨c, ν, p, A, B, D⟩ := d
    simp only [F] at hν ⊢
    rw [hν]
    simp [hsdef, Real.smoothTransition.zero]
  have hiso := spineIsotopic_realise_of_family hr hδ hF fun t _ => ⟨hdata t, hemb t⟩
  rw [hone, hzero] at hiso
  exact ⟨fun k θ => N k 1 θ, hone ▸ hdata 1, hone ▸ hemb 1, hiso, fun k θ => hkeep k 1 θ⟩

end Knot.SpineModel

end
