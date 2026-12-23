/-
The points of a handle over planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Degrees
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandleMap

/-!
# The points of a handle

A handle over a resolution lies over one more plane.  Over the origin of this plane are the spheres
over an arc, and far out on the axes are those over two segments.

## Main results

* `SymplecticKhovanov.IsHandle.mem_handleSet_iff`: the points of the handle are given by matrices
  over points of the plane.
* `SymplecticKhovanov.IsHandle.planePoint_zero_mem_handleSet_iff`: the part over the origins.
* `SymplecticKhovanov.IsHandle.exists_diagonal_handleSet`,
  `SymplecticKhovanov.IsHandle.exists_axes_handleSet`: near the origins the handle is a product with
  the diagonals, and far out it is a product with the axes.
-/

open Set Metric EmbeddedKahler SeidelSmith Filter Topology Function Module
open FurtherProofs.SeidelSmith
open scoped ContDiff ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

/-! ### The last plane -/

section Plane

variable {η : ℝ} {H : Handle}

/-- The coordinates in the plane. -/
theorem Handle.plane_re_im (H : Handle) (s t : ℝ) : (H.plane s t).re = s - H.side t * H.spread s ∧
    (H.plane s t).im = s + H.side t * H.spread s := by
  simp [Handle.plane, add_comm, sub_eq_add_neg]

/-- The function `cap` is not negative between `-1` and `1`. -/
theorem IsCross.cap_nonneg {cap rise : ℝ → ℝ} (h : IsCross cap rise) {u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) : 0 ≤ cap u := by
  have h1 : MonotoneOn cap (Icc (-1) 1) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    h.contDiff_cap.continuous.continuousOn
    (h.contDiff_cap.differentiable (by simp)).differentiableOn
    fun u hu => (h.deriv_cap_pos u (interior_subset hu)).le
  exact h.cap_neg_one.ge.trans (h1 (by simp) hu hu.1)

variable (h : IsHandle η H)
include h

/-- The distance from the diagonal is at most the distance along it. -/
theorem IsHandle.abs_side_mul_spread_le (s t : ℝ) : |H.side t * H.spread s| ≤ |s| := by
  have h1 : |H.spread s| ≤ |s| := by
    obtain ⟨ρ, hρ, h1⟩ := h.exists_inner
    rcases eq_or_ne s 0 with rfl | hs
    · rw [(h1 0 (by simpa using hρ.le)).1]
    · obtain ⟨h2, h3⟩ := h.spread_mem s
      refine le_of_mul_le_mul_left ?_ (abs_pos.2 hs)
      rwa [← abs_mul, abs_of_nonneg h2, ← sq, sq_abs]
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.abs_side_le t)).trans h1

/-- The plane: the closed first and third quadrants. -/
theorem IsHandle.plane_mul_nonneg (s t : ℝ) : 0 ≤ (H.plane s t).re * (H.plane s t).im := by
  have h1 := sq_le_sq.2 (h.abs_side_mul_spread_le s t)
  rw [(H.plane_re_im s t).1, (H.plane_re_im s t).2]
  linarith

/-- The point of the plane is bounded by `s`. -/
theorem IsHandle.norm_plane_le (s t : ℝ) : ‖H.plane s t‖ ≤ 2 * |s| := by
  have h1 := sq_le_sq.2 (h.abs_side_mul_spread_le s t)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, (H.plane_re_im s t).1,
    (H.plane_re_im s t).2, mul_pow, sq_abs]
  linarith

/-- Near the origin of the plane: the diagonal. -/
theorem IsHandle.exists_near : ∃ ρ > 0, ∀ s, |s| ≤ ρ → H.rise s = 0 ∧
    ∀ t, H.plane s t = s * (1 + Complex.I) := by
  obtain ⟨ρ, hρ, h1⟩ := h.exists_inner
  refine ⟨ρ, hρ, fun s hs => ⟨(h1 s hs).2, fun t => ?_⟩⟩
  rw [Handle.plane, (h1 s hs).1]
  simp [mul_comm]

/-- Far out in the plane: the axes, and the points and the entries over them. -/
theorem IsHandle.exists_far : ∃ R > 0, ∀ s, R ≤ |s| → ∀ u ∈ Icc (-1 : ℝ) 1,
    (∀ t, (u, s, t) ∈ H.surface → ∃ b : Bool, H.plane s t = 2 * s * (if b then 1 else Complex.I) ∧
      H.entry (u, t) = (if b then -1 else 1) * (η / 2 * (1 + u) : ℝ)) ∧
    ∀ b : Bool, ∃ t, (u, s, t) ∈ H.surface ∧ H.plane s t = 2 * s * (if b then 1 else Complex.I) ∧
      H.entry (u, t) = (if b then -1 else 1) * (η / 2 * (1 + u) : ℝ) := by
  obtain ⟨R, hR, h1⟩ := h.exists_outer
  refine ⟨R, hR, fun s hs u hu => ?_⟩
  have h2 (t : ℝ) (ht : 1 ≤ t) : H.plane s t = 2 * s * Complex.I ∧ H.plane s (-t) = 2 * s := by
    rw [Handle.plane, Handle.plane, (h1 s hs).1, (h.side_eq t ht).1, (h.side_eq t ht).2]
    constructor <;> push_cast
    · linear_combination (s : ℂ) * Complex.I_sq
    · linear_combination -(s : ℂ) * Complex.I_sq
  have h3 : 2 ≤ H.cap u + H.rise s := by linarith [h.toIsCross.cap_nonneg hu, (h1 s hs).2]
  constructor
  · intro t ht
    replace ht : t ^ 2 + 1 = H.cap u + H.rise s := ht.2
    have h4 : 1 ≤ |t| := (one_le_sq_iff_one_le_abs t).1 (by linarith)
    rcases le_abs.1 h4 with h4 | h4
    · exact ⟨false, by simpa using (h2 t h4).1, by simpa using (h.entry_eq u t h4).1⟩
    · refine ⟨true, ?_, ?_⟩
      · simpa using (h2 (-t) h4).2
      · simpa using (h.entry_eq u (-t) h4).2
  · have h4 : 1 ≤ √(H.cap u + H.rise s - 1) := Real.one_le_sqrt.2 (by linarith)
    have h5 : √(H.cap u + H.rise s - 1) ^ 2 + 1 = H.cap u + H.rise s := by
      rw [Real.sq_sqrt (by linarith), sub_add_cancel]
    rintro (_ | _)
    · exact ⟨_, ⟨hu, h5⟩, by simpa using (h2 _ h4).1, by simpa using (h.entry_eq u _ h4).1⟩
    · refine ⟨_, ⟨hu, (congrArg (· + 1) (neg_sq _)).trans h5⟩, ?_, ?_⟩
      · simpa using (h2 _ h4).2
      · simpa using (h.entry_eq u _ h4).2

end Plane

/-! ### The points of the handle -/

section Points

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {N : ℕ} {ε : Bool} {η : ℝ} {H : Handle}

/-- The matrices of the handle at the height `u` and the time `t` are those over a point. -/
theorem IsHandle.exists_handleMatrix_eq_iff (h : IsHandle η H) {P m : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : P.trace = 1) (hdet : P.det = 0) {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : H.cap u ≤ t ^ 2 + 1) :
    (∃ v, ‖v‖ = 1 ∧ splitEntry P v = u ∧ handleMatrix ε η H P v t = m) ↔
      m ∈ arcMatrices P (-η ^ 2) 0 {-((if ε then 1 else -1) * H.entry (u, t))} := by
  obtain ⟨h1, h2⟩ := h.sq_block u hu t ht
  have h3 : (if ε then 1 else Complex.I) * H.block (u, t) ≠ 0 :=
    mul_ne_zero (by cases ε <;> simp) h1
  have h4 : ((if ε then 1 else Complex.I) * H.block (u, t)) ^ 2 * (1 - (u : ℂ) ^ 2) =
      -((-((if ε then 1 else -1) * H.entry (u, t))) ^ 3 +
        -(η : ℂ) ^ 2 * -((if ε then 1 else -1) * H.entry (u, t)) - 0) := by
    rw [mul_pow, mul_assoc, h2]
    cases ε
    · simp only [Bool.false_eq_true, if_false, Complex.I_sq]
      ring
    · simp only [if_true]
      ring
  have h5 : (-((if ε then 1 else -1) * H.entry (u, t))) ^ 2 + -(η : ℂ) ^ 2 =
      H.entry (u, t) ^ 2 - η ^ 2 := by
    cases ε <;> simp <;> ring
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    have h6 := crossMatrix_mem_arcMatrices htr hdet hv (mem_singleton _) h3 h4
    rwa [h5, neg_neg] at h6
  · intro hm
    obtain ⟨v, hv, rfl, h6⟩ := exists_crossMatrix_eq htr hdet (abs_le.2 hu) h3 h4 hm
    rw [h5, neg_neg] at h6
    exact ⟨v, hv, rfl, h6⟩

variable {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ} {Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E}
  {V : Set (PlaneSpace E₀ N)}

/-- The points of the handle. -/
theorem IsHandle.mem_handleSet_iff (h : IsHandle η H)
    (hP : ∀ p ∈ V, (P p.fst).trace = 1 ∧ (P p.fst).det = 0) {w : PlaneSpace E (N + 1)} :
    w ∈ handleSet ε η H P Ψ V ↔ ∃ p ∈ V, ∃ u s t, (u, s, t) ∈ H.surface ∧
      ∃ m ∈ arcMatrices (P p.fst) (-η ^ 2) 0 {-((if ε then 1 else -1) * H.entry (u, t))},
        snocPoint (Ψ (p.fst, m), p.snd, H.plane s t) = w := by
  have h1 {u s t : ℝ} (h' : (u, s, t) ∈ H.surface) : H.cap u ≤ t ^ 2 + 1 :=
    (le_add_of_nonneg_right (h.toIsCross.rise_nonneg s)).trans_eq h'.2.symm
  constructor
  · rintro ⟨p, hp, v, hv, s, t, hst, rfl⟩
    exact ⟨p, hp, _, s, t, hst, _, (h.exists_handleMatrix_eq_iff (hP p hp).1 (hP p hp).2 hst.1
      (h1 hst)).1 ⟨v, mem_sphere_zero_iff_norm.1 hv, rfl, rfl⟩, rfl⟩
  · rintro ⟨p, hp, u, s, t, hst, m, hm, rfl⟩
    obtain ⟨v, hv, rfl, rfl⟩ := (h.exists_handleMatrix_eq_iff (hP p hp).1 (hP p hp).2 hst.1
      (h1 hst)).2 hm
    exact ⟨p, hp, v, mem_sphere_zero_iff_norm.2 hv, s, t, hst, rfl⟩

/-- The arc over the origin of the plane. -/
theorem Handle.mem_turnedArc_iff (H : Handle) {x : ℂ} : x ∈ turnedArc ε H.arc ↔
    ∃ u ∈ Icc (-1 : ℝ) 1, ∃ t, t ^ 2 + 1 = H.cap u ∧
      x = -((if ε then 1 else -1) * H.entry (u, t)) := by
  cases ε
  · simp [turnedArc, Handle.arc, neg_eq_iff_eq_neg]
  · simp [turnedArc, Handle.arc]

/-- The matrices over an arc are those over its points. -/
theorem mem_arcMatrices_iff {P m : Matrix (Fin 2) (Fin 2) ℂ} {p q : ℂ} {Γ : Set ℂ} :
    m ∈ arcMatrices P p q Γ ↔ ∃ x ∈ Γ, m ∈ arcMatrices P p q {x} := by
  simp [arcMatrices]

/-- Another value of one of the first coordinates. -/
theorem planePoint_update_castSucc (x : E × EuclideanSpace ℂ (Fin N) × ℂ) (k : Fin N) (z : ℂ) :
    planePoint (snocPoint x).fst (update (snocPoint x).snd k.castSucc z) =
      snocPoint (x.1, WithLp.toLp 2 (update x.2.1 k z), x.2.2) :=
  congrArg (planePoint x.1) (Fin.snoc_update (α := fun _ => ℂ) ..).symm

/-- Another value of the last coordinate. -/
theorem planePoint_update_last (x : E × EuclideanSpace ℂ (Fin N) × ℂ) (z : ℂ) :
    planePoint (snocPoint x).fst (update (snocPoint x).snd (Fin.last N) z) =
      snocPoint (x.1, x.2.1, z) :=
  congrArg (planePoint x.1) (Fin.update_snoc_last (α := fun _ => ℂ) ..)

/-- The point from its coordinates. -/
theorem snocPoint_eq_planePoint_iff {x : E × EuclideanSpace ℂ (Fin N) × ℂ} {y : E}
    {ζ : Fin (N + 1) → ℂ} : snocPoint x = planePoint y ζ ↔
      x.1 = y ∧ (∀ k, x.2.1 k = ζ k.castSucc) ∧ x.2.2 = ζ (Fin.last N) := by
  constructor
  · intro h
    exact ⟨congrArg (fun w : PlaneSpace E (N + 1) => w.fst) h, fun k => by
      rw [← snocPoint_snd_castSucc, h]
      rfl, by
      rw [← snocPoint_snd_last, h]
      rfl⟩
  · rintro ⟨rfl, h1, h2⟩
    refine congrArg (planePoint x.1) (funext fun k => ?_)
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simpa using h2
    · simpa using h1 l

variable {d : ℕ} {K : Set E₀} {L : (Fin N → Bool) → Set E₀} {r : ℝ} (h : IsHandle η H)
  (hV : IsTrace d K L V r) (hP : ∀ p ∈ V, (P p.fst).trace = 1 ∧ (P p.fst).det = 0)
include h hV hP

/-- The handle lies over the closed first and third quadrants of the planes. -/
theorem IsHandle.mul_nonneg_of_mem_handleSet {w : PlaneSpace E (N + 1)}
    (hw : w ∈ handleSet ε η H P Ψ V) (k : Fin (N + 1)) : 0 ≤ (w.snd k).re * (w.snd k).im := by
  obtain ⟨p, hp, u, s, t, -, m, -, rfl⟩ := (h.mem_handleSet_iff hP).1 hw
  refine Fin.lastCases ?_ (fun l => ?_) k
  · rw [snocPoint_snd_last]
    exact h.plane_mul_nonneg s t
  · rw [snocPoint_snd_castSucc]
    exact hV.mem_quadrants p hp l

/-- Near the origins of the planes it is a product with the diagonals. -/
theorem IsHandle.exists_diagonal_handleSet : ∃ ρ > 0, ∀ w ∈ handleSet ε η H P Ψ V, ∀ k,
    ‖w.snd k‖ ≤ ρ → (w.snd k).re = (w.snd k).im ∧ ∀ c : ℝ, ‖c * (1 + Complex.I)‖ ≤ ρ →
      planePoint w.fst (update w.snd k (c * (1 + Complex.I))) ∈ handleSet ε η H P Ψ V := by
  obtain ⟨ρ, hρ, h1⟩ := hV.exists_diagonal
  obtain ⟨ρ', hρ', h2⟩ := h.exists_near
  refine ⟨min ρ ρ', lt_min hρ hρ', fun w hw k hk => ?_⟩
  obtain ⟨p, hp, u, s, t, hst, m, hm, rfl⟩ := (h.mem_handleSet_iff hP).1 hw
  revert hk
  refine Fin.lastCases (fun hk => ?_) (fun l hk => ?_) k
  · rw [snocPoint_snd_last] at hk ⊢
    obtain ⟨h3, h4⟩ := h2 s ((H.abs_le_norm_plane s t).trans (hk.trans (min_le_right _ _)))
    refine ⟨by simp [h4], fun c hc => ?_⟩
    have h5 : |c| ≤ ‖c * (1 + Complex.I)‖ := by
      simpa using Complex.abs_re_le_norm (c * (1 + Complex.I))
    obtain ⟨h5, h6⟩ := h2 c (h5.trans (hc.trans (min_le_right _ _)))
    rw [planePoint_update_last, ← h6 t]
    refine (h.mem_handleSet_iff hP).2 ⟨p, hp, u, c, t, ⟨hst.1, ?_⟩, m, hm, rfl⟩
    have h7 := hst.2
    dsimp only at h7 ⊢
    rw [h7, h3, h5]
  · rw [snocPoint_snd_castSucc] at hk ⊢
    obtain ⟨h3, h4⟩ := h1 p hp l (hk.trans (min_le_left _ _))
    refine ⟨h3, fun c hc => ?_⟩
    rw [planePoint_update_castSucc]
    exact (h.mem_handleSet_iff hP).2
      ⟨_, h4 c (hc.trans (min_le_left _ _)), u, s, t, hst, m, hm, rfl⟩

/-- Over the origins of the planes are the spheres over the arc. -/
theorem IsHandle.planePoint_zero_mem_handleSet_iff {y : E} :
    planePoint y 0 ∈ handleSet ε η H P Ψ V ↔
      y ∈ arcSet P Ψ (-η ^ 2) 0 (turnedArc ε H.arc) K := by
  obtain ⟨ρ, hρ, h1⟩ := h.exists_near
  obtain ⟨h2, h3⟩ := h1 0 (by simpa using hρ.le)
  simp_rw [h.mem_handleSet_iff hP, snocPoint_eq_planePoint_iff]
  constructor
  · rintro ⟨p, hp, u, s, t, hst, m, hm, rfl, h4, h5⟩
    obtain rfl : s = 0 := by
      have h6 := H.abs_le_norm_plane s t
      rw [show H.plane s t = 0 from h5, norm_zero] at h6
      exact abs_nonpos_iff.1 h6
    have h6 : planePoint p.fst 0 = p :=
      WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (funext fun k => (h4 k).symm)))
    refine ⟨p.fst, (hV.mem_zero_iff _).1 (h6 ▸ hp), m, mem_arcMatrices_iff.2 ⟨_,
      H.mem_turnedArc_iff.2 ⟨u, hst.1, t, ?_, rfl⟩, hm⟩, rfl⟩
    have h7 := hst.2
    dsimp only at h7
    rw [h7, h2, add_zero]
  · rintro ⟨Q, hQ, m, hm, rfl⟩
    obtain ⟨_, hx, hm⟩ := mem_arcMatrices_iff.1 hm
    obtain ⟨u, hu, t, ht, rfl⟩ := H.mem_turnedArc_iff.1 hx
    exact ⟨planePoint Q 0, (hV.mem_zero_iff Q).2 hQ, u, 0, t, ⟨hu, by simp [ht, h2]⟩, m, hm, rfl,
      fun k => rfl, by simp [h3]⟩

omit h hV hP in
/-- The points of a segment. -/
theorem mem_sideArc_iff_height (hη : 0 < η) {b : Bool} {x : ℂ} : x ∈ sideArc b η ↔
    ∃ u ∈ Icc (-1 : ℝ) 1, x = (if b then 1 else -1) * (η / 2 * (1 + u) : ℝ) := by
  have h1 (y : ℝ) (hy : y ∈ Icc 0 η) : ∃ u ∈ Icc (-1 : ℝ) 1, y = η / 2 * (1 + u) := by
    refine ⟨2 * y / η - 1, ⟨?_, ?_⟩, ?_⟩
    · have : 0 ≤ 2 * y / η := div_nonneg (by linarith [hy.1]) hη.le
      linarith
    · have : 2 * y / η ≤ 2 := (div_le_iff₀ hη).2 (by linarith [hy.2])
      linarith
    · field_simp
      ring
  have h2 (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : η / 2 * (1 + u) ∈ Icc 0 η :=
    ⟨mul_nonneg (by linarith) (by linarith [hu.1]), by nlinarith [hu.2]⟩
  cases b
  · constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨u, hu, h3⟩ := h1 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      exact ⟨u, hu, Complex.ext (by simp [← h3]) (by simp [← h3])⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-(η / 2 * (1 + u)), ⟨by linarith [(h2 u hu).2], by linarith [(h2 u hu).1]⟩,
        Complex.ext (by simp) (by simp)⟩
  · constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨u, hu, h3⟩ := h1 y hy
      exact ⟨u, hu, Complex.ext (by simp [← h3]) (by simp [← h3])⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨η / 2 * (1 + u), h2 u hu, Complex.ext (by simp) (by simp)⟩

/-- Far out in the planes it is a product with the axes. -/
theorem IsHandle.exists_axes_handleSet (hη : 0 < η) : ∃ r' > 0,
    (∀ w ∈ handleSet ε η H P Ψ V, ∀ k, r' ≤ ‖w.snd k‖ →
      ((w.snd k).re = 0 ∨ (w.snd k).im = 0) ∧ ∀ c : ℝ, r' ≤ ‖c * w.snd k‖ →
        planePoint w.fst (update w.snd k (c * w.snd k)) ∈ handleSet ε η H P Ψ V) ∧
    ∀ S y, planePoint y (corner r' S) ∈ handleSet ε η H P Ψ V ↔
      y ∈ arcSet P Ψ (-η ^ 2) 0 (sideArc (S (Fin.last N) == ε) η) (L fun l => S l.castSucc) := by
  obtain ⟨R, hR, h1⟩ := h.exists_far
  have hr := hV.pos
  refine ⟨max r (2 * R), lt_max_of_lt_left hr, fun w hw k hk => ?_, fun S y => ?_⟩
  · obtain ⟨p, hp, u, s, t, hst, m, hm, rfl⟩ := (h.mem_handleSet_iff hP).1 hw
    revert hk
    refine Fin.lastCases (fun hk => ?_) (fun l hk => ?_) k
    · rw [snocPoint_snd_last] at hk ⊢
      have h2 : R ≤ |s| := by linarith [hk.trans (h.norm_plane_le s t), le_max_right r (2 * R)]
      obtain ⟨b, h3, h4⟩ := (h1 s h2 u hst.1).1 t hst
      dsimp only at hk ⊢
      rw [h3]
      refine ⟨by cases b <;> simp, fun c hc => ?_⟩
      have h5 : R ≤ |c * s| := by
        have h5 : ‖(if b then 1 else Complex.I)‖ = 1 := by cases b <;> simp
        rw [norm_mul, norm_mul, norm_mul, h5, Complex.norm_real, Complex.norm_real,
          Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs] at hc
        rw [abs_mul]
        linarith [le_max_right r (2 * R)]
      obtain ⟨t', h6, h7, h8⟩ := (h1 _ h5 u hst.1).2 b
      rw [planePoint_update_last]
      refine (h.mem_handleSet_iff hP).2 ⟨p, hp, u, c * s, t', h6, m, ?_, ?_⟩
      · rwa [h8, ← h4]
      · rw [h7]
        push_cast
        congr 3
        ring
    · rw [snocPoint_snd_castSucc] at hk ⊢
      have h2 := (le_max_left r (2 * R))
      refine ⟨hV.mem_axes p hp l (h2.trans hk), fun c hc => ?_⟩
      rw [planePoint_update_castSucc]
      exact (h.mem_handleSet_iff hP).2 ⟨_, hV.update_mem p hp l (h2.trans hk) c (h2.trans hc), u, s,
        t, hst, m, hm, rfl⟩
  · have hR' : 0 < max r (2 * R) := lt_max_of_lt_left hr
    have hc (ζ : PlaneSpace E₀ N) (hζ : ∀ k, ζ.snd k = corner (max r (2 * R)) S k.castSucc) :
        ζ ∈ V ↔ ζ.fst ∈ L fun l => S l.castSucc := by
      have h2 : planePoint ζ.fst (corner (max r (2 * R)) fun l => S l.castSucc) = ζ :=
        WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (funext fun k =>
          (hζ k).symm)))
      rw [← h2, hV.mem_iff_mem_axes]
      · refine and_iff_left fun k => ?_
        rw [corner]
        split_ifs <;> simp
      · intro k
        rw [corner]
        split_ifs <;> simp [hR', abs_of_pos]
    have hs (z : ℂ) : -((if ε then 1 else -1) * ((if S (Fin.last N) then -1 else 1) * z)) =
        (if S (Fin.last N) == ε then 1 else -1) * z := by
      cases ε <;> cases S (Fin.last N) <;> simp
    simp_rw [h.mem_handleSet_iff hP, snocPoint_eq_planePoint_iff]
    constructor
    · rintro ⟨p, hp, u, s, t, hst, m, hm, rfl, h4, h5⟩
      replace h5 : H.plane s t = corner (max r (2 * R)) S (Fin.last N) := h5
      have h6 : ‖H.plane s t‖ = max r (2 * R) := by
        rw [h5, corner]
        split_ifs <;> simp [abs_of_pos hR']
      have h7 : R ≤ |s| := by linarith [h.norm_plane_le s t, le_max_right r (2 * R)]
      obtain ⟨b, h8, h9⟩ := (h1 s h7 u hst.1).1 t hst
      obtain rfl : b = S (Fin.last N) := by
        rw [h8, corner] at h5
        have h10 := congrArg Complex.re h5
        have h11 := congrArg Complex.im h5
        cases b <;> cases h12 : S (Fin.last N) <;> simp [h12, hR'.ne] at h10 h11 ⊢
      refine ⟨p.fst, (hc p h4).1 hp, m, mem_arcMatrices_iff.2 ⟨_, (mem_sideArc_iff_height hη).2
        ⟨u, hst.1, rfl⟩, ?_⟩, rfl⟩
      rw [h9, hs] at hm
      exact hm
    · rintro ⟨Q, hQ, m, hm, rfl⟩
      obtain ⟨_, hx, hm⟩ := mem_arcMatrices_iff.1 hm
      obtain ⟨u, hu, rfl⟩ := (mem_sideArc_iff_height hη).1 hx
      have h2 : R ≤ |max r (2 * R) / 2| := by
        rw [abs_of_pos (by linarith)]
        linarith [le_max_right r (2 * R)]
      obtain ⟨t, h3, h4, h5⟩ := (h1 _ h2 u hu).2 (S (Fin.last N))
      refine ⟨planePoint Q (corner (max r (2 * R)) fun l => S l.castSucc),
        (hc _ fun k => rfl).2 hQ, u, _, t, h3, m, ?_, rfl, fun k => rfl, ?_⟩
      · rwa [h5, hs]
      · rw [h4, corner]
        split_ifs <;> push_cast <;> ring

end Points

end SymplecticKhovanov
