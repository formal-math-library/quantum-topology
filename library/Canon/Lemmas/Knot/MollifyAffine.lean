/-
Lemmas for rounding the corners of a polygonal link: mollification fixes affine stretches, the
vertices of a regular projection are separated in the shadow, and the rounded corners are immersed
and embedded in the shadow.
-/
import Canon.Lemmas.Diagram.PolygonLoop
import Canon.Lemmas.Knot.Mollify

/-!
# Mollifying a polygon away from its vertices

A polygonal link is made smooth by mollifying the paths around its polygons
(`Knot.mollify`, `Diagram.polygonLoop`). This file has the facts that keep the picture seen
from above unchanged away from the vertices, and free of new cusps and double points at them.

* `Knot.mollify_eq_of_affine`: where the path is affine on the support of the bump, the
  mollification has the value of the path; so only the corners are rounded.
* `Diagram.exists_pos_forall_vertProj_polygonLoop_sub_lt`: under a regular projection the shadow
  of a vertex keeps a positive distance from the shadow of every point of the link that is not
  within half an edge of the vertex on its own polygon; so the rounded corners cross nothing.
* `Diagram.vertProj_deriv_mollify_polygonLoop_ne_zero`,
  `Diagram.eq_of_vertProj_mollify_polygonLoop_eq`: under a regular projection the shadow of the
  mollified path is immersed, and injective on the times within half an edge of a vertex; so a
  rounded corner has neither a cusp nor a double point.
-/

open MeasureTheory Set

open scoped InnerProductSpace

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The first moment of a normalised bump function centred at `0` vanishes. -/
theorem integral_mul_normed_eq_zero (φ : ContDiffBump (0 : ℝ)) :
    ∫ t, t * φ.normed volume t = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => t * φ.normed volume t) volume
  simp only [ContDiffBump.normed_neg, neg_mul] at h
  rw [integral_neg] at h
  exact self_eq_neg.1 h.symm

/-- The mollification of a path that is affine on the support of the bump around `x` has the
value of the path at `x`. -/
theorem mollify_eq_of_affine (φ : ContDiffBump (0 : ℝ)) {q : ℝ → F} {x : ℝ} {u : F}
    (h : ∀ y, |y - x| ≤ φ.rOut → q y = q x + (y - x) • u) : mollify φ q x = q x := by
  have hI : Integrable (fun t : ℝ => t * φ.normed volume t) :=
    (continuous_id.mul φ.continuous_normed).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_left)
  have e : ∀ t, φ.normed volume t • q (x - t) =
      φ.normed volume t • q x - (t * φ.normed volume t) • u := by
    intro t
    by_cases ht : t ∈ Metric.ball (0 : ℝ) φ.rOut
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have h' := h (x - t) (by
        have : x - t - x = -t := sub_eq_iff_eq_add'.2 rfl
        rw [this, abs_neg]
        exact ht.le)
      have e' : x - t - x = -t := sub_eq_iff_eq_add'.2 rfl
      rw [h', e', smul_add, smul_smul, mul_neg, neg_smul, mul_comm, sub_eq_add_neg]
    · have h0 : φ.normed volume t = 0 := by
        rw [← Function.notMem_support, φ.support_normed_eq]
        exact ht
      rw [h0, zero_smul, zero_smul, mul_zero, zero_smul, sub_zero]
  rw [mollify_apply]
  simp only [e]
  rw [integral_sub (φ.integrable_normed.smul_const _) (hI.smul_const _), integral_smul_const,
    integral_smul_const, φ.integral_normed, integral_mul_normed_eq_zero, one_smul, zero_smul,
    sub_zero]

end Knot

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

/-- Two points of space have the same shadow exactly when they have the same vertical
projection. -/
theorem polygonShadow_eq_iff_vertProj_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    polygonShadow x = polygonShadow y ↔ vertProj x = vertProj y := by
  constructor
  · intro h
    have h0 : x 0 = y 0 := congrArg Prod.fst h
    have h1 : x 1 = y 1 := congrArg Prod.snd h
    simp only [vertProj, h0, h1]
  · intro h
    have h0 : x 0 = y 0 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
      simpa [vertProj] using this
    have h1 : x 1 = y 1 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
      simpa [vertProj] using this
    exact Prod.ext h0 h1

/-- The end of an edge is the beginning of the next edge. -/
theorem polygonPoint_one (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (e : Σ j : Fin k, Fin (m j + 1)) :
    polygonPoint v (e, 1) = polygonPoint v (⟨e.1, e.2 + 1⟩, 0) := by
  simp [polygonPoint, Knot.polygonPath]

section Separation

variable {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  (hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
    ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0)

include hreg

/-- Under a regular projection, a point of a closed edge that lies over or under a vertex is
that vertex: the beginning of its edge, or the end of the edge before. -/
theorem eq_vertex_of_vertProj_eq (e₀ e : Σ j : Fin k, Fin (m j + 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (h : vertProj (polygonPoint v (e, s)) = vertProj (polygonPoint v (e₀, 0))) :
    (e = e₀ ∧ s = 0) ∨ (e = ⟨e₀.1, e₀.2 - 1⟩ ∧ s = 1) := by
  have hp : ((e₀, (0 : ℝ)) : (Σ j : Fin k, Fin (m j + 1)) × ℝ) ∈
      (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 :=
    ⟨mem_univ _, le_rfl, one_pos⟩
  have key : ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      vertProj (polygonPoint v q) = vertProj (polygonPoint v (e₀, 0)) → q = (e₀, 0) := by
    intro q hq hq'
    by_contra hne
    have := (hreg (e₀, 0) hp q hq (fun e' => hne e'.symm)
      ((polygonShadow_eq_iff_vertProj_eq _ _).2 hq'.symm)).1
    exact lt_irrefl _ this
  rcases hs.2.lt_or_eq with hlt | rfl
  · have e' := key (e, s) ⟨mem_univ _, hs.1, hlt⟩ h
    exact Or.inl ⟨(Prod.ext_iff.1 e').1, (Prod.ext_iff.1 e').2⟩
  · rw [polygonPoint_one] at h
    have e' := key (⟨e.1, e.2 + 1⟩, 0) ⟨mem_univ _, le_rfl, one_pos⟩ h
    have e'' : (⟨e.1, e.2 + 1⟩ : Σ j : Fin k, Fin (m j + 1)) = e₀ := (Prod.ext_iff.1 e').1
    subst e''
    refine Or.inr ⟨?_, rfl⟩
    obtain ⟨j, i⟩ := e
    simp

/-- Under a regular projection, the shadow of the part `[a, b]` of an edge keeps a positive
distance from the shadow of a vertex, if the part does not reach the first half of the edge that
begins at the vertex, nor the second half of the edge that ends there. -/
theorem exists_pos_forall_le_norm_vertProj_sub (e₀ e : Σ j : Fin k, Fin (m j + 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (h₁ : e = e₀ → 1 / 2 ≤ a)
    (h₂ : e = ⟨e₀.1, e₀.2 - 1⟩ → b ≤ 1 / 2) :
    ∃ c > 0, ∀ s ∈ Icc a b,
      c ≤ ‖vertProj (polygonPoint v (e, s)) - vertProj (polygonPoint v (e₀, 0))‖ := by
  have hcont : Continuous fun s : ℝ =>
      ‖vertProj (polygonPoint v (e, s)) - vertProj (polygonPoint v (e₀, 0))‖ := by
    have hp : Continuous vertProj := vertProjL.continuous
    have h1 : Continuous fun s : ℝ => polygonPoint v (e, s) := by
      obtain ⟨j, i⟩ := e
      simp only [polygonPoint_eq]
      exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact ((hp.comp h1).sub continuous_const).norm
  have hpos : ∀ s ∈ Icc a b,
      0 < ‖vertProj (polygonPoint v (e, s)) - vertProj (polygonPoint v (e₀, 0))‖ := by
    intro s hs
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    rcases eq_vertex_of_vertProj_eq hreg e₀ e ⟨ha.trans hs.1, hs.2.trans hb⟩ h with
      ⟨he, hs0⟩ | ⟨he, hs1⟩
    · exact (h₁ he).not_gt (hs.1.trans_lt (hs0.trans_lt (by norm_num)))
    · exact (h₂ he).not_gt ((lt_of_lt_of_eq (by norm_num) hs1.symm).trans_le hs.2)
  rcases (Icc a b).eq_empty_or_nonempty with hempty | hne
  · exact ⟨1, one_pos, fun s hs => by rw [hempty] at hs; exact hs.elim⟩
  · obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
    exact ⟨_, hpos s₀ hs₀, fun s hs => hmin hs⟩

/-- **Vertices are separated in the shadow.**  Under a regular projection there is a distance
`c > 0` such that a point of the link whose shadow is closer than `c` to the shadow of a vertex
lies on the same polygon, less than half an edge away from the vertex. The polygon `j` is run
through by the time `t`, one edge in each unit of time, so that the vertices are passed at the
integer times `z` and the period is `m j + 1`. -/
theorem exists_pos_forall_vertProj_polygonLoop_sub_lt :
    ∃ c > 0, ∀ (j₀ : Fin k) (z : ℤ) (j : Fin k) (t : ℝ),
      ‖vertProj (polygonLoop (v j) (polygonAngle (m j) t)) -
          vertProj (polygonLoop (v j₀) (polygonAngle (m j₀) z))‖ < c →
        j = j₀ ∧ ∃ w : ℤ, |t - z - w * ((m j₀ : ℝ) + 1)| < 1 / 2 := by
  -- for a vertex and an edge: the part of the edge that is far from the vertex
  have hpair : ∀ x : (Σ j : Fin k, Fin (m j + 1)) × (Σ j : Fin k, Fin (m j + 1)),
      ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, (x.2 = x.1 → 1 / 2 ≤ s) →
        (x.2 = ⟨x.1.1, x.1.2 - 1⟩ → s ≤ 1 / 2) →
        c ≤ ‖vertProj (polygonPoint v (x.2, s)) - vertProj (polygonPoint v (x.1, 0))‖ := by
    rintro ⟨e₀, e⟩
    by_cases h1 : e = e₀
    · by_cases h2 : e = ⟨e₀.1, e₀.2 - 1⟩
      · obtain ⟨c, hc, hle⟩ := exists_pos_forall_le_norm_vertProj_sub hreg e₀ e
          (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (fun _ => le_rfl)
          (fun _ => le_rfl)
        exact ⟨c, hc, fun s _ hs1 hs2 => hle s ⟨hs1 h1, hs2 h2⟩⟩
      · obtain ⟨c, hc, hle⟩ := exists_pos_forall_le_norm_vertProj_sub hreg e₀ e
          (a := 1 / 2) (b := 1) (by norm_num) le_rfl (fun _ => le_rfl) (fun h => absurd h h2)
        exact ⟨c, hc, fun s hs hs1 _ => hle s ⟨hs1 h1, hs.2⟩⟩
    · by_cases h2 : e = ⟨e₀.1, e₀.2 - 1⟩
      · obtain ⟨c, hc, hle⟩ := exists_pos_forall_le_norm_vertProj_sub hreg e₀ e
          (a := 0) (b := 1 / 2) le_rfl (by norm_num) (fun h => absurd h h1) (fun _ => le_rfl)
        exact ⟨c, hc, fun s hs _ hs2 => hle s ⟨hs.1, hs2 h2⟩⟩
      · obtain ⟨c, hc, hle⟩ := exists_pos_forall_le_norm_vertProj_sub hreg e₀ e
          (a := 0) (b := 1) le_rfl le_rfl (fun h => absurd h h1) (fun h => absurd h h2)
        exact ⟨c, hc, fun s hs _ _ => hle s hs⟩
  choose c hc hle using hpair
  obtain ⟨c₀, hc₀, hc₀le⟩ := Knot.exists_pos_forall_le_of_finite c hc
  refine ⟨c₀, hc₀, fun j₀ z j t hlt => ?_⟩
  rw [polygonLoop_polygonAngle_eq_polygonPoint, polygonLoop_polygonAngle_eq_polygonPoint,
    polygonPosition, polygonPosition, Int.fract_intCast] at hlt
  have hfr0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have hfr1 : Int.fract t < 1 := Int.fract_lt_one t
  have hfl : (⌊t⌋ : ℝ) + Int.fract t = t := Int.floor_add_fract t
  have hnot : ¬ (((⟨j, polygonEdgeAt (m j) t⟩ : Σ j : Fin k, Fin (m j + 1)) =
        ⟨j₀, polygonEdgeAt (m j₀) z⟩ → 1 / 2 ≤ Int.fract t) ∧
      ((⟨j, polygonEdgeAt (m j) t⟩ : Σ j : Fin k, Fin (m j + 1)) =
        ⟨j₀, polygonEdgeAt (m j₀) z - 1⟩ → Int.fract t ≤ 1 / 2)) := fun h =>
    absurd ((hc₀le (⟨j₀, polygonEdgeAt (m j₀) z⟩, ⟨j, polygonEdgeAt (m j) t⟩)).trans
      (hle (⟨j₀, polygonEdgeAt (m j₀) z⟩, ⟨j, polygonEdgeAt (m j) t⟩) _ ⟨hfr0, hfr1.le⟩ h.1 h.2))
      (not_le.2 hlt)
  rw [not_and_or] at hnot
  rcases hnot with h | h
  · -- the point is on the first half of the edge that begins at the vertex
    rw [Classical.not_imp, not_le] at h
    obtain ⟨h1, hlt'⟩ := h
    have hj : j = j₀ := congrArg Sigma.fst h1
    subst hj
    have hi : polygonEdgeAt (m j) t = polygonEdgeAt (m j) z := eq_of_heq (Sigma.mk.inj h1).2
    refine ⟨rfl, ?_⟩
    obtain ⟨w, hw⟩ := polygonEdgeAt_eq_iff.1 hi
    rw [Int.floor_intCast] at hw
    refine ⟨-w, ?_⟩
    have hz : (z : ℝ) = ⌊t⌋ + w * ((m j : ℝ) + 1) := by exact_mod_cast hw
    have e1 : t - z - ((-w : ℤ) : ℝ) * ((m j : ℝ) + 1) = Int.fract t := by
      push_cast
      linarith
    rw [e1, abs_lt]
    constructor <;> linarith
  · -- the point is on the second half of the edge that ends at the vertex
    rw [Classical.not_imp, not_le] at h
    obtain ⟨h2, hgt'⟩ := h
    have hj : j = j₀ := congrArg Sigma.fst h2
    subst hj
    have hi : polygonEdgeAt (m j) t = polygonEdgeAt (m j) ((z : ℝ) - 1) := by
      rw [polygonEdgeAt_sub_one]
      exact eq_of_heq (Sigma.mk.inj h2).2
    refine ⟨rfl, ?_⟩
    obtain ⟨w, hw⟩ := polygonEdgeAt_eq_iff.1 hi
    have hfz : ⌊(z : ℝ) - 1⌋ = z - 1 := by
      have : ((z : ℝ) - 1) = ((z - 1 : ℤ) : ℝ) := by push_cast; exact rfl
      rw [this, Int.floor_intCast]
    rw [hfz] at hw
    refine ⟨-w, ?_⟩
    have hz : (z : ℝ) - 1 = ⌊t⌋ + w * ((m j : ℝ) + 1) := by exact_mod_cast hw
    have e1 : t - z - ((-w : ℤ) : ℝ) * ((m j : ℝ) + 1) = Int.fract t - 1 := by
      push_cast
      linarith
    rw [e1, abs_lt]
    constructor <;> linarith

end Separation

/-- The component of a vector of space along a horizontal direction is determined by its
vertical projection. -/
theorem inner_eq_of_vertProj_eq {x y w : EuclideanSpace ℝ (Fin 3)} (hw : w 2 = 0)
    (h : vertProj x = vertProj y) : ⟪x, w⟫_ℝ = ⟪y, w⟫_ℝ := by
  have h0 : x 0 = y 0 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simpa [vertProj] using this
  have h1 : x 1 = y 1 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simpa [vertProj] using this
  simp [PiLp.inner_apply, Fin.sum_univ_three, hw, h0, h1]

section Vertex

variable {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
  (hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
    ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0)
  (φ : ContDiffBump (0 : ℝ)) {j : Fin k} (hφ : φ.rOut < polygonAngle (m j) (1 / 2))

include hv hreg hφ

/-- Under a regular projection, the mollification of the path around a polygon by a bump shorter
than half an edge advances, at all times within half an edge of a vertex, in one horizontal
direction. -/
theorem exists_forall_inner_deriv_mollify_polygonLoop_pos (z : ℤ) :
    ∃ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 ∧ ∀ t : ℝ, |t - z| ≤ 1 / 2 →
      0 < ⟪deriv (Knot.mollify φ (polygonLoop (v j))) (polygonAngle (m j) t), w⟫_ℝ := by
  obtain ⟨w, hw, μ, hμ, hmono⟩ := exists_monoRate_polygonLoop_vertex hv hreg j z
  refine ⟨w, hw, fun t ht => ?_⟩
  have hc : 0 < 2 * Real.pi / ((m j : ℝ) + 1) := div_pos Real.two_pi_pos (by positivity)
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  refine Knot.dirNear_mollify φ (continuous_polygonLoop (v j)) hφ _ w μ hμ (hmono.mono ?_ ?_)
  · have e : polygonAngle (m j) t - polygonAngle (m j) (1 / 2) - polygonAngle (m j) (z - 1) =
        2 * Real.pi / ((m j : ℝ) + 1) * (t - z + 1 / 2) := by
      unfold polygonAngle
      ring
    have : 0 ≤ 2 * Real.pi / ((m j : ℝ) + 1) * (t - z + 1 / 2) :=
      mul_nonneg hc.le (neg_le_iff_add_nonneg.1 h1)
    linarith
  · have e : polygonAngle (m j) (z + 1) - (polygonAngle (m j) t + polygonAngle (m j) (1 / 2)) =
        2 * Real.pi / ((m j : ℝ) + 1) * (z + 1 / 2 - t) := by
      unfold polygonAngle
      ring
    have : 0 ≤ 2 * Real.pi / ((m j : ℝ) + 1) * (z + 1 / 2 - t) :=
      mul_nonneg hc.le (by linarith)
    exact sub_nonneg.1 (this.trans_eq e.symm)

/-- **The rounded polygon is immersed in the plane.**  Under a regular projection, the shadow of
the mollification of the path around a polygon, by a bump shorter than half an edge, has nowhere
velocity zero. -/
theorem vertProj_deriv_mollify_polygonLoop_ne_zero (θ : ℝ) :
    vertProj (deriv (Knot.mollify φ (polygonLoop (v j))) θ) ≠ 0 := by
  intro h0
  set t : ℝ := θ * ((m j : ℝ) + 1) / (2 * Real.pi) with ht
  obtain ⟨w, hw, hpos⟩ :=
    exists_forall_inner_deriv_mollify_polygonLoop_pos hv hreg φ hφ (round t)
  have h := hpos t (abs_sub_round t)
  have e0 : vertProj (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    fin_cases i <;> simp [vertProj]
  rw [ht, polygonAngle_mul_div, inner_eq_of_vertProj_eq (y := 0) hw (by rw [h0, e0]),
    inner_zero_left] at h
  exact lt_irrefl _ h

/-- **The rounded corner has no double point.**  Under a regular projection, the shadow of the
mollification of the path around a polygon, by a bump shorter than half an edge, is injective on
the times within half an edge of a vertex. -/
theorem eq_of_vertProj_mollify_polygonLoop_eq (z : ℤ) {s t : ℝ} (hs : |s - z| ≤ 1 / 2)
    (ht : |t - z| ≤ 1 / 2)
    (h : vertProj (Knot.mollify φ (polygonLoop (v j)) (polygonAngle (m j) s)) =
      vertProj (Knot.mollify φ (polygonLoop (v j)) (polygonAngle (m j) t))) : s = t := by
  obtain ⟨w, hw, hpos⟩ := exists_forall_inner_deriv_mollify_polygonLoop_pos hv hreg φ hφ z
  have hdiff : Differentiable ℝ (Knot.mollify φ (polygonLoop (v j))) :=
    (Knot.contDiff_mollify φ (continuous_polygonLoop (v j))).differentiable (by simp)
  -- the component along `w` grows strictly between two such times
  have key : ∀ a b : ℝ, |a - z| ≤ 1 / 2 → |b - z| ≤ 1 / 2 → a < b →
      ⟪Knot.mollify φ (polygonLoop (v j)) (polygonAngle (m j) a), w⟫_ℝ <
        ⟪Knot.mollify φ (polygonLoop (v j)) (polygonAngle (m j) b), w⟫_ℝ := by
    intro a b ha hb hab
    have hd : ∀ τ, HasDerivAt (fun x => ⟪Knot.mollify φ (polygonLoop (v j)) x, w⟫_ℝ)
        ⟪deriv (Knot.mollify φ (polygonLoop (v j))) τ, w⟫_ℝ τ := by
      intro τ
      have h1 := (hdiff τ).hasDerivAt.inner ℝ (hasDerivAt_const τ w)
      simpa using h1
    have hmono : StrictMonoOn (fun x => ⟪Knot.mollify φ (polygonLoop (v j)) x, w⟫_ℝ)
        (Icc (polygonAngle (m j) a) (polygonAngle (m j) b)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
      · exact fun x _ => (hd x).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hd x).deriv, ← polygonAngle_mul_div (m j) x]
        have hx1 := hx.1
        have hx2 := hx.2
        rw [← polygonAngle_mul_div (m j) x] at hx1 hx2
        have h1 := (polygonAngle_strictMono (m j)).lt_iff_lt.1 hx1
        have h2 := (polygonAngle_strictMono (m j)).lt_iff_lt.1 hx2
        refine hpos _ (abs_le.2 ⟨?_, ?_⟩)
        · exact (abs_le.1 ha).1.trans (sub_le_sub h1.le le_rfl)
        · exact (sub_le_sub h2.le le_rfl).trans (abs_le.1 hb).2
    have hle := (polygonAngle_strictMono (m j) hab).le
    exact hmono (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) (polygonAngle_strictMono (m j) hab)
  have he := inner_eq_of_vertProj_eq hw h
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact absurd he (key s t hs ht hlt).ne
  · exact heq
  · exact absurd he (key t s ht hs hgt).ne'

end Vertex

end Diagram
