/-
The points and velocities of a link read off a picture that presents it.
-/
import Canon.Lemmas.Kontsevich.Link.PresentsMorseLike
import Canon.Lemmas.Kontsevich.Invariance.EdgeArcs
import Canon.Lemmas.Kontsevich.Invariance.EdgeSmooth

/-!
# The points of a presented link

When a link picture presents a link, a point of the link at which the height is not critical
moves along one edge of the picture, with the velocity of the position of the edge times the
velocity of the height; a critical point is the end of an edge, and just before it the link runs
along this edge.  Conversely every edge, at each of its heights, and every end of an edge carries
a point of the link.

## Main statements

* `Kontsevich.LinkInvariance.LinkPicture.Presents.edge_or_tip`: the two kinds of points.
* `Kontsevich.LinkInvariance.LinkPicture.Presents.exists_param`,
  `Kontsevich.LinkInvariance.LinkPicture.Presents.exists_tip_param`: the points of the edges and
  of their ends.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace LinkInvariance

namespace LinkPicture.Presents

open Invariance

variable {k : ℕ} {M : LinkPicture k} {L : Link3 k}

/-- The height along a component of a link, as a knot, is that of the link. -/
theorem height_component (L : Link3 k) (i : Fin k) :
    (L.component i).height 0 = L.height i := rfl

/-- The complex coordinate along a component of a link, as a knot, is that of the link. -/
theorem planar_component (L : Link3 k) (i : Fin k) :
    integral.planar (L.component i) 0 = integral.planar L i := rfl

/-- The parameters of the knot presented by a picture repeat with the period. -/
theorem periodic_height (L : Link3 k) (i : Fin k) :
    Function.Periodic (L.height i) (2 * Real.pi) :=
  fun t => congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (L.periodic i t)

/-- The complex coordinate repeats with the period. -/
theorem periodic_planar (L : Link3 k) (i : Fin k) :
    Function.Periodic (integral.planar L i) (2 * Real.pi) :=
  fun t => congrArg (fun p : EuclideanSpace ℝ (Fin 3) => (⟨p 0, p 1⟩ : ℂ)) (L.periodic i t)

/-- A critical parameter is, up to the period, the end of the arc of an edge. -/
theorem exists_succ_of_crit {K : Knot3} {P : Picture} {s : Fin (P.c + 1) → ℝ}
    (hP : P.PresentsBy K s) {x : ℝ} (hx : deriv (K.height 0) x = 0) :
    ∃ (e : Fin P.c) (m : ℤ), x = s e.succ + m * (2 * Real.pi) := by
  obtain ⟨e, m, hm⟩ := (hP.crit x).1 hx
  rcases Nat.eq_zero_or_pos e.val with he | he
  · refine ⟨⟨P.c - 1, Nat.sub_lt e.pos Nat.one_pos⟩, m - 1, ?_⟩
    have h1 : (⟨P.c - 1, Nat.sub_lt e.pos Nat.one_pos⟩ : Fin P.c).succ = Fin.last P.c :=
      Fin.ext (Nat.succ_pred_eq_of_pos e.pos)
    have h2 : e.castSucc = (0 : Fin (P.c + 1)) := Fin.ext he
    rw [h1, hP.last, hm, h2]
    push_cast
    ring
  · refine ⟨⟨e.val - 1, by omega⟩, m, ?_⟩
    have h1 : (⟨e.val - 1, by omega⟩ : Fin P.c).succ = e.castSucc :=
      Fin.ext (Nat.succ_pred_eq_of_pos he)
    rw [h1, hm]

/-- **The points of a presented link.** A point at which the height is not critical moves along
an edge; a critical point is the end of an edge along which the link reaches it. -/
theorem edge_or_tip (hP : M.Presents L) (i : Fin k) (x : ℝ) :
    (∃ e, M.comp e = i ∧ M.Alive e (L.height i x) ∧
        integral.planar L i x = M.pos e (L.height i x) ∧ deriv (L.height i) x ≠ 0 ∧
        (0 < deriv (L.height i) x ↔ M.up e = true) ∧
        deriv (integral.planar L i) x =
          deriv (L.height i) x • deriv (M.pos e) (L.height i x)) ∨
      ∃ e, M.comp e = i ∧ L.height i x = M.tipLevel e ∧ deriv (L.height i) x = 0 ∧
        ∀ᶠ y in 𝓝[<] x,
          M.Alive e (L.height i y) ∧ integral.planar L i y = M.pos e (L.height i y) := by
  obtain ⟨P, φ, hA, hK⟩ := hP
  obtain ⟨s, hs⟩ := Picture.presents_iff.1 (hK i)
  by_cases hx : deriv (L.height i) x = 0
  · right
    obtain ⟨e, m, hm⟩ := exists_succ_of_crit hs hx
    have hlevel : M.tipLevel (φ ⟨i, e⟩) = (P i).tipLevel e := by
      unfold LinkPicture.tipLevel Picture.tipLevel
      rw [hA.up, hA.lo, hA.hi]
    refine ⟨φ ⟨i, e⟩, hA.comp _, ?_, hx, ?_⟩
    · rw [hlevel, hs.tipLevel_eq e, hm, (periodic_height L i).int_mul]
      rfl
    · have hlt : s e.castSucc + m * (2 * Real.pi) < x := by
        have := hs.strictMono (Fin.castSucc_lt_succ (i := e))
        linarith
      filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
      have hy' : y - m * (2 * Real.pi) ∈ Ioo (s e.castSucc) (s e.succ) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hH : L.height i (y - m * (2 * Real.pi)) = L.height i y :=
        (periodic_height L i).sub_int_mul_eq m
      have hQ : integral.planar L i (y - m * (2 * Real.pi)) = integral.planar L i y :=
        (periodic_planar L i).sub_int_mul_eq m
      have hal := hs.alive_height hy'
      have hpos := hs.pos e _ hy'
      rw [height_component, hH] at hal hpos
      rw [planar_component, hQ] at hpos
      exact ⟨⟨(hA.lo ⟨i, e⟩).symm ▸ hal.1, (hA.hi ⟨i, e⟩).symm ▸ hal.2⟩,
        by rw [hA.pos]; exact hpos.symm⟩
  · left
    obtain ⟨e, m, hm⟩ := hs.exists_mem_Ioo_of_deriv_ne_zero hx
    have hHf : (fun y => L.height i (y + m * (2 * Real.pi))) = L.height i :=
      funext fun y => (periodic_height L i).int_mul m y
    have hQf : (fun y => integral.planar L i (y + m * (2 * Real.pi))) = integral.planar L i :=
      funext fun y => (periodic_planar L i).int_mul m y
    have hH : L.height i (x + m * (2 * Real.pi)) = L.height i x := congrFun hHf x
    have hd : deriv (L.height i) (x + m * (2 * Real.pi)) = deriv (L.height i) x := by
      rw [← deriv_comp_add_const, hHf]
    have hal := hs.alive_height hm
    rw [height_component, hH] at hal
    refine ⟨φ ⟨i, e⟩, hA.comp _, ⟨(hA.lo ⟨i, e⟩).symm ▸ hal.1, (hA.hi ⟨i, e⟩).symm ▸ hal.2⟩,
      ?_, hx, ?_, ?_⟩
    · have hpos := hs.pos e _ hm
      rw [height_component, planar_component, hH, congrFun hQf x] at hpos
      rw [hA.pos]
      exact hpos.symm
    · rw [hA.up, ← hd]
      constructor
      · intro h
        cases he : (P i).up e
        · exact absurd (hs.deriv_height_neg he hm) (not_lt.2 h.le)
        · rfl
      · exact fun he => hs.deriv_height_pos he hm
    · have hev : (fun y => integral.planar L i y) =ᶠ[𝓝 x]
          fun y => (P i).pos e (L.height i y) := by
        have hnhds : ∀ᶠ y in 𝓝 x,
            y + m * (2 * Real.pi) ∈ Ioo (s e.castSucc) (s e.succ) :=
          ((continuous_add_const _).tendsto x).eventually (isOpen_Ioo.mem_nhds hm)
        filter_upwards [hnhds] with y hy
        have hpos := hs.pos e _ hy
        rw [height_component, planar_component, congrFun hHf y, congrFun hQf y] at hpos
        exact hpos.symm
      have hdiff : DifferentiableAt ℝ ((P i).pos e) (L.height i x) :=
        ((hs.contDiffOn_pos e).differentiableOn (by simp)).differentiableAt
          (isOpen_Ioo.mem_nhds ⟨hal.1, hal.2⟩)
      have hh : HasDerivAt (L.height i) (deriv (L.height i) x) x :=
        (show DifferentiableAt ℝ (L.height i) x from
          (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
            (L.contDiff i)).differentiable (by simp)) x).hasDerivAt
      rw [hev.deriv_eq, hA.pos]
      exact (hdiff.hasDerivAt.scomp x hh).deriv

/-- Every edge carries a point of the link at each of its heights. -/
theorem exists_param (hP : M.Presents L) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    ∃ x, L.height (M.comp e) x = t ∧ integral.planar L (M.comp e) x = M.pos e t := by
  obtain ⟨P, φ, hA, hK⟩ := hP
  obtain ⟨⟨i, e'⟩, rfl⟩ := φ.surjective e
  obtain ⟨s, hs⟩ := Picture.presents_iff.1 (hK i)
  have ht' : (P i).Alive e' t := ⟨(hA.lo ⟨i, e'⟩) ▸ ht.1, (hA.hi ⟨i, e'⟩) ▸ ht.2⟩
  obtain ⟨x, hx, hxt⟩ := hs.exists_mem_Ioo_height_eq ht'
  refine ⟨x, ?_, ?_⟩
  · rw [hA.comp]
    exact hxt
  · have hpos := hs.pos e' x hx
    rw [hxt] at hpos
    rw [hA.comp, hA.pos]
    exact hpos.symm

/-- The end of every edge carries a critical point of the link. -/
theorem exists_tip_param (hP : M.Presents L) (e : Fin M.c) :
    ∃ x, L.height (M.comp e) x = M.tipLevel e ∧ deriv (L.height (M.comp e)) x = 0 ∧
      ∀ᶠ y in 𝓝[<] x,
        M.Alive e (L.height (M.comp e) y) ∧
          integral.planar L (M.comp e) y = M.pos e (L.height (M.comp e) y) := by
  obtain ⟨P, φ, hA, hK⟩ := hP
  obtain ⟨⟨i, e'⟩, rfl⟩ := φ.surjective e
  obtain ⟨s, hs⟩ := Picture.presents_iff.1 (hK i)
  have hlevel : M.tipLevel (φ ⟨i, e'⟩) = (P i).tipLevel e' := by
    unfold LinkPicture.tipLevel Picture.tipLevel
    rw [hA.up, hA.lo, hA.hi]
  refine ⟨s e'.succ, ?_, ?_, ?_⟩
  · rw [hA.comp, hlevel, hs.tipLevel_eq e']
    rfl
  · rw [hA.comp]
    rcases eq_or_ne e'.succ (Fin.last (P i).c) with h | h
    · rw [h, hs.last]
      exact (hs.crit _).2 ⟨⟨0, e'.pos⟩, 1, by push_cast; rw [one_mul]; rfl⟩
    · obtain ⟨d, hd⟩ : ∃ d : Fin (P i).c, d.castSucc = e'.succ :=
        ⟨e'.succ.castPred h, Fin.castSucc_castPred _ h⟩
      rw [← hd]
      exact hs.deriv_height_castSucc d
  · rw [hA.comp]
    filter_upwards [Ioo_mem_nhdsLT (hs.strictMono (Fin.castSucc_lt_succ (i := e')))] with y hy
    have hal := hs.alive_height hy
    refine ⟨⟨(hA.lo ⟨i, e'⟩).symm ▸ hal.1, (hA.hi ⟨i, e'⟩).symm ▸ hal.2⟩, ?_⟩
    rw [hA.pos]
    exact (hs.pos e' y hy).symm

end LinkPicture.Presents

end LinkInvariance

end Kontsevich

end
