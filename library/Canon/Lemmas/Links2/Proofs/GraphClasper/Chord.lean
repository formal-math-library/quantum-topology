/-
The claspers with one edge of the proofs and the official flat ones.
-/
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Links2.Proofs.GraphClasper.FlatComparison
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Chord
import Canon.Published2.GraphClasper.Standard

/-!
# Graph claspers with one edge

The proofs use a graph clasper of the space with one edge along the first coordinate axis and a leaf
or a disk-leaf at each end (`Canon.ClasperModels.chord`), in particular the one with two disk-leaves
(`Canon.ClasperModels.basicClasper`).  It is the official flat clasper
`Published2.GraphClasper.chord` up to an orientation-preserving diffeomorphism of the space.

## Main results

* `Published2.Links.GraphClasper.exists_isCarriedLink_chord`: the diffeomorphism carries the framed
  link of the one onto that of the other.
* `Published2.Links.GraphClasper.exists_isCarriedLink_basicClasper`: two disk-leaves. -/

open Clasper Set Function Published2.GraphClasper
open Canon.ClasperCharts (Space3)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.GraphClasper

/-- The part of the plane over which the charts of a disc with one edge and the disc at its other
end lie. -/
def armRegion : Set ℂ := {z | -3 / 2 < z.re ∧ z.re < 69 / 10 ∧ |z.im| < 43 / 20}

/-- The region of an edge with its ends is convex. -/
theorem convex_armRegion : Convex ℝ armRegion := by
  have h : armRegion = ({z | -3 / 2 < z.re} ∩ {z | z.re < 69 / 10}) ∩
      ({z | -(43 / 20) < z.im} ∩ {z | z.im < 43 / 20}) := by
    ext z
    simp [armRegion, abs_lt, and_assoc]
  rw [h]
  exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

/-- The centre lies in the region of an edge. -/
theorem zero_mem_armRegion : (0 : ℂ) ∈ armRegion := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- The region of an edge with its ends is open. -/
theorem isOpen_armRegion : IsOpen armRegion :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))

/-- The shadows of the two standard solid tori at an edge. -/
def armShadow : Set ℂ := Metric.closedBall 1 (41 / 20) ∪ Metric.closedBall (21 / 5) (41 / 20)

/-- The shadows of the solid tori are compact. -/
theorem isCompact_armShadow : IsCompact armShadow :=
  (isCompact_closedBall _ _).union (isCompact_closedBall _ _)

/-- The shadows of the solid tori lie in the region of the edge. -/
theorem armShadow_subset : armShadow ⊆ armRegion := by
  rintro z (hz | hz)
  all_goals
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
    have h2 := (Complex.abs_im_le_norm _).trans hz
    norm_num at h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A standard solid torus lies over its shadow, in heights at most `3 / 10`. -/
theorem stdTube_mem (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    stdTube (t, w) ∈ Icc (-(3 / 10) : ℝ) (3 / 10) ×ˢ Metric.closedBall (1 : ℂ) (41 / 20) := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have h3 := abs_le.1 (Real.abs_sin_le_one (3 * t))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show -(3 / 10) ≤ -(Real.sin (3 * t) / 4) - w.im / 20
    linarith
  · show -(Real.sin (3 * t) / 4) - w.im / 20 ≤ 3 / 10
    linarith
  · rw [Metric.mem_closedBall, dist_eq_norm]
    show ‖1 + ((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ 41 / 20
    rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith

/-- The slab of heights less than `1` over the region of an edge is covered by the charts at the two
ends of the edge. -/
theorem mem_or_stdFlip_mem {p : ℝ × ℂ} (hp : |p.1| < 1) (hp' : p.2 ∈ armRegion) :
    p ∈ diskLeafDomain ∨ stdFlip false p ∈ diskLeafDomain := by
  obtain ⟨h1, h2, h3⟩ := hp'
  have h4 : p.2.im ^ 2 < (43 / 20) ^ 2 := sq_lt_sq' (abs_lt.1 h3).1 (abs_lt.1 h3).2
  have hn : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 < 9 → ‖z‖ < 3 := fun z hz => by
    rw [← abs_norm, ← abs_of_pos (show (0 : ℝ) < 3 by norm_num), ← sq_lt_sq, Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith
  rcases lt_or_ge p.2.re (3 / 2) with h5 | h5
  · exact Or.inl (Or.inl ⟨hp, hn _ (by nlinarith)⟩)
  rcases lt_or_ge p.2.re (7 / 2) with h6 | h6
  · exact Or.inl (Or.inr ⟨hp, by linarith, h6, by linarith⟩)
  · refine Or.inr (Or.inl ⟨hp, hn _ ?_⟩)
    have h7 : (stdFlip false p).2.re = 26 / 5 - p.2.re := by simp [stdFlip]
    have h8 : (stdFlip false p).2.im = -p.2.im := by simp [stdFlip]
    rw [h7, h8]
    nlinarith

variable {l d : ℕ}

/-- The kinds of the ends at which `e` puts `l` leaves and `d` disk-leaves. -/
def endKind {ι : Type*} (e : Fin l ⊕ Fin d ≃ ι) (v : ι) : Canon.Clasper.Constituent :=
  Sum.elim (fun _ => .leaf) (fun _ => .diskLeaf) (e.symm v)

/-- There is no node among the ends. -/
theorem endKind_ne_node {ι : Type*} (e : Fin l ⊕ Fin d ≃ ι) (v : ι) : endKind e v ≠ .node := by
  unfold endKind
  rcases e.symm v with i | i <;> simp

/-- The two ends of the edge as places for two disk-leaves. -/
def twoDiscs : Fin 0 ⊕ Fin 2 ≃ Bool := (Equiv.emptySum _ _).trans finTwoEquiv

/-- The two disk-leaves of the clasper of the proofs, numbered kind by kind. -/
def chordNumbering : Fin 0 ⊕ Fin 2 ⊕ Fin 0 ≃ Fin 2 :=
  (Equiv.emptySum _ _).trans (Equiv.sumEmpty _ _)

/-- The clasper of the proofs with one edge and two disk-leaves. -/
def chordDiscs : Canon.GraphClasper
    (Manifold.Orientation.ofOther (Canon.standardOrientation 3)).toOther :=
  Canon.ClasperModels.basicClasper

/-- The numbering respects the kinds. -/
theorem kind_chordNumbering (c : Fin 0 ⊕ Fin 2 ⊕ Fin 0) :
    chordDiscs.kind (chordNumbering c) = kindOf c := by
  rcases c with i | i | v
  · exact i.elim0
  · rfl
  · exact v.elim0

/-- The incidences of the clasper of the proofs are those of the flat one. -/
theorem starEnds_chordDiscs : StarModel.starEnds chordDiscs chordNumbering kind_chordNumbering =
    chordEnds twoDiscs := by
  refine Equiv.ext fun x => ?_
  rcases x with i | i | ⟨v, k⟩
  · exact i.elim0
  · fin_cases i <;> rfl
  · exact v.elim0

/-- The tubes of the flat edge lie over their shadows. -/
theorem chordChart_stdTube_mem (x : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    chordChart twoDiscs (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) ∈
      Icc (-(3 / 10) : ℝ) (3 / 10) ×ˢ armShadow := by
  obtain ⟨h1, h2⟩ := stdTube_mem t hw
  rcases x with i | i | ⟨v, k⟩
  · exact i.elim0
  · show bandEnd (twoDiscs (.inr i)) (slotRot 0 (stdTube (t, w))) ∈ _
    rw [slotRot_zero]
    cases twoDiscs (.inr i)
    · exact ⟨h1, Or.inl h2⟩
    · refine ⟨h1, Or.inr ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at h2 ⊢
      show ‖26 / 5 - (stdTube (t, w)).2 - 21 / 5‖ ≤ _
      rwa [show 26 / 5 - (stdTube (t, w)).2 - 21 / 5 = -((stdTube (t, w)).2 - 1) by ring, norm_neg]
  · exact v.elim0

/-- The charts of the flat edge cover the slab over its region. -/
theorem armRegion_subset :
    Ioo (-1 : ℝ) 1 ×ˢ armRegion ⊆ ⋃ c, chordChart twoDiscs c '' chartDomain c := by
  rintro p ⟨hh, hz⟩
  rcases mem_or_stdFlip_mem (abs_lt.2 hh) hz with h1 | h1
  · exact mem_iUnion.2 ⟨.inr (.inl 0), p, h1, rfl⟩
  · exact mem_iUnion.2 ⟨.inr (.inl 1), _, h1, stdFlip_stdFlip false p⟩

/-- The clasper with two disk-leaves and the flat one. -/
theorem exists_isCarriedLink_chordDiscs :
    ∃ D : Space3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space3,
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) D ∧
      ∀ τ : Fin 1 × Bool → Circle × ℂ → Space3,
        Canon.IsFramedLinkTubes (Canon.standardOrientation 3) τ →
        (∀ x t w, ‖w‖ ≤ 1 → τ (chordEnds twoDiscs x) (Circle.exp t, w) =
          modelToEuclidean (chordChart twoDiscs (endConstituent x)
            (slotRot (endSlot x) (stdTube (t, w))))) →
        chordDiscs.IsCarriedLink D (Equiv.refl _) τ := by
  have h₀ := isAtlas_chord twoDiscs (γ := ∅) (by simp) (fun i => ⟨∅, by simp⟩)
  rw [← starEnds_chordDiscs] at h₀ ⊢
  have hS : turnTwist (StarModel.starEnds chordDiscs chordNumbering kind_chordNumbering)
      (fun _ => false) (Sum.elim Fin.elim0 (Sum.elim
        (fun v => if v = 0 then false else ModelBridge.backModel.edgeTwist chordDiscs (0 : Fin 1))
          Fin.elim0)) = ModelBridge.backModel.edgeTwist chordDiscs := by
    rw [starEnds_chordDiscs]
    funext k
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (Bool.false_xor _).trans (Bool.false_xor _)
  exact exists_isCarriedLink_of_isAtlas ofOther_standardOrientation chordDiscs chordNumbering
    kind_chordNumbering h₀ (fun v => v.elim0) hS isOpen_armRegion
    (convex_armRegion.starConvex zero_mem_armRegion) zero_mem_armRegion armRegion_subset
    isCompact_armShadow armShadow_subset (by norm_num) (by norm_num)
    fun x t w hw => chordChart_stdTube_mem x t hw

/-- The link of a clasper of the proofs with one edge does not depend on the kinds of its ends. -/
theorem halfEdgeImage_chord {k : Fin 2 → Canon.Clasper.Constituent} (hk : ∀ v, k v ≠ .node)
    (i : Fin 1 × Bool) (S : Set Space3) :
    (Canon.ClasperModels.chord k hk).halfEdgeImage i S = chordDiscs.halfEdgeImage i S := by
  have h : ∀ (k : Fin 2 → Canon.Clasper.Constituent) (hk : ∀ v, k v ≠ .node),
      (Canon.ClasperModels.chord k hk).halfEdgeImage i S =
        Canon.ClasperCharts.endChart (cond i.2 1 0) '' S ∪
          id '' (Canon.Clasper.edgeTurn i.2 '' S) := by
    intro k hk
    have h1 : (k (cond i.2 1 0)).turn
        ⟨0, by simp [Canon.ClasperModels.numEnds_eq_one (hk _)]⟩ '' S = S :=
      (image_congr fun p _ => Canon.ClasperModels.turn_eq_self (hk _) _ p).trans (image_id' S)
    exact congrArg (fun T => Canon.ClasperCharts.endChart (cond i.2 1 0) '' T ∪
      id '' (Canon.Clasper.edgeTurn i.2 '' S)) h1
  exact (h k hk).trans (h _ _).symm

/-- **Graph claspers with one edge.**  Let `e` say at which end of an edge each of `l` leaves and
`d` disk-leaves sits, so that the constituents at the two ends are of the kinds `k 0` and `k 1`.
Some orientation-preserving diffeomorphism of the space carries the framed link of the official flat
clasper with this edge onto that of the clasper of the proofs. -/
theorem exists_isCarriedLink_chord (e : Fin l ⊕ Fin d ≃ Bool)
    {k : Fin 2 → Canon.Clasper.Constituent} (hk : ∀ v, k v = endKind e (finTwoEquiv v)) :
    ∃ (U : Set Space3) (τ : Fin 1 × Bool → Circle × ℂ → Space3) (D : Space3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space3),
      (inSpace (chord e ∅ (by simp) (fun _ => ⟨∅, by simp⟩))).IsSurgeryTube U
        (fun i => Canon.solidTorusCover (τ i)) ∧
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) D ∧
      (Canon.ClasperModels.chord k fun v => hk v ▸ endKind_ne_node e _).IsCarriedLink D
        (Equiv.refl _) τ := by
  obtain ⟨U, τ, hU, hl, hτ⟩ := exists_isSurgeryTube_inSpace
    (G := chord e ∅ (by simp) (fun _ => ⟨∅, by simp⟩))
    (isAtlas_chord e (by simp) (fun _ => ⟨∅, by simp⟩))
  obtain ⟨D, hD, hDeq⟩ := exists_isCarriedLink_chordDiscs
  have h := hDeq τ hl fun x t w hw => by
    rcases x with i | i | ⟨v, k⟩
    · exact i.elim0
    · show τ ((0 : Fin 1), finTwoEquiv i) _ = modelToEuclidean (bandEnd (finTwoEquiv i) _)
      obtain ⟨j | j, hj⟩ := e.surjective (finTwoEquiv i)
      · rw [← hj]
        exact hτ (.inl j) t w hw
      · rw [← hj]
        exact hτ (.inr (.inl j)) t w hw
    · exact v.elim0
  exact ⟨U, τ, D, hU, hD, hl, fun i => (h.core i).trans (halfEdgeImage_chord _ i _).symm,
    fun i z => (h.plane i z).mono fun t ht => (halfEdgeImage_chord _ i _).symm.subset ht⟩

/-- **The basic clasper with two disk-leaves.**  Some orientation-preserving diffeomorphism of the
space carries the framed link of the official flat clasper with one edge and two disk-leaves onto
that of the clasper `Canon.ClasperModels.basicClasper` of the proofs. -/
theorem exists_isCarriedLink_basicClasper :
    ∃ (U : Set Space3) (τ : Fin 1 × Bool → Circle × ℂ → Space3) (D : Space3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space3),
      (inSpace (chord twoDiscs ∅ (by simp) (fun _ => ⟨∅, by simp⟩))).IsSurgeryTube U
        (fun i => Canon.solidTorusCover (τ i)) ∧
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) D ∧
      Canon.ClasperModels.basicClasper.IsCarriedLink D (Equiv.refl _) τ :=
  exists_isCarriedLink_chord twoDiscs fun v => by fin_cases v <;> rfl

end Published2.Links.GraphClasper
