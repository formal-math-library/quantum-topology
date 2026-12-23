/-
Lemmas only: the smoothed sign on the boundary of a set of cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignShare
import Canon.Lemmas.FloerLinks.Detection.Lattice.SectorPotential
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideSlope
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutEdges

/-!
# The smoothed sign of an interface

Each boundary square has a weight: on its normal axis the product of the shares of the two sides,
on the others that of its cell.  The smoothed sign adds these weights with the signs of the
squares.  The squares with a weight at a point are those seen there from both sides, so the
smoothed sign is plus or minus the total weight exactly where the point sees squares of one sign
only.

## Main definitions

* `FloerLinks.Lattice.squareWeight`, `FloerLinks.Lattice.smoothedSign`

## Main results

* `FloerLinks.Lattice.IsTwoSided.isPureAt_signedLayout_iff`
* `FloerLinks.Lattice.IsTwoSided.smoothedSign_pos_of_isPureAt`
* `FloerLinks.Lattice.IsTwoSided.balanceSlope_signedLayout`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Finset
open FloerLinks.Detection (outerFaces mem_outerFaces)
open scoped ContDiff

namespace FloerLinks.Lattice

/-- The weight of a square: the weight of its upper cube times the share of the lower side. -/
def squareWeight (s : Square) (p : ℝ × ℝ × ℝ) : ℝ :=
  cubeWeight (s.cubeOn true) p *
    cellWeight (normalCoord s.plane (s.cubeOn false)) (pointCoord s.plane p)

/-- The signs of the boundary squares of a set of cubes of mesh `1 / n`, smoothed. -/
def smoothedSign (n : ℕ) (Q : Finset Vertex) (σ : Square → Bool) (y : Space) : ℝ :=
  ∑ s ∈ outerFaces Q, sideSgn (σ s) * squareWeight s (latticeCoords n y)

variable {n : ℕ} {Q : Finset Vertex} {σ : Square → Bool} {v : Vertex} {p : ℝ × ℝ × ℝ}
  {o : Octant} {q : Plane} {y : Space}

/-- The smoothed sign is smooth. -/
theorem contDiff_smoothedSign : ContDiff ℝ ∞ (smoothedSign n Q σ) := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq n
  unfold smoothedSign
  rw [← hT]
  exact ContDiff.sum fun s _ => contDiff_const.mul <|
    (((contDiff_cubeWeight _).mul (((contDiff_step.comp (contDiff_id.sub contDiff_const)).sub
      (contDiff_step.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))).comp
        (contDiff_pointCoord _))).comp T.contDiff)

/-- Weights of squares are not negative. -/
theorem squareWeight_nonneg (s : Square) (p : ℝ × ℝ × ℝ) : 0 ≤ squareWeight s p :=
  mul_nonneg (cubeWeight_nonneg _ _) (cellWeight_nonneg _ _)

/-- **Near a vertex** the weight of a square is that of the face of an octant. -/
theorem squareWeight_octantFace (hp : IsNear v p) (o : Octant) (q : Plane) :
    squareWeight (octantFace v o q) p = faceWeight v o q p := by
  have key : ∀ a : Octant, a.side q = true →
      squareWeight (octantFace v a q) p = faceWeight v a q p := fun a h => by
    have e₁ := cubeOn_octantFace v a q
    have e₂ := cubeOn_octantFace_not v a q
    rw [h] at e₁ e₂
    rw [squareWeight, e₁, plane_octantFace, cubeWeight_octantCube hp,
      show (octantFace v a q).cubeOn false = octantCube v (a.flip q) from e₂,
      normalCoord_octantCube, Octant.side_flip_self, cellWeight_eq_sideWeight (hp q), faceWeight, h]
  cases h : o.side q
  · have hcross : crossWeight v q (o.flip q) p = crossWeight v q o p :=
      prod_congr rfl fun r hr => by rw [Octant.side_flip_of_ne _ (ne_of_mem_erase hr)]
    have hsplit : ∀ a : Octant, octantWeight v a p =
        sideWeight (a.side q) (pointCoord q p - normalCoord q v) * crossWeight v q a p := fun a =>
      (mul_prod_erase planes (fun r => sideWeight (a.side r)
        (pointCoord r p - normalCoord r v)) (mem_planes q)).symm
    rw [← octantFace_flip, key _ (by simp [h]), faceWeight, faceWeight, hsplit, hsplit o, hcross,
      Octant.side_flip_self, h, Bool.not_false, Bool.not_true]
    ring
  · exact key o h

/-- Near a vertex only the squares there have a weight. -/
theorem exists_octantFace_of_squareWeight_ne_zero (hp : IsNear v p) {s : Square}
    (h : squareWeight s p ≠ 0) : ∃ o, o.side s.plane = true ∧ s = octantFace v o s.plane := by
  obtain ⟨h₁, h₂⟩ := ne_zero_and_ne_zero_of_mul h
  obtain ⟨o, ho⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hp h₁
  have e : normalCoord s.plane (s.cubeOn false) = normalCoord s.plane (s.cubeOn true) - 1 := by
    obtain ⟨_, pl⟩ := s
    cases pl <;> simp [Square.cubeOn, normalCoord, Plane.normal]
  have hup : o.side s.plane = true := by
    rw [e, ho, normalCoord_octantCube] at h₂
    cases hs : o.side s.plane
    · rw [hs] at h₂
      rcases (cellWeight_eq_zero_or (hp s.plane)).resolve_left h₂ with h' | h' <;>
        simp only [Bool.false_eq_true, if_false] at h' <;> omega
    · rfl
  refine ⟨o, hup, ?_⟩
  obtain ⟨⟨x, y, z⟩, pl⟩ := s
  obtain ⟨a, b, c⟩ := o
  cases pl <;> cases a <;> cases b <;> cases c <;> simp [Octant.side] at hup <;>
    simp [octantFace, octantCube, Square.cubeOn] at ho ⊢ <;> omega

open Classical in
/-- **Near a vertex** the smoothed sign is the sum over the squares there. -/
theorem smoothedSign_eq_sum (hv : IsNear v (latticeCoords n y)) :
    smoothedSign n Q σ y = ∑ q ∈ planes, ∑ o : Octant,
      if o.side q = true ∧ IsExposed (↑(outerFaces Q) : Set Square) v o q then
        sideSgn (σ (octantFace v o q)) * squareWeight (octantFace v o q) (latticeCoords n y)
      else 0 := by
  rw [← sum_product' planes Finset.univ, ← sum_filter, smoothedSign,
    ← sum_subset (s₁ := ((planes ×ˢ Finset.univ).filter fun x : Plane × Octant =>
      x.2.side x.1 = true ∧ IsExposed (↑(outerFaces Q) : Set Square) v x.2 x.1).image
        fun x => octantFace v x.2 x.1) ?_ ?_, sum_image ?_]
  · rintro ⟨q, o⟩ ho ⟨q', o'⟩ ho' e
    simp only [coe_filter, mem_product, mem_ofPred_eq, mem_planes, true_and] at ho ho'
    simp only at e
    obtain rfl : q = q' := by rw [← plane_octantFace v o q, e, plane_octantFace]
    have e' := congrArg (fun s : Square => s.cubeOn true) e
    have c₁ := cubeOn_octantFace v o q
    have c₂ := cubeOn_octantFace v o' q
    rw [ho.2.1] at c₁
    rw [ho'.2.1] at c₂
    rw [c₁, c₂] at e'
    rw [octantCube_injective v e']
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
    exact (mem_filter.1 hx).2.2
  · intro s hs hn
    by_contra h0
    obtain ⟨o, ho, e⟩ :=
      exists_octantFace_of_squareWeight_ne_zero hv (right_ne_zero_of_mul h0)
    exact hn (mem_image.2 ⟨(s.plane, o), mem_filter.2 ⟨mem_product.2 ⟨mem_planes _, mem_univ _⟩,
      ho, show octantFace v o s.plane ∈ outerFaces Q from e ▸ hs⟩, e.symm⟩)

/-- **A square has a weight exactly when it is seen from both sides.** -/
theorem squareWeight_pos_iff (hp : IsNear v p) :
    0 < squareWeight (octantFace v o q) p ↔
      0 < octantWeight v o p ∧ 0 < octantWeight v (o.flip q) p := by
  rw [← faceWeight_ne_zero_iff, ← squareWeight_octantFace hp,
    (squareWeight_nonneg _ _).lt_iff_ne']

/-- The smoothed sign is at most the total weight in size. -/
theorem abs_smoothedSign_le (y : Space) :
    |smoothedSign n Q σ y| ≤ smoothedSign n Q (fun _ => true) y := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg (squareWeight_nonneg _ _)]
  cases σ s <;> simp [sideSgn]

/-- **The smoothed sign is the total weight with a sign exactly when that sign is the only one
with a weight.** -/
theorem smoothedSign_eq_iff (b : Bool) :
    smoothedSign n Q σ y = sideSgn b * smoothedSign n Q (fun _ => true) y ↔
      ∀ s ∈ outerFaces Q, 0 < squareWeight s (latticeCoords n y) → σ s = b := by
  have key : ∀ s, (0 ≤ squareWeight s (latticeCoords n y) *
      (1 - sideSgn b * sideSgn (σ s))) := fun s =>
    mul_nonneg (squareWeight_nonneg _ _) (by cases b <;> cases σ s <;> simp [sideSgn])
  have e : smoothedSign n Q (fun _ => true) y - sideSgn b * smoothedSign n Q σ y =
      ∑ s ∈ outerFaces Q, squareWeight s (latticeCoords n y) * (1 - sideSgn b * sideSgn (σ s)) := by
    rw [smoothedSign, smoothedSign, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by cases σ s <;> cases b <;> simp [sideSgn] <;> ring
  have hb : sideSgn b * sideSgn b = 1 := by cases b <;> simp [sideSgn]
  rw [show smoothedSign n Q σ y = sideSgn b * smoothedSign n Q (fun _ => true) y ↔
      smoothedSign n Q (fun _ => true) y - sideSgn b * smoothedSign n Q σ y = 0 from
    ⟨fun h => by rw [h, ← mul_assoc, hb]; ring, fun h => by
      rw [sub_eq_zero.1 h, ← mul_assoc, hb, one_mul]⟩, e,
    sum_eq_zero_iff_of_nonneg fun s _ => key s]
  refine forall₂_congr fun s _ => ?_
  rw [mul_eq_zero]
  refine ⟨fun h hs => ?_, fun h => ?_⟩
  · have := h.resolve_left hs.ne'
    revert this
    cases b <;> cases σ s <;> norm_num [sideSgn]
  · rcases (squareWeight_nonneg s (latticeCoords n y)).eq_or_lt with h0 | h0
    · exact .inl h0.symm
    · rw [h h0, hb]
      exact .inr (sub_self 1)

/-- A point with value below an eighth is in no cube of the set. -/
theorem cubeOf_notMem_of_sideValue_lt (h : sideValue n 1 Q y < 1 / 8) : cubeOf n y ∉ Q :=
  fun hm => h.not_ge <| (eighth_le_cubeWeight (shrinkPoint_mem_closedCube one_pos
    (mem_closedCube_cubeOf (N := n) y))).trans
      (single_le_sum (f := fun c => cubeWeight c (shrinkPoint 1 (latticeCoords n y)))
        (fun _ _ => cubeWeight_nonneg _ _) hm)

/-- At full overlap magnifying does nothing. -/
theorem magnified_one (n : ℕ) (v : Vertex) (y : Space) :
    magnified n 1 v y = latticeCoords n y := by
  simp [magnified, latticeCoords]

namespace IsTwoSided

variable (hQ : IsTwoSided Q)

include hQ

/-- **Between zero and one some square has a weight.** -/
theorem smoothedSign_true_pos (h₀ : 0 < sideValue n 1 Q y) (h₁ : sideValue n 1 Q y < 1) :
    0 < smoothedSign n Q (fun _ => true) y := by
  have hv : IsNear (vertexNear n y) (latticeCoords n y) := isNear_nearestVertex _
  obtain ⟨o, ho⟩ : ∃ o, octantCube (vertexNear n y) o ∈ Q := by
    by_contra! hnone
    exact h₀.ne' (sideValue_eq_zero one_pos le_rfl hnone)
  have hval := hQ.sectorValue_eq (N := n) one_pos le_rfl hv o
  rw [if_pos ho, sectorValue, magnified_one] at hval
  obtain ⟨a, q, -, he, ha, ha'⟩ := exists_weighted_exit (sheets := (↑(outerFaces Q) : Set Square))
    (v := vertexNear n y) (o := o) (p := latticeCoords n y) (hval ▸ h₀) (hval ▸ h₁)
  refine sum_pos' (fun s _ => mul_nonneg (by simp [sideSgn]) (squareWeight_nonneg _ _))
    ⟨_, Finset.mem_coe.1 (he : octantFace _ a q ∈ (↑(outerFaces Q) : Set Square)), ?_⟩
  exact mul_pos (by simp [sideSgn]) ((squareWeight_pos_iff hv).2 ⟨ha, ha'⟩)

/-- **Pure points** are where the smoothed sign is the total weight, with the sign seen from the
side of the point. -/
theorem isPureAt_signedLayout_iff {b : Bool} :
    IsPureAt n 1 (signedLayout Q σ) y b ↔ smoothedSign n Q σ y =
      sideSgn (b == decide (cubeOf n y ∈ Q)) * smoothedSign n Q (fun _ => true) y := by
  rw [smoothedSign_eq_iff]
  have hv : IsNear (vertexNear n y) (latticeCoords n y) := isNear_nearestVertex _
  simp only [IsPureAt, sheets_signedLayout, magnified_one]
  constructor
  · intro h s hs hw
    obtain ⟨a, ha, e⟩ := exists_octantFace_of_squareWeight_ne_zero hv hw.ne'
    rw [e, squareWeight_pos_iff hv] at hw
    have he : IsExposed (↑(outerFaces Q) : Set Square) (vertexNear n y) a s.plane := by
      rw [IsExposed, ← e]; exact hs
    obtain ⟨c, hc, hce, hcf, hcw, hcw'⟩ : ∃ c : Octant,
        SameSector (↑(outerFaces Q) : Set Square) (vertexNear n y) (octantOf n y) c ∧
        IsExposed (↑(outerFaces Q) : Set Square) (vertexNear n y) c s.plane ∧
        octantFace (vertexNear n y) c s.plane = s ∧
        0 < octantWeight (vertexNear n y) c (latticeCoords n y) ∧
        0 < octantWeight (vertexNear n y) (c.flip s.plane) (latticeCoords n y) := by
      have hm := mem_iff_of_isExposed he
      by_cases hin : (octantCube (vertexNear n y) (octantOf n y) ∈ Q ↔
          octantCube (vertexNear n y) a ∈ Q)
      · exact ⟨a, (hQ.sameSector _ _ _).2 hin, he, e.symm, hw.1, hw.2⟩
      · refine ⟨a.flip s.plane, (hQ.sameSector _ _ _).2 (by tauto), isExposed_flip_iff.2 he,
          by rw [octantFace_flip, ← e], hw.2, by rw [Octant.flip_flip]; exact hw.1⟩
    have hb := h c s.plane hc hce hcw hcw'
    rw [← sheets_signedLayout (σ := σ), isNegFace_signedLayout_iff hce, hcf,
      ← (hQ.sameSector _ _ _).1 hc] at hb
    change (σ s = true ↔ cubeOf n y ∈ Q) ↔ b = true at hb
    revert hb
    by_cases hm : cubeOf n y ∈ Q <;> cases σ s <;> cases b <;> simp [hm]
  · intro h a q hs he hw hw'
    have hsq : σ (octantFace (vertexNear n y) a q) = (b == decide (cubeOf n y ∈ Q)) := by
      exact h _ he ((squareWeight_pos_iff hv).2 ⟨hw, hw'⟩)
    rw [← sheets_signedLayout (σ := σ), isNegFace_signedLayout_iff he, hsq,
      ← (hQ.sameSector _ _ _).1 hs]
    change ((b == decide (cubeOf n y ∈ Q)) = true ↔ cubeOf n y ∈ Q) ↔ b = true
    by_cases hm : cubeOf n y ∈ Q <;> cases b <;> simp [hm]

/-- **At a pure point the smoothed sign has the sign of the squares.** -/
theorem smoothedSign_pos_of_isPureAt (h₀ : 0 < sideValue n 1 Q y) (h₁ : sideValue n 1 Q y < 1)
    {b : Bool} (h : IsPureAt n 1 (signedLayout Q σ) y b) :
    0 < sideSgn (b == decide (cubeOf n y ∈ Q)) * smoothedSign n Q σ y := by
  rw [hQ.isPureAt_signedLayout_iff.1 h, ← mul_assoc]
  refine mul_pos ?_ (hQ.smoothedSign_true_pos h₀ h₁)
  cases (b == decide (cubeOf n y ∈ Q)) <;> norm_num [sideSgn]

/-- **On the outer level** next to negative faces only the smoothed sign is negative, next to
positive ones only positive. -/
theorem smoothedSign_signs_of_lt (h₀ : 0 < sideValue n 1 Q y) (h₁ : sideValue n 1 Q y < 1 / 8) :
    (IsPureAt n 1 (signedLayout Q σ) y true → smoothedSign n Q σ y < 0) ∧
      (IsPureAt n 1 (signedLayout Q σ) y false → 0 < smoothedSign n Q σ y) := by
  have hm := cubeOf_notMem_of_sideValue_lt h₁
  constructor <;> intro h <;>
    simpa [hm, sideSgn] using hQ.smoothedSign_pos_of_isPureAt h₀ (by linarith) h

open Classical in
/-- **The smoothed sign is the sign share** of the sector outside, and minus it of the one
inside. -/
theorem signShare_signedLayout (hv : IsNear v (latticeCoords n y)) (o : Octant) :
    signShare (signedLayout Q σ).sheets (signedLayout Q σ).neg v o (latticeCoords n y) =
      sideSgn (!decide (octantCube v o ∈ Q)) * smoothedSign n Q σ y := by
  set E : Octant → Plane → Prop := fun a q => IsExposed (↑(outerFaces Q) : Set Square) v a q
  set F : Octant → Plane → ℝ := fun a q => if E a q then
    sideSgn (σ (octantFace v a q)) * squareWeight (octantFace v a q) (latticeCoords n y) else 0
  have hF : ∀ a q, F (a.flip q) q = F a q := fun a q => by
    simp only [F, E, isExposed_flip_iff, octantFace_flip]
  have hsplit : ∀ q (C : Octant → Prop), (∀ a, E a q → (C (a.flip q) ↔ ¬C a)) →
      ∑ a, (if C a then F a q else 0) = ∑ a : Octant, (if a.side q = true then F a q else 0) := by
    intro q C hC
    have hsum : ∀ (C' : Octant → Prop) [DecidablePred C'], (∀ a, E a q → (C' (a.flip q) ↔ ¬C' a)) →
        2 * ∑ a, (if C' a then F a q else 0) = ∑ a, F a q := fun C' _ hC' => by
      let e : Octant ≃ Octant :=
        ⟨(·.flip q), (·.flip q), fun a => a.flip_flip q, fun a => a.flip_flip q⟩
      rw [two_mul]
      conv_lhs => arg 2; rw [← e.sum_comp]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      show (if C' a then F a q else 0) + (if C' (a.flip q) then F (a.flip q) q else 0) = F a q
      rw [hF]
      by_cases he : E a q
      · by_cases hc : C' a <;> simp [hc, hC' a he]
      · simp [F, he]
    linarith [hsum C hC, hsum (fun a => a.side q = true) fun a _ => by simp]
  rw [signShare, sectorFaces, sum_filter, sum_product, sector, sum_filter, smoothedSign_eq_sum hv,
    mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := planes)]
  have hterm : ∀ a q, SameSector (↑(outerFaces Q) : Set Square) v o a → E a q →
      faceUnit (↑(outerFaces Q)) (signedLayout Q σ).neg v a q =
        sideSgn (!decide (octantCube v o ∈ Q)) * sideSgn (σ (octantFace v a q)) := by
    intro a q ha he
    have e := isNegFace_signedLayout_iff (σ := σ) he
    rw [sheets_signedLayout, ← (hQ.sameSector v o a).1 ha] at e
    simp only [faceUnit, e]
    by_cases hm : octantCube v o ∈ Q <;> cases σ (octantFace v a q) <;> simp [hm, sideSgn]
  calc _ = ∑ a, ∑ q ∈ planes, sideSgn (!decide (octantCube v o ∈ Q)) *
        (if SameSector (↑(outerFaces Q) : Set Square) v o a then F a q else 0) := by
        refine sum_congr rfl fun a _ => ?_
        rw [sheets_signedLayout]
        split_ifs with ha
        · refine sum_congr rfl fun q _ => ?_
          by_cases he : E a q
          · rw [if_pos (show IsExposed _ v a q from he),
              hterm a q ha he]
            simp only [F, if_pos he, squareWeight_octantFace hv]
            ring
          · rw [if_neg (show ¬IsExposed _ v a q from he)]
            simp [F, he]
        · simp
    _ = ∑ a, ∑ q ∈ planes, sideSgn (!decide (octantCube v o ∈ Q)) *
        (if a.side q = true then F a q else 0) := by
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [← mul_sum, ← mul_sum, hsplit q _ fun a he => ?_]
        rw [hQ.sameSector, hQ.sameSector, mem_iff_of_isExposed he]
        tauto
    _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun q _ => by
        by_cases h₁ : a.side q = true <;> by_cases h₂ : E a q <;> simp [F, E, h₁, h₂]

/-- **The face share is the total weight** in the sectors outside. -/
theorem faceShare_signedLayout (hv : IsNear v (latticeCoords n y)) {o : Octant}
    (ho : octantCube v o ∉ Q) :
    faceShare (signedLayout Q σ).sheets v o (latticeCoords n y) =
      smoothedSign n Q (fun _ => true) y := by
  have h := hQ.signShare_signedLayout (σ := fun _ => true) hv o
  rw [decide_eq_false ho, Bool.not_false, sideSgn, if_pos rfl, one_mul] at h
  rw [← h]
  simp only [sheets_signedLayout, faceShare, signShare]
  refine sum_congr rfl fun f hf => ?_
  obtain ⟨hs, he⟩ := mem_sectorFaces.1 hf
  have hn : ¬IsNegFace (signedLayout Q fun _ => true).sheets (signedLayout Q fun _ => true).neg
      v f.1 f.2 := by
    rw [isNegFace_signedLayout_iff he, ← (hQ.sameSector v o f.1).1 hs]
    simp [ho]
  rw [sheets_signedLayout] at hn
  rw [faceUnit, if_neg hn, one_mul]

/-- **Outside the balance of the faces is that of the smoothed sign** against the total weight. -/
theorem balanceSlope_signedLayout (hy : cubeOf n y ∉ Q) (w : Space) :
    balanceSlope n 1 (signedLayout Q σ) y w =
      fderiv ℝ (smoothedSign n Q σ) y w * smoothedSign n Q (fun _ => true) y -
        smoothedSign n Q σ y * fderiv ℝ (smoothedSign n Q fun _ => true) y w := by
  have hv : IsNear (vertexNear n y) (latticeCoords n y) := isNear_nearestVertex _
  have hev := eventually_isNear_latticeCoords hv
  have hT : (fun z => signShare (signedLayout Q σ).sheets (signedLayout Q σ).neg (vertexNear n y)
      (octantOf n y) (magnified n 1 (vertexNear n y) z)) =ᶠ[𝓝 y] smoothedSign n Q σ :=
    hev.mono fun z hz => by
      beta_reduce
      rw [magnified_one, hQ.signShare_signedLayout hz,
        decide_eq_false (show octantCube (vertexNear n y) (octantOf n y) ∉ Q from hy),
        Bool.not_false, sideSgn, if_pos rfl, one_mul]
  have hE : (fun z => faceShare (signedLayout Q σ).sheets (vertexNear n y)
      (octantOf n y) (magnified n 1 (vertexNear n y) z)) =ᶠ[𝓝 y]
      smoothedSign n Q fun _ => true :=
    hev.mono fun z hz => by
      beta_reduce
      rw [magnified_one, hQ.faceShare_signedLayout hz hy]
  rw [balanceSlope, hE.eq_of_nhds, hT.eq_of_nhds, hE.fderiv_eq, hT.fderiv_eq]
  ring

end IsTwoSided

end FloerLinks.Lattice

end
