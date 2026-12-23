/-
The weight of a labelling of the pieces of any plaquette curves.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.PieceGenus

/-!
# The weight of a labelling of the pieces

A labelling of the pieces of the cut surface has, for each chord, the root of the ratio of the
inner and the outer gap; for each hexagon its outer gap; the rim gaps; and the labels on the two
sides of each curve. By the Euler characteristic of the pieces the whole is the product over the
pieces of the label to the power `2 - 2g`, where `g` is the genus.

## Main results

* `FurtherNotions.WalkerWang.gapPiece_eq`: the piece of a gap is that of its face.
* `FurtherNotions.WalkerWang.prod_chords_mul_eq`: the weight of a labelling.
-/

namespace FurtherNotions.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.Modular Equiv

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The piece of a gap is the piece of the chosen gap on its face. -/
theorem gapPiece_eq (g : L.Gap) : gapPiece L g = gapPiece L (faceGap L (cutFace L g)) := by
  refine (apply_eq_of_sameCycle (g := gapPiece L) (fun a => ?_) (sameCycle_faceGap L g)).symm
  exact (piece_cutTurn L _ (joinGapPerm L a)).2 ((piece_joinGapPerm L _ a).2 rfl)

/-- The piece at the side of a curve. -/
theorem gapPiece_sideGap (x : Γ.SidePoint L.mid L.corner) :
    gapPiece L (sideGap L x) = sidePiece L (sideFace L x) := by
  rw [gapPiece_eq L, cutFace_sideGap]
  rfl

/-- The piece at the end of a side. -/
theorem gapPiece_rimGap (k : D × Bool × Bool) :
    gapPiece L (rimGap L k) = rimPiece L (rimDart Γ k) := by
  rw [gapPiece_eq L, cutFace_rimGap]
  rfl

/-- The last gap of a middle is on the rim of its dart. -/
theorem gapPiece_mid_last (d : D) (t : Bool) :
    gapPiece L ⟨d, false, t, Fin.last _⟩ = rimPiece L d := by
  cases t
  · rw [← gapPiece_joinGap, joinGap_mid_last]
    exact (gapPiece_rimGap L (Γ.flip d, false, false)).trans
      (congrArg (rimPiece L) (Γ.flip_flip d))
  · exact gapPiece_rimGap L (d, false, true)

/-- The first gap of a middle is on the rim of the other end. -/
theorem gapPiece_mid_zero (d : D) (t : Bool) :
    gapPiece L ⟨d, false, t, 0⟩ = rimPiece L (Γ.flip d) := by
  rw [← gapPiece_joinGap, joinGap_mid_zero, gapPiece_mid_last L]

/-- The last gap of a corner is on the rim before the next dart. -/
theorem gapPiece_corner_last (d : D) (t : Bool) :
    gapPiece L ⟨d, true, t, Fin.last _⟩ = rimPiece L (Γ.flip (Γ.rot d)) := by
  cases t
  · rw [← gapPiece_joinGap, joinGap_corner]
    exact gapPiece_rimGap L (d, true, true)
  · exact gapPiece_rimGap L (d, true, true)

/-- The first gap of a corner is on the rim of its dart. -/
theorem gapPiece_corner_zero (d : D) (t : Bool) :
    gapPiece L ⟨d, true, t, 0⟩ = rimPiece L d := by
  rw [← gapPiece_mid_last L d t]
  refine (Quot.sound ?_).symm
  exact Or.inr (Or.inl ⟨d, t, rfl, rfl⟩)

/-- The outer gap of a word is on the rim, at the head or at the root itself. -/
theorem gapPiece_outerGap (r : D) (out t : Bool) :
    gapPiece L (outerGap L r out t) = rimPiece L (if out then Γ.flip r else r) := by
  cases out
  · exact gapPiece_mid_last L r t
  · exact gapPiece_mid_zero L r t

variable [Fintype V] [Fintype P] (base : V → Bool → L.Gap)
  (hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t)
include hbase

open Classical in
/-- **The weight of a labelling.** The roots of the ratios at the chords, times the outer gaps and
the two sides of every curve, are the labels of the pieces to the power `2 - 2g` times the rim. -/
theorem prod_chords_mul_eq [Fintype (Quot L.AreAdjacent)] [Fintype {x // IsInnerEnd L base x}]
    (f : Quot L.AreAdjacent → ℝ) (hf : ∀ c, 0 < f c) :
    (∏ x : {x // IsInnerEnd L base x},
        √(f (gapPiece L (gapAfter L x.1)) / f (gapPiece L (gapBefore L x.1)))) *
      (∏ k : V × Bool, f (gapPiece L (base k.1 k.2))) *
      (∏ p, f (sidePiece L (p, true)) * f (sidePiece L (p, false))) =
    (∏ c, f c ^ 2 / f c ^ (2 * pieceGenus L c)) * ∏ d, f (rimPiece L d) := by
  let A := ∏ x : {x // IsInnerEnd L base x}, f (gapPiece L (gapAfter L x.1))
  let B := ∏ x : {x // IsInnerEnd L base x}, f (gapPiece L (gapBefore L x.1))
  let S := ∏ p, f (sidePiece L (p, true)) * f (sidePiece L (p, false))
  let R := ∏ d, f (rimPiece L d)
  let G := ∏ c, f c ^ (2 * pieceGenus L c)
  have hall : ∏ x : Γ.SidePoint L.mid L.corner, f (gapPiece L (gapBefore L x)) = B * A := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (IsInnerEnd L base)]
    refine congrArg₂ (· * ·) (Finset.prod_congr (by ext; simp) fun _ _ => rfl) ?_
    refine (Fintype.prod_equiv (L.chord.subtypeEquiv fun x => ?_) _ _ fun x => ?_).symm
    · rw [isInnerEnd_chord_iff L base hbase, not_not]
    · exact congrArg f (gapPiece_gapAfter L x.1)
  have hlast : ∏ k : D × Bool × Bool, f (gapPiece L ⟨k.1, k.2.1, k.2.2, Fin.last _⟩) = R ^ 4 := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, gapPiece_mid_last L,
      gapPiece_corner_last L]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [show (∏ x, f (rimPiece L (Γ.flip (Γ.rot x)))) = R from
      (Γ.rot.trans Γ.flip).prod_comp fun d => f (rimPiece L d)]
    ring
  let e : Γ.SidePoint L.mid L.corner ⊕ D × Bool × Bool → L.Gap :=
    Sum.elim (gapBefore L) fun k => ⟨k.1, k.2.1, k.2.2, Fin.last _⟩
  have he : Function.Bijective e := by
    constructor
    · rintro (⟨d, c, t, i⟩ | ⟨d, c, t⟩) (⟨d', c', t', i'⟩ | ⟨d', c', t'⟩) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, gapBefore] at h <;>
        obtain ⟨rfl, h₁⟩ := Sigma.mk.inj h <;>
        obtain ⟨rfl, h₂⟩ := Sigma.mk.inj (eq_of_heq h₁) <;>
        obtain ⟨rfl, h₃⟩ := Sigma.mk.inj (eq_of_heq h₂) <;>
        have h₄ := congrArg Fin.val (eq_of_heq h₃) <;>
        simp [Fin.ext_iff] at h₄ ⊢ <;> omega
    · intro g
      rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | h
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr (g.1, g.2.1, g.2.2.1), h.symm⟩
  have hgaps : ∏ g : L.Gap, f (gapPiece L g) = B * A * R ^ 4 := by
    rw [← hall, ← hlast, ← (Equiv.ofBijective e he).prod_comp, Fintype.prod_sum_type]
    rfl
  have hsq := prod_regions_faces_sq L base hbase f
  have hreg : ∏ k, f (gapPiece L (regionGap L base k)) =
      (∏ k : V × Bool, f (gapPiece L (base k.1 k.2))) * A := by
    rw [Fintype.prod_sum_type]
    rfl
  have hface : ∏ k, f (gapPiece L (faceGap L k)) = R * S := by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool]
    rfl
  have hgen : ∏ c, f c ^ (4 * pieceGenus L c) = G ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun c _ => by rw [← pow_mul]; congr 1; omega
  change ((∏ k, f (gapPiece L (regionGap L base k))) * ∏ k, f (gapPiece L (faceGap L k))) ^ 2 * _ =
    (∏ g, f (gapPiece L g)) * (∏ c, f c) ^ 4 at hsq
  rw [hreg, hface, hgaps, hgen] at hsq
  have hA : 0 < A := Finset.prod_pos fun x _ => hf _
  have hB : 0 < B := Finset.prod_pos fun x _ => hf _
  have hR : 0 < R := Finset.prod_pos fun x _ => hf _
  have hS : 0 < S := Finset.prod_pos fun p _ => mul_pos (hf _) (hf _)
  have hK : 0 < ∏ k : V × Bool, f (gapPiece L (base k.1 k.2)) := Finset.prod_pos fun k _ => hf _
  have hC : 0 < ∏ c, f c := Finset.prod_pos fun c _ => hf c
  have hG : 0 < G := Finset.prod_pos fun c _ => pow_pos (hf c) _
  rw [← Real.sqrt_prod, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow]
  swap
  · exact fun x _ => (div_pos (hf _) (hf _)).le
  change √(A / B) * _ * S = _ / G * R
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  apply mul_left_cancel₀ (mul_pos hA (pow_pos hR 2)).ne'
  linear_combination hsq

end FurtherNotions.WalkerWang
