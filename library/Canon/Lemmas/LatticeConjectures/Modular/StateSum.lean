/-
The sum over labellings of the pieces of a cellulation.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutEuler
import Canon.Lemmas.FusionTheory.Duality
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour

/-!
# The state sum over the pieces

After the planar evaluation of the hexagons a labelling of the gaps is a labelling of the pieces
of the cut surface. Its weight has, for each chord, the root of the ratio of the inner and the
outer gap; for each hexagon its outer gap; and the rim gaps. By the Euler characteristic of the
pieces this weight, times the labels on the two sides of each curve, is the product of the
squares of the labels of the pieces, and the sum over labellings is a power of `D²`.

## Main results

* `LatticeConjectures.Modular.gapPiece_eq`: the piece of a gap is that of its face.
* `LatticeConjectures.Modular.gapPiece_outerGap`: the outer gap of a word is on the rim.
* `LatticeConjectures.Modular.prod_chords_mul_eq`: the weight of a labelling.
* `LatticeConjectures.Modular.sum_labellings_eq`: the state sum.
-/

namespace LatticeConjectures.Modular

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P] (L : PlaquetteCurves Γ P)

/-- The piece of a gap. -/
def gapPiece (g : L.Gap) : Quot L.AreAdjacent :=
  Quot.mk _ g

/-- The piece round the rim at a dart. -/
def rimPiece (d : D) : Quot L.AreAdjacent :=
  gapPiece L (faceGap L (Sum.inl d))

/-- The piece along one side of a curve. -/
def sidePiece (k : P × Bool) : Quot L.AreAdjacent :=
  gapPiece L (faceGap L (Sum.inr k))

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The two sides of a gap are in one piece. -/
theorem gapPiece_joinGap (g : L.Gap) : gapPiece L (L.joinGap g) = gapPiece L g :=
  (Quot.sound (show L.AreAdjacent g (L.joinGap g) from Or.inl rfl)).symm

omit [Fintype V] [Fintype E] [Fintype P] in
/-- A gap after a point is in the piece of the gap before the other end of its chord. -/
theorem gapPiece_gapAfter (x : Γ.SidePoint L.mid L.corner) :
    gapPiece L (gapAfter L x) = gapPiece L (gapBefore L (L.chord x)) :=
  Quot.sound (Or.inr (Or.inr (Or.inr ⟨x, rfl, rfl⟩)))

/-- The piece of a gap is the piece of the chosen gap on its face. -/
theorem gapPiece_eq (hL : L.IsCellulation) (g : L.Gap) :
    gapPiece L g = gapPiece L (faceGap L (cutFace L g)) := by
  obtain ⟨base, hbase⟩ : ∃ base : V → Bool → L.Gap,
      ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t :=
    ⟨fun v t => ⟨Function.surjInv Γ.vert_surjective v, false, t, 0⟩,
      fun v t => ⟨Function.surjInv_eq Γ.vert_surjective v, rfl⟩⟩
  obtain ⟨k, hk⟩ := (bijective_faceGap L base hbase hL).2 (Quotient.mk _ g)
  have hk' : (cutTurn L * joinGapPerm L).SameCycle (faceGap L k) g := Quotient.exact hk
  have hc : cutFace L g = k := by
    rw [← apply_eq_of_sameCycle (fun a => cutFace_cutTurn_join L a) hk', cutFace_faceGap]
  rw [hc]
  refine (apply_eq_of_sameCycle (g := gapPiece L) (fun a => ?_) hk').symm
  refine ((sup_sameCycle_iff L _ _).1 (Setoid.trans' _
    ((le_sup_left : Equiv.Perm.SameCycle.setoid (cutTurn L) ≤ _)
      (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; rfl⟩))
    ((le_sup_right : Equiv.Perm.SameCycle.setoid (joinGapPerm L) ≤ _)
      (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩))))

/-- The piece at the side of a curve. -/
theorem gapPiece_sideGap (hL : L.IsCellulation) (x : Γ.SidePoint L.mid L.corner) :
    gapPiece L (sideGap L x) = sidePiece L (sideFace L x) := by
  rw [gapPiece_eq L hL, cutFace_sideGap]
  rfl

/-- The piece at the end of a side. -/
theorem gapPiece_rimGap (hL : L.IsCellulation) (k : D × Bool × Bool) :
    gapPiece L (rimGap L k) = rimPiece L (rimDart Γ k) := by
  rw [gapPiece_eq L hL, cutFace_rimGap]
  rfl

/-- The last gap of a middle is on the rim of its dart. -/
theorem gapPiece_mid_last (hL : L.IsCellulation) (d : D) (t : Bool) :
    gapPiece L ⟨d, false, t, Fin.last _⟩ = rimPiece L d := by
  cases t
  · rw [← gapPiece_joinGap, joinGap_mid_last]
    exact (gapPiece_rimGap L hL (Γ.flip d, false, false)).trans
      (congrArg (rimPiece L) (Γ.flip_flip d))
  · exact gapPiece_rimGap L hL (d, false, true)

/-- The first gap of a middle is on the rim of the other end. -/
theorem gapPiece_mid_zero (hL : L.IsCellulation) (d : D) (t : Bool) :
    gapPiece L ⟨d, false, t, 0⟩ = rimPiece L (Γ.flip d) := by
  rw [← gapPiece_joinGap, joinGap_mid_zero, gapPiece_mid_last L hL]

/-- The last gap of a corner is on the rim before the next dart. -/
theorem gapPiece_corner_last (hL : L.IsCellulation) (d : D) (t : Bool) :
    gapPiece L ⟨d, true, t, Fin.last _⟩ = rimPiece L (Γ.flip (Γ.rot d)) := by
  cases t
  · rw [← gapPiece_joinGap, joinGap_corner]
    exact gapPiece_rimGap L hL (d, true, true)
  · exact gapPiece_rimGap L hL (d, true, true)

/-- The outer gap of the word of a hexagon: at the middle of the root, first or last. -/
def outerGap (r : D) (out t : Bool) : L.Gap :=
  ⟨r, false, t, if out then 0 else Fin.last _⟩

/-- The outer gap of a word is on the rim, at the head or at the root itself. -/
theorem gapPiece_outerGap (hL : L.IsCellulation) (r : D) (out t : Bool) :
    gapPiece L (outerGap L r out t) = rimPiece L (if out then Γ.flip r else r) := by
  cases out
  · exact gapPiece_mid_last L hL r t
  · exact gapPiece_mid_zero L hL r t

variable (base : V → Bool → L.Gap) (hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t)
include hbase

open Classical in
/-- **The weight of a labelling.** The roots of the ratios at the chords, times the outer gaps and
the two sides of every curve, are the squares at the pieces times the rim. -/
theorem prod_chords_mul_eq [Fintype (Quot L.AreAdjacent)] [Fintype {x // IsInnerEnd L base x}]
    (hL : L.IsCellulation) (f : Quot L.AreAdjacent → ℝ) (hf : ∀ c, 0 < f c) :
    (∏ x : {x // IsInnerEnd L base x},
        √(f (gapPiece L (gapAfter L x.1)) / f (gapPiece L (gapBefore L x.1)))) *
      (∏ k : V × Bool, f (gapPiece L (base k.1 k.2))) *
      (∏ p, f (sidePiece L (p, true)) * f (sidePiece L (p, false))) =
    (∏ c, f c) ^ 2 * ∏ d, f (rimPiece L d) := by
  let A := ∏ x : {x // IsInnerEnd L base x}, f (gapPiece L (gapAfter L x.1))
  let B := ∏ x : {x // IsInnerEnd L base x}, f (gapPiece L (gapBefore L x.1))
  let S := ∏ p, f (sidePiece L (p, true)) * f (sidePiece L (p, false))
  let R := ∏ d, f (rimPiece L d)
  have hall : ∏ x : Γ.SidePoint L.mid L.corner, f (gapPiece L (gapBefore L x)) = B * A := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (IsInnerEnd L base)]
    refine congrArg₂ (· * ·) (Finset.prod_congr (by ext; simp) fun _ _ => rfl) ?_
    refine (Fintype.prod_equiv (L.chord.subtypeEquiv fun x => ?_) _ _ fun x => ?_).symm
    · rw [isInnerEnd_chord_iff L base hbase, not_not]
    · exact congrArg f (gapPiece_gapAfter L x.1)
  have hlast : ∏ k : D × Bool × Bool, f (gapPiece L ⟨k.1, k.2.1, k.2.2, Fin.last _⟩) = R ^ 4 := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, gapPiece_mid_last L hL,
      gapPiece_corner_last L hL]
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
  have hsq := prod_regions_faces_sq L base hbase hL f
  have hreg : ∏ k, f (gapPiece L (regionGap L base k)) =
      (∏ k : V × Bool, f (gapPiece L (base k.1 k.2))) * A := by
    rw [Fintype.prod_sum_type]
    rfl
  have hface : ∏ k, f (gapPiece L (faceGap L k)) = R * S := by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool]
    rfl
  change ((∏ k, f (gapPiece L (regionGap L base k))) * ∏ k, f (gapPiece L (faceGap L k))) ^ 2 =
    (∏ g, f (gapPiece L g)) * (∏ c, f c) ^ 4 at hsq
  rw [hreg, hface, hgaps] at hsq
  have hA : 0 < A := Finset.prod_pos fun x _ => hf _
  have hB : 0 < B := Finset.prod_pos fun x _ => hf _
  have hR : 0 < R := Finset.prod_pos fun x _ => hf _
  have hS : 0 < S := Finset.prod_pos fun p _ => mul_pos (hf _) (hf _)
  have hK : 0 < ∏ k : V × Bool, f (gapPiece L (base k.1 k.2)) := Finset.prod_pos fun k _ => hf _
  have hC : 0 < ∏ c, f c := Finset.prod_pos fun c _ => hf c
  rw [← Real.sqrt_prod, Finset.prod_div_distrib]
  swap
  · exact fun x _ => (div_pos (hf _) (hf _)).le
  change √(A / B) * _ * S = _ * R
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  apply mul_left_cancel₀ (mul_pos hA (pow_pos hR 2)).ne'
  linear_combination hsq

open Classical in
/-- **The state sum of the pieces.** Summed over all labellings of the pieces, the weight of a
labelling times, for each curve, the sum of `d_s` over the junctions of its two sides is the
power of `D²` to the number of pieces. -/
theorem sum_labellings_eq [Fintype (Quot L.AreAdjacent)] [Fintype {x // IsInnerEnd L base x}]
    (hL : L.IsCellulation) {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)
    (a : P → Bool) :
    ∑ m : Quot L.AreAdjacent → M,
      (∏ x : {x // IsInnerEnd L base x},
          √(T.qdim (m (gapPiece L (gapAfter L x.1))) / T.qdim (m (gapPiece L (gapBefore L x.1))))) *
        (∏ k : V × Bool, T.qdim (m (gapPiece L (base k.1 k.2)))) *
        (∏ p, ∑ s, T.qdim s *
          (Fintype.card (T.V s (m (sidePiece L (p, a p))) (m (sidePiece L (p, !a p)))) : ℝ)) /
        (∏ d, T.qdim (m (rimPiece L d))) =
      (∑ s, T.qdim s * T.qdim s) ^ Fintype.card (Quot L.AreAdjacent) := by
  rw [show (∑ s, T.qdim s * T.qdim s) ^ Fintype.card (Quot L.AreAdjacent) =
      ∏ _c : Quot L.AreAdjacent, ∑ s, T.qdim s * T.qdim s by
    rw [Finset.prod_const, Finset.card_univ], Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := prod_chords_mul_eq L base hbase hL (fun c => T.qdim (m c)) fun c => T.qdim_pos _
  have hp : ∏ p, ∑ s, T.qdim s *
      (Fintype.card (T.V s (m (sidePiece L (p, a p))) (m (sidePiece L (p, !a p)))) : ℝ) =
      ∏ p, T.qdim (m (sidePiece L (p, true))) * T.qdim (m (sidePiece L (p, false))) :=
    Finset.prod_congr rfl fun p _ => by
      rw [sum_qdim_mul_card_V_first]
      cases a p <;> simp [mul_comm]
  rw [hp, h, mul_div_cancel_right₀ _ (Finset.prod_pos fun d _ => T.qdim_pos _).ne',
    ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun c _ => sq _

end LatticeConjectures.Modular
