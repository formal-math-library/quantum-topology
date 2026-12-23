/-
The symmetry of rational tangles, on the meridians at their ends.
-/
import Canon.Lemmas.Links3.Proofs.Knot.TwoBridgeRelation
import Canon.Lemmas.Surface.PointPush.PantsGroup

/-!
# The symmetry of the words of two-bridge knots

A rational tangle does not change when it is turned over.  The proofs write the meridians at its
four ends as words in the two meridians `a` and `b` of its strands.  The symmetry of the tangle
makes these words symmetric too: the group of a two-bridge knot has a relation `w a' = b' w`, where
`a'` is `b` or its inverse and `b'` is `a`, with a word `w` in `a'` and `b'` that stays the same
when it is read from right to left with the letters exchanged, as Schubert's words do.

## Main results

* `Published3.Links.TwoBridgeSymmetry.exists_isSymm_pairEnds`: the symmetries of rational tangles.
* `Published3.Links.TwoBridgeSymmetry.exists_symmetric_word`: the word of a two-bridge knot.
-/

open Canon Canon.UnorientedVirtualTangleDiagram

namespace Published3.Links.TwoBridgeSymmetry

variable {G : Type*} [Group G]

/-! ### The symmetries of a tangle -/

/-- The meridians at four ends, conjugated by one element. -/
def conj (d : G) (e : Fin 4 → G) : Fin 4 → G :=
  ![d * e 0 * d⁻¹, d * e 1 * d⁻¹, d * e 2 * d⁻¹, d * e 3 * d⁻¹]

/-- The meridians at the ends of a tangle that is turned about its horizontal axis. -/
def flip (e : Fin 4 → G) : Fin 4 → G :=
  ![e 3, e 3 * e 2 * (e 3)⁻¹, (e 0)⁻¹ * e 1 * e 0, e 0]

/-- The meridians at the ends of a tangle after half a turn in the plane. -/
def turn (e : Fin 4 → G) : Fin 4 → G :=
  ![e 2, e 3, e 0, e 1]

/-- The end values after a band of `a` crossings is put below. -/
def addBelow (a : ℤ) (e : Fin 4 → G) : Fin 4 → G :=
  addBand (-a) (e ∘ (· + 1)) ∘ (· - 1)

/-- Conjugation with the unit does nothing. -/
theorem conj_one (e : Fin 4 → G) : conj 1 e = e := by
  funext i
  fin_cases i <;> simp [conj]

/-- Conjugations compose. -/
theorem conj_conj (d d' : G) (e : Fin 4 → G) : conj d (conj d' e) = conj (d * d') e := by
  funext i
  fin_cases i <;> simp [conj, mul_assoc]

/-- Turning a tangle about its axis commutes with conjugation. -/
theorem flip_conj (d : G) (e : Fin 4 → G) : flip (conj d e) = conj d (flip e) := by
  funext i
  fin_cases i <;> simp [conj, flip, mul_assoc]

/-- Conjugation is an automorphism at each end. -/
theorem conj_eq_comp (d : G) (e : Fin 4 → G) : conj d e = MulAut.conj d ∘ e := by
  funext i
  fin_cases i <;> rfl

/-- Putting a band on the right commutes with conjugation. -/
theorem addBand_conj (a : ℤ) (d : G) (e : Fin 4 → G) :
    addBand a (conj d e) = conj d (addBand a e) := by
  rw [conj_eq_comp, conj_eq_comp]
  exact (map_addBand (MulAut.conj d).toMonoidHom a e).symm

/-- Putting a band below commutes with conjugation. -/
theorem addBelow_conj (a : ℤ) (d : G) (e : Fin 4 → G) :
    addBelow a (conj d e) = conj d (addBelow a e) := by
  rw [conj_eq_comp, conj_eq_comp, addBelow, addBelow, ← Function.comp_assoc]
  exact congrArg (· ∘ (· - 1)) (map_addBand (MulAut.conj d).toMonoidHom (-a) (e ∘ (· + 1))).symm

/-- One crossing on the right. -/
theorem addBand_one (e : Fin 4 → G) : addBand 1 e = ![e 0, (e 1)⁻¹ * e 2 * e 1, e 1, e 3] := rfl

/-- One crossing of the other kind on the right. -/
theorem addBand_neg_one (e : Fin 4 → G) :
    addBand (-1) e = ![e 0, e 2, e 2 * e 1 * (e 2)⁻¹, e 3] := rfl

/-- One crossing below. -/
theorem addBelow_one (e : Fin 4 → G) : addBelow 1 e = ![e 0, e 1, e 3, e 3 * e 2 * (e 3)⁻¹] := by
  funext i; fin_cases i <;> rfl

/-- One crossing of the other kind below. -/
theorem addBelow_neg_one (e : Fin 4 → G) :
    addBelow (-1) e = ![e 0, e 1, (e 2)⁻¹ * e 3 * e 2, e 2] := by
  funext i; fin_cases i <;> rfl

section Crossing

variable {e : Fin 4 → G} (h : e 3 * e 2 * e 1 * e 0 = 1) {a : ℤ} (ha : a = 1 ∨ a = -1)

include h

/-- The meridian at the last end from the others. -/
theorem apply_three : e 3 = (e 0)⁻¹ * (e 1)⁻¹ * (e 2)⁻¹ := by
  rw [mul_assoc, mul_assoc] at h
  rw [eq_inv_of_mul_eq_one_left h]
  group

/-- Turning a tangle about its axis twice does nothing. -/
theorem flip_flip : flip (flip e) = e := by
  funext i
  fin_cases i <;> simp [flip, apply_three h] <;> group

include ha

/-- A crossing on the right is symmetric about the horizontal axis. -/
theorem flip_addBand : flip (addBand a e) = addBand a (flip e) := by
  obtain rfl | rfl := ha
  · rw [addBand_one, addBand_one]
    funext i
    fin_cases i <;> simp [flip, apply_three h] <;> group
  · rw [addBand_neg_one, addBand_neg_one]
    funext i
    fin_cases i <;> simp [flip, apply_three h] <;> group

/-- After half a turn in the plane a crossing on the right stands on the left. Turning the rest of
the tangle about its axis brings it back. -/
theorem turn_addBand : ∃ c, turn (addBand a e) = conj c (addBand a (flip (turn e))) := by
  obtain rfl | rfl := ha
  · refine ⟨(e 1)⁻¹, ?_⟩
    rw [addBand_one, addBand_one]
    funext i
    fin_cases i <;> simp [flip, turn, conj, apply_three h] <;> group
  · refine ⟨e 2, ?_⟩
    rw [addBand_neg_one, addBand_neg_one]
    funext i
    fin_cases i <;> simp [flip, turn, conj, apply_three h] <;> group

/-- Turning about the horizontal axis puts a crossing from below on the top. Half a turn in the
plane of the rest of the tangle brings it back. -/
theorem flip_addBelow : ∃ c, flip (addBelow a e) = conj c (addBelow a (turn e)) := by
  obtain rfl | rfl := ha
  · refine ⟨e 3 * e 2, ?_⟩
    rw [addBelow_one, addBelow_one]
    funext i
    fin_cases i <;> simp [flip, turn, conj, apply_three h] <;> group
  · refine ⟨1, ?_⟩
    rw [addBelow_neg_one, addBelow_neg_one]
    funext i
    fin_cases i <;> simp [flip, turn, conj, mul_assoc]

/-- Half a turn in the plane puts a crossing from below on the top. Turning the rest of the tangle
about its horizontal axis brings it back. -/
theorem turn_addBelow : ∃ c, turn (addBelow a e) = conj c (addBelow a (flip e)) := by
  obtain rfl | rfl := ha
  · refine ⟨1, ?_⟩
    rw [addBelow_one, addBelow_one]
    funext i
    fin_cases i <;> simp [flip, turn, conj, mul_assoc]
  · refine ⟨(e 2)⁻¹ * (e 3)⁻¹, ?_⟩
    rw [addBelow_neg_one, addBelow_neg_one]
    funext i
    fin_cases i <;> simp [flip, turn, conj, apply_three h] <;> group

end Crossing

/-! ### Invariant families -/

/-- The pair `p`, exchanged or not, with both entries inverted or not. -/
def pairSymm (s : Bool) (δ : ℤˣ) (p : G × G) : G × G :=
  bif s then (p.2 ^ (δ : ℤ), p.1 ^ (δ : ℤ)) else (p.1 ^ (δ : ℤ), p.2 ^ (δ : ℤ))

/-- Two such changes of a pair make a third. -/
theorem pairSymm_pairSymm (s s' : Bool) (δ δ' : ℤˣ) (p : G × G) :
    pairSymm s δ (pairSymm s' δ' p) = pairSymm (xor s s') (δ' * δ) p := by
  cases s <;> cases s' <;> simp [pairSymm, ← zpow_mul]

/-- The family `E` of quadruples is invariant under the two symmetries of a tangle. -/
structure IsSymm (E : G × G → Fin 4 → G) (s s' : Bool) (δ δ' : ℤˣ) : Prop where
  /-- The meridians at the ends multiply to one. -/
  prod : ∀ p, E p 3 * E p 2 * E p 1 * E p 0 = 1
  /-- Turning about the horizontal axis changes the pair and conjugates. -/
  flip : ∀ p, ∃ d, flip (E p) = conj d (E (pairSymm s δ p))
  /-- Half a turn in the plane changes the pair and conjugates. -/
  turn : ∀ p, ∃ d, turn (E p) = conj d (E (pairSymm s' δ' p))

namespace IsSymm

variable {E : G × G → Fin 4 → G} {s s' : Bool} {δ δ' : ℤˣ} {a : ℤ} (ha : a = 1 ∨ a = -1)

include ha

/-- A crossing on the right keeps the symmetries. -/
theorem addBand_crossing (hE : IsSymm E s s' δ δ') :
    IsSymm (fun p => addBand a (E p)) s (xor s s') δ (δ' * δ) := by
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · refine Eq.trans ?_ (hE.prod p)
    obtain rfl | rfl := ha
    exacts [by simp [addBand_one, mul_assoc], by simp [addBand_neg_one, mul_assoc]]
  · obtain ⟨d, hd⟩ := hE.flip p
    exact ⟨d, by rw [← addBand_conj, ← hd, flip_addBand (hE.prod p) ha]⟩
  · obtain ⟨d, hd⟩ := hE.turn p
    obtain ⟨d', hd'⟩ := hE.flip (pairSymm s' δ' p)
    obtain ⟨c, hc⟩ := turn_addBand (hE.prod p) ha
    exact ⟨c * (d * d'), by
      rw [hc, hd, flip_conj, hd', conj_conj, pairSymm_pairSymm, addBand_conj, conj_conj]⟩

/-- A crossing below keeps the symmetries. -/
theorem addBelow_crossing (hE : IsSymm E s s' δ δ') :
    IsSymm (fun p => addBelow a (E p)) s' s δ' δ := by
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · refine Eq.trans ?_ (hE.prod p)
    obtain rfl | rfl := ha
    exacts [by simp [addBelow_one, mul_assoc], by simp [addBelow_neg_one, mul_assoc]]
  · obtain ⟨d, hd⟩ := hE.turn p
    obtain ⟨c, hc⟩ := flip_addBelow (hE.prod p) ha
    exact ⟨c * d, by rw [hc, hd, addBelow_conj, conj_conj]⟩
  · obtain ⟨d, hd⟩ := hE.flip p
    obtain ⟨c, hc⟩ := turn_addBelow (hE.prod p) ha
    exact ⟨c * d, by rw [hc, hd, addBelow_conj, conj_conj]⟩

omit ha

/-- A band on the right keeps the symmetries. -/
theorem exists_addBand (a : ℤ) (hE : IsSymm E s s' δ δ') :
    ∃ t t' ε ε', IsSymm (fun p => addBand a (E p)) t t' ε ε' := by
  induction a using Int.induction_on with
  | zero => exact ⟨s, s', δ, δ', by simpa only [addBand_zero] using hE⟩
  | succ i ih =>
    obtain ⟨t, t', ε, ε', ih⟩ := ih
    have h := ih.addBand_crossing (Or.inl rfl)
    simp only [addBand_addBand, add_comm (1 : ℤ)] at h
    exact ⟨_, _, _, _, h⟩
  | pred i ih =>
    obtain ⟨t, t', ε, ε', ih⟩ := ih
    have h := ih.addBand_crossing (Or.inr rfl)
    simp only [addBand_addBand, neg_add_eq_sub] at h
    exact ⟨_, _, _, _, h⟩

/-- A band below keeps the symmetries. -/
theorem exists_addBelow (a : ℤ) (hE : IsSymm E s s' δ δ') :
    ∃ t t' ε ε', IsSymm (fun p => addBelow a (E p)) t t' ε ε' := by
  have hadd (b c : ℤ) (e : Fin 4 → G) : addBelow b (addBelow c e) = addBelow (b + c) e := by
    have h : (addBand (-c) (e ∘ (· + 1)) ∘ (· - 1)) ∘ (· + 1) = addBand (-c) (e ∘ (· + 1)) := by
      funext i
      simp
    rw [addBelow, addBelow, addBelow, h, addBand_addBand, neg_add]
  induction a using Int.induction_on with
  | zero =>
    refine ⟨s, s', δ, δ', ?_⟩
    have h (e : Fin 4 → G) : addBelow 0 e = e := by
      rw [addBelow, neg_zero, addBand_zero]
      funext i
      simp
    simpa only [h] using hE
  | succ i ih =>
    obtain ⟨t, t', ε, ε', ih⟩ := ih
    have h := ih.addBelow_crossing (Or.inl rfl)
    simp only [hadd, add_comm (1 : ℤ)] at h
    exact ⟨_, _, _, _, h⟩
  | pred i ih =>
    obtain ⟨t, t', ε, ε', ih⟩ := ih
    have h := ih.addBelow_crossing (Or.inr rfl)
    simp only [hadd, neg_add_eq_sub] at h
    exact ⟨_, _, _, _, h⟩

end IsSymm

/-- A rational tangle is invariant under the two symmetries. -/
theorem exists_isSymm_pairEnds : ∀ (b : Bool) (l : List ℤ),
    ∃ s s' δ δ', IsSymm (pairEnds (G := G) b l) s s' δ δ'
  | true, [] => by
    refine ⟨false, true, -1, -1, pairEnds_prod true [], fun p => ⟨p.1⁻¹, ?_⟩, fun p => ⟨1, ?_⟩⟩
    · funext i
      fin_cases i <;> simp [pairEnds, flip, conj, pairSymm]
    · funext i
      fin_cases i <;> simp [pairEnds, turn, conj, pairSymm]
  | false, [] => by
    refine ⟨true, true, -1, 1, pairEnds_prod false [], fun p => ⟨1, ?_⟩, fun p => ⟨1, ?_⟩⟩
    · funext i
      fin_cases i <;> simp [pairEnds, flip, conj, pairSymm]
    · funext i
      fin_cases i <;> simp [pairEnds, turn, conj, pairSymm]
  | true, a :: l => by
    obtain ⟨_, _, _, _, h⟩ := exists_isSymm_pairEnds false l
    exact h.exists_addBand a
  | false, a :: l => by
    obtain ⟨_, _, _, _, h⟩ := exists_isSymm_pairEnds true l
    exact h.exists_addBelow a

/-! ### The word of a rational tangle -/

open FreeGroup (of)

/-- The meridian at the last end of a rational tangle is conjugate to a generator or its inverse by
a word that the symmetry of the tangle carries to its inverse. -/
theorem exists_word (l : List ℤ) :
    ∃ (d : FreeGroup (Fin 2)) (s : Bool) (δ : ℤˣ),
      pairEnds true l (of 0, of 1) 3 = d * (pairSymm s δ (of 0, of 1)).1 * d⁻¹ ∧
        d * FreeGroup.lift ![(pairSymm s δ (of (0 : Fin 2), of (1 : Fin 2))).1,
          (pairSymm s δ (of 0, of 1)).2] d = 1 := by
  obtain ⟨s, s', δ, δ', h⟩ := exists_isSymm_pairEnds (G := FreeGroup (Fin 2)) true l
  obtain ⟨d, hd⟩ := h.flip (of 0, of 1)
  refine ⟨d, s, δ, ?_, ?_⟩
  · have h0 := congrFun hd 0
    change pairEnds true l (of 0, of 1) 3 = d * pairEnds true l _ 0 * d⁻¹ at h0
    rwa [TwoBridge.pairEnds_zero] at h0
  · set q := pairSymm s δ (of (0 : Fin 2), of (1 : Fin 2)) with hq
    set φ := FreeGroup.lift ![q.1, q.2] with hφ
    have hφ0 : φ (of 0) = q.1 := by simp [hφ]
    have hφ1 : φ (of 1) = q.2 := by simp [hφ]
    have hφq : (φ q.1, φ q.2) = (of 0, of 1) := by
      have h1 : (φ q.1, φ q.2) = pairSymm s δ (φ (of 0), φ (of 1)) := by
        cases s <;> simp [hq, pairSymm]
      rw [h1, hφ0, hφ1, hq]
      exact (pairSymm_pairSymm s s δ δ _).trans (by simp [pairSymm])
    have hconj (x : Fin 4 → FreeGroup (Fin 2)) (z : FreeGroup (Fin 2)) :
        φ ∘ conj z x = conj (φ z) (φ ∘ x) := by
      funext i
      fin_cases i <;> simp [conj]
    have hflip (x : Fin 4 → FreeGroup (Fin 2)) : φ ∘ flip x = flip (φ ∘ x) := by
      funext i
      fin_cases i <;> simp [flip]
    have h1 : flip (pairEnds true l q) = conj (φ d) (pairEnds true l (of 0, of 1)) := by
      have h2 := congrArg (φ ∘ ·) hd
      simp only [hconj, hflip] at h2
      rw [map_pairEnds, map_pairEnds, hφ0, hφ1, hφq] at h2
      exact h2
    have h2 := flip_flip (h.prod (of 0, of 1))
    rw [hd, flip_conj, h1, conj_conj, conj_eq_comp] at h2
    have h3 := pairEnds_injective true l
      ((map_pairEnds (MulAut.conj (d * φ d)).toMonoidHom true l (of 0, of 1)).symm.trans h2)
    exact FreeGroup.eq_one_of_commute_of (x := (0 : Fin 2)) (y := 1) (by decide)
      (mul_inv_eq_iff_eq_mul.1 (congrArg Prod.fst h3))
      (mul_inv_eq_iff_eq_mul.1 (congrArg Prod.snd h3))

/-- When the closed tangle is a knot, the meridian at the last end is conjugate to the second
generator or its inverse, not to the first. -/
theorem isTrue_of_isKnotDiagram {D : LinkDiagram} (hD : D.IsKnotDiagram)
    (x₀ : Fin D.numCrossings × Fin 4) {l : List ℤ}
    (hl : D.toUnorientedDiagram.IsIso (denominatorClosure (rationalTangle l)))
    {d : FreeGroup (Fin 2)} {s : Bool} {δ : ℤˣ}
    (h : pairEnds true l (of 0, of 1) 3 = d * (pairSymm s δ (of 0, of 1)).1 * d⁻¹) : s = true := by
  by_contra hs
  rw [Bool.not_eq_true] at hs
  subst hs
  obtain ⟨w, ε, hw⟩ := TwoBridge.twoBridgeRelation_iff.{0} hD x₀ hl
  have h1 : UnorientedVirtualTangleDiagram.TwoBridgeRelation l
      ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) := by
    have h' := congrFun (map_pairEnds (FreeGroup.lift ![(1 : Multiplicative ℤ),
      Multiplicative.ofAdd 1]) true l (of 0, of 1)) 3
    rw [Function.comp_apply, h] at h'
    rw [UnorientedVirtualTangleDiagram.TwoBridgeRelation, TwoBridge.pairEnds_zero]
    simpa [pairSymm] using h'.symm
  have h2 := (hw _ _ _).1 h1
  rw [Published3.TwoBridgeRelation, one_mul, mul_eq_left] at h2
  obtain rfl | rfl := Int.units_eq_one_or ε
  · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)

/-- **The word of a two-bridge knot.** Let a knot diagram with a crossing close up the rational
tangle with the continued fraction `l`. The meridians `a` and `b` of the tangle give the meridian
`w (b ^ ε)⁻¹ w⁻¹` at its last end, where `w` is a word in `b ^ ε` and `a` that stays the same when
it is read from right to left with the letters exchanged. -/
theorem exists_symmetric_word {D : LinkDiagram} (hD : D.IsKnotDiagram)
    (x₀ : Fin D.numCrossings × Fin 4) {l : List ℤ}
    (hl : D.toUnorientedDiagram.IsIso (denominatorClosure (rationalTangle l))) :
    ∃ (w : FreeGroup (Fin 2)) (ε : ℤˣ), (FreeGroup.lift ![(of 1)⁻¹, (of 0)⁻¹] w)⁻¹ = w ∧
      pairEnds true l (of (0 : Fin 2), of (1 : Fin 2)) 3 =
        FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0] w * (of 1 ^ (ε : ℤ))⁻¹ *
          (FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0] w)⁻¹ := by
  obtain ⟨d, s, δ, h, hd⟩ := exists_word l
  obtain rfl := isTrue_of_isKnotDiagram hD x₀ hl h
  have hδ : (δ : ℤ) * δ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hcomp (u v u' v' : FreeGroup (Fin 2)) (z : FreeGroup (Fin 2)) :
      FreeGroup.lift ![u, v] (FreeGroup.lift ![u', v'] z) =
        FreeGroup.lift ![FreeGroup.lift ![u, v] u', FreeGroup.lift ![u, v] v'] z := by
    refine DFunLike.congr_fun (f := (FreeGroup.lift ![u, v]).comp (FreeGroup.lift ![u', v']))
      (FreeGroup.ext_hom _ _ fun i => ?_) z
    fin_cases i <;> simp
  have hd' : FreeGroup.lift ![of 1 ^ (δ : ℤ), of 0 ^ (δ : ℤ)] d = d⁻¹ :=
    eq_inv_of_mul_eq_one_right hd
  refine ⟨FreeGroup.lift ![of 1, of 0 ^ (-δ : ℤ)] d, -δ, ?_, ?_⟩
  · rw [inv_eq_iff_eq_inv, ← map_inv, ← hd', hcomp, hcomp]
    simp [← zpow_mul, hδ]
  · have hid : FreeGroup.lift ![of (0 : Fin 2), of 1] d = d := by
      refine DFunLike.congr_fun (g := MonoidHom.id _) (FreeGroup.ext_hom _ _ fun i => ?_) d
      fin_cases i <;> simp
    rw [h, hcomp]
    simp [pairSymm, ← zpow_mul, hδ, hid]

/-- With this word the relation of the proofs is the official one. -/
theorem twoBridgeRelation_iff_of_word {l : List ℤ} {w : FreeGroup (Fin 2)} {ε : ℤˣ}
    (h : pairEnds true l (of (0 : Fin 2), of (1 : Fin 2)) 3 =
      FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0] w * (of 1 ^ (ε : ℤ))⁻¹ *
        (FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0] w)⁻¹) (x y : G) :
    UnorientedVirtualTangleDiagram.TwoBridgeRelation l (x, y) ↔
      Published3.TwoBridgeRelation w (y ^ (ε : ℤ)) x := by
  have h' := congrFun (map_pairEnds (FreeGroup.lift ![x, y]) true l (of 0, of 1)) 3
  have hcomp : FreeGroup.lift ![x, y] (FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0] w) =
      FreeGroup.lift ![y ^ (ε : ℤ), x] w := by
    refine DFunLike.congr_fun (f := (FreeGroup.lift ![x, y]).comp
      (FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0])) (FreeGroup.ext_hom _ _ fun i => ?_) w
    fin_cases i <;> simp
  rw [Function.comp_apply, h, map_mul, map_mul, map_inv, map_inv, hcomp] at h'
  simp only [map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h'
  rw [UnorientedVirtualTangleDiagram.TwoBridgeRelation, TwoBridge.pairEnds_zero, ← h',
    Published3.TwoBridgeRelation, ← inv_inj, inv_inv, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv,
    ← mul_assoc, mul_inv_eq_iff_eq_mul]

end Published3.Links.TwoBridgeSymmetry
