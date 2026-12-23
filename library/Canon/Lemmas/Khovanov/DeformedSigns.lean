/-
The deformed cube under a change of the signs of the coefficients on some pieces of the diagram.
-/
import Canon.Lemmas.Diagram.SignAssignment
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Filtration.HomotopyEquiv
import Canon.Lemmas.Khovanov.DeformedCube
import Canon.Lemmas.StateCircles.Basic
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Changing the signs of the reverse edge maps on some pieces

Let `Q` be a set of points of a cube of circles that contains, with a point, its whole circle in
every state, and let the crossings whose two points lie in `Q` be those at which a sign `ε` is
`-1`.  The number of circles in `Q` labelled `x`, less half the sum of the number of these circles
and the number of crossings in `Q` with the 1-smoothing, is kept by the edge maps and changes by
one along a reverse edge map at a crossing in `Q`.  So a rescaling of the enhanced states by signs
turns the deformed matrix of the coefficients `a` into that of the coefficients `ε c * a c`.

## Main results

* `KhovanovB.CubeCommutes.exists_units_deformedMatrix`: the rescaling.
* `Diagram.PD.filteredHomotopyEquiv_deformedMatrix_signs`: for a planar code and two choices of
  signs the deformed complexes are filtered homotopy equivalent for every degree.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset Function

section Local

variable {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]
  (Q : X → Prop) [DecidablePred Q]

/-- When a crossing with points in `Q` joins two circles, a sum over the circles in `Q` changes
only in the terms of the three circles at the crossing; otherwise it does not change. -/
theorem Refines.sum_image_eq {fine : X → A} {coarse : X → B} {p q : X}
    (h : Refines fine coarse p q) (hQ : ∀ u v, coarse u = coarse v → (Q u ↔ Q v))
    (hf : Surjective fine) (ℓf : A → Bool) (ℓc : B → Bool)
    (hℓ : ∀ z, fine z ≠ fine p → fine z ≠ fine q → ℓc (coarse z) = ℓf (fine z)) (F : Bool → ℤ) :
    ∑ a ∈ (univ.filter Q).image fine, F (ℓf a) =
      (∑ b ∈ (univ.filter Q).image coarse, F (ℓc b)) +
        if Q p then F (ℓf (fine p)) + F (ℓf (fine q)) - F (ℓc (coarse p)) else 0 := by
  classical
  -- the map from the circles of the finer smoothing
  let g : A → B := fun a => coarse (surjInv hf a)
  have hg : ∀ u, g (fine u) = coarse u := fun u => h.of_fine_eq (surjInv_eq hf (fine u))
  set T : Finset X := univ.filter fun u => Q u ∧ coarse u ≠ coarse p with hTdef
  have hT : ∀ u ∈ T, fine u ≠ fine p ∧ fine u ≠ fine q := fun u hu => by
    rw [hTdef, mem_filter] at hu
    exact ⟨fun h' => hu.2.2 ((h.coarse_eq_iff u).2 (Or.inl h')),
      fun h' => hu.2.2 ((h.coarse_eq_iff u).2 (Or.inr h'))⟩
  have hrest : ∑ a ∈ T.image fine, F (ℓf a) = ∑ b ∈ T.image coarse, F (ℓc b) := by
    have himg : T.image coarse = (T.image fine).image g := by
      rw [image_image]
      exact image_congr fun u _ => (hg u).symm
    have hinj : Set.InjOn g (T.image fine : Finset A) := by
      intro a ha a' ha' haa
      obtain ⟨u, hu, rfl⟩ := mem_image.1 (Finset.mem_coe.1 ha)
      obtain ⟨v, hv, rfl⟩ := mem_image.1 (Finset.mem_coe.1 ha')
      rw [hg, hg] at haa
      rcases (h.2.2 u v).1 haa with h' | ⟨h1, -⟩
      · exact h'
      · exact absurd h1 (not_or.2 (hT u hu))
    rw [himg, Finset.sum_image hinj]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    rw [hg, hℓ u (hT u hu).1 (hT u hu).2]
  by_cases hp : Q p
  · have hq : Q q := (hQ _ _ h.2.1).1 hp
    have hA : (univ.filter Q).image fine = insert (fine p) (insert (fine q) (T.image fine)) := by
      ext a
      simp only [mem_image, mem_insert, mem_filter, mem_univ, true_and, hTdef]
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hc : coarse u = coarse p
        · rcases (h.coarse_eq_iff u).1 hc with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨u, ⟨hu, hc⟩, rfl⟩)
      · rintro (rfl | rfl | ⟨u, hu, rfl⟩)
        · exact ⟨p, hp, rfl⟩
        · exact ⟨q, hq, rfl⟩
        · exact ⟨u, hu.1, rfl⟩
    have hB : (univ.filter Q).image coarse = insert (coarse p) (T.image coarse) := by
      ext b
      simp only [mem_image, mem_insert, mem_filter, mem_univ, true_and, hTdef]
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hc : coarse u = coarse p
        · exact Or.inl hc
        · exact Or.inr ⟨u, ⟨hu, hc⟩, rfl⟩
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact ⟨p, hp, rfl⟩
        · exact ⟨u, hu.1, rfl⟩
    have h1 : fine p ∉ insert (fine q) (T.image fine) := by
      simp only [mem_insert, mem_image, not_or, not_exists, not_and]
      exact ⟨h.1, fun u hu => (hT u hu).1⟩
    have h2 : fine q ∉ T.image fine := by
      simp only [mem_image, not_exists, not_and]
      exact fun u hu => (hT u hu).2
    have h3 : coarse p ∉ T.image coarse := by
      simp only [mem_image, not_exists, not_and, hTdef, mem_filter]
      exact fun u hu => hu.2.2
    rw [if_pos hp, hA, hB, sum_insert h1, sum_insert h2, sum_insert h3, hrest]
    ring
  · have hTQ : univ.filter Q = T := by
      refine filter_congr fun u _ => ⟨fun hu => ⟨hu, fun hc => hp ((hQ _ _ hc).1 hu)⟩, And.left⟩
    rw [if_neg hp, add_zero, hTQ, hrest]

/-- Twice the number of circles in `Q` labelled `x`, less the number of these circles. -/
def labelExcess (f : X → A) (ℓ : A → Bool) : ℤ :=
  ∑ a ∈ (univ.filter Q).image f, if ℓ a then 1 else 0

/-- The number of circles in `Q`. -/
def circleExcess (f : X → A) : ℤ :=
  ∑ _a ∈ (univ.filter Q).image f, (1 : ℤ)

/-- Along a non-zero coefficient of an edge that joins two circles, the circles in `Q` labelled
`x` stay as many and the circles in `Q` are one fewer. -/
theorem excess_of_merge {f : X → A} {g : X → B} {p q : X} (h : Refines f g p q)
    (hQ : ∀ u v, g u = g v → (Q u ↔ Q v)) (hf : Surjective f) {ℓ : A → Bool} {ℓ' : B → Bool}
    (h0 : edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' ≠ 0) :
    labelExcess Q g ℓ' = labelExcess Q f ℓ ∧
      circleExcess Q g = circleExcess Q f - if Q p then 1 else 0 := by
  unfold edgeCoeff at h0
  split_ifs at h0 with hag hpq <;> try exact absurd rfl h0
  · exact absurd hpq h.1
  have key := h.sum_image_eq Q hQ hf ℓ ℓ' hag
  have hm : ∀ a b c : Bool, mulCoeff a b c ≠ 0 →
      ((if a then (1 : ℤ) else 0) + if b then 1 else 0) = if c then 1 else 0 := by decide
  refine ⟨?_, ?_⟩
  · have h1 := key fun b => if b then 1 else 0
    simp only [hm _ _ _ h0, sub_self, ite_self, add_zero] at h1
    exact h1.symm
  · have h1 := key fun _ => 1
    unfold circleExcess
    rw [h1]
    split_ifs <;> ring

/-- Along a non-zero coefficient of an edge that cuts a circle, the circles in `Q` are one more
and so are those labelled `x`, when the crossing lies in `Q`. -/
theorem excess_of_split {f : X → A} {g : X → B} {p q : X} (h : Refines g f p q)
    (hQ : ∀ u v, f u = f v → (Q u ↔ Q v)) (hg : Surjective g) {ℓ : A → Bool} {ℓ' : B → Bool}
    (h0 : edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' ≠ 0) :
    labelExcess Q g ℓ' = labelExcess Q f ℓ + (if Q p then 1 else 0) ∧
      circleExcess Q g = circleExcess Q f + if Q p then 1 else 0 := by
  unfold edgeCoeff at h0
  split_ifs at h0 with hag hpq <;> try exact absurd rfl h0
  swap
  · exact absurd h.2.1 hpq
  have key := h.sum_image_eq Q hQ hg ℓ' ℓ fun z h1 h2 => by
    have hz : f z ≠ f p := fun hc => by
      rcases (h.coarse_eq_iff z).1 hc with h' | h'
      · exact h1 h'
      · exact h2 h'
    exact (hag z hz (fun hc => hz (hc.trans h.2.1.symm))).symm
  have hΔ : ∀ a b c : Bool, comulCoeff a b c ≠ 0 →
      ((if b then (1 : ℤ) else 0) + if c then 1 else 0) = (if a then 1 else 0) + 1 := by decide
  refine ⟨?_, ?_⟩
  · have h1 := key fun b => if b then 1 else 0
    simp only [hΔ _ _ _ h0, add_sub_cancel_left] at h1
    exact h1
  · have h1 := key fun _ => 1
    unfold circleExcess
    rw [h1]
    split_ifs <;> ring

end Local

section Global

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] {R : Type*} [CommRing R] {circleOf : ∀ s, X → Circ s}
  {p q : Fin n → X}

/-- The exponent of the rescaling: the number of circles in `Q` labelled `x`, less half the sum
of the number of circles in `Q` and the number of crossings in `Q` with the 1-smoothing. -/
def signExponent (circleOf : ∀ s, X → Circ s) (p : Fin n → X) (Q : X → Prop) [DecidablePred Q]
    (x : Σ s : Fin n → Bool, Circ s → Bool) : ℤ :=
  labelExcess Q (circleOf x.1) x.2 -
    (circleExcess Q (circleOf x.1) + ∑ k, if Q (p k) ∧ x.1 k = true then 1 else 0) / 2

/-- Flipping one crossing changes the number of crossings in `Q` with the 1-smoothing by that
crossing. -/
theorem sum_height_update (P : Fin n → Prop) [DecidablePred P] (s : Fin n → Bool) (c : Fin n)
    (hc : s c = false) :
    (∑ k, if P k ∧ update s c true k = true then (1 : ℤ) else 0) =
      (∑ k, if P k ∧ s k = true then (1 : ℤ) else 0) + if P c then 1 else 0 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ c), ← Finset.add_sum_erase _ _ (mem_univ c)]
  simp only [update_self, and_true, hc, Bool.false_eq_true, and_false, if_false, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hk)]

/-- A non-zero edge map keeps the exponent; a non-zero reverse edge map raises it by one at a
crossing in `Q` and keeps it at the others. -/
theorem signExponent_of_ne_zero (hsurj : ∀ s, Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (Q : X → Prop) [DecidablePred Q]
    (hQ : ∀ s u v, circleOf s u = circleOf s v → (Q u ↔ Q v)) (c : Fin n)
    (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    (edgeEntry circleOf p q mulCoeff comulCoeff c x y ≠ 0 →
        signExponent circleOf p Q y = signExponent circleOf p Q x) ∧
      (reverseEntry circleOf p q mulCoeff comulCoeff c x y ≠ 0 →
        signExponent circleOf p Q y =
          signExponent circleOf p Q x + if Q (p c) then 1 else 0) := by
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨t, ℓ'⟩ := y
  constructor
  · intro h0
    unfold edgeEntry at h0
    split_ifs at h0 with h1 <;> try exact absurd rfl h0
    obtain ⟨hc, rfl⟩ := h1
    have hh := sum_height_update (fun k => Q (p k)) s c hc
    rcases hMS s _ c hc rfl with hr | hr
    · obtain ⟨e1, e2⟩ := excess_of_merge Q hr (hQ _) (hsurj _) h0
      simp only [signExponent, e1, e2, hh]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := excess_of_split Q hr (hQ _) (hsurj _) h0
      simp only [signExponent, e1, e2, hh]
      split_ifs <;> omega
  · intro h0
    unfold reverseEntry at h0
    split_ifs at h0 with h1 <;> try exact absurd rfl h0
    obtain ⟨hc, rfl⟩ := h1
    have hs : s = update (update s c false) c true := by rw [update_idem, ← hc, update_eq_self]
    have hh := sum_height_update (fun k => Q (p k)) (update s c false) c (update_self _ _ _)
    rw [← hs] at hh
    have hms := hMS (update s c false) s c (update_self _ _ _) hs
    rcases hms with hr | hr
    · obtain ⟨e1, e2⟩ := excess_of_split Q hr (hQ _) (hsurj _) h0
      simp only [signExponent, e1, e2, hh]
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := excess_of_merge Q hr (hQ _) (hsurj _) h0
      simp only [signExponent, e1, e2, hh]
      split_ifs <;> omega

/-- **Changing the signs of the coefficients.**  If `ε c = -1` exactly when the two points at `c`
lie in a set `Q` of whole circles, some rescaling by signs turns the deformed matrix for `a` into
that for `fun c => ε c * a c`. -/
theorem exists_units_deformedMatrix (hsurj : ∀ s, Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (Q : X → Prop) (hQ : ∀ s u v, circleOf s u = circleOf s v → (Q u ↔ Q v))
    (ε : Fin n → ℤˣ) (hε : ∀ c, Q (p c) ↔ ε c = -1) (a : Fin n → R) :
    ∃ u : (Σ s : Fin n → Bool, Circ s → Bool) → Rˣ, ∀ x y,
      (u x : R) * deformedMatrix circleOf p q a x y =
        deformedMatrix circleOf p q (fun c => ((ε c : ℤ) : R) * a c) x y * (u y : R) := by
  classical
  refine ⟨fun x => Units.map (Int.castRingHom R).toMonoidHom
    (signExponent circleOf p Q x).negOnePow, fun x y => ?_⟩
  simp only [deformedMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨hE, hR⟩ := signExponent_of_ne_zero (q := q) hsurj hMS Q hQ c x y
  simp only [deformedEntry]
  have e1 : ((signExponent circleOf p Q x).negOnePow : ℤ) *
      edgeEntry circleOf p q mulCoeff comulCoeff c x y =
      edgeEntry circleOf p q mulCoeff comulCoeff c x y *
        ((signExponent circleOf p Q y).negOnePow : ℤ) := by
    by_cases h0 : edgeEntry circleOf p q mulCoeff comulCoeff c x y = 0
    · simp [h0]
    · rw [hE h0, mul_comm]
  have e2 : ((signExponent circleOf p Q x).negOnePow : ℤ) *
      reverseEntry circleOf p q mulCoeff comulCoeff c x y =
      (ε c : ℤ) * reverseEntry circleOf p q mulCoeff comulCoeff c x y *
        ((signExponent circleOf p Q y).negOnePow : ℤ) := by
    by_cases h0 : reverseEntry circleOf p q mulCoeff comulCoeff c x y = 0
    · simp [h0]
    · rw [hR h0]
      by_cases hq : Q (p c)
      · rw [if_pos hq, (hε c).1 hq, Int.negOnePow_succ]
        push_cast
        ring
      · have h1 : ε c = 1 := (Int.units_eq_one_or (ε c)).resolve_right fun h => hq ((hε c).2 h)
        rw [if_neg hq, add_zero, h1]
        push_cast
        ring
  have f1 := congrArg (Int.cast : ℤ → R) e1
  have f2 := congrArg (Int.cast : ℤ → R) e2
  push_cast at f1 f2
  show (((signExponent circleOf p Q x).negOnePow : ℤ) : R) * _ =
    _ * (((signExponent circleOf p Q y).negOnePow : ℤ) : R)
  linear_combination (edgeSign x.1 c : R) * f1 + (edgeSign x.1 c : R) * a c * f2

end Global

end CubeCommutes

end KhovanovB

namespace Diagram

namespace PD

open KhovanovB.CubeCommutes FilteredComplex

variable {R : Type*} [CommRing R] {D : PD}

/-- A function of the crossings that is constant along the arcs is constant on the circles of
every state. -/
theorem eq_of_circleSetoid {α : Type*} (f : D.Crossing → α)
    (hf : ∀ d : D.Dart, f (D.edge d).1 = f d.1) {st : D.State} {d d' : D.Dart}
    (h : StateCircles.circleSetoid D.edge (D.smooth st) d d') : f d.1 = f d'.1 := by
  induction h with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact (hf a).symm
    · exact congrArg f (by rw [smooth]; split_ifs <;> rfl)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Two choices of signs give equivalent deformed complexes.**  On a planar code the deformed
complexes of two choices of signs, with the same weights, are filtered homotopy equivalent for
the filtration by any degree of the enhanced states. -/
theorem filteredHomotopyEquiv_deformedMatrix_signs (hD : D.IsPlanar) {s s' : D.Crossing → ℤˣ}
    (hs : ∀ d : D.Dart, s d.1 * s (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1)
    (hs' : ∀ d : D.Dart,
      s' d.1 * s' (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1)
    (v : D.Crossing → R) (deg : (Σ st : D.State, D.Circle st → Bool) → ℤ) :
    FilteredHomotopyEquiv
      (deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (fun c => ((s c : ℤ) : R) * v c)).vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ st : D.State, D.Circle st → Bool)) deg)
      (deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (fun c => ((s' c : ℤ) : R) * v c)).vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ st : D.State, D.Circle st → Bool)) deg) := by
  set ε : D.Crossing → ℤˣ := fun c => s c * s' c with hε
  have hεe : ∀ d : D.Dart, ε (D.edge d).1 = ε d.1 := signs_mul_edge hs hs'
  set Q : D.Edge → Prop := fun z => ∃ d : D.Dart, D.edgeOf d = z ∧ ε d.1 = -1 with hQdef
  have hQdart : ∀ d, Q (D.edgeOf d) ↔ ε d.1 = -1 := by
    intro d
    refine ⟨fun ⟨d', h1, h2⟩ => ?_, fun h => ⟨d, rfl, h⟩⟩
    have h3 : D.edgeSetoid d' d := Quotient.exact (Sum.inl_injective h1)
    rcases (D.edgeSetoid_iff d' d).1 h3 with h4 | h4 <;> rw [h4]
    · exact h2
    · rw [hεe, h2]
  have hQloop : ∀ l, ¬ Q (Sum.inr l) := fun l ⟨d, h, _⟩ => Sum.inl_ne_inr h
  have hQ : ∀ st u v, D.circleOf st u = D.circleOf st v → (Q u ↔ Q v) := by
    intro st u v huv
    induction u using D.edge_cases with
    | dart d =>
      induction v using D.edge_cases with
      | dart d' =>
        rw [hQdart, hQdart, eq_of_circleSetoid ε hεe
          ((D.dartCircle_eq_iff_circleSetoid st d d').1 huv)]
      | loop l => exact absurd huv (D.dartCircle_ne_loopCircle st d l)
    | loop l =>
      induction v using D.edge_cases with
      | dart d' => exact absurd huv.symm (D.dartCircle_ne_loopCircle st d' l)
      | loop l' => simp [hQloop]
  obtain ⟨u, hu⟩ := exists_units_deformedMatrix (R := R) D.circleOf_surjective
    (mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      fun st c hc => hD.circleOf_merge_or_split st c hc)
    Q hQ ε (fun c => hQdart (c, 0)) fun c => ((s c : ℤ) : R) * v c
  have hfun : (fun c => ((ε c : ℤ) : R) * (((s c : ℤ) : R) * v c)) =
      fun c => ((s' c : ℤ) : R) * v c := by
    funext c
    rcases Int.units_eq_one_or (s c) with h | h <;> simp [hε, h]
  rw [hfun] at hu
  exact filteredHomotopyEquiv_reindex _ _ (Equiv.refl _) u hu deg

end PD

end Diagram
