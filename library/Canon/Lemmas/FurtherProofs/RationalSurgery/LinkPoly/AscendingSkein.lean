/-
The skein relation of the state sum of the Conway polynomial.
-/
import Canon.Lemmas.LinkPoly.ConwayStateSum
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.AscendingSmooth
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.KauffmanLevels

/-!
# The skein relation of the state sum of the Conway polynomial

The state sum `LinkPoly.conway.stateSum` of a planar diagram, taken from a fixed arc, satisfies
the skein relation of the Conway polynomial at every crossing `x`: the states without `x`
contribute the same to the diagram and to the diagram with `x` changed; a state with `x` that is
ascending off `x` is ascending for exactly one of the two, with opposite signs of `x`; and these
states are the ascending states of the diagram with `x` smoothed.

## Main results

* `LinkPoly.conway.stateSum_sub_switched`: the difference of the two state sums.
* `LinkPoly.conway.stateSum_skein`: the skein relation, for diagrams with at least two crossings.
* `LinkPoly.conway.stateSum_switched_of_numCrossings_eq_one`: the diagrams with one crossing.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace conway

open _root_.LinkPoly.conway
open _root_.Diagram PD FurtherProofs.RationalSurgery.Diagram.PD Descent

variable {R : Type*} [CommRing R]

/-- A sum over the sets of crossings, split into the sets without the crossing `x` and the sets
with it. -/
theorem sum_finset_split {n : ℕ} {M : Type*} [AddCommMonoid M] (x : Fin n)
    (F : Finset (Fin n) → M) :
    ∑ S : Finset (Fin n), F S = ∑ T ∈ (Finset.univ.erase x).powerset, F T +
      ∑ T ∈ (Finset.univ.erase x).powerset, F (insert x T) := by
  rw [← Finset.sum_powerset_insert (Finset.notMem_erase x _),
    Finset.insert_erase (Finset.mem_univ x), Finset.powerset_univ]

/-- The state sum of the diagram with a crossing changed, as a sum over the sets of crossings of
the diagram. -/
theorem stateSum_switched (z : R) (X : Σ D : PD, D.Orientation) (x : X.1.Crossing)
    (b : X.1.Dart) :
    stateSum z (switched X x) b = ∑ S : Finset X.1.Crossing,
      if IsAscending (switched X x).1 (switched X x).2 S b then
        ((∏ c ∈ S, (switched X x).1.sign (switched X x).2 c : ℤ) : R) * z ^ S.card else 0 :=
  rfl

/-- The ascending states, in terms of the walk on the arriving darts. -/
theorem isAscending_iff (X : Σ D : PD, D.Orientation) (S : Finset X.1.Crossing) {b : X.1.Dart}
    (hb : X.2.out b = true) : IsAscending X.1 X.2 S b ↔ Asc X S (X.1.edge b) :=
  isAscending_iff_asc X.2 S hb

/-- The ascending states of the diagram with a crossing changed, in terms of the walk on the
arriving darts. -/
theorem isAscending_switched_iff (X : Σ D : PD, D.Orientation) (x : X.1.Crossing)
    (S : Finset X.1.Crossing) {b : X.1.Dart} (hb : X.2.out b = true) :
    IsAscending (switched X x).1 (switched X x).2 S b ↔ Asc (switched X x) S (X.1.edge b) :=
  isAscending_iff_asc (switched X x).2 S hb

open Classical in
/-- **The skein relation of the state sum, first half.**  The state sums of a diagram and of the
diagram with the crossing `x` changed differ by the states that contain `x` and are ascending
off `x`: a state without `x` contributes the same to both, and a state with `x` that is
ascending off `x` is ascending for exactly one of the two, where the sign of `x` differs. -/
theorem stateSum_sub_switched (z : R) (X : Σ D : PD, D.Orientation) (x : X.1.Crossing)
    {b : X.1.Dart} (hb : X.2.out b = true) :
    stateSum z X b - stateSum z (switched X x) b =
      (X.1.sign X.2 x : R) * z * ∑ T ∈ (Finset.univ.erase x).powerset,
        if AscOff X (insert x T) x (X.1.edge b) then
          ((∏ c ∈ T, X.1.sign X.2 c : ℤ) : R) * z ^ T.card else 0 := by
  have hi₀ : X.2.out (X.1.edge b) = false := by rw [X.2.out_edge, hb]; rfl
  rw [stateSum, stateSum_switched, sum_finset_split x, sum_finset_split x, add_sub_add_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have h0 : ∑ T ∈ (Finset.univ.erase x).powerset,
      ((if IsAscending X.1 X.2 T b then
          ((∏ c ∈ T, X.1.sign X.2 c : ℤ) : R) * z ^ T.card else 0) -
        (if IsAscending (switched X x).1 (switched X x).2 T b then
          ((∏ c ∈ T, (switched X x).1.sign (switched X x).2 c : ℤ) : R) * z ^ T.card
          else 0)) = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    have hxT : x ∉ T := fun h => Finset.notMem_erase x _ (Finset.mem_powerset.1 hT h)
    have h1 : IsAscending (switched X x).1 (switched X x).2 T b ↔ IsAscending X.1 X.2 T b := by
      rw [isAscending_switched_iff X x T hb, isAscending_iff X T hb]
      exact asc_switched_iff_of_notMem hxT _
    have h2 : ∏ c ∈ T, (switched X x).1.sign (switched X x).2 c = ∏ c ∈ T, X.1.sign X.2 c :=
      Finset.prod_congr rfl fun c hc => sign_switched_of_ne X fun h => hxT (h ▸ hc)
    rw [h2, if_congr h1 rfl rfl, sub_self]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hxT : x ∉ T := fun h => Finset.notMem_erase x _ (Finset.mem_powerset.1 hT h)
  have h2 : ∏ c ∈ insert x T, (switched X x).1.sign (switched X x).2 c =
      -(X.1.sign X.2 x * ∏ c ∈ T, X.1.sign X.2 c) := by
    rw [Finset.prod_insert hxT, sign_switched_self, neg_mul]
    congr 2
    exact Finset.prod_congr rfl fun c hc => sign_switched_of_ne X fun h => hxT (h ▸ hc)
  rw [h2, Finset.prod_insert hxT, Finset.card_insert_of_notMem hxT]
  have eA := isAscending_iff X (insert x T) hb
  have eB := isAscending_switched_iff X x (insert x T) hb
  have hex := not_asc_and_asc_switched (X := X) (S := insert x T) (Finset.mem_insert_self x T) hi₀
  by_cases hA : IsAscending X.1 X.2 (insert x T) b
  · have hB : ¬ IsAscending (switched X x).1 (switched X x).2 (insert x T) b :=
      fun hB => hex ⟨eA.1 hA, eB.1 hB⟩
    rw [if_pos hA, if_neg hB, if_pos ((eA.1 hA).ascOff x)]
    push_cast
    ring
  · by_cases hB : IsAscending (switched X x).1 (switched X x).2 (insert x T) b
    · rw [if_neg hA, if_pos hB, if_pos (ascOff_of_asc_switched (eB.1 hB))]
      push_cast
      ring
    · have hC : ¬ AscOff X (insert x T) x (X.1.edge b) := fun hC =>
        hC.asc_or.elim (fun h => hA (eA.2 h)) fun h => hB (eB.2 h)
      rw [if_neg hA, if_neg hB, if_neg hC]
      ring

open Classical in
/-- **The skein relation of the state sum, second half.**  Let `p` be a dart at which a strand
arrives, and let neither of the two strands through its crossing come back to the crossing at
once.  The states with this crossing that are ascending off it are the ascending states of the
diagram with the crossing smoothed, for the walk from a suitable arc. -/
theorem exists_sum_ascOff_eq_stateSum (z : R) {D : PD} {o : D.Orientation} {p : D.Dart}
    {o' : (D.resolve p.1 (D.orientedState o p.1)).Orientation}
    (ho' : o.IsInduced p.1 (D.orientedState o p.1) o')
    (hpo : o.out p = false) (hNp : nextPass D p ≠ p)
    (hNq : nextPass D (partner o p) ≠ partner o p)
    (hN1 : nextPass D (partner o p) ≠ p) (hN2 : nextPass D p ≠ partner o p)
    {i₀ : D.Dart} (hi₀ : o.out i₀ = false) :
    ∃ b₀ : (D.resolve p.1 (D.orientedState o p.1)).Dart, o'.out b₀ = true ∧
      ∑ T ∈ (Finset.univ.erase p.1).powerset,
        (if AscOff ⟨D, o⟩ (insert p.1 T) p.1 i₀ then
          ((∏ c ∈ T, D.sign o c : ℤ) : R) * z ^ T.card else 0) =
      stateSum z ⟨D.resolve p.1 (D.orientedState o p.1), o'⟩ b₀ := by
  obtain ⟨i₀', hi⟩ := exists_resolveDart_base hpo hNp hNq hN1 hN2 hi₀
  have hi₀' : o'.out i₀' = false := by
    refine (ho'.1 i₀').trans ?_
    rw [hi]
    split_ifs
    · rw [out_nextPass, out_partner]
      exact hi₀
    · exact hi₀
  have hb₀ : o'.out ((D.resolve p.1 (D.orientedState o p.1)).edge i₀') = true := by
    rw [o'.out_edge, hi₀']
    rfl
  refine ⟨(D.resolve p.1 (D.orientedState o p.1)).edge i₀', hb₀, ?_⟩
  let g : Finset (D.resolve p.1 (D.orientedState o p.1)).Crossing → R := fun T' =>
    if IsAscending (D.resolve p.1 (D.orientedState o p.1)) o' T'
      ((D.resolve p.1 (D.orientedState o p.1)).edge i₀')
    then ((∏ c ∈ T', (D.resolve p.1 (D.orientedState o p.1)).sign o' c : ℤ) : R) * z ^ T'.card
    else 0
  have hterm : ∀ T ∈ (Finset.univ.erase p.1).powerset,
      (if AscOff ⟨D, o⟩ (insert p.1 T) p.1 i₀ then
          ((∏ c ∈ T, D.sign o c : ℤ) : R) * z ^ T.card else 0) = g (skipPreimage p.1 T) := by
    intro T hT
    have hxT : p.1 ∉ T := fun h => Finset.notMem_erase p.1 _ (Finset.mem_powerset.1 hT h)
    have e1 : skipPreimage p.1 (insert p.1 T) = skipPreimage p.1 T := by
      ext y
      rw [mem_skipPreimage, mem_skipPreimage, Finset.mem_insert]
      exact ⟨fun h => h.resolve_left (skip_ne p.1 y), Or.inr⟩
    have key := ascOff_iff_asc_resolve ho'.1 hpo hNp hNq hN1 hN2
      (Finset.mem_insert_self p.1 T) hi₀ hi
    rw [e1] at key
    have key2 := isAscending_iff_asc o' (skipPreimage p.1 T) hb₀
    rw [(D.resolve p.1 (D.orientedState o p.1)).edge_edge] at key2
    have e3 : ∏ c ∈ skipPreimage p.1 T, (D.resolve p.1 (D.orientedState o p.1)).sign o' c =
        ∏ c ∈ T, D.sign o c := by
      rw [← prod_skipPreimage hxT]
      exact Finset.prod_congr rfl fun y _ => D.sign_resolve o p.1 _ _ ho' y
    have e4 : ((∏ c ∈ T, D.sign o c : ℤ) : R) * z ^ T.card =
        ((∏ c ∈ skipPreimage p.1 T, (D.resolve p.1 (D.orientedState o p.1)).sign o' c : ℤ) : R) *
          z ^ (skipPreimage p.1 T).card := by
      rw [e3, card_skipPreimage hxT]
    by_cases h : AscOff ⟨D, o⟩ (insert p.1 T) p.1 i₀
    · rw [if_pos h]
      exact e4.trans (if_pos ((key.trans key2.symm).1 h)).symm
    · rw [if_neg h]
      exact (if_neg fun h' => h ((key.trans key2.symm).2 h')).symm
  have hU : skipPreimage p.1 (Finset.univ.erase p.1) = Finset.univ := by
    ext y
    rw [mem_skipPreimage, Finset.mem_erase]
    exact ⟨fun _ => Finset.mem_univ _, fun _ => ⟨skip_ne p.1 y, Finset.mem_univ _⟩⟩
  refine (Finset.sum_congr rfl hterm).trans ?_
  refine (sum_powerset_skipPreimage (Finset.notMem_erase p.1 Finset.univ) g).trans ?_
  rw [hU, Finset.powerset_univ]
  unfold stateSum
  exact Finset.sum_congr rfl fun T' _ => rfl

open Classical in
/-- If one of the two strands through the crossing of the arriving dart `p` comes back at once to
the other one, no state with this crossing is ascending off it. -/
theorem sum_ascOff_eq_zero (z : R) (X : Σ D : PD, D.Orientation) {p : X.1.Dart}
    (hpo : X.2.out p = false) (i₀ : X.1.Dart)
    (hN : ¬ (nextPass X.1 (partner X.2 p) ≠ p ∧ nextPass X.1 p ≠ partner X.2 p)) :
    ∑ T ∈ (Finset.univ.erase p.1).powerset,
      (if AscOff X (insert p.1 T) p.1 i₀ then
        ((∏ c ∈ T, X.1.sign X.2 c : ℤ) : R) * z ^ T.card else 0) = 0 :=
  Finset.sum_eq_zero fun _ _ =>
    if_neg fun h => hN (h.nextPass_ne (Finset.mem_insert_self _ _) hpo)

/-- In a planar diagram no strand comes back at once to the passage it has left. -/
theorem nextPass_ne_of_isPlanar {D : PD} (hD : D.IsPlanar) (d : D.Dart) : nextPass D d ≠ d :=
  fun h => hD.edge_ne_opp (D.opp d) (by rw [D.opp_opp]; exact h)

/-- **The skein relation of the state sum of the Conway polynomial.**  For a planar diagram
without free circles and with at least two crossings, the state sum from an arc is the state sum
of the diagram with the crossing `x` changed, from the same arc, plus the sign of `x` times `z`
times the state sum of the diagram with `x` smoothed, from a suitable arc; the last term is
absent when the smoothing splits off a circle without crossings. -/
theorem stateSum_skein (z : R) (X : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar)
    (x : X.1.Crossing) (b : X.1.Dart) (hb : X.2.out b = true) (hl : X.1.loops = 0)
    (hn : 2 ≤ X.1.numCrossings) :
    ∃ b₀ : (smoothed X x).1.Dart, (smoothed X x).2.out b₀ = true ∧
      stateSum z X b = stateSum z (switched X x) b + (X.1.sign X.2 x : R) * z *
        (if (smoothed X x).1.loops = 0 then stateSum z (smoothed X x) b₀ else 0) := by
  classical
  obtain ⟨p, rfl, hpo, -⟩ := exists_arriving_over X.2 x
  have hi₀ : X.2.out (X.1.edge b) = false := by rw [X.2.out_edge, hb]; rfl
  have hNp : nextPass X.1 p ≠ p := nextPass_ne_of_isPlanar hX p
  have hNq : nextPass X.1 (partner X.2 p) ≠ partner X.2 p := nextPass_ne_of_isPlanar hX _
  have hqo : X.2.out (partner X.2 p) = false := (out_partner X.2 p).trans hpo
  have hsub := stateSum_sub_switched z X p.1 hb
  have hloops : (smoothed X p.1).1.loops =
      (if nextPass X.1 (partner X.2 p) = p then 1 else 0) +
        (if nextPass X.1 p = partner X.2 p then 1 else 0) := by
    have h := resolveLoops_orientedState_of_out X.2 (p := p) (q := partner X.2 p)
      (partner_ne X.2 p).symm (partner_fst X.2 p) hpo hqo hNp
    show X.1.loops + X.1.resolveLoops p.1 (X.1.orientedState X.2 p.1) = _
    rw [hl, zero_add, h]
  by_cases hN : nextPass X.1 (partner X.2 p) ≠ p ∧ nextPass X.1 p ≠ partner X.2 p
  · obtain ⟨b₀, hb₀, hsum⟩ := exists_sum_ascOff_eq_stateSum z (o' := (smoothed X p.1).2)
      (isInduced_smoothed X p.1) hpo hNp hNq hN.1 hN.2 hi₀
    have hsum' : ∑ T ∈ (Finset.univ.erase p.1).powerset,
        (if AscOff X (insert p.1 T) p.1 (X.1.edge b) then
          ((∏ c ∈ T, X.1.sign X.2 c : ℤ) : R) * z ^ T.card else 0) =
        stateSum z (smoothed X p.1) b₀ := hsum
    refine ⟨b₀, hb₀, ?_⟩
    rw [if_pos (by rw [hloops, if_neg hN.1, if_neg hN.2])]
    rw [hsum'] at hsub
    exact eq_add_of_sub_eq' hsub
  · have hn' : 0 < (smoothed X p.1).1.numCrossings := by
      have := numCrossings_smoothed_add_one X p.1
      omega
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : (smoothed X p.1).1.Dart, (smoothed X p.1).2.out b₀ = true := by
      by_cases h : (smoothed X p.1).2.out (⟨0, hn'⟩, 0) = true
      · exact ⟨_, h⟩
      · refine ⟨(smoothed X p.1).1.opp (⟨0, hn'⟩, 0), ?_⟩
        rw [(smoothed X p.1).2.out_opp]
        simpa using h
    have hne : (smoothed X p.1).1.loops ≠ 0 := by
      rw [hloops]
      by_cases h1 : nextPass X.1 (partner X.2 p) = p
      · rw [if_pos h1]
        omega
      · by_cases h2 : nextPass X.1 p = partner X.2 p
        · rw [if_pos h2]
          omega
        · exact absurd ⟨h1, h2⟩ hN
    refine ⟨b₀, hb₀, ?_⟩
    rw [if_neg hne, mul_zero, add_zero]
    rw [sum_ascOff_eq_zero z X hpo _ hN, mul_zero] at hsub
    exact sub_eq_zero.1 hsub

/-- **The state sum of a planar diagram with one crossing** does not see a change of the
crossing: no state with the crossing is ascending, since its smoothing is not a single curve. -/
theorem stateSum_switched_of_numCrossings_eq_one (z : R) (X : Σ D : PD, D.Orientation)
    (hX : X.1.IsPlanar) (x : X.1.Crossing) (b : X.1.Dart) (hb : X.2.out b = true)
    (hn : X.1.numCrossings = 1) : stateSum z (switched X x) b = stateSum z X b := by
  classical
  obtain ⟨p, rfl, hpo, -⟩ := exists_arriving_over X.2 x
  have hNq : nextPass X.1 (partner X.2 p) ≠ partner X.2 p := nextPass_ne_of_isPlanar hX _
  have hsub := stateSum_sub_switched z X p.1 hb
  rw [sum_ascOff_eq_zero z X hpo _ ?_, mul_zero] at hsub
  · exact (sub_eq_zero.1 hsub).symm
  · rintro ⟨h1, -⟩
    have hc : (nextPass X.1 (partner X.2 p)).1 = p.1 :=
      Fin.ext (by have := (nextPass X.1 (partner X.2 p)).1.2; have := p.1.2; omega)
    rcases eq_or_eq_partner X.2 hc ((out_nextPass X.2 _).trans (out_partner X.2 p)) with h | h
    · exact h1 h
    · exact hNq h

end conway

end FurtherProofs.RationalSurgery.LinkPoly
