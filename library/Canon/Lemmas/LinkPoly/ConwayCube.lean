/-
The alternating sum of the coefficients of the Conway polynomial over a cube of crossing changes.
-/
import Canon.Lemmas.LinkPoly.ConwayParity
import Canon.Lemmas.Diagram.CrossingChanges

/-!
# The state sum of the Conway polynomial on a cube of crossing changes

Let `U` be a set of `k` crossings of an oriented diagram.  The alternating sum of the Conway
polynomials of the `2 ^ k` diagrams obtained by changing the crossings of the subsets of `U` is
computed here from the state sum `LinkPoly.conway`, without the skein relation: it has no terms
of degree less than `k`, and its coefficient of `z ^ k` is the product of the signs of the
crossings of `U` if the smoothing of all the crossings of `U` is one closed curve, and `0`
otherwise.

A state `S` with at most `k` crossings other than `U` misses a crossing `u` of `U`.  Neither the
walk along the smoothing of `S`, nor the order in which the strands arrive at the crossings of
`S`, nor the signs of these crossings change when `u` is changed, so that the contributions of
`S` to the diagrams with and without the change at `u` cancel.  For the state `U` itself the walk
is the same for all the diagrams of the cube; if it is one closed curve, exactly one diagram of
the cube makes the over strand arrive first at every crossing of `U`, and the sign of its
contribution is the product of the signs of the crossings of `U` in the given diagram.

## Main results

* `LinkPoly.conway.sum_coeff_crossingChanges`: the alternating sum of the coefficients
  `LinkPoly.conway.coeff` of degree at most `k`.
* `LinkPoly.conway.sum_crossingChanges_coeff_of_lt`,
  `LinkPoly.conway.sum_crossingChanges_coeff_card`: the coefficients of degree less than `k` and
  of degree `k` of the alternating sum of the polynomials.
-/

namespace LinkPoly

namespace conway

open Diagram PD Descent Equiv

variable {D : PD} (o : D.Orientation)

/-- The ascending states of a diagram with some crossings changed, in terms of the walk and the
strands of the diagram itself. -/
theorem asc_crossingChanges_iff (T S : Finset D.Crossing) (i₀ : D.Dart) :
    Asc ⟨D.crossingChanges T, o.crossingChanges T⟩ S i₀ ↔
      ∃ τ : D.Dart → ℕ, IsTime (walk o S) (fun d => o.out d = false) i₀ τ ∧
        ∀ i : D.Dart, o.out i = false → i.1 ∈ S →
          (if i.1 ∈ T then !D.isOver i else D.isOver i) = true → τ i < τ (partner o i) :=
  Iff.rfl

/-- Whether a state is ascending after crossing changes depends only on the changed crossings
of the state. -/
theorem asc_crossingChanges_congr {T T' S : Finset D.Crossing} (h : ∀ c ∈ S, c ∈ T ↔ c ∈ T')
    (i₀ : D.Dart) :
    Asc ⟨D.crossingChanges T, o.crossingChanges T⟩ S i₀ ↔
      Asc ⟨D.crossingChanges T', o.crossingChanges T'⟩ S i₀ := by
  rw [asc_crossingChanges_iff, asc_crossingChanges_iff]
  refine exists_congr fun τ => and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun _ => forall_congr' fun hi => ?_
  rw [if_congr (h i.1 hi) rfl rfl]

/-- The product of the signs of the crossings of a state after crossing changes depends only on
the changed crossings of the state. -/
theorem prod_sign_crossingChanges_congr {T T' S : Finset D.Crossing}
    (h : ∀ c ∈ S, c ∈ T ↔ c ∈ T') :
    ∏ c ∈ S, (D.crossingChanges T).sign (o.crossingChanges T) c =
      ∏ c ∈ S, (D.crossingChanges T').sign (o.crossingChanges T') c := by
  refine Finset.prod_congr rfl fun c hc => ?_
  rw [sign_crossingChanges, sign_crossingChanges, if_congr (h c hc) rfl rfl]

/-- The contributing states of a diagram with a crossing after crossing changes. -/
theorem contributes_crossingChanges_iff (hn : 0 < D.numCrossings) (T S : Finset D.Crossing) :
    Contributes (D.crossingChanges T) (o.crossingChanges T) S ↔
      D.loops = 0 ∧
        Asc ⟨D.crossingChanges T, o.crossingChanges T⟩ S (D.edge (start D o hn)) := by
  have hn' : 0 < (D.crossingChanges T).numCrossings := hn
  unfold Contributes
  rw [dif_pos hn']
  exact and_congr Iff.rfl (isAscending_iff_asc (o.crossingChanges T) S (out_start D o hn))

/-- A state that misses a crossing of the cube contributes nothing to the alternating sum. -/
theorem sum_powerset_crossingChanges_eq_zero (hn : 0 < D.numCrossings) {U S : Finset D.Crossing}
    {u : D.Crossing} (hu : u ∈ U) (huS : u ∉ S) :
    ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card *
      (if Contributes (D.crossingChanges T) (o.crossingChanges T) S then
        ∏ c ∈ S, (D.crossingChanges T).sign (o.crossingChanges T) c else 0) = 0 := by
  classical
  rw [← Finset.insert_erase hu, Finset.sum_powerset_insert (Finset.notMem_erase u U),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have huT : u ∉ T := fun h => Finset.notMem_erase u U (Finset.mem_powerset.1 hT h)
  have hc : ∀ c ∈ S, c ∈ insert u T ↔ c ∈ T := fun c hc => by
    rw [Finset.mem_insert]
    exact ⟨fun h => h.resolve_left fun h' => huS (h' ▸ hc), Or.inr⟩
  rw [Finset.card_insert_of_notMem huT, pow_succ, prod_sign_crossingChanges_congr o hc,
    if_congr ((contributes_crossingChanges_iff o hn _ S).trans
      ((and_congr_right fun _ => asc_crossingChanges_congr o hc _).trans
        (contributes_crossingChanges_iff o hn _ S).symm)) rfl rfl]
  ring

/-- The darts at which strands arrive carry a time for the walk exactly when the walk runs
through all of them. -/
theorem exists_isTime_walk_iff (S : Finset D.Crossing) {i₀ : D.Dart} (hi₀ : o.out i₀ = false) :
    (∃ τ : D.Dart → ℕ, IsTime (walk o S) (fun d => o.out d = false) i₀ τ) ↔
      ∀ x y : D.Dart, o.out x = false → o.out y = false → (walk o S).SameCycle x y := by
  constructor
  · rintro ⟨τ, hτ⟩ x y hx hy
    have key : ∀ z : D.Dart, o.out z = false → (walk o S).SameCycle i₀ z := by
      intro z hz
      obtain ⟨k, hk⟩ := hτ.exists_iterate (walk o S).injective
        (fun a ha => (out_walk o S a).trans ha) hz
      exact ⟨k, by rw [zpow_natCast, ← Perm.iterate_eq_pow]; exact hk⟩
    exact (key x hx).symm.trans (key y hy)
  · intro h
    refine exists_isTime (walk o S).injective fun a ha => ?_
    obtain ⟨k, -, hk⟩ := (h i₀ a hi₀ ha).exists_pow_eq'
    exact ⟨k, by rw [Perm.iterate_eq_pow]; exact hk⟩

/-- When the smoothing of the crossings of `U` is one closed curve, exactly one way of changing
crossings of `U` makes the state `U` ascending: change the crossings at which the over strand
arrives after the under strand. -/
theorem asc_crossingChanges_iff_eq_filter {U : Finset D.Crossing} {i₀ : D.Dart}
    (hi₀ : o.out i₀ = false) {τ : D.Dart → ℕ}
    (hτ : IsTime (walk o U) (fun d => o.out d = false) i₀ τ) {T : Finset D.Crossing}
    (hT : T ⊆ U) [DecidablePred fun c : D.Crossing => ∃ i : D.Dart, i.1 = c ∧ o.out i = false ∧
      D.isOver i = true ∧ τ (partner o i) < τ i] :
    Asc ⟨D.crossingChanges T, o.crossingChanges T⟩ U i₀ ↔
      T = U.filter fun c => ∃ i : D.Dart, i.1 = c ∧ o.out i = false ∧ D.isOver i = true ∧
        τ (partner o i) < τ i := by
  have hI : ∀ a : D.Dart, o.out a = false → o.out (walk o U a) = false :=
    fun a ha => (out_walk o U a).trans ha
  have h1 : Asc ⟨D.crossingChanges T, o.crossingChanges T⟩ U i₀ ↔
      ∀ i : D.Dart, o.out i = false → i.1 ∈ U →
        (if i.1 ∈ T then !D.isOver i else D.isOver i) = true → τ i < τ (partner o i) := by
    rw [asc_crossingChanges_iff]
    constructor
    · rintro ⟨τ', hτ', h⟩ i hi hiU hov
      exact (hτ'.lt_iff hτ (walk o U).injective hI hi₀ hi ((out_partner o i).trans hi)).1
        (h i hi hiU hov)
    · exact fun h => ⟨τ, hτ, h⟩
  rw [h1]
  constructor
  · intro h
    ext c
    rw [Finset.mem_filter]
    constructor
    · intro hc
      obtain ⟨a, ha, hao⟩ := exists_fst_eq_out_eq_false o c
      obtain ⟨i, hic, hio, hiov⟩ :
          ∃ i : D.Dart, i.1 = c ∧ o.out i = false ∧ D.isOver i = true := by
        cases hov : D.isOver a
        · exact ⟨partner o a, (partner_fst o a).trans ha, (out_partner o a).trans hao,
            by rw [isOver_partner, hov]; rfl⟩
        · exact ⟨a, ha, hao, hov⟩
      refine ⟨hT hc, i, hic, hio, hiov, ?_⟩
      have hp := h (partner o i) ((out_partner o i).trans hio)
        (by rw [partner_fst, hic]; exact hT hc)
        (by rw [partner_fst, hic, if_pos hc, isOver_partner, hiov]; rfl)
      rwa [partner_partner] at hp
    · rintro ⟨hcU, i, hic, hio, hiov, hlt⟩
      by_contra hc
      have := h i hio (hic ▸ hcU) (by rw [hic, if_neg hc]; exact hiov)
      omega
  · rintro rfl i hio hiU hov
    by_contra hlt
    have hne : τ i ≠ τ (partner o i) := fun h =>
      partner_ne o i (hτ.injective _ _ ((out_partner o i).trans hio) hio h.symm)
    have hlt' : τ (partner o i) < τ i := by omega
    by_cases hc : i.1 ∈ U.filter fun c => ∃ i : D.Dart, i.1 = c ∧ o.out i = false ∧
        D.isOver i = true ∧ τ (partner o i) < τ i
    · rw [if_pos hc] at hov
      obtain ⟨-, i', hi'c, hi'o, hi'ov, hi'lt⟩ := Finset.mem_filter.1 hc
      rcases eq_or_eq_partner o hi'c (hi'o.trans hio.symm) with rfl | rfl
      · rw [hi'ov] at hov
        exact absurd hov (by decide)
      · rw [partner_partner] at hi'lt
        omega
    · rw [if_neg hc] at hov
      exact hc (Finset.mem_filter.2 ⟨hiU, i, rfl, hio, hov, hlt'⟩)

/-- The contribution of the state `U` to the alternating sum over the cube of crossing changes
at the crossings of `U`. -/
theorem sum_powerset_crossingChanges_self (hn : 0 < D.numCrossings) (U : Finset D.Crossing) :
    ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card *
      (if Contributes (D.crossingChanges T) (o.crossingChanges T) U then
        ∏ c ∈ U, (D.crossingChanges T).sign (o.crossingChanges T) c else 0) =
      if D.loops = 0 ∧ ∀ x y : D.Dart, o.out x = false → o.out y = false →
        (walk o U).SameCycle x y then ∏ c ∈ U, D.sign o c else 0 := by
  classical
  have hi₀ : o.out (D.edge (start D o hn)) = false := by
    rw [o.out_edge, out_start]
    rfl
  by_cases h : D.loops = 0 ∧ ∀ x y : D.Dart, o.out x = false → o.out y = false →
      (walk o U).SameCycle x y
  · rw [if_pos h]
    obtain ⟨τ, hτ⟩ := (exists_isTime_walk_iff o U hi₀).2 h.2
    set T₀ := U.filter fun c => ∃ i : D.Dart, i.1 = c ∧ o.out i = false ∧ D.isOver i = true ∧
      τ (partner o i) < τ i with hT₀
    have hT₀U : T₀ ⊆ U := Finset.filter_subset _ _
    rw [Finset.sum_eq_single T₀]
    · rw [if_pos ((contributes_crossingChanges_iff o hn T₀ U).2
        ⟨h.1, (asc_crossingChanges_iff_eq_filter o hi₀ hτ hT₀U).2 rfl⟩)]
      have hs : ∏ c ∈ U, (D.crossingChanges T₀).sign (o.crossingChanges T₀) c =
          (-1) ^ T₀.card * ∏ c ∈ U, D.sign o c := by
        simp only [sign_crossingChanges]
        have he : ∀ c ∈ U, (if c ∈ T₀ then -D.sign o c else D.sign o c) =
            (if c ∈ T₀ then (-1 : ℤ) else 1) * D.sign o c := by
          intro c _
          split_ifs <;> simp
        rw [Finset.prod_congr rfl he, Finset.prod_mul_distrib, Finset.prod_ite_mem,
          Finset.inter_eq_right.2 hT₀U, Finset.prod_const]
      rw [hs, ← mul_assoc, ← mul_pow]
      simp
    · intro T hT hne
      rw [if_neg, mul_zero]
      intro hcon
      exact hne ((asc_crossingChanges_iff_eq_filter o hi₀ hτ (Finset.mem_powerset.1 hT)).1
        ((contributes_crossingChanges_iff o hn T U).1 hcon).2)
    · intro hnot
      exact absurd (Finset.mem_powerset.2 hT₀U) hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [if_neg, mul_zero]
    intro hcon
    obtain ⟨hl, τ, hτ, -⟩ := (contributes_crossingChanges_iff o hn T U).1 hcon
    exact h ⟨hl, (exists_isTime_walk_iff o U hi₀).1 ⟨τ, hτ⟩⟩

/-- **The Conway polynomial on a cube of crossing changes.**  Let `U` be a set of crossings of an
oriented diagram with at least one crossing, and let `m` be at most the number of crossings of
`U`.  The alternating sum, over the subsets `T` of `U`, of the coefficients of `z ^ m` of the
Conway polynomials of the diagrams with the crossings of `T` changed vanishes unless `m` is the
number of crossings of `U`, the diagram has no component without crossings and the walk along
the diagram with all the crossings of `U` smoothed runs through all the darts at which strands
arrive, that is the smoothing is one closed curve; in that case it is the product of the signs
of the crossings of `U`. -/
theorem sum_coeff_crossingChanges (D : PD) (o : D.Orientation) (hn : 0 < D.numCrossings)
    (U : Finset D.Crossing) {m : ℕ} (hm : m ≤ U.card) :
    ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card *
        coeff (D.crossingChanges T) (o.crossingChanges T) m =
      if m = U.card ∧ D.loops = 0 ∧ ∀ x y : D.Dart, o.out x = false → o.out y = false →
        (walk o U).SameCycle x y then ∏ c ∈ U, D.sign o c else 0 := by
  classical
  have hcoeff : ∀ T : Finset D.Crossing, coeff (D.crossingChanges T) (o.crossingChanges T) m =
      ∑ S ∈ (Finset.univ : Finset D.Crossing).powersetCard m,
        if Contributes (D.crossingChanges T) (o.crossingChanges T) S then
          ∏ c ∈ S, (D.crossingChanges T).sign (o.crossingChanges T) c else 0 := fun T => by
    unfold coeff
    rw [Finset.sum_filter]
  simp only [hcoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∀ S ∈ (Finset.univ : Finset D.Crossing).powersetCard m, S ≠ U →
      ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card *
        (if Contributes (D.crossingChanges T) (o.crossingChanges T) S then
          ∏ c ∈ S, (D.crossingChanges T).sign (o.crossingChanges T) c else 0) = 0 := by
    intro S hS hne
    have hcard : S.card = m := (Finset.mem_powersetCard.1 hS).2
    obtain ⟨u, hu, huS⟩ : ∃ u ∈ U, u ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.eq_of_subset_of_card_le hcon (by omega)).symm
    exact sum_powerset_crossingChanges_eq_zero o hn hu huS
  by_cases hmU : m = U.card
  · subst hmU
    rw [Finset.sum_eq_single U (fun S hS hne => hzero S hS hne)
      (fun h => absurd (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩) h),
      sum_powerset_crossingChanges_self o hn U]
    simp
  · rw [Finset.sum_eq_zero fun S hS => hzero S hS fun h => hmU
      (by rw [← h]; exact ((Finset.mem_powersetCard.1 hS).2).symm), if_neg fun h => hmU h.1]

/-- The alternating sum of the Conway polynomials over the cube of crossing changes at a set `U`
of crossings has no terms of degree below the number of crossings of `U`. -/
theorem sum_crossingChanges_coeff_of_lt {D : PD} (o : D.Orientation) (U : Finset D.Crossing)
    {j : ℕ} (hj : j < U.card) :
    ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card *
      (LinkPoly.conway (D.crossingChanges T) (o.crossingChanges T)).coeff j = 0 := by
  obtain ⟨c, -⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hj)
  simp only [coeff_conway]
  rw [sum_coeff_crossingChanges D o (Fin.pos c) U hj.le, if_neg fun h => hj.ne h.1]

/-- The coefficient of `z ^ |U|` of the alternating sum of the Conway polynomials over the cube
of crossing changes at a set `U` of crossings: the product of the signs of the crossings of `U`
if the walk along the diagram with the crossings of `U` smoothed runs through all the darts at
which strands arrive, and `0` otherwise. -/
theorem sum_crossingChanges_coeff_card {D : PD} (o : D.Orientation) (hn : 0 < D.numCrossings)
    (hl : D.loops = 0) (U : Finset D.Crossing) :
    ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card *
      (LinkPoly.conway (D.crossingChanges T) (o.crossingChanges T)).coeff U.card =
      if ∀ x y : D.Dart, o.out x = false → o.out y = false → (walk o U).SameCycle x y then
        ∏ c ∈ U, D.sign o c else 0 := by
  simp only [coeff_conway]
  rw [sum_coeff_crossingChanges D o hn U le_rfl]
  exact if_congr ⟨fun h => h.2.2, fun h => ⟨rfl, hl, h⟩⟩ rfl rfl

end conway

end LinkPoly
