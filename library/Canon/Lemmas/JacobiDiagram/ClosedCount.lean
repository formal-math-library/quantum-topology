import Canon.Lemmas.JacobiDiagram.CircleTripod

/-!
# Counting half-edges of closed Jacobi diagrams

The numbers of half-edges of a Jacobi diagram at its trivalent vertices and at its univalent
vertices are kept by isomorphisms. In a triple `S`, `T`, `U` of the STU relation the diagram `T`
has the half-edges of `S` without the three at the resolved vertex and with one more foot, and
`U` has the half-edges of `T`. Hence the three diagrams have the same degree, and a weight that
vanishes on the diagrams with a trivalent vertex and depends only on the number of feet
otherwise is killed by the relators of the space of closed diagrams.

The file also holds a tripod on the circle whose two resolutions are the chord diagrams with two
nested and with two crossing chords, and a diagram with a looped vertex, whose two resolutions
coincide.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- The number of half-edges of a diagram at its trivalent vertices. -/
def innerCard (D : JacobiDiagram X Y) : ℕ :=
  (D.ends.filter (·.isInner)).card

/-- The number of half-edges of a diagram at its univalent vertices: its legs and its feet. -/
def outerCard (D : JacobiDiagram X Y) : ℕ :=
  (D.ends.filter (!·.isInner)).card

/-- The degree is half the number of vertices: a third of the half-edges at trivalent vertices
plus the half-edges at univalent vertices, halved. -/
theorem degree_eq_innerCard_outerCard (D : JacobiDiagram X Y) :
    D.degree = (D.innerCard / 3 + D.outerCard) / 2 :=
  rfl

/-- A diagram has no half-edge exactly when it has none at trivalent vertices and none at
univalent vertices. -/
theorem ends_eq_empty_iff_card (D : JacobiDiagram X Y) :
    D.ends = ∅ ↔ D.innerCard = 0 ∧ D.outerCard = 0 := by
  constructor
  · intro h
    rw [innerCard, outerCard, h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [innerCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
    rw [outerCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h2
    refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    cases hin : e.isInner
    · exact h2 he (by rw [hin]; rfl)
    · exact h1 he hin

/-- A half-edge moved by the pairing is a half-edge of the diagram. -/
theorem mem_ends_of_pair_ne_self (D : JacobiDiagram X Y) {e : HalfEdge X Y} (h : D.pair e ≠ e) :
    e ∈ D.ends :=
  by_contra fun hn => h ((D.pair_eq_self e).2 hn)

/-- The partner of a half-edge of a diagram is a half-edge of the diagram. -/
theorem pair_mem_ends_of_mem (D : JacobiDiagram X Y) {e : HalfEdge X Y} (he : e ∈ D.ends) :
    D.pair e ∈ D.ends := by
  by_contra hn
  have h2 := (D.pair_eq_self (D.pair e)).2 hn
  rw [D.pair_pair] at h2
  exact (D.pair_eq_self e).not_left.2 he h2.symm

/-- The number of half-edges of a diagram is even. -/
theorem even_card_ends (D : JacobiDiagram X Y) : Even D.ends.card := by
  have h := Finset.sum_involution (s := D.ends) (f := fun _ => (1 : ZMod 2))
    (fun e _ => D.pair e) (fun _ _ => by decide)
    (fun e he _ => (D.pair_eq_self e).not_left.2 he)
    (fun e he => D.pair_mem_ends_of_mem he) (fun e _ => D.pair_pair e)
  rw [Finset.sum_const, nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- The number of half-edges at trivalent vertices is a multiple of `3`. -/
theorem three_dvd_card_filter_isInner (D : JacobiDiagram X Y) :
    3 ∣ (D.ends.filter fun e => e.isInner = true).card := by
  classical
  let vertex : HalfEdge X Y → ℕ := fun e => match e with
    | .inner v _ => v
    | _ => 0
  rw [Finset.card_eq_sum_card_fiberwise (f := vertex)
    (t := (D.ends.filter fun e => e.isInner = true).image vertex)
    fun e he => Finset.mem_image_of_mem vertex he]
  refine Finset.dvd_sum fun v hv => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨he, hin⟩ := Finset.mem_filter.1 he
  obtain ⟨w, k, rfl⟩ : ∃ w k, e = HalfEdge.inner w k := by
    cases e with
    | inner w k => exact ⟨w, k, rfl⟩
    | leg y n => cases hin
    | foot j t => cases hin
  have hfib : ((D.ends.filter fun e => e.isInner = true).filter fun e => vertex e = w) =
      Finset.univ.image fun k' : Fin 3 => (HalfEdge.inner w k' : HalfEdge X Y) := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, hin'⟩, hv'⟩
      cases e' with
      | inner w' k' => exact ⟨k', by rw [show w' = w from hv']⟩
      | leg y n => cases hin'
      | foot j t => cases hin'
    · rintro ⟨k', rfl⟩
      exact ⟨⟨D.inner_mem w k k' he, rfl⟩, rfl⟩
  change 3 ∣ ((D.ends.filter fun e => e.isInner = true).filter fun e => vertex e = w).card
  rw [hfib, Finset.card_image_of_injective _ fun a b hab => (HalfEdge.inner.inj hab).2]
  rfl

/-- A diagram of degree `0` has no half-edge. -/
theorem ends_eq_empty_of_degree_eq_zero {D : JacobiDiagram X Y} (h : D.degree = 0) :
    D.ends = ∅ := by
  have hsum := Finset.card_filter_add_card_filter_not (s := D.ends) (fun e => e.isInner = true)
  unfold degree at h
  have h2 : (D.ends.filter fun e => ¬ e.isInner = true) =
      D.ends.filter fun e => (!e.isInner) = true := by
    refine Finset.filter_congr fun e _ => ?_
    cases e.isInner <;> simp
  rw [h2] at hsum
  obtain ⟨m, hm⟩ := D.three_dvd_card_filter_isInner
  obtain ⟨c, hc⟩ := D.even_card_ends
  rw [← Finset.card_eq_zero]
  omega

/-- A relabelling carries the half-edges of the first diagram onto those of the second. -/
theorem IsRelabel.ends_eq_map {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') : D'.ends = D.ends.map σ.toEmbedding := by
  ext e
  have he := h (σ.symm e)
  rw [Equiv.apply_symm_apply] at he
  rw [Finset.mem_map_equiv, ← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, he,
    Equiv.eq_symm_apply]

/-- A relabelling that keeps the kind of every half-edge keeps the two numbers of half-edges. -/
theorem IsRelabel.card_eq {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hσ : ∀ e, (σ e).isInner = e.isInner) :
    D'.innerCard = D.innerCard ∧ D'.outerCard = D.outerCard := by
  simp only [innerCard, outerCard, h.ends_eq_map, Finset.filter_map, Finset.card_map,
    Function.comp_def, Equiv.coe_toEmbedding, hσ, and_self]

/-- Isomorphic diagrams have the same numbers of half-edges at trivalent and at univalent
vertices. -/
theorem IsIso.card_eq {D D' : JacobiDiagram X Y} (h : IsIso D D') :
    D'.innerCard = D.innerCard ∧ D'.outerCard = D.outerCard := by
  obtain ⟨σ, hσ, hv, hl, φ, hf, -, -⟩ := h
  refine hσ.card_eq ?_
  rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
  · obtain ⟨w, r, hw⟩ := hv v
    rw [hw]
    rfl
  · obtain ⟨m, hm⟩ := hl y n
    rw [hm]
    rfl
  · rw [hf]
    rfl

/-- Isomorphic diagrams have the same degree. -/
theorem IsIso.degree_eq {D D' : JacobiDiagram X Y} (h : IsIso D D') : D'.degree = D.degree := by
  rw [degree_eq_innerCard_outerCard, degree_eq_innerCard_outerCard, h.card_eq.1, h.card_eq.2]

open Classical in
/-- The half-edges of the diagrams `T` and `U` of a triple of the STU relation: those of `S`
that are not at the resolved vertex `v`, and one foot more; the vertex `v` is a vertex of `S` and
the new foot is not a half-edge of `S`. -/
theorem IsSTU.exists_ends {S T U : JacobiDiagram X Y} (h : IsSTU S T U) :
    ∃ v j t', HalfEdge.inner v 0 ∈ S.ends ∧ HalfEdge.foot j t' ∉ S.ends ∧
      (∀ e, e ∈ T.ends ↔ e = .foot j t' ∨ (e ∈ S.ends ∧ ∀ k, e ≠ .inner v k)) ∧
      U.ends = T.ends := by
  obtain ⟨v, j, t, t', htt, hS0, hgap, hrel, hT⟩ := h
  have hv0 : HalfEdge.inner v 0 ∈ S.ends :=
    S.mem_ends_of_pair_ne_self (by rw [hS0]; exact fun h => by cases h)
  have hSt : S.pair (.foot j t) = .inner v 0 := by rw [← hS0, S.pair_pair]
  have ht : HalfEdge.foot j t ∈ S.ends :=
    S.mem_ends_of_pair_ne_self (by rw [hSt]; exact fun h => by cases h)
  have ht' : HalfEdge.foot j t' ∉ S.ends := hgap t' htt le_rfl
  have hft : (HalfEdge.foot j t : HalfEdge X Y) ≠ .foot j t' := fun e =>
    (ne_of_lt htt) (HalfEdge.foot.inj e).2
  have ha : S.pair (.inner v 1) ∈ S.ends := S.pair_mem_ends_of_mem (S.inner_mem v 0 1 hv0)
  have hb : S.pair (.inner v 2) ∈ S.ends := S.pair_mem_ends_of_mem (S.inner_mem v 0 2 hv0)
  have hat : S.pair (.inner v 1) ≠ .foot j t := fun e => by
    have h1 := congrArg S.pair e
    rw [S.pair_pair, hSt] at h1
    exact absurd (HalfEdge.inner.inj h1).2 (by decide)
  have hbt : S.pair (.inner v 2) ≠ .foot j t := fun e => by
    have h1 := congrArg S.pair e
    rw [S.pair_pair, hSt] at h1
    exact absurd (HalfEdge.inner.inj h1).2 (by decide)
  have hT1 : T.pair (.foot j t) ≠ .foot j t := by
    rw [hT, if_pos rfl]
    split_ifs
    · exact hft.symm
    · exact hbt
  have hT2 : T.pair (.foot j t') ≠ .foot j t' := by
    rw [hT, if_neg hft.symm, if_pos rfl]
    split_ifs
    · exact hft
    · exact fun e => ht' (e ▸ ha)
  have hmem : ∀ e, e ∈ T.ends ↔ e = .foot j t' ∨ (e ∈ S.ends ∧ ∀ k, e ≠ .inner v k) := by
    intro e
    by_cases h1 : e = .foot j t
    · subst h1
      exact iff_of_true (T.mem_ends_of_pair_ne_self hT1) (Or.inr ⟨ht, fun k h => by cases h⟩)
    by_cases h2 : e = .foot j t'
    · subst h2
      exact iff_of_true (T.mem_ends_of_pair_ne_self hT2) (Or.inl rfl)
    by_cases h3 : ∃ k, e = .inner v k
    · have hp : T.pair e = e := by rw [hT, if_neg h1, if_neg h2, if_pos h3]
      refine iff_of_false ((T.pair_eq_self e).1 hp) ?_
      rintro (h | ⟨-, h⟩)
      · exact h2 h
      · obtain ⟨k, rfl⟩ := h3
        exact h k rfl
    have h3' : ∀ k, e ≠ .inner v k := fun k hk => h3 ⟨k, hk⟩
    by_cases h4 : e = S.pair (.inner v 1)
    · have hp : T.pair e = .foot j t' := by
        rw [hT, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
      exact iff_of_true (T.mem_ends_of_pair_ne_self (by rw [hp]; exact Ne.symm h2))
        (Or.inr ⟨h4 ▸ ha, h3'⟩)
    by_cases h5 : e = S.pair (.inner v 2)
    · have hp : T.pair e = .foot j t := by
        rw [hT, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
      exact iff_of_true (T.mem_ends_of_pair_ne_self (by rw [hp]; exact Ne.symm h1))
        (Or.inr ⟨h5 ▸ hb, h3'⟩)
    have hp : T.pair e = S.pair e := by
      rw [hT, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    rw [← not_iff_not, ← T.pair_eq_self, hp, S.pair_eq_self]
    exact ⟨fun hn h => h.elim h2 fun h' => hn h'.1, fun hn h => hn (Or.inr ⟨h, h3'⟩)⟩
  refine ⟨v, j, t', hv0, ht', hmem, ?_⟩
  have hmt : HalfEdge.foot j t ∈ T.ends := T.mem_ends_of_pair_ne_self hT1
  have hmt' : HalfEdge.foot j t' ∈ T.ends := T.mem_ends_of_pair_ne_self hT2
  rw [hrel.ends_eq_map]
  ext e
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases h1 : e = .foot j t
  · subst h1
    rw [Equiv.swap_apply_left]
    exact iff_of_true hmt' hmt
  by_cases h2 : e = .foot j t'
  · subst h2
    rw [Equiv.swap_apply_right]
    exact iff_of_true hmt hmt'
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- In a triple of the STU relation, `S` has three more half-edges at trivalent vertices than
`T` and one half-edge less at univalent vertices, and `U` has as many of each kind as `T`. -/
theorem IsSTU.card_eq {S T U : JacobiDiagram X Y} (h : IsSTU S T U) :
    S.innerCard = T.innerCard + 3 ∧ T.outerCard = S.outerCard + 1 ∧
      U.innerCard = T.innerCard ∧ U.outerCard = T.outerCard := by
  classical
  obtain ⟨v, j, t', hv0, ht', hmem, hU⟩ := h.exists_ends
  refine ⟨?_, ?_, by rw [innerCard, innerCard, hU], by rw [outerCard, outerCard, hU]⟩
  · have hV : (Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y)) ⊆
        S.ends.filter (·.isInner) := by
      intro e he
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
      exact Finset.mem_filter.2 ⟨S.inner_mem v 0 k hv0, rfl⟩
    have hcard : (Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y)).card =
        3 := by
      rw [Finset.card_image_of_injective _ fun a b hab => (HalfEdge.inner.inj hab).2]
      rfl
    have hT : T.ends.filter (·.isInner) = S.ends.filter (·.isInner) \
        Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        hmem e, not_exists]
      constructor
      · rintro ⟨rfl | ⟨he, hk⟩, hin⟩
        · cases hin
        · exact ⟨⟨he, hin⟩, fun k hk' => hk k hk'.symm⟩
      · rintro ⟨⟨he, hin⟩, hk⟩
        exact ⟨Or.inr ⟨he, fun k hk' => hk k hk'.symm⟩, hin⟩
    have := Finset.card_sdiff_add_card_eq_card hV
    rw [innerCard, innerCard, hT]
    omega
  · have hT : T.ends.filter (!·.isInner) =
        insert (HalfEdge.foot j t') (S.ends.filter (!·.isInner)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, hmem e]
      constructor
      · rintro ⟨h | ⟨he, -⟩, hin⟩
        · exact Or.inl h
        · exact Or.inr ⟨he, hin⟩
      · rintro (rfl | ⟨he, hin⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · refine ⟨Or.inr ⟨he, ?_⟩, hin⟩
          rintro k rfl
          cases hin
    rw [outerCard, outerCard, hT, Finset.card_insert_of_notMem fun h =>
      ht' (Finset.mem_filter.1 h).1]

/-- The three diagrams of a triple of the STU relation have the same degree. -/
theorem IsSTU.degree_eq {S T U : JacobiDiagram X Y} (h : IsSTU S T U) :
    T.degree = S.degree ∧ U.degree = S.degree := by
  obtain ⟨h1, h2, h3, h4⟩ := h.card_eq
  simp only [degree_eq_innerCard_outerCard, h3, h4]
  omega

variable {R : Type*} [CommRing R]

/-- The weight of a diagram given by a function `c` of the number of feet: `c` of the number of
half-edges if the diagram has no trivalent vertex, and `0` if it has one. -/
def chordWeight (c : ℕ → R) (D : JacobiDiagram X Y) : R :=
  if D.innerCard = 0 then c D.outerCard else 0

/-- A chord weight kills the relators of the space of closed diagrams: the differences of
isomorphic diagrams and the combinations `S - T + U` of the STU relation. -/
theorem Relator.linearCombination_chordWeight (c : ℕ → R) {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R false r) : Finsupp.linearCombination R (chordWeight c) r = 0 := by
  cases hr with
  | iso h =>
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, chordWeight, h.card_eq.1,
      h.card_eq.2, sub_self]
  | as h _ => cases h
  | ihx h _ => cases h
  | @stu S T U h =>
    obtain ⟨h1, -, h3, h4⟩ := h.card_eq
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, chordWeight, h3, h4]
    rw [if_neg (show ¬ S.innerCard = 0 by omega), zero_sub, neg_add_cancel]

/-- The linear functional on the space of closed diagrams modulo the STU relation that a chord
weight induces. -/
def closedChordFunctional (R : Type*) [CommRing R] (c : ℕ → R) :
    ((NamedChineseCharacterDiagram →₀ R) ⧸ Submodule.span R
      {r : NamedChineseCharacterDiagram →₀ R | Relator R false (r.mapDomain Subtype.val)}) →ₗ[R]
        R :=
  Submodule.liftQ _
    (Finsupp.linearCombination R fun D : NamedChineseCharacterDiagram => chordWeight c D.1)
    (Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 (by
      have h0 := Relator.linearCombination_chordWeight c hr
      rwa [Finsupp.linearCombination_mapDomain] at h0))

/-- The functional induced by a chord weight takes the class of a diagram to its weight. -/
theorem closedChordFunctional_mk (c : ℕ → R) (D : NamedChineseCharacterDiagram) :
    closedChordFunctional R c (Submodule.Quotient.mk (.single D 1)) = chordWeight c D.1 := by
  rw [closedChordFunctional, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- The part of degree `n` of a formal combination of closed diagrams. -/
def degreeComponent (R : Type*) [CommRing R] (n : ℕ) :
    (NamedChineseCharacterDiagram →₀ R) →ₗ[R] NamedChineseCharacterDiagram →₀ R :=
  Finsupp.linearCombination R fun D => if D.1.degree = n then Finsupp.single D 1 else 0

/-- The part of degree `n` of a relator is the relator or zero. -/
theorem Relator.degreePart_eq {r : JacobiDiagram X Y →₀ R} (hr : Relator R false r) (n : ℕ) :
    Finsupp.linearCombination R
        (fun D : JacobiDiagram X Y => if D.degree = n then Finsupp.single D (1 : R) else 0) r =
      r ∨ Finsupp.linearCombination R
        (fun D : JacobiDiagram X Y => if D.degree = n then Finsupp.single D (1 : R) else 0) r =
      0 := by
  cases hr with
  | @iso D D' h =>
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, h.degree_eq]
    by_cases hn : D.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, sub_self])
  | as h _ => cases h
  | ihx h _ => cases h
  | @stu S T U h =>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, h.degree_eq.1,
      h.degree_eq.2]
    by_cases hn : S.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, if_neg hn, sub_self, zero_add])

/-- Taking the part of degree `n` keeps the span of the relators of closed diagrams. -/
theorem span_relator_le_comap_degreeComponent (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R {r : NamedChineseCharacterDiagram →₀ R |
        Relator R false (r.mapDomain Subtype.val)} ≤
      (Submodule.span R {r : NamedChineseCharacterDiagram →₀ R |
        Relator R false (r.mapDomain Subtype.val)}).comap (degreeComponent R n) := by
  refine Submodule.span_le.2 fun r hr => ?_
  have hcomm : (Finsupp.lmapDomain R R Subtype.val) ∘ₗ degreeComponent R n =
      (Finsupp.linearCombination R fun D : JacobiDiagram _ Empty =>
        if D.degree = n then Finsupp.single D (1 : R) else 0) ∘ₗ
          Finsupp.lmapDomain R R Subtype.val := by
    refine Finsupp.lhom_ext fun D b => ?_
    simp only [LinearMap.comp_apply, degreeComponent, Finsupp.lmapDomain_apply,
      Finsupp.linearCombination_single, Finsupp.mapDomain_single]
    split_ifs
    · rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
    · rw [smul_zero, Finsupp.mapDomain_zero, smul_zero]
  have hc := LinearMap.congr_fun hcomm r
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply] at hc
  rcases Relator.degreePart_eq (R := R) hr n with h | h
  · rw [h] at hc
    exact Submodule.subset_span (show Relator R false _ from hc ▸ hr)
  · rw [h] at hc
    have h0 : degreeComponent R n r = 0 :=
      Finsupp.mapDomain_injective Subtype.val_injective (by rw [hc, Finsupp.mapDomain_zero])
    rw [SetLike.mem_coe, Submodule.mem_comap, h0]
    exact Submodule.zero_mem _

/-- The projection of the space of closed diagrams modulo the STU relation onto its part of
degree `n`. -/
def closedDegreeProjection (R : Type*) [CommRing R] (n : ℕ) :
    ((NamedChineseCharacterDiagram →₀ R) ⧸ Submodule.span R
      {r : NamedChineseCharacterDiagram →₀ R | Relator R false (r.mapDomain Subtype.val)}) →ₗ[R]
        ((NamedChineseCharacterDiagram →₀ R) ⧸ Submodule.span R
      {r : NamedChineseCharacterDiagram →₀ R | Relator R false (r.mapDomain Subtype.val)}) :=
  Submodule.mapQ _ _ (degreeComponent R n) (span_relator_le_comap_degreeComponent R n)

/-- The projection onto the part of degree `n` keeps the class of a diagram of degree `n` and
kills the class of a diagram of another degree. -/
theorem closedDegreeProjection_mk (n : ℕ) (D : NamedChineseCharacterDiagram) :
    closedDegreeProjection R n (Submodule.Quotient.mk (.single D 1)) =
      if D.1.degree = n then Submodule.Quotient.mk (.single D 1) else 0 := by
  rw [closedDegreeProjection, Submodule.mapQ_apply, degreeComponent,
    Finsupp.linearCombination_single, one_smul]
  split_ifs
  · rfl
  · rfl

/-- The permutation of the half-edges that moves the feet along every component of the skeleton
by a permutation of the positions and fixes every other half-edge. -/
def footReindex (φ : Equiv.Perm ℕ) : Equiv.Perm (HalfEdge X Y) where
  toFun
    | .foot j t => .foot j (φ t)
    | e => e
  invFun
    | .foot j t => .foot j (φ.symm t)
    | e => e
  left_inv := by rintro (_ | _ | _) <;> simp
  right_inv := by rintro (_ | _ | _) <;> simp

end JacobiDiagram

namespace LinearChordDiagram

variable {X : TangleSkeleton}

/-- Two nested chords: the endpoints `0, 3` are joined, and so are the endpoints `1, 2`. -/
def nestedChords : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then 3 - i else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- Two crossing chords: the endpoints `0, 2` are joined, and so are the endpoints `1, 3`. -/
def crossedChords : LinearChordDiagram where
  degree := 2
  pair i := if i < 2 then i + 2 else if i < 4 then i - 2 else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- Every half-edge of a chord diagram on a component of the skeleton is a foot, so the diagram
is connected to the skeleton. -/
theorem isBoundaryConnected_toJacobiDiagram (C : LinearChordDiagram)
    (j : Fin X.circles ⊕ Fin X.arcs) : (C.toJacobiDiagram j).IsBoundaryConnected :=
  fun e he => ⟨e, by
    simp only [toJacobiDiagram, Finset.mem_image] at he
    obtain ⟨t, -, rfl⟩ := he
    rfl, .refl⟩

/-- A chord diagram has no half-edge at a trivalent vertex. -/
theorem innerCard_toJacobiDiagram (C : LinearChordDiagram) (j : Fin X.circles ⊕ Fin X.arcs) :
    (C.toJacobiDiagram j).innerCard = 0 := by
  rw [JacobiDiagram.innerCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  simp only [toJacobiDiagram, Finset.mem_image] at he
  obtain ⟨t, -, rfl⟩ := he
  exact Bool.false_ne_true

/-- A chord diagram with `n` chords has `2 n` feet. -/
theorem outerCard_toJacobiDiagram (C : LinearChordDiagram) (j : Fin X.circles ⊕ Fin X.arcs) :
    (C.toJacobiDiagram j).outerCard = 2 * C.degree := by
  rw [JacobiDiagram.outerCard, Finset.filter_true_of_mem]
  · show ((Finset.range (2 * C.degree)).image (HalfEdge.foot j)).card = _
    rw [Finset.card_image_of_injective _ fun a b h => (HalfEdge.foot.inj h).2, Finset.card_range]
  · intro e he
    simp only [toJacobiDiagram, Finset.mem_image] at he
    obtain ⟨t, -, rfl⟩ := he
    rfl

/-- The degree of the Jacobi diagram of a chord diagram is its number of chords. -/
theorem degree_toJacobiDiagram (C : LinearChordDiagram) (j : Fin X.circles ⊕ Fin X.arcs) :
    (C.toJacobiDiagram j).degree = C.degree := by
  rw [JacobiDiagram.degree_eq_innerCard_outerCard, innerCard_toJacobiDiagram,
    outerCard_toJacobiDiagram]
  omega

/-- The chord weight of a chord diagram with `n` chords is the value of the weight at `2 n`. -/
theorem chordWeight_toJacobiDiagram {R : Type*} [CommRing R] (c : ℕ → R) (C : LinearChordDiagram)
    (j : Fin X.circles ⊕ Fin X.arcs) :
    JacobiDiagram.chordWeight c (C.toJacobiDiagram j) = c (2 * C.degree) := by
  rw [JacobiDiagram.chordWeight, if_pos (innerCard_toJacobiDiagram C j), outerCard_toJacobiDiagram]

end LinearChordDiagram

namespace JacobiDiagram

/-- The pairing of a tripod on the circle that leaves the position `1` of the Wilson loop free:
the slots `0, 1, 2` of the vertex `0` are joined to the feet at the positions `0, 2, 3`. -/
def stuTripodPair (e : HalfEdge WilsonLoop Empty) : HalfEdge WilsonLoop Empty :=
  if e = .inner 0 0 then .foot WilsonLoop.circle 0 else
  if e = .foot WilsonLoop.circle 0 then .inner 0 0 else
  if e = .inner 0 1 then .foot WilsonLoop.circle 2 else
  if e = .foot WilsonLoop.circle 2 then .inner 0 1 else
  if e = .inner 0 2 then .foot WilsonLoop.circle 3 else
  if e = .foot WilsonLoop.circle 3 then .inner 0 2 else e

/-- A tripod on the circle that leaves the position `1` of the Wilson loop free: the vertex `0`
is joined through its slot `0` to the foot at the position `0`, through its slot `1` (the right
edge) to the foot at the position `2`, and through its slot `2` (the left edge) to the foot at
the position `3`. -/
def stuTripod : JacobiDiagram WilsonLoop Empty where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .foot WilsonLoop.circle 0,
    .foot WilsonLoop.circle 2, .foot WilsonLoop.circle 3}
  pair := stuTripodPair
  pair_pair e := by
    rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · fin_cases k <;> simp [stuTripodPair]
    · simp [stuTripodPair]
    · exact y.elim
    all_goals obtain rfl := WilsonLoop.eq_circle j; simp [stuTripodPair]
  pair_eq_self e := by
    rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · fin_cases k <;> simp [stuTripodPair]
    · simp [stuTripodPair]
    · exact y.elim
    all_goals obtain rfl := WilsonLoop.eq_circle j; simp [stuTripodPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- Every half-edge of the tripod is a foot or is joined to a foot. -/
theorem isBoundaryConnected_stuTripod : stuTripod.IsBoundaryConnected := by
  intro e he
  simp only [stuTripod, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.foot WilsonLoop.circle 0, rfl, .single (Or.inl (by simp [stuTripod, stuTripodPair]))⟩
  · exact ⟨.foot WilsonLoop.circle 2, rfl, .single (Or.inl (by simp [stuTripod, stuTripodPair]))⟩
  · exact ⟨.foot WilsonLoop.circle 3, rfl, .single (Or.inl (by simp [stuTripod, stuTripodPair]))⟩
  · exact ⟨_, rfl, .refl⟩
  · exact ⟨_, rfl, .refl⟩
  · exact ⟨_, rfl, .refl⟩

/-- The tripod has three half-edges at its trivalent vertex. -/
theorem innerCard_stuTripod : stuTripod.innerCard = 3 := by
  decide

/-- The tripod and the chord diagrams with two nested and with two crossing chords form a triple
of the STU relation: resolving the vertex of the tripod at the foot `0`, with the new foot at the
free position `1`, attaches the left edge at the position `0` and the right edge at the position
`1` in the nested diagram, and the other way round in the crossing one. -/
theorem isSTU_stuTripod :
    IsSTU stuTripod (LinearChordDiagram.nestedChords.toJacobiDiagram WilsonLoop.circle)
      (LinearChordDiagram.crossedChords.toJacobiDiagram WilsonLoop.circle) := by
  classical
  refine ⟨0, WilsonLoop.circle, 0, 1, Nat.zero_lt_one, by simp [stuTripod, stuTripodPair], ?_,
    ?_, ?_⟩
  · intro s h1 h2
    obtain rfl : s = 1 := by omega
    simp [stuTripod]
  · intro e
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · simp [LinearChordDiagram.toJacobiDiagram, Equiv.swap_apply_def]
    · exact y.elim
    iterate 4
      obtain rfl := WilsonLoop.eq_circle j
      simp [LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.nestedChords,
        LinearChordDiagram.crossedChords, Equiv.swap_apply_def]
    · obtain rfl := WilsonLoop.eq_circle j
      have h4 : ¬ t + 1 + 1 + 1 + 1 < 4 := by omega
      simp [LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.nestedChords,
        LinearChordDiagram.crossedChords, Equiv.swap_apply_def, h4]
  · intro e
    rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · simp [LinearChordDiagram.toJacobiDiagram]
    · simp [LinearChordDiagram.toJacobiDiagram, stuTripod, stuTripodPair]
    · exact y.elim
    all_goals
      obtain rfl := WilsonLoop.eq_circle j
      simp [LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.nestedChords, stuTripod,
        stuTripodPair]

/-- Moving the feet of the tripod from the positions `0, 2, 3` to the positions `0, 1, 2` is an
isomorphism onto the tripod `circleTripod`. -/
theorem isIso_stuTripod_circleTripod : IsIso stuTripod circleTripod := by
  have hφ : ∀ t, (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm ℕ) t =
      if t = 1 then 3 else if t = 2 then 1 else if t = 3 then 2 else t := by
    intro t
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨footReindex (Equiv.swap 1 3 * Equiv.swap 2 3), ?_, fun v => ⟨v, 0, fun k => by
    rw [add_zero]; rfl⟩, fun y => y.elim,
    fun _ t => (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm ℕ) t,
    fun _ _ => rfl, fun a => a.elim0, ?_⟩
  · intro e
    rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · fin_cases k <;>
        simp [footReindex, circleTripod, circleTripodPair, stuTripod, stuTripodPair, hφ]
    · simp [footReindex, circleTripod, circleTripodPair, stuTripod, stuTripodPair]
    · exact y.elim
    all_goals
      obtain rfl := WilsonLoop.eq_circle j
      simp [footReindex, circleTripod, circleTripodPair, stuTripod, stuTripodPair, hφ]
  · intro j s t u hs ht hu hst htu
    obtain rfl := WilsonLoop.eq_circle j
    simp only [stuTripod, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      HalfEdge.foot.injEq, true_and, false_or] at hs ht hu
    obtain rfl : s = 0 := by omega
    obtain rfl : t = 2 := by omega
    obtain rfl : u = 3 := by omega
    simp [hφ]

/-- Every half-edge of the tripod `circleTripod` is a foot or is joined to a foot. -/
theorem isBoundaryConnected_circleTripod : circleTripod.IsBoundaryConnected := by
  intro e he
  simp only [circleTripod, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.foot WilsonLoop.circle 0, rfl, .single (Or.inl rfl)⟩
  · exact ⟨.foot WilsonLoop.circle 1, rfl, .single (Or.inl rfl)⟩
  · exact ⟨.foot WilsonLoop.circle 2, rfl, .single (Or.inl rfl)⟩
  · exact ⟨_, rfl, .refl⟩
  · exact ⟨_, rfl, .refl⟩
  · exact ⟨_, rfl, .refl⟩

/-- The tripod with feet at the positions `0, 2, 3`, as a closed diagram. -/
def stuTripodClosed : NamedChineseCharacterDiagram :=
  ⟨stuTripod, isBoundaryConnected_stuTripod⟩

/-- The tripod with feet at the positions `0, 1, 2`, as a closed diagram. -/
def circleTripodClosed : NamedChineseCharacterDiagram :=
  ⟨circleTripod, isBoundaryConnected_circleTripod⟩

/-- The pairing of a diagram with a looped vertex: the slot `0` of the vertex `0` is joined to
the foot at the position `0` and its slots `1` and `2` are joined to each other; if `b` holds
there is also a chord between the feet at the positions `2` and `3`. -/
def loopPair (b : Bool) (e : HalfEdge WilsonLoop Empty) : HalfEdge WilsonLoop Empty :=
  if e = .inner 0 0 then .foot WilsonLoop.circle 0 else
  if e = .foot WilsonLoop.circle 0 then .inner 0 0 else
  if e = .inner 0 1 then .inner 0 2 else
  if e = .inner 0 2 then .inner 0 1 else
  if b = true ∧ e = .foot WilsonLoop.circle 2 then .foot WilsonLoop.circle 3 else
  if b = true ∧ e = .foot WilsonLoop.circle 3 then .foot WilsonLoop.circle 2 else e

/-- A closed diagram with a looped vertex: a trivalent vertex joined to the Wilson loop by one
edge, whose two other half-edges form a loop; if `b` holds there is also a chord beside it. -/
def loopDiagram (b : Bool) : JacobiDiagram WilsonLoop Empty where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .foot WilsonLoop.circle 0} ∪
    if b = true then {.foot WilsonLoop.circle 2, .foot WilsonLoop.circle 3} else ∅
  pair := loopPair b
  pair_pair e := by
    rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · fin_cases k <;> cases b <;> simp [loopPair]
    · cases b <;> simp [loopPair]
    · exact y.elim
    all_goals obtain rfl := WilsonLoop.eq_circle j; cases b <;> simp [loopPair]
  pair_eq_self e := by
    rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · fin_cases k <;> cases b <;> simp [loopPair]
    · cases b <;> simp [loopPair]
    · exact y.elim
    all_goals obtain rfl := WilsonLoop.eq_circle j; cases b <;> simp [loopPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> cases b <;> simp_all

/-- The pairing of the resolution of the looped vertex: a chord between the feet at the
positions `0` and `1`, and the chord between the feet at `2` and `3` if `b` holds. -/
def loopResolutionPair (b : Bool) (e : HalfEdge WilsonLoop Empty) : HalfEdge WilsonLoop Empty :=
  if e = .foot WilsonLoop.circle 0 then .foot WilsonLoop.circle 1 else
  if e = .foot WilsonLoop.circle 1 then .foot WilsonLoop.circle 0 else
  if b = true ∧ e = .foot WilsonLoop.circle 2 then .foot WilsonLoop.circle 3 else
  if b = true ∧ e = .foot WilsonLoop.circle 3 then .foot WilsonLoop.circle 2 else e

/-- The resolution of the looped vertex of `loopDiagram b`: the loop becomes a chord between
two neighbouring points of the Wilson loop. Both resolutions of the vertex are this diagram. -/
def loopResolution (b : Bool) : JacobiDiagram WilsonLoop Empty where
  ends := {.foot WilsonLoop.circle 0, .foot WilsonLoop.circle 1} ∪
    if b = true then {.foot WilsonLoop.circle 2, .foot WilsonLoop.circle 3} else ∅
  pair := loopResolutionPair b
  pair_pair e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · cases b <;> simp [loopResolutionPair]
    · exact y.elim
    all_goals obtain rfl := WilsonLoop.eq_circle j; cases b <;> simp [loopResolutionPair]
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · cases b <;> simp [loopResolutionPair]
    · exact y.elim
    all_goals obtain rfl := WilsonLoop.eq_circle j; cases b <;> simp [loopResolutionPair]
  inner_mem := by rintro v k k' h; cases b <;> simp_all

/-- The diagram with a looped vertex and the chord diagram that resolves the loop form a triple
of the STU relation in which the two resolutions coincide. -/
theorem isSTU_loopDiagram (b : Bool) :
    IsSTU (loopDiagram b) (loopResolution b) (loopResolution b) := by
  classical
  refine ⟨0, WilsonLoop.circle, 0, 1, Nat.zero_lt_one, by simp [loopDiagram, loopPair], ?_,
    ?_, ?_⟩
  · intro s h1 h2
    obtain rfl : s = 1 := by omega
    cases b <;> simp [loopDiagram]
  · intro e
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · cases b <;> simp [loopResolution, loopResolutionPair, Equiv.swap_apply_def]
    · exact y.elim
    all_goals
      obtain rfl := WilsonLoop.eq_circle j
      cases b <;> simp [loopResolution, loopResolutionPair, Equiv.swap_apply_def]
  · intro e
    rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · cases b <;> simp [loopResolution, loopResolutionPair]
    · cases b <;> simp [loopResolution, loopResolutionPair, loopDiagram, loopPair]
    · exact y.elim
    all_goals
      obtain rfl := WilsonLoop.eq_circle j
      cases b <;> simp [loopResolution, loopResolutionPair, loopDiagram, loopPair]

/-- Every half-edge of the diagram with a looped vertex is joined to the foot of the vertex. -/
theorem isBoundaryConnected_loopDiagram (b : Bool) : (loopDiagram b).IsBoundaryConnected := by
  have h0 : (loopDiagram b).pair (.inner 0 0) = .foot WilsonLoop.circle 0 := by
    simp [loopDiagram, loopPair]
  intro e he
  rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · exact ⟨.foot WilsonLoop.circle 0, rfl, .tail (.single (Or.inr ⟨0, k, 0, rfl, rfl⟩))
      (Or.inl h0.symm)⟩
  · cases b <;> simp [loopDiagram] at he
  · exact y.elim
  · exact ⟨_, rfl, .refl⟩

/-- Every half-edge of the resolution of the loop is a foot. -/
theorem isBoundaryConnected_loopResolution (b : Bool) :
    (loopResolution b).IsBoundaryConnected := by
  intro e he
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · cases b <;> simp [loopResolution] at he
  · exact y.elim
  · exact ⟨_, rfl, .refl⟩

/-- The diagram with a looped vertex, as a closed diagram. -/
def loopClosed (b : Bool) : NamedChineseCharacterDiagram :=
  ⟨loopDiagram b, isBoundaryConnected_loopDiagram b⟩

/-- The resolution of the loop, as a closed diagram. -/
def loopResolutionClosed (b : Bool) : NamedChineseCharacterDiagram :=
  ⟨loopResolution b, isBoundaryConnected_loopResolution b⟩

/-- The diagram with a looped vertex has three half-edges at its vertex. -/
theorem innerCard_loopDiagram (b : Bool) : (loopDiagram b).innerCard = 3 := by
  cases b <;> decide

/-- The diagram with a looped vertex has one foot, and three with the chord beside it. -/
theorem outerCard_loopDiagram (b : Bool) :
    (loopDiagram b).outerCard = if b = true then 3 else 1 := by
  cases b <;> decide

end JacobiDiagram
