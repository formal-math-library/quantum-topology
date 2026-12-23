/-
The generators between two generators over opposite corners of a face of the cube of a planar
code.
-/
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.Khovanov.Incidence

/-!
# Generators between two generators over opposite corners of a face

Let `x` and `y` be generators of the Khovanov complex of a planar code over opposite corners of
the face of the cube spanned by two crossings `a` and `b`.  The generators between them, those
that occur in the differential of `x` and have `y` in their differential, lie over the two other
corners of the face.  Over each of these corners there are equally many, because the
differential squares to zero; there is at most one unless the face is a ladybug configuration,
and on a ladybug configuration there are none or two.  This is Lemma 5.7 of Lipshitz and Sarkar.

* `KhovanovB.LadybugBetween.card_between`: there are no, two or four generators between `x` and
  `y`, and four exactly when there is one and the crossings form a ladybug configuration.
-/

namespace KhovanovB

namespace LadybugBetween

open Diagram CubeChains

variable {D : PD}

/-- A nonzero entry of the Khovanov differential goes along an edge of the cube. -/
theorem exists_update_of_incidence_ne_zero {x m : EnhancedState D} (h : incidence D x m ≠ 0) :
    ∃ c, x.state c = false ∧ m.state = Function.update x.state c true := by
  unfold incidence cubeIncidence at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h2 := right_ne_zero_of_mul hc
  unfold edgeIncidence at h2
  by_contra hcon
  rw [if_neg fun hh => hcon ⟨c, hh.1, hh.2.1⟩] at h2
  exact h2 rfl

/-- A nonzero entry of the Khovanov differential along an edge of the cube is the sign of the
edge. -/
theorem incidence_eq_edgeSign {x m : EnhancedState D} {c : D.Crossing} (hc : x.state c = false)
    (hm : m.state = Function.update x.state c true) (h : incidence D x m ≠ 0) :
    incidence D x m = edgeSign x.state c := by
  obtain ⟨s, l⟩ := x
  obtain ⟨ms, ml⟩ := m
  simp only at hc hm
  subst hm
  have hm' : ∀ a b c : Bool, mulCoeff a b c = 0 ∨ mulCoeff a b c = 1 := by decide
  have hd' : ∀ a b c : Bool, comulCoeff a b c = 0 ∨ comulCoeff a b c = 1 := by decide
  have key : edgeIncidence mulCoeff comulCoeff D c ⟨s, l⟩ ⟨Function.update s c true, ml⟩ = 0 ∨
      edgeIncidence mulCoeff comulCoeff D c ⟨s, l⟩ ⟨Function.update s c true, ml⟩ = 1 := by
    unfold edgeIncidence
    split_ifs
    · exact hm' _ _ _
    · exact hd' _ _ _
    · exact Or.inl rfl
    · exact Or.inl rfl
  rw [BurnsideBridge.incidence_update s c hc] at h ⊢
  rcases key with k | k
  · rw [k, mul_zero] at h
    exact absurd rfl h
  · rw [k, mul_one]

/-- The sign of an edge of the cube is `1` or `-1`. -/
theorem natAbs_edgeSign (s : D.State) (c : D.Crossing) : (edgeSign s c).natAbs = 1 := by
  unfold edgeSign
  rw [Int.natAbs_pow]
  simp

/-- Two generators over the same corner of a face, between the same two generators over
opposite corners, are equal unless the face is a ladybug configuration, and on a ladybug
configuration they are equal as soon as their labels agree on the circle through one dart of
the other crossing. -/
theorem mid_eq (hD : D.IsPlanar) {x y m m' : EnhancedState D} {a b : D.Crossing} (hab : a ≠ b)
    (hxa : x.state a = false) (hxb : x.state b = false)
    (hy : y.state = Function.update (Function.update x.state b true) a true)
    (hm : m.state = Function.update x.state b true)
    (hm' : m'.state = Function.update x.state b true)
    (h1 : incidence D x m ≠ 0) (h1' : incidence D x m' ≠ 0)
    (h2 : incidence D m y ≠ 0) (h2' : incidence D m' y ≠ 0)
    (hl : IsLadybug D x.state a b → ∃ k : ZMod 4,
      m.label (D.dartCircle m.state (a, k)) = m'.label (D.dartCircle m'.state (a, k))) :
    m = m' := by
  obtain ⟨s, lz⟩ := x
  obtain ⟨t, lx⟩ := y
  obtain ⟨ms, ml⟩ := m
  obtain ⟨ms', ml'⟩ := m'
  simp only at hxa hxb hy hm hm' hl
  subst hm hm'
  have key := mid_eq_of_incidence hD hab hxa hxb hy h1 h1' h2 h2' hl
  rw [key]

/-- On a ladybug configuration, a generator between two generators over opposite corners of the
face has a partner over the same corner: the generator with the labels of the two parts of the
cut circle exchanged. -/
theorem exists_mid_ne (hD : D.IsPlanar) {x y m : EnhancedState D} {a b : D.Crossing}
    (hl : IsLadybug D x.state a b)
    (hy : y.state = Function.update (Function.update x.state b true) a true)
    (hm : m.state = Function.update x.state b true)
    (h1 : incidence D x m ≠ 0) (h2 : incidence D m y ≠ 0) :
    ∃ m' : EnhancedState D, m' ≠ m ∧ m'.state = Function.update x.state b true ∧
      incidence D x m' ≠ 0 ∧ incidence D m' y ≠ 0 := by
  obtain ⟨s, lz⟩ := x
  obtain ⟨t, lx⟩ := y
  obtain ⟨ms, ml⟩ := m
  simp only at hl hy hm
  subst hm hy
  obtain ⟨hab, hsa, hsb, hall, hne⟩ := id hl
  have hba : Function.update s b true a = false := by
    rw [Function.update_of_ne hab]
    exact hsa
  have e := (BurnsideBridge.incidence_ne_zero_iff_edge hD s b hsb 0 lz ml).1 h1
  have g := (BurnsideBridge.incidence_ne_zero_iff_edge hD _ a hba 0 ml lx).1 h2
  have lb := (BurnsideBridge.ladybug_of_isLadybug hD hl 0 0).1
  have he : D.circleOf s (D.edgeOf (b, 0)) = D.circleOf s (D.edgeOf (b, 0 + 2)) :=
    (hall 0 0).symm.trans (hall 0 (0 + 2))
  have hZ : D.circleOf s (D.edgeOf (a, 0)) = D.circleOf s (D.edgeOf (b, 0)) := hall 0 0
  have hL := (ladybug_mid (hD.mergeOrSplit_dart s b hsb 0) he lb e g).1
  obtain ⟨M'', e'', g'', hflip⟩ := flip_mid (hD.mergeOrSplit_dart s b hsb 0) lb he hZ hL e g
  have hresp : Resp (D.circleOf (Function.update s b true)) M'' := e''.resp_right
  have hM'' : (fun Z =>
      M'' (Classical.choose (D.circleOf_surjective (Function.update s b true) Z))) ∘
        D.circleOf (Function.update s b true) = M'' := by
    funext u
    exact hresp _ _ (Classical.choose_spec
      (D.circleOf_surjective (Function.update s b true) (D.circleOf (Function.update s b true) u)))
  rw [← hM''] at e'' g'' hflip
  refine ⟨⟨Function.update s b true, fun Z => M''
    (Classical.choose (D.circleOf_surjective (Function.update s b true) Z))⟩, ?_, rfl,
    (BurnsideBridge.incidence_ne_zero_iff_edge hD s b hsb 0 lz _).2 e'',
    (BurnsideBridge.incidence_ne_zero_iff_edge hD _ a hba 0 _ lx).2 g''⟩
  intro heq
  have hlab := eq_of_heq (EnhancedState.mk.inj heq).2
  have h3 := congrFun hlab (D.circleOf (Function.update s b true) (D.edgeOf (a, 0)))
  have h4 : ml (D.circleOf (Function.update s b true) (D.edgeOf (a, 0))) =
      !ml (D.circleOf (Function.update s b true) (D.edgeOf (a, 0))) := h3.symm.trans hflip
  revert h4
  cases ml (D.circleOf (Function.update s b true) (D.edgeOf (a, 0))) <;> simp

/-- **Lemma 5.7 of Lipshitz and Sarkar.**  Let `x` and `y` be generators of the Khovanov complex
of a planar code over opposite corners of the face of the cube spanned by the crossings `a` and
`b`.  There are no, two or four generators that occur in the differential of `x` and have `y` in
their differential; there are four exactly when there is one and the two crossings form a
ladybug configuration. -/
theorem card_between (hD : D.IsPlanar) (x y : EnhancedState D) (a b : D.Crossing) (hab : a ≠ b)
    (hxa : x.state a = false) (hxb : x.state b = false)
    (hy : y.state = Function.update (Function.update x.state a true) b true) :
    ((Finset.univ.filter fun m : EnhancedState D =>
        incidence D x m ≠ 0 ∧ incidence D m y ≠ 0).card = 0 ∨
      (Finset.univ.filter fun m : EnhancedState D =>
        incidence D x m ≠ 0 ∧ incidence D m y ≠ 0).card = 2 ∨
      (Finset.univ.filter fun m : EnhancedState D =>
        incidence D x m ≠ 0 ∧ incidence D m y ≠ 0).card = 4) ∧
      ((Finset.univ.filter fun m : EnhancedState D =>
        incidence D x m ≠ 0 ∧ incidence D m y ≠ 0).card = 4 ↔
        (Finset.univ.filter fun m : EnhancedState D =>
          incidence D x m ≠ 0 ∧ incidence D m y ≠ 0).card ≠ 0 ∧ IsLadybug D x.state a b) := by
  classical
  set S := Finset.univ.filter fun m : EnhancedState D =>
    incidence D x m ≠ 0 ∧ incidence D m y ≠ 0 with hS
  have hy' : y.state = Function.update (Function.update x.state b true) a true := by
    rw [hy, Function.update_comm hab]
  have hsab : Function.update x.state a true b = false := by
    rw [Function.update_of_ne hab.symm]
    exact hxb
  have hsba : Function.update x.state b true a = false := by
    rw [Function.update_of_ne hab]
    exact hxa
  have hne : Function.update x.state a true ≠ Function.update x.state b true := by
    intro h
    have h' := congrFun h a
    rw [Function.update_self, hsba] at h'
    exact absurd h' (by decide)
  have hmem : ∀ {m : EnhancedState D}, m ∈ S ↔ incidence D x m ≠ 0 ∧ incidence D m y ≠ 0 :=
    fun {m} => by rw [hS, Finset.mem_filter, and_iff_right (Finset.mem_univ m)]
  -- a generator between `x` and `y` lies over one of the two other corners of the face
  have hstate : ∀ m ∈ S, ¬ m.state = Function.update x.state a true →
      m.state = Function.update x.state b true := by
    intro m hm hma
    obtain ⟨h1, h2⟩ := hmem.1 hm
    obtain ⟨c, hc, hmc⟩ := exists_update_of_incidence_ne_zero h1
    obtain ⟨c', hc', hyc⟩ := exists_update_of_incidence_ne_zero h2
    have hcc' : c ≠ c' := by
      rintro rfl
      rw [hmc, Function.update_self] at hc'
      exact absurd hc' (by decide)
    have hyc1 : y.state c = true := by
      rw [hyc, Function.update_of_ne hcc', hmc, Function.update_self]
    have hca : c ≠ a := fun h => hma (by rw [hmc, h])
    by_cases hcb : c = b
    · rw [hmc, hcb]
    · rw [hy, Function.update_of_ne hcb, Function.update_of_ne hca, hc] at hyc1
      exact absurd hyc1 (by decide)
  obtain ⟨Sa, hSa⟩ : ∃ Sa, Sa = S.filter fun m => m.state = Function.update x.state a true :=
    ⟨_, rfl⟩
  obtain ⟨Sb, hSb⟩ : ∃ Sb, Sb = S.filter fun m => m.state = Function.update x.state b true :=
    ⟨_, rfl⟩
  have hnot : (S.filter fun m => ¬ m.state = Function.update x.state a true) = Sb := by
    subst hSb
    ext m
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨h1, hstate m h1 h2⟩
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨h1, fun h' => hne (h'.symm.trans h2)⟩
  have hcard : S.card = Sa.card + Sb.card := by
    rw [← hnot, hSa, Finset.card_filter_add_card_filter_not]
  -- the differential squares to zero, so the two corners carry equally many generators
  have hval_a : ∀ m ∈ Sa, incidence D x m * incidence D m y =
      edgeSign x.state a * edgeSign (Function.update x.state a true) b := by
    intro m hm
    rw [hSa] at hm
    obtain ⟨hmS, hms⟩ := Finset.mem_filter.1 hm
    obtain ⟨h1, h2⟩ := hmem.1 hmS
    rw [incidence_eq_edgeSign hxa hms h1,
      incidence_eq_edgeSign (by rw [hms]; exact hsab) (by rw [hms]; exact hy) h2, hms]
  have hval_b : ∀ m ∈ Sb, incidence D x m * incidence D m y =
      edgeSign x.state b * edgeSign (Function.update x.state b true) a := by
    intro m hm
    rw [hSb] at hm
    obtain ⟨hmS, hms⟩ := Finset.mem_filter.1 hm
    obtain ⟨h1, h2⟩ := hmem.1 hmS
    rw [incidence_eq_edgeSign hxb hms h1,
      incidence_eq_edgeSign (by rw [hms]; exact hsba) (by rw [hms]; exact hy') h2, hms]
  have hsum : ∑ m ∈ S, incidence D x m * incidence D m y = 0 := by
    rw [← incidence_comp_self hD x y]
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
    by_contra h
    exact hm (hmem.2 ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩)
  have heq : Sa.card = Sb.card := by
    rw [← Finset.sum_filter_add_sum_filter_not S
      (fun m => m.state = Function.update x.state a true), hnot, ← hSa,
      Finset.sum_congr rfl hval_a, Finset.sum_congr rfl hval_b, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
    have h := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hsum)
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
      natAbs_edgeSign, natAbs_edgeSign, natAbs_edgeSign, natAbs_edgeSign, Int.natAbs_natCast,
      Int.natAbs_natCast] at h
    simpa using h
  -- the generators over one corner
  have hmemb : ∀ {m : EnhancedState D}, m ∈ Sb ↔
      m ∈ S ∧ m.state = Function.update x.state b true :=
    fun {m} => by rw [hSb, Finset.mem_filter]
  have hle : ¬ IsLadybug D x.state a b → Sb.card ≤ 1 := by
    intro hnl
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    obtain ⟨hmS, hms⟩ := hmemb.1 hm
    obtain ⟨hmS', hms'⟩ := hmemb.1 hm'
    exact mid_eq hD hab hxa hxb hy' hms hms' (hmem.1 hmS).1 (hmem.1 hmS').1 (hmem.1 hmS).2
      (hmem.1 hmS').2 fun h => absurd h hnl
  have hle2 : Sb.card ≤ 2 := by
    have hinj : Set.InjOn (fun m : EnhancedState D => m.label (D.dartCircle m.state (a, 0)))
        (Sb : Set (EnhancedState D)) := by
      intro m hm m' hm' hmm
      obtain ⟨hmS, hms⟩ := hmemb.1 (Finset.mem_coe.1 hm)
      obtain ⟨hmS', hms'⟩ := hmemb.1 (Finset.mem_coe.1 hm')
      exact mid_eq hD hab hxa hxb hy' hms hms' (hmem.1 hmS).1 (hmem.1 hmS').1 (hmem.1 hmS).2
        (hmem.1 hmS').2 fun _ => ⟨0, hmm⟩
    have h := Finset.card_le_card_of_injOn _ (fun m _ => Finset.mem_univ _) hinj
    rwa [Finset.card_univ, Fintype.card_bool] at h
  have hge : IsLadybug D x.state a b → Sb.card ≠ 0 → 2 ≤ Sb.card := by
    intro hl h0
    obtain ⟨m, hm⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    obtain ⟨hmS, hms⟩ := hmemb.1 hm
    obtain ⟨m', hne', hms', h1', h2'⟩ := exists_mid_ne hD hl hy' hms (hmem.1 hmS).1 (hmem.1 hmS).2
    exact Finset.one_lt_card.2 ⟨m', hmemb.2 ⟨hmem.2 ⟨h1', h2'⟩, hms'⟩, m, hm, hne'⟩
  rw [hcard, heq]
  by_cases hl : IsLadybug D x.state a b
  · by_cases h0 : Sb.card = 0
    · rw [h0]
      exact ⟨Or.inl rfl, fun h => absurd h (by decide), fun h => absurd rfl h.1⟩
    · have h2 : Sb.card = 2 := le_antisymm hle2 (hge hl h0)
      rw [h2]
      exact ⟨Or.inr (Or.inr rfl), fun _ => ⟨by decide, hl⟩, fun _ => rfl⟩
  · have h1 := hle hl
    refine ⟨?_, fun h => ?_, fun h => absurd h.2 hl⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (by rw [h]))
    · omega

end LadybugBetween

end KhovanovB
