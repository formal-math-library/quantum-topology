import Canon.Lemmas.KhovanovRozansky.SplitUnique

/-!
# The saddle from two circles to one circle has one map

Whatever the numbers of marks and the arcs inside the disc, the maps `η` of a saddle from two
circles to a circle induce one map of homology up to a non-zero factor: the class of `X₁ᵃX₂ᵇ` goes
to a multiple of the class of `Xᵃ⁺ᵇ`, and the multiple is not zero.

## Main results

* `KhovanovRozansky.DiscMatching.exists_coeff_of_merge`: the values of such a map;
* `KhovanovRozansky.DiscMatching.homologyMap_eq_of_merge`: two of them give one morphism.
-/

noncomputable section

open MvPolynomial
open MatrixFactorization (paritySign)
open scoped DirectSum

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} [IsEmpty X.1.Crossing]

/-- What is kept along the arcs is constant on each circle. -/
theorem LinkMarking.apply_eq_of_arc (m : LinkMarking X) {α : Type*} (F : m.MarkVar → α)
    (hF : ∀ a, F (m.linkArcs.get a).2 = F (m.linkArcs.get a).1) {x y : m.MarkVar}
    (h : m.markLoop x = m.markLoop y) : F x = F y := by
  have hzero : ∀ l (r : Fin (m.loopMarks l)), F (m.loopMark (linkOrientation X.1 X.2) l r) =
      F (m.loopMark (linkOrientation X.1 X.2) l ⟨0, r.pos⟩) := by
    intro l ⟨r, hr⟩
    induction r with
    | zero => rfl
    | succ k ih =>
      refine Eq.trans ?_ (ih (by omega))
      have := hF (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l ⟨k, by omega⟩))
      rwa [m.get_arcFrom, finRotate_mk hr] at this
  obtain ⟨l, r, rfl⟩ := m.exists_eq_loopMark x
  obtain ⟨l', r', rfl⟩ := m.exists_eq_loopMark y
  obtain rfl : l = l' := h
  exact (hzero l r).trans (hzero l r').symm

namespace DiscMatching

variable [IsEmpty Y.1.Crossing] {L : DiscMatching X Y}
  {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

/-- The arcs inside a saddle that joins two circles to one lie on both. -/
theorem arcLoop_ne_of_merge (hX : X.1.loops = 2) (hY : Y.1.loops = 1) (hmatch : L.MatchesOutside)
    (hshape : L.HasShape .saddle) {j₁ j₂ : Fin L.marking.linkArcs.length}
    {j₁' j₂' : Fin L.marking'.linkArcs.length} (hj' : j₁' ≠ j₂')
    (hq₁ : L.positions.symm (.inr (.inl j₁')) = none)
    (hq₂ : L.positions.symm (.inr (.inl j₂')) = none)
    {x : Fin 4 → L.marking.MarkVar} {x' : Fin 4 → L.marking'.MarkVar}
    (hx : ∀ i, x' i ∈ L.marks (x i))
    (e₁ : L.marking.linkArcs.get j₁ = (x 3, x 0)) (e₂ : L.marking.linkArcs.get j₂ = (x 1, x 2))
    (e₁' : L.marking'.linkArcs.get j₁' = (x' 1, x' 0))
    (e₂' : L.marking'.linkArcs.get j₂' = (x' 3, x' 2)) :
    L.marking.arcLoop j₁ ≠ L.marking.arcLoop j₂ := by
  intro heq
  obtain ⟨hm, hm', hk, -, -⟩ := hmatch
  obtain ⟨hI, hI'⟩ := hshape
  have hsnd : ∀ a, L.marking.markLoop (L.marking.linkArcs.get a).2 = L.marking.arcLoop a :=
    fun a => by
      obtain ⟨l, r, h⟩ := L.marking.exists_get_eq a
      rw [LinkMarking.arcLoop, h]
      rfl
  have hpre : ∀ y, ∃ u, y ∈ L.marks u := fun y => by
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1
      ((not_inside_of_hasInside_zero (L := L.symm) hI').2.2 rfl y)
    exact ⟨u, L.marks.eq_some_iff.1 hu⟩
  choose u hu using hpre
  have huniq : ∀ {v y}, y ∈ L.marks v → u y = v := fun h => L.marks.inj (hu _) h
  -- the circle from which a mark comes is kept along the arcs
  have hF : ∀ a, L.marking.markLoop (u (L.marking'.linkArcs.get a).2) =
      L.marking.markLoop (u (L.marking'.linkArcs.get a).1) := by
    intro a
    by_cases ha : L.positions.symm (.inr (.inl a)) = none
    · have h₁ : L.marking.markLoop (x 3) = L.marking.arcLoop j₁ := by
        rw [LinkMarking.arcLoop, e₁]
      have h₀ : L.marking.markLoop (x 0) = L.marking.arcLoop j₁ := by
        rw [← hsnd, e₁]
      have h₂ : L.marking.markLoop (x 2) = L.marking.arcLoop j₂ := by
        rw [← hsnd, e₂]
      have h₄ : L.marking.markLoop (x 1) = L.marking.arcLoop j₂ := by
        rw [LinkMarking.arcLoop, e₂]
      rcases eq_or_eq_of_positions_eq_none (L := L.symm) hI' hj' hq₁ hq₂ ha with rfl | rfl
      · rw [e₁', huniq (hx 0), huniq (hx 1), h₀, h₄, heq]
      · rw [e₂', huniq (hx 2), huniq (hx 3), h₂, h₁, heq]
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 ha
      have hr' := L.positions.eq_some_iff.1 hr
      rcases r with c | b | q
      · exact isEmptyElim c
      · obtain ⟨-, hends⟩ := hk _ _ hr'
        simp only [LinkMarking.ends, List.forall₂_cons] at hends
        rw [huniq hends.1, huniq hends.2.1]
        exact hsnd b
      · exact (LinkMarking.isEmpty_marklessLoops hm).elim q
  have hto : ∀ l, ∃ y, L.marking.markLoop (u y) = l := fun l => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((not_inside_of_hasInside_zero (L := L) hI).2.2
      rfl (L.marking.loopMark (linkOrientation X.1 X.2) l ⟨0, hm l⟩))
    exact ⟨y, by rw [huniq hy, LinkMarking.markLoop_loopMark]⟩
  obtain ⟨y, hy⟩ := hto ⟨0, by omega⟩
  obtain ⟨y', hy'⟩ := hto ⟨1, by omega⟩
  have h := L.marking'.apply_eq_of_arc (fun y => L.marking.markLoop (u y)) hF
    (x := y) (y := y') (Fin.ext (by
      have := (L.marking'.markLoop y).isLt; have := (L.marking'.markLoop y').isLt; omega))
  exact absurd (congrArg Fin.val (hy.symm.trans (h.trans hy'))) (by simp)

open Classical in
/-- The values of the map of a saddle from two circles to one. -/
theorem exists_coeff_of_merge (hn : 0 < n) (hX : X.1.loops = 2) (hY : Y.1.loops = 1)
    (hg : L.IsMorseMap n .saddle g)
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    {q : ℤ} (hq : q = (n : ℤ) - 1) (hφ : L.Induces n 1 0 q g φ) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ (μ : (minimalMarking X).Index n) ε i j
        (z : linkHomology n X.1 X.2 i j), (minimalMarking X).HasTridegree n ε i j
          (Finsupp.single μ 1) → Represents n X ε i j (Finsupp.single μ 1) z →
      ∃ z' h', φ (DirectSum.lof ℚ (ℤ × ℤ)
          (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) (i, j) z) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2))
            (i, j + q) z' ∧
        Represents n Y (ε + 1) i (j + q) h' z' ∧
        ∀ μ', h' μ' = MvPolynomial.C
          (if (LinkMarking.loopExponent n μ').degree =
              (LinkMarking.loopExponent n μ).degree then c else 0) := by
  obtain ⟨hmatch, hshape, hchain, hs⟩ := hg
  obtain ⟨r, -, hlin, j₁, j₂, j₁', j₂', x, x', c₀, hc₀, hj, hj', hp₁, hp₂, hq₁, hq₂, hx, e₁, e₂,
    e₁', e₂', hv'⟩ := hs
  replace hc₀ : c₀ ≠ 0 := by rcases hc₀ with rfl | rfl <;> norm_num
  have hjl := arcLoop_ne_of_merge hX hY hmatch hshape hj' hq₁ hq₂ hx e₁ e₂ e₁' e₂'
  obtain ⟨hm, hm', hk, -, -⟩ := hmatch
  obtain ⟨hI, hI'⟩ := hshape
  obtain ⟨-, hval⟩ := DiscMatching.induces_zero_iff.1 hφ
  have hspan := DiscMatching.span_isCycleOver_of_marked (L := L) (n := n) hm
  have hjX : (2 : ℤ) * (1 - (n : ℤ)) = (X.1.loops : ℤ) * (1 - (n : ℤ)) := by simp [hX]
  obtain ⟨v, hv, hd, h1⟩ := L.marking.exists_closing_cycle hm hn hjX (by
    refine eq_top_iff.2 ((hspan 0 _).ge.trans (Submodule.span_mono ?_))
    rintro z ⟨ε, w, h₁, h₂, -, h₄⟩
    exact ⟨ε, w, h₁, h₂, h₄⟩)
  rw [show ((X.1.loops : ℕ) : ZMod 2) = 0 by rw [hX]; decide] at hv
  -- the coefficient at the two arcs inside
  have hne : L.marking.evalOne (v (L.marking.onesIndex hm {j₁, j₂})) ≠ 0 := by
    obtain ⟨A, B, hAB, hC⟩ := Finset.card_eq_two.1 ((L.marking.card_closingArcs hm).trans hX)
    rw [hC] at h1
    exact (L.marking.evalOne_pair_ne_zero hm
      (L.marking.apply_empty_eq_zero hm hv (by omega) hd A) hd hAB (by simp [h1])).2 hX _ _ hjl
  have hsing : ∀ a, v (L.marking.onesIndex hm {a}) = 0 := fun a => by
    by_contra h
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 h
    exact absurd (hv.of_onesIndex L.marking hm (mem_support_iff.2 hd)).1 (by simp)
  obtain ⟨hu, hdu, -⟩ := isCycle_map hchain (L.marking.isCycle_of_isEmpty hv hd)
  have hu₁ : L.marking'.HasTridegree n 1 0 (1 - (n : ℤ)) (g v) := by
    convert hu using 1
    · simp
    · simp [stepEulerCharacteristic]; ring
  have hhom : ∀ a, (g v (L.marking'.onesIndex hm' {a})).IsHomogeneous 0 := fun a =>
    hu₁.isHomogeneous_apply L.marking' hm' _ (by simp)
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.1 ((L.marking'.card_closingArcs hm').trans hY)
  set c := L.marking'.evalOne (g v (L.marking'.onesIndex hm' L.marking'.closingArcs)) with hcdef
  have hgv : g v (L.marking'.onesIndex hm' L.marking'.closingArcs) = MvPolynomial.C c := by
    rw [hcdef, ha₀]
    exact L.marking'.eq_C_evalOne (hhom a₀)
  have hc : c ≠ 0 := by
    have hT : g v (L.marking'.onesIndex hm' {j₁'}) = MvPolynomial.C
        (c₀ * L.marking.evalOne (v (L.marking.onesIndex hm {j₁, j₂})) *
          paritySign ((({j₁} : Finset _).filter (· < j₂)).card : ZMod 2)) := by
      obtain ⟨-, v₂, -, -⟩ := hv' _ _ (L.marking.isBase_onesIndex_empty hm)
        (L.marking'.isBase_onesIndex_empty hm')
      simp only [LinkMarking.arcUp_onesIndex _ _ (Finset.notMem_empty _), Finset.filter_empty,
        Finset.card_empty, Nat.cast_zero, show paritySign (0 : ZMod 2) = 1 from rfl, one_smul,
        insert_empty_eq] at v₂
      rw [LinkMarking.arcUp_onesIndex _ _ (by simpa using Ne.symm hj), Finset.pair_comm,
        map_zsmul] at v₂
      have hT' : (L.marking'.onesIndex hm' {j₂'} : L.marking'.Index n) ≠
          L.marking'.onesIndex hm' {j₁'} := fun e => by
        have := congrFun e (.inr (.inl j₁'))
        change (if j₁' ∈ ({j₂'} : Finset _) then (1 : Fin 2) else 0) =
          if j₁' ∈ ({j₁'} : Finset _) then 1 else 0 at this
        simp [hj'] at this
      have h0 : v (L.marking.onesIndex hm ∅) = 0 :=
        L.marking.apply_empty_eq_zero hm hv (by omega) hd j₁
      rw [apply_onesIndex_inside hlin hm hm' (fun r r' h => (hk r r' h).1) hI hj hp₁ hp₂
          (by simp [hq₁]) v, h0, hsing, hsing,
        Finsupp.single_zero, Finsupp.single_zero, Finsupp.single_zero, map_zero,
        Finsupp.zero_apply, zero_add, zero_add, zero_add,
        L.marking.eq_C_evalOne (hv.isHomogeneous_apply L.marking hm {j₁, j₂}
          (by rw [Finset.card_pair hj]; simp))]
      set b := L.marking.evalOne (v (L.marking.onesIndex hm {j₁, j₂}))
      set σ := paritySign ((({j₁} : Finset _).filter (· < j₂)).card : ZMod 2) with hσ
      have hσ2 : σ * σ = 1 := (by decide : ∀ p, paritySign p * paritySign p = 1) _
      have h := congrArg (fun w => (σ • w) (L.marking'.onesIndex hm' {j₁'})) v₂
      simp only [smul_smul, hσ2, one_smul] at h
      have hs' : g (Finsupp.single (L.marking.onesIndex hm {j₁, j₂}) (MvPolynomial.C b)) =
          b • g (Finsupp.single (L.marking.onesIndex hm {j₁, j₂}) 1) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_C_mul, mul_one]
      rw [hs', Finsupp.smul_apply, h]
      simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hT'.symm, mul_zero, add_zero, zsmul_eq_mul, smul_eq_C_mul,
        saddleMatrices, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, mul_one, map_mul, map_intCast,
        eval_C]
      ring
    have he := L.marking'.flowWeight_eq hm' hdu (S := ∅) (by simp) (a := j₁') (a' := a₀)
      (Fin.ext (by
        have := (L.marking'.arcLoop j₁').isLt; have := (L.marking'.arcLoop a₀).isLt; omega))
    simp only [LinkMarking.flowWeight, Finset.notMem_empty, if_false, insert_empty_eq,
      Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
      show paritySign (0 : ZMod 2) = 1 from rfl, Int.cast_one, one_mul] at he
    rw [hcdef, ha₀, ← he, hT, eval_C]
    refine mul_ne_zero (mul_ne_zero hc₀ hne) ?_
    simp only [paritySign]
    split_ifs <;> simp
  refine ⟨c, hc, fun μ ε i j z hμ hz => ?_⟩
  obtain ⟨la, lb, hlab, hall⟩ : ∃ la lb : Fin X.1.loops, la ≠ lb ∧ ∀ l, l = la ∨ l = lb :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
      fun l => by have := l.isLt; simp only [Fin.ext_iff]; omega⟩
  set e := LinkMarking.loopExponent n μ with hedef
  have he : e = Finsupp.single la (e la) + Finsupp.single lb (e lb) := Finsupp.ext fun l => by
    rcases hall l with rfl | rfl <;> simp [hlab, Ne.symm hlab]
  have hdeg : e.degree = e la + e lb := by
    conv_lhs => rw [he]
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  obtain ⟨rfl, rfl, rfl⟩ : (0 : ZMod 2) = ε ∧ (0 : ℤ) = i ∧
      2 * (1 - (n : ℤ)) + 2 * (e.degree : ℕ) = j := by
    obtain ⟨hp', hh', hd'⟩ := LinkMarking.degrees_minimal_crossingless μ
    obtain ⟨h₁, h₂, h₃⟩ := hμ μ 0 (by simp)
    refine ⟨?_, hh'.symm.trans h₂, ?_⟩
    · rw [← h₁]
      exact (hp'.trans (by rw [hX]; decide)).symm
    · rw [← h₃, map_zero, Nat.cast_zero, mul_zero, add_zero]
      refine (hd'.trans ?_).symm
      rw [hjX]
  -- a mark on each circle, and one on the circle that is left
  have hmk : ∀ l, ∃ xl xl', xl' ∈ L.marks xl ∧ L.marking.markLoop xl = l := fun l => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((not_inside_of_hasInside_zero (L := L) hI).2.2
      rfl (L.marking.loopMark (linkOrientation X.1 X.2) l ⟨0, hm l⟩))
    exact ⟨_, y, hy, LinkMarking.markLoop_loopMark _ _ _⟩
  obtain ⟨xa, xa', hxa, hla⟩ := hmk la
  obtain ⟨xb, xb', hxb, hlb⟩ := hmk lb
  have hgpow : ∀ {y y'}, y' ∈ L.marks y → ∀ (k : ℕ) w,
      g ((MvPolynomial.X y ^ k : MvPolynomial L.marking.MarkVar ℚ) • w) =
        (MvPolynomial.X y' ^ k : MvPolynomial L.marking'.MarkVar ℚ) • g w := by
    intro y y' hy k w
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, hlin.1 y y' hy, ih, ← mul_smul, ← pow_succ']
  set w := (MvPolynomial.X xa ^ e la : MvPolynomial L.marking.MarkVar ℚ) •
    (MvPolynomial.X xb ^ e lb : MvPolynomial L.marking.MarkVar ℚ) • v with hw
  have hwt : L.marking.HasTridegree n 0 0 (2 * (1 - (n : ℤ)) + 2 * (e.degree : ℕ)) w := by
    have := (hv.pow_smul L.marking xb (e lb)).pow_smul L.marking xa (e la)
    rwa [show (2 : ℤ) * (1 - (n : ℤ)) + 2 * (e.degree : ℕ) =
      2 * (1 - (n : ℤ)) + 2 * (e lb : ℤ) + 2 * (e la : ℤ) by rw [hdeg]; push_cast; ring]
  have hwd : L.marking.factorDifferential n w = 0 := by
    rw [hw, map_smul, map_smul, hd, smul_zero, smul_zero]
  have hwf : L.marking.forget n w = Finsupp.single μ 1 := Finsupp.ext fun μ₂ => by
    rw [hw, LinkMarking.forget_apply_crossingless _ hm, Finsupp.smul_apply, Finsupp.smul_apply,
      h1, smul_eq_mul, smul_eq_mul, mul_one, map_mul, map_pow, map_pow, rename_X, rename_X, hla,
      hlb, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, mul_one, coeff_monomial, ← he,
      Finsupp.single_apply]
    by_cases h : μ = μ₂
    · subst h; simp [hedef]
    · rw [if_neg h, if_neg fun h' => h (LinkMarking.loopExponent_injective h'), map_zero]
  obtain ⟨z', e', r'⟩ := hval 0 0 _ w z
    ⟨hwt, hwd, (L.marking.isCycle_of_isEmpty hwt hwd).2.2, by rw [hwf]; exact hz⟩
  refine ⟨z', _, e', r', fun μ' => ?_⟩
  let l₀ : Fin Y.1.loops := ⟨0, by omega⟩
  have hl₀ : ∀ l : Fin Y.1.loops, l = l₀ := fun l => Fin.ext (by have := l.isLt; simp [l₀]; omega)
  have hμ' : LinkMarking.loopExponent n μ' =
      Finsupp.single l₀ (LinkMarking.loopExponent n μ').degree := Finsupp.ext fun l => by
    rw [hl₀ l, Finsupp.single_eq_same, Finsupp.degree_eq_sum]
    exact (Fintype.sum_eq_single l₀ fun b hb => absurd (hl₀ b) hb).symm
  rw [hw, hgpow hxa, hgpow hxb, LinkMarking.forget_apply_crossingless _ hm', Finsupp.smul_apply,
    Finsupp.smul_apply, hgv, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow, map_pow,
    rename_X, rename_X, rename_C, hl₀ (L.marking'.markLoop xa'), hl₀ (L.marking'.markLoop xb'),
    ← mul_assoc, ← pow_add, ← hdeg, mul_comm, coeff_C_mul, coeff_X_pow]
  congr 1
  by_cases h : (LinkMarking.loopExponent n μ').degree = e.degree
  · rw [if_pos h, if_pos (by rw [hμ', h]), mul_one]
  · rw [if_neg h, if_neg (fun h' => h ?_), mul_zero]
    rw [← h', Finsupp.degree_single]

/-- Two maps of saddles from two circles to one give one morphism of link homology, whatever their
matchings. -/
theorem homologyMap_eq_of_merge (hn : 0 < n) (hX : X.1.loops = 2) (hY : Y.1.loops = 1)
    {L' : DiscMatching X Y} {g' : L'.marking.Chain n →ₗ[ℚ] L'.marking'.Chain n}
    (hg : L.IsMorseMap n .saddle g) (hg' : L'.IsMorseMap n .saddle g') {q : ℤ}
    (hq : q = (n : ℤ) - 1)
    {φ ψ : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}}
    (hφ : L.Induces n 1 0 q g φ.1) (hψ : L'.Induces n 1 0 q g' ψ.1) :
    (Quot.mk _ φ : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ ψ := by
  obtain ⟨c, hc, hv⟩ := exists_coeff_of_merge hn hX hY hg hq hφ
  obtain ⟨c', hc', hv'⟩ := exists_coeff_of_merge hn hX hY hg' hq hψ
  refine homologyMap_eq_of_values (p := 1) (q := q) (div_ne_zero hc' hc) fun μ ε i j z ht hz => ?_
  obtain ⟨z₁, h₁, e₁, r₁, f₁⟩ := hv μ ε i j z ht hz
  obtain ⟨z₂, h₂, e₂, r₂, f₂⟩ := hv' μ ε i j z ht hz
  refine ⟨z₁, h₁, z₂, h₂, e₁, r₁, e₂, r₂, Finsupp.ext fun μ' => ?_⟩
  rw [Finsupp.smul_apply, f₁, f₂, smul_eq_C_mul, ← map_mul]
  congr 1
  split_ifs
  · rw [div_mul_cancel₀ _ hc]
  · rw [mul_zero]

end DiscMatching

end KhovanovRozansky

end
