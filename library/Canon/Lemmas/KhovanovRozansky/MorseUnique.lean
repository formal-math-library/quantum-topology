import Canon.Lemmas.KhovanovRozansky.BaseIndex
import Canon.Lemmas.KhovanovRozansky.DiscComposition
import Canon.Lemmas.KhovanovRozansky.InducedMap
import Canon.Lemmas.KhovanovRozansky.ReplaceGen
import Canon.Lemmas.KhovanovRozansky.Saddle
import Canon.Lemmas.KhovanovRozansky.SaddleParameter

/-!
# The maps of Morse moves are unique up to sign

Across the matching of a step, a map linear over the outside of the disc is determined by its
values at the basis elements that are `1` outside, times the monomials in the marks inside.  The
prescriptions of `ι` and `ε` give these values up to sign, and those of `η` up to sign and the
polynomial `r`: the two labellings of a saddle give values that differ by a sign, and another `r`
adds boundaries on cycles.  So a Morse move has on its matching one map up to sign and such
boundaries and one morphism of link homology, for every `n` and on every diagram.

## Main results

* `KhovanovRozansky.DiscMatching.eq_of_isOutsideLinear`: the determination.
* `KhovanovRozansky.DiscMatching.IsMorseMap.exists_smul_eq`: one map up to sign for `ι`, `ε`.
* `KhovanovRozansky.DiscMatching.IsMorseMap.exists_sub_smul_mem_range`: one map up to sign and
  boundaries on cycles.
* `KhovanovRozansky.DiscMatching.homologyMap_eq_of_isMorseMap`: one morphism of link homology.
-/

noncomputable section

open MatrixFactorization MvPolynomial
open scoped DirectSum

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

namespace LinkMarking

variable (m : LinkMarking X)

open Classical in
/-- An exchange in one factor at a basis element. -/
theorem replaceGen_single (r : m.Position) (a b : FactorGen n (m.kind r)) (γ : m.Index n)
    (h : γ r = a) :
    m.replaceGen n r a b (Finsupp.single γ 1) =
      m.passSign n r γ (genParity n (m.kind r) a + genParity n (m.kind r) b)
          (genHeight n (m.kind r) b - genHeight n (m.kind r) a) •
        Finsupp.single (Function.update γ r b) 1 := by
  rw [replaceGen, Finsupp.linearCombination_single, if_pos h, one_smul]

/-- A Koszul sign is a unit. -/
theorem isUnit_passSign (r : m.Position) (γ : m.Index n) (p : ZMod 2) (h : ℤ) :
    IsUnit (m.passSign n r γ p h) := by
  refine IsUnit.mul ?_ (Units.isUnit _)
  generalize (p * _ : ZMod 2) = a
  rcases DiscMatching.paritySign_eq_one_or a with h | h <;> rw [h] <;> simp

open Classical in
/-- Putting in the odd generators of two arcs anticommutes. -/
theorem arcUp_arcUp {a b : Fin m.linkArcs.length} (hab : a ≠ b) (γ : m.Index n)
    (ha : γ (.inr (.inl a)) = (0 : Fin 2)) (hb : γ (.inr (.inl b)) = (0 : Fin 2)) :
    m.arcUp n a (m.arcUp n b (Finsupp.single γ 1)) =
      -m.arcUp n b (m.arcUp n a (Finsupp.single γ 1)) := by
  have hne : (Sum.inr (Sum.inl a) : m.Position) ≠ .inr (.inl b) := by simpa using hab
  have h₁ : ∀ c : Fin m.linkArcs.length,
      genParity n (m.kind (.inr (.inl c))) (0 : Fin 2) +
        genParity n (m.kind (.inr (.inl c))) (1 : Fin 2) = 1 := fun _ => by
    show ((0 : ℕ) : ZMod 2) + ((1 : ℕ) : ZMod 2) = 1
    decide
  let S (r : m.Position) (δ : m.Index n) : ZMod 2 :=
    ∑ s, if m.positionEquiv s < m.positionEquiv r then genParity n (m.kind s) (δ s) else 0
  have hp : ∀ r δ, m.passSign n r δ 1 0 = paritySign (S r δ) := fun r δ => by
    simp only [passSign, one_mul, zero_mul, Int.negOnePow_zero, Units.val_one, mul_one, S]
  have hu : ∀ (c d : Fin m.linkArcs.length), c ≠ d →
      γ (.inr (.inl d)) = (0 : Fin 2) →
      S (.inr (.inl c)) (Function.update γ (.inr (.inl d)) (1 : Fin 2)) =
        S (.inr (.inl c)) γ +
          if m.positionEquiv (.inr (.inl d)) < m.positionEquiv (.inr (.inl c)) then 1 else 0 := by
    intro c d _ hd
    simp only [S]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Fintype.sum_eq_single (.inr (.inl d) : m.Position) fun s hs => by
        rw [Function.update_of_ne hs, sub_self]]
    by_cases hlt : m.positionEquiv (.inr (.inl d)) < m.positionEquiv (.inr (.inl c))
    · rw [if_pos hlt, if_pos hlt, if_pos hlt, Function.update_self]
      rw [hd]
      show ((1 : ℕ) : ZMod 2) - ((0 : ℕ) : ZMod 2) = 1
      simp
    · rw [if_neg hlt, if_neg hlt, if_neg hlt, sub_self]
  have ha' : Function.update γ (.inr (.inl b)) (1 : Fin 2) (.inr (.inl a)) = γ (.inr (.inl a)) :=
    Function.update_of_ne hne _ _
  have hb' : Function.update γ (.inr (.inl a)) (1 : Fin 2) (.inr (.inl b)) = γ (.inr (.inl b)) :=
    Function.update_of_ne hne.symm _ _
  rw [arcUp, arcUp, replaceGen_single m _ _ _ γ hb, replaceGen_single m _ _ _ γ ha, map_zsmul,
    map_zsmul, replaceGen_single m _ _ _ _ (ha'.trans ha),
    replaceGen_single m _ _ _ _ (hb'.trans hb),
    smul_smul, smul_smul, Function.update_comm hne, ← neg_smul]
  congr 1
  simp only [genHeight, sub_zero]
  rw [h₁, hp, hp, hp, hp, hu a b hab hb, hu b a hab.symm ha,
    DiscMatching.paritySign_add, DiscMatching.paritySign_add]
  have hlt : m.positionEquiv (.inr (.inl b)) < m.positionEquiv (.inr (.inl a)) ↔
      ¬ m.positionEquiv (.inr (.inl a)) < m.positionEquiv (.inr (.inl b)) :=
    ⟨fun h h' => lt_asymm h h', fun h => lt_of_le_of_ne (not_lt.1 h)
      fun e => hne (m.positionEquiv.injective e).symm⟩
  have s₁ : paritySign (1 : ZMod 2) = -1 := rfl
  have s₀ : paritySign (0 : ZMod 2) = 1 := rfl
  by_cases h : m.positionEquiv (.inr (.inl a)) < m.positionEquiv (.inr (.inl b))
  · rw [if_neg (fun h' => hlt.1 h' h), if_pos h, s₀, s₁]; ring
  · rw [if_pos (hlt.2 h), if_neg h, s₀, s₁]; ring

end LinkMarking

namespace DiscMatching

variable {L : DiscMatching X Y} {s : Knot.MovieStep X Y} {p : ZMod 2} {h : ℤ}
  {f g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

open Classical in
/-- Two maps linear over the outside are equal when they agree at the basis elements that are `1`
outside, times the monomials in the marks inside. -/
theorem eq_of_isOutsideLinear
    (hk : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r')
    (hf : L.IsOutsideLinear n p h f) (hg : L.IsOutsideLinear n p h g) (γ₀ : L.marking.Index n)
    (heq : ∀ γ, (∀ r, L.positions r ≠ none → γ r = γ₀ r) →
      ∀ d : L.marking.MarkVar →₀ ℕ, (∀ x, L.marks x ≠ none → d x = 0) →
        f (Finsupp.single γ (monomial d 1)) = g (Finsupp.single γ (monomial d 1))) :
    f = g := by
  have hX : ∀ (x : L.marking.MarkVar), L.marks x ≠ none → ∀ v, f v = g v →
      f ((MvPolynomial.X x : MvPolynomial L.marking.MarkVar ℚ) • v) =
        g ((MvPolynomial.X x : MvPolynomial L.marking.MarkVar ℚ) • v) := fun x hx v hv => by
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 hx
    rw [hf.1 x x' hx' v, hg.1 x x' hx' v, hv]
  have hgen : ∀ (S : Finset L.marking.Position) (γ : L.marking.Index n),
      (∀ r, L.positions r ≠ none → r ∉ S → γ r = γ₀ r) →
      ∀ d : L.marking.MarkVar →₀ ℕ, (∀ x, L.marks x ≠ none → d x = 0) →
        f (Finsupp.single γ (monomial d 1)) = g (Finsupp.single γ (monomial d 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun γ hγ => heq γ fun r hr => hγ r hr (Finset.notMem_empty r)
    | insert r S _ ih =>
      intro γ hγ d hd
      by_cases hr : L.positions r = none
      · exact ih γ (fun t ht htS => hγ t ht (by
          rw [Finset.mem_insert]; rintro (rfl | h)
          exacts [ht hr, htS h])) d hd
      obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 hr
      let δ := Function.update γ r (γ₀ r)
      have hδ := ih δ (fun t ht htS => by
        by_cases e : t = r
        · subst e; exact Function.update_self _ _ _
        · exact (Function.update_of_ne e _ _).trans (hγ t ht (by simp [e, htS]))) d hd
      have hs : ∀ η : L.marking.Index n, Finsupp.single η (monomial d (1 : ℚ)) =
          monomial d (1 : ℚ) • Finsupp.single η 1 := fun η => by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have h1 := hf.2 r r' hr' (hk r r' hr') (γ₀ r) (γ r) (Finsupp.single δ (monomial d 1))
      have h2 := hg.2 r r' hr' (hk r r' hr') (γ₀ r) (γ r) (Finsupp.single δ (monomial d 1))
      rw [← hδ] at h2
      have key := h1.trans h2.symm
      rw [hs δ, map_smul, LinkMarking.replaceGen_single _ _ _ _ _ (Function.update_self _ _ _),
        show Function.update δ r (γ r) = γ by
          simp only [δ, Function.update_idem, Function.update_eq_self],
        smul_comm, ← hs, map_zsmul, map_zsmul] at key
      exact (L.marking.isUnit_passSign _ _ _ _).smul_left_cancel.1 key
  have hmon : ∀ (d : L.marking.MarkVar →₀ ℕ) (γ : L.marking.Index n),
      f (Finsupp.single γ (monomial d 1)) = g (Finsupp.single γ (monomial d 1)) := by
    intro d
    induction hN : d.degree using Nat.strong_induction_on generalizing d with
    | _ N ih =>
      intro γ
      by_cases hd : ∀ x, L.marks x ≠ none → d x = 0
      · exact hgen Finset.univ γ (fun r _ hr => absurd (Finset.mem_univ r) hr) d hd
      push Not at hd
      obtain ⟨x, hx, hdx⟩ := hd
      obtain ⟨e, rfl⟩ : ∃ e, d = Finsupp.single x 1 + e :=
        ⟨d - Finsupp.single x 1, (add_tsub_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hdx))).symm⟩
      have hlt : e.degree < N := by
        rw [← hN, map_add, Finsupp.degree_single]; omega
      have hsplit : Finsupp.single γ (monomial (Finsupp.single x 1 + e) (1 : ℚ)) =
          (MvPolynomial.X x : MvPolynomial L.marking.MarkVar ℚ) •
            Finsupp.single γ (monomial e (1 : ℚ)) := by
        rw [Finsupp.smul_single, smul_eq_mul, MvPolynomial.X, monomial_mul, one_mul]
      rw [hsplit]
      exact hX x hx _ (ih _ hlt e rfl γ)
  refine Finsupp.lhom_ext fun γ q => ?_
  induction q using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [show monomial d a = a • monomial d (1 : ℚ) by rw [smul_monomial, smul_eq_mul, mul_one],
      ← Finsupp.smul_single, map_smul, map_smul, hmon]
  | add q q' hq hq' => rw [Finsupp.single_add, map_add, map_add, hq, hq']

/-- A multiple of a map linear over the outside is one. -/
theorem isOutsideLinear_smul (c : ℚ) (hf : L.IsOutsideLinear n p h f) :
    L.IsOutsideLinear n p h (c • f) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.1 x x' hx v, smul_comm]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.2 r r' hr e a b v,
      LinearMap.map_smul_of_tower, smul_comm c]

/-- What is inside, by its kind. -/
theorem not_inside_of_hasInside_zero {c a k : ℕ} (hI : L.HasInside c a k) :
    (c = 0 → ∀ x, L.positions (.inl x) ≠ none) ∧
      (a = 0 → ∀ x, L.positions (.inr (.inl x)) ≠ none) ∧ (k = 0 → ∀ x, L.marks x ≠ none) := by
  obtain ⟨hc, ha, hk⟩ := hI
  refine ⟨fun h0 x hx => ?_, fun h0 x hx => ?_, fun h0 x hx => ?_⟩
  · have : Nonempty {x : X.1.Crossing // L.positions (.inl x) = none} := ⟨⟨x, hx⟩⟩
    exact Nat.card_pos.ne' (hc.trans h0)
  · have : Nonempty {x : Fin L.marking.linkArcs.length //
      L.positions (.inr (.inl x)) = none} := ⟨⟨x, hx⟩⟩
    exact Nat.card_pos.ne' (ha.trans h0)
  · have : Nonempty {x // L.marks x = none} := ⟨⟨x, hx⟩⟩
    have : Finite {x // L.marks x = none} := Subtype.finite
    exact Nat.card_pos.ne' (hk.trans h0)

/-- Of one thing inside there is one. -/
theorem eq_of_hasInside_one {c a : ℕ} {k : ℕ} (hI : L.HasInside c a k) :
    (a = 1 → ∀ x y, L.positions (.inr (.inl x)) = none → L.positions (.inr (.inl y)) = none →
      x = y) ∧ (k = 1 → ∀ x y, L.marks x = none → L.marks y = none → x = y) := by
  obtain ⟨-, ha, hk⟩ := hI
  refine ⟨fun h1 x y hx hy => ?_, fun h1 x y hx hy => ?_⟩
  · have := (Nat.card_eq_one_iff_unique.1 (ha.trans h1)).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ :
      {x : Fin L.marking.linkArcs.length // L.positions (.inr (.inl x)) = none}) ⟨y, hy⟩)
  · have := (Nat.card_eq_one_iff_unique.1 (hk.trans h1)).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : {x // L.marks x = none}) ⟨y, hy⟩)

/-- All components being marked across a step, no factor is a circle without marks. -/
theorem IsMadeBy.elim_markless (hL : L.IsMadeBy s) {α : Prop}
    (q : Fin L.marking.marklessLoops.length) : α :=
  Fin.elim0 (Fin.cast (congrArg List.length (LinkMarking.marklessLoops_eq_nil hL.1)) q)

/-- With nothing inside the first diagram every map linear over the outside is determined by its
value at the base element. -/
theorem eq_of_isOutsideLinear_of_none (hL : L.IsMadeBy s) (hI : L.HasInside 0 0 0)
    (hf : L.IsOutsideLinear n p h f) (hg : L.IsOutsideLinear n p h g) (γ₀ : L.marking.Index n)
    (heq : f (Finsupp.single γ₀ 1) = g (Finsupp.single γ₀ 1)) : f = g := by
  obtain ⟨hc, ha, hk⟩ := not_inside_of_hasInside_zero hI
  refine eq_of_isOutsideLinear (fun r r' hr => (hL.2.2.1 r r' hr).1) hf hg γ₀
    fun γ hγ d hd => ?_
  obtain rfl : d = 0 := Finsupp.ext fun x => hd x (hk rfl x)
  obtain rfl : γ = γ₀ := funext fun r => by
    rcases r with c | a | q
    · exact hγ _ (hc rfl c)
    · exact hγ _ (ha rfl a)
    · exact hL.elim_markless q
  exact heq

/-- The map of a circle creation is unique up to sign. -/
theorem exists_smul_of_isUnitMap (hL : L.IsMadeBy s) (hI : L.HasInside 0 0 0)
    (hI' : L.symm.HasInside 0 1 1) (hf : L.IsUnitMap n f) (hg : L.IsUnitMap n g) :
    ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ f = c • g := by
  obtain ⟨⟨γ, hγ, -⟩, ⟨γ', hγ', -⟩⟩ := hL.existsUnique_isBase n
  obtain ⟨hfl, j, x, c, hj, hx, hjx, hc', hv⟩ := hf
  obtain ⟨hgl, j₁, x₁, c₁, hj₁, hx₁, hjx₁, hc₁', hv₁⟩ := hg
  have hc₁ : c₁ ≠ 0 := by rcases hc₁' with h | h <;> simp [h]
  obtain rfl : j = j₁ := (eq_of_hasInside_one hI').1 rfl j j₁ hj hj₁
  refine ⟨c / c₁, by rcases hc' with h | h <;> rcases hc₁' with h₁ | h₁ <;> simp [h, h₁],
    eq_of_isOutsideLinear_of_none hL hI hfl (isOutsideLinear_smul _ hgl) γ ?_⟩
  rw [LinearMap.smul_apply, hv γ γ' hγ hγ', hv₁ γ γ' hγ hγ', smul_smul, div_mul_cancel₀ _ hc₁]

/-- The map of a circle annihilation is unique up to sign. -/
theorem exists_smul_of_isTraceMap (hL : L.IsMadeBy s) (hI : L.HasInside 0 1 1)
    (hf : L.IsTraceMap n f) (hg : L.IsTraceMap n g) :
    ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ f = c • g := by
  classical
  obtain ⟨⟨γ₀, hγ₀, -⟩, ⟨γ', hγ', -⟩⟩ := hL.existsUnique_isBase n
  obtain ⟨hfl, j, x, ζ, hj, hx, hjx, hζ', hv⟩ := hf
  obtain ⟨hgl, j₁, x₁, ζ₁, hj₁, hx₁, hjx₁, hζ₁', hv₁⟩ := hg
  have hζ₁ : ζ₁ ≠ 0 := left_ne_zero_of_mul (b := (n : ℚ) + 1) (by
    rcases hζ₁' with h | h <;> rw [h] <;> norm_num)
  have hζ : ζ / ζ₁ = 1 ∨ ζ / ζ₁ = -1 := by
    rw [← mul_div_mul_right ζ ζ₁ (Nat.cast_add_one_ne_zero n)]
    rcases hζ' with h | h <;> rcases hζ₁' with h₁ | h₁ <;> simp [h, h₁]
  obtain ⟨hj', hx'⟩ := eq_of_hasInside_one hI
  obtain rfl : j = j₁ := hj' rfl j j₁ hj hj₁
  obtain rfl : x = x₁ := hx' rfl x x₁ hx hx₁
  refine ⟨ζ / ζ₁, hζ,
    eq_of_isOutsideLinear (fun r r' hr => (hL.2.2.1 r r' hr).1) hfl (isOutsideLinear_smul _ hgl)
      γ₀ fun γ hγ d hd => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = Finsupp.single x k := ⟨d x, Finsupp.ext fun y => by
    by_cases e : y = x
    · subst e; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne e]
      exact hd y fun hy => e (hx' rfl y x hy hx)⟩
  have hrest : ∀ r, r ≠ .inr (.inl j) → γ r = γ₀ r := fun r hr => by
    rcases r with c | a | q
    · exact hγ _ ((not_inside_of_hasInside_zero hI).1 rfl c)
    · exact hγ _ fun ha => hr (by rw [hj' rfl a j ha hj])
    · exact hL.elim_markless q
  have hmon : monomial (Finsupp.single x k) (1 : ℚ) = MvPolynomial.X x ^ k :=
    (X_pow_eq_monomial).symm
  obtain ⟨h0, h1⟩ := hv γ₀ γ' hγ₀ hγ' k
  obtain ⟨h0', h1'⟩ := hv₁ γ₀ γ' hγ₀ hγ' k
  rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) (γ (.inr (.inl j))) with e | e
  · obtain rfl : γ = γ₀ := funext fun r => by
      by_cases hr : r = .inr (.inl j)
      · subst hr; exact e.trans (hγ₀.2 j).symm
      · exact hrest r hr
    rw [hmon, LinearMap.smul_apply, h0, h0', smul_zero]
  · have hγ1 : Function.update γ₀ (.inr (.inl j)) (1 : Fin 2) = γ := funext fun r => by
      by_cases hr : r = .inr (.inl j)
      · subst hr; rw [Function.update_self]; exact e.symm
      · exact (Function.update_of_ne hr _ _).trans (hrest r hr).symm
    have hs : L.marking.arcUp n j (Finsupp.single γ₀ (MvPolynomial.X x ^ k)) =
        L.marking.passSign n (.inr (.inl j)) γ₀
            (LinkMarking.genParity n (L.marking.kind (.inr (.inl j))) (0 : Fin 2) +
              LinkMarking.genParity n (L.marking.kind (.inr (.inl j))) (1 : Fin 2))
            (LinkMarking.genHeight n (L.marking.kind (.inr (.inl j))) (1 : Fin 2) -
              LinkMarking.genHeight n (L.marking.kind (.inr (.inl j))) (0 : Fin 2)) •
          Finsupp.single γ (MvPolynomial.X x ^ k) := by
      conv_lhs => rw [← mul_one (MvPolynomial.X x ^ k), ← smul_eq_mul, ← Finsupp.smul_single,
        map_smul, LinkMarking.arcUp, LinkMarking.replaceGen_single _ _ _ _ _ (hγ₀.2 j), hγ1,
        smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_zsmul] at h1 h1'
    rw [hmon, LinearMap.smul_apply]
    refine (L.marking.isUnit_passSign _ _ _ _).smul_left_cancel.1 (h1.trans ?_)
    rw [smul_comm, h1']
    split_ifs
    · rw [smul_smul, div_mul_cancel₀ _ hζ₁]
    · rw [smul_zero]

/-- Turning the four boundary marks by a half turn exchanges the two polynomial entries of the
first matrix of `η` up to sign and those of the second without sign. -/
theorem saddleMatrices_rotate (σ : Fin 4 → Fin 4) (hσ : σ = ![2, 3, 0, 1])
    (r : MvPolynomial (Fin 4) ℚ) :
    rename σ ((saddleMatrices n r).1 0 0) = -(saddleMatrices n (rename σ r)).1 1 0 ∧
      rename σ ((saddleMatrices n r).1 1 0) = -(saddleMatrices n (rename σ r)).1 0 0 ∧
      rename σ ((saddleMatrices n r).2 1 0) = (saddleMatrices n (rename σ r)).2 1 1 ∧
      rename σ ((saddleMatrices n r).2 1 1) = (saddleMatrices n (rename σ r)).2 1 0 := by
  subst hσ
  have hp : ∀ a b c : MvPolynomial (Fin 4) ℚ,
      saddlePoly n a b c = C (1 / 2) * tripleGeomSum n a b c := fun _ _ _ => rfl
  have hl : ∀ a b c : MvPolynomial (Fin 4) ℚ, saddlePoly n a b c = saddlePoly n b a c :=
    fun a b c => by rw [hp, hp, tripleGeomSum_swap_left]
  have hr : ∀ a b c : MvPolynomial (Fin 4) ℚ, saddlePoly n a b c = saddlePoly n a c b :=
    fun a b c => by rw [hp, hp, tripleGeomSum_swap_right]
  have hm : ∀ (σ : Fin 4 → Fin 4) (a b c : MvPolynomial (Fin 4) ℚ),
      rename σ (saddlePoly n a b c) = saddlePoly n (rename σ a) (rename σ b) (rename σ c) :=
    fun σ a b c => by simp [saddlePoly, map_sum, map_mul, map_pow]
  -- the four sums under the rotation
  have e₁ : rename (![2, 3, 0, 1] : Fin 4 → Fin 4)
      (saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) =
      saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3) := by
    rw [hm, rename_X, rename_X, rename_X]
    show saddlePoly n (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 0) = _
    rw [hr, hl]
  have e₂ : rename (![2, 3, 0, 1] : Fin 4 → Fin 4)
      (saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 3)) =
      saddlePoly n (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) := by
    rw [hm, rename_X, rename_X, rename_X]
    show saddlePoly n (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 1) = _
    rw [hr, hl]
  have e₃ : rename (![2, 3, 0, 1] : Fin 4 → Fin 4)
      (saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3)) =
      saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) := by
    rw [hm, rename_X, rename_X, rename_X]
    show saddlePoly n (MvPolynomial.X 2) (MvPolynomial.X 0) (MvPolynomial.X 1) = _
    rw [hl, hr]
  have e₄ : rename (![2, 3, 0, 1] : Fin 4 → Fin 4)
      (saddlePoly n (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)) =
      saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 3) := by
    rw [hm, rename_X, rename_X, rename_X]
    show saddlePoly n (MvPolynomial.X 3) (MvPolynomial.X 0) (MvPolynomial.X 1) = _
    rw [hl, hr]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [saddleMatrices, map_add, map_sub, map_neg, e₁, e₂, e₃, e₄] <;> ring

/-- The map of a saddle point is unique up to sign; the two labellings differ by a sign. -/
theorem exists_smul_of_isSaddleMap (hL : L.IsMadeBy s) (hI : L.HasInside 0 2 0)
    (hJ : L.symm.HasInside 0 2 0) (hf : L.IsSaddleMap n 0 f) (hg : L.IsSaddleMap n 0 g) :
    ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ f = c • g := by
  classical
  obtain ⟨⟨γ₀, hγ₀, -⟩, ⟨γ', hγ', -⟩⟩ := hL.existsUnique_isBase n
  obtain ⟨hfl, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', hp₁, hp₂, hq₁, hq₂, hxx, ha₁, ha₂, hb₁,
    hb₂, hv⟩ := hf
  obtain ⟨hgl, k₁, k₂, k₁', k₂', y, y', d, hd, hk, hk', hr₁, hr₂, ht₁, ht₂, hyy, hc₁, hc₂, he₁,
    he₂, hw⟩ := hg
  replace hc : c / d = 1 ∨ c / d = -1 := by
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num
  replace hd : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  -- two arcs inside on each side
  have two : ∀ a, L.positions (.inr (.inl a)) = none → a = j₁ ∨ a = j₂ := by
    intro a ha
    by_contra hne
    rw [not_or] at hne
    have hcard := hI.2.1
    have : 2 < Nat.card {a : Fin L.marking.linkArcs.length //
        L.positions (.inr (.inl a)) = none} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.two_lt_card_iff.2 ⟨⟨a, ha⟩, ⟨j₁, hp₁⟩, ⟨j₂, hp₂⟩,
        fun e => hne.1 (congrArg Subtype.val e), fun e => hne.2 (congrArg Subtype.val e),
        fun e => hj (congrArg Subtype.val e)⟩
    omega
  have two' : ∀ a, L.positions.symm (.inr (.inl a)) = none →
      a = j₁' ∨ a = j₂' := by
    intro a ha
    by_contra hne
    rw [not_or] at hne
    have hcard : Nat.card {a : Fin L.marking'.linkArcs.length //
        L.positions.symm (.inr (.inl a)) = none} = 2 := hJ.2.1
    have : 2 < Nat.card {a : Fin L.marking'.linkArcs.length //
        L.positions.symm (.inr (.inl a)) = none} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.two_lt_card_iff.2 ⟨⟨a, ha⟩, ⟨j₁', hq₁⟩, ⟨j₂', hq₂⟩,
        fun e => hne.1 (congrArg Subtype.val e), fun e => hne.2 (congrArg Subtype.val e),
        fun e => hj' (congrArg Subtype.val e)⟩
    omega
  -- the four marks
  have hmarks : ∀ z, L.marks z ≠ none := (not_inside_of_hasInside_zero hI).2.2 rfl
  have hne : x 3 ≠ x 1 ∧ x 1 ≠ x 3 := by
    have h : x 3 ≠ x 1 := fun e => hj (by
      simpa using (hL.2.2.2.1 (x 3) (hmarks _) (.inr (.inl j₁)) (.inr (.inl j₂)) hp₁ hp₂ 0 0
        (by simp only [LinkMarking.ends, List.getElem?_cons_zero, ha₁])
        (by simp only [LinkMarking.ends, List.getElem?_cons_zero, ha₂, e])).1)
    exact ⟨h, h.symm⟩
  have hne' : x' 1 ≠ x' 3 := fun e => hne.2 (L.marks.inj (hxx 1) (e ▸ hxx 3))
  -- the values of the two maps
  obtain ⟨v₁, v₂, v₃, v₄⟩ := hv γ₀ γ' hγ₀ hγ'
  obtain ⟨w₁, w₂, w₃, w₄⟩ := hw γ₀ γ' hγ₀ hγ'
  suffices H : ∃ t : ℚ, (t = 1 ∨ t = -1) ∧
      f (Finsupp.single γ₀ 1) = (t • g) (Finsupp.single γ₀ 1) ∧
      f (L.marking.arcUp n j₁ (Finsupp.single γ₀ 1)) =
        (t • g) (L.marking.arcUp n j₁ (Finsupp.single γ₀ 1)) ∧
      f (L.marking.arcUp n j₂ (Finsupp.single γ₀ 1)) =
        (t • g) (L.marking.arcUp n j₂ (Finsupp.single γ₀ 1)) ∧
      f (L.marking.arcUp n j₂ (L.marking.arcUp n j₁ (Finsupp.single γ₀ 1))) =
        (t • g) (L.marking.arcUp n j₂ (L.marking.arcUp n j₁ (Finsupp.single γ₀ 1))) by
    obtain ⟨t, ht, g₀, g₁, g₂, g₁₂⟩ := H
    refine ⟨t, ht, eq_of_isOutsideLinear (fun r r' hr => (hL.2.2.1 r r' hr).1) hfl
      (isOutsideLinear_smul _ hgl) γ₀ fun γ hγ e he => ?_⟩
    obtain rfl : e = 0 := Finsupp.ext fun z => he z (hmarks z)
    show f (Finsupp.single γ 1) = (t • g) (Finsupp.single γ 1)
    have hsame : ∀ r, r ≠ .inr (.inl j₁) → r ≠ .inr (.inl j₂) → γ r = γ₀ r := fun r h₁ h₂ => by
      rcases r with c | a | q
      · exact hγ _ ((not_inside_of_hasInside_zero hI).1 rfl c)
      · refine hγ _ fun ha => ?_
        rcases two a ha with rfl | rfl
        exacts [h₁ rfl, h₂ rfl]
      · exact hL.elim_markless q
    have h01 : ∀ u : Fin 2, u = 0 ∨ u = 1 := by decide
    have cancel : ∀ (a : Fin L.marking.linkArcs.length) (δ : L.marking.Index n),
        δ (.inr (.inl a)) = (0 : Fin 2) →
        f (L.marking.arcUp n a (Finsupp.single δ 1)) =
          (t • g) (L.marking.arcUp n a (Finsupp.single δ 1)) →
        f (Finsupp.single (Function.update δ (.inr (.inl a)) (1 : Fin 2)) 1) =
          (t • g) (Finsupp.single (Function.update δ (.inr (.inl a)) (1 : Fin 2)) 1) :=
      fun a δ hδ h => by
        rw [LinkMarking.arcUp, LinkMarking.replaceGen_single _ _ _ _ _ hδ, map_zsmul,
          map_zsmul] at h
        exact (L.marking.isUnit_passSign _ _ _ _).smul_left_cancel.1 h
    have hj0 : (Sum.inr (Sum.inl j₂) : L.marking.Position) ≠ .inr (.inl j₁) := by
      simpa using hj.symm
    rcases h01 (γ (.inr (.inl j₁))) with a | a <;> rcases h01 (γ (.inr (.inl j₂))) with b | b
    · obtain rfl : γ = γ₀ := funext fun r => by
        by_cases h₁ : r = .inr (.inl j₁)
        · subst h₁; exact a.trans (hγ₀.2 j₁).symm
        by_cases h₂ : r = .inr (.inl j₂)
        · subst h₂; exact b.trans (hγ₀.2 j₂).symm
        exact hsame r h₁ h₂
      exact g₀
    · obtain rfl : γ = Function.update γ₀ (.inr (.inl j₂)) (1 : Fin 2) := funext fun r => by
        by_cases h₂ : r = .inr (.inl j₂)
        · subst h₂; rw [Function.update_self]; exact b
        rw [Function.update_of_ne h₂]
        by_cases h₁ : r = .inr (.inl j₁)
        · subst h₁; exact a.trans (hγ₀.2 j₁).symm
        exact hsame r h₁ h₂
      exact cancel _ _ (hγ₀.2 j₂) g₂
    · obtain rfl : γ = Function.update γ₀ (.inr (.inl j₁)) (1 : Fin 2) := funext fun r => by
        by_cases h₁ : r = .inr (.inl j₁)
        · subst h₁; rw [Function.update_self]; exact a
        rw [Function.update_of_ne h₁]
        by_cases h₂ : r = .inr (.inl j₂)
        · subst h₂; exact b.trans (hγ₀.2 j₂).symm
        exact hsame r h₁ h₂
      exact cancel _ _ (hγ₀.2 j₁) g₁
    · obtain rfl : γ = Function.update (Function.update γ₀ (.inr (.inl j₁)) (1 : Fin 2))
          (.inr (.inl j₂)) (1 : Fin 2) := funext fun r => by
        by_cases h₂ : r = .inr (.inl j₂)
        · subst h₂; rw [Function.update_self]; exact b
        rw [Function.update_of_ne h₂]
        by_cases h₁ : r = .inr (.inl j₁)
        · subst h₁; rw [Function.update_self]; exact a
        rw [Function.update_of_ne h₁]
        exact hsame r h₁ h₂
      rw [LinkMarking.arcUp, LinkMarking.arcUp,
        LinkMarking.replaceGen_single _ _ _ _ γ₀ (hγ₀.2 j₁)] at g₁₂
      rw [map_zsmul, map_zsmul, map_zsmul] at g₁₂
      refine cancel _ _ ((Function.update_of_ne hj0 _ _).trans (hγ₀.2 j₂)) ?_
      exact (L.marking.isUnit_passSign _ _ _ _).smul_left_cancel.1 g₁₂
  have hyx : ∀ {σ : Fin 4 → Fin 4}, y = x ∘ σ → y' = x' ∘ σ := fun {σ} e => funext fun i => by
    have h := hyy i
    rw [e] at h
    exact Option.some.inj ((h : L.marks (x (σ i)) = some (y' i)).symm.trans (hxx (σ i)))
  rcases two k₁ hr₁ with ek | ek <;> subst k₁
  · have ek₂ : k₂ = j₂ := (two k₂ hr₂).resolve_left fun e => hk e.symm
    subst k₂
    obtain ⟨e30, e0⟩ := Prod.mk.inj (hc₁.symm.trans ha₁)
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hc₂.symm.trans ha₂)
    have hy : y = x := funext fun i => by fin_cases i <;> assumption
    subst y
    have hy' : y' = x' := hyx (σ := id) rfl
    subst y'
    have ek' : k₁' = j₁' := (two' k₁' ht₁).resolve_right fun e =>
      by
      subst k₁'
      exact hne' (Prod.mk.inj (he₁.symm.trans hb₂)).1
    subst k₁'
    have ek₂' : k₂' = j₂' := (two' k₂' ht₂).resolve_left fun e => hk' e.symm
    subst k₂'
    refine ⟨c / d, hc, ?_, ?_, ?_, ?_⟩ <;>
      rw [LinearMap.smul_apply] <;>
      first
        | rw [v₁, w₁, smul_smul, div_mul_cancel₀ _ hd]
        | rw [v₃, w₃, smul_smul, div_mul_cancel₀ _ hd]
        | rw [v₄, w₄, smul_smul, div_mul_cancel₀ _ hd]
        | rw [v₂, w₂, smul_smul, div_mul_cancel₀ _ hd]
  · have ek₂ : k₂ = j₁ := (two k₂ hr₂).resolve_right fun e => hk e.symm
    subst k₂
    obtain ⟨e3, e0⟩ := Prod.mk.inj (hc₁.symm.trans ha₂)
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hc₂.symm.trans ha₁)
    have hy : y = x ∘ ![2, 3, 0, 1] := funext fun i => by fin_cases i <;> assumption
    subst y
    have hy' : y' = x' ∘ ![2, 3, 0, 1] := hyx rfl
    subst y'
    have ek' : k₁' = j₂' := (two' k₁' ht₁).resolve_left fun e => by
      subst k₁'
      exact hne'.symm (Prod.mk.inj (he₁.symm.trans hb₁)).1
    subst k₁'
    have ek₂' : k₂' = j₁' := (two' k₂' ht₂).resolve_right fun e => hk' e.symm
    subst k₂'
    obtain ⟨r₁, r₂, r₃, r₄⟩ := saddleMatrices_rotate (n := n) ![2, 3, 0, 1] rfl 0
    simp only [map_zero] at r₁ r₂ r₃ r₄
    have rn : ∀ q : MvPolynomial (Fin 4) ℚ, rename (x' ∘ ![2, 3, 0, 1]) q =
        rename x' (rename ![2, 3, 0, 1] q) :=
      fun q => (rename_rename _ _ q).symm
    have m₁ : (saddleMatrices n 0).1 0 1 = 1 ∧ (saddleMatrices n 0).1 1 1 = 1 ∧
        (saddleMatrices n 0).2 0 0 = -1 ∧ (saddleMatrices n 0).2 0 1 = 1 := by
      simp [saddleMatrices]
    obtain ⟨m₀₁, m₁₁, p₀₀, p₀₁⟩ := m₁
    have hab := L.marking.arcUp_arcUp hj γ₀ (hγ₀.2 j₁) (hγ₀.2 j₂)
    have hbb := L.marking'.arcUp_arcUp hj' γ' (hγ'.2 j₁') (hγ'.2 j₂')
    simp only [rn, r₁, r₂, r₃, r₄, m₀₁, m₁₁, p₀₀, p₀₁, map_one, map_neg, one_smul,
      neg_smul] at v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄
    refine ⟨-(c / d), hc.symm.imp neg_eq_iff_eq_neg.2 (congrArg _), ?_, ?_, ?_, ?_⟩ <;>
      rw [LinearMap.smul_apply]
    · rw [v₁, w₁, smul_smul, neg_mul, div_mul_cancel₀ _ hd]
      simp only [smul_add, smul_neg, neg_smul, neg_neg]
      abel
    · rw [v₃, w₄, smul_smul, neg_mul, div_mul_cancel₀ _ hd, hbb]
      simp only [smul_add, smul_neg, neg_smul, neg_neg]
    · rw [v₄, w₃, smul_smul, neg_mul, div_mul_cancel₀ _ hd, hbb]
      simp only [smul_add, smul_neg, neg_smul, neg_neg]
    · rw [hab, map_neg, neg_eq_iff_eq_neg] at w₂
      rw [v₂, w₂, smul_neg, neg_smul, neg_neg, smul_smul, div_mul_cancel₀ _ hd, add_comm]

/-- On the matching of a step the map of a birth or of a death is unique up to sign. -/
theorem IsMorseMap.exists_smul_eq (hk : s.kind ≠ .saddle) (hL : L.IsMadeBy s)
    (hf : L.IsMorseMap n s.kind f) (hg : L.IsMorseMap n s.kind g) :
    ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ f = c • g := by
  have hs := hL.2.2.2.2.2.2.2
  obtain ⟨-, -, -, hf⟩ := hf
  obtain ⟨-, -, -, hg⟩ := hg
  revert hk hs hf hg
  rcases s.kind with _ | _ | _ | _ | _ <;> intro hk hs hf hg
  · exact hf.elim
  · exact hf.elim
  · exact exists_smul_of_isUnitMap hL hs.1 hs.2 hf hg
  · exact exists_smul_of_isTraceMap hL hs.1 hf hg
  · exact absurd rfl hk

/-- On the matching of a step the map of a Morse move is unique up to sign and, on cycles,
boundaries. -/
theorem IsMorseMap.exists_sub_smul_mem_range (hL : L.IsMadeBy s) (hf : L.IsMorseMap n s.kind f)
    (hg : L.IsMorseMap n s.kind g) : ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ ∀ v,
      L.marking.factorDifferential n v = 0 →
        f v - c • g v ∈ LinearMap.range (L.marking'.factorDifferential n) := by
  by_cases hk : s.kind = .saddle
  · have hs := hL.2.2.2.2.2.2.2
    obtain ⟨-, -, hfc, hf⟩ := hf
    obtain ⟨-, -, hgc, hg⟩ := hg
    rw [hk] at hs hfc hgc hf hg
    obtain ⟨r, -, hf⟩ : ∃ r, MatrixFactorization.HasDegree r (2 * (n : ℤ) - 4) ∧
      L.IsSaddleMap n r f := hf
    obtain ⟨r', -, hg⟩ : ∃ r, MatrixFactorization.HasDegree r (2 * (n : ℤ) - 4) ∧
      L.IsSaddleMap n r g := hg
    obtain ⟨K, -, -, hfd, -⟩ := hfc
    obtain ⟨K', -, -, hgd, -⟩ := hgc
    obtain ⟨f₀, hf₀, hfr⟩ := hf.exists_zero hfd
    obtain ⟨g₀, hg₀, hgr⟩ := hg.exists_zero hgd
    obtain ⟨c, hc, rfl⟩ := exists_smul_of_isSaddleMap hL hs.1 hs.2 hf₀ hg₀
    refine ⟨c, hc, fun v hv => ?_⟩
    have h := sub_mem (hfr v hv) (Submodule.smul_of_tower_mem _ c (hgr v hv))
    rw [LinearMap.smul_apply, show ∀ w₁ w₂ w₃ : L.marking'.Chain n,
      w₁ - c • w₃ - c • (w₂ - w₃) = w₁ - c • w₂ from fun _ _ _ => by module] at h
    exact h
  · obtain ⟨c, hc, rfl⟩ := hf.exists_smul_eq hk hL hg
    exact ⟨c, hc, fun v _ => by simp⟩

/-- A multiple of a map induces the multiple. -/
theorem Induces.smul {q : ℤ}
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    (hφ : L.Induces n p 0 q g φ) (c : ℚ) (hcg : L.marking.IsChainMap n L.marking' p 0 q (c • g)) :
    L.Induces n p 0 q (c • g) (c • φ) := by
  refine induces_zero_iff.2 ⟨hcg, fun ε i j v z hv => ?_⟩
  obtain ⟨z', e, r⟩ := (induces_zero_iff.1 hφ).2 ε i j v z hv
  refine ⟨c • z', by rw [LinearMap.smul_apply, e, map_smul], ?_⟩
  rw [LinearMap.smul_apply, LinearMap.map_smul_of_tower]
  exact r.smul c

/-- A morphism that differs on cycles by boundaries from a multiple of another induces that
multiple of its map. -/
theorem Induces.smul_of_sub_mem_range {q : ℤ}
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    (hφ : L.Induces n p 0 q g φ) (hm' : ∀ l, 0 < L.marking'.loopMarks l) {c : ℚ}
    (hf : L.marking.IsChainMap n L.marking' p 0 q f)
    (h : ∀ v, L.marking.factorDifferential n v = 0 →
      f v - c • g v ∈ LinearMap.range (L.marking'.factorDifferential n)) :
    L.Induces n p 0 q f (c • φ) := by
  refine induces_zero_iff.2 ⟨hf, fun ε i j v z hv => ?_⟩
  obtain ⟨z', e, r⟩ := (induces_zero_iff.1 hφ).2 ε i j v z hv
  refine ⟨c • z', by rw [LinearMap.smul_apply, e, map_smul], ?_⟩
  have hv' : L.marking.IsCycle n ε i j v := ⟨hv.1, hv.2.1, hv.2.2.1⟩
  obtain ⟨t, d, -⟩ := isCycle_map hf hv'
  obtain ⟨t', d', -⟩ := isCycle_map hφ.1 hv'
  obtain ⟨u, hu⟩ := h v hv.2.1
  have h0 : KhovanovRozansky.Represents n Y (ε + p) i (j + q)
      (L.marking'.forget n (f v - c • g v)) 0 := by
    refine represents_zero_of_eq (x := L.marking'.forget n u) (z := 0)
      ((hasTridegree_sub_smul t t' c).forget hm') ?_ (fun γ a ha => by simp at ha) (map_zero _) ?_
    · rw [← LinkMarking.forget_factorDifferential hm', ← hu,
        LinkMarking.factorDifferential_factorDifferential, map_zero]
    · rw [map_zero, add_zero, ← hu, LinkMarking.forget_factorDifferential hm']
  simpa using h0.add (r.smul c)

/-- On the matching of a step all choices of the map of a Morse move give one morphism of link
homology up to a nonzero factor. -/
theorem homologyMap_eq_of_isMorseMap (hL : L.IsMadeBy s) (hf : L.IsMorseMap n s.kind f)
    (hg : L.IsMorseMap n s.kind g) {q : ℤ}
    {φ ψ : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}}
    (hφ : L.Induces n 1 0 q f φ.1) (hψ : L.Induces n 1 0 q g ψ.1) :
    (Quot.mk _ φ : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ ψ := by
  obtain ⟨c, hc, hcv⟩ := hf.exists_sub_smul_mem_range hL hg
  refine (Quot.sound ⟨Units.mk0 c (by rcases hc with rfl | rfl <;> norm_num), ?_⟩).symm
  exact Induces.eq hL.1 hφ (hψ.smul_of_sub_mem_range hL.2.1 hφ.1 hcv)

end DiscMatching

end KhovanovRozansky

end
