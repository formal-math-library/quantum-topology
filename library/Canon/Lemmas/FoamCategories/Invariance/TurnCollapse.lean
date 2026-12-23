/-
A crossing next to a turn is the turn.
-/
import Canon.Lemmas.FoamCategories.Invariance.InverseExtremal
import Canon.Lemmas.FoamCategories.Invariance.InvertibleClasses
import Canon.Lemmas.FoamCategories.Invariance.SlideWord
import Canon.Lemmas.FoamCategories.Invariance.TurnTerms

/-!
# A crossing next to a turn

At a node with the labels `l`, `l'` whose sum is `n` the crossing followed by the merger
`E^(l)` of the exchanged labels is a complex of shifts of the merger `E^(l')`.  Its terms are
found by pushing the letters that lower past those that raise: the lowest level occurs once, in
homological degree `min l l'`.  As the crossing is invertible, the complex is this one member.

## Main results

* `FoamCat.wordMultiplicityIn_turn`: the plain word of a term.
* `FoamCat.nonempty_killedTurn_member`: the turn, with its shifts.
-/

universe u v' u'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
  LaurentPolynomial Idempotents Limits HomologicalComplex

noncomputable section

namespace FoamCat

/-- Complexes with only zero terms are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_isZero {V : Type*} [Category V] [Preadditive V]
    {A B : CochainComplex V ℤ} (hA : ∀ j, IsZero (A.X j)) (hB : ∀ j, IsZero (B.X j)) :
    Nonempty (HomotopyEquiv A B) :=
  ⟨{ hom := 0
     inv := 0
     homotopyHomInvId := Homotopy.ofEq (hom_ext _ _ fun j => (hA j).eq_of_src _ _)
     homotopyInvHomId := Homotopy.ofEq (hom_ext _ _ fun j => (hB j).eq_of_src _ _) }⟩

variable {k : Type u} [Field k] {n m : ℕ}

/-- A weight with a coordinate outside `0, …, n` after letters of one kind. -/
theorem not_isBounded_wordAct_replicate (σ : ℤˣ) (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (h : lam (⟨i, by omega⟩ : Fin m) + (σ : ℤ) * r < 0 ∨
      (n : ℤ) < lam (⟨i, by omega⟩ : Fin m) + (σ : ℤ) * r ∨
      lam (⟨i + 1, by omega⟩ : Fin m) - (σ : ℤ) * r < 0 ∨
      (n : ℤ) < lam (⟨i + 1, by omega⟩ : Fin m) - (σ : ℤ) * r) :
    ¬ IsBounded n (wordAct (act (glRoot m)) (List.replicate r (σ, i)) lam) := by
  intro hb
  have h₁ := hb (⟨i, by omega⟩ : Fin m)
  have h₂ := hb (⟨i + 1, by omega⟩ : Fin m)
  rw [(wordAct_replicate_apply σ i lam r).1] at h₁
  rw [(wordAct_replicate_apply σ i lam r).2] at h₂
  omega

section Plain

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] {lam mu : Fin m → ℤ}

/-- The products of quantum integers in the multiplicity of a term of the turn. -/
def turnProduct (i : Fin (m - 1)) (l K p M : ℕ) : LaurentPolynomial ℤ :=
  ∏ j ∈ Finset.range M, qInt (colourVar (glCartan m) i) ((K : ℤ) + j + 1) *
    qInt (colourVar (glCartan m) i) ((l : ℤ) + p - j)

/-- **The plain word of a term of a turn.**  With labels `l`, `l'` at the node and `K + p = l'`
the word `E^(K + M) F^M E^p` is `∏ j < M, [K + j + 1] [l + p - j]` times `E^(K + p)`. -/
theorem wordMultiplicityIn_turn
    (G :
      letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
        (glQ_isWeightedHomogeneous k)
      ((Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam) :
          Shifted (U k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m))) ⟶
        Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
            (glBubble k m) mu)) ⥤ D)
    [G.Additive] {Y : ℤ → D} (tri : IsTriangular k Y) (h0 : ∀ t, 𝟙 (Y t) ≠ 0)
    (hkill :
      letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
        (glQ_isWeightedHomogeneous k)
      ∀ u v : List (Letter (Fin (m - 1))), ¬ IsBounded n (wordAct (act (glRoot m)) v lam) →
        WordMultiplicityIn G Y (u ++ v) 0)
    (i : Fin (m - 1)) {l l' : ℕ} (hl : lam (⟨i, by omega⟩ : Fin m) = l)
    (hl' : lam (⟨i + 1, by omega⟩ : Fin m) = l') (hn : l + l' = n) (K p M : ℕ) (hKp : K + p = l')
    {R : LaurentPolynomial ℤ}
    (hR :
      letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
        (glQ_isWeightedHomogeneous k)
      WordMultiplicityIn G Y (List.replicate l' ((1 : ℤˣ), i)) R) :
    letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
      (glQ_isWeightedHomogeneous k)
    WordMultiplicityIn G Y (List.replicate (K + M) ((1 : ℤˣ), i) ++
      (List.replicate M ((-1 : ℤˣ), i) ++ List.replicate p ((1 : ℤˣ), i)))
      (turnProduct i l K p M * R) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  have hh : (ReductiveDatum.gl m).coroot i
      (wordAct (act (glRoot m)) (List.replicate p ((1 : ℤˣ), i)) lam) + K = (l : ℤ) + p := by
    have e : ∀ x : Fin m → ℤ, (ReductiveDatum.gl m).coroot i x =
        x (⟨i, by omega⟩ : Fin m) - x (⟨i + 1, by omega⟩ : Fin m) := fun x => by
      simp [ReductiveDatum.gl]
    rw [e, (wordAct_replicate_apply _ i lam p).1, (wordAct_replicate_apply _ i lam p).2, hl, hl']
    simp only [Units.val_one, one_mul]
    omega
  have := wordMultiplicity_lower (C := glCartan m) G tri h0 (1 : ℤˣ) i
    (List.replicate p ((1 : ℤˣ), i)) K M (fun u => ?_) [] (R := R) ?_
  · simpa [turnProduct, ← hh] using this
  · refine hkill u _ ?_
    rw [List.replicate_append_replicate]
    exact not_isBounded_wordAct_replicate 1 i lam _ (by
      rw [hl, hl']
      simp only [Units.val_one, one_mul]
      omega)
  · rw [List.nil_append, List.replicate_append_replicate, hKp]
    exact hR

end Plain

/-- The lowest term of the products in the multiplicity of a term of a turn. -/
theorem hasBottom_turnProduct (i : Fin (m - 1)) (l K p M : ℕ) (hM : M ≤ l + p) :
    HasBottom (turnProduct i l K p M) ((M : ℤ) * (1 - ((l : ℤ) + K + p))) := by
  have h := HasBottom.prod (Finset.range M)
    (d := fun j : ℕ => (1 - ((K : ℤ) + j + 1)) + (1 - ((l : ℤ) + p - j)))
    fun j hj => (HasBottom.qInt (r := (K : ℤ) + j + 1) (by omega)).mul
      (HasBottom.qInt (r := (l : ℤ) + p - j) (by have := Finset.mem_range.1 hj; omega))
  have e : ∑ j ∈ Finset.range M, ((1 - ((K : ℤ) + j + 1)) + (1 - ((l : ℤ) + p - j))) =
      (M : ℤ) * (1 - ((l : ℤ) + K + p)) := by
    clear h hM
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [e] at h
  exact h

section Killed

variable (i : Fin (m - 1)) (lam mu : Fin m → ℤ)

/-- The crossing followed by the merger of the exchanged labels. -/
def killedTurn (k : Type u) [Field k] (n : ℕ) (r : ℕ)
    (hv : glReflect i lam + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, r)] = mu) :
    BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu) :=
  hcompComplex (killedRickard (k := k) n i lam (glReflect i lam) rfl false)
    (singleComplex ((toKilled n (glReflect i lam) mu).obj
      (glDivPowObj (k := k) [((1 : ℤˣ), i, r)] (glReflect i lam) mu hv 0)))

/-- The exponents of the term of degree `s` of a turn. -/
abbrev turnExponents (l : ℕ) (s : ℕ) : List (ℤˣ × Fin (m - 1) × ℕ) :=
  ((1 : ℤˣ), i, l) :: twoBlock (rickardSign ((ReductiveDatum.gl m).coroot i lam)) i
    (((ReductiveDatum.gl m).coroot i lam).natAbs + s) s

variable {i lam mu}

/-- The word of a term ends at the merged labels. -/
theorem add_wtDiv_turnExponents {l : ℕ}
    (hv : glReflect i lam + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, l)] = mu) (s : ℕ) :
    lam + Udot.wtDiv (glRoot m) (turnExponents i lam l s) = mu := by
  have h : lam + Udot.wtDiv (glRoot m)
      (twoBlock (rickardSign ((ReductiveDatum.gl m).coroot i lam)) i
      (((ReductiveDatum.gl m).coroot i lam).natAbs + s) s) = glReflect i lam :=
    add_wtDiv_twoBlock (glRoot m) (ReductiveDatum.gl m).coroot
      (rickardSign_mul ((ReductiveDatum.gl m).coroot i lam) s)
  rw [← hv, ← h]
  simp [Udot.wtDiv, turnExponents]
  abel

/-- The terms of a turn. -/
theorem nonempty_killedTurn_X {l : ℕ}
    (hv : glReflect i lam + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, l)] = mu) (s : ℕ) :
    Nonempty ((killedTurn i lam mu k n l hv).1.X s ≅ (toKilled (k := k) n lam mu).obj
      (glDivPowObj (turnExponents i lam l s) lam mu (add_wtDiv_turnExponents hv s)
          (-(s : ℤ)))) := by
  obtain ⟨e⟩ := nonempty_toKilled_divPow_comp (k := k) (n := n)
    (twoBlock (rickardSign ((ReductiveDatum.gl m).coroot i lam)) i
      (((ReductiveDatum.gl m).coroot i lam).natAbs + s) s) [((1 : ℤˣ), i, l)] lam (glReflect i lam)
    mu (add_wtDiv_twoBlock (glRoot m) (ReductiveDatum.gl m).coroot
      (rickardSign_mul ((ReductiveDatum.gl m).coroot i lam) s)) hv (add_wtDiv_turnExponents hv s)
    (-(s : ℤ)) 0
  refine ⟨((HomologicalComplex.eval _ (ComplexShape.up ℤ) (s : ℤ)).mapIso
    (hcompComplexSingleIso _ _)) ≪≫ whiskerRightIso (eqToIso ?_) _ ≪≫ e ≪≫
        eqToIso (by rw [add_zero]; rfl)⟩
  show (toKilled (k := k) n lam (glReflect i lam)).obj (glDivPowObj _ lam (glReflect i lam) _
    (-(((glCartan m).d i : ℤ) * s))) = _
  congr 2
  simp [glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm]

/-- In negative degrees a turn has no terms. -/
theorem isZero_killedTurn_X {l : ℕ}
    (hv : glReflect i lam + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, l)] = mu) {j : ℤ} (hj : j < 0) :
    IsZero ((killedTurn i lam mu k n l hv).1.X j) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = Int.negSucc r := ⟨(-j - 1).toNat, by
    rw [Int.negSucc_eq]; omega⟩
  have h : IsZero ((killedRickard (k := k) n i lam (glReflect i lam) rfl false).1.X
      (Int.negSucc r)) := (IsZero.iff_id_eq_zero _).2 (id_killedFunctor_reflectZero_eq_zero i lam)
  refine IsZero.of_iso ?_ ((HomologicalComplex.eval _ (ComplexShape.up ℤ) (Int.negSucc r)).mapIso
    (hcompComplexSingleIso _ _))
  exact ((postcomposing (killedWeight (k := k) n lam) (killedWeight n (glReflect i lam))
    (killedWeight n mu)).obj _).map_isZero h

/-- Words through unbounded weights have multiplicity zero. -/
theorem plainMultiplicity_zero {lam mu : Fin m → ℤ}
    (Y : ℤ → (killedWeight (k := k) n lam ⟶ killedWeight n mu))
    (u v : List (Letter (Fin (m - 1)))) (h : ¬ IsBounded n (wordAct (act (glRoot m)) v lam)) :
    PlainMultiplicity Y (u ++ v) 0 := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  intro hw s
  rw [mul_zero]
  exact HasMultiplicity.of_id_eq_zero (id_objectQuotient_eq_zero ⟨_, s, ⟨u, v, rfl, h⟩, rfl⟩)

/-- The plain word of a term, as a word in three blocks or through an unbounded weight. -/
theorem turnExponents_cases {l l' : ℕ} (hl : lam (⟨i, by omega⟩ : Fin m) = l)
    (hl' : lam (⟨i + 1, by omega⟩ : Fin m) = l') (hn : l + l' = n) (s : ℕ) :
    (min l l' < s ∧ ∃ u v, plainWord (turnExponents i lam l s) = u ++ v ∧
      ¬ IsBounded n (wordAct (act (glRoot m)) v lam)) ∨
    (s ≤ min l l' ∧ ∃ K p M, plainWord (turnExponents i lam l s) =
        List.replicate (K + M) ((1 : ℤˣ), i) ++
          (List.replicate M ((-1 : ℤˣ), i) ++ List.replicate p ((1 : ℤˣ), i)) ∧
      K + p = l' ∧ M ≤ l + p ∧
      ((l' ≤ l ∧ K + s = l' ∧ M + l' = l + s ∧
          ((ReductiveDatum.gl m).coroot i lam).natAbs + s = M) ∨
        (l < l' ∧ K = l' ∧ M = s ∧
          ((ReductiveDatum.gl m).coroot i lam).natAbs + s + l = l' + s))) := by
  have hh : (ReductiveDatum.gl m).coroot i lam = (l : ℤ) - l' := by
    simp [ReductiveDatum.gl, hl, hl']
  rcases lt_or_ge l l' with hlt | hge
  · have hplain : plainWord (turnExponents i lam l s) = List.replicate (l' + s) ((1 : ℤˣ), i) ++
        List.replicate s ((-1 : ℤˣ), i) := by
      have hsgn : rickardSign ((ReductiveDatum.gl m).coroot i lam) = 1 := by
        rw [hh, rickardSign, if_neg (by omega)]
      have habs : ((ReductiveDatum.gl m).coroot i lam).natAbs = l' - l := by rw [hh]; omega
      rw [turnExponents, hsgn, habs]
      simp only [plainWord, twoBlock, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← List.append_assoc, List.replicate_append_replicate,
        show l + (l' - l + s) = l' + s by omega]
    by_cases hs : s ≤ l
    · refine Or.inr ⟨le_min hs (by omega), l', 0, s, by simpa using hplain, rfl, by omega,
        Or.inr ⟨hlt, rfl, rfl, ?_⟩⟩
      rw [hh]
      omega
    · refine Or.inl ⟨lt_of_le_of_lt (min_le_left _ _) (by omega), _, _, hplain, ?_⟩
      exact not_isBounded_wordAct_replicate _ i lam s (by
        rw [hl, hl']
        simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
        omega)
  · have hsgn : rickardSign ((ReductiveDatum.gl m).coroot i lam) = -1 := by
      rw [hh, rickardSign, if_pos (by omega)]
    have habs : ((ReductiveDatum.gl m).coroot i lam).natAbs = l - l' := by rw [hh]; omega
    have hplain : plainWord (turnExponents i lam l s) = List.replicate l ((1 : ℤˣ), i) ++
        (List.replicate (l - l' + s) ((-1 : ℤˣ), i) ++ List.replicate s ((1 : ℤˣ), i)) := by
      rw [turnExponents, hsgn, habs]
      simp [plainWord, twoBlock]
    by_cases hs : s ≤ l'
    · refine Or.inr ⟨le_min (by omega) hs, l' - s, s, l - l' + s, ?_, by omega, by omega,
        Or.inl ⟨hge, by omega, by omega, by omega⟩⟩
      rw [hplain, show l' - s + (l - l' + s) = l by omega]
    · refine Or.inl ⟨lt_of_le_of_lt (min_le_right _ _) (by omega),
        List.replicate l ((1 : ℤˣ), i) ++ List.replicate (l - l' + s) ((-1 : ℤˣ), i),
        List.replicate s ((1 : ℤˣ), i), by rw [hplain, List.append_assoc], ?_⟩
      exact not_isBounded_wordAct_replicate _ i lam s (by
        rw [hl, hl']
        simp only [Units.val_one, one_mul]
        omega)

/-- The levels of the lowest terms: strictly decreasing up to the degree `min l l'`. -/
theorem turn_level {l l' s K p M a : ℕ} (hs : s ≤ min l l') (hKp : K + p = l')
    (h : (l' ≤ l ∧ K + s = l' ∧ M + l' = l + s ∧ a = M) ∨
      (l < l' ∧ K = l' ∧ M = s ∧ a + l = l' + s)) :
    ((s = min l l' → (M : ℤ) * (1 - ((l : ℤ) + K + p)) - (l'.choose 2 : ℤ) + (l.choose 2 : ℤ) +
        (a.choose 2 : ℤ) + (s.choose 2 : ℤ) - s =
        -(((min l l' : ℕ) : ℤ) * ((max l l' : ℕ) : ℤ)) - ((min l l' : ℕ) : ℤ)) ∧
      (s < min l l' → -(((min l l' : ℕ) : ℤ) * ((max l l' : ℕ) : ℤ)) - ((min l l' : ℕ) : ℤ) <
        (M : ℤ) * (1 - ((l : ℤ) + K + p)) - (l'.choose 2 : ℤ) + (l.choose 2 : ℤ) +
          (a.choose 2 : ℤ) + (s.choose 2 : ℤ) - s)) := by
  have c2 : ∀ b : ℕ, (b.choose 2 : ℤ) * 2 = (b : ℤ) * ((b : ℤ) - 1) := fun b => by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      linear_combination ih
  have h1 := c2 l'
  have h2 := c2 l
  have h3 := c2 a
  have h4 := c2 s
  have hKp' : (K : ℤ) + p = l' := by exact_mod_cast hKp
  rcases h with ⟨hle, hK, hM, rfl⟩ | ⟨hlt, rfl, rfl, ha⟩
  · rw [min_eq_right hle, max_eq_left hle] at *
    obtain ⟨e, rfl⟩ : ∃ e, l' = s + e := ⟨l' - s, by omega⟩
    have hM' : (a : ℤ) = l - e := by omega
    have hKp'' : (K : ℤ) + p = s + e := by omega
    push_cast at *
    constructor
    · intro he
      obtain rfl : e = 0 := by omega
      push_cast at *
      nlinarith
    · intro he
      have : (1 : ℤ) ≤ e := by omega
      nlinarith
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at *
    obtain ⟨e, rfl⟩ : ∃ e, l = M + e := ⟨l - M, by omega⟩
    have ha' : (a : ℤ) = K - e := by omega
    have hp : (p : ℤ) = 0 := by omega
    push_cast at *
    constructor
    · intro he
      obtain rfl : e = 0 := by omega
      push_cast at *
      nlinarith
    · intro he
      have : (1 : ℤ) ≤ e := by omega
      nlinarith

/-- **A crossing next to a turn is the turn.**  Let the labels at the node be `l`, `l'` with sum
`n` and the crossing have an inverse there.  Then the crossing followed by the merger `E^(l)` of
the exchanged labels is the merger `E^(l')` alone in degree `min l l'`, shifted by
`-(l l') - min l l'`. -/
theorem nonempty_killedTurn_member {l l' : ℕ} (hl : lam (⟨i, by omega⟩ : Fin m) = l)
    (hl' : lam (⟨i + 1, by omega⟩ : Fin m) = l') (hn : l + l' = n)
    (hv : glReflect i lam + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, l)] = mu)
    (hw : lam + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, l')] = mu)
    (hTK : Nonempty (HomotopyEquiv
      (hcompComplex (killedRickard (k := k) n i lam (glReflect i lam) rfl false)
        (killedRickard n i (glReflect i lam) lam (glReflect_glReflect i lam) true)).1
      (identityComplex (killedWeight n lam)).1))
    (hKT : Nonempty (HomotopyEquiv
      (hcompComplex (killedRickard (k := k) n i (glReflect i lam) lam (glReflect_glReflect i lam)
          true) (killedRickard n i lam (glReflect i lam) rfl false)).1
      (identityComplex (killedWeight n (glReflect i lam))).1))
    [HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n mu)] :
    Nonempty (HomotopyEquiv (killedTurn i lam mu k n l hv).1
      ((single (killedWeight (k := k) n lam ⟶ killedWeight n mu) (ComplexShape.up ℤ)
          (min l l' : ℕ)).obj ((toKilled n lam mu).obj (glDivPowObj [((1 : ℤˣ), i, l')] lam mu hw
            (-(((min l l' : ℕ) : ℤ) * ((max l l' : ℕ) : ℤ)) - ((min l l' : ℕ) : ℤ)))))) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  let Y : ℤ → (killedWeight (k := k) n lam ⟶ killedWeight n mu) := fun t =>
    (toKilled (k := k) n lam mu).obj (glDivPowObj (k := k) [((1 : ℤˣ), i, l')] lam mu hw t)
  set L : ℤ := -(((min l l' : ℕ) : ℤ) * ((max l l' : ℕ) : ℤ)) - ((min l l' : ℕ) : ℤ) with hL
  set C := killedTurn i lam mu k n l hv with hC
  have tri : IsTriangular k Y := isTriangular_killed_block (k := k)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) 1 i l' lam mu hw
  have eY : ∀ a b, Nonempty ((killedShiftFunctor (k := k) n lam mu a).obj (Y b) ≅ Y (a + b)) :=
    fun a b => nonempty_killedShift_divPow _ lam mu hw b a
  have : (glKilledWords k n lam mu).Additive :=
    inferInstanceAs (idKaroubi (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot
        (glQ k m) (glBubble k m) lam) :
          Shifted (U k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)))
      (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu)) ⋙
        killedFunctor (k := k) (α := glRoot m) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
          (c := glBubble k m) {nu | ¬ IsBounded n nu} lam mu).Additive
  have hid : PlainMultiplicity Y (List.replicate l' ((1 : ℤˣ), i))
      (qFactorial (colourVar (glCartan m) i) l') := by
    have h := wordMultiplicityIn_plainWord (C := glCartan m)
      (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
      (hQ := glQ_isWeightedHomogeneous k) (killedFunctor (k := k) (α := glRoot m)
        (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m)
        {nu | ¬ IsBounded n nu} lam mu) [((1 : ℤˣ), i, l')] hw
    simp only [plainWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    exact h
  by_cases hz : 𝟙 (Y 0) = 0
  · -- the merger is killed, and so is every term
    have hY : ∀ t, 𝟙 (Y t) = 0 := fun t => by
      obtain ⟨φ⟩ := eY t 0
      have h1 := congrArg (killedShiftFunctor (k := k) n lam mu t).map hz
      rw [CategoryTheory.Functor.map_id, Functor.map_zero] at h1
      have h2 : 𝟙 (Y (t + 0)) = 0 := by
        rw [← φ.inv_hom_id, ← Category.id_comp φ.hom, h1, zero_comp, comp_zero]
      rwa [add_zero] at h2
    refine nonempty_homotopyEquiv_of_isZero (fun j => ?_) fun j => ?_
    · rcases lt_or_ge j 0 with hj | hj
      · exact isZero_killedTurn_X hv hj
      obtain ⟨s, rfl⟩ : ∃ s : ℕ, j = s := ⟨j.toNat, (Int.toNat_of_nonneg hj).symm⟩
      obtain ⟨e⟩ := nonempty_killedTurn_X (k := k) (n := n) hv s
      refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) e
      have hplain : ∀ (hx : wordAct (act (glRoot m)) (plainWord (turnExponents i lam l s)) lam = mu)
          (t : ℤ), 𝟙 ((glKilledWords k n lam mu).obj (Shifted.Hom.mk
            (homMk (plainWord (turnExponents i lam l s)) hx :
              U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam ⟶
                U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu) t)) =
                    0 := by
        intro hx t
        refine id_eq_zero_of_forall_triangular (k := k) _ fun J _ Y' tri' h0 => ?_
        have kill : ∀ u v : List (Letter (Fin (m - 1))),
            ¬ IsBounded n (wordAct (act (glRoot m)) v lam) →
            WordMultiplicityIn (glKilledWords k n lam mu ⋙ J) Y' (u ++ v) 0 := fun u v hv hu t => by
          rw [mul_zero]
          refine HasMultiplicity.of_id_eq_zero ?_
          rw [Functor.comp_obj, ← J.map_id]
          exact (congrArg J.map (id_objectQuotient_eq_zero ⟨_, t, ⟨u, v, rfl, hv⟩, rfl⟩)).trans
            (J.map_zero _ _)
        have hres : WordMultiplicityIn (glKilledWords k n lam mu ⋙ J) Y'
            (plainWord (turnExponents i lam l s)) 0 := by
          rcases turnExponents_cases hl hl' hn s with ⟨-, u, v, hp, hbd⟩ | ⟨-, K, p, M,
              hp, hKp, -, -⟩
          · rw [hp]
            exact kill u v hbd
          · rw [hp]
            have := wordMultiplicityIn_turn (glKilledWords k n lam mu ⋙ J) tri' h0 kill i hl hl' hn
              K p M hKp (R := 0) (fun hu t => by
                rw [mul_zero]
                exact HasMultiplicity.of_id_eq_zero
                    (((hid hu t).map J (Y' := fun b => J.obj (Y b)) (a := 0)
                  fun b => eqToIso (congrArg (fun c => J.obj (Y c))
                      (zero_add b).symm)).id_eq_zero_of_forall fun b => by
                  rw [← J.map_id, hY, J.map_zero]))
            simpa using this
        have := hres hx t
        rw [mul_zero] at this
        exact this.id_eq_zero
      obtain ⟨M, _, _, d, ⟨Δ⟩, hd⟩ := wordMultiplicityIn_plainWord (C := glCartan m)
        (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
        (hQ := glQ_isWeightedHomogeneous k) (killedFunctor (k := k) (α := glRoot m)
          (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m)
          {nu | ¬ IsBounded n nu} lam mu) (turnExponents i lam l s) (add_wtDiv_turnExponents hv s)
        ((wordAct_plainWord (glRoot m) _ lam).trans (add_wtDiv_turnExponents hv s)) 0
      rw [T_zero, one_mul] at hd
      obtain ⟨x⟩ : Nonempty M := by
        by_contra hM
        have := not_nonempty_iff.1 hM
        rw [Fintype.sum_empty] at hd
        exact prod_qFactorial_ne_zero (turnExponents i lam l s) hd.symm
      obtain ⟨φ⟩ := nonempty_killedShift_divPow (k := k) (n := n) (turnExponents i lam l s) lam mu
        (add_wtDiv_turnExponents hv s) (d x) (-(s : ℤ) - d x)
      have h0x : 𝟙 ((toKilled (k := k) n lam mu).obj (glDivPowObj (turnExponents i lam l s) lam mu
          (add_wtDiv_turnExponents hv s) (d x))) = 0 := by
        refine (Δ.incl_proj_self x (Finset.mem_univ x)).symm.trans ?_
        refine (congrArg (Δ.incl x ≫ ·) (Category.id_comp _).symm).trans ?_
        refine (congrArg (fun f => Δ.incl x ≫ f ≫ Δ.proj x) (hplain _ _)).trans ?_
        exact (congrArg (Δ.incl x ≫ ·) zero_comp).trans comp_zero
      have h1 := congrArg (killedShiftFunctor (k := k) n lam mu (-(s : ℤ) - d x)).map h0x
      rw [CategoryTheory.Functor.map_id, Functor.map_zero] at h1
      have h2 : 𝟙 ((toKilled (k := k) n lam mu).obj (glDivPowObj (turnExponents i lam l s) lam mu
          (add_wtDiv_turnExponents hv s) (-(s : ℤ) - d x + d x))) = 0 := by
        rw [← φ.inv_hom_id, ← Category.id_comp φ.hom, h1, zero_comp, comp_zero]
      rwa [sub_add_cancel] at h2
    · by_cases hj : j = ((min l l' : ℕ) : ℤ)
      · subst hj
        exact IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (hY L))
          (singleObjXSelf (ComplexShape.up ℤ) _ _)
      · exact isZero_single_obj_X (ComplexShape.up ℤ) _ _ j hj
  have h0 : ∀ t, 𝟙 (Y t) ≠ 0 := fun t ht => hz (by
    obtain ⟨φ⟩ := eY (-t) t
    have h1 := congrArg (killedShiftFunctor (k := k) n lam mu (-t)).map ht
    rw [CategoryTheory.Functor.map_id, Functor.map_zero] at h1
    have h2 : 𝟙 (Y (-t + t)) = 0 := by
      rw [← φ.inv_hom_id, ← Category.id_comp φ.hom, h1, zero_comp, comp_zero]
    rwa [neg_add_cancel] at h2)
  -- the multiplicities of the terms
  have hterm : ∀ j, ∃ P, HasMultiplicity Y (C.1.X j) P ∧
      (j = ((min l l' : ℕ) : ℤ) → P.coeff L = 1) ∧ (j ≠ ((min l l' : ℕ) : ℤ) → P.coeff L = 0) := by
    intro j
    rcases lt_or_ge j 0 with hj | hj
    · exact ⟨0, HasMultiplicity.of_id_eq_zero ((IsZero.iff_id_eq_zero _).1
        (isZero_killedTurn_X hv hj)), fun e => by omega, fun _ => rfl⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, j = s := ⟨j.toNat, (Int.toNat_of_nonneg hj).symm⟩
    obtain ⟨e⟩ := nonempty_killedTurn_X (k := k) (n := n) hv s
    rcases turnExponents_cases hl hl' hn s with ⟨hs, u, v, hp, hbd⟩ |
      ⟨hs, K, p, M, hp, hKp, hMl, hcase⟩
    · obtain ⟨P₀, hP₀, hmult⟩ := exists_multiplicity_glDivPow tri h0 eY (turnExponents i lam l s)
        (add_wtDiv_turnExponents hv s) (P := 0) (by rw [hp]; exact plainMultiplicity_zero Y u v hbd)
      obtain rfl : P₀ = 0 := (mul_eq_zero.1 hP₀).resolve_right (prod_qFactorial_ne_zero _)
      refine ⟨_, HasMultiplicity.of_iso e (hmult _), fun he => ?_, fun _ => by simp⟩
      rw [Nat.cast_inj] at he
      omega
    · obtain ⟨P₀, hP₀, hmult⟩ := exists_multiplicity_glDivPow tri h0 eY (turnExponents i lam l s)
        (add_wtDiv_turnExponents hv s) (P := turnProduct i l K p M *
          qFactorial (colourVar (glCartan m) i) l') (by
        rw [hp]
        exact wordMultiplicityIn_turn (glKilledWords k n lam mu) tri h0
          (fun u v => plainMultiplicity_zero Y u v) i hl hl' hn K p M hKp
          hid)
      set a := ((ReductiveDatum.gl m).coroot i lam).natAbs + s with ha
      have hF : ((turnExponents i lam l s).map fun x =>
          qFactorial (colourVar (glCartan m) x.2.1) x.2.2).prod =
          qFactorial (colourVar (glCartan m) i) l * (qFactorial (colourVar (glCartan m) i) a *
            qFactorial (colourVar (glCartan m) i) s) := by
        simp [turnExponents, twoBlock, ha]
      have hbot : HasBottom (T (-(s : ℤ)) * P₀) ((M : ℤ) * (1 - ((l : ℤ) + K + p)) -
          (l'.choose 2 : ℤ) + (l.choose 2 : ℤ) + (a.choose 2 : ℤ) + (s.choose 2 : ℤ) - s) := by
        rw [hF] at hP₀
        have h := (HasBottom.T' (-(s : ℤ))).mul (HasBottom.of_mul
          ((HasBottom.qFactorial l).mul ((HasBottom.qFactorial a).mul (HasBottom.qFactorial s)))
          (hP₀.symm ▸ (hasBottom_turnProduct i l K p M hMl).mul (HasBottom.qFactorial l')))
        convert h using 1
        ring
      obtain ⟨heq, hlt⟩ := turn_level hs hKp hcase
      refine ⟨_, HasMultiplicity.of_iso e (hmult _), fun he => ?_, fun he => ?_⟩
      · rw [hL, ← heq (by exact_mod_cast he)]
        exact hbot.coeff_self
      · exact hbot.coeff_eq_zero (hlt (lt_of_le_of_ne hs (by exact_mod_cast he)))
  choose Q hQ hQ₁ hQ₀ using hterm
  -- the units at the merged labels
  have hnil : mu + Udot.wtDiv (glRoot m) [] = mu := by simp [Udot.wtDiv]
  let Uu : ℤ → (killedWeight (k := k) n mu ⟶ killedWeight n mu) := fun t =>
    (toKilled (k := k) n mu mu).obj (glDivPowObj (k := k) [] mu mu hnil t)
  obtain ⟨e₀⟩ : Nonempty (Uu 0 ≅ 𝟙 (killedWeight (k := k) n mu)) := by
    obtain ⟨eu⟩ := nonempty_killed_iso_of_wordMultiplicity (k := k)
      (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
      (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
      (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
      (isUnit_coeff_glQ k) ([] : List (ℤˣ × Fin (m - 1) × ℕ)) hnil
      (fun _ => by simpa [plainWord] using WordMultiplicity.nil (glKilledUnit k n mu))
    exact ⟨eu ≪≫ eqToIso (killedWord_nil (k := k) (n := n) mu)⟩
  obtain ⟨ec⟩ : Nonempty (HomotopyEquiv
      (hcompComplex (killedRickard (k := k) n i (glReflect i lam) lam (glReflect_glReflect i lam)
        true) C).1 (singleComplex ((toKilled (k := k) n (glReflect i lam) mu).obj
          (glDivPowObj (k := k) [((1 : ℤˣ), i, l)] (glReflect i lam) mu hv 0))).1) := by
    obtain ⟨e⟩ := hKT
    exact ⟨(HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans
      ((hcompComplexHomotopyEquiv e (.refl _)).trans
        (HomotopyEquiv.ofIso (hcompComplexLeftUnitor _)))⟩
  have triv : IsTriangular k fun t => (toKilled (k := k) n (glReflect i lam) mu).obj
      (glDivPowObj (k := k) [((1 : ℤˣ), i, l)] (glReflect i lam) mu hv t) :=
    isTriangular_killed_block (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
      (c := glBubble k m) (C := glCartan m)
      (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
      (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
      (isUnit_coeff_glQ k) 1 i l (glReflect i lam) mu hv
  refine nonempty_homotopyEquiv_member_of_invertible (k := k) tri h0 Uu
    (fun a b => (nonempty_toKilled_divPow_comp [] [] mu mu mu hnil hnil hnil b a).some ≪≫
      eqToIso (by rw [add_comm b a]; rfl)) e₀
    (fun a b => (nonempty_toKilled_divPow_comp [((1 : ℤˣ), i, l')] [] lam mu mu hw hnil
        hw b a).some ≪≫
      eqToIso (by rw [add_comm b a]; rfl))
    (killedRickard (k := k) n i lam (glReflect i lam) rfl false) _ hTK C ⟨ec⟩ (fun ψ hψ => ?_)
    hQ (hQ₁ _ rfl) fun j hj => hQ₀ j hj
  obtain ⟨c, rfl⟩ := triv.exists_smul 0 ψ
  rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, smul_smul] at hψ
  by_cases hc : c * c = c
  · rcases mul_right_eq_self₀.1 hc with rfl | rfl
    · exact Or.inr (one_smul k _)
    · exact Or.inl (zero_smul k _)
  · refine Or.inl ?_
    have h := sub_eq_zero.2 hψ
    rw [← sub_smul] at h
    rcases smul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hc
    · rw [h, smul_zero]

end Killed

end FoamCat

end
