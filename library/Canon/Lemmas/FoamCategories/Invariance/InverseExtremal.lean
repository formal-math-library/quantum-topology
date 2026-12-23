/-
A crossing with an extremal label is undone by the opposite crossing.
-/
import Canon.Lemmas.FoamCategories.Complexes.TwoTerm
import Canon.Lemmas.FoamCategories.Invariance.KilledWords

/-!
# Crossings with an extremal label

Where one of the labels at the node `i` is `0` or `n`, the Rickard complexes without the
unbounded weights have a single term, the divided power that exchanges the two labels, and two
opposite ones compose to the identity.

* `FoamCat.killedCrossingPair`: the composite of a Rickard complex and the opposite one.
* `FoamCat.nonempty_killedRickard_single`: the single term.
* `FoamCat.nonempty_killedCrossingPair_identity_of_extremal`: the composite is the identity.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- The reflection of a weight at a node, read at the left upright. -/
theorem glReflect_apply_left (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    glReflect i lam (⟨i, by omega⟩ : Fin m) = lam (⟨i + 1, by omega⟩ : Fin m) := by
  simp [glRoot, ReductiveDatum.gl, Fin.ext_iff]

/-- The reflection of a weight at a node, read at the right upright. -/
theorem glReflect_apply_right (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    glReflect i lam (⟨i + 1, by omega⟩ : Fin m) = lam (⟨i, by omega⟩ : Fin m) := by
  simp [glRoot, ReductiveDatum.gl, Fin.ext_iff]

/-- Reflecting twice gives the weight back. -/
theorem glReflect_glReflect (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    glReflect i (glReflect i lam) = lam := by
  have h : (ReductiveDatum.gl m).coroot i (glRoot m i) = 2 := by
    simp [glRoot, ReductiveDatum.gl, Fin.ext_iff]
  simp only [glReflect, map_sub, map_zsmul, h, smul_eq_mul]
  rw [sub_sub, ← add_smul, show ((ReductiveDatum.gl m).coroot i lam +
    ((ReductiveDatum.gl m).coroot i lam - (ReductiveDatum.gl m).coroot i lam * 2)) = (0 : ℤ) by
      ring, zero_smul, sub_zero]

variable (k n) in
/-- The Rickard complex of a node at `λ` followed by the opposite one, `T_i^{-1} T_i 1_λ` for
`inverse = false` and `T_i T_i^{-1} 1_λ` otherwise. -/
def killedCrossingPair (i : Fin (m - 1)) (inverse : Bool) (lam : Fin m → ℤ) :
    BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n lam) :=
  hcompComplex (killedRickard n i lam (glReflect i lam) rfl inverse)
    (killedRickard n i (glReflect i lam) lam (glReflect_glReflect i lam) (!inverse))

/-- One of the two labels at the node is `0` or `n`. -/
def IsExtremalAt (n : ℕ) (i : Fin (m - 1)) (lam : Fin m → ℤ) : Prop :=
  lam (⟨i, by omega⟩ : Fin m) = 0 ∨ lam (⟨i, by omega⟩ : Fin m) = n ∨
    lam (⟨i + 1, by omega⟩ : Fin m) = 0 ∨ lam (⟨i + 1, by omega⟩ : Fin m) = n

/-- The two labels after letters of one kind at the node. -/
theorem wordAct_replicate_apply (σ : ℤˣ) (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ) :
    wordAct (act (glRoot m)) (List.replicate r (σ, i)) lam (⟨i, by omega⟩ : Fin m) =
        lam (⟨i, by omega⟩ : Fin m) + (σ : ℤ) * r ∧
      wordAct (act (glRoot m)) (List.replicate r (σ, i)) lam (⟨i + 1, by omega⟩ : Fin m) =
        lam (⟨i + 1, by omega⟩ : Fin m) - (σ : ℤ) * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, wordAct_cons]
    constructor <;> simp only [act, Pi.add_apply, Pi.smul_apply, ih] <;>
      simp [glRoot, ReductiveDatum.gl, Fin.ext_iff] <;> ring

/-- The word of the only term of `T_i 1_λ` or `T_i^{-1} 1_λ` at an extremal weight. -/
abbrev crossingWord (i : Fin (m - 1)) (lam : Fin m → ℤ) (inverse : Bool) :
    List (ℤˣ × Fin (m - 1) × ℕ) :=
  bif inverse then twoBlock (rickardInvSign ((ReductiveDatum.gl m).coroot i lam)) i 0
    ((ReductiveDatum.gl m).coroot i lam).natAbs
  else twoBlock (rickardSign ((ReductiveDatum.gl m).coroot i lam)) i
    ((ReductiveDatum.gl m).coroot i lam).natAbs 0

/-- The word of the term leads to the reflected weight. -/
theorem add_wtDiv_crossingWord (i : Fin (m - 1)) (lam : Fin m → ℤ) (inverse : Bool) :
    lam + Udot.wtDiv (glRoot m) (crossingWord i lam inverse) = glReflect i lam := by
  rcases inverse with - | -
  · exact add_wtDiv_twoBlock (glRoot m) (ReductiveDatum.gl m).coroot
      (rickardSign_mul ((ReductiveDatum.gl m).coroot i lam) 0)
  · exact add_wtDiv_twoBlock (glRoot m) (ReductiveDatum.gl m).coroot
      (rickardInvSign_mul ((ReductiveDatum.gl m).coroot i lam) 0)

/-- At an extremal weight only the term in degree `0` survives. -/
theorem isZero_killedRickard_X (i : Fin (m - 1)) (lam : Fin m → ℤ) (hlam : IsBounded n lam)
    (hext : IsExtremalAt n i lam) (inverse : Bool) {p : ℤ} (hp : p ≠ 0) :
    IsZero ((toKilled (k := k) n lam (glReflect i lam)).obj ((glRickard i lam inverse).X p)) := by
  set c := lam (⟨i, by omega⟩ : Fin m) with hc
  set d := lam (⟨i + 1, by omega⟩ : Fin m) with hd
  have hl : (ReductiveDatum.gl m).coroot i lam = c - d := by simp [ReductiveDatum.gl, hc, hd]
  have hb₁ : 0 ≤ c ∧ c ≤ n := hlam _
  have hb₂ : 0 ≤ d ∧ d ≤ n := hlam _
  have kill : ∀ (σ : ℤˣ) (r : ℕ), (c + (σ : ℤ) * r < 0 ∨ (n : ℤ) < c + (σ : ℤ) * r ∨
      d - (σ : ℤ) * r < 0 ∨ (n : ℤ) < d - (σ : ℤ) * r) →
      ¬ IsBounded n (wordAct (act (glRoot m)) (List.replicate r (σ, i)) lam) := by
    intro σ r h hb
    have h₁ := hb (⟨i, by omega⟩ : Fin m)
    have h₂ := hb (⟨i + 1, by omega⟩ : Fin m)
    rw [(wordAct_replicate_apply σ i lam r).1, ← hc] at h₁
    rw [(wordAct_replicate_apply σ i lam r).2, ← hd] at h₂
    omega
  refine (IsZero.iff_id_eq_zero _).2 ?_
  unfold IsExtremalAt at hext
  rcases inverse with - | - <;> rcases p with s | s
  · refine id_killedFunctor_blocksObj_eq_zero (lam := lam)
      (rickardSign_mul _ s) _ (r := 1)
      (by rcases s with - | s; exact absurd rfl hp; omega) (kill _ _ ?_)
    rw [hl]
    unfold rickardSign
    split_ifs <;>
      simp only [Units.val_neg, Units.val_one, neg_neg, Nat.cast_one] <;> omega
  · exact id_killedFunctor_reflectZero_eq_zero i lam
  · obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by rcases s with - | s; exact absurd rfl hp; omega⟩
    exact id_killedFunctor_reflectZero_eq_zero i lam
  · refine id_killedFunctor_blocksObj_eq_zero (lam := lam)
      (rickardInvSign_mul _ (s + 1)) _
      (r := ((ReductiveDatum.gl m).coroot i lam).natAbs + (s + 1)) le_rfl (kill _ _ ?_)
    rw [hl]
    unfold rickardInvSign
    split_ifs <;>
      simp only [Units.val_neg, Units.val_one, neg_neg, Nat.cast_add, Nat.cast_one] <;> omega

/-- At an extremal weight a Rickard complex is the divided power that exchanges the labels. -/
theorem nonempty_killedRickard_single (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : glReflect i lam = mu) (hlam : IsBounded n lam) (hext : IsExtremalAt n i lam)
    (inverse : Bool) :
    Nonempty (HomotopyEquiv (killedRickard (k := k) n i lam mu h inverse).1
      (singleComplex ((toKilled n lam mu).obj (glDivPowObj (k := k) (crossingWord i lam inverse)
        lam mu (h ▸ add_wtDiv_crossingWord i lam inverse) 0))).1) := by
  subst h
  have : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n (glReflect i lam)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨e⟩ := nonempty_iso_single_of_isZero
    (killedRickard (k := k) n i lam _ rfl inverse).1 0 (X := (toKilled (k := k) n lam _).obj
      (glDivPowObj (k := k) (crossingWord i lam inverse) lam _
        (add_wtDiv_crossingWord i lam inverse) 0))
    ((toKilled (k := k) n lam _).mapIso (eqToIso (by
      cases inverse
      · show U.divPowObj k _ _ _ _ _ _ _ _ (twoBlock _ i _ 0) lam _ _
          (-((((glCartan m).d i : ℤ)) * (0 : ℕ))) = _
        simp
      · rfl)))
    fun p hp => isZero_killedRickard_X i lam hlam hext inverse hp
  exact ⟨.ofIso e⟩

/-- The composite of two products of divided powers is the product of the concatenated word. -/
theorem nonempty_toKilled_glDivPowObj_comp (w v : List (ℤˣ × Fin (m - 1) × ℕ))
    (lam mu nu : Fin m → ℤ) (hw : lam + Udot.wtDiv (glRoot m) w = mu)
    (hv : mu + Udot.wtDiv (glRoot m) v = nu) (hvw : lam + Udot.wtDiv (glRoot m) (v ++ w) = nu) :
    Nonempty ((toKilled (k := k) n lam mu).obj (glDivPowObj (k := k) w lam mu hw 0) ≫
        (toKilled n mu nu).obj (glDivPowObj (k := k) v mu nu hv 0) ≅
      (toKilled n lam nu).obj (glDivPowObj (k := k) (v ++ w) lam nu hvw 0)) := by
  obtain ⟨e⟩ := nonempty_glDividedPower_comp (k := k) v w hw hv hvw
  rw [glDividedPower_eq_glDivPowObj, glDividedPower_eq_glDivPowObj,
    glDividedPower_eq_glDivPowObj] at e
  exact ⟨(toKilled (k := k) n lam nu).mapIso e⟩

/-- **An extremal crossing is undone by the opposite one.** -/
theorem nonempty_killedCrossingPair_identity_of_extremal (i : Fin (m - 1)) (inverse : Bool)
    (lam : Fin m → ℤ) (hlam : IsBounded n lam) (hext : IsExtremalAt n i lam) :
    Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse lam).1
      (identityComplex (killedWeight n lam)).1) := by
  set mu := glReflect i lam with hmu
  have hmu₁ := glReflect_apply_left i lam
  have hmu₂ := glReflect_apply_right i lam
  rw [← hmu] at hmu₁ hmu₂
  have hmub : IsBounded n mu := by
    intro a
    by_cases h₁ : a = (⟨i, by omega⟩ : Fin m)
    · rw [h₁, hmu₁]
      exact hlam _
    · by_cases h₂ : a = (⟨i + 1, by omega⟩ : Fin m)
      · rw [h₂, hmu₂]
        exact hlam _
      · have : mu a = lam a := by
          simp [hmu, glRoot, ReductiveDatum.gl, h₁, h₂]
        rw [this]
        exact hlam _
  have hmue : IsExtremalAt n i mu := by
    unfold IsExtremalAt at hext ⊢
    rw [hmu₁, hmu₂]
    tauto
  obtain ⟨e₁⟩ := nonempty_killedRickard_single (k := k) i lam mu rfl hlam hext inverse
  obtain ⟨e₂⟩ := nonempty_killedRickard_single (k := k) i mu lam (glReflect_glReflect i lam) hmub
    hmue (!inverse)
  set w₁ := crossingWord i lam inverse with hw₁
  set w₂ := crossingWord i mu (!inverse) with hw₂
  have a₁ : lam + Udot.wtDiv (glRoot m) w₁ = mu := add_wtDiv_crossingWord i lam inverse
  have a₂ : mu + Udot.wtDiv (glRoot m) w₂ = lam :=
    (add_wtDiv_crossingWord i mu (!inverse)).trans (glReflect_glReflect i lam)
  have a₁₂ : lam + Udot.wtDiv (glRoot m) (w₂ ++ w₁) = lam := by
    conv_rhs => rw [← a₂, ← a₁]
    simp [Udot.wtDiv]
    abel
  obtain ⟨ec⟩ := nonempty_toKilled_glDivPowObj_comp (k := k) (n := n) w₁ w₂ lam mu lam a₁ a₂ a₁₂
  obtain ⟨es⟩ := nonempty_hcompComplex_singleComplex ((toKilled (k := k) n lam mu).obj
    (glDivPowObj w₁ lam mu a₁ 0)) ((toKilled n mu lam).obj (glDivPowObj w₂ mu lam a₂ 0))
  obtain ⟨c, hc⟩ : ∃ c : ℕ, lam (⟨i, by omega⟩ : Fin m) = c :=
    ⟨_, (Int.toNat_of_nonneg (hlam _).1).symm⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, lam (⟨i + 1, by omega⟩ : Fin m) = d :=
    ⟨_, (Int.toNat_of_nonneg (hlam _).1).symm⟩
  obtain ⟨eu⟩ := nonempty_killed_iso_of_wordMultiplicity (k := k)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) (w₂ ++ w₁) a₁₂ (fun h0 => by
      have hm := HasFactorialMultiplicity.insertTranspose (k := k) h0 [] [] (i := i) (c := c)
        (d := d) i.isLt (by have := (hlam (⟨i + 1, by omega⟩ : Fin m)).2; omega)
        (by unfold IsExtremalAt at hext; omega) (by simpa [nodeWord, plainWord] using hc)
        (by simpa [nodeWord, plainWord] using hd) (hasFactorialMultiplicity_nil n lam)
      have hl : (ReductiveDatum.gl m).coroot i lam = (c : ℤ) - d := by
        simp [ReductiveDatum.gl, hc, hd]
      have hl' : (ReductiveDatum.gl m).coroot i mu = (d : ℤ) - c := by
        simp [ReductiveDatum.gl, hmu₁, hmu₂, hc, hd]
      have hp : plainWord (w₂ ++ w₁) = plainWord (nodeWord m
            ([] ++ transposeLetter i d c :: transposeLetter i c d :: [])) ∧
          ((w₂ ++ w₁).map fun l => qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod =
            ((nodeWord m ([] ++ transposeLetter i d c :: transposeLetter i c d :: [])).map
              fun l => qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod := by
        rw [List.nil_append]
        simp only [hw₁, hw₂, crossingWord, hl, hl', transposeLetter, rickardSign, rickardInvSign]
        rcases lt_trichotomy c d with hcd | rfl | hcd
        · have := show ((d : ℤ) - c).natAbs = d - c by omega
          have := show ((c : ℤ) - d).natAbs = d - c by omega
          cases inverse <;> simp [twoBlock, plainWord, nodeWord, qFactorial, *, le_of_lt,
            not_le_of_gt, not_lt_of_gt]
        · cases inverse <;> simp [twoBlock, plainWord, nodeWord, qFactorial, *]
        · have := show ((d : ℤ) - c).natAbs = c - d by omega
          have := show ((c : ℤ) - d).natAbs = c - d by omega
          cases inverse <;> simp [twoBlock, plainWord, nodeWord, qFactorial, *, le_of_lt,
            not_le_of_gt, not_lt_of_gt]
      show WordMultiplicity _ _ _
      rw [hp.1, hp.2]
      exact hm)
  refine ⟨(hcompComplexHomotopyEquiv e₁ e₂).trans (es.trans (singleComplexEquiv ?_))⟩
  exact ec ≪≫ eu ≪≫ eqToIso (killedWord_nil (k := k) (n := n) lam)

end FoamCat

end
