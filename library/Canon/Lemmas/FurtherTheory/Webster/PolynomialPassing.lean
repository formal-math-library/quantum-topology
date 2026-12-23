import Canon.Lemmas.FurtherTheory.Webster.PolynomialCaps
import Canon.Lemmas.KLR.NilHeckeCorner

/-!
# Strands that pass a cap as operators on polynomials

For `𝔰𝔩₂`, in the operators of `FurtherTheory.Webster.capRow`, what lies outside a cap passes its
maximum, and a strand that moves under the cap through its red ends and its strands can be pulled
straight, with a sign on its way to the left.

## Main results

* `FurtherTheory.Webster.capOp_mul_polDot`, `FurtherTheory.Webster.capOp_mul_polCross`: dots and
  crossings outside the cap.
* `FurtherTheory.Webster.capRow_mul_chainLeft`, `FurtherTheory.Webster.capRow_mul_chainRight`: a
  strand that moves under the cap.
* `FurtherTheory.Webster.capOp_longCross_ne_zero`: the cap with the longest crossing of its strands
  is not zero.
-/

universe v

namespace FurtherTheory.Webster

open FoamCat.Webster KLR MvPolynomial Soergel
open FloerLinks.Webster.InsertDescent
open KLRAlgebra (Seq lo hi)

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) {l : ℕ}
  {lamPlus : Fin (l + 2) → Fin 1 → ℕ} {j : Fin (l + 1)} {ν g : Multiset (Fin 1)}

attribute [local instance] cutFintype

section Outside

/-- A homomorphism that moves two variables and respects their exchange moves their divided
difference. -/
theorem map_polCross {φ : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k} {b c : ℕ}
    (h1 : φ (X c) = X b) (h2 : φ (X (c + 1)) = X (b + 1))
    (h3 : ∀ a, a ≠ c → a ≠ c + 1 → rename (Equiv.swap b (b + 1)) (φ (X a)) = φ (X a))
    (f : MvPolynomial ℕ k) : φ (polCross k c f) = polCross k b (φ f) := by
  have h4 : φ.comp (rename (Equiv.swap c (c + 1))) =
      (rename (Equiv.swap b (b + 1)) : MvPolynomial ℕ k →ₐ[k] _).comp φ := by
    refine MvPolynomial.algHom_ext fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X]
    rcases eq_or_ne a c with rfl | h
    · rw [Equiv.swap_apply_left, h1, h2, rename_X, Equiv.swap_apply_left]
    rcases eq_or_ne a (c + 1) with rfl | h'
    · rw [Equiv.swap_apply_right, h1, h2, rename_X, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h h', h3 a h h']
  refine (demazure_eq_of_mul_eq b.lt_succ_self.ne ?_).symm
  have h5 := congrArg φ (demazure_spec c (c + 1) f)
  rw [map_mul, map_sub, map_sub, h1, h2] at h5
  exact h5.trans (congrArg (φ f - ·) (AlgHom.congr_fun h4 f))

variable (x : CapPlace lamPlus j ν)

/-- The variable of a strand outside the cap. -/
theorem boxEval_X_outerPlace (b : ℕ) :
    boxEval k x.pos (Multiset.card g) (X (outerPlace x g b)) = X b := by
  unfold outerPlace
  split_ifs with h
  · exact boxEval_X_lt h
  · rw [boxEval_X_le (by omega), Nat.add_sub_cancel]

/-- A dot outside the cap passes its maximum. -/
theorem capOp_mul_polDot (a : KLRAlgebra Q g) (b : ℕ) :
    capOp Q x.pos a * polDot k (outerPlace x g b) = polDot k b * capOp Q x.pos a := by
  have h1 : IsSymmAt x.pos (Multiset.card g) (X (outerPlace x g b) : MvPolynomial ℕ k) :=
    fun i hi => by
      rw [rename_X, Equiv.swap_apply_of_ne_of_ne] <;>
      · unfold outerPlace
        split_ifs <;> omega
  have h2 : ∀ f, boxEval k x.pos (Multiset.card g) (polRep Q x.pos a (X (outerPlace x g b) * f)) =
      X b * boxEval k x.pos (Multiset.card g) (polRep Q x.pos a f) := fun f => by
    rw [polRep_mul_of_isSymmAt Q a h1, map_mul, boxEval_X_outerPlace]
  exact LinearMap.ext h2

/-- A crossing on one side of the cap passes its maximum. -/
theorem capOp_mul_polCross (a : KLRAlgebra Q g) {b : ℕ} (hb : x.SameSide b) :
    capOp Q x.pos a * polCross k (outerPlace x g b) = polCross k b * capOp Q x.pos a := by
  have hb' : b + 1 ≠ x.pos := hb
  have h1 : Commute (polCross k (outerPlace x g b)) (polRep Q x.pos a) := by
    refine commute_polRep Q (fun i hi => ?_) (fun i hi => ?_) a
    · refine polCross_mul_polDot k ?_ ?_ <;>
      · unfold outerPlace
        split_ifs <;> omega
    · unfold outerPlace
      split_ifs with h
      · exact polCross_comm k (by omega)
      · exact (polCross_comm k (by omega)).symm
  have h2 : boxEval k x.pos (Multiset.card g) (X (outerPlace x g b + 1)) = X (b + 1) := by
    rw [← boxEval_X_outerPlace (g := g) x (b + 1)]
    refine congrArg (fun c => boxEval k x.pos (Multiset.card g) (X c)) ?_
    unfold outerPlace
    split_ifs <;> omega
  refine LinearMap.ext fun f => (congrArg _ (LinearMap.congr_fun h1.eq f).symm).trans
    (map_polCross (boxEval_X_outerPlace x b) h2 (fun c h3 h4 => ?_) (polRep Q x.pos a f))
  unfold outerPlace at h3 h4
  rcases lt_or_ge c x.pos with h | h
  · rw [boxEval_X_lt h, rename_X, Equiv.swap_apply_of_ne_of_ne] <;>
    · split_ifs at h3 h4 <;> omega
  rcases lt_or_ge c (x.pos + Multiset.card g) with h' | h'
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [boxEval_X_add (by omega), map_zero]
  · rw [boxEval_X_le h', rename_X, Equiv.swap_apply_of_ne_of_ne] <;>
    · split_ifs at h3 h4 <;> omega

end Outside

section Path

variable {r : ℕ} {lam : Fin r → Fin 1 → ℕ} {μ : Multiset (Fin 1)} (m₀ : Fin r → Prop)
  [DecidablePred m₀]

/-- The crossings of a red strand only move this strand. -/
theorem cutRep_redAt_eq_zero {m m' : Fin r} (hm : m' ≠ m) {κ κ' : Cut r μ} (h : κ m' ≠ κ' m') :
    cutRep Q lam m₀ (Stendhal.redAt Q lam m) κ κ' = 0 := by
  classical
  rw [Stendhal.redAt, finsum_eq_sum_of_fintype, map_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  have h1 := s.2.kappa_eq_of_ne hm
  rw [map_add, cutRep_up, cutRep_down, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply,
    if_neg, if_neg, add_zero]
  · rintro ⟨rfl, rfl⟩
    exact h h1.symm
  · rintro ⟨rfl, rfl⟩
    exact h h1

/-- The crossing of a step. -/
theorem cutRep_redAt_apply {m : Fin r} {s t : StendhalTriple lam μ} (h : s.Step m t) :
    cutRep Q lam m₀ (Stendhal.redAt Q lam m) t.kappa s.kappa =
        polDot k (s.kappa m) ^ (if m₀ m then lam m 0 else 0) ∧
      cutRep Q lam m₀ (Stendhal.redAt Q lam m) s.kappa t.kappa =
        polDot k (s.kappa m) ^ (if m₀ m then 0 else lam m 0) := by
  constructor
  · have h1 := congrFun (congrFun (congrArg (cutRep Q lam m₀)
      (Stendhal.idem_mul_redAt_mul_idem Q h).1) t.kappa) s.kappa
    rwa [map_mul, map_mul, cutRep_idem, cutRep_idem, cutRep_up, Matrix.single_mul_mul_single,
      Matrix.single_apply_same, Matrix.single_apply_same, one_mul, mul_one] at h1
  · have h1 := congrFun (congrFun (congrArg (cutRep Q lam m₀)
      (Stendhal.idem_mul_redAt_mul_idem Q h).2) s.kappa) t.kappa
    rwa [map_mul, map_mul, cutRep_idem, cutRep_idem, cutRep_down, Matrix.single_mul_mul_single,
      Matrix.single_apply_same, Matrix.single_apply_same, one_mul, mul_one] at h1

/-- The crossings of two neighbours. -/
theorem cutRep_crossAt {b : ℕ} (hb : b < Multiset.card μ - 1) :
    cutRep Q lam m₀ (Stendhal.crossAt Q lam b) =
      Matrix.diagonal fun κ : Cut r μ => if ∀ m, (κ m : ℕ) ≠ b + 1 then polCross k b else 0 := by
  classical
  obtain ⟨s₀⟩ := Seq.nonempty μ
  rw [Stendhal.crossAt, dif_pos hb, finsum_eq_sum_of_fintype, map_sum]
  ext1 κ κ'
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [cutRep_cross, Matrix.single_apply]
  by_cases h : κ = κ' ∧ ∀ m, (κ m : ℕ) ≠ b + 1
  · obtain ⟨rfl, h⟩ := h
    rw [if_pos rfl, if_pos h]
    refine (Finset.sum_eq_single ⟨⟨s₀, κ⟩, h⟩ (fun s _ hs => if_neg fun e => hs (Subtype.ext
      (triple_eq_of_kappa e.1))) fun h => absurd (Finset.mem_univ _) h).trans (if_pos ⟨rfl, rfl⟩)
  · refine (Finset.sum_eq_zero fun s _ => if_neg fun e => h ?_).trans ?_
    · exact ⟨e.1.symm.trans e.2, e.1 ▸ s.2⟩
    · by_cases h' : κ = κ'
      · rw [if_pos h', if_neg fun e => h ⟨h', e⟩]
      · rw [if_neg h']

/-- The crossings of a strand with several others. -/
theorem cutRep_crossAt_prod {p : ℕ} {L : List ℕ} (hL : ∀ i ∈ L, p + i < Multiset.card μ - 1) :
    cutRep Q lam m₀ (L.map fun i => Stendhal.crossAt Q lam (p + i)).prod =
      Matrix.diagonal fun κ : Cut r μ =>
        (L.map fun i => if ∀ m, (κ m : ℕ) ≠ p + i + 1 then polCross k (p + i) else 0).prod := by
  induction L with
  | nil => exact (map_one _).trans Matrix.diagonal_one.symm
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [map_mul, ih fun i hi => hL i (List.mem_cons_of_mem _ hi),
      cutRep_crossAt Q m₀ (hL i List.mem_cons_self), Matrix.diagonal_mul_diagonal]

end Path

section Under

/-- A strand that moves under a cap passes its red ends one after the other. Between them it stands
next to the strands of the box. -/
theorem exists_between_places {x y : CapPlace lamPlus j ν} (hy : y.triple = x.triple)
    {b : Fin (Multiset.card ν)} (hyp : y.pos = b) (hxp : x.pos = b + 1) :
    ∃ s : StendhalTriple lamPlus (ν + g),
      (insertTriple y (boxTriple g lamPlus j)).Step j.succ s ∧
        s.Step j.castSucc (insertTriple x (boxTriple g lamPlus j)) ∧
          (s.kappa j.castSucc : ℕ) = b ∧
            ((insertTriple y (boxTriple g lamPlus j)).kappa j.succ : ℕ) =
              b + Multiset.card g ∧
            ((insertTriple x (boxTriple g lamPlus j)).kappa j.succ : ℕ) =
              b + 1 + Multiset.card g ∧
            ∀ i < Multiset.card g, ∀ m, (s.kappa m : ℕ) ≠ b + i + 1 := by
  have hb := b.isLt
  have : Subsingleton (Seq (ν + g)) :=
    KLRAlgebra.Seq.subsingleton_of_forall_eq fun _ _ _ _ => Subsingleton.elim _ _
  have h0 : ∀ z : CapPlace lamPlus j ν,
      ((insertTriple z (boxTriple g lamPlus j)).kappa j.castSucc : ℕ) = z.pos := fun z => by
    rw [← KhovanovStudies.WebsterCapDegree.redEnd_zero, kappa_redEnd]
    rfl
  have h1 : ∀ z : CapPlace lamPlus j ν,
      ((insertTriple z (boxTriple g lamPlus j)).kappa j.succ : ℕ) =
        z.pos + Multiset.card g := fun z => by
    rw [← KhovanovStudies.WebsterCapDegree.redEnd_one, kappa_redEnd]
    rfl
  have h2 : ∀ r, r ≠ j.castSucc → r ≠ j.succ →
      (insertTriple x (boxTriple g lamPlus j)).kappa r =
        (insertTriple y (boxTriple g lamPlus j)).kappa r := fun r hr hr' => Fin.ext <| by
    have h3 : (r : ℕ) ≠ j := fun e => hr (Fin.ext e)
    have h4 : (r : ℕ) ≠ j + 1 := fun e => hr' (Fin.ext e)
    show insertKappa x _ r = insertKappa y _ r
    unfold insertKappa
    split_ifs
    · rw [hy]
    · omega
    · rw [hy]
  obtain ⟨s, hs⟩ := (insertTriple y (boxTriple g lamPlus j)).exists_step j.succ
    (by rw [h1, Multiset.card_add]; omega) fun r hr => by
      have h3 : (j : ℕ) + 1 < r := hr
      have h4 := (x.2 ⟨r - 2, by omega⟩).2 (by simp only; omega)
      have h5 : ((insertTriple x (boxTriple g lamPlus j)).kappa r : ℕ) =
          x.triple.kappa ⟨r - 2, by omega⟩ + Multiset.card g := by
        show insertKappa x _ r = _
        rw [insertKappa, dif_neg (by omega), dif_neg (by omega)]
      rw [Fin.lt_def, h1, ← h2 r (fun e => by simp [e] at h3) hr.ne', h5]
      have h6 : x.pos ≤ (x.triple.kappa ⟨r - 2, by omega⟩ : ℕ) := h4
      omega
  have h7 : (s.kappa j.castSucc : ℕ) = b := by
    rw [hs.kappa_eq_of_ne (Fin.castSucc_lt_succ).ne, h0, hyp]
  have h8 : (s.kappa j.succ : ℕ) = b + Multiset.card g + 1 := by rw [hs.kappa_eq, h1, hyp]
  refine ⟨s, hs, ⟨Subsingleton.elim _ _, ?_, fun r hr => ?_⟩, h7, by rw [h1, hyp], by rw [h1, hxp],
    fun i hi m => ?_⟩
  · rw [h0, h7, hxp]
  rotate_left
  · rcases le_or_gt m j.castSucc with hm | hm
    · have h9 : (s.kappa m : ℕ) ≤ s.kappa j.castSucc := s.kappa.monotone hm
      omega
    · have h9 : (s.kappa j.succ : ℕ) ≤ s.kappa m :=
        s.kappa.monotone (Fin.castSucc_lt_iff_succ_le.1 hm)
      omega
  · rcases eq_or_ne r j.succ with rfl | hr'
    · refine Fin.ext ?_
      rw [h1, hs.kappa_eq, h1, hxp, hyp]
      omega
    · rw [hs.kappa_eq_of_ne hr', h2 r hr hr']

end Under

section Chains

/-- A strand that moves under a cap to its left. -/
theorem capOp_mul_chainLeft (p : ℕ) (a : KLRAlgebra Q g) :
    capOp Q (p + 1) a * (chainLeft k p (Multiset.card g) *
      polDot k (p + Multiset.card g) ^ Multiset.card g) =
        ((-1 : k) ^ Multiset.card g) • capOp Q p a := by
  have h3 : ∀ i, i + 1 < Multiset.card g → polCross k (p + 1 + i) *
      (chainLeft k p (Multiset.card g) * polDot k (p + Multiset.card g) ^ Multiset.card g) =
        chainLeft k p (Multiset.card g) * polDot k (p + Multiset.card g) ^ Multiset.card g *
          polCross k (p + i) := fun i hi => by
    have h : Commute (polCross k (p + i)) (polDot k (p + Multiset.card g)) :=
      polCross_mul_polDot k (by omega) (by omega)
    rw [← mul_assoc, polCross_mul_chainLeft k hi, mul_assoc, mul_assoc, (h.pow_right _).eq]
  have h4 : ∀ h, boxEval k (p + 1) (Multiset.card g) ((chainLeft k p (Multiset.card g) *
      polDot k (p + Multiset.card g) ^ Multiset.card g) h) =
        (-1) ^ Multiset.card g * boxEval k p (Multiset.card g) h := fun h => by
    rw [Module.End.mul_apply, polDot_pow_apply]
    refine eval_chainLeft _ (y := X p) (fun _ _ => mul_left_cancel₀ (X_ne_zero p))
      (boxEval_X_lt (by omega)) (fun i hi => boxEval_X_add hi) (fun i hi => boxEval_X_add hi) ?_
      (fun b hb => ?_) h
    · rw [boxEval_X_le le_rfl, Nat.add_sub_cancel]
    · rcases hb with hb | hb
      · rw [boxEval_X_lt (by omega), boxEval_X_lt hb]
      · rw [boxEval_X_le (by omega), boxEval_X_le (by omega)]
  refine LinearMap.ext fun f => (eval_polRep_of_cross Q (fun i hi => boxEval_X_add hi)
    (fun i hi => boxEval_X_add hi) h3 h4 a f).trans ?_
  rw [LinearMap.smul_apply, Algebra.smul_def, map_pow, map_neg, map_one]
  rfl

/-- A strand that moves under a cap to its right. -/
theorem capOp_mul_chainRight (p : ℕ) (a : KLRAlgebra Q g) :
    capOp Q p a * (chainRight k p (Multiset.card g) * polDot k p ^ Multiset.card g) =
      capOp Q (p + 1) a := by
  have h3 : ∀ i, i + 1 < Multiset.card g → polCross k (p + i) *
      (chainRight k p (Multiset.card g) * polDot k p ^ Multiset.card g) =
        chainRight k p (Multiset.card g) * polDot k p ^ Multiset.card g *
          polCross k (p + 1 + i) := fun i hi => by
    have h : Commute (polCross k (p + 1 + i)) (polDot k p) :=
      polCross_mul_polDot k (by omega) (by omega)
    rw [← mul_assoc, polCross_mul_chainRight k hi, mul_assoc, mul_assoc, (h.pow_right _).eq]
  have h4 : ∀ h, boxEval k p (Multiset.card g) ((chainRight k p (Multiset.card g) *
      polDot k p ^ Multiset.card g) h) =
        1 * boxEval k (p + 1) (Multiset.card g) h := fun h => by
    rw [Module.End.mul_apply, polDot_pow_apply, one_mul]
    refine eval_chainRight _ (y := X p) (fun _ _ => mul_left_cancel₀ (X_ne_zero p)) ?_
      (fun i hi => boxEval_X_add hi) (fun i hi => boxEval_X_add hi) (boxEval_X_lt (by omega))
      (fun b hb => ?_) h
    · rw [boxEval_X_le le_rfl, Nat.add_sub_cancel]
    · rcases hb with hb | hb
      · rw [boxEval_X_lt (by omega), boxEval_X_lt (by omega)]
      · rw [boxEval_X_le (by omega), boxEval_X_le (by omega)]
  exact LinearMap.ext fun f => (eval_polRep_of_cross Q (fun i hi => boxEval_X_add hi)
    (fun i hi => boxEval_X_add hi) h3 h4 a f).trans (one_mul _)

end Chains

section Passing

/-- An entry of a product with a diagonal matrix when only one summand is left. -/
theorem mul_diagonal_mul_apply {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    {M M' : Matrix n n R} {D : n → R} {a b c : n} (h : ∀ i, i ≠ c → M a i = 0 ∨ M' i b = 0) :
    (M * Matrix.diagonal D * M') a b = M a c * D c * M' c b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c (fun i _ hi => ?_) fun h =>
    absurd (Finset.mem_univ c) h, Matrix.mul_diagonal]
  rw [Matrix.mul_diagonal]
  rcases h i hi with h | h
  · rw [h, zero_mul, zero_mul]
  · rw [h, mul_zero]

/-- A path of two red steps has one arrangement in its middle. -/
theorem redAt_eq_zero_or {r : ℕ} {lam : Fin r → Fin 1 → ℕ} {μ : Multiset (Fin 1)}
    (m₀ : Fin r → Prop) [DecidablePred m₀] {m m' : Fin r} (hm : m ≠ m') {κ κ₁ κ₂ : Cut r μ}
    (h1 : ∀ i, i ≠ m → κ₁ i = κ i) (h2 : ∀ i, i ≠ m' → κ₂ i = κ i) {κ' : Cut r μ} (h : κ' ≠ κ) :
    cutRep Q lam m₀ (Stendhal.redAt Q lam m) κ₁ κ' = 0 ∨
      cutRep Q lam m₀ (Stendhal.redAt Q lam m') κ' κ₂ = 0 := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 h
  rcases eq_or_ne i m with rfl | him
  · exact Or.inr (cutRep_redAt_eq_zero Q m₀ hm (by rwa [h2 i hm]))
  · exact Or.inl (cutRep_redAt_eq_zero Q m₀ him (by rw [h1 i him]; exact hi.symm))

/-- **A strand that crosses under a cap to its left.** -/
theorem capRow_mul_chainLeft (hr : lamPlus j.succ 0 = Multiset.card g) {x y : CapPlace lamPlus j ν}
    (hy : y.triple = x.triple) {b : Fin (Multiset.card ν)} (hyp : y.pos = b) (hxp : x.pos = b + 1)
    (a : KLRAlgebra Q g) :
    capRow Q x a * belowRep Q lamPlus j (Stendhal.redAt Q lamPlus j.castSucc *
        ((List.range (Multiset.card g)).map fun i => Stendhal.crossAt Q lamPlus (y.pos + i)).prod *
        Stendhal.redAt Q lamPlus j.succ *
        StendhalAlgebra.idem Q lamPlus (insertTriple y (boxTriple g lamPlus j))) =
      ((-1 : k) ^ Multiset.card g) • capRow Q y a := by
  have hb := b.isLt
  obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := exists_between_places (g := g) hy hyp hxp
  rw [capRow_apply, map_mul, map_mul, map_mul, cutRep_idem, cutRep_crossAt_prod Q _ fun i hi => by
      have := List.mem_range.1 hi
      rw [Multiset.card_add]
      omega]
  rw [← Matrix.mul_assoc, Matrix.single_mul_mul_single, mul_one,
    mul_diagonal_mul_apply fun κ hκ => redAt_eq_zero_or Q _ (Fin.castSucc_lt_succ).ne
      (fun i hi => h2.kappa_eq_of_ne hi) (fun i hi => (h1.kappa_eq_of_ne hi).symm) hκ,
    (cutRep_redAt_apply Q _ h2).1, (cutRep_redAt_apply Q _ h1).1, if_neg (Fin.castSucc_lt_succ).ne,
    if_pos rfl, pow_zero, one_mul, h4, hr, hxp, hyp,
    List.map_congr_left fun i hi => if_pos (h6 i (List.mem_range.1 hi))]
  refine (congrArg _ (capOp_mul_chainLeft Q _ a)).trans ?_
  rw [capRow_apply, hy, hyp, Matrix.smul_single]

/-- **A strand that crosses under a cap to its right.** -/
theorem capRow_mul_chainRight (hl : lamPlus j.castSucc 0 = Multiset.card g)
    {x y : CapPlace lamPlus j ν} (hy : y.triple = x.triple) {b : Fin (Multiset.card ν)}
    (hxp : x.pos = b) (hyp : y.pos = b + 1) (a : KLRAlgebra Q g) :
    capRow Q x a * belowRep Q lamPlus j (Stendhal.redAt Q lamPlus j.succ *
        ((List.range (Multiset.card g)).reverse.map fun i =>
          Stendhal.crossAt Q lamPlus (x.pos + i)).prod *
        Stendhal.redAt Q lamPlus j.castSucc *
        StendhalAlgebra.idem Q lamPlus (insertTriple y (boxTriple g lamPlus j))) =
      capRow Q y a := by
  have hb := b.isLt
  obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := exists_between_places (g := g) hy.symm hxp hyp
  rw [capRow_apply, map_mul, map_mul, map_mul, cutRep_idem, cutRep_crossAt_prod Q _ fun i hi => by
      have := List.mem_range.1 (List.mem_reverse.1 hi)
      rw [Multiset.card_add]
      omega]
  rw [← Matrix.mul_assoc, Matrix.single_mul_mul_single, mul_one,
    mul_diagonal_mul_apply fun κ hκ => redAt_eq_zero_or Q _ (Fin.castSucc_lt_succ).ne'
      (fun i hi => (h1.kappa_eq_of_ne hi).symm) (fun i hi => h2.kappa_eq_of_ne hi) hκ,
    (cutRep_redAt_apply Q _ h2).2, (cutRep_redAt_apply Q _ h1).2, if_neg (Fin.castSucc_lt_succ).ne,
    if_pos rfl, pow_zero, one_mul, h3, hl, hxp,
    List.map_congr_left fun i hi => if_pos (h6 i (List.mem_range.1 (List.mem_reverse.1 hi)))]
  refine (congrArg _ (capOp_mul_chainRight Q _ a)).trans ?_
  rw [capRow_apply, hy, hyp]

end Passing

section Nonzero

/-- The longest crossing gives symmetric polynomials. -/
theorem isSymmAt_polRep_longCross (p : ℕ) (f : MvPolynomial ℕ k) :
    IsSymmAt p (Multiset.card g) (polRep Q p (KLRAlgebra.longCross Q g) f) := fun i hi => by
  have hcol : ∀ x ∈ g, ∀ y ∈ g, x = y := fun _ _ _ _ => Subsingleton.elim _ _
  have h1 := (KLRAlgebra.isNilHecke Q hcol).cross_mul_nilLong hi le_rfl
  rw [← KLRAlgebra.longCross_eq, KLRAlgebra.crossAt_of_lt Q (by omega)] at h1
  have h2 := LinearMap.congr_fun (congrArg (polRep Q p) h1) f
  rw [map_mul, polRep_crossSum, map_zero] at h2
  have h3 := demazure_spec (p + i) (p + i + 1) (polRep Q p (KLRAlgebra.longCross Q g) f)
  rw [show demazure (p + i) (p + i + 1) (polRep Q p (KLRAlgebra.longCross Q g) f) = 0 from h2,
    mul_zero] at h3
  exact (sub_eq_zero.1 h3.symm).symm

/-- The longest crossing of the strands of the box does not vanish below a cap. -/
theorem capOp_longCross_ne_zero (p : ℕ) : capOp Q p (KLRAlgebra.longCross Q g) ≠ 0 := fun h => by
  obtain ⟨ι, _, a, b, h1⟩ := KLRAlgebra.exists_sum_mul_stairDots_mul_longCross_mul_eq_one Q
    (ν := g) fun _ _ _ _ => Subsingleton.elim _ _
  have h2 : ∀ i, capOp Q p (a i * (KLRAlgebra.stairDots Q g * KLRAlgebra.longCross Q g) * b i) 1 =
      0 := fun i => by
    set s := polRep Q p (KLRAlgebra.longCross Q g) (polRep Q p (b i) 1) with hs
    have h3 : boxEval k p (Multiset.card g) s = 0 := LinearMap.congr_fun h (polRep Q p (b i) 1)
    have h4 := polRep_mul_of_isSymmAt Q (a i * KLRAlgebra.stairDots Q g)
      (isSymmAt_polRep_longCross Q p (polRep Q p (b i) 1)) 1
    rw [mul_one] at h4
    rw [capOp_apply, ← mul_assoc, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h4,
      map_mul, h3, zero_mul]
  have h5 := congrArg (fun a => capOp Q p a 1) h1
  simp only [map_sum, LinearMap.sum_apply, h2, Finset.sum_const_zero] at h5
  rw [capOp_apply, map_one (polRep Q p)] at h5
  exact zero_ne_one (h5.trans (map_one (boxEval k p (Multiset.card g))))

end Nonzero

end FurtherTheory.Webster
