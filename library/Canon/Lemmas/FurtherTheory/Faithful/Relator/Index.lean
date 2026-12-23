import Canon.Lemmas.FurtherTheory.Faithful.Relator.Handle
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Height
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The second derivative of the height at a critical tuple

At a critical tuple the derivative of the trace of the relator is the pairing with an element `Z` of
the Lie algebra that commutes with the tuple.  When `Z` is not zero, the second derivative of the
height is negative on a space of three parameters, which moves two handles.

## Main results

* `FurtherTheory.Faithful.Relator.suAd_eq_of_slope_eq_zero`: `Z` commutes with the tuple.
* `FurtherTheory.Faithful.Relator.exists_curvature_neg`: the negative space.
-/

open Matrix FlatConnection Module
open scoped commutatorElement RealInnerProductSpace

noncomputable section

namespace FurtherTheory.Faithful.Relator

variable {n : ℕ}

namespace Jet

variable (n) in
/-- The jets of constant families. -/
def const : specialUnitaryGroup (Fin n) ℂ →* Jet n where
  toFun k := ⟨k, 0, 0⟩
  map_one' := rfl
  map_mul' k l := Jet.ext rfl (by simp) (by simp)

/-- The jets of families through the identity that are exponentials. -/
def exp (X : suAlgebra n) : Jet n := ⟨1, X, 0⟩

/-- The inverse of an exponential. -/
theorem exp_inv (X : suAlgebra n) : (exp X)⁻¹ = exp (-X) :=
  Jet.ext (by simp [exp]) (by simp [exp]) (by simp [exp])

/-- A constant family times an exponential. -/
theorem const_mul_exp (k : specialUnitaryGroup (Fin n) ℂ) (X : suAlgebra n) :
    const n k * exp X = ⟨k, suAd n k X, 0⟩ :=
  Jet.ext (by simp [exp, const]) (by simp [exp, const]) (by simp [exp, const])

/-- An exponential times a constant family. -/
theorem exp_mul_const (k : specialUnitaryGroup (Fin n) ℂ) (X : suAlgebra n) :
    exp X * const n k = const n k * exp (suAd n k⁻¹ X) :=
  Jet.ext (by simp [exp, const]) (by simp [exp, const]) (by simp [exp, const])

/-- The jet of a commutator. -/
theorem commutator_eq (a b : specialUnitaryGroup (Fin n) ℂ) (X Y : suAlgebra n) :
    ⁅(⟨a, suAd n a X, 0⟩ : Jet n), (⟨b, suAd n b Y, 0⟩ : Jet n)⁆ = ⟨⁅a, b⁆,
      suAd n (a * b) (suAd n b⁻¹ X + Y - X - suAd n a⁻¹ Y),
      suAd n (a * b) (bracket n (suAd n b⁻¹ X) Y + bracket n (suAd n b⁻¹ X + Y) (-X) +
        bracket n (suAd n b⁻¹ X + Y - X) (-suAd n a⁻¹ Y))⟩ := by
  have h : ⁅(⟨a, suAd n a X, 0⟩ : Jet n), (⟨b, suAd n b Y, 0⟩ : Jet n)⁆ = const n (a * b) *
      (exp (suAd n b⁻¹ X) * exp Y * exp (-X) * exp (-suAd n a⁻¹ Y)) * const n (a⁻¹ * b⁻¹) := by
    have h1 := exp_mul_const b X
    have h2 : const n a⁻¹ * exp (-Y) = exp (-suAd n a⁻¹ Y) * const n a⁻¹ := by
      rw [exp_mul_const, inv_inv, map_neg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, Module.End.one_apply]
    calc _ = const n a * (exp X * const n b) * exp Y * exp (-X) * (const n a⁻¹ * exp (-Y)) *
          const n b⁻¹ := by
            rw [commutatorElement_def, ← const_mul_exp, ← const_mul_exp]
            simp only [_root_.mul_inv_rev, exp_inv, map_inv, mul_assoc]
      _ = _ := by
        rw [h1, h2]
        simp only [map_mul, mul_assoc]
  rw [h]
  refine Jet.ext ?_ ?_ ?_
  · simp [const, exp, commutatorElement_def, mul_assoc]
  · simp [const, exp, sub_eq_add_neg]
  · simp [const, exp]

end Jet

variable {g : ℕ}

/-- The jet at the relator is the product of the commutators of the jets at the generators. -/
theorem relatorJet_eq (a : Tuple g n) (X : Fin g × Fin 2 → suAlgebra n) :
    relatorJet a X = (List.ofFn fun i : Fin g => ⁅(⟨a (i, 0), X (i, 0), 0⟩ : Jet n),
      (⟨a (i, 1), X (i, 1), 0⟩ : Jet n)⁆).prod := by
  rw [relatorJet, mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, map_commutatorElement, wordJet_of]

/-- The term of first order of the jet at the relator. -/
theorem fst_relatorJet (a : Tuple g n) (X : Fin g × Fin 2 → suAlgebra n) :
    (relatorJet a X).fst = relatorMap a X := by
  have h := relatorMap_apply (a := a) (u := fun w => (wordJet a X w).fst) fun v w => by
    rw [map_mul, Jet.fst_mul, val_wordJet]
  simp only [wordJet_of] at h
  exact h.symm

/-- The trace of the elements of the Lie algebra times a matrix is the pairing with an element of
the Lie algebra, which vanishes only when the skew-Hermitian part of the matrix is a scalar. -/
theorem exists_suForm_eq (M : Matrix (Fin n) (Fin n) ℂ) : ∃ Z : suAlgebra n,
    (∀ D : suAlgebra n, -(Matrix.trace (D.1 * M)).re = suForm n D Z) ∧
      (Z = 0 → ∃ c : ℂ, M - star M = c • 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, fun D => by simp [Matrix.trace], fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set c : ℂ := Matrix.trace (M - star M) / n with hc
  have hcs : star c = -c := by
    rw [hc, star_div₀, ← trace_conjTranspose, ← star_eq_conjTranspose, star_sub, star_star,
      ← neg_sub M, trace_neg]
    simp
    ring
  refine ⟨⟨(1 / 2 : ℝ) • (M - star M - c • 1), ?_, ?_⟩, fun D => ?_, fun h => ⟨c, ?_⟩⟩
  · rw [star_smul, star_trivial, star_sub, star_sub, star_star, star_smul, star_one, hcs,
    ← smul_neg]
    congr 1
    rw [neg_smul]
    abel
  · rw [trace_smul, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, hc,
      div_mul_cancel₀ _ hn', sub_self, smul_zero]
  · have h1 : Matrix.trace (D.1 * star M) = -star (Matrix.trace (D.1 * M)) := by
      rw [← trace_conjTranspose, ← star_eq_conjTranspose, StarMul.star_mul, D.2.1, mul_neg,
        trace_neg, neg_neg, trace_mul_comm]
    rw [suForm_apply]
    simp only [mul_smul_comm, mul_sub, mul_one, trace_smul, trace_sub, D.2.2, smul_zero, sub_zero,
      h1]
    simp
    ring
  · have h1 := congrArg Subtype.val h
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))

/-- **At a critical tuple of the height the derivative of the trace commutes with the tuple.** -/
theorem suAd_eq_of_slope_eq_zero {B : Matrix (Fin n) (Fin n) ℂ} {a : Tuple g n} {Z : suAlgebra n}
    (hB : ∀ D : suAlgebra n, heightForm B (D.1 *
      (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1) = suForm n D Z)
    (h : ∀ X, slope B a X = 0) (x : Fin g × Fin 2) : suAd n (a x) Z = Z := by
  have h1 := Goldman.orthogonal_range_relatorDifferential (ρ := (suAd n).comp (FreeGroup.lift a))
    (a := fun i : Fin g => FreeGroup.of ((i, 0) : Fin g × Fin 2))
    (b := fun i => FreeGroup.of (i, 1))
    (B := suForm n) (fun w X Y => suForm_suAd _ X Y) suForm_nondegenerate
  have h2 : Z ∈ (suForm n).orthogonal (LinearMap.range (Goldman.relatorDifferential
      ((suAd n).comp (FreeGroup.lift a)) (fun i : Fin g => FreeGroup.of ((i, 0) : Fin g × Fin 2))
        fun i => FreeGroup.of (i, 1))) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨⟨X, Y⟩, rfl⟩
    have h3 := h fun x => ![X x.1, Y x.1] x.2
    rw [slope, relatorJet, val_wordJet, hB, ← relatorJet, fst_relatorJet] at h3
    exact h3
  rw [h1] at h2
  obtain ⟨i, j⟩ := x
  have h3 := Goldman.mem_fixedSpace.1 h2 i
  fin_cases j
  · simpa using h3.1
  · simpa using h3.2

/-- The variation of a tuple that moves the first two handles. -/
def handleVariation (a : Tuple (g + 2) n) :
    (suAlgebra n × suAlgebra n) × (suAlgebra n × suAlgebra n) →ₗ[ℝ]
      Fin (g + 2) × Fin 2 → suAlgebra n :=
  LinearMap.pi fun x => suAd n (a x) ∘ₗ
    (Fin.cons ![LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _, LinearMap.snd ℝ _ _ ∘ₗ
      LinearMap.fst ℝ _ _] (Fin.cons ![LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _,
        LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _] fun _ => 0) : Fin (g + 2) → Fin 2 →
          (suAlgebra n × suAlgebra n) × (suAlgebra n × suAlgebra n) →ₗ[ℝ] suAlgebra n) x.1 x.2

/-- The jet at the relator of a variation of the first two handles. -/
theorem relatorJet_handleVariation (a : Tuple (g + 2) n)
    (u : (suAlgebra n × suAlgebra n) × (suAlgebra n × suAlgebra n)) :
    ∃ r, relatorJet a (handleVariation a u) =
      ⁅(⟨a (0, 0), suAd n (a (0, 0)) u.1.1, 0⟩ : Jet n),
        (⟨a (0, 1), suAd n (a (0, 1)) u.1.2, 0⟩ : Jet n)⁆ *
      ⁅(⟨a (1, 0), suAd n (a (1, 0)) u.2.1, 0⟩ : Jet n),
        (⟨a (1, 1), suAd n (a (1, 1)) u.2.2, 0⟩ : Jet n)⁆ * Jet.const n r := by
  rw [relatorJet_eq, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc]
  refine ⟨(List.ofFn fun i : Fin g => ⁅a (i.succ.succ, 0), a (i.succ.succ, 1)⁆).prod, ?_⟩
  rw [map_list_prod, List.map_ofFn]
  congr 1
  · congr 2
    funext i
    have h : ∀ j, (⟨a (i.succ.succ, j), handleVariation a u (i.succ.succ, j), 0⟩ : Jet n) =
        Jet.const n (a (i.succ.succ, j)) := fun j =>
      Jet.ext rfl (map_zero (suAd n (a (i.succ.succ, j)))) rfl
    rw [Function.comp_apply, map_commutatorElement, h, h]

/-- The quadratic form of a handle on the Lie algebra, for the bracket with an element `Z`. -/
def bracketForm (Z : suAlgebra n) (p q : suAlgebra n →ₗ[ℝ] suAlgebra n)
    (u : suAlgebra n × suAlgebra n) : ℝ :=
  suForm n u.2 (bracket n Z (q u.1)) + suForm n (-u.1) (bracket n Z (q u.1 + u.2)) +
    suForm n (-p u.2) (bracket n Z (q u.1 + u.2 - u.1))

/-- **The second derivative of the height on the variations of two handles** at a critical tuple is
the sum of the forms of the handles, up to a form of the first variations. -/
theorem exists_curvature_handleVariation {B : Matrix (Fin n) (Fin n) ℂ} {a : Tuple (g + 2) n}
    {Z : suAlgebra n} (hZ : ∀ x, suAd n (a x) Z = Z) (hB : ∀ D : suAlgebra n,
      heightForm B (D.1 * (FreeGroup.lift a (FreeGroup.mk (surfaceWord (g + 2)))).1) =
        suForm n D Z) :
    ∃ A : suAlgebra n × suAlgebra n → ℝ, ∀ u, curvature B a (handleVariation a u) =
      A (defect (suAd n (a (0, 0))⁻¹) (suAd n (a (0, 1))⁻¹) u.1,
        defect (suAd n (a (1, 0))⁻¹) (suAd n (a (1, 1))⁻¹) u.2) +
      bracketForm Z (suAd n (a (0, 0))⁻¹) (suAd n (a (0, 1))⁻¹) u.1 +
      bracketForm Z (suAd n (a (1, 0))⁻¹) (suAd n (a (1, 1))⁻¹) u.2 := by
  have hmul : ∀ k l, suAd n k Z = Z → suAd n l Z = Z → suAd n (k * l) Z = Z := fun k l hk hl => by
    rw [map_mul, Module.End.mul_apply, hl, hk]
  have hinv : ∀ k, suAd n k Z = Z → suAd n k⁻¹ Z = Z := fun k hk => by
    conv_lhs => rw [← hk]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hform : ∀ k X, suAd n k Z = Z → suForm n (suAd n k X) Z = suForm n X Z := fun k X hk => by
    conv_lhs => rw [← hk]
    exact suForm_suAd k X Z
  let D : suAlgebra n × suAlgebra n → suAlgebra n := fun s =>
    suAd n (a (0, 0) * a (0, 1)) s.1
  let D' : suAlgebra n × suAlgebra n → suAlgebra n := fun s =>
    suAd n ⁅a (0, 0), a (0, 1)⁆ (suAd n (a (1, 0) * a (1, 1)) s.2)
  refine ⟨fun s => heightForm B ((D s + D' s).1 * (D s + D' s).1 *
    (FreeGroup.lift a (FreeGroup.mk (surfaceWord (g + 2)))).1) +
      suForm n (bracket n (D s) (D' s)) Z, fun u => ?_⟩
  obtain ⟨r, hr⟩ := relatorJet_handleVariation a u
  rw [Jet.commutator_eq, Jet.commutator_eq] at hr
  have hv : (relatorJet a (handleVariation a u)).val =
      FreeGroup.lift a (FreeGroup.mk (surfaceWord (g + 2))) := val_wordJet _ _ _
  have h1 := hmul _ _ (hZ (0, 0)) (hZ (0, 1))
  have h2 := hmul _ _ (hZ (1, 0)) (hZ (1, 1))
  have h3 : suAd n ⁅a (0, 0), a (0, 1)⁆ Z = Z :=
    hmul _ _ (hmul _ _ h1 (hinv _ (hZ _))) (hinv _ (hZ _))
  have hs := congrArg Jet.snd hr
  have hf := congrArg Jet.fst hr
  simp only [Jet.snd_mul, Jet.fst_mul, Jet.val_mul, show (Jet.const n r).fst = 0 from rfl,
    show (Jet.const n r).snd = 0 from rfl, map_zero, add_zero] at hs hf
  rw [curvature, hv, add_mul, map_add, hB, hs, hf]
  simp only [map_add, LinearMap.add_apply, hform _ _ h1, hform _ _ h2, hform _ _ h3,
    suForm_bracket _ _ Z]
  simp only [bracketForm, D, D', defect, map_add]
  ring

/-- The invariant form is positive. -/
theorem suForm_self_nonneg (X : suAlgebra n) : 0 ≤ suForm n X X := by
  have h : suForm n X X = ∑ i, ∑ j, Complex.normSq (X.1 i j) := by
    have h1 : X.1 * X.1 = -(X.1 * star X.1) := by rw [X.2.1, mul_neg, neg_neg]
    rw [suForm_apply, h1, trace_neg, Complex.neg_re, neg_neg]
    simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj]
  rw [h]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- The Lie algebra of `SU(n)` has no centre. -/
theorem eq_zero_of_bracket_eq_zero {Z : suAlgebra n} (h : ∀ X, bracket n Z X = 0) : Z = 0 := by
  have hc : ∀ X : suAlgebra n, Commute X.1 Z.1 := fun X =>
    (sub_eq_zero.1 (congrArg Subtype.val (h X))).symm
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := Z.1) fun i j hij => by
    let X : suAlgebra n := ⟨single i j 1 - single j i 1, by
      simp [star_eq_conjTranspose, conjTranspose_single], by
      simp [trace_single_eq_of_ne, hij, hij.symm]⟩
    let Y : suAlgebra n := ⟨Complex.I • (single i j 1 + single j i 1), by
      rw [star_smul, star_eq_conjTranspose, conjTranspose_add]
      simp [conjTranspose_single, add_comm], by
      simp [trace_single_eq_of_ne, hij, hij.symm]⟩
    have e : single i j 1 = (1 / 2 : ℂ) • (X.1 - Complex.I • Y.1) := by
      simp only [X, Y, smul_smul, Complex.I_mul_I]
      module
    show Commute (single i j 1) Z.1
    rw [e]
    exact ((hc X).sub_left ((hc Y).smul_left _)).smul_left _
  have ht := Z.2.2
  rw [← hc, scalar_apply, trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_eq_zero] at ht
  refine Subtype.ext (hc.symm.trans ?_)
  rcases ht with ht | ht
  · have : n = 0 := by exact_mod_cast ht
    subst this
    exact Subsingleton.elim _ _
  · rw [ht, map_zero]
    rfl

variable (n) in
/-- The inner product of the Lie algebra of `SU(n)`. -/
@[reducible] def suCore : InnerProductSpace.Core ℝ (suAlgebra n) where
  inner X Y := suForm n X Y
  conj_inner_symm X Y := suForm_comm Y X
  re_inner_nonneg X := suForm_self_nonneg X
  add_left X Y Z := by simp
  smul_left X Y r := by simp
  definite X h := eq_zero_of_suForm_self h

/-- **The second derivative of the height is negative on a space of three parameters** at a critical
tuple where the derivative of the trace of the relator is not zero. -/
theorem exists_curvature_neg {B : Matrix (Fin n) (Fin n) ℂ} {a : Tuple (g + 2) n}
    {Z : suAlgebra n} (hZ0 : Z ≠ 0) (hZ : ∀ x, suAd n (a x) Z = Z) (hB : ∀ D : suAlgebra n,
      heightForm B (D.1 * (FreeGroup.lift a (FreeGroup.mk (surfaceWord (g + 2)))).1) =
        suForm n D Z) :
    ∃ ι : Parameters →ₗ[ℝ] (Fin (g + 2) × Fin 2 → suAlgebra n), ∀ v ≠ 0,
      curvature B a (ι v) < 0 := by
  obtain ⟨A, hA⟩ := exists_curvature_handleVariation hZ hB
  let _ : NormedAddCommGroup (suAlgebra n) := (suCore n).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (suAlgebra n) := InnerProductSpace.ofCore _
  have hin : ∀ X Y : suAlgebra n, ⟪X, Y⟫ = suForm n X Y := fun X Y => rfl
  -- the bracket with `Z` is skew and not zero, so its square has a negative eigenvalue
  let J : Module.End ℝ (suAlgebra n) := bracket n Z
  have hJ : ∀ X Y : suAlgebra n, ⟪J X, Y⟫ = -⟪X, J Y⟫ := fun X Y => by
    rw [hin, hin, suForm_bracket, bracket_swap, map_neg]
  have hT : (J * J).IsSymmetric := fun X Y => by
    rw [Module.End.mul_apply, Module.End.mul_apply, hJ, hJ, neg_neg]
  obtain ⟨i, hi⟩ : ∃ i, J (hT.eigenvectorBasis rfl i) ≠ 0 := by
    by_contra! h
    refine hZ0 (eq_zero_of_bracket_eq_zero fun X => ?_)
    have h1 : J = 0 := (hT.eigenvectorBasis rfl).toBasis.ext fun i => by simpa using h i
    exact LinearMap.congr_fun h1 X
  set e := hT.eigenvectorBasis rfl i
  set c := -hT.eigenvalues rfl i with hc
  have he : J (J e) = -(c • e) := by
    rw [hc, neg_smul, neg_neg]
    exact hT.apply_eigenvectorBasis rfl i
  have hc0 : 0 < c := by
    have h1 : ⟪e, e⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (hT.eigenvectorBasis rfl).norm_eq_one, one_pow]
    have h2 : ⟪J e, J e⟫ = c := by
      rw [hJ, he, inner_neg_right, inner_smul_right, h1, mul_one, neg_neg]
    rw [← h2]
    exact real_inner_self_pos.2 hi
  -- the eigenspace is invariant under the bracket and the tuple
  let W : Submodule ℝ (suAlgebra n) := LinearMap.ker (J * J + c • 1)
  have hW : ∀ X, X ∈ W ↔ J (J X) = -(c • X) := fun X => by
    rw [LinearMap.mem_ker, eq_neg_iff_add_eq_zero]
    rfl
  have hWJ : ∀ X ∈ W, J X ∈ W := fun X hX => by
    rw [hW] at hX ⊢
    rw [hX, map_neg, map_smul]
  have hcomm : ∀ x X, J (suAd n (a x)⁻¹ X) = suAd n (a x)⁻¹ (J X) := fun x X => by
    have h1 : suAd n (a x)⁻¹ Z = Z := by
      conv_lhs => rw [← hZ x]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    show bracket n Z _ = _
    conv_lhs => rw [← h1]
    exact bracket_suAd _ _ _
  have hWa : ∀ x, ∀ X ∈ W, suAd n (a x)⁻¹ X ∈ W := fun x X hX => by
    rw [hW] at hX ⊢
    rw [hcomm, hcomm, hX, map_neg, map_smul]
  have : Nontrivial W := ⟨⟨e, (hW e).2 he⟩, 0, fun h => hi (by
    rw [show e = 0 from congrArg Subtype.val h, map_zero])⟩
  let J' : W →ₗ[ℝ] W := J.restrict hWJ
  let p : Fin (g + 2) × Fin 2 → W →ₗ[ℝ] W := fun x => (suAd n (a x)⁻¹).restrict (hWa x)
  have hp : ∀ x, IsUnitary J' (p x) := fun x =>
    ⟨fun X Y => suForm_suAd _ _ _, fun X => Subtype.ext (hcomm x X)⟩
  obtain ⟨Q, hQ⟩ := exists_curvature_eq B a
  let L : (W × W) × (W × W) →ₗ[ℝ] Fin (g + 2) × Fin 2 → suAlgebra n := handleVariation a ∘ₗ
    (W.subtype.prodMap W.subtype).prodMap (W.subtype.prodMap W.subtype)
  obtain ⟨ι, hι⟩ := exists_neg_family_of_handles (J := J') (fun X Y => hJ X Y) hc0
    (fun X => Subtype.ext ((hW X).1 X.2)) (hp (0, 0)) (hp (0, 1)) (hp (1, 0)) (hp (1, 1))
    (Q.compl₁₂ L L) (fun s => A (s.1, s.2)) fun u => by
      rw [LinearMap.compl₁₂_apply, ← hQ]
      exact hA _
  exact ⟨L ∘ₗ ι, fun v hv => by simpa [hQ] using hι v hv⟩

end FurtherTheory.Faithful.Relator
