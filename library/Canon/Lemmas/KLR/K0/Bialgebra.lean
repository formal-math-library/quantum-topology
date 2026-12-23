/-
The Grothendieck ring `K₀(R)` of the algebras `R(ν)` of a symmetric matrix `Q` is a twisted
bialgebra.
-/
import Canon.Lemmas.Algebra.TwistedBialgebra
import Canon.Lemmas.KLR.DivClassSpan
import Canon.Lemmas.KLR.K0.PairingDivided
import Canon.Lemmas.KLR.RestrictionExists
import Canon.Lemmas.KLR.RestrictionWord
import Canon.Lemmas.KLR.WeightGrading
import Canon.Lemmas.QuantumGroup.LusztigShuffle
import Canon.Lemmas.KTheory.GradedKrullSchmidt

/-!
# The comultiplication `[Res]` is coassociative and multiplicative

Let `c` be a symmetric form with `i · i = 2` and `Q` a matrix with `Q i j ≠ 0` and
`Q j i (u, v) = Q i j (v, u)` for `i ≠ j`, over a field. By Khovanov–Lauda I, Proposition 2.19,
`[Res] [P_{l w}]` for a vertex `l` and a word `w` is `Λ_l ([Res] [P_w])`, where
`Λ_l (x ⊗ y) = [P_l] x ⊗ y + q ^ (-(l · |x|)) x ⊗ [P_l] y` is the twisted product with
`[Res] [P_l] = [P_l] ⊗ 1 + 1 ⊗ [P_l]`. The classes of the words span `K₀(R)` up to nonzero
scalars and `K₀(R) ⊗ K₀(R)` is torsion free, so `[Res] ([P_l] x) = Λ_l ([Res] x)` for all `x`,
and this gives coassociativity and multiplicativity (Khovanov–Lauda I, Propositions 3.1 and 3.2).

## Main results

* `KLRAlgebra.K0.IsComul.map_single_mul`: `[Res] ([P_l] x) = Λ_l ([Res] x)`.
* `KLRAlgebra.K0.IsComul.coassoc_of_symm`: coassociativity.
* `KLRAlgebra.K0.IsComul.map_mul_of_symm`: multiplicativity for the twisted product.
-/

universe u v

open scoped TensorProduct DirectSum

open LaurentPolynomial

namespace KLRAlgebra.K0

open QuantumGroup

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

omit [DecidableEq I] hc in
/-- `K₀(R(ν))` is free over `ℤ[q, q⁻¹]` when the dots have positive degree. -/
theorem free (ν : Multiset I) : Module.Free ℤ[T;T⁻¹] (K₀ c Q ν) := by
  obtain ⟨m, hb, hf⟩ := exists_grading_eq_bot_and_finite Q c (ν := ν) fun i _ => by
    rw [hd.out i]; exact two_pos
  exact GradedModuleCatB.free_gradedK0 ⟨m, hb⟩ hf

omit hc [DecidableEq I] in
/-- `K₀(R)` is free over `ℤ[q, q⁻¹]` when the dots have positive degree. -/
theorem free_directSum : Module.Free ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) := by
  have := free c Q
  exact inferInstanceAs (Module.Free ℤ[T;T⁻¹] (Π₀ ν, K₀ c Q ν))

/-- A linear map on `K₀(R)` to a torsion-free module is determined by the classes of the words. -/
theorem ext_simpleWord {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    [Module.Free ℤ[T;T⁻¹] M] {f g : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] M}
    (h : ∀ w : List I, f (K0.divClass c Q (simpleWord w)) = g (K0.divClass c Q (simpleWord w))) :
    f = g := by
  refine LinearMap.ext_on_range (K0.span_divClass c Q) fun w => ?_
  obtain ⟨r, u, hr, hu⟩ := exists_smul_divClass_eq_simpleWord c Q w
  refine smul_right_injective M hr ?_
  simp only [← map_smul, hu, h u]

/-- The sum of the `l · a` over the letters `a` of `μ`. -/
def degreePairing (l : I) (μ : Multiset I) : ℤ := (μ.map (c l)).sum

/-- The map `x ↦ q ^ (-(l · μ)) x` on the summand of `μ`. -/
noncomputable def degreeTwist (l : I) : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] ⨁ ν, K₀ c Q ν :=
  DirectSum.toModule ℤ[T;T⁻¹] (Multiset I) _ fun μ =>
    (T (-degreePairing c l μ) : ℤ[T;T⁻¹]) • DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ

omit hc hd in
/-- The twist on a summand. -/
theorem degreeTwist_lof (l : I) (μ : Multiset I) (x : K₀ c Q μ) :
    degreeTwist c Q l (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ x) =
      (T (-degreePairing c l μ) : ℤ[T;T⁻¹]) •
        DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ x := by
  rw [degreeTwist, DirectSum.toModule_lof, LinearMap.smul_apply]

omit hc hd in
/-- The twist fixes the unit. -/
theorem degreeTwist_one (l : I) : degreeTwist c Q l 1 = 1 := by
  refine (degreeTwist_lof c Q l 0 (K0.one c Q)).trans ?_
  simp [degreePairing]
  rfl

/-- The twist on the class of a word. -/
theorem degreeTwist_simpleWord (l : I) (w : List I) :
    degreeTwist c Q l (K0.divClass c Q (simpleWord w)) =
      (T (-(w.map (c l)).sum) : ℤ[T;T⁻¹]) • K0.divClass c Q (simpleWord w) := by
  refine (degreeTwist_lof c Q l (divContent (simpleWord w)) _).trans ?_
  have h : degreePairing c l (divContent (simpleWord w)) = (w.map (c l)).sum := by
    rw [degreePairing, divContent_simpleWord, Multiset.map_coe, Multiset.sum_coe]
  rw [h]
  rfl

/-- The class of a word with the first letter split off. -/
theorem divClass_simpleWord_cons (l : I) (w : List I) :
    K0.divClass c Q (simpleWord (l :: w)) =
      K0.divClass c Q [(l, 1)] * K0.divClass c Q (simpleWord w) :=
  divClass_cons c Q (l, 1) (simpleWord w)

/-- The twisted product with `[P_l] ⊗ 1 + 1 ⊗ [P_l]` from the left:
`x ⊗ y ↦ [P_l] x ⊗ y + q ^ (-(l · |x|)) x ⊗ [P_l] y`. -/
noncomputable def leftStep (l : I) :
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) :=
  TensorProduct.map (LinearMap.mulLeft ℤ[T;T⁻¹] (K0.divClass c Q [(l, 1)])) LinearMap.id +
    TensorProduct.map (degreeTwist c Q l)
      (LinearMap.mulLeft ℤ[T;T⁻¹] (K0.divClass c Q [(l, 1)]))

omit [DecidableEq I] [Fact (IsHomogeneous c Q)] hc hd in
/-- The form is the pairing of a Cartan datum. -/
theorem exists_cartanDatum [hI : Fact (IsHomogeneous c Q)] (hc : ∀ i j, c i j = c j i)
    (hd : ∀ i, c i i = 2) (hQ : ∀ i j, i ≠ j → Q i j ≠ 0) :
    ∃ C : CartanDatum I, ∀ i j, C.pairing i j = c i j := by
  refine ⟨⟨Matrix.of c, fun _ => 1, hd, fun i j hij => ?_, fun _ => one_pos, fun i j => by
    simp [hc i j]⟩, fun i j => ?_⟩
  · obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 (hQ i j hij)
    have h := hI.out i j hij m hm
    rw [hd i, hd j, ← hc i j] at h
    show c i j ≤ 0
    omega
  · show ((1 : ℕ) : ℤ) * c i j = c i j
    rw [Nat.cast_one, one_mul]

variable (hQ : ∀ i j, i ≠ j → Q i j ≠ 0 ∧ Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))

section Comul

variable {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
  (hΔ : K0.IsComul c Q Δ)

include hQ hΔ

/-- The comultiplication on the class of a word, through Lusztig's exponent of the markings. -/
theorem IsComul.map_simpleWord_of_symm (C : CartanDatum I) (hC : ∀ i j, C.pairing i j = c i j)
    {m : ℕ} (i : Fin m → I) :
    Δ (K0.divClass c Q (simpleWord (List.ofFn i))) = ∑ s : Fin m → Bool,
      (T (-LusztigFree.splitPairing C i s) : ℤ[T;T⁻¹]) •
        (K0.divClass c Q (simpleWord (LusztigFree.subword i s true)) ⊗ₜ[ℤ[T;T⁻¹]]
          K0.divClass c Q (simpleWord (LusztigFree.subword i s false))) := by
  have hpos : ∀ i, 0 < c i i := fun i => by rw [hd.out i]; exact two_pos
  refine IsComul.map_divClass_simpleWord_of c Q
    (fun _ i s => -LusztigFree.splitPairing C i s) (fun ν' ν'' u => ?_) hΔ i
  simp only [LusztigFree.splitPairing, hC]
  exact exists_isRestrictionDecomposition_idem_of_symm c Q hpos hQ u

/-- `[Res] [P_l w] = Λ_l ([Res] [P_w])` for a vertex `l` and a word `w`. -/
theorem IsComul.map_simpleWord_cons (l : I) (w : List I) :
    Δ (K0.divClass c Q (simpleWord (l :: w))) =
      leftStep c Q l (Δ (K0.divClass c Q (simpleWord w))) := by
  obtain ⟨C, hC⟩ := exists_cartanDatum c Q hc.out hd.out fun i j h => (hQ i j h).1
  have hw : l :: w = List.ofFn (Fin.cons l w.get : Fin (w.length + 1) → I) := by
    rw [List.ofFn_cons, List.ofFn_get]
  conv_rhs => rw [← List.ofFn_get w]
  rw [hw, IsComul.map_simpleWord_of_symm c Q hQ hΔ C hC,
    IsComul.map_simpleWord_of_symm c Q hQ hΔ C hC, map_sum,
    ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : ∀ b : Bool, (Fin.consEquiv fun _ : Fin (w.length + 1) => Bool) (b, s) =
      (Fin.cons b s : Fin (w.length + 1) → Bool) := fun _ => rfl
  simp only [he, LusztigFree.subword_cons, LusztigFree.splitPairing_cons_true,
    LusztigFree.splitPairing_cons_false, Fin.cons_zero, Fin.cons_succ]
  have hsucc : ((Fin.cons l w.get : Fin (w.length + 1) → I) ∘ Fin.succ) = w.get :=
    funext fun a => Fin.cons_succ (α := fun _ => I) l w.get a
  rw [hsucc, ← LusztigFree.sum_map_subword w.get s true (C.pairing l)]
  simp only [Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, List.nil_append,
    List.singleton_append, divClass_simpleWord_cons, map_smul, leftStep, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulLeft_apply,
    degreeTwist_simpleWord, TensorProduct.smul_tmul', neg_add]
  rw [funext (hC l), T_add]
  simp only [smul_smul, mul_comm]

/-- `[Res] 1 = 1 ⊗ 1`. -/
theorem IsComul.map_one_of_symm : Δ 1 = 1 ⊗ₜ[ℤ[T;T⁻¹]] 1 := by
  obtain ⟨C, hC⟩ := exists_cartanDatum c Q hc.out hd.out fun i j h => (hQ i j h).1
  have h := IsComul.map_simpleWord_of_symm c Q hQ hΔ C hC (Fin.elim0 : Fin 0 → I)
  simpa [simpleWord, LusztigFree.subword, LusztigFree.splitPairing, divClass_nil] using h

/-- `[Res] ([P_l] x) = Λ_l ([Res] x)` for every `x`. -/
theorem IsComul.map_single_mul (l : I) (x : ⨁ ν, K₀ c Q ν) :
    Δ (K0.divClass c Q [(l, 1)] * x) = leftStep c Q l (Δ x) := by
  have := free_directSum c Q
  have h : Δ ∘ₗ LinearMap.mulLeft ℤ[T;T⁻¹] (K0.divClass c Q [(l, 1)]) = leftStep c Q l ∘ₗ Δ :=
    ext_simpleWord c Q fun w => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← divClass_simpleWord_cons]
      exact IsComul.map_simpleWord_cons c Q hQ hΔ l w
  exact LinearMap.congr_fun h x

/-- `[Res] [P_l] = [P_l] ⊗ 1 + 1 ⊗ [P_l]`. -/
theorem IsComul.map_single_of_symm (l : I) :
    Δ (K0.divClass c Q [(l, 1)]) = K0.divClass c Q [(l, 1)] ⊗ₜ[ℤ[T;T⁻¹]] 1 +
      1 ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(l, 1)] := by
  conv_lhs => rw [← mul_one (K0.divClass c Q [(l, 1)])]
  rw [IsComul.map_single_mul c Q hQ hΔ, IsComul.map_one_of_symm c Q hQ hΔ, leftStep,
    LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
    mul_one, LinearMap.id_apply, degreeTwist_one]

/-- The twist commutes with the comultiplication, which preserves the degree. -/
theorem IsComul.map_degreeTwist (l : I) (x : ⨁ ν, K₀ c Q ν) :
    Δ (degreeTwist c Q l x) =
      TensorProduct.map (degreeTwist c Q l) (degreeTwist c Q l) (Δ x) := by
  have := free_directSum c Q
  have h : Δ ∘ₗ degreeTwist c Q l =
      TensorProduct.map (degreeTwist c Q l) (degreeTwist c Q l) ∘ₗ Δ :=
    ext_simpleWord c Q fun w => by
      obtain ⟨C, hC⟩ := exists_cartanDatum c Q hc.out hd.out fun i j h => (hQ i j h).1
      rw [LinearMap.comp_apply, LinearMap.comp_apply, degreeTwist_simpleWord, map_smul,
        ← List.ofFn_get w, IsComul.map_simpleWord_of_symm c Q hQ hΔ C hC, map_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : ((List.ofFn w.get).map (c l)).sum =
          ((LusztigFree.subword w.get s true).map (c l)).sum +
            ((LusztigFree.subword w.get s false).map (c l)).sum := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, ← coe_subword_add_coe_subword w.get s,
          Multiset.map_add, Multiset.sum_add]
        simp only [Multiset.map_coe, Multiset.sum_coe]
      rw [hs, map_smul, TensorProduct.map_tmul, degreeTwist_simpleWord, degreeTwist_simpleWord,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', neg_add, T_add]
      simp only [TensorProduct.smul_tmul', smul_smul]
      congr 2
      ring
  exact LinearMap.congr_fun h x

/-- **`[Res]` is coassociative** (Khovanov–Lauda I, Proposition 3.2). -/
theorem IsComul.coassoc_of_symm :
    (TensorProduct.assoc ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) (⨁ ν, K₀ c Q ν)
      (⨁ ν, K₀ c Q ν)).toLinearMap ∘ₗ Δ.rTensor (⨁ ν, K₀ c Q ν) ∘ₗ Δ =
      Δ.lTensor (⨁ ν, K₀ c Q ν) ∘ₗ Δ := by
  have := free_directSum c Q
  set B := ⨁ ν, K₀ c Q ν
  refine ext_simpleWord c Q fun w => ?_
  induction w with
  | nil =>
    have h1 : K0.divClass c Q (simpleWord ([] : List I)) = 1 := divClass_nil c Q
    simp [h1, IsComul.map_one_of_symm c Q hQ hΔ]
  | cons l w ih =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at ih ⊢
    rw [divClass_simpleWord_cons, IsComul.map_single_mul c Q hQ hΔ]
    -- both sides are the image of the value at `w` under the same map of the triple product
    let Ψ : B ⊗[ℤ[T;T⁻¹]] (B ⊗[ℤ[T;T⁻¹]] B) →ₗ[ℤ[T;T⁻¹]] B ⊗[ℤ[T;T⁻¹]] (B ⊗[ℤ[T;T⁻¹]] B) :=
      TensorProduct.map (LinearMap.mulLeft ℤ[T;T⁻¹] (K0.divClass c Q [(l, 1)])) LinearMap.id +
        TensorProduct.map (degreeTwist c Q l) (leftStep c Q l)
    have hL : ∀ t : B ⊗[ℤ[T;T⁻¹]] B,
        TensorProduct.assoc ℤ[T;T⁻¹] B B B (Δ.rTensor B (leftStep c Q l t)) =
          Ψ (TensorProduct.assoc ℤ[T;T⁻¹] B B B (Δ.rTensor B t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul x y =>
        simp only [leftStep, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.mulLeft_apply, map_add, LinearMap.rTensor_tmul,
          IsComul.map_single_mul c Q hQ hΔ, IsComul.map_degreeTwist c Q hQ hΔ]
        generalize Δ x = s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s s' hs hs' =>
          simp only [map_add, TensorProduct.add_tmul] at hs hs' ⊢
          rw [← hs, ← hs']
          abel
        | tmul a b =>
          simp only [Ψ, leftStep, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.mulLeft_apply, TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul,
            TensorProduct.tmul_add]
          abel
    have hR : ∀ t : B ⊗[ℤ[T;T⁻¹]] B,
        Δ.lTensor B (leftStep c Q l t) = Ψ (Δ.lTensor B t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul x y =>
        simp only [Ψ, leftStep, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.mulLeft_apply, map_add, LinearMap.lTensor_tmul,
          IsComul.map_single_mul c Q hQ hΔ]
    rw [hL, hR, ih]

omit [DecidableEq I] hc hd hQ hΔ in
/-- The pairing of a vertex with a degree. -/
theorem liftAddHom_single_apply (l : I) (μ : I →₀ ℕ) :
    (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
      (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j))) (Finsupp.single l 1) μ =
      degreePairing c l (Finsupp.toMultiset μ) := by
  simp only [Finsupp.liftAddHom_apply_single, multiplesHom_apply, one_smul, degreePairing]
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, Multiset.map_add, Multiset.sum_add, hf, hg]
  | single a n => simp [Multiset.map_nsmul, Multiset.sum_nsmul]

omit hQ hΔ in
/-- The powers of the unit `q` of `ℤ[q, q⁻¹]`. -/
theorem unit_T_zpow (n : ℤ) : (((isUnit_T 1).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  have key : ∀ m : ℕ, (((isUnit_T 1).unit ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T m := fun m => by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_one]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, key]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [key, ← T_add, add_neg_cancel, T_zero]

variable [GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range
  (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))]

/-- The twisted product with `[Res] [P_l]` from the left is `Λ_l`. -/
theorem IsComul.mul_map_single (l : I)
    (t : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) :
    TwistedBialgebra.mul (isUnit_T 1).unit
      (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
        (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j)))
      (fun ν : I →₀ ℕ => LinearMap.range
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)))
      (Δ (K0.divClass c Q [(l, 1)])) t = leftStep c Q l t := by
  induction t using TwistedBialgebra.induction_of_mem
    (fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) with
  | h0 => simp only [map_zero]
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | hmem ν ν' x y hx hy =>
    have hl : K0.divClass c Q [(l, 1)] ∈ LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
        (K₀ c Q) (Finsupp.toMultiset (Finsupp.single l 1))) :=
      K0.lof_mem_range c Q (by rw [Finsupp.toMultiset_single, one_nsmul, divContent_single]) _
    have hone : (1 : ⨁ ν, K₀ c Q ν) ∈ LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
        (K₀ c Q) (Finsupp.toMultiset (0 : I →₀ ℕ))) :=
      SetLike.GradedOne.one_mem (A := fun ν : I →₀ ℕ => LinearMap.range
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)))
    have hmul := @TwistedBialgebra.mul_tmul_of_mem ℤ[T;T⁻¹] _ (isUnit_T 1).unit (I →₀ ℕ) _ _
      (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
        (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j))) (⨁ ν, K₀ c Q ν) _ _
      (fun ν : I →₀ ℕ => LinearMap.range
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) _
    rw [IsComul.map_single_of_symm c Q hQ hΔ, map_add, LinearMap.add_apply,
      hmul _ _ hone hx, hmul _ _ hl hx, map_zero, AddMonoidHom.zero_apply, neg_zero, zpow_zero,
      Units.val_one, one_smul, liftAddHom_single_apply, unit_T_zpow, one_mul, one_mul, leftStep,
      LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
    obtain ⟨z, rfl⟩ := hx
    rw [degreeTwist_lof, TensorProduct.smul_tmul']

/-- **`[Res]` is multiplicative** for the twisted product with `q ^ (-(ν · ν'))`
(Khovanov–Lauda I, Proposition 3.2). -/
theorem IsComul.map_mul_of_symm (x y : ⨁ ν, K₀ c Q ν) :
    Δ (x * y) = TwistedBialgebra.mul (isUnit_T 1).unit
      (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
        (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j)))
      (fun ν : I →₀ ℕ => LinearMap.range
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) (Δ x) (Δ y) := by
  have := free_directSum c Q
  revert x
  suffices h : ∀ (w : List I) (y : ⨁ ν, K₀ c Q ν), Δ (K0.divClass c Q (simpleWord w) * y) =
      TwistedBialgebra.mul (isUnit_T 1).unit _ _ (Δ (K0.divClass c Q (simpleWord w))) (Δ y) from
    fun x => LinearMap.congr_fun (ext_simpleWord c Q
      (f := Δ ∘ₗ LinearMap.mulRight ℤ[T;T⁻¹] y)
      (g := (TwistedBialgebra.mul (isUnit_T 1).unit _ _).flip (Δ y) ∘ₗ Δ) fun w => h w y) x
  intro w
  induction w with
  | nil =>
    intro y
    have h1 : K0.divClass c Q (simpleWord ([] : List I)) = 1 := divClass_nil c Q
    rw [h1, one_mul, IsComul.map_one_of_symm c Q hQ hΔ]
    exact (TwistedBialgebra.one_mul _ _ _ _).symm
  | cons l w ih =>
    intro y
    rw [divClass_simpleWord_cons, mul_assoc, IsComul.map_single_mul c Q hQ hΔ,
      IsComul.map_single_mul c Q hQ hΔ, ← IsComul.mul_map_single c Q hQ hΔ,
      ← IsComul.mul_map_single c Q hQ hΔ, ih]
    exact (TwistedBialgebra.mul_assoc _ _ _ _ _ _).symm

end Comul

end KLRAlgebra.K0
