import Canon.Lemmas.Links3.Nichols.Ideal
import Canon.RingTheory.HopfAlgebra.Nichols.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The braided coproduct and the skew derivations

For a braiding that is diagonal in a basis, the right skew derivations are the parts of the braided
coproduct of the tensor algebra with a basis vector in the second factor. So the ideal given by the
skew derivations is the largest ideal `TensorAlgebra.nicholsIdeal` among the braided Hopf ideals.

## Main results

* `Published3.equivFreeAlgebra_mem_nicholsIdeal_iff`: the two ideals agree.
-/

namespace Published3

open FreeAlgebra Nichols TensorProduct LinearMap

variable {k I V : Type*} [Field k] [AddCommGroup V] [Module k V]

namespace Nichols

/-- A generator has no constant term. -/
@[simp] theorem algebraMapInv_ι (j : I) : algebraMapInv (ι k j) = (0 : k) := by
  simp [algebraMapInv]

/-- Induction on words in the free algebra, a letter being put in front. -/
theorem word_induction {P : FreeAlgebra k I → Prop} (one : P 1)
    (smul : ∀ (r : k) a, P a → P (r • a)) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ j a, P a → P (ι k j * a)) (a : FreeAlgebra k I) : P a := by
  suffices h : ∀ b, P b → P (a * b) by simpa using h 1 one
  induction a with
  | grade0 r => exact fun b hb => by simpa [← Algebra.smul_def] using smul r b hb
  | grade1 j => exact mul j
  | mul a a' ha ha' => exact fun b hb => by simpa [mul_assoc] using ha _ (ha' b hb)
  | add a a' ha ha' => exact fun b hb => by simpa [add_mul] using add _ _ (ha b hb) (ha' b hb)

/-- The product with `x j ⊗ 1 + 1 ⊗ x j` from the left in the braided tensor square of the free
algebra: `a ⊗ b ↦ x j a ⊗ b + σ j a ⊗ x j b`. -/
def mulCoproduct (q : I → I → kˣ) (j : I) :
    FreeAlgebra k I ⊗[k] FreeAlgebra k I →ₗ[k] FreeAlgebra k I ⊗[k] FreeAlgebra k I :=
  rTensor _ (mulLeft k (ι k j)) + TensorProduct.map (rescale (q j)).toLinearMap (mulLeft k (ι k j))

section Coproduct

variable {q : I → I → kˣ} {Δ : FreeAlgebra k I →ₗ[k] FreeAlgebra k I ⊗[k] FreeAlgebra k I}
  (h₁ : Δ 1 = 1 ⊗ₜ 1) (h : ∀ j a, Δ (ι k j * a) = mulCoproduct q j (Δ a))

include h₁ h

/-- The constant term in the second factor of a braided coproduct. -/
theorem lTensor_algebraMapInv (a : FreeAlgebra k I) :
    lTensor _ (algebraMapInv (R := k) (X := I)).toLinearMap (Δ a) = a ⊗ₜ 1 := by
  induction a using word_induction with
  | one => simp [h₁]
  | smul r a ha => rw [map_smul, map_smul, ha, smul_tmul']
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_tmul]
  | mul j a ha =>
    have hL : lTensor _ (algebraMapInv (R := k) (X := I)).toLinearMap ∘ₗ mulCoproduct q j =
        rTensor k (mulLeft k (ι k j)) ∘ₗ
          lTensor _ (algebraMapInv (R := k) (X := I)).toLinearMap := by
      ext a b
      simp [mulCoproduct, algebraMapInv]
    rw [h, ← comp_apply, hL, comp_apply, ha, rTensor_tmul, mulLeft_apply]

/-- A braided coproduct passes changes of scale. -/
theorem map_rescale (c : I → kˣ) (a : FreeAlgebra k I) :
    TensorProduct.map (rescale c).toLinearMap (rescale c).toLinearMap (Δ a) = Δ (rescale c a) := by
  induction a using word_induction with
  | one => simp [h₁]
  | smul r a ha => simp [ha]
  | add a b ha hb => simp [ha, hb]
  | mul j a ha =>
    have hL : TensorProduct.map (rescale c).toLinearMap (rescale c).toLinearMap ∘ₗ
        mulCoproduct q j = (c j : k) • mulCoproduct q j ∘ₗ
          TensorProduct.map (rescale c).toLinearMap (rescale c).toLinearMap := by
      ext a b
      simp [mulCoproduct, rescale_comm c, smul_tmul']
    rw [h, ← comp_apply, hL]
    simp [ha, h]

variable [DecidableEq I]

/-- The right skew derivations act on the second factor of a braided coproduct. -/
theorem lTensor_rightDerivation (i : I) (a : FreeAlgebra k I) :
    lTensor _ (rightDerivation q i) (Δ a) = Δ (rightDerivation q i a) := by
  induction a using word_induction with
  | one => simp [h₁]
  | smul r a ha => simp [ha]
  | add a b ha hb => simp [ha, hb]
  | mul j a ha =>
    have hL : lTensor _ (rightDerivation q i) ∘ₗ mulCoproduct q j =
        mulCoproduct q j ∘ₗ lTensor _ (rightDerivation q i) + (if i = j then (1 : k) else 0) •
          TensorProduct.map (rescale (q i)).toLinearMap (rescale (q i)).toLinearMap := by
      ext a b
      by_cases hij : i = j
      · subst hij
        simp [mulCoproduct, rightDerivation_mul, tmul_add, add_assoc]
      · simp [mulCoproduct, rightDerivation_mul, hij]
    rw [h, ← comp_apply, hL]
    by_cases hij : i = j
    · subst hij
      simp [ha, h, rightDerivation_mul, map_rescale h₁ h]
    · simp [ha, h, rightDerivation_mul, hij]

/-- The skew derivation along a word is the part of a braided coproduct which the constant term of
that derivation selects in the second factor. -/
theorem lTensor_wordDerivation (w : List I) (a : FreeAlgebra k I) :
    lTensor _ ((algebraMapInv (R := k) (X := I)).toLinearMap ∘ₗ wordDerivation q w) (Δ a) =
      wordDerivation q w a ⊗ₜ 1 := by
  rw [← lTensor_algebraMapInv h₁ h, lTensor_comp_apply]
  congr 1
  induction w generalizing a with
  | nil => exact lTensor_id_apply _ _ _
  | cons i w ih =>
    have hw : wordDerivation q (i :: w) = rightDerivation q i ∘ₗ wordDerivation q w :=
      LinearMap.ext fun a => wordDerivation_cons q i w a
    rw [hw, lTensor_comp_apply, ih, lTensor_rightDerivation h₁ h, comp_apply]

end Coproduct

variable {q : I → I → kˣ} {c : V ⊗[k] V →ₗ[k] V ⊗[k] V} {b : Module.Basis I k V}
  (hc : ∀ i j, c (b i ⊗ₜ b j) = (q i j : k) • b j ⊗ₜ b i)

include hc

/-- The braiding of a basis vector with an element of the tensor algebra. -/
theorem braidingLeft_equivFreeAlgebra_symm (j : I) (a : FreeAlgebra k I) :
    TensorAlgebra.braidingLeft c (b j ⊗ₜ (TensorAlgebra.equivFreeAlgebra b).symm a) =
      (TensorAlgebra.equivFreeAlgebra b).symm (rescale (q j) a) ⊗ₜ b j := by
  obtain ⟨R, hR, hι⟩ : ∃ R : TensorAlgebra k V →ₐ[k] (Module.End k (TensorAlgebra k V ⊗[k] V))ᵐᵒᵖ,
      (∀ v x, TensorAlgebra.braidingLeft c (v ⊗ₜ x) = (R x).unop (1 ⊗ₜ v)) ∧
        ∀ v x u, (R (TensorAlgebra.ι k v)).unop (x ⊗ₜ u) =
          rTensor V (mulLeft k x ∘ₗ TensorAlgebra.ι k) (c (u ⊗ₜ v)) := by
    refine ⟨TensorAlgebra.lift k ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ (curry
      ((mul' k (TensorAlgebra k V)).rTensor V ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) (TensorAlgebra k V) V).symm.toLinearMap ∘ₗ
        ((TensorAlgebra.ι k).rTensor V ∘ₗ c).lTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) V V).toLinearMap)).flip),
      fun v x => rfl, fun v x u => ?_⟩
    rw [TensorAlgebra.lift_ι_apply]
    change (mul' k (TensorAlgebra k V)).rTensor V ((TensorProduct.assoc k _ _ V).symm
      (x ⊗ₜ (TensorAlgebra.ι k).rTensor V (c (u ⊗ₜ v)))) = _
    induction c (u ⊗ₜ v) with
    | zero => simp
    | tmul => rfl
    | add y z hy hz => simp [tmul_add, hy, hz]
  have h (x : TensorAlgebra k V) : (R ((TensorAlgebra.equivFreeAlgebra b).symm a)).unop
      (x ⊗ₜ b j) = (x * (TensorAlgebra.equivFreeAlgebra b).symm (rescale (q j) a)) ⊗ₜ b j := by
    induction a generalizing x with
    | grade0 r => simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
    | grade1 i => simp [hι, hc, smul_tmul']
    | mul a a' ha ha' => simp [ha, ha', mul_assoc]
    | add a a' ha ha' => simp [ha, ha', mul_add, add_tmul]
  rw [hR, h, one_mul]

/-- The recursion of the braided coproduct of the tensor algebra. -/
theorem map_braidedComul (j : I) (a : FreeAlgebra k I) :
    TensorProduct.map (TensorAlgebra.equivFreeAlgebra b).toLinearMap
        (TensorAlgebra.equivFreeAlgebra b).toLinearMap
        (TensorAlgebra.braidedComul c ((TensorAlgebra.equivFreeAlgebra b).symm (ι k j * a))) =
      mulCoproduct q j (TensorProduct.map (TensorAlgebra.equivFreeAlgebra b).toLinearMap
        (TensorAlgebra.equivFreeAlgebra b).toLinearMap
        (TensorAlgebra.braidedComul c ((TensorAlgebra.equivFreeAlgebra b).symm a))) := by
  obtain ⟨M, hM, hι⟩ : ∃ M : TensorAlgebra k V →ₐ[k]
      Module.End k (TensorAlgebra k V ⊗[k] TensorAlgebra k V),
      (∀ x, TensorAlgebra.braidedComul c x = M x (1 ⊗ₜ 1)) ∧
        ∀ x y, M (TensorAlgebra.ι k (b j)) (x ⊗ₜ y) = (TensorAlgebra.ι k (b j) * x) ⊗ₜ y +
          lTensor _ (mulRight k y ∘ₗ TensorAlgebra.ι k)
            (TensorAlgebra.braidingLeft c (b j ⊗ₜ x)) := by
    refine ⟨TensorAlgebra.lift k (curry
      ((mul' k (TensorAlgebra k V) ∘ₗ TensorProduct.map (TensorAlgebra.ι k) LinearMap.id).rTensor
          (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k V (TensorAlgebra k V) (TensorAlgebra k V)).symm.toLinearMap +
      (mul' k (TensorAlgebra k V) ∘ₗ TensorProduct.map (TensorAlgebra.ι k) LinearMap.id).lTensor
          (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k (TensorAlgebra k V) V (TensorAlgebra k V)).toLinearMap ∘ₗ
        (TensorAlgebra.braidingLeft c).rTensor (TensorAlgebra k V) ∘ₗ
        (TensorProduct.assoc k V (TensorAlgebra k V) (TensorAlgebra k V)).symm.toLinearMap)),
      fun x => rfl, fun x y => ?_⟩
    rw [TensorAlgebra.lift_ι_apply]
    change (TensorAlgebra.ι k (b j) * x) ⊗ₜ y +
      (mul' k (TensorAlgebra k V) ∘ₗ TensorProduct.map (TensorAlgebra.ι k) LinearMap.id).lTensor
        (TensorAlgebra k V) (TensorProduct.assoc k (TensorAlgebra k V) V (TensorAlgebra k V)
          (TensorAlgebra.braidingLeft c (b j ⊗ₜ x) ⊗ₜ y)) = _
    congr 1
    induction TensorAlgebra.braidingLeft c (b j ⊗ₜ x) with
    | zero => simp
    | tmul => rfl
    | add x y hx hy => simp [add_tmul, hx, hy]
  have h (z : TensorAlgebra k V ⊗[k] TensorAlgebra k V) :
      TensorProduct.map (TensorAlgebra.equivFreeAlgebra b).toLinearMap
        (TensorAlgebra.equivFreeAlgebra b).toLinearMap (M (TensorAlgebra.ι k (b j)) z) =
      mulCoproduct q j (TensorProduct.map (TensorAlgebra.equivFreeAlgebra b).toLinearMap
        (TensorAlgebra.equivFreeAlgebra b).toLinearMap z) := by
    induction z with
    | zero => simp
    | tmul x y =>
      obtain ⟨a, rfl⟩ := (TensorAlgebra.equivFreeAlgebra b).symm.surjective x
      rw [hι, braidingLeft_equivFreeAlgebra_symm hc]
      simp [mulCoproduct]
    | add y z hy hz => simp [hy, hz]
  rw [hM, hM, map_mul, map_mul, TensorAlgebra.equivFreeAlgebra_symm_ι, Module.End.mul_apply, h]

variable [DecidableEq I]

/-- The skew derivation along a word is the part of the braided coproduct of the tensor algebra
which the constant term of that derivation selects in the second factor. -/
theorem lTensor_braidedComul (w : List I) (x : TensorAlgebra k V) :
    lTensor _ ((algebraMapInv (R := k) (X := I)).toLinearMap ∘ₗ wordDerivation q w ∘ₗ
        (TensorAlgebra.equivFreeAlgebra b).toLinearMap) (TensorAlgebra.braidedComul c x) =
      (TensorAlgebra.equivFreeAlgebra b).symm
        (wordDerivation q w (TensorAlgebra.equivFreeAlgebra b x)) ⊗ₜ 1 := by
  have h := lTensor_wordDerivation (q := q)
    (Δ := TensorProduct.map (TensorAlgebra.equivFreeAlgebra b).toLinearMap
      (TensorAlgebra.equivFreeAlgebra b).toLinearMap ∘ₗ TensorAlgebra.braidedComul c ∘ₗ
        (TensorAlgebra.equivFreeAlgebra b).symm.toLinearMap)
    (by simp [TensorAlgebra.braidedComul]) (fun j a => map_braidedComul hc j a) w
    (TensorAlgebra.equivFreeAlgebra b x)
  have he : rTensor k (TensorAlgebra.equivFreeAlgebra b).symm.toLinearMap ∘ₗ
      lTensor _ ((algebraMapInv (R := k) (X := I)).toLinearMap ∘ₗ wordDerivation q w) ∘ₗ
        TensorProduct.map (TensorAlgebra.equivFreeAlgebra b).toLinearMap
          (TensorAlgebra.equivFreeAlgebra b).toLinearMap =
      lTensor _ ((algebraMapInv (R := k) (X := I)).toLinearMap ∘ₗ wordDerivation q w ∘ₗ
        (TensorAlgebra.equivFreeAlgebra b).toLinearMap) :=
    TensorProduct.ext' fun x y => by simp
  rw [← he, comp_apply, comp_apply]
  simp only [comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] at h
  rw [h, rTensor_tmul, AlgEquiv.toLinearMap_apply]

omit [DecidableEq I] hc in
/-- The coordinates of a tensor in a basis of the first factor are natural in the second factor. -/
theorem equivFinsuppOfBasisLeft_lTensor {W U U' κ : Type*} [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U'] [DecidableEq κ]
    (B : Module.Basis κ k W) (g : U →ₗ[k] U') (z : W ⊗[k] U) (m : κ) :
    equivFinsuppOfBasisLeft B (lTensor W g z) m = g (equivFinsuppOfBasisLeft B z m) := by
  induction z <;> simp_all

omit [DecidableEq I] hc in
/-- If functionals separate the elements of a space from a subspace, then their values on the second
factor separate the elements of a tensor product. -/
theorem lTensor_mkQ_eq_zero {W U κ : Type*} [AddCommGroup W] [Module k W] [AddCommGroup U]
    [Module k U] {f : κ → U →ₗ[k] k} {N : Submodule k U} (hN : ∀ u, (∀ i, f i u = 0) → u ∈ N)
    {z : W ⊗[k] U} (hz : ∀ i, lTensor W (f i) z = 0) : lTensor W N.mkQ z = 0 := by
  classical
  refine (equivFinsuppOfBasisLeft (Module.Basis.ofVectorSpace k W)).injective
    (Finsupp.ext fun m => ?_)
  rw [equivFinsuppOfBasisLeft_lTensor, map_zero, Finsupp.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact hN _ fun i => by rw [← equivFinsuppOfBasisLeft_lTensor, hz, map_zero, Finsupp.zero_apply]

omit [DecidableEq I] hc in
/-- The constant term of an element of the tensor algebra. -/
theorem algebraMapInv_equivFreeAlgebra (b : Module.Basis I k V) (x : TensorAlgebra k V) :
    algebraMapInv (TensorAlgebra.equivFreeAlgebra b x) = TensorAlgebra.algebraMapInv x := by
  have h : (algebraMapInv (R := k) (X := I)).comp (TensorAlgebra.equivFreeAlgebra b).toAlgHom =
      TensorAlgebra.algebraMapInv := by
    refine TensorAlgebra.hom_ext (b.ext fun i => ?_)
    simp [TensorAlgebra.algebraMapInv]
  exact DFunLike.congr_fun h x

omit [DecidableEq I] hc in
/-- The elements of degree one of the tensor algebra are those of the free algebra. -/
theorem map_range_ι (b : Module.Basis I k V) :
    (LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] _)).map
      (TensorAlgebra.equivFreeAlgebra b).toLinearMap = Submodule.span k (Set.range (ι k)) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Submodule.map_span,
    ← Set.range_comp, ← Set.range_comp]
  congr 2
  ext i
  simp

omit hc in
/-- A right skew derivation lowers the degree by one. -/
theorem rightDerivation_mem_pow (q : I → I → kˣ) (i : I) (n : ℕ) {a : FreeAlgebra k I}
    (ha : a ∈ Submodule.span k (Set.range (ι k : I → FreeAlgebra k I)) ^ (n + 1)) :
    rightDerivation q i a ∈ Submodule.span k (Set.range (ι k : I → FreeAlgebra k I)) ^ n := by
  have hσ {n : ℕ} {a : FreeAlgebra k I}
      (ha : a ∈ Submodule.span k (Set.range (ι k : I → FreeAlgebra k I)) ^ n) :
      rescale (q i) a ∈ Submodule.span k (Set.range (ι k : I → FreeAlgebra k I)) ^ n := by
    refine (Submodule.map_pow (Submodule.span k (Set.range (ι k))) (rescale (q i)) n).le.trans
      (pow_le_pow_left' ((Submodule.map_span_le _ _ _).2 ?_) n) (Submodule.mem_map_of_mem ha)
    rintro _ ⟨j, rfl⟩
    simpa using Submodule.smul_mem (Submodule.span k (Set.range (ι k))) (q i j : k)
      (Submodule.subset_span (Set.mem_range_self j))
  have h₁ {a : FreeAlgebra k I}
      (ha : a ∈ Submodule.span k (Set.range (ι k : I → FreeAlgebra k I))) :
      rightDerivation q i a ∈ (1 : Submodule k (FreeAlgebra k I)) := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      rw [rightDerivation_ι]
      split_ifs
      exacts [Submodule.one_le.1 le_rfl, zero_mem _]
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul r a _ ha => simpa using Submodule.smul_mem _ r ha
  induction n generalizing a with
  | zero =>
    rw [pow_zero]
    exact h₁ (by simpa using ha)
  | succ n ih =>
    rw [pow_succ'] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [rightDerivation_mul]
      refine add_mem ?_ (by simpa only [one_mul] using Submodule.mul_mem_mul (h₁ ha) (hσ hb))
      rw [pow_succ']
      exact Submodule.mul_mem_mul ha (ih hb)
    | add a _ b _ ha hb => simpa using add_mem ha hb

omit hc in
/-- The constant term of a skew derivation along a word depends only on the part of an element whose
degree is the length of the word. -/
theorem wordDerivation_eq_zero (q : I → I → kˣ) {w : List I} {n : ℕ} (hn : n ≠ w.length)
    {a : FreeAlgebra k I} (ha : a ∈ Submodule.span k (Set.range (ι k : I → FreeAlgebra k I)) ^ n) :
    algebraMapInv (wordDerivation q w a) = 0 := by
  induction w using List.reverseRecOn generalizing n a with
  | nil =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.succ_eq_add_one, pow_succ'] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have h : Submodule.span k (Set.range (ι k : I → FreeAlgebra k I)) ≤
          ker (algebraMapInv (R := k) (X := I)).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        simp [algebraMapInv]
      rw [wordDerivation_nil, map_mul, show algebraMapInv a = (0 : k) from h ha, zero_mul]
    | add a _ b _ ha hb => simp_all
  | append_singleton w i ih =>
    rw [wordDerivation_concat]
    obtain _ | n := n
    · rw [pow_zero] at ha
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 ha
      simp
    · exact ih (by simpa using hn) (rightDerivation_mem_pow q i n ha)

omit hc in
/-- The part of degree one of an element is given by the constant terms of its derivatives. -/
theorem repr_ιInv (b : Module.Basis I k V) (q : I → I → kˣ) (i : I) (x : TensorAlgebra k V) :
    b.repr (TensorAlgebra.ιInv x) i =
      algebraMapInv (rightDerivation q i (TensorAlgebra.equivFreeAlgebra b x)) := by
  let _ : Module kᵐᵒᵖ V := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  have : IsCentralScalar k V := ⟨fun r m => rfl⟩
  obtain ⟨a, rfl⟩ := (TensorAlgebra.equivFreeAlgebra b).symm.surjective x
  rw [AlgEquiv.apply_symm_apply]
  change b.repr (TensorAlgebra.toTrivSqZeroExt
    ((TensorAlgebra.equivFreeAlgebra b).symm a)).snd i = _
  have h (a : FreeAlgebra k I) : (TensorAlgebra.toTrivSqZeroExt
      ((TensorAlgebra.equivFreeAlgebra b).symm a)).fst = algebraMapInv a := by
    have h : (TrivSqZeroExt.fstHom k k V).comp (TensorAlgebra.toTrivSqZeroExt.comp
        (TensorAlgebra.equivFreeAlgebra b).symm.toAlgHom) = algebraMapInv := by
      ext j
      simp [algebraMapInv]
    exact DFunLike.congr_fun h a
  induction a using word_induction with
  | one => simp
  | smul r a ha => simp [ha]
  | add a b ha hb => simp [ha, hb]
  | mul j a ha => by_cases hij : i = j <;> simp [rightDerivation_mul, hij, h]

end Nichols

variable [DecidableEq I] {q : I → I → kˣ} {c : V ⊗[k] V →ₗ[k] V ⊗[k] V} {b : Module.Basis I k V}

/-- For a braiding which is diagonal in a basis, the ideal given by the skew derivations is a
braided Hopf ideal of the tensor algebra. -/
theorem isBraidedHopfIdeal_comap_nicholsIdeal
    (hc : ∀ i j, c (b i ⊗ₜ b j) = (q i j : k) • b j ⊗ₜ b i) :
    TensorAlgebra.IsBraidedHopfIdeal c (((nicholsIdeal q).restrictScalars k).comap
      (TensorAlgebra.equivFreeAlgebra b).toLinearMap) where
  mul_mem_left a x hx := by
    simpa using Ideal.mul_mem_left (nicholsIdeal q) (TensorAlgebra.equivFreeAlgebra b a) hx
  mul_mem_right a x hx := by
    simpa using Ideal.mul_mem_right (TensorAlgebra.equivFreeAlgebra b a) (nicholsIdeal q) hx
  proj_mem n x hx w := by
    classical
    have h {m : ℕ} (hm : m ≠ w.length) : algebraMapInv (wordDerivation q w
        (TensorAlgebra.equivFreeAlgebra b (GradedAlgebra.proj
          (LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V) ^ ·) m x))) = 0 := by
      refine wordDerivation_eq_zero q hm ?_
      rw [← map_range_ι b]
      exact (Submodule.map_pow _ (TensorAlgebra.equivFreeAlgebra b).toAlgHom m).le
        (Submodule.mem_map_of_mem (SetLike.coe_mem _))
    by_cases hn : n = w.length
    · have hs := hx w
      rw [← DirectSum.sum_support_decompose
        (LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V) ^ ·) x] at hs
      simp only [map_sum] at hs
      refine (Finset.sum_eq_single n (fun m _ hm => h fun h => hm (h.trans hn.symm))
        fun hn => ?_).symm.trans hs
      simp [DFinsupp.notMem_support_iff.1 hn]
    · exact h hn
  le_ker_counit x hx := (algebraMapInv_equivFreeAlgebra b x).symm.trans (hx [])
  le_ker_ιInv x hx := by
    rw [LinearMap.mem_ker, ← b.repr.map_eq_zero_iff]
    ext i
    rw [repr_ιInv b q]
    exact hx [i]
  comul_mem x hx := by
    rw [sup_comm, ← TensorProduct.map_ker (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _),
      LinearMap.mem_ker, ← lTensor_comp_rTensor, comp_apply]
    refine lTensor_mkQ_eq_zero (f := fun w => (algebraMapInv (R := k) (X := I)).toLinearMap ∘ₗ
      wordDerivation q w ∘ₗ (TensorAlgebra.equivFreeAlgebra b).toLinearMap)
      (N := ((nicholsIdeal q).restrictScalars k).comap
        (TensorAlgebra.equivFreeAlgebra b).toLinearMap) (fun _ h => h) fun w => ?_
    rw [← comp_apply, lTensor_comp_rTensor, ← rTensor_comp_lTensor, comp_apply,
      lTensor_braidedComul hc, rTensor_tmul]
    have hw : wordDerivation q w (TensorAlgebra.equivFreeAlgebra b x) ∈ nicholsIdeal q := by
      induction w with
      | nil => exact hx
      | cons i w ih => rw [wordDerivation_cons]; exact rightDerivation_mem_nicholsIdeal i ih
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (by simpa using hw), zero_tmul]

/-- For a braiding which is diagonal in a basis, the ideal of the Nichols algebra in the free
algebra is the largest braided Hopf ideal of the tensor algebra. -/
theorem equivFreeAlgebra_mem_nicholsIdeal_iff
    (hc : ∀ i j, c (b i ⊗ₜ b j) = (q i j : k) • b j ⊗ₜ b i) {x : TensorAlgebra k V} :
    TensorAlgebra.equivFreeAlgebra b x ∈ nicholsIdeal q ↔ x ∈ TensorAlgebra.nicholsIdeal c := by
  constructor
  · exact fun hx => le_sSup (isBraidedHopfIdeal_comap_nicholsIdeal hc) hx
  · suffices h : TensorAlgebra.nicholsIdeal c ≤ ((nicholsIdeal q).restrictScalars k).comap
      (TensorAlgebra.equivFreeAlgebra b).toLinearMap from fun hx => h hx
    refine sSup_le fun J (hJ : TensorAlgebra.IsBraidedHopfIdeal c J) x hx w => ?_
    induction w using List.reverseRecOn generalizing x with
    | nil => exact (algebraMapInv_equivFreeAlgebra b x).trans (hJ.le_ker_counit hx)
    | append_singleton w i ih =>
      rw [wordDerivation_concat]
      have h : (TensorAlgebra.equivFreeAlgebra b).symm
          (rightDerivation q i (TensorAlgebra.equivFreeAlgebra b x)) ∈ J := by
        have h := lTensor_braidedComul hc [i] x
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, hyz⟩ := Submodule.mem_sup.1 (hJ.comul_mem x hx)
        have hi : ((algebraMapInv (R := k) (X := I)).toLinearMap ∘ₗ wordDerivation q [i] ∘ₗ
            (TensorAlgebra.equivFreeAlgebra b).toLinearMap) ∘ₗ J.subtype = 0 := by
          ext y
          have hy := repr_ιInv b q i y
          rw [show TensorAlgebra.ιInv (y : TensorAlgebra k V) = 0 from hJ.le_ker_ιInv y.2] at hy
          simpa [wordDerivation] using hy.symm
        rw [← hyz, map_add, ← comp_apply (lTensor _ _) (lTensor _ _), ← lTensor_comp, hi] at h
        apply_fun rTensor k J.mkQ at h
        have h₀ (f : TensorAlgebra k V →ₗ[k] k) :
            rTensor k J.mkQ ∘ₗ lTensor _ f ∘ₗ rTensor _ J.subtype = 0 :=
          TensorProduct.ext' fun y z => by simp [(Submodule.Quotient.mk_eq_zero J).2 y.2]
        rw [lTensor_zero, LinearMap.zero_apply, add_zero, ← comp_apply, ← comp_apply,
          comp_assoc, h₀, LinearMap.zero_apply, rTensor_tmul] at h
        have h := congrArg (TensorProduct.rid k _) h
        rw [map_zero, TensorProduct.rid_tmul, one_smul] at h
        simpa [wordDerivation] using (Submodule.Quotient.mk_eq_zero J).1 h.symm
      simpa using ih _ h

end Published3
