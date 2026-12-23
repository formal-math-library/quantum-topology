/-
The quasi-R-matrices at inverse parameters.
-/
import Canon.Lemmas.FurtherNotions.DualCategoryO.LoopTwist
import Canon.Lemmas.QuantumAffine.Borel.QuasiRMatrix

/-!
# The quasi-R-matrices at inverse parameters

Let `q q' = 1`, `ι` the anti-isomorphism from the Borel algebra at `q'` to the one at `q` that fixes
the generators, and `τ` the antipode from the loop algebra at `q'` to the one at `q`, with
`τ(f) = -f k`.  Then `ι ⊗ τ` takes the component `Θ'_β` of the quasi-R-matrix at `q'` to
`Θ_β (1 ⊗ k_β)`; for `β = m δ` the factor `k_β` is `1`.

## Main definitions

* `FurtherNotions.GradedDual.invertTensor`: the map `ι ⊗ τ`.

## Main statements

* `FurtherNotions.GradedDual.IsLoopTwist.invertTensor_quasiRMatrix`.
-/

open MulOpposite TensorProduct QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Borel
open QuantumGroup.QuantumAffine.Loop (kmono kmono_add kmono_zero nodeRoot)

namespace FurtherNotions.GradedDual

/-- A relation of the form of the R-matrix from the one that `ι ⊗ τ` makes of it. -/
theorem relation_of_twisted {A : Type*} [Ring A] [Algebra ℂ A] {T U ε E k k' K : A} {c : ℂ}
    (hk : k * k' = 1) (hK : k * K = K * k) (hεk : ε * k = k * ε) (hεK : ε * K = K * ε)
    (hT : k * T = c • (T * k)) (hE : K * E = c • (E * K))
    (h : T * -(k' * E) + ε * U * k = -(k' * E) * T + k' * U * ε) :
    T * K * E + U * (K * k) * (ε * k') = E * (T * K) + ε * k * (U * (K * k)) := by
  have hA : k * (T * (k' * E)) * K = T * K * E := by
    rw [← mul_assoc, hT, mul_assoc T K, hE, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_assoc T, mul_assoc T, ← mul_assoc k, hk, one_mul]
  have hB : k * (ε * U * k) * K = ε * k * (U * (K * k)) := by
    rw [hεk, ← hK]
    simp only [mul_assoc]
  have hC : k * (k' * E * T) * K = E * (T * K) := by
    rw [mul_assoc k' E, ← mul_assoc k, hk, one_mul, mul_assoc]
  have hD : k * (k' * U * ε) * K = U * (K * k) * (ε * k') := by
    rw [mul_assoc k' U, ← mul_assoc k, hk, one_mul, mul_assoc U, hεK, mul_assoc U,
      mul_assoc K, ← mul_assoc k, ← hεk, mul_assoc ε, hk, mul_one]
  have h1 := congrArg (fun z => k * z * K) h
  simp only [mul_add, add_mul, mul_neg, neg_mul, hA, hB, hC, hD] at h1
  calc T * K * E + U * (K * k) * (ε * k') =
      E * (T * K) + (-(E * (T * K)) + U * (K * k) * (ε * k')) + T * K * E := by abel
    _ = E * (T * K) + ε * k * (U * (K * k)) := by rw [← h1]; abel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q q' : ℂˣ}

section Words

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {e₀ : borel C q} {f₀ : QuantumLoop C q} (hpair : IsNodeZeroPair C q e₀ f₀)
include hC hind hq hpair

/-- A monomial in the `k_i` past a lowering generator. -/
theorem kmono_mul_nodeF (μ : I → ℤ) (o : Option I) :
    (kmono C q μ : QuantumLoop C q) * nodeF C q f₀ o =
      ((q ^ (-C.form μ (C.toWeight (nodeRoot C o))) : ℂˣ) : ℂ) •
        (nodeF C q f₀ o * (kmono C q μ : QuantumLoop C q)) := by
  rw [← C.form_neg_left]
  exact (Loop.isPreRep_nodes hC hind hq hpair).g_f μ o

/-- A monomial in the `k_i` past a word in the lowering generators. -/
theorem kmono_mul_prod_nodeF (μ : I → ℤ) (w : List (Option I)) :
    (kmono C q μ : QuantumLoop C q) * (w.map (nodeF C q f₀)).prod =
      ((q ^ (-C.form μ (C.toWeight (w.map (nodeRoot C)).sum)) : ℂˣ) : ℂ) •
        ((w.map (nodeF C q f₀)).prod * (kmono C q μ : QuantumLoop C q)) := by
  induction w with
  | nil => simp [C.toWeight_zero, C.form_zero_right]
  | cons o w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, kmono_mul_nodeF hC hind hq hpair,
      smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add,
      ← neg_add, ← C.form_add_right, ← C.toWeight_add, List.map_cons, List.sum_cons, mul_assoc]

/-- A word in the `-f_o k_o` is a multiple of the word in the `f_o` and the monomial in the `k_i` of
its weight. -/
theorem exists_prod_nodeF_mul_nodeK (w : List (Option I)) :
    ∃ c : ℂ, (w.map fun o => -(nodeF C q f₀ o * (nodeK C q 1 o : QuantumLoop C q))).prod =
      c • ((w.map (nodeF C q f₀)).prod *
        (kmono C q (w.map (nodeRoot C)).sum : QuantumLoop C q)) := by
  induction w with
  | nil => exact ⟨1, by simp [kmono_zero]⟩
  | cons o w ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨-(c * ((q ^ (-C.form (nodeRoot C o) (C.toWeight (w.map (nodeRoot C)).sum)) : ℂˣ) : ℂ)),
      ?_⟩
    rw [List.map_cons, List.prod_cons, hc, Loop.nodeK_eq_kBorel, Units.val_one, one_smul,
      Loop.coe_kBorel, mul_smul_comm, neg_mul, mul_assoc,
      ← mul_assoc (kmono C q _ : QuantumLoop C q),
      kmono_mul_prod_nodeF hC hind hq hpair, smul_mul_assoc, mul_smul_comm, smul_neg, smul_smul,
      ← neg_smul]
    simp only [List.map_cons, List.sum_cons, List.prod_cons, kmono_add, Units.val_mul, mul_assoc]

end Words

variable (hqq : q * q' = 1) (hqq' : q' * q = 1)

/-- The anti-isomorphism of the Borel algebras and a homomorphism of the loop algebras, side by
side. -/
noncomputable def invertTensor (τ : QuantumLoop C q' →ₐ[ℂ] QuantumLoop C q) :
    borel C q' ⊗[ℂ] QuantumLoop C q' →ₗ[ℂ] borel C q ⊗[ℂ] QuantumLoop C q :=
  TensorProduct.map ((opLinearEquiv ℂ).symm.toLinearMap ∘ₗ (invertBorel hqq' hqq).toLinearMap)
    τ.toLinearMap

variable {hqq hqq'} {τ : QuantumLoop C q' →ₐ[ℂ] QuantumLoop C q}

/-- The value on a pure tensor. -/
theorem invertTensor_tmul (b : borel C q') (x : QuantumLoop C q') :
    invertTensor hqq hqq' τ (b ⊗ₜ x) = unop (invertBorel hqq' hqq b) ⊗ₜ τ x := rfl

/-- The value on a product with a pure tensor on the right. -/
theorem invertTensor_mul_tmul (t : borel C q' ⊗[ℂ] QuantumLoop C q') (b : borel C q')
    (x : QuantumLoop C q') :
    invertTensor hqq hqq' τ (t * b ⊗ₜ x) =
      (unop (invertBorel hqq' hqq b) ⊗ₜ 1) * invertTensor hqq hqq' τ t * (1 ⊗ₜ τ x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => simp [invertTensor_tmul]
  | add s t hs ht => rw [add_mul, map_add, hs, ht, map_add, mul_add, add_mul]

/-- The value on a product with a pure tensor on the left. -/
theorem invertTensor_tmul_mul (t : borel C q' ⊗[ℂ] QuantumLoop C q') (b : borel C q')
    (x : QuantumLoop C q') :
    invertTensor hqq hqq' τ (b ⊗ₜ x * t) =
      (1 ⊗ₜ τ x) * invertTensor hqq hqq' τ t * (unop (invertBorel hqq' hqq b) ⊗ₜ 1) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => simp [invertTensor_tmul]
  | add s t hs ht => rw [mul_add, map_add, hs, ht, map_add, mul_add, add_mul]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The quasi-R-matrices at inverse parameters.** -/
theorem IsLoopTwist.invertTensor_quasiRMatrix {e₀ : borel C q'} {f₀ : QuantumLoop C q'}
    (h : IsLoopTwist hqq hqq' e₀ f₀ τ) (m : ℕ) :
    invertTensor hqq hqq' τ (quasiRMatrix C q' (imaginaryDegree C m)) =
      quasiRMatrix C q (imaginaryDegree C m) := by
  have hq' : ¬ IsOfFinOrder q' := by
    rwa [eq_inv_of_mul_eq_one_right hqq, isOfFinOrder_inv_iff]
  obtain ⟨h, hK, hE, hF⟩ := h
  obtain ⟨Θ', hΘ'⟩ := Loop.exists_isRaisingIntertwiner hC hind hq' h
  have hp := isNodeZeroPair_invert hqq' hqq h
  set e := unop (invertBorel hqq' hqq e₀)
  set f := unop (invertLoop hqq' f₀)
  -- the components multiplied by the monomials of their weights
  let w : (Option I → ℕ) → I → ℤ := fun β i => β (some i) - β none * C.highestRoot i
  obtain ⟨g, hgdef⟩ : ∃ g : (I → ℤ) → borel C q ⊗[ℂ] QuantumLoop C q,
    ∀ μ, g μ = 1 ⊗ₜ (kmono C q μ : QuantumLoop C q) := ⟨_, fun _ => rfl⟩
  have hg : ∀ μ ν, g μ * g ν = g (μ + ν) := fun μ ν => by simp [hgdef, kmono_add]
  have hg0 : g 0 = 1 := by simp [hgdef, kmono_zero, Algebra.TensorProduct.one_def]
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q,
    ∀ β, Θ β = invertTensor hqq hqq' τ (Θ' β) * g (-w β) := ⟨_, fun _ => rfl⟩
  have hsum : ∀ {β : Option I → ℕ} {l : List (Option I)}, (∀ o, l.count o = β o) →
      (l.map (nodeRoot C)).sum = w β := fun hl => funext fun i => by
    rw [Loop.sum_nodeRoot_apply, hl, hl]
  have hn : ∀ o, unop (invertBorel hqq' hqq (nodeE C q' e₀ o)) = nodeE C q e o := fun o => by
    cases o with
    | none => rfl
    | some i => exact Subtype.ext (congrArg unop (invertLoop_x hqq' 1 i 0))
  have hinv : ∀ l : List (Option I), unop (invertBorel hqq' hqq (l.map (nodeE C q' e₀)).prod) =
      (l.reverse.map (nodeE C q e)).prod := fun l => by
    rw [map_list_prod, unop_list_prod, List.map_map, List.map_map, ← List.map_reverse]
    exact congrArg List.prod (List.map_congr_left fun o _ => hn o)
  have hmem : ∀ β, Θ β ∈ degreePart C q e f β := fun β => by
    rw [hΘdef]
    suffices degreePart C q' e₀ f₀ β ≤ (degreePart C q e f β).comap
        (LinearMap.mulRight ℂ (g (-w β)) ∘ₗ invertTensor hqq hqq' τ) from this (hΘ'.2.2.1 β)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, l', hl, hl', rfl⟩
    obtain ⟨c, hc⟩ := exists_prod_nodeF_mul_nodeK hC hind hq hp l'
    have hval : invertTensor hqq hqq' τ ((l.map (nodeE C q' e₀)).prod ⊗ₜ
        (l'.map (nodeF C q' f₀)).prod) * g (-w β) =
          c • ((l.reverse.map (nodeE C q e)).prod ⊗ₜ (l'.map (nodeF C q f)).prod) := by
      rw [invertTensor_tmul, hinv, map_list_prod, List.map_map,
        show τ ∘ nodeF C q' f₀ = fun o => -(nodeF C q f o * (nodeK C q 1 o : QuantumLoop C q)) from
          funext hF, hc, hsum hl', hgdef, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        smul_mul_assoc, mul_assoc, ← Units.val_mul, ← kmono_add, add_neg_cancel, kmono_zero,
        Units.val_one, mul_one, tmul_smul]
    refine (congrArg (· ∈ degreePart C q e f β) hval).mpr (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, _, fun o => ?_, hl', rfl⟩))
    rw [List.count_reverse, hl]
  have hΘ : IsRaisingIntertwiner C q e f Θ := by
    refine ⟨hp, ?_, hmem, fun β o => ?_⟩
    · have hw : w 0 = 0 := funext fun i => by simp [w]
      rw [hΘdef, hΘ'.2.1, hw, neg_zero, hg0, mul_one, Algebra.TensorProduct.one_def,
        invertTensor_tmul]
      simp [Algebra.TensorProduct.one_def]
    · have hrel := congrArg (invertTensor hqq hqq' τ) (hΘ'.2.2.2 β o)
      rw [map_add, map_add, invertTensor_mul_tmul, invertTensor_mul_tmul, invertTensor_tmul_mul,
        invertTensor_tmul_mul, hE, hK, hK, hn, map_one, unop_one, ← Algebra.TensorProduct.one_def,
        one_mul, mul_one, neg_neg] at hrel
      have hk : ∀ s : ℤˣ, (nodeK C q s o : QuantumLoop C q) =
          kmono C q ((s : ℤ) • nodeRoot C o) := fun s => by
        rw [Loop.nodeK_eq_kBorel, Loop.coe_kBorel]
      have hlow : (if β o = 0 then 0 else Θ (β - Pi.single o 1)) =
          invertTensor hqq hqq' τ (if β o = 0 then 0 else Θ' (β - Pi.single o 1)) *
            g (-w β + nodeRoot C o) := by
        split_ifs with hb
        · rw [map_zero, zero_mul]
        · have hwo : -w (β - Pi.single o 1) = -w β + nodeRoot C o := funext fun i => by
            cases o with
            | none =>
              simp [w, nodeRoot, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hb)]
              ring
            | some j =>
              obtain rfl | hij := eq_or_ne i j
              · simp [w, nodeRoot, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hb)]
                ring
              · simp [w, nodeRoot, hij]
          rw [hΘdef, hwo]
      have hEg : ∀ μ, g μ * (1 ⊗ₜ (nodeE C q e o : QuantumLoop C q)) =
          ((q ^ C.form μ (C.toWeight (nodeRoot C o)) : ℂˣ) : ℂ) •
            ((1 ⊗ₜ (nodeE C q e o : QuantumLoop C q)) * g μ) := fun μ => by
        have h := congrArg Subtype.val (Loop.kBorel_mul_nodeE hp μ o)
        simp only [MulMemClass.coe_mul, SetLike.val_smul, Loop.coe_kBorel] at h
        rw [hgdef, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h,
          tmul_smul]
      have hTg : ∀ μ, g μ * invertTensor hqq hqq' τ (Θ' β) =
          ((q ^ (-C.form μ (C.toWeight (w β))) : ℂˣ) : ℂ) •
            (invertTensor hqq hqq' τ (Θ' β) * g μ) := fun μ => by
        have hΘg : g μ * Θ β =
            ((q ^ (-C.form μ (C.toWeight (w β))) : ℂˣ) : ℂ) • (Θ β * g μ) := by
          suffices degreePart C q e f β ≤ LinearMap.ker (LinearMap.mulLeft ℂ (g μ) -
              ((q ^ (-C.form μ (C.toWeight (w β))) : ℂˣ) : ℂ) • LinearMap.mulRight ℂ (g μ)) from
            sub_eq_zero.1 (this (hmem β))
          refine Submodule.span_le.2 ?_
          rintro _ ⟨l, l', hl, hl', rfl⟩
          refine sub_eq_zero.2 ?_
          change g μ * _ = ((q ^ (-C.form μ (C.toWeight (w β))) : ℂˣ) : ℂ) • (_ * g μ)
          rw [hgdef, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            kmono_mul_prod_nodeF hC hind hq hp, hsum hl', tmul_smul, one_mul, mul_one]
        have hT : invertTensor hqq hqq' τ (Θ' β) = Θ β * g (w β) := by
          rw [hΘdef, mul_assoc, hg, neg_add_cancel, hg0, mul_one]
        rw [hT, ← mul_assoc, hΘg, smul_mul_assoc, mul_assoc, mul_assoc, hg, hg, add_comm]
      rw [IntertwinesCoproduct, hlow, hΘdef]
      generalize invertTensor hqq hqq' τ (Θ' β) = T at hrel hTg ⊢
      generalize invertTensor hqq hqq' τ (if β o = 0 then 0 else Θ' (β - Pi.single o 1)) = U
        at hrel ⊢
      have hcomm : ∀ μ, nodeE C q e o ⊗ₜ[ℂ] (1 : QuantumLoop C q) * g μ =
          g μ * nodeE C q e o ⊗ₜ[ℂ] (1 : QuantumLoop C q) := fun μ => by simp [hgdef]
      have hnk : ∀ s : ℤˣ, nodeE C q e o ⊗ₜ[ℂ] (nodeK C q s o : QuantumLoop C q) =
          nodeE C q e o ⊗ₜ[ℂ] (1 : QuantumLoop C q) * g ((s : ℤ) • nodeRoot C o) := fun s => by
        simp [hgdef, hk]
      have h1 : (1 : borel C q) ⊗ₜ[ℂ] (-((nodeK C q (-1) o : QuantumLoop C q) *
          (nodeE C q e o : QuantumLoop C q))) = -(g (-nodeRoot C o) *
            (1 ⊗ₜ (nodeE C q e o : QuantumLoop C q))) := by
        simp [hgdef, hk, tmul_neg]
      have h2 : ∀ s : ℤˣ, (1 : borel C q) ⊗ₜ[ℂ] (nodeK C q s o : QuantumLoop C q) =
          g ((s : ℤ) • nodeRoot C o) := fun s => by rw [hgdef, hk]
      rw [h1, h2, h2] at hrel
      rw [hnk, hnk]
      simp only [Units.val_one, Units.val_neg, one_smul, neg_smul] at hrel ⊢
      generalize nodeE C q e o ⊗ₜ[ℂ] (1 : QuantumLoop C q) = ε at hrel hcomm ⊢
      generalize (1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e o : QuantumLoop C q) = E at hrel hEg ⊢
      rw [← hg]
      refine relation_of_twisted (by rw [hg, add_neg_cancel, hg0]) (by rw [hg, hg, add_comm])
        (hcomm _) (hcomm _) (hTg _) ?_ hrel
      rw [hEg, C.form_neg_left, C.form_toWeight_comm]
  have hw : w (imaginaryDegree C m) = 0 := funext fun i => by
    change ((m * (C.highestRoot i).toNat : ℕ) : ℤ) - m * C.highestRoot i = 0
    rw [Nat.cast_mul, Int.toNat_of_nonneg (C.highestRoot_nonneg i), sub_self]
  rw [quasiRMatrix_eq hC hind hq' hΘ', quasiRMatrix_eq hC hind hq hΘ, hΘdef, hw, neg_zero, hg0,
    mul_one]

end FurtherNotions.GradedDual
