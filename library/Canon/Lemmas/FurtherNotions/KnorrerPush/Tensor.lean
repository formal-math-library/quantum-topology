/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.KnorrerPush.Part
import Canon.MatrixFactorization.Equivariant.Tensor

/-!
# Products of factorizations of Koszul form

The values of a factorization of Koszul form are the product of a part without generators with an
exterior algebra.  The tensor product of two of them is one again: the generators are those of the
two factors, and the part without generators is the product of the two parts.

## Main results

* `FurtherNotions.KnorrerPush.IsKoszulPart.tensor`: the product of two such factorizations.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory FurtherNotions.OblomkovRozansky
open scoped TensorProduct

namespace FurtherNotions.KnorrerPush

/-! ### Operators on tensor products -/

section Operators

variable {V V' ι ι' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- Odd operators on the factors of a tensor product. -/
def oddOp (σ : Module.End ℂ V) (f : ι → Module.End ℂ V) (f' : ι' → Module.End ℂ V') :
    ι ⊕ ι' → Module.End ℂ (V ⊗[ℂ] V') :=
  Sum.elim (fun a => TensorProduct.map (f a) LinearMap.id) fun a => TensorProduct.map σ (f' a)

/-- Odd operators on the two factors of a tensor product anticommute, if those on the same factor
do so. -/
theorem oddOp_mul_oddOp {κ κ' : Type*} {σ : Module.End ℂ V} {f : ι → Module.End ℂ V}
    {f' : ι' → Module.End ℂ V'} {g : κ → Module.End ℂ V} {g' : κ' → Module.End ℂ V'}
    (hf : ∀ a v, σ (f a v) = -f a (σ v)) (hg : ∀ b v, σ (g b v) = -g b (σ v)) {a : ι ⊕ ι'}
    {b : κ ⊕ κ'} (h : ∀ x y, a = .inl x → b = .inl y → f x * g y = -(g y * f x))
    (h' : ∀ x y, a = .inr x → b = .inr y → f' x * g' y = -(g' y * f' x)) :
    oddOp σ f f' a * oddOp σ g g' b = -(oddOp σ g g' b * oddOp σ f f' a) := by
  refine TensorProduct.ext' fun v w => ?_
  rcases a with a | a <;> rcases b with b | b
  · show f a (g b v) ⊗ₜ[ℂ] w = -(g b (f a v) ⊗ₜ[ℂ] w)
    rw [← TensorProduct.neg_tmul]
    exact congrArg (· ⊗ₜ[ℂ] w) (LinearMap.congr_fun (h a b rfl rfl) v)
  · show f a (σ v) ⊗ₜ[ℂ] g' b w = -(σ (f a v) ⊗ₜ[ℂ] g' b w)
    rw [hf, TensorProduct.neg_tmul, neg_neg]
  · show σ (g b v) ⊗ₜ[ℂ] f' a w = -(g b (σ v) ⊗ₜ[ℂ] f' a w)
    rw [hg, TensorProduct.neg_tmul]
  · show σ (σ v) ⊗ₜ[ℂ] f' a (g' b w) = -(σ (σ v) ⊗ₜ[ℂ] g' b (f' a w))
    rw [← TensorProduct.tmul_neg]
    exact congrArg (σ (σ v) ⊗ₜ[ℂ] ·) (LinearMap.congr_fun (h' a b rfl rfl) w)

/-- Odd operators on a tensor product anticommute with the product of the signs. -/
theorem map_oddOp {σ : Module.End ℂ V} {σ' : Module.End ℂ V'} {f : ι → Module.End ℂ V}
    {f' : ι' → Module.End ℂ V'} (hf : ∀ a v, σ (f a v) = -f a (σ v))
    (hf' : ∀ a v, σ' (f' a v) = -f' a (σ' v)) (a : ι ⊕ ι') (t : V ⊗[ℂ] V') :
    TensorProduct.map σ σ' (oddOp σ f f' a t) = -oddOp σ f f' a (TensorProduct.map σ σ' t) := by
  refine LinearMap.congr_fun (f := TensorProduct.map σ σ' ∘ₗ oddOp σ f f' a)
    (g := -(oddOp σ f f' a ∘ₗ TensorProduct.map σ σ')) (TensorProduct.ext' fun v w => ?_) t
  rcases a with a | a
  · simp [oddOp, hf, TensorProduct.neg_tmul]
  · simp [oddOp, hf', TensorProduct.tmul_neg]

/-- If `q` and the `i a` together are injective, a vector is a linear function of its images. -/
theorem exists_comp_add_sum {W : Type*} [AddCommGroup W] [Module ℂ W] [Fintype ι]
    {i : ι → Module.End ℂ V} {q : V →ₗ[ℂ] W} (h : ∀ v, (∀ a, i a v = 0) → q v = 0 → v = 0) :
    ∃ (r : W →ₗ[ℂ] V) (L : ι → Module.End ℂ V), r ∘ₗ q + ∑ a, L a ∘ₗ i a = LinearMap.id := by
  classical
  obtain ⟨g, hg⟩ := (q.prod (LinearMap.pi i)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hv =>
      h v (fun a => congrFun (congrArg Prod.snd hv) a) (congrArg Prod.fst hv))
  refine ⟨g ∘ₗ LinearMap.inl ℂ W (ι → V),
    fun a => g ∘ₗ LinearMap.inr ℂ W (ι → V) ∘ₗ LinearMap.single ℂ (fun _ => V) a, ?_⟩
  ext v
  have h₁ : ∑ a, (0, Pi.single a (i a v)) = ((0 : W), fun a => i a v) := by
    rw [← Finset.univ_sum_single fun a => i a v]
    exact (map_sum (LinearMap.inr ℂ W (ι → V)) _ _).symm
  have h₂ : g (q v, fun a => i a v) = v := LinearMap.congr_fun hg v
  simpa [← map_sum, h₁, ← map_add] using h₂

/-- Contractions on the two factors of a tensor product are injective together with the product of
the projections, if this holds on the factors. -/
theorem eq_zero_of_oddOp {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] [Fintype ι] [Fintype ι'] {σ : Module.End ℂ V} (hσ : ∀ v, σ (σ v) = v)
    {i : ι → Module.End ℂ V} {i' : ι' → Module.End ℂ V'} {q : V →ₗ[ℂ] W} {q' : V' →ₗ[ℂ] W'}
    (h : ∀ v, (∀ a, i a v = 0) → q v = 0 → v = 0)
    (h' : ∀ v, (∀ a, i' a v = 0) → q' v = 0 → v = 0) {t : V ⊗[ℂ] V'}
    (ht : ∀ a, oddOp σ i i' a t = 0) (hq : TensorProduct.map q q' t = 0) : t = 0 := by
  obtain ⟨r, L, e⟩ := exists_comp_add_sum h
  obtain ⟨r', L', e'⟩ := exists_comp_add_sum h'
  have h₁ (a) : (i a).rTensor V' t = 0 := ht (.inl a)
  have h₂ (a) : (i' a).lTensor V t = 0 := by
    have h₃ : σ.rTensor V' ∘ₗ TensorProduct.map σ (i' a) = (i' a).lTensor V :=
      TensorProduct.ext' fun v w => congrArg (· ⊗ₜ[ℂ] i' a w) (hσ v)
    rw [← h₃]
    exact (congrArg (σ.rTensor V') (ht (.inr a))).trans (map_zero _)
  have h₃ := LinearMap.congr_fun (congrArg (LinearMap.rTensorHom V') e) t
  have h₄ := LinearMap.congr_fun (congrArg (LinearMap.lTensorHom V) e') t
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.coe_rTensorHom,
    LinearMap.coe_lTensorHom, LinearMap.rTensor_comp_apply, LinearMap.lTensor_comp_apply, h₁, h₂,
    map_zero, Finset.sum_const_zero, add_zero, LinearMap.rTensor_id_apply,
    LinearMap.lTensor_id_apply] at h₃ h₄
  have h₅ : r.rTensor V' ∘ₗ q.rTensor V' ∘ₗ r'.lTensor V ∘ₗ q'.lTensor V =
      TensorProduct.map r r' ∘ₗ TensorProduct.map q q' := TensorProduct.ext' fun _ _ => rfl
  calc
    t = r.rTensor V' (q.rTensor V' (r'.lTensor V (q'.lTensor V t))) := by rw [h₄, h₃]
    _ = TensorProduct.map r r' (TensorProduct.map q q' t) := LinearMap.congr_fun h₅ t
    _ = 0 := by rw [hq, map_zero]

end Operators

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The product of two factorizations of Koszul form. -/
theorem IsKoszulPart.tensor {F F' : S.Point → ℂ} {P : MixedFactorization S F}
    {P' : MixedFactorization S F'} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] {c : ι → S.Point → ℂ} {c' : ι' → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {χ' : ι' → StrongGroup G n ℓ → ℂˣ} {e i : ι → Module.End ℂ P.carrier}
    {e' i' : ι' → Module.End ℂ P'.carrier} {q : P.carrier →ₗ[ℂ] W} {j : W →ₗ[ℂ] P.carrier}
    {q' : P'.carrier →ₗ[ℂ] W'} {j' : W' →ₗ[ℂ] P'.carrier} (h : IsKoszulPart P ρ σ c χ e i q j)
    (h' : IsKoszulPart P' ρ' σ' c' χ' e' i' q' j') :
    IsKoszulPart (EquivariantFactorization.tensorObj P P') (ρ.tprod ρ') (TensorProduct.map σ σ')
      (Sum.elim c c') (Sum.elim χ χ')
      (Sum.elim (fun a => TensorProduct.map (e a) LinearMap.id)
        fun a => TensorProduct.map P.sign (e' a))
      (Sum.elim (fun a => TensorProduct.map (i a) LinearMap.id)
        fun a => TensorProduct.map P.sign (i' a))
      (TensorProduct.map q q') (TensorProduct.map j j') where
  ext_ext a b := oddOp_mul_oddOp h.sign_ext h.sign_ext (fun _ _ _ _ => h.ext_ext _ _)
    fun _ _ _ _ => h'.ext_ext _ _
  int_int a b := oddOp_mul_oddOp h.sign_int h.sign_int (fun _ _ _ _ => h.int_int _ _)
    fun _ _ _ _ => h'.int_int _ _
  int_ext_self a := by
    refine TensorProduct.ext' fun v w => ?_
    rcases a with a | a
    · show i a (e a v) ⊗ₜ[ℂ] w + e a (i a v) ⊗ₜ[ℂ] w = v ⊗ₜ[ℂ] w
      rw [← TensorProduct.add_tmul]
      exact congrArg (· ⊗ₜ[ℂ] w) (LinearMap.congr_fun (h.int_ext_self a) v)
    · show P.sign (P.sign v) ⊗ₜ[ℂ] i' a (e' a w) + P.sign (P.sign v) ⊗ₜ[ℂ] e' a (i' a w) =
        v ⊗ₜ[ℂ] w
      rw [← TensorProduct.tmul_add, P.sign_sign]
      exact congrArg (v ⊗ₜ[ℂ] ·) (LinearMap.congr_fun (h'.int_ext_self a) w)
  int_ext a b hab := oddOp_mul_oddOp h.sign_int h.sign_ext
    (fun x y hx hy => h.int_ext x y fun e => hab (by rw [hx, hy, e]))
    fun x y hx hy => h'.int_ext x y fun e => hab (by rw [hx, hy, e])
  ext_diff z a := by
    let d : Module.End ℂ P.carrier := P.diff ∅ z - ∑ b, c b z • i b
    let d' : Module.End ℂ P'.carrier := P'.diff ∅ z - ∑ b, c' b z • i' b
    let D := oddOp P.sign (fun _ : Unit => d) fun _ : Unit => d'
    have hd (v) : P.sign (d v) = -d (P.sign v) := by
      have h₀ := P.homogeneous.parity ∅ z v
      simp only [d, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sub,
        map_sum, map_smul, h.sign_int, h₀]
      simp [sub_eq_add_neg, add_comm]
    have h₁ (x) : oddOp P.sign e e' a * D x = -(D x * oddOp P.sign e e' a) :=
      oddOp_mul_oddOp h.sign_ext (fun _ => hd)
        (fun a _ _ _ => LinearMap.ext fun v => by simpa [d] using h.ext_diff z a v)
        fun a _ _ _ => LinearMap.ext fun v => by simpa [d'] using h'.ext_diff z a v
    have h₂ : EquivariantFactorization.tensorDiff P P' ∅ z -
        ∑ b, Sum.elim c c' b z • oddOp P.sign i i' b = D (.inl ()) + D (.inr ()) := by
      refine TensorProduct.ext' fun v w => ?_
      simp only [D, d, d', oddOp, EquivariantFactorization.tensorDiff, leftField, rightField,
        Pi.add_apply, Finset.card_empty, Nat.cast_zero, add_zero, Int.natAbs_one, pow_one,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.rTensor_tmul, LinearMap.id_apply,
        TensorProduct.map_tmul, TensorProduct.smul_tmul', TensorProduct.sub_tmul,
        TensorProduct.sum_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sum,
        TensorProduct.tmul_smul]
      abel
    have h₃ : oddOp P.sign e e' a * (D (.inl ()) + D (.inr ())) =
        -((D (.inl ()) + D (.inr ())) * oddOp P.sign e e' a) := by
      rw [mul_add, add_mul, h₁, h₁, neg_add]
    rw [← h₂, LinearMap.ext_iff] at h₃
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply] at h₃
    exact h₃
  sign_ext a t := map_oddOp h.sign_ext h'.sign_ext a t
  sign_int a t := map_oddOp h.sign_int h'.sign_int a t
  rep_ext a s t := by
    refine LinearMap.congr_fun
      (f := (s.2.2.2 : ℂ) • oddOp P.sign e e' a ∘ₗ P.rep.tprod P'.rep (strongIncl G n ℓ s))
      (g := (Sum.elim χ χ' a s : ℂ) •
        P.rep.tprod P'.rep (strongIncl G n ℓ s) ∘ₗ oddOp P.sign e e' a)
      (TensorProduct.ext' fun v w => ?_) t
    rcases a with a | a
    · show (s.2.2.2 : ℂ) • (e a (P.rep _ v) ⊗ₜ[ℂ] P'.rep _ w) =
        (χ a s : ℂ) • (P.rep _ (e a v) ⊗ₜ[ℂ] P'.rep _ w)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', h.rep_ext]
    · show (s.2.2.2 : ℂ) • (P.sign (P.rep _ v) ⊗ₜ[ℂ] e' a (P'.rep _ w)) =
        (χ' a s : ℂ) • (P.rep _ (P.sign v) ⊗ₜ[ℂ] P'.rep _ (e' a w))
      rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, h'.rep_ext, P.sign_rep]
  int_ext_rep a s t := by
    refine LinearMap.congr_fun (f := oddOp P.sign i i' a ∘ₗ oddOp P.sign e e' a ∘ₗ
        P.rep.tprod P'.rep (strongIncl G n ℓ s))
      (g := P.rep.tprod P'.rep (strongIncl G n ℓ s) ∘ₗ oddOp P.sign i i' a ∘ₗ
        oddOp P.sign e e' a) (TensorProduct.ext' fun v w => ?_) t
    rcases a with a | a
    · exact congrArg (· ⊗ₜ[ℂ] P'.rep (strongIncl G n ℓ s) w) (h.int_ext_rep a s v)
    · show P.sign (P.sign (P.rep _ v)) ⊗ₜ[ℂ] i' a (e' a (P'.rep _ w)) =
        P.rep _ (P.sign (P.sign v)) ⊗ₜ[ℂ] P'.rep _ (i' a (e' a w))
      rw [P.sign_sign, P.sign_sign, h'.int_ext_rep]
  project_ext a t := by
    refine LinearMap.congr_fun (f := TensorProduct.map q q' ∘ₗ oddOp P.sign e e' a) (g := 0)
      (TensorProduct.ext' fun v w => ?_) t
    rcases a with a | a
    · simp [oddOp, h.project_ext]
    · simp [oddOp, h'.project_ext]
  eq_zero t := eq_zero_of_oddOp P.sign_sign h.eq_zero h'.eq_zero
  project_incl := LinearMap.congr_fun (f := TensorProduct.map q q' ∘ₗ TensorProduct.map j j')
    (g := LinearMap.id) (TensorProduct.ext' fun v w =>
      congrArg₂ (· ⊗ₜ[ℂ] ·) (h.project_incl v) (h'.project_incl w))
  sign_incl := LinearMap.congr_fun (f := TensorProduct.map P.sign P'.sign ∘ₗ TensorProduct.map j j')
    (g := TensorProduct.map j j' ∘ₗ TensorProduct.map σ σ') (TensorProduct.ext' fun v w =>
      congrArg₂ (· ⊗ₜ[ℂ] ·) (h.sign_incl v) (h'.sign_incl w))
  rep_incl s := LinearMap.congr_fun
    (f := P.rep.tprod P'.rep (strongIncl G n ℓ s) ∘ₗ TensorProduct.map j j')
    (g := TensorProduct.map j j' ∘ₗ ρ.tprod ρ' (strongIncl G n ℓ s)) (TensorProduct.ext' fun v w =>
      congrArg₂ (· ⊗ₜ[ℂ] ·) (h.rep_incl s v) (h'.rep_incl s w))

end FurtherNotions.KnorrerPush

end
