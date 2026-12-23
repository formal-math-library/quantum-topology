/-
Transport of topological bialgebra structures and universal R-matrices along an isomorphism.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.Bialgebra

/-!
# Transport of a topological coproduct along an isomorphism

Let `ψ : A → B` be an isomorphism of algebras over `k⟦X⟧`, `Δ : A → A ⊗̂ A` a coproduct and
`ε : A → k⟦X⟧` a counit.  The transported coproduct of `B` is `(ψ ⊗̂ ψ) ∘ Δ ∘ ψ⁻¹`, the only
algebra map `Δ'` with `(ψ ⊗̂ ψ) ∘ Δ = Δ' ∘ ψ`, and the transported counit is `ε ∘ ψ⁻¹`.

## Main definitions and results

* `Hadic.transportComul k ψ Δ`: the transported coproduct, with `Hadic.transportComul_apply`
  and `Hadic.eq_transportComul`.
* `Hadic.IsCoassociative.transport`, `Hadic.IsBialgebra.transport`,
  `Hadic.IsUniversalRMatrix.transport`: the transported coproduct is coassociative when `Δ` is,
  it satisfies the bialgebra axioms with `ε ∘ ψ⁻¹` when `Δ` and `ε` do, and `(ψ ⊗̂ ψ)(R)` is a
  universal R-matrix for it when `R` is one for `Δ`.
* `Hadic.IsBialgebra.of_algEquiv`, `Hadic.IsUniversalRMatrix.of_algEquiv`: the same for any
  coproduct, counit and element of `B ⊗̂ B` that correspond to those of `A` under `ψ`.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B]

section Naturality

variable {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- The completed tensor product of two maps carries `a ⊗̂ 1` to `f a ⊗̂ 1`. -/
theorem completedTensorMap_comp_inl (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B') :
    (completedTensorMap k f g).comp (inl k A B) = (inl k A' B').comp f :=
  AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inl_apply, inl_apply, completedTensorMap_tmul,
      map_one]

/-- The completed tensor product of two maps carries `1 ⊗̂ b` to `1 ⊗̂ g b`. -/
theorem completedTensorMap_comp_inr (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B') :
    (completedTensorMap k f g).comp (inr k A B) = (inr k A' B').comp g :=
  AlgHom.ext fun b => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inr_apply, inr_apply, completedTensorMap_tmul,
      map_one]

/-- The flip of the completed tensor product is natural. -/
theorem completedTensorComm_comp_completedTensorMap (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B') :
    (completedTensorComm k A' B').comp (completedTensorMap k f g) =
      (completedTensorMap k g f).comp (completedTensorComm k A B) := by
  refine completedTensor_algHom_ext k (fun a => ?_) fun b => ?_
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, inl_apply, completedTensorMap_tmul,
      completedTensorComm_tmul, completedTensorComm_tmul, completedTensorMap_tmul]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, inr_apply, completedTensorMap_tmul,
      completedTensorComm_tmul, completedTensorComm_tmul, completedTensorMap_tmul]

/-- Two factorisations of the same pair of maps give the same iterated completed tensor
product of maps. -/
theorem completedTensorMap_completedTensorMap_eq {A₁ A₂ A₂' A₃ B₁ B₂ B₂' B₃ : Type*}
    [Ring A₁] [Algebra k⟦X⟧ A₁] [Ring A₂] [Algebra k⟦X⟧ A₂] [Ring A₂'] [Algebra k⟦X⟧ A₂']
    [Ring A₃] [Algebra k⟦X⟧ A₃] [Ring B₁] [Algebra k⟦X⟧ B₁] [Ring B₂] [Algebra k⟦X⟧ B₂]
    [Ring B₂'] [Algebra k⟦X⟧ B₂'] [Ring B₃] [Algebra k⟦X⟧ B₃]
    {f₁ : A₁ →ₐ[k⟦X⟧] A₂} {f₂ : A₂ →ₐ[k⟦X⟧] A₃} {f₁' : A₁ →ₐ[k⟦X⟧] A₂'} {f₂' : A₂' →ₐ[k⟦X⟧] A₃}
    {g₁ : B₁ →ₐ[k⟦X⟧] B₂} {g₂ : B₂ →ₐ[k⟦X⟧] B₃} {g₁' : B₁ →ₐ[k⟦X⟧] B₂'} {g₂' : B₂' →ₐ[k⟦X⟧] B₃}
    (hf : f₂.comp f₁ = f₂'.comp f₁') (hg : g₂.comp g₁ = g₂'.comp g₁')
    (z : completedTensor k A₁ B₁) :
    completedTensorMap k f₂ g₂ (completedTensorMap k f₁ g₁ z) =
      completedTensorMap k f₂' g₂' (completedTensorMap k f₁' g₁' z) :=
  AlgHom.congr_fun ((completedTensorMap_comp k f₂ f₁ g₂ g₁).symm.trans
    ((congrArg₂ (completedTensorMap k) hf hg).trans (completedTensorMap_comp k f₂' f₁' g₂' g₁'))) z

end Naturality

/-- The associativity map of the completed tensor product is natural, on `(a ⊗̂ b) ⊗̂ c`. -/
private theorem completedTensorAssoc_completedTensorMap_tmul (f : A →ₐ[k⟦X⟧] B) (a b c : A) :
    completedTensorAssoc k B
        (completedTensorMap k (completedTensorMap k f f) f (tmul k (tmul k a b) c)) =
      completedTensorMap k f (completedTensorMap k f f)
        (completedTensorAssoc k A (tmul k (tmul k a b) c)) :=
  (completedTensorAssoc_tmul k B (f a) (f b) (f c)).trans
    (congrArg (completedTensorMap k f (completedTensorMap k f f))
      (completedTensorAssoc_tmul k A a b c)).symm

/-- The associativity map of the completed tensor product is natural. -/
private theorem completedTensorAssoc_comp_completedTensorMap (f : A →ₐ[k⟦X⟧] B) :
    (completedTensorAssoc k B).comp (completedTensorMap k (completedTensorMap k f f) f) =
      (completedTensorMap k f (completedTensorMap k f f)).comp (completedTensorAssoc k A) := by
  refine completedTensor_algHom_ext k (A := completedTensor k A A) (B := A)
    (D := completedTensor k B (completedTensor k B B)) (fun x => ?_) fun c => ?_
  · have e : ((completedTensorAssoc k B).comp
        (completedTensorMap k (completedTensorMap k f f) f)).comp
          (inl k (completedTensor k A A) A) =
        ((completedTensorMap k f (completedTensorMap k f f)).comp
          (completedTensorAssoc k A)).comp (inl k (completedTensor k A A) A) := by
      refine completedTensor_algHom_ext k (A := A) (B := A)
        (D := completedTensor k B (completedTensor k B B)) (fun a => ?_) fun b => ?_
      · exact completedTensorAssoc_completedTensorMap_tmul k f a 1 1
      · exact completedTensorAssoc_completedTensorMap_tmul k f 1 b 1
    exact AlgHom.congr_fun e x
  · exact (congrArg (fun z : completedTensor k A A => completedTensorAssoc k B
        (completedTensorMap k (completedTensorMap k f f) f (tmul k z c)))
          (tmul_one_one k (A := A) (B := A)).symm).trans
      ((completedTensorAssoc_completedTensorMap_tmul k f 1 1 c).trans
        (congrArg (fun z : completedTensor k A A => completedTensorMap k f
          (completedTensorMap k f f) (completedTensorAssoc k A (tmul k z c)))
            (tmul_one_one k (A := A) (B := A))))

/-- The coproduct `(ψ ⊗̂ ψ) ∘ Δ ∘ ψ⁻¹` of `B` transported from a coproduct `Δ` of `A` along an
isomorphism `ψ : A → B` of algebras over `k⟦X⟧`. -/
noncomputable def transportComul (ψ : A ≃ₐ[k⟦X⟧] B) (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) :
    B →ₐ[k⟦X⟧] completedTensor k B B :=
  (completedTensorMap k ψ.toAlgHom ψ.toAlgHom).comp (Δ.comp ψ.symm.toAlgHom)

/-- The transported coproduct at `ψ x` is `(ψ ⊗̂ ψ)(Δ x)`. -/
theorem transportComul_apply (ψ : A ≃ₐ[k⟦X⟧] B) (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (x : A) :
    transportComul k ψ Δ (ψ x) = completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ x) :=
  congrArg (fun a : A => completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ a)) (ψ.symm_apply_apply x)

/-- The transported coproduct after the isomorphism is the coproduct followed by `ψ ⊗̂ ψ`. -/
theorem transportComul_comp (ψ : A ≃ₐ[k⟦X⟧] B) (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) :
    (transportComul k ψ Δ).comp ψ.toAlgHom = (completedTensorMap k ψ.toAlgHom ψ.toAlgHom).comp Δ :=
  AlgHom.ext fun x => transportComul_apply k ψ Δ x

/-- `(Δ' ⊗̂ id) ∘ (ψ ⊗̂ ψ) = ((ψ ⊗̂ ψ) ⊗̂ ψ) ∘ (Δ ⊗̂ id)` for the transported coproduct `Δ'`. -/
private theorem completedTensorMap_transportComul_id (ψ : A ≃ₐ[k⟦X⟧] B)
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (z : completedTensor k A A) :
    completedTensorMap k (transportComul k ψ Δ) (AlgHom.id k⟦X⟧ B)
        (completedTensorMap k ψ.toAlgHom ψ.toAlgHom z) =
      completedTensorMap k (completedTensorMap k ψ.toAlgHom ψ.toAlgHom) ψ.toAlgHom
        (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) z) :=
  completedTensorMap_completedTensorMap_eq k (transportComul_comp k ψ Δ)
    ((AlgHom.id_comp ψ.toAlgHom).trans (AlgHom.comp_id ψ.toAlgHom).symm) z

/-- `(id ⊗̂ Δ') ∘ (ψ ⊗̂ ψ) = (ψ ⊗̂ (ψ ⊗̂ ψ)) ∘ (id ⊗̂ Δ)` for the transported coproduct `Δ'`. -/
private theorem completedTensorMap_id_transportComul (ψ : A ≃ₐ[k⟦X⟧] B)
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (z : completedTensor k A A) :
    completedTensorMap k (AlgHom.id k⟦X⟧ B) (transportComul k ψ Δ)
        (completedTensorMap k ψ.toAlgHom ψ.toAlgHom z) =
      completedTensorMap k ψ.toAlgHom (completedTensorMap k ψ.toAlgHom ψ.toAlgHom)
        (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ z) :=
  completedTensorMap_completedTensorMap_eq k
    ((AlgHom.id_comp ψ.toAlgHom).trans (AlgHom.comp_id ψ.toAlgHom).symm)
    (transportComul_comp k ψ Δ) z

/-- Coassociativity of the transported coproduct at the point `ψ x`. -/
private theorem IsCoassociative.transport_apply (ψ : A ≃ₐ[k⟦X⟧] B)
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} (h : IsCoassociative k A Δ) (x : A) :
    completedTensorAssoc k B (completedTensorMap k (transportComul k ψ Δ) (AlgHom.id k⟦X⟧ B)
        (transportComul k ψ Δ (ψ x))) =
      completedTensorMap k (AlgHom.id k⟦X⟧ B) (transportComul k ψ Δ)
        (transportComul k ψ Δ (ψ x)) :=
  (congrArg (fun z => completedTensorAssoc k B
      (completedTensorMap k (transportComul k ψ Δ) (AlgHom.id k⟦X⟧ B) z))
      (transportComul_apply k ψ Δ x)).trans <|
    (congrArg (completedTensorAssoc k B)
      (completedTensorMap_transportComul_id k ψ Δ (Δ x))).trans <|
    (AlgHom.congr_fun (completedTensorAssoc_comp_completedTensorMap k ψ.toAlgHom) _).trans <|
    (congrArg (completedTensorMap k ψ.toAlgHom (completedTensorMap k ψ.toAlgHom ψ.toAlgHom))
      (h.apply k x)).trans <|
    (completedTensorMap_id_transportComul k ψ Δ (Δ x)).symm.trans
      (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ B) (transportComul k ψ Δ))
        (transportComul_apply k ψ Δ x).symm)

/-- The transport of a coassociative coproduct is coassociative. -/
theorem IsCoassociative.transport (ψ : A ≃ₐ[k⟦X⟧] B) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    (h : IsCoassociative k A Δ) : IsCoassociative k B (transportComul k ψ Δ) :=
  (AlgHom.cancel_right (f := ψ.toAlgHom) ψ.surjective).1
    (AlgHom.ext fun x => h.transport_apply k ψ x)

/-- The transported R-matrix intertwines the transported coproduct and its opposite, at the
point `ψ x`. -/
theorem IsUniversalRMatrix.transport_mul_comul (ψ : A ≃ₐ[k⟦X⟧] B)
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {R : completedTensor k A A}
    (h : IsUniversalRMatrix k Δ R) (x : A) :
    completedTensorMap k ψ.toAlgHom ψ.toAlgHom R * transportComul k ψ Δ (ψ x) =
      completedTensorComm k B B (transportComul k ψ Δ (ψ x)) *
        completedTensorMap k ψ.toAlgHom ψ.toAlgHom R := by
  rw [transportComul_apply, ← map_mul, h.mul_comul, map_mul]
  exact congrArg (· * completedTensorMap k ψ.toAlgHom ψ.toAlgHom R)
    (AlgHom.congr_fun (completedTensorComm_comp_completedTensorMap k ψ.toAlgHom ψ.toAlgHom)
      (Δ x)).symm

/-- The transport of a universal R-matrix is a universal R-matrix for the transported
coproduct. -/
theorem IsUniversalRMatrix.transport (ψ : A ≃ₐ[k⟦X⟧] B)
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {R : completedTensor k A A}
    (h : IsUniversalRMatrix k Δ R) :
    IsUniversalRMatrix k (transportComul k ψ Δ)
      (completedTensorMap k ψ.toAlgHom ψ.toAlgHom R) := by
  have e : ψ.toAlgHom.comp (AlgHom.id k⟦X⟧ A) = (AlgHom.id k⟦X⟧ B).comp ψ.toAlgHom :=
    (AlgHom.comp_id ψ.toAlgHom).trans (AlgHom.id_comp ψ.toAlgHom).symm
  refine ⟨h.isUnit.map _, ψ.surjective.forall.2 fun x => h.transport_mul_comul k ψ x, ?_, ?_⟩
  · exact (completedTensorMap_transportComul_id k ψ Δ R).trans <|
      (congrArg (completedTensorMap k (completedTensorMap k ψ.toAlgHom ψ.toAlgHom) ψ.toAlgHom)
        h.comul_fst).trans <|
      (map_mul (completedTensorMap k (completedTensorMap k ψ.toAlgHom ψ.toAlgHom) ψ.toAlgHom)
        _ _).trans <|
      congrArg₂ (· * ·)
        (completedTensorMap_completedTensorMap_eq k
          (completedTensorMap_comp_inl k ψ.toAlgHom ψ.toAlgHom) e R)
        (completedTensorMap_completedTensorMap_eq k
          (completedTensorMap_comp_inr k ψ.toAlgHom ψ.toAlgHom) e R)
  · exact (completedTensorMap_id_transportComul k ψ Δ R).trans <|
      (congrArg (completedTensorMap k ψ.toAlgHom (completedTensorMap k ψ.toAlgHom ψ.toAlgHom))
        h.comul_snd).trans <|
      (map_mul (completedTensorMap k ψ.toAlgHom (completedTensorMap k ψ.toAlgHom ψ.toAlgHom))
        _ _).trans <|
      congrArg₂ (· * ·)
        (completedTensorMap_completedTensorMap_eq k e
          (completedTensorMap_comp_inr k ψ.toAlgHom ψ.toAlgHom) R)
        (completedTensorMap_completedTensorMap_eq k e
          (completedTensorMap_comp_inl k ψ.toAlgHom ψ.toAlgHom) R)

/-- A coproduct of `B` that corresponds to `Δ` under `ψ` is the transported coproduct. -/
theorem eq_transportComul (ψ : A ≃ₐ[k⟦X⟧] B) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B}
    (hΔ : ∀ x, completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ x) = Δ' (ψ x)) :
    Δ' = transportComul k ψ Δ :=
  AlgHom.ext (ψ.surjective.forall.2 fun x =>
    (hΔ x).symm.trans (transportComul_apply k ψ Δ x).symm)

/-- A counit of `B` that corresponds to `ε` under `ψ` is `ε ∘ ψ⁻¹`. -/
theorem counit_eq_comp_symm (ψ : A ≃ₐ[k⟦X⟧] B) {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧}
    (hε : ∀ x, ε' (ψ x) = ε x) : ε' = ε.comp ψ.symm.toAlgHom :=
  AlgHom.ext (ψ.surjective.forall.2 fun x =>
    (hε x).trans (congrArg ε (ψ.symm_apply_apply x)).symm)

/-- The transport of a coproduct and a counit that satisfy the bialgebra axioms satisfies the
bialgebra axioms. -/
theorem IsBialgebra.transport (ψ : A ≃ₐ[k⟦X⟧] B) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (h : IsBialgebra k Δ ε) :
    IsBialgebra k (transportComul k ψ Δ) (ε.comp ψ.symm.toAlgHom) := by
  have hε : (ε.comp ψ.symm.toAlgHom).comp ψ.toAlgHom = (AlgHom.id k⟦X⟧ k⟦X⟧).comp ε :=
    AlgHom.ext fun x => congrArg ε (ψ.symm_apply_apply x)
  have e : (AlgHom.id k⟦X⟧ B).comp ψ.toAlgHom = ψ.toAlgHom.comp (AlgHom.id k⟦X⟧ A) :=
    (AlgHom.id_comp ψ.toAlgHom).trans (AlgHom.comp_id ψ.toAlgHom).symm
  refine ⟨h.coassoc.transport k ψ, ψ.surjective.forall.2 fun x => ?_,
    ψ.surjective.forall.2 fun x => ?_⟩
  · exact (congrArg (completedTensorMap k (ε.comp ψ.symm.toAlgHom) (AlgHom.id k⟦X⟧ B))
        (transportComul_apply k ψ Δ x)).trans <|
      (completedTensorMap_completedTensorMap_eq k hε e (Δ x)).trans <|
      (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ k⟦X⟧) ψ.toAlgHom)
        (h.counit_comul x)).trans <|
      (completedTensorMap_tmul k _ _ 1 x).trans (congrArg (fun a => tmul k a (ψ x)) (map_one _))
  · exact (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ B) (ε.comp ψ.symm.toAlgHom))
        (transportComul_apply k ψ Δ x)).trans <|
      (completedTensorMap_completedTensorMap_eq k e hε (Δ x)).trans <|
      (congrArg (completedTensorMap k ψ.toAlgHom (AlgHom.id k⟦X⟧ k⟦X⟧))
        (h.comul_counit x)).trans <|
      (completedTensorMap_tmul k _ _ x 1).trans (congrArg (tmul k (ψ x)) (map_one _))

variable {k}

/-- **Transport of the bialgebra axioms along an isomorphism.**  If `ψ : A → B` is an
isomorphism of algebras over `k⟦X⟧` and the coproducts and counits of `A` and `B` correspond
under `ψ`, that is `(ψ ⊗̂ ψ)(Δ x) = Δ' (ψ x)` and `ε' (ψ x) = ε x`, then `Δ'` and `ε'` satisfy
the bialgebra axioms when `Δ` and `ε` do. -/
theorem IsBialgebra.of_algEquiv (ψ : A ≃ₐ[k⟦X⟧] B) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧}
    (hΔ : ∀ x, completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ x) = Δ' (ψ x))
    (hε : ∀ x, ε' (ψ x) = ε x) (h : IsBialgebra k Δ ε) : IsBialgebra k Δ' ε' := by
  obtain rfl := eq_transportComul k ψ hΔ
  obtain rfl := counit_eq_comp_symm k ψ hε
  exact h.transport k ψ

/-- **Transport of a universal R-matrix along an isomorphism.**  If `ψ : A → B` is an
isomorphism of algebras over `k⟦X⟧`, the coproducts of `A` and `B` correspond under `ψ`, that
is `(ψ ⊗̂ ψ)(Δ x) = Δ' (ψ x)`, and `R' = (ψ ⊗̂ ψ)(R)`, then `R'` is a universal R-matrix for
`Δ'` when `R` is one for `Δ`. -/
theorem IsUniversalRMatrix.of_algEquiv (ψ : A ≃ₐ[k⟦X⟧] B)
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B}
    {R : completedTensor k A A} {R' : completedTensor k B B}
    (hΔ : ∀ x, completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ x) = Δ' (ψ x))
    (hR : completedTensorMap k ψ.toAlgHom ψ.toAlgHom R = R') (h : IsUniversalRMatrix k Δ R) :
    IsUniversalRMatrix k Δ' R' := by
  obtain rfl := eq_transportComul k ψ hΔ
  subst hR
  exact h.transport k ψ

end Hadic
