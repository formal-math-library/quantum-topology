/-
Antipodes of topological Hopf algebras over a power series ring: transport along an isomorphism.
-/
import Canon.Hadic.Antipode
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.Transport
import Canon.Lemmas.QuantumGroup.UhHopf

/-!
# Transport of antipodes

Let `A` and `B` be algebras over `k⟦X⟧` that are separated and complete, each with a coproduct
into its completed tensor square and a counit.  This file proves that an isomorphism of algebras
`ψ : A → B` that carries the coproduct and the counit of `A` to those of `B` carries an antipode
of `A` to an antipode of `B` (`Hadic.IsAntipode.of_algEquiv`), and records the first example: the
antipode of the Drinfeld–Jimbo algebra `U_h(𝔤)` (`QuantumGroup.UhB.isAntipode_antipode`).  The
two halves of the antipode axiom are `Hadic.IsAntipode.mul_antipode_comul` and
`Hadic.IsAntipode.mul_comul_antipode`.
-/

open PowerSeries

namespace Hadic

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- The value of `mulMap k f g` on `a ⊗̂ b` is `f(a) g(b)`. -/
theorem mulMap_tmul (f g : A →ₗ[k⟦X⟧] A) (a b : A) :
    mulMap k f g (tmul k a b) = f a * g b := by
  rw [mulMap, tmul, completionLinearLift_toCompletion]
  rfl

/-- For an algebra map `ψ : A → B` and linear maps `f`, `g` of `A`, `f'`, `g'` of `B` with
`f' ∘ ψ = ψ ∘ f` and `g' ∘ ψ = ψ ∘ g`, the map `a ⊗̂ b ↦ f'(a) g'(b)` after `ψ ⊗̂ ψ` is `ψ` after
the map `a ⊗̂ b ↦ f(a) g(b)`. -/
theorem mulMap_completedTensorMap (ψ : A →ₐ[k⟦X⟧] B) {f g : A →ₗ[k⟦X⟧] A}
    {f' g' : B →ₗ[k⟦X⟧] B} (hf : ∀ a, f' (ψ a) = ψ (f a)) (hg : ∀ a, g' (ψ a) = ψ (g a))
    (w : completedTensor k A A) :
    mulMap k f' g' (completedTensorMap k ψ ψ w) = ψ (mulMap k f g w) := by
  have h : mulMap k f' g' ∘ₗ (completedTensorMap k ψ ψ).toLinearMap =
      ψ.toLinearMap ∘ₗ mulMap k f g :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, completedTensorMap_tmul, mulMap_tmul,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, mulMap_tmul, map_mul, hf, hg]
  exact LinearMap.congr_fun h w

/-- The left counit law in Sweedler's notation: in a topological bialgebra that is separated and
complete, `∑ ε(x₁) x₂ = x`. -/
theorem IsBialgebra.mulMap_counit_comul {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (h : IsBialgebra k Δ ε) (x : A) :
    mulMap k (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) LinearMap.id (Δ x) = x := by
  let cl : completedTensor k A A →ₐ[k⟦X⟧] A :=
    completedTensorLift k ((Algebra.ofId k⟦X⟧ A).comp ε) (AlgHom.id k⟦X⟧ A)
      fun a b => Algebra.commute_algebraMap_left (ε a) b
  have hcl : ∀ a b : A, cl (tmul k a b) = ε a • b := fun a b =>
    (completedTensorLift_tmul k _ _ _ a b).trans (Algebra.smul_def (ε a) b).symm
  obtain ⟨L, hL⟩ : ∃ L : completedTensor k k⟦X⟧ A →ₐ[k⟦X⟧] A, ∀ y : A, L (tmul k 1 y) = y :=
    ⟨completedTensorLift k (Algebra.ofId k⟦X⟧ A) (AlgHom.id k⟦X⟧ A)
      (fun r b => Algebra.commute_algebraMap_left r b),
      fun y => (completedTensorLift_tmul k _ _ _ 1 y).trans
        (by rw [map_one, one_mul, AlgHom.id_apply])⟩
  have e := completedTensorMap_counit_id k cl hcl (Δ x)
  rw [h.counit_comul] at e
  have e1 : cl (Δ x) = x := ((hL x).symm.trans ((congrArg L e).trans (hL _))).symm
  have e2 : mulMap k (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) LinearMap.id =
      cl.toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [mulMap_tmul, AlgHom.toLinearMap_apply, hcl, LinearMap.comp_apply,
        Algebra.linearMap_apply, LinearMap.id_apply, ← Algebra.smul_def]
      rfl
  rw [e2]
  exact e1

/-- The right counit law in Sweedler's notation: in a topological bialgebra that is separated
and complete, `∑ x₁ ε(x₂) = x`. -/
theorem IsBialgebra.mulMap_comul_counit {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (h : IsBialgebra k Δ ε) (x : A) :
    mulMap k LinearMap.id (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) (Δ x) = x := by
  let cr : completedTensor k A A →ₐ[k⟦X⟧] A :=
    completedTensorLift k (AlgHom.id k⟦X⟧ A) ((Algebra.ofId k⟦X⟧ A).comp ε)
      fun a b => Algebra.commute_algebraMap_right (ε b) a
  have hcr : ∀ a b : A, cr (tmul k a b) = ε b • a := fun a b =>
    (completedTensorLift_tmul k _ _ _ a b).trans
      ((Algebra.commutes (ε b) a).symm.trans (Algebra.smul_def (ε b) a).symm)
  obtain ⟨L, hL⟩ : ∃ L : completedTensor k A k⟦X⟧ →ₐ[k⟦X⟧] A, ∀ y : A, L (tmul k y 1) = y :=
    ⟨completedTensorLift k (AlgHom.id k⟦X⟧ A) (Algebra.ofId k⟦X⟧ A)
      (fun a r => Algebra.commute_algebraMap_right r a),
      fun y => (completedTensorLift_tmul k _ _ _ y 1).trans
        (by rw [map_one, mul_one, AlgHom.id_apply])⟩
  have e := completedTensorMap_id_counit k cr hcr (Δ x)
  rw [h.comul_counit] at e
  have e1 : cr (Δ x) = x := ((hL x).symm.trans ((congrArg L e).trans (hL _))).symm
  have e2 : mulMap k LinearMap.id (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) =
      cr.toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      rw [mulMap_tmul, AlgHom.toLinearMap_apply, hcr, LinearMap.comp_apply,
        Algebra.linearMap_apply, LinearMap.id_apply, ← Algebra.commutes, ← Algebra.smul_def]
      rfl
  rw [e2]
  exact e1

/-- The first half of the antipode axiom: `∑ S(x₁) x₂ = ε(x) 1`. -/
theorem IsAntipode.mul_antipode_comul {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} (h : IsAntipode k Δ ε S) (x : A) :
    mulMap k S LinearMap.id (Δ x) = algebraMap k⟦X⟧ A (ε x) :=
  (h.mul_comul x).1

/-- The second half of the antipode axiom: `∑ x₁ S(x₂) = ε(x) 1`. -/
theorem IsAntipode.mul_comul_antipode {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} (h : IsAntipode k Δ ε S) (x : A) :
    mulMap k LinearMap.id S (Δ x) = algebraMap k⟦X⟧ A (ε x) :=
  (h.mul_comul x).2

/-- **Transport of an antipode.**  Let `ψ : A → B` be an isomorphism of algebras that carries
the coproduct and the counit of `A` to those of `B`.  If `S` is an antipode of `A` and a linear
map `S'` of `B` satisfies `ψ ∘ S = S' ∘ ψ`, then `S'` is an antipode of `B`. -/
theorem IsAntipode.of_algEquiv (ψ : A ≃ₐ[k⟦X⟧] B)
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
    {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧} {S' : B →ₗ[k⟦X⟧] B}
    (hΔ : ∀ x, completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ x) = Δ' (ψ x))
    (hε : ∀ x, ε' (ψ x) = ε x) (hS : ∀ x, ψ (S x) = S' (ψ x)) (h : IsAntipode k Δ ε S) :
    IsAntipode k Δ' ε' S' := by
  have hS' : ∀ a, S' (ψ.toAlgHom a) = ψ.toAlgHom (S a) := fun a => (hS a).symm
  have hid : ∀ a, (LinearMap.id : B →ₗ[k⟦X⟧] B) (ψ.toAlgHom a) =
      ψ.toAlgHom ((LinearMap.id : A →ₗ[k⟦X⟧] A) a) := fun _ => rfl
  refine ⟨h.isBialgebra.of_algEquiv ψ hΔ hε, fun y => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := ψ.surjective y
    rw [← hΔ, mulMap_completedTensorMap ψ.toAlgHom hS' hid, h.mul_antipode_comul, hε]
    exact ψ.toAlgHom.commutes _
  · obtain ⟨x, rfl⟩ := ψ.surjective y
    rw [← hΔ, mulMap_completedTensorMap ψ.toAlgHom hid hS', h.mul_comul_antipode, hε]
    exact ψ.toAlgHom.commutes _
  · have e : (S' : B → B) = ψ ∘ S ∘ ψ.symm := by
      funext y
      rw [Function.comp_apply, Function.comp_apply, hS, AlgEquiv.apply_symm_apply]
    rw [e]
    exact ψ.bijective.comp (h.bijective.comp ψ.symm.bijective)

end Hadic

namespace QuantumGroup.UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The antipode of the Drinfeld–Jimbo algebra `U_h(𝔤)` is an antipode for its coproduct and
its counit: these satisfy the bialgebra axioms, the antipode axiom holds and the antipode is
bijective. -/
theorem isAntipode_antipode :
    Hadic.IsAntipode k (comul k C t) (counit k C t) (antipode k C t) :=
  ⟨isBialgebra k C t, fun x => ⟨antipodeMulLeft_comul k C t x, antipodeMulRight_comul k C t x⟩,
    antipode_bijective k C t⟩

end QuantumGroup.UhB
