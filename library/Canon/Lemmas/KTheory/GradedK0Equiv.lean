/-
The Grothendieck groups of isomorphic graded rings.
-/
import Canon.Lemmas.KTheory.GradedK0

/-!
# The Grothendieck groups of isomorphic graded rings

Let `φ : A → B` be an isomorphism of graded rings. A graded module over `B` is a graded module over
`A`, on which `a` acts as `φ a`.

## Main results

* `KTheory.GradedK0.exists_addEquiv_of_ringEquiv`: this identifies the Grothendieck groups of the
  finitely generated graded projective modules.
-/

universe u w w'

open CategoryTheory LaurentPolynomial GradedModuleCatB

namespace KTheory.GradedK0

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ]

/-- A graded module over `B`, as a graded module over `A`. -/
private def pull (φ : A ≃+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) (M : GradedModuleCatB ℬ) :
    GradedModuleCatB 𝒜 where
  carrier := M
  isModule := Module.compHom M (φ : A →+* B)
  deg := M.deg
  isInternal := M.isInternal
  smul_mem ha hm := M.smul_mem (hφ _ _ ha) hm

/-- It is finitely generated and projective if the given module is. -/
private theorem isFGProjective_pull (φ : A ≃+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    {M : GradedModuleCatB ℬ} (hM : isFGProjective ℬ M) : isFGProjective 𝒜 (pull φ hφ M) := by
  have := RingHomInvPair.of_ringEquiv φ
  have := RingHomInvPair.of_ringEquiv_symm φ
  let e : M ≃ₛₗ[(φ.symm : B →+* A)] pull φ hφ M :=
    { AddEquiv.refl M with
      map_smul' := fun b x => congrArg (· • (x : M)) (φ.apply_symm_apply b).symm }
  have := hM.1
  have := hM.2
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Projective.of_equiv e⟩

/-- An isomorphism over `B` is one over `A`. -/
private def pullIso (φ : A ≃+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) {M N : GradedModuleCatB ℬ}
    (e : M ≅ N) : pull φ hφ M ≅ pull φ hφ N where
  hom := ⟨{ toFun := e.hom.1
            map_add' := e.hom.1.map_add
            map_smul' := fun a x => e.hom.1.map_smul (φ a) x }, e.hom.2⟩
  inv := ⟨{ toFun := e.inv.1
            map_add' := e.inv.1.map_add
            map_smul' := fun a x => e.inv.1.map_smul (φ a) x }, e.inv.2⟩
  hom_inv_id := hom_ext_apply fun x => congrArg (fun f : M ⟶ M => f.1 x) e.hom_inv_id
  inv_hom_id := hom_ext_apply fun x => congrArg (fun f : N ⟶ N => f.1 x) e.inv_hom_id

/-- The homomorphism of Grothendieck groups. -/
private noncomputable def pullHom (φ : A ≃+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) :
    GradedK0 ℬ →+ GradedK0 𝒜 :=
  lift (fun P => of (pull φ hφ P.obj) (isFGProjective_pull φ hφ P.property))
    (fun _ _ ⟨e⟩ => of_eq_of_iso (pullIso φ hφ e) _ _)
    (fun P Q => of_prod_eq (isFGProjective_pull φ hφ P.property)
      (isFGProjective_pull φ hφ Q.property))

/-- A finitely generated graded projective module over `B` is one over `A`. -/
theorem exists_addEquiv_module (φ : A ≃+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    {M : GradedModuleCatB ℬ} (hM : isFGProjective ℬ M) :
    ∃ (N : GradedModuleCatB 𝒜) (_ : isFGProjective 𝒜 N) (e : M ≃+ N),
      (∀ n x, e x ∈ N.deg n ↔ x ∈ M.deg n) ∧ ∀ a x, e (φ a • x) = a • e x :=
  ⟨pull φ hφ M, isFGProjective_pull φ hφ hM, AddEquiv.refl M, fun _ _ => Iff.rfl, fun _ _ => rfl⟩

/-- **Isomorphic graded rings have the same Grothendieck group.** Let `φ : A → B` be an isomorphism
of graded rings. There is an isomorphism of the Grothendieck groups, compatible with the shifts of
the grading, that takes the class of a module over `B` to the class of the same module over `A`, on
which `a` acts as `φ a`. -/
theorem exists_addEquiv_of_ringEquiv (φ : A ≃+* B) (hφ : ∀ n a, φ a ∈ ℬ n ↔ a ∈ 𝒜 n) :
    ∃ Φ : GradedK0 ℬ ≃+ GradedK0 𝒜,
      (∀ (n : ℤ) (x : GradedK0 ℬ),
        Φ ((T n : LaurentPolynomial ℤ) • x) = (T n : LaurentPolynomial ℤ) • Φ x) ∧
      ∀ (M : GradedModuleCatB ℬ) (hM : isFGProjective ℬ M) (N : GradedModuleCatB 𝒜)
        (hN : isFGProjective 𝒜 N) (e : M ≃+ N), (∀ n x, e x ∈ N.deg n ↔ x ∈ M.deg n) →
        (∀ a x, e (φ a • x) = a • e x) → Φ (of M hM) = of N hN := by
  have h1 : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n := fun n a ha => (hφ n a).2 ha
  have h2 : ∀ n, ∀ b ∈ ℬ n, φ.symm b ∈ 𝒜 n := fun n b hb => (hφ n _).1 (by
    rwa [φ.apply_symm_apply])
  have key (M : GradedModuleCatB ℬ) (hM : isFGProjective ℬ M) (N : GradedModuleCatB 𝒜)
      (hN : isFGProjective 𝒜 N) (e : M ≃+ N) (he : ∀ n x, e x ∈ N.deg n ↔ x ∈ M.deg n)
      (hs : ∀ a x, e (φ a • x) = a • e x) : pullHom φ h1 (of M hM) = of N hN :=
    (lift_of _ _ _ _).trans (of_eq_of_iso (isoOfLinearEquiv (M := pull φ h1 M)
      { e with map_smul' := hs } fun n x => (he n x).symm) _ _)
  have hsymm (M : GradedModuleCatB ℬ) (hM : isFGProjective ℬ M) :
      pullHom φ.symm h2 (pullHom φ h1 (of M hM)) = of M hM := by
    rw [key M hM _ (isFGProjective_pull φ h1 hM) (AddEquiv.refl M) (fun _ _ => Iff.rfl)
      fun _ _ => rfl]
    let e : pull φ.symm h2 (pull φ h1 M) ≃ₗ[B] M :=
      { toFun := id
        invFun := id
        map_add' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_smul' := fun b (x : M) => congrArg (· • x) (φ.apply_symm_apply b) }
    exact (lift_of _ _ _ _).trans (of_eq_of_iso (isoOfLinearEquiv e fun n x => Iff.rfl) _ _)
  have hsymm' (N : GradedModuleCatB 𝒜) (hN : isFGProjective 𝒜 N) :
      pullHom φ h1 (pullHom φ.symm h2 (of N hN)) = of N hN := by
    have h : pullHom φ.symm h2 (of N hN) =
        of (pull φ.symm h2 N) (isFGProjective_pull φ.symm h2 hN) := lift_of _ _ _ _
    rw [h]
    exact key _ _ N hN (AddEquiv.refl N.carrier) (fun _ _ => Iff.rfl) fun a (x : N) =>
      congrArg (· • x) (φ.symm_apply_apply a)
  refine ⟨AddMonoidHom.toAddEquiv (pullHom φ h1) (pullHom φ.symm h2)
    (hom_ext fun P => hsymm P.obj P.property) (hom_ext fun P => hsymm' P.obj P.property),
    fun n x => ?_, key⟩
  exact DFunLike.congr_fun (hom_ext (f := (pullHom φ h1).comp
      (DistribSMul.toAddMonoidHom (GradedK0 ℬ) (T n : LaurentPolynomial ℤ)))
    (g := (DistribSMul.toAddMonoidHom (GradedK0 𝒜) (T n : LaurentPolynomial ℤ)).comp
      (pullHom φ h1)) fun P => by
    change pullHom φ h1 ((T n : LaurentPolynomial ℤ) • of P.obj P.property) =
      (T n : LaurentPolynomial ℤ) • pullHom φ h1 (of P.obj P.property)
    rw [T_smul_of_eq, key P.obj P.property _ (isFGProjective_pull φ h1 P.property)
      (AddEquiv.refl P.obj) (fun _ _ => Iff.rfl) fun _ _ => rfl, T_smul_of_eq]
    exact key _ _ _ _ (AddEquiv.refl P.obj) (fun _ _ => Iff.rfl) fun _ _ => rfl) x

end KTheory.GradedK0
