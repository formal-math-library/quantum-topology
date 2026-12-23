/-
The category of finite-dimensional graded right modules over Webster's tensor product algebra.
-/
import Canon.KLR.UpperDerivedCategory
import Canon.Lemmas.KLR.TensorProductFlip
import Canon.RepresentationTheory.Modular.Graded

/-!
# Finite-dimensional right modules over `T^λ`

Webster's category `V^λ_α` consists of finite-dimensional graded right modules over the block of
`T^λ`, the category `KLR.TensorProductAlgebra.FMod` of left modules.  The reflection of diagrams is
an anti-automorphism of the block, and through it the two categories are the same.

## Main results

* `KLR.TensorProductAlgebra.FMod.exists_equivalence_rightModules`: the equivalence, which keeps the
  elements of a module and their degrees.
-/

universe u v w w'

open CategoryTheory MulOpposite GradedModuleCatB

section Pull

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A] {τ : Type w'} [SetLike τ B]
  [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜] {ℬ : ℤ → τ} [GradedRing ℬ]

/-- Modules over `B` as modules over `A`, along a homomorphism of graded algebras. -/
private def pull (φ : A →ₐ[k] B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) :
    (isFiniteDimensional k ℬ).FullSubcategory ⥤ (isFiniteDimensional k 𝒜).FullSubcategory where
  obj M :=
    { obj :=
        { carrier := M.obj
          isModule := Module.compHom M.obj φ.toRingHom
          deg := M.obj.deg
          isInternal := M.obj.isInternal
          smul_mem := fun ha => M.obj.smul_mem (hφ _ _ ha) }
      property := by
        let _ := Module.compHom M.obj φ.toRingHom
        have _ : Module.Finite k (RestrictScalars k B M.obj) := M.property
        exact Module.Finite.equiv (M := RestrictScalars k B M.obj) (N := RestrictScalars k A M.obj)
          { AddEquiv.refl M.obj with
            map_smul' := fun r (x : M.obj) => by
              change algebraMap k B r • x = φ (algebraMap k A r) • x
              rw [φ.commutes] } }
  map f := ObjectProperty.homMk ⟨
    { toFun := f.hom.1
      map_add' := map_add f.hom.1
      map_smul' := fun a => map_smul f.hom.1 (φ a) }, f.hom.2⟩

/-- Isomorphic graded algebras have the same modules. -/
private theorem isEquivalence_pull (φ : A →ₐ[k] B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    (ψ : B →ₐ[k] A) (hψ : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ 𝒜 n) (hφψ : ∀ b, φ (ψ b) = b)
    (hψφ : ∀ a, ψ (φ a) = a) : (pull φ hφ).IsEquivalence where
  faithful := ⟨fun {M N f g} h => ObjectProperty.hom_ext _ (hom_ext_apply fun x =>
    congrArg (fun h : (pull φ hφ).obj M ⟶ (pull φ hφ).obj N => h.hom.1 x) h)⟩
  full := ⟨fun {M N} g => ⟨ObjectProperty.homMk ⟨
    { toFun := fun x : M.obj => (g.hom.1 x : N.obj)
      map_add' := map_add g.hom.1
      map_smul' := fun b x => by
        have h : g.hom.1 (φ (ψ b) • x : M.obj) = φ (ψ b) • (show N.obj from g.hom.1 x) :=
          g.hom.1.map_smul (ψ b) x
        rwa [hφψ] at h }, g.hom.2⟩, rfl⟩⟩
  essSurj := ⟨fun N => ⟨(pull ψ hψ).obj N, ⟨(isFiniteDimensional k 𝒜).isoMk (isoOfLinearEquiv
    { AddEquiv.refl N.obj with
      map_smul' := fun a (x : N.obj) => by
        change ψ (φ a) • x = a • x
        rw [hψφ] } fun _ _ => Iff.rfl)⟩⟩⟩

end Pull

namespace KLR.TensorProductAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- **Webster's category of right modules.** If the pairing `c` is symmetric, the category of the
finite-dimensional graded right modules over a block of `T^λ` is equivalent to `FMod`. The
equivalence `E` keeps the elements of a module, their degrees and the homomorphisms, and a diagram
acts on `E M` from the left as its reflection acts on `M` from the right. -/
theorem FMod.exists_equivalence_rightModules (hc : ∀ i j, c i j = c j i) :
    ∃ (E : (isFiniteDimensional k
          (GradedAlgebra.opGrading (grading c d Q lam ν))).FullSubcategory ≌ FMod c d Q lam ν)
      (e : ∀ M, M.obj ≃+ (E.functor.obj M).obj),
      (∀ M n x, e M x ∈ (E.functor.obj M).obj.deg n ↔ x ∈ M.obj.deg n) ∧
        (∀ M (a : TensorProductAlgebra Q lam ν) x, a • e M x = e M (op (flip Q lam a) • x)) ∧
          ∀ M N (f : M ⟶ N) x, (E.functor.map f).hom.1 (e M x) = e N (f.hom.1 x) := by
  have hφ (n : ℤ) (a : TensorProductAlgebra Q lam ν) (ha : a ∈ grading c d Q lam ν n) :
      flipHom Q lam a ∈ GradedAlgebra.opGrading (grading c d Q lam ν) n :=
    ⟨_, flip_mem_grading Q lam c d hc ha, rfl⟩
  have := isEquivalence_pull (flipHom Q lam) hφ (AlgHom.opComm (flipHom Q lam))
    (fun n b ⟨a, ha, h⟩ => h ▸ flip_mem_grading Q lam c d hc ha)
    (fun b => unop_injective (flip_flip Q lam (unop b))) (flip_flip Q lam)
  exact ⟨(pull (flipHom Q lam) hφ).asEquivalence, fun M => AddEquiv.refl M.obj,
    fun _ _ _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end KLR.TensorProductAlgebra
