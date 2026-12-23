/-
Endomorphisms of sums of graded projective modules over an algebra with a positive frame.
-/
import Canon.Lemmas.GradedModule.IdemModule
import Canon.Lemmas.KLR.Positivity.FrameEnd
import Mathlib.Algebra.DirectSum.Finsupp

/-!
# Positivity of endomorphisms of sums of graded projective modules

A sum of any number of graded projective modules of finite type has a homogeneous dual basis, so
over a positive frame its endomorphisms are positive up to shifts. For such a sum the maps between
two summands are the endomorphisms cut by the two projections.

* `GradedPieces.directSumPiece`: the pieces of the sum.
* `GradedPieces.componentEnd`: a map between two summands as an endomorphism.
* `Submodule.HasPositiveFrame.isPositiveUpToShift_homogeneousEnd_directSum`: positivity.
-/

universe u v w z

open scoped DirectSum

namespace GradedPieces

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] {J : Type z}
  {M : J → Type w} [∀ f, AddCommGroup (M f)] [∀ f, Module A (M f)] [∀ f, Module k (M f)]
  [∀ f, SMulCommClass A k (M f)]

/-- The elements of a sum whose components lie in the pieces of degree `n`. -/
def directSumPiece (ℳ : ∀ f, ℤ → Submodule k (M f)) (n : ℤ) : Submodule k (⨁ f, M f) :=
  ⨅ f, (ℳ f n).comap (DirectSum.component k J M f)

omit [∀ f, SMulCommClass A k (M f)] in
/-- Membership in a piece of a sum. -/
theorem mem_directSumPiece {ℳ : ∀ f, ℤ → Submodule k (M f)} {n : ℤ} {x : ⨁ f, M f} :
    x ∈ directSumPiece ℳ n ↔ ∀ f, x f ∈ ℳ f n :=
  Submodule.mem_iInf _

open scoped Classical in
/-- A map between two summands as an endomorphism of the sum, acting on the right. -/
noncomputable def componentEnd {f g : J} :
    (M f →ₗ[A] M g) →ₗ[k] (Module.End A (⨁ f, M f))ᵐᵒᵖ where
  toFun φ := MulOpposite.op
    ((DirectSum.lof A J M g).comp (φ.comp (DirectSum.component A J M f)))
  map_add' φ ψ := MulOpposite.unop_injective (LinearMap.ext fun x => by simp)
  map_smul' r φ := MulOpposite.unop_injective (LinearMap.ext fun x => by
    simp only [MulOpposite.unop_op, MulOpposite.unop_smul, RingHom.id_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, DirectSum.lof_eq_of]
    exact (DirectSum.lof k J M g).map_smul r _)

/-- Composition of maps between summands becomes the product. -/
theorem componentEnd_comp {f g l : J} (φ : M f →ₗ[A] M g) (ψ : M g →ₗ[A] M l) :
    componentEnd (k := k) (ψ.comp φ) = componentEnd (k := k) φ * componentEnd (k := k) ψ := by
  classical
  refine MulOpposite.unop_injective (LinearMap.ext fun x => ?_)
  show DirectSum.lof A J M l (ψ (φ (DirectSum.component A J M f x))) =
    DirectSum.lof A J M l (ψ (DirectSum.component A J M g
      (DirectSum.lof A J M g (φ (DirectSum.component A J M f x)))))
  rw [DirectSum.component.lof_self]

variable {ℳ : ∀ f, ℤ → Submodule k (M f)} {f g : J} {n : ℤ}

/-- A map of degree `n` between summands gives an endomorphism of degree `n`. -/
theorem componentEnd_mem {φ : M f →ₗ[A] M g} (hφ : ∀ p, ∀ m ∈ ℳ f p, φ m ∈ ℳ g (p + n)) :
    componentEnd (k := k) φ ∈ homogeneousEnd (A := A) (directSumPiece ℳ) n := fun p x hx => by
  classical
  refine mem_directSumPiece.2 fun l => ?_
  show DirectSum.component A J M l (DirectSum.lof A J M g (φ (x f))) ∈ _
  rw [DirectSum.component.of]
  split_ifs with h
  · subst h
    exact hφ p _ (mem_directSumPiece.1 hx f)
  · exact zero_mem _

/-- A map between summands is zero if its endomorphism is. -/
theorem componentEnd_injective : Function.Injective (componentEnd (k := k) (A := A) (M := M)
    (f := f) (g := g)) := fun φ ψ h => LinearMap.ext fun m => by
  classical
  have h1 : DirectSum.component A J M g
      (DirectSum.lof A J M g (φ (DirectSum.component A J M f (DirectSum.lof A J M f m)))) =
    DirectSum.component A J M g
      (DirectSum.lof A J M g (ψ (DirectSum.component A J M f (DirectSum.lof A J M f m)))) :=
    congrArg (fun T : (Module.End A (⨁ f, M f))ᵐᵒᵖ => DirectSum.component A J M g
      (T.unop (DirectSum.lof A J M f m))) h
  simpa only [DirectSum.component.lof_self] using h1

/-- An endomorphism of degree `n` cut by two projections comes from a map of degree `n` between
the summands. -/
theorem exists_componentEnd_eq {a : (Module.End A (⨁ f, M f))ᵐᵒᵖ}
    (ha : a ∈ homogeneousEnd (A := A) (directSumPiece ℳ) n)
    (hcut : componentEnd (k := k) (LinearMap.id : M f →ₗ[A] M f) * a *
      componentEnd (k := k) (LinearMap.id : M g →ₗ[A] M g) = a) :
    ∃ φ : M f →ₗ[A] M g, (∀ p, ∀ m ∈ ℳ f p, φ m ∈ ℳ g (p + n)) ∧ componentEnd (k := k) φ = a := by
  classical
  refine ⟨(DirectSum.component A J M g).comp (a.unop.comp (DirectSum.lof A J M f)),
    fun p m hm => mem_directSumPiece.1 (ha p _ (mem_directSumPiece.2 fun l => ?_)) g, ?_⟩
  · show DirectSum.component A J M l (DirectSum.lof A J M f m) ∈ _
    rw [DirectSum.component.of]
    split_ifs with h
    · subst h
      exact hm
    · exact zero_mem _
  · conv_rhs => rw [← hcut]
    rfl

end GradedPieces

namespace Submodule.HasPositiveFrame

open GradedPieces

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] {J : Type z} {M : J → Type w} [∀ f, AddCommGroup (M f)]
  [∀ f, Module A (M f)] [∀ f, Module k (M f)] [∀ f, IsScalarTower k A (M f)]
  [∀ f, SMulCommClass A k (M f)]

/-- Over a positive frame the endomorphisms of a sum of graded projective modules of finite type
are positive up to shifts. -/
theorem isPositiveUpToShift_homogeneousEnd_directSum (hint : DirectSum.IsInternal 𝒜)
    (h : HasPositiveFrame 𝒜) (ℳ : ∀ f, ℤ → Submodule k (M f))
    (hℳ : ∀ f, DirectSum.IsInternal (ℳ f))
    (hsmul : ∀ f i p a (m : M f), a ∈ 𝒜 i → m ∈ ℳ f p → a • m ∈ ℳ f (i + p))
    [∀ f, Module.Finite A (M f)] [∀ f, Module.Projective A (M f)] :
    IsPositiveUpToShift (homogeneousEnd (A := A) (directSumPiece ℳ)) := by
  classical
  let : GradedRing 𝒜 :=
    { (inferInstance : SetLike.GradedMonoid 𝒜), hint.chooseDecomposition with }
  have hbasis : ∀ f, ∃ (n : ℕ) (g : Fin n → M f) (φ : M f →ₗ[A] (Fin n → A)) (d : Fin n → ℤ),
      (∀ x, ∑ i, φ x i • g i = x) ∧ (∀ i, g i ∈ ℳ f (d i)) ∧
        ∀ i p, ∀ x ∈ ℳ f p, φ x i ∈ 𝒜 (p - d i) := fun f => by
    let : DirectSum.Decomposition (ℳ f) := (hℳ f).chooseDecomposition
    have : SetLike.GradedSMul 𝒜 (ℳ f) := ⟨fun {i p a m} ha hm => hsmul f i p a m ha hm⟩
    obtain ⟨n, d, p, hp, hh, e, he⟩ := IdemModule.exists_linearEquiv_carrier 𝒜 (ℳ f)
    refine ⟨n, fun i => e.symm (IdemModule.row hp i),
      (IdemModule.carrier p).subtype.comp e.toLinearMap, d, fun x => ?_,
      fun i => (he _ _).2 (by simpa using IdemModule.row_mem_piece 𝒜 hp hh i),
      fun i q x hx => (IdemModule.mem_piece 𝒜).1 ((he q x).1 hx) i⟩
    have h2 := congrArg e.symm (IdemModule.sum_smul_row hp (e x))
    rw [map_sum, LinearEquiv.symm_apply_apply] at h2
    simpa [map_smul] using h2
  choose n g φ d hg hd hφ using hbasis
  refine h.isPositiveUpToShift_homogeneousEnd_of_dualBasis
    (g := fun q : (f : J) × Fin (n f) => DirectSum.lof A J M q.1 (g q.1 q.2))
    (φ := DirectSum.toModule A J _ fun f => (Finsupp.lmapDomain A A (Sigma.mk f)).comp
      ((Finsupp.linearEquivFunOnFinite A A (Fin (n f))).symm.toLinearMap.comp (φ f)))
    (d := fun q => d q.1 q.2)
    (fun i p a x ha hx => mem_directSumPiece.2 fun f => hsmul f i p a _ ha
      (mem_directSumPiece.1 hx f))
    (fun x => ?_) (fun q => mem_directSumPiece.2 fun l => ?_) (fun q p x hx => ?_)
  · induction x using DirectSum.induction_on with
    | zero => simp
    | of f x =>
      rw [← DirectSum.lof_eq_of A, DirectSum.toModule_lof]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lmapDomain_apply,
        Finsupp.linearCombination_mapDomain]
      conv_rhs => rw [← hg f x]
      rw [map_sum]
      simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, map_smul, Function.comp_def]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · obtain ⟨f, i⟩ := q
    show DirectSum.component A J M l (DirectSum.lof A J M f (g f i)) ∈ ℳ l (d f i)
    rw [DirectSum.component.of]
    split_ifs with hl
    · subst hl
      exact hd f i
    · exact zero_mem _
  · obtain ⟨f, i⟩ := q
    have key : ∀ y : ⨁ f, M f, DirectSum.toModule A J _ (fun f =>
        (Finsupp.lmapDomain A A (Sigma.mk f)).comp
          ((Finsupp.linearEquivFunOnFinite A A (Fin (n f))).symm.toLinearMap.comp (φ f))) y
            (⟨f, i⟩ : (f : J) × Fin (n f)) = φ f (y f) i := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of l y =>
        rw [← DirectSum.lof_eq_of A, DirectSum.toModule_lof]
        by_cases hl : l = f
        · subst hl
          simp [Finsupp.mapDomain_apply sigma_mk_injective]
        · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lmapDomain_apply]
          rw [Finsupp.mapDomain_of_notMem_range, DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hl), map_zero]
          · rfl
          · rintro ⟨j, hj⟩
            exact hl (congrArg Sigma.fst hj)
      | add y z hy hz => simp [hy, hz]
    rw [key]
    exact hφ f i p _ (mem_directSumPiece.1 hx f)

end Submodule.HasPositiveFrame
