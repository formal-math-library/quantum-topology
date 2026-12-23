/-
The coordinate ring of a power of a connected affine group is a domain.
-/
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The coordinate ring of `G ^ (2 g)`

For a commutative Hopf algebra `H = O(G)` over `ℂ` the coordinate ring of `G ^ (2 g)` is generated
by the functions on the factors, is of finite type when `H` is, and is a domain when `H` is.

* `FurtherTheorems.PuncturedSurface.framedRing_eq_top`: generation.
* `FurtherTheorems.PuncturedSurface.isDomain_framedRing`: the powers of a connected group.
* `FurtherTheorems.PuncturedSurface.finiteType_framedRing`.
-/

open TensorProduct ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace FurtherTheorems.PuncturedSurface

section Powers

variable {H : Type} [CommRing H] [Algebra ℂ H]

/-- A family of algebra maps is an algebra map of the tensor power. -/
theorem exists_lift_power {ι : Type} [Finite ι] [DecidableEq ι] {A : Type} [CommRing A]
    [Algebra ℂ A] (ρ : ι → H →ₐ[ℂ] A) : ∃ F : (⨂[ℂ] _ : ι, H) →ₐ[ℂ] A,
      ∀ i, F.comp (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : ι => H) i) = ρ i := by
  have := Fintype.ofFinite ι
  let f := (MultilinearMap.mkPiAlgebra ℂ ι A).compLinearMap fun i => (ρ i).toLinearMap
  have hf : ∀ x, f x = ∏ i, ρ i (x i) := fun x => rfl
  refine ⟨PiTensorProduct.liftAlgHom f ((hf _).trans (Finset.prod_eq_one fun i _ => map_one (ρ i)))
    fun x y => ?_, fun i => AlgHom.ext fun x => ?_⟩
  · rw [hf, hf, hf, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => map_mul (ρ i) _ _
  · rw [AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.liftAlgHom_apply,
      PiTensorProduct.lift.tprod, hf, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

/-- **The tensor powers of a domain over `ℂ` are domains.** -/
theorem isDomain_power [IsDomain H] (ι : Type) [Finite ι] : IsDomain (⨂[ℂ] _ : ι, H) := by
  classical
  suffices h : Finite ι → IsDomain (⨂[ℂ] _ : ι, H) from h inferInstance
  induction ι using Finite.induction_empty_option with
  | @of_equiv α β e h =>
    intro _
    have := Finite.of_equiv β e.symm
    obtain ⟨F, hF⟩ := exists_lift_power (H := H) fun i : β =>
      PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : α => H) (e.symm i)
    obtain ⟨F', hF'⟩ := exists_lift_power (H := H) fun i : α =>
      PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : β => H) (e i)
    have h1 : F'.comp F = AlgHom.id ℂ _ := PiTensorProduct.algHom_ext fun i => by
      rw [AlgHom.comp_assoc, hF, hF', e.apply_symm_apply, AlgHom.id_comp]
    have := h this
    exact Function.Injective.isDomain F.toRingHom
      (Function.LeftInverse.injective (g := F') (DFunLike.congr_fun h1))
  | h_empty =>
    intro _
    obtain ⟨F, -⟩ := exists_lift_power (H := H) (A := ℂ) fun i : PEmpty => i.elim
    have h1 : (Algebra.ofId ℂ _).comp F = AlgHom.id ℂ _ :=
      PiTensorProduct.algHom_ext fun i => i.elim
    exact Function.Injective.isDomain F.toRingHom
      (Function.LeftInverse.injective (g := Algebra.ofId ℂ _) (DFunLike.congr_fun h1))
  | @h_option α _ h =>
    intro _
    obtain ⟨F, hF⟩ := exists_lift_power (H := H) fun i : Option α =>
      i.elim (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (A := H) (B := ⨂[ℂ] _ : α, H))
        fun i => Algebra.TensorProduct.includeRight.comp
          (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : α => H) i)
    obtain ⟨F', hF'⟩ := exists_lift_power (H := H) fun i : α =>
      PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Option α => H) (some i)
    let F'' : H ⊗[ℂ] (⨂[ℂ] _ : α, H) →ₐ[ℂ] ⨂[ℂ] _ : Option α, H :=
      Algebra.TensorProduct.lift
        (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Option α => H) none) F'
        fun _ _ => Commute.all _ _
    have h1 : F''.comp F = AlgHom.id ℂ _ := PiTensorProduct.algHom_ext fun i => by
      rw [AlgHom.comp_assoc, hF, AlgHom.id_comp]
      cases i with
      | none => exact Algebra.TensorProduct.lift_comp_includeLeft _ _ _
      | some i =>
        refine Eq.trans ?_ (hF' i)
        rw [Option.elim_some, ← AlgHom.comp_assoc]
        exact congrArg (fun f => AlgHom.comp f _) (Algebra.TensorProduct.lift_comp_includeRight
          (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Option α => H) none) F'
          fun _ _ => Commute.all _ _)
    have := h inferInstance
    have := LanglandsSatake.isDomain_tensorProduct (k := ℂ) H (⨂[ℂ] _ : α, H)
    exact Function.Injective.isDomain F.toRingHom
      (Function.LeftInverse.injective (g := F'') (DFunLike.congr_fun h1))

end Powers

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- The functions on the factors generate the functions on `G ^ (2 g)`. -/
theorem framedRing_eq_top {S : Subalgebra ℂ (FramedRing H g)}
    (h : ∀ i f, (universalPoint H g i).hom f ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : z ∈ Submodule.span ℂ
      (Set.range (PiTensorProduct.tprod ℂ (s := fun _ : Loops g => H))) :=
    PiTensorProduct.span_tprod_eq_top.ge Submodule.mem_top
  refine (Submodule.span_le (p := Subalgebra.toSubmodule S)).2 ?_ hz
  rintro _ ⟨f, rfl⟩
  have h1 := map_prod (PiTensorProduct.tprodMonoidHom ℂ (A := fun _ : Loops g => H))
    (fun i => Pi.mulSingle i (f i)) Finset.univ
  rw [Finset.univ_prod_mulSingle] at h1
  exact (congrArg (· ∈ S) h1).mpr (prod_mem fun i _ => h i (f i))

variable (H g) in
/-- **The coordinate ring of a power of a connected group is a domain.** -/
theorem isDomain_framedRing [IsDomain H] : IsDomain (FramedRing H g) :=
  isDomain_power (Loops g)

variable (H g) in
/-- The coordinate ring of a power of an algebraic group is of finite type. -/
theorem finiteType_framedRing [Algebra.FiniteType ℂ H] : Algebra.FiniteType ℂ (FramedRing H g) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℂ H).out
  let F : MvPolynomial (Loops g × s) ℂ →ₐ[ℂ] FramedRing H g :=
    MvPolynomial.aeval fun p => (universalPoint H g p.1).hom p.2
  refine Algebra.FiniteType.of_surjective F (AlgHom.range_eq_top F |>.1 (framedRing_eq_top ?_))
  intro i h
  have : (Algebra.adjoin ℂ (s : Set H)).map (universalPoint H g i).hom ≤ F.range := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨MvPolynomial.X (i, ⟨x, hx⟩), MvPolynomial.aeval_X _ _⟩
  exact this ⟨h, hs.symm ▸ Algebra.mem_top, rfl⟩

end FurtherTheorems.PuncturedSurface

end
