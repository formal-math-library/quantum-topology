/-
The tensor product of a free graded right module with a bimodule that is free from the right.
-/
import Canon.GradedModule.RightTensor
import Canon.Lemmas.GradedModule.RightByGroupAbelian

/-!
# Free modules and the tensor product with a graded bimodule

## Main results

* `RightGradedModuleCat.GradedBimodule.nonempty_tensor_free_iso`: if a bimodule is free of rank
  one from the right, on a homogeneous generator, then the tensor product with it takes the free
  module on one generator to the free module on one generator, whose degree is the sum.
-/

universe u v w

open CategoryTheory MulOpposite

namespace RightGradedModuleCat.GradedBimodule

variable {k : Type w} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  {Λ : Type v} [AddCommGroupWithOne Λ] [DecidableEq Λ]

/-- If every element of the bimodule is in one way a multiple, from the right, of the element `x`
of degree `y`, then the free module on a generator of degree `z` goes to the free module on a
generator of degree `z + y`. -/
theorem nonempty_tensor_free_iso (G : GradedBimodule 𝒜 ℬ Λ) {x : G.carrier} {y : Λ}
    (hx : x ∈ G.deg y) (h : Function.Bijective fun b : B => op b • x) (z : Λ) :
    Nonempty (G.tensor.obj (free (𝒜 := 𝒜) (X := PUnit) fun _ => z) ≅
      free (𝒜 := ℬ) (X := PUnit) fun _ => z + y) := by
  let M : RightGradedModuleCat 𝒜 Λ := free (𝒜 := 𝒜) (X := PUnit) fun _ => z
  let e : M := (Finsupp.single PUnit.unit (1 : A) : PUnit →₀ A)
  have he : e ∈ M.deg z := AddSubgroup.subset_closure
    ⟨PUnit.unit, 0, 1, SetLike.GradedOne.one_mem, by simp, rfl⟩
  have hex : tmulHom e x ∈ (G.tensor.obj M).deg (z + y) :=
    AddSubgroup.subset_closure ⟨z, y, e, he, x, hx, rfl, rfl⟩
  let f : free (𝒜 := ℬ) (X := PUnit) (fun _ => z + y) ⟶ G.tensor.obj M :=
    freeLift _ (fun _ => tmulHom e x) fun _ => hex
  have hf : ∀ b : B, f.1 (Finsupp.single PUnit.unit b : PUnit →₀ B) = tmulHom e (op b • x) :=
    fun b => freeLift_single _ _ _ _ _
  have : Epi f := epi_of_surjective f fun t => by
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (map_zero f.1).trans (map_zero _).symm⟩
    | add t t' ht ht' =>
      obtain ⟨a, ha⟩ := ht
      obtain ⟨b, hb⟩ := ht'
      exact ⟨a + b, (map_add f.1 a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm)⟩
    | tmul v p =>
      let a : A := DFunLike.coe (F := PUnit →₀ A) v PUnit.unit
      have hv : op a • e = v := by
        show op a • (Finsupp.single PUnit.unit (1 : A)) = v
        rw [Finsupp.smul_single, op_smul_eq_mul, one_mul]
        exact (Finsupp.unique_single (α := PUnit) v).symm
      obtain ⟨b, hb⟩ := h.2 (a • p)
      refine ⟨(Finsupp.single PUnit.unit b : PUnit →₀ B), (hf b).trans ?_⟩
      exact (congrArg (tmulHom e) hb).trans ((tmulHom_smul e a p).symm.trans
        (congrArg (fun v => tmulHom v p) hv))
  have : Mono f := by
    let ev : (PUnit →₀ A) →+ G.carrier →+ G.carrier :=
      AddMonoidHom.mk' (fun v => DistribSMul.toAddMonoidHom _ (v PUnit.unit))
        fun v v' => AddMonoidHom.ext fun p => add_smul (v PUnit.unit) (v' PUnit.unit) p
    let φ : BalancedTensorProduct A M G.carrier →+ G.carrier :=
      BalancedTensorProduct.lift ev fun (v : PUnit →₀ A) a p => mul_smul (v PUnit.unit) a p
    have hφ : ∀ v : PUnit →₀ B, φ (f.1 v) = op (v PUnit.unit) • x := fun v => by
      have hv : v = Finsupp.single PUnit.unit (v PUnit.unit) := Finsupp.unique_single v
      have h1 : φ (tmulHom e (op (v PUnit.unit) • x)) =
        (Finsupp.single PUnit.unit (1 : A)) PUnit.unit • op (v PUnit.unit) • x := rfl
      rw [Finsupp.single_eq_same, one_smul] at h1
      exact (congrArg (fun v => φ (f.1 v)) hv).trans ((congrArg φ (hf _)).trans h1)
    refine ⟨fun g g' hg => hom_ext fun t => ?_⟩
    have h1 : f.1 (g.1 t) = f.1 (g'.1 t) := congrArg (fun j : _ ⟶ G.tensor.obj M => j.1 t) hg
    have h2 := h.1 ((hφ (g.1 t)).symm.trans ((congrArg φ h1).trans (hφ (g'.1 t))))
    exact Finsupp.ext fun _ => h2
  have := isIso_of_mono_of_epi f
  exact ⟨(asIso f).symm⟩

end RightGradedModuleCat.GradedBimodule
