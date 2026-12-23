/-
Module algebras whose elements lie in the images of modules of a class.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionCoeff
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion

/-!
# Images of the modules of a class in a module algebra

Let a class of modules of `U` contain the trivial one and be closed under direct sums and tensor
products, such as that of a ribbon structure.  If generators of a module algebra lie in the images
of modules of the class, so do all elements (`FurtherTheory.exists_image_of_adjoin`).
-/

open TensorProduct Coalgebra Hopf

namespace FurtherTheory

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {A : Type*} [Ring A] [Algebra k A]

/-- If generators of a module algebra lie in the images of modules of the class, so do all
elements. -/
theorem exists_image_of_adjoin (M : Bialgebra.ModuleAlgebra k U A) {s : Set A}
    (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ a ∈ s, ∃ (W : Hopf.FDRep k U) (f : W.V →ₗ[k] A), 𝓡.category W ∧ IsRepHom W.ρ M.act f ∧
      a ∈ LinearMap.range f) (a : A) :
    ∃ (W : Hopf.FDRep k U) (f : W.V →ₗ[k] A), 𝓡.category W ∧ IsRepHom W.ρ M.act f ∧
      a ∈ LinearMap.range f := by
  refine Algebra.adjoin_induction (s := s) (p := fun a _ => ∃ (W : Hopf.FDRep k U)
    (f : W.V →ₗ[k] A), 𝓡.category W ∧ IsRepHom W.ρ M.act f ∧ a ∈ LinearMap.range f) h (fun c => ?_)
    (fun a b _ _ ha hb => ?_) (fun a b _ _ ha hb => ?_) (hs ▸ Algebra.mem_top)
  · refine ⟨Hopf.FDRep.trivial k U, Algebra.linearMap k A, 𝓡.trivial_mem, fun x => ?_, c, rfl⟩
    refine LinearMap.ext fun (d : k) => ?_
    change algebraMap k A (counit x * d) = M.act x (algebraMap k A d)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, M.act_one,
      smul_smul, mul_comm]
  · obtain ⟨V, f, hV, hf, v, rfl⟩ := ha
    obtain ⟨W, g, hW, hg, w, rfl⟩ := hb
    refine ⟨⟨V.V × W.V, prodRep V.ρ W.ρ⟩, f.coprod g, 𝓡.prod_mem V W hV hW, fun x => ?_,
      (v, w), by simp⟩
    refine LinearMap.ext fun (p : V.V × W.V) => ?_
    simp [hf.apply, hg.apply]
  · obtain ⟨V, f, hV, hf, v, rfl⟩ := ha
    obtain ⟨W, g, hW, hg, w, rfl⟩ := hb
    refine ⟨V.tensor W, LinearMap.mul' k A ∘ₗ TensorProduct.map f g, 𝓡.tensor_mem V W hV hW,
      fun x => TensorProduct.ext' fun v w => ?_, v ⊗ₜ[k] w, by simp⟩
    have e := (ℛ k x).convMul_apply (QuantumGroup.QuiverFrobenius.actionHom M (f v))
      (QuantumGroup.QuiverFrobenius.actionHom M (g w))
    rw [← map_mul] at e
    change LinearMap.mul' k A (TensorProduct.map f g (tensorRep V.ρ W.ρ x (v ⊗ₜ[k] w))) =
      M.act x (f v * g w)
    rw [tensorRep_eq_sum]
    refine Eq.trans ?_ e.symm
    simp [hf.apply, hg.apply]

end FurtherTheory
