import Canon.Khovanov.ArcAlgebra.Bimodule
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeLaws

/-!
# The contraction of the middle line as a map of bimodules

Khovanov's contraction `ψ` of two stacked resolutions gives a degree-preserving map of bimodules
from the tensor product over the middle arc algebra to the bimodule of the stacked resolution.

## Main definitions

* `KhovanovArc.composeTensorHom`.
-/

noncomputable section

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State}

/-- The contraction as a biadditive map of the underlying groups. -/
def composeAddHom (hs : s = Fin.append s₂ s₁) :
    (resolutionBimodule D₂ s₂).carrier →+ (resolutionBimodule D₁ s₁).carrier →+
      (resolutionBimodule (D₂.stack D₁) s).carrier :=
  AddMonoidHom.mk' (fun x => (composeMap hs x).toAddMonoidHom) fun x y =>
    AddMonoidHom.ext fun v => LinearMap.map_add₂ (composeMap hs) x y v

/-- The biadditive map is balanced. -/
theorem composeAddHom_balanced (hs : s = Fin.append s₂ s₁)
    (x : (resolutionBimodule D₂ s₂).carrier) (r : ArcAlgebra m)
    (y : (resolutionBimodule D₁ s₁).carrier) :
    composeAddHom hs (MulOpposite.op r • x) y = composeAddHom hs x (r • y) :=
  composeMap_balanced hs x r y

/-- The contraction of the middle line as a map of shifted bimodules. -/
def composeTensorHom (hs : s = Fin.append s₂ s₁) (a b c : ℤ) (h : c = a + b) :
    ((GradedBimodule.tensorOver (ArcAlgebra.grading k) (ArcAlgebra.grading m)
        (ArcAlgebra.grading n) ℤ).obj ((resolutionBimodule D₂ s₂).shift a)).obj
      ((resolutionBimodule D₁ s₁).shift b) ⟶ (resolutionBimodule (D₂.stack D₁) s).shift c :=
  ⟨BalancedTensorProduct.lift (composeAddHom hs) (composeAddHom_balanced hs),
    fun r x => DFunLike.congr_fun
      (GradedBimodule.balanced_ext
        (f := (BalancedTensorProduct.lift (composeAddHom hs) (composeAddHom_balanced hs)).comp
          (GradedBimodule.leftAct ((resolutionBimodule D₂ s₂).shift a)
            ((resolutionBimodule D₁ s₁).shift b) r))
        (g := (DistribSMul.toAddMonoidHom (resolutionBimodule (D₂.stack D₁) s).carrier r).comp
          (BalancedTensorProduct.lift (composeAddHom hs) (composeAddHom_balanced hs)))
        fun v w => composeMap_leftMul hs r v w) x,
    fun r x => DFunLike.congr_fun
      (GradedBimodule.balanced_ext
        (f := (BalancedTensorProduct.lift (composeAddHom hs) (composeAddHom_balanced hs)).comp
          (GradedBimodule.rightAct r))
        (g := (DistribSMul.toAddMonoidHom (resolutionBimodule (D₂.stack D₁) s).carrier r).comp
          (BalancedTensorProduct.lift (composeAddHom hs) (composeAddHom_balanced hs)))
        fun v w => composeMap_rightMul hs v w r.unop) x,
    fun z x hx => by
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, j, v, hv, w, hw, rfl, rfl⟩ := hx
        show composeMap hs v w ∈ supportedIn Generator.degree (i + j - c)
        rw [h, add_sub_add_comm]
        exact bilinearOfCoeff_mem (κ := composeCoeff hs)
          (fun _ _ _ hne => degree_of_composeCoeff_ne_zero hs hne) hv hw
      | zero =>
        exact (congrArg (· ∈ _)
          (map_zero (BalancedTensorProduct.lift (composeAddHom hs) _))).mpr (zero_mem _)
      | add x y _ _ hx hy =>
        exact (congrArg (· ∈ _) (map_add (BalancedTensorProduct.lift (composeAddHom hs)
          (composeAddHom_balanced hs)) x y)).mpr (add_mem hx hy)
      | neg x _ hx =>
        exact (congrArg (· ∈ _) (map_neg (BalancedTensorProduct.lift (composeAddHom hs)
          (composeAddHom_balanced hs)) x)).mpr (neg_mem hx)⟩

end KhovanovArc
