/-
Tensoring with a bimodule and homomorphisms out of it, on right modules.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.ExtOrthogonal
import Canon.Lemmas.FloerLinks.Webster.TorAcyclicBimodule
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The functor of a bimodule on right modules

For an `A`-`B`-bimodule `W`, the functor `M ↦ M ⊗ W` of right modules is left adjoint to
`N ↦ Hom_B(W, N)`. It keeps projectives when `W` is projective over `B`, and it keeps the
projective resolutions of the modules without higher `Tor` with `W` exact.

## Main definitions

* `FloerLinks.Webster.tensorFunctor`, `FloerLinks.Webster.homFunctor`: the two functors.
* `FloerLinks.Webster.tensorHomAdjunction`: the adjunction.

## Main results

* `FloerLinks.Webster.isLeftAdapted_tensorFunctor`: the resolutions that stay exact.
* `FloerLinks.Webster.isExtOrthogonal_tensor_iff`: orthogonality against `Hom_B(W, N)`.
-/

universe u

open CategoryTheory MulOpposite BalancedTensorProduct

noncomputable section

namespace FloerLinks.Webster

attribute [local instance] tensorRightModule

variable (A B : Type u) [Ring A] [Ring B] (W : Type u) [AddCommGroup W] [Module A W]
  [Module Bᵐᵒᵖ W] [SMulCommClass A Bᵐᵒᵖ W]

/-- `M ↦ M ⊗ W` on right modules. -/
def tensorFunctor : ModuleCat.{u} Aᵐᵒᵖ ⥤ ModuleCat.{u} Bᵐᵒᵖ where
  obj M := ModuleCat.of Bᵐᵒᵖ (BalancedTensorProduct A M W)
  map f := ModuleCat.ofHom (mapRightLinear f.hom)
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun z => by
    induction z using tmul_induction with
    | zero => simp
    | tmul m w => simp
    | add z z' hz hz' => simp only [map_add, hz, hz'])
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun z => by
    induction z using tmul_induction with
    | zero => simp
    | tmul m w => simp
    | add z z' hz hz' => simp only [map_add, hz, hz'])

/-- An element of `A` acting on `W` as a map of right modules. -/
def leftMul (a : A) : W →ₗ[Bᵐᵒᵖ] W :=
  DistribSMul.toLinearMap Bᵐᵒᵖ W a

variable (N : Type u) [AddCommGroup N] [Module Bᵐᵒᵖ N]

/-- `Hom_B(W, N)` as a right module over `A`. -/
@[implicit_reducible] def homRightModule : Module Aᵐᵒᵖ (W →ₗ[Bᵐᵒᵖ] N) where
  smul a f := f ∘ₗ leftMul A B W a.unop
  one_smul f := LinearMap.ext fun w => congrArg f (one_smul A w)
  mul_smul a b f := LinearMap.ext fun w => congrArg f (mul_smul b.unop a.unop w)
  smul_zero a := LinearMap.zero_comp _
  smul_add a f g := LinearMap.add_comp _ _ _
  add_smul a b f := LinearMap.ext fun w =>
    (congrArg f (add_smul a.unop b.unop w)).trans (map_add f _ _)
  zero_smul f := LinearMap.ext fun w => (congrArg f (zero_smul A w)).trans (map_zero f)

attribute [local instance] homRightModule

/-- `N ↦ Hom_B(W, N)` on right modules. -/
def homFunctor : ModuleCat.{u} Bᵐᵒᵖ ⥤ ModuleCat.{u} Aᵐᵒᵖ where
  obj N := ModuleCat.of Aᵐᵒᵖ (W →ₗ[Bᵐᵒᵖ] N)
  map f := ModuleCat.ofHom
    { toFun := fun g => f.hom ∘ₗ g
      map_add' := fun _ _ => LinearMap.comp_add _ _ _
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Maps out of `M ⊗ W` are maps of `M` into the homomorphisms out of `W`. -/
def tensorHomEquiv (M : ModuleCat.{u} Aᵐᵒᵖ) (N : ModuleCat.{u} Bᵐᵒᵖ) :
    ((tensorFunctor A B W).obj M ⟶ N) ≃ (M ⟶ (homFunctor A B W).obj N) where
  toFun f := ModuleCat.ofHom
    { toFun := fun m =>
        { toFun := fun w => f.hom (tmulHom A M W m w)
          map_add' := fun w w' => by rw [map_add]; exact map_add f.hom _ _
          map_smul' := fun b w =>
            (map_smul f.hom b (tmulHom A M W m w : BalancedTensorProduct A M W) :) }
      map_add' := fun m m' => LinearMap.ext fun w => by
        show f.hom (tmulHom A M W (m + m') w) = f.hom _ + f.hom _
        rw [map_add (tmulHom A M W), AddMonoidHom.add_apply]
        exact map_add f.hom _ _
      map_smul' := fun a m => LinearMap.ext fun w =>
        congrArg f.hom (tmulHom_balanced m a.unop w) }
  invFun g := ModuleCat.ofHom
    (X := BalancedTensorProduct A M W) (Y := N)
    { toFun := lift (AddMonoidHom.mk' (fun m => LinearMap.toAddMonoidHom (show W →ₗ[Bᵐᵒᵖ] N from g.hom m))
          fun m m' => AddMonoidHom.ext fun w => LinearMap.congr_fun (map_add g.hom m m') w)
        fun m a w => LinearMap.congr_fun (map_smul g.hom (op a) m) w
      map_add' := map_add _
      map_smul' := fun b z => by
        induction z using tmul_induction with
        | zero => simp
        | tmul m w => exact map_smul (show W →ₗ[Bᵐᵒᵖ] N from g.hom m) b w
        | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply] }
  left_inv f := ModuleCat.hom_ext (LinearMap.ext fun z => by
    induction z using tmul_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul m w => rfl
    | add z z' hz hz' => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
        (map_add _ _ _).symm))
  right_inv g := ModuleCat.hom_ext (LinearMap.ext fun m => LinearMap.ext fun w => rfl)

/-- Tensoring with `W` is left adjoint to the homomorphisms out of `W`. -/
def tensorHomAdjunction : tensorFunctor A B W ⊣ homFunctor A B W :=
  Adjunction.mkOfHomEquiv
    { homEquiv := tensorHomEquiv A B W
      homEquiv_naturality_left_symm := fun f g => ModuleCat.hom_ext (LinearMap.ext fun z => by
        induction z using tmul_induction with
        | zero => exact (map_zero _).trans (map_zero _).symm
        | tmul m w => rfl
        | add z z' hz hz' => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
            (map_add _ _ _).symm))
      homEquiv_naturality_right := fun f g => rfl }

instance : (tensorFunctor A B W).IsLeftAdjoint :=
  (tensorHomAdjunction A B W).isLeftAdjoint

instance : (tensorFunctor A B W).Additive where
  map_add {M M' f g} := ModuleCat.hom_ext (LinearMap.ext fun z => by
    induction z using tmul_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul m w =>
      show tmulHom A M' W (f.hom m + g.hom m) w = tmulHom A M' W (f.hom m) w + tmulHom A M' W (g.hom m) w
      simp
    | add z z' hz hz' => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
        (map_add _ _ _).symm))

variable {A B W}

/-- Tensoring with a bimodule that is projective over `B` keeps projectives. -/
theorem preservesProjectiveObjects_tensorFunctor [Module.Projective Bᵐᵒᵖ W] :
    (tensorFunctor A B W).PreservesProjectiveObjects := by
  have : (homFunctor A B W).PreservesEpimorphisms := ⟨fun {N N'} f hf => by
    rw [ModuleCat.epi_iff_surjective] at hf ⊢
    intro g
    obtain ⟨h, hh⟩ := Module.projective_lifting_property f.hom g hf
    exact ⟨h, hh⟩⟩
  exact Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (tensorHomAdjunction A B W)

/-- Tensoring with a bimodule that is projective over `A` is exact. -/
theorem preservesFiniteLimits_tensorFunctor [Module.Projective A W] :
    Limits.PreservesFiniteLimits (tensorFunctor A B W) := by
  have h : (∀ S : ShortComplex (ModuleCat.{u} Aᵐᵒᵖ), S.ShortExact →
      (S.map (tensorFunctor A B W)).Exact ∧ Mono ((tensorFunctor A B W).map S.f)) ↔
      Limits.PreservesFiniteLimits (tensorFunctor A B W) :=
    (Functor.preservesFiniteLimits_tfae (tensorFunctor A B W)).out 0 3
  refine h.1 fun S hS => ⟨?_, ?_⟩
  · have := hS.epi_g
    exact (S.map (tensorFunctor A B W)).exact_of_g_is_cokernel
      (Limits.CokernelCofork.mapIsColimit _ hS.gIsCokernel (tensorFunctor A B W))
  · exact (ModuleCat.mono_iff_injective _).2 (injective_map_of_projective_right
      ((ModuleCat.mono_iff_injective S.f).1 hS.mono_f))

variable (W) in
/-- The resolutions of a module without higher `Tor` with `W` stay exact. -/
theorem isLeftAdapted_tensorFunctor {M : ModuleCat.{u} Aᵐᵒᵖ} (h : IsTorAcyclic A M W) :
    IsLeftAdapted (tensorFunctor A B W) M := fun n => by
  induction n generalizing M with
  | zero => trivial
  | succ n ih =>
    intro S hS hP ⟨e⟩
    have hf : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
    have hg : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
    have hfg : Function.Exact S.f.hom S.g.hom :=
      LinearMap.exact_iff.2 hS.exact.moduleCat_range_eq_ker.symm
    have : Module.Projective Aᵐᵒᵖ S.X₂ :=
      (IsProjective.iff_projective (R := Aᵐᵒᵖ) S.X₂).2 hP
    have h₃ : IsTorAcyclic A S.X₃ W := fun j => (h j).congr_left e.symm.toLinearEquiv
    refine ⟨(ModuleCat.mono_iff_injective _).2 ?_, ih fun j => ?_⟩
    · exact (torOneVanishes_iff_left hf hfg hg).1 (h₃ 0)
    · exact (torVanishes_succ_iff_left hf hfg hg j).1 (h₃ (j + 1))

/-- Orthogonality against `Hom_B(W, N)` is orthogonality of `M ⊗ W` against `N`. -/
theorem isExtOrthogonal_tensor_iff [Module.Projective Bᵐᵒᵖ W] {M : ModuleCat.{u} Aᵐᵒᵖ}
    (h : IsTorAcyclic A M W) (N : ModuleCat.{u} Bᵐᵒᵖ) :
    IsExtOrthogonal ((tensorFunctor A B W).obj M) N ↔
      IsExtOrthogonal M ((homFunctor A B W).obj N) :=
  haveI := preservesProjectiveObjects_tensorFunctor (A := A) (B := B) (W := W)
  isExtOrthogonal_iff_of_adjunction (tensorHomAdjunction A B W) (isLeftAdapted_tensorFunctor W h) N

end FloerLinks.Webster

end
