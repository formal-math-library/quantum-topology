import Canon.Lemmas.Algebra.Homology.ExtAlgebraFunctorial
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Transfer
import Canon.Published3.Cohomology.ExtTransfer
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# The transfer of a trace of Hopf algebras

In the proof of finite generation of cohomology a map `j : K → H` of Hopf algebras has a trace, a
natural way to turn `K`-linear maps of `H`-modules into `H`-linear maps, and the trace gives a
transfer from the cohomology of `K` to that of `H`.  This is the transfer between groups `Ext` of
the restriction of modules, its right adjoint, and the trace of the counit.

## Main definitions and results

* `Published3.Links.TraceTransfer.natTrans`: the trace of the counit.
* `Published3.Links.TraceTransfer.transfer_eq_extTransfer`,
  `Published3.Links.TraceTransfer.transferLinear_eq_extTransfer`: the transfers agree.
* `Published3.Links.TraceTransfer.isExact_of_adjunction`: every right adjoint of the restriction is
  linear and exact, for instance the coextension of modules.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits Bialgebra GarsideBaxter.FiniteGeneration
open scoped ModuleCat

namespace Published3.Links.TraceTransfer

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]
  {j : K →ₐc[k] H} {G : ModuleCat.{u} K ⥤ ModuleCat.{u} H} (adj : restrictFunctor j ⊣ G)
  (T : HomTrace j)

/-- The trace of the counit. -/
def natTrans : restrictFunctor j ⋙ G ⟶ 𝟭 (ModuleCat.{u} H) where
  app W := T.tr (adj.counit.app ((restrictFunctor j).obj W))
  naturality _ _ b := (T.tr_map_comp _ _).symm.trans
    ((congrArg T.tr (adj.counit_naturality ((restrictFunctor j).map b))).trans (T.tr_comp_map _ b))

/-- The trace of a map is obtained from its adjoint and the trace of the counit. -/
theorem unit_map_natTrans {V W : ModuleCat.{u} H}
    (f : (restrictFunctor j).obj V ⟶ (restrictFunctor j).obj W) :
    adj.unit.app V ≫ G.map f ≫ (natTrans adj T).app W = T.tr f := by
  rw [natTrans, ← T.tr_map_comp, ← T.tr_map_comp]
  refine congrArg T.tr ((congrArg _ (adj.counit_naturality f)).trans ?_)
  exact adj.left_triangle_components_assoc V f

variable (hproj : ∀ P : ModuleCat.{u} H, Projective P → Projective ((restrictFunctor j).obj P))

include adj hproj in
/-- If the restriction preserves projective modules, its right adjoints are linear and exact. -/
theorem isExact_of_adjunction :
    ∃ _ : G.Additive, G.Linear k ∧ PreservesFiniteColimits G := by
  have hG : G.Additive := adj.right_adjoint_additive
  have : PreservesFiniteLimits G := adj.rightAdjoint_preservesLimits.{0, 0}.preservesFiniteLimits
  have : (restrictFunctor j).PreservesProjectiveObjects := ⟨hproj _⟩
  have := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects adj
  refine ⟨hG, ⟨fun f r => (adj.homEquiv _ _).symm.injective ?_⟩,
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS => ?_⟩
  · rw [adj.homEquiv_counit, adj.homEquiv_counit, adj.counit_naturality, Functor.map_smul,
      Linear.smul_comp, adj.counit_naturality, Linear.comp_smul]
  · have := hS.epi_g
    exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 inferInstance S hS).1,
      inferInstance⟩

variable [FiniteDimensional k H] [G.Additive] [G.Linear k] [PreservesFiniteColimits G]

/-- **The transfer of a trace.**  It is the transfer between groups `Ext` for the restriction of
modules along `j`, a right adjoint, and the trace of the counit.  The restriction of the trivial
module of `H` is identified with the trivial module of `K`. -/
theorem transfer_eq_extTransfer {W : ModuleCat.{u} H} {n : ℕ}
    (y : Ext.{u} (trivialModule k K) ((restrictFunctor j).obj W) n) :
    T.transfer hproj y = extTransfer k adj (natTrans adj T) (trivialModule k H) W n
      ((Ext.mk₀ (comapTrivialIso j).hom).comp y (zero_add n)) := by
  have : PreservesFiniteLimits G := adj.rightAdjoint_preservesLimits.{0, 0}.preservesFiniteLimits
  obtain ⟨Ω, e, he⟩ := IsSyzygyClass.exists_of_degree (k := k) (H := H) n
  obtain ⟨z, rfl⟩ := (he.comap j hproj).exists_comp_eq _ (add_zero n) y
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  refine (T.transfer_eq hproj he f).trans ?_
  have hy : (Ext.mk₀ (comapTrivialIso j).hom).comp ((restrictClass j e).comp (Ext.mk₀ f)
      (add_zero n)) (zero_add n) =
        (e.mapExactFunctor (restrictFunctor j)).comp (Ext.mk₀ f) (add_zero n) := by
    rw [← Ext.comp_assoc_of_third_deg_zero, restrictClass, Ext.mk₀_comp_mk₀_assoc,
      Iso.hom_inv_id, Ext.mk₀_id_comp]
  have hu : (Ext.mk₀ (adj.unit.app (trivialModule k H))).comp
      ((e.mapExactFunctor (restrictFunctor j)).mapExactFunctor G) (zero_add n) =
        e.comp (Ext.mk₀ (adj.unit.app Ω)) (add_zero n) := by
    have := comp_preservesFiniteLimits (restrictFunctor j) G
    have := comp_preservesFiniteColimits (restrictFunctor j) G
    have h := Ext.mapExactFunctor_natTrans adj.unit e
    rw [Ext.mapExactFunctor_id, Ext.mapExactFunctor_comp_functor] at h
    exact h.symm
  refine Eq.trans ?_ (congrArg (extTransfer k adj (natTrans adj T) (trivialModule k H) W n)
    hy).symm
  show _ = ((Ext.mk₀ (adj.unit.app (trivialModule k H))).comp
    (((e.mapExactFunctor (restrictFunctor j)).comp (Ext.mk₀ f) (add_zero n)).mapExactFunctor G)
      (zero_add n)).comp (Ext.mk₀ ((natTrans adj T).app W)) (add_zero n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hu,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, unit_map_natTrans]

/-- The transfer of a trace as a linear map. -/
theorem transferLinear_eq_extTransfer (W : ModuleCat.{u} H) (n : ℕ) :
    T.transferLinear hproj W n = extTransfer k adj (natTrans adj T) (trivialModule k H) W n ∘ₗ
      (Ext.mk₀ (comapTrivialIso j).hom).precompOfLinear k _ (zero_add n) :=
  LinearMap.ext fun y => transfer_eq_extTransfer adj T hproj y

end Published3.Links.TraceTransfer
