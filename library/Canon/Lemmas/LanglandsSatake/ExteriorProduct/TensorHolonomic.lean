import Canon.Lemmas.LanglandsSatake.ExteriorProduct.DiagonalGrowth
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorAffineSections
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorSupport

/-!
# The tensor product over the functions of two holonomic modules

On a smooth scheme over a field of characteristic zero the tensor product over the functions of two
D-modules, the bidifferential operators tensored with the module of pairs, is holonomic if both
modules are: on a chart with coordinates its sections are a quotient of the tensor product over the
field of the sections, restricted to the diagonal.

## Main results

* `LanglandsSatake.hasCharDimLE_of_leibnizPairing`
* `LanglandsSatake.isHolonomicDModule_tensor`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- On a chart, sections spanned by a pairing of those of two holonomic modules which is linear
over the functions in both and satisfies the Leibniz rule have small characteristic variety. -/
theorem hasCharDimLE_of_leibnizPairing {T : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N)
    (b : dSections M U →+ dSections N U →+ dSections T U)
    (hl : ∀ f m m', b (mulOn X U f • m) m' = mulOn X U f • b m m')
    (hr : ∀ f m m', b m (mulOn X U f • m') = mulOn X U f • b m m')
    (hop : ∀ i m m', (differentialFrameOn X hU c).op i • b m m' =
      b ((differentialFrameOn X hU c).op i • m) m' + b m ((differentialFrameOn X hU c).op i • m'))
    (hspan : AddSubmonoid.closure (Set.range fun p : dSections M U × dSections N U => b p.1 p.2) =
      ⊤) : (differentialFrameOn X hU c).HasCharDimLE (dSections T U) n := by
  have := finiteType_sections (X := X) hU
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k Γ(X.left, U)).FG)
  have hg : Algebra.adjoin k (Set.range fun l : Fin s.card => (s.equivFin.symm l).1) = ⊤ := by
    rw [Set.range_comp' Subtype.val, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    exact hs
  let := Module.compHom (dSections M U) (algebraMap k (differentialOperatorsOn X U))
  let := Module.compHom (dSections N U) (algebraMap k (differentialOperatorsOn X U))
  let := Module.compHom (dSections T U) (algebraMap k (differentialOperatorsOn X U))
  have : IsScalarTower k (differentialOperatorsOn X U) (dSections M U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (differentialOperatorsOn X U) (dSections N U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (differentialOperatorsOn X U) (dSections T U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hsc : ∀ r : k, algebraMap k (differentialOperatorsOn X U) r =
      mulOn X U (algebraMap k Γ(X.left, U) r) := fun r => (mulOn_algebraMap U r).symm
  let β : dSections M U →ₗ[k] dSections N U →ₗ[k] dSections T U :=
    LinearMap.mk₂ k (fun a a' => b a a') (fun a a' a'' => DFunLike.congr_fun (map_add b a a') a'')
      (fun r a a' => by
        exact (congrArg (fun P : differentialOperatorsOn X U => b (P • a) a') (hsc r)).trans
          ((hl _ a a').trans (congrArg (fun P : differentialOperatorsOn X U => P • b a a')
            (hsc r).symm)))
      (fun a a' a'' => map_add (b a) a' a'')
      fun r a a' => by
        exact (congrArg (fun P : differentialOperatorsOn X U => b a (P • a')) (hsc r)).trans
          ((hr _ a a').trans (congrArg (fun P : differentialOperatorsOn X U => P • b a a')
            (hsc r).symm))
  refine hasCharDimLE_of_diagonalQuotient (differentialFrameOn_coeff_algebraMap hU c) c.coord
    (fun i j => c.deriv_coord i j) hg ((isHolonomicDModule_iff.1 hM).2 ⟨U, hU⟩ n c)
    ((isHolonomicDModule_iff.1 hN).2 ⟨U, hU⟩ n c) (TensorProduct.lift β) (fun z => ?_)
    (fun f a a' => ?_) (fun f a a' => ?_) hop
  · have hz : z ∈ AddSubmonoid.closure
        (Set.range fun p : dSections M U × dSections N U => b p.1 p.2) :=
      hspan.symm ▸ AddSubmonoid.mem_top _
    induction hz using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨⟨a, a'⟩, rfl⟩ := hy
      exact ⟨a ⊗ₜ a', rfl⟩
    | zero => exact ⟨0, map_zero _⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨a', rfl⟩ := hy'
      exact ⟨a + a', map_add _ a a'⟩
  · exact (congrArg (fun P : differentialOperatorsOn X U => b (P • a) a')
      (coe_differentialFrameOn_coeff X hU c f)).trans ((hl f a a').trans
        (congrArg (fun P : differentialOperatorsOn X U => P • b a a')
          (coe_differentialFrameOn_coeff X hU c f).symm))
  · exact (congrArg (fun P : differentialOperatorsOn X U => b a (P • a'))
      (coe_differentialFrameOn_coeff X hU c f)).trans ((hr f a a').trans
        (congrArg (fun P : differentialOperatorsOn X U => P • b a a')
          (coe_differentialFrameOn_coeff X hU c f).symm))

/-- **The tensor product over the functions of two holonomic modules is holonomic.** -/
theorem isHolonomicDModule_tensor (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) :
    IsHolonomicDModule ((bidifferentialBimodule X).sheafTensorOnSheaves.obj
      (externalModuleOfPair M N)) := by
  have hd : ∀ x : X.left, ∃ (U : X.left.affineOpens) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, U.1) (Fin n)), x ∈ U.1 ∧
        (differentialFrameOn X U.2 c).HasCharDimLE (dSections (tensorOverFunctions M N) U.1) n := by
    intro x
    obtain ⟨n, U, -, hx, hU, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
    refine ⟨⟨U, hU⟩, n, c, hx, hasCharDimLE_of_leibnizPairing M N hU c hM hN
      (T := tensorOverFunctions M N) (sectionTensor M N U) sectionTensor_functionSMul_left
      sectionTensor_functionSMul_right
      (fun i => operatorSMul_sectionTensor_of_isVectorField (isVectorField_op hU c i))
      (eq_top_iff.2 fun z _ => ?_)⟩
    obtain ⟨w, rfl⟩ := (bijective_tensorSectionLift hM.1.1 hN.1.1 hU).2 z
    induction w using TensorProduct.induction_on with
    | zero => exact Eq.mpr (congrArg (· ∈ _) (map_zero _)) (zero_mem _)
    | tmul a a' => exact AddSubmonoid.subset_closure ⟨(a, a'), rfl⟩
    | add a a' ha ha' =>
      exact Eq.mpr (congrArg (· ∈ _) (map_add _ a a')) (add_mem (ha trivial) (ha' trivial))
  exact isHolonomicDModule_of_forall_exists ⟨isQuasicoherentDModule_tensor hM.1.1 hN.1.1,
    fun x => by
      obtain ⟨U, n, c, hx, h⟩ := hd x
      exact ⟨U.1, hx, U.2, h.1⟩⟩ hd

end LanglandsSatake

end
