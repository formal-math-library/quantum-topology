import Canon.LanglandsStatement.GysinMap
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# The Gysin map of an isomorphism in dimension zero

Between schemes of dimension zero an isomorphism `O_Y ≅ i_* O_X` gives a bijective Gysin map when
the direct image `i_*` is an equivalence: extensions go bijectively along both.

## Main results

* `LanglandsStatement.isFundamentalClass_mk₀_of_isIso`
-/

universe u

noncomputable section

namespace LanglandsStatement

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry DerivedGeometry
open ClassicalLanglands TopologicalSpace

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

/-- In dimension zero the retraction onto the part of dimension zero is invertible. -/
theorem isIso_structureModuleRetraction_zero (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [SmoothOfRelativeDimension 0 X.hom] : IsIso (structureModuleRetraction X 0) := by
  have := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X 0)
  have h : structureModuleRetraction X 0 ≫
      sectionsSupportedInι (structureModule X) (dimensionLocus X 0) = 𝟙 _ :=
    Eq.trans (b := dimensionProjection X 0) (structureEnd_ext X fun U s => rfl)
      ((Finset.sum_singleton (dimensionProjection X) 0).symm.trans
        (sum_dimensionProjection X fun m hm =>
          dimensionLocus_eq_bot X 0 fun e => hm (Finset.mem_singleton.2 e)))
  exact IsIso.of_isIso_fac_right h

variable [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [SmoothOfRelativeDimension 0 X.hom] [SmoothOfRelativeDimension 0 Y.hom] {i : X ⟶ Y}
  [PreservesFiniteLimits (pushforwardDModule i)] [PreservesFiniteColimits (pushforwardDModule i)]

/-- An isomorphism `O_Y ≅ i_* O_X` is a fundamental class when `i_*` is an equivalence between
D-modules on schemes of dimension zero. -/
theorem isFundamentalClass_mk₀_of_isIso [(pushforwardDModule i).IsEquivalence]
    (g : structureModule Y ⟶ (pushforwardDModule i).obj (structureModule X)) [IsIso g] :
    IsFundamentalClass (Ext.mk₀ g) := by
  intro e M
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  let F := pushforwardDModule i
  let φ : ∀ p, structureModuleOfDim Y p ⟶ F.obj (structureModuleOfDim X p) := fun p =>
    sectionsSupportedInι (structureModule Y) (dimensionLocus Y p) ≫ g ≫
      F.map (structureModuleRetraction X p)
  have hφ : ∀ p, IsIso (φ p) := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · have := isIso_sectionsSupportedInι (structureModule Y) (dimensionLocus_eq_top Y 0)
      have := isIso_structureModuleRetraction_zero X
      infer_instance
    · exact (isZero_sectionsSupportedIn _ (dimensionLocus_eq_bot Y 0 hp)).isIso
        (F.map_isZero (isZero_sectionsSupportedIn _ (dimensionLocus_eq_bot X 0 hp))) (φ p)
  have hclass : ∀ p, gysinClassPart (Ext.mk₀ g) p p = Ext.mk₀ (φ p) := fun p => by
    simp only [gysinClassPart, Ext.mk₀_comp_mk₀, φ, F]
  let T : ∀ (p : ℕ) (m : { m : ℕ // (m : ℤ) = (p : ℤ) + e }),
      Ext (structureModuleOfDim X p) M m.1 → Ext (structureModuleOfDim Y p) (F.obj M) m.1 :=
    fun p m y => (Ext.mk₀ (φ p)).comp (F.mapExtAddHom _ M m.1 y) (zero_add m.1)
  have hT : ∀ p m, Function.Bijective (T p m) := fun p m => by
    have := hφ p
    let f : Ext (F.obj (structureModuleOfDim X p)) (F.obj M) m.1 →
        Ext (structureModuleOfDim Y p) (F.obj M) m.1 :=
      fun c => (Ext.mk₀ (φ p)).comp c (zero_add m.1)
    let f' : Ext (structureModuleOfDim Y p) (F.obj M) m.1 →
        Ext (F.obj (structureModuleOfDim X p)) (F.obj M) m.1 :=
      fun c => (Ext.mk₀ (inv (φ p))).comp c (zero_add m.1)
    have hf : Function.Bijective f := Function.bijective_iff_has_inverse.2
      ⟨f', fun c => by simp [f, f', Ext.mk₀_comp_mk₀_assoc],
        fun c => by simp [f, f', Ext.mk₀_comp_mk₀_assoc]⟩
    exact hf.comp
      (F.mapExt_bijective_of_preservesInjectiveObjects (structureModuleOfDim X p) M m.1)
  have hpart : ∀ (p : ℕ) (x : (pointPushforward X e).obj M)
      (m : { m : ℕ // (m : ℤ) = (p : ℤ) + e }),
      ((gysinMap (Ext.mk₀ g) e).app M).hom x p m = T p m (x p m) := by
    intro p x m
    have h : ((gysinMap (Ext.mk₀ g) e).app M).hom x p m =
        (gysinClassPart (Ext.mk₀ g) p p).comp (F.mapExtAddHom _ M m.1 (x p m))
          (zero_add m.1) := by
      change gysinPart (Ext.mk₀ g) e p M x m = _
      simp only [gysinPart, dif_pos (Nat.zero_le p), gysinInDegree]
      rfl
    exact h.trans (congrArg (fun c => Ext.comp c _ (zero_add m.1)) (hclass p))
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · exact funext fun p => funext fun m => (hT p m).1
      ((hpart p x m).symm.trans ((congrFun (congrFun hxy p) m).trans (hpart p y m)))
  · exact ⟨fun p m => ((hT p m).2 (z p m)).choose, funext fun p => funext fun m =>
      (hpart p _ m).trans ((hT p m).2 (z p m)).choose_spec⟩

end LanglandsStatement
