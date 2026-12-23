import Canon.LanglandsSatake.DeltaSystem
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointModules
import Canon.Lemmas.LanglandsSatake.Fibre.DimensionRegrading
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyLevel

/-!
# The cohomology of the delta module at the base point

The total de Rham pushforward to the point of the structure module of a point is a line and so, by
the Gysin map of the fundamental class of a rational point `e` of a smooth `X`, is that of
`e_* O`.  Hence, for fundamental classes, the cohomology of the delta module at the base point is a
line: the unit of the monoidal structure on cohomology has an element spanning it.

## Main results

* `LanglandsSatake.exists_bijective_smul_of_point`: at a rational point.
* `LanglandsSatake.exists_bijective_smul_cohomology_of_delta`: the cohomology of delta.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

/-- A bijective linear map carries a spanning element to a spanning element. -/
theorem exists_bijective_smul_of_linearMap {K V W : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (hf : Function.Bijective f)
    (h : ∃ v : V, Function.Bijective fun r : K => r • v) :
    ∃ w : W, Function.Bijective fun r : K => r • w := by
  obtain ⟨v, hv⟩ := h
  refine ⟨f v, ?_⟩
  convert hf.comp hv using 1
  funext r
  exact (map_smul f r v).symm

variable {k : Type u} [Field k] [CharZero k]

/-- Lines of total pushforwards pass along isomorphisms. -/
theorem exists_bijective_smul_totalPointPushforward_of_iso
    {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (i : M ≅ N)
    (h : ∃ z : (totalPointPushforward Y).obj M, Function.Bijective fun r : k => r • z) :
    ∃ z : (totalPointPushforward Y).obj N, Function.Bijective fun r : k => r • z :=
  exists_bijective_smul_of_linearMap ((totalPointPushforward Y).map i.hom).hom
    ((ConcreteCategory.isIso_iff_bijective ((totalPointPushforward Y).map i.hom)).1
      inferInstance) h

section Point

omit [CharZero k] in
/-- The point `Spec k` of the loops is the point. -/
theorem rationalPoint_eq :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) = Point.point k := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- **The classes of the structure module of the point form a line.** -/
theorem exists_bijective_smul_structureModule_point {pt : Over (Spec (CommRingCat.of k))}
    [Smooth pt.hom] (hpt : pt = Point.point k) :
    ∃ z : (totalPointPushforward pt).obj (structureModule pt),
      Function.Bijective fun r : k => r • z := by
  subst hpt
  let O := structureModule (Point.point k)
  let E := fun p => Ext O O p
  have hl : Function.Bijective fun r : k => r • DirectSum.lof k ℕ E 0 (Ext.mk₀ (𝟙 O)) := by
    refine ⟨fun r r' h => ?_, fun x => ?_⟩
    · have h0 := congrArg (DirectSum.component k ℕ E 0) h
      simp only [map_smul, DirectSum.component.lof_self] at h0
      by_contra hne
      refine one_ne_zero (α := k) (Point.algebraMap_top_bijective.1 ?_)
      rw [map_one, map_zero]
      have h1 : (r - r') • 𝟙 O = 0 := by
        refine (Ext.mk₀_bijective O O).1 ?_
        rw [Ext.mk₀_smul, Ext.mk₀_zero, sub_smul, h0, sub_self]
      exact congrArg Point.sectionOfHom ((smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne))
    · obtain ⟨f, hf⟩ := (Ext.mk₀_bijective O O).2 (DirectSum.component k ℕ E 0 x)
      obtain ⟨c, rfl⟩ := Point.exists_eq_smul_id f
      refine ⟨c, DirectSum.ext_component k fun p => ?_⟩
      cases p with
      | zero =>
        refine Eq.trans ?_ hf
        rw [map_smul, DirectSum.component.lof_self, Ext.mk₀_smul]
      | succ p =>
        have := Abelian.Ext.subsingleton_of_projective O O p
        exact Subsingleton.elim (α := Ext O O (p + 1)) _ _
  have : QuasiCompact (Point.point k).hom := inferInstanceAs (QuasiCompact (𝟙 _))
  refine ⟨(classesEquiv (Point.point k) O).symm (DirectSum.lof k ℕ E 0 (Ext.mk₀ (𝟙 O))), ?_⟩
  convert (classesEquiv (Point.point k) O).symm.bijective.comp hl using 1
  funext r
  simp

variable [IsAlgClosed k] {pt X : Over (Spec (CommRingCat.of k))} [Smooth pt.hom] [Smooth X.hom]
  [QuasiCompact X.hom] (hpt : pt = Point.point k) (e : pt ⟶ X) [IsClosedImmersion e.left]
  [PreservesFiniteLimits (pushforwardDModule e)] [PreservesFiniteColimits (pushforwardDModule e)]

include hpt in
/-- **The total pushforward of a point module is a line.** -/
theorem exists_bijective_smul_of_point :
    ∃ z : (totalPointPushforward X).obj ((pushforwardDModule e).obj (structureModule pt)),
      Function.Bijective fun r : k => r • z := by
  obtain ⟨z, hz⟩ := exists_bijective_smul_structureModule_point hpt
  subst hpt
  have : QuasiCompact (Point.point k).hom := inferInstanceAs (QuasiCompact (𝟙 _))
  have : SmoothOfRelativeDimension 0 (Point.point k).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  let x₀ : (Point.point k).left := Classical.arbitrary _
  obtain ⟨c, hx₀⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (Opens.mem_top (e.left x₀)))
  obtain ⟨γ, hγ⟩ := exists_isFundamentalClass (c := c) e fun n x hx => by
    obtain rfl : n = 0 := dimensionLocus_unique hx
      ((dimensionLocus_eq_top_of_smoothOfRelativeDimension 0).ge trivial)
    rw [Subsingleton.elim x x₀, zero_add]
    exact hx₀
  have := isIso_totalGysinMap hγ
  let g := ((totalGysinMap γ).app (structureModule (Point.point k))).hom
  have hg : Function.Bijective g :=
    (ConcreteCategory.isIso_iff_bijective ((totalGysinMap γ).app _)).1 inferInstance
  refine ⟨g z, ?_⟩
  exact (funext fun r => (map_smul g r z).symm : (fun r : k => r • g z) = g ∘ fun r : k => r • z) ▸
    hg.comp hz

end Point

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_rationalPoint

variable [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H)

omit [CharZero k] [IsAlgClosed k] in
/-- A rational point of a separated scheme is closed. -/
theorem isClosedImmersion_rationalPoint {Y : Over (Spec (CommRingCat.of k))}
    [IsSeparated Y.hom] (e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ Y) :
    IsClosedImmersion e.left := by
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    infer_instance
  have : IsClosedImmersion (e.left ≫ Y.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k))))
  exact IsClosedImmersion.of_comp e.left Y.hom

variable (P : HopfAlgebra.BorelTorus k H X)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- **The cohomology of the delta module at the base point is a line.** -/
theorem exists_bijective_smul_cohomology_of_delta (hγ : ∀ n, IsFundamentalClass (γ n))
    {A : ρ.SatakeCategory P} (hA : IsDeltaAtBasePoint ρ P A) :
    ∃ u : (ρ.cohomology P γ).obj A, Function.Bijective fun r : k => r • u := by
  obtain ⟨n₀, h⟩ := hA
  let n := max n₀ (StableSystem.start A.obj)
  have hn : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n := le_max_right _ _
  have hi : Nonempty (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n ≅
      (pushforwardDModule (ρ.loopPoint (K := k) n 1)).obj (structureModule _)) :=
    h n (le_max_left _ _)
  obtain ⟨i⟩ := hi
  have : IsClosedImmersion (ρ.loopPoint (K := k) n 1).left := isClosedImmersion_rationalPoint _
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
    (ρ.loopPoint (K := k) n 1)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion
    (ρ.loopPoint (K := k) n 1)
  exact exists_bijective_smul_of_linearMap (cohomologyLevel γ A hn)
    (bijective_cohomologyLevel P ρ γ hγ A hn)
    (exists_bijective_smul_totalPointPushforward_of_iso i.symm
      (exists_bijective_smul_of_point rationalPoint_eq (ρ.loopPoint (K := k) n 1)))

end LanglandsSatake

end
