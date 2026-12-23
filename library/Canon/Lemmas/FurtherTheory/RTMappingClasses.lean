/-
Mapping cylinders of closed surfaces without marked points in a graph functor.
-/
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.PlainMappingCylinder
import Canon.Lemmas.DefectTQFT.RT.CylinderUnique
import Canon.Surface.MappingClassGroup
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Mapping cylinders of surfaces without marked points

In a symmetric monoidal functor on decorated cobordisms the mapping cylinder of a diffeomorphism
of surfaces without marked points acts by an isomorphism, cylinders compose up to a non-zero
scalar, and a diffeomorphism isotopic to the identity acts trivially.

## Main results

* `FurtherTheory.RTMappingClasses.exists_smul_reweight`: the weight acts by non-zero scalars.
* `FurtherTheory.RTMappingClasses.exists_smul_comp`: composites of cylinders.
* `FurtherTheory.RTMappingClasses.isIso_map`: cylinders act by isomorphisms.
* `FurtherTheory.RTMappingClasses.map_eq_id_of_isotopic`: invariance under isotopy.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace FurtherTheory.RTMappingClasses

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {R S T : DecoratedSurface C}

/-- A bordism between surfaces without marked points has no ribbons to move: equivalent bordisms
of one weight are diffeomorphic decorated cobordisms. -/
theorem isDiffeomorphic_plain (hS : S.marks = ∅) (hT : T.marks = ∅)
    {W W' : BordismB S.surface T.surface} (h : W.Equiv W') (n : ℤ) :
    (DecoratedCobordism.plain hS hT W n).IsDiffeomorphic (.plain hS hT W' n) := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ, hψ, ?_, rfl⟩
  change (CobordismGraph.withoutRibbons hS hT W).figure.map ψ =
    (CobordismGraph.withoutRibbons hS hT W').figure
  rw [CobordismGraph.figure_withoutRibbons, CobordismGraph.figure_withoutRibbons]
  exact Prod.ext (Set.image_empty _) (Set.image_empty _)

/-- The cylinder with one end read through a diffeomorphism is a mapping cylinder of it. -/
theorem isMappingCylinder_plain (hS : S.marks = ∅) (hT : T.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    (DecoratedCobordism.plain hS hT
      ((BordismB.cylinder T.surface).relabelIn f hf) 0).IsMappingCylinder f :=
  DecoratedCobordism.isMappingCylinder_plainRelabel hS hT f hf

variable (hZ : IsGraphFunctor obj map μ ε)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An endomorphism of the space of the empty surface is a multiple of the identity. -/
theorem exists_eq_smul_id (ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty)
    (e : obj DecoratedSurface.empty ⟶ obj DecoratedSurface.empty) :
    ∃ c : k, e = c • 𝟙 (obj DecoratedSurface.empty) := by
  have hline : ∀ q : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k),
      q = q.hom (1 : k) • 𝟙 (𝟙_ (ModuleCat.{w} k)) := fun q =>
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
      exact (mul_one _).symm))
  exact ⟨_, by
    simpa using congrArg (fun q => ε.inv ≫ q ≫ ε.hom) (hline (ε.hom ≫ e ≫ ε.inv))⟩

include hZ

/-- Mapping cylinders of one diffeomorphism have one linear map. -/
theorem map_eq {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {A B : DecoratedCobordism S T} (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder f) :
    map A = map B :=
  hZ.map_congr A B (DefectTQFT.RTCylinder.isDiffeomorphic hA hB)

/-- Raising the weight by `j` multiplies by the scalar of the empty cobordism of weight `j`: a
cobordism is its disjoint union with the empty cylinder, read through the unitors. -/
theorem map_addWeight {I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    (hI : I.IsMappingCylinder (Diffeomorph.refl _ _ _)) {j : ℤ} {c : k}
    (hc : map ⟨I.toBordismB, I.graph, j⟩ = c • 𝟙 (obj DecoratedSurface.empty))
    (M : DecoratedCobordism S T) :
    map ⟨M.toBordismB, M.graph, M.weight + j⟩ = c • map M := by
  obtain ⟨U, -, hU⟩ := DecoratedCobordism.exists_isDisjointUnion M I
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty T)
  obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty S)
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing U A
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing B M
  obtain ⟨φ, hφ, hφf, hφw⟩ := (cobordismLaws C).empty_natural M I U A B X Y hI hU hA hB hX hY
  obtain ⟨ψ, hψ, hψ₁, hψ₂, hwU⟩ := hU
  obtain ⟨-, -, -, hwI⟩ := hI
  obtain ⟨a₁, a₂, hga, hsa, hfa₁, hfa₂, α, hα, hwX⟩ := hX
  obtain ⟨b₁, b₂, hgb, hsb, hfb₁, hfb₂, β, hβ, hwY⟩ := hY
  let M' : DecoratedCobordism S T := ⟨M.toBordismB, M.graph, M.weight + j⟩
  let I' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := ⟨I.toBordismB, I.graph, j⟩
  let U' : DecoratedCobordism (S.sum DecoratedSurface.empty) (T.sum DecoratedSurface.empty) :=
    ⟨U.toBordismB, U.graph, M.weight + j⟩
  let X' : DecoratedCobordism (S.sum DecoratedSurface.empty) T :=
    ⟨X.toBordismB, X.graph, X.weight + j⟩
  let Y' : DecoratedCobordism (S.sum DecoratedSurface.empty) T :=
    ⟨Y.toBordismB, Y.graph, Y.weight + j⟩
  have hX' : U'.IsGluing A X' := by
    refine ⟨a₁, a₂, hga, hsa, hfa₁, hfa₂, α, hα, ?_⟩
    simp only [U', X']
    rw [hwX, hwU, hwI]
    ring
  have hY' : B.IsGluing M' Y' := by
    refine ⟨b₁, b₂, hgb, hsb, hfb₁, hfb₂, β, hβ, ?_⟩
    simp only [M', Y']
    rw [hwY]
    ring
  have hXY : map U' ≫ map A = map B ≫ map M' := by
    rw [← hZ.map_comp _ _ _ hX', ← hZ.map_comp _ _ _ hY']
    exact hZ.map_congr X' Y' ⟨φ, hφ, hφf, congrArg (· + j) hφw⟩
  have hAr := hZ.right_unitality T A hA
  have hBr := hZ.right_unitality S B hB
  have hBe : map B = (μ S DecoratedSurface.empty).inv ≫ (obj S ◁ ε.inv) ≫ (ρ_ (obj S)).hom := by
    rw [hBr, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc]
  have hAe : (μ T DecoratedSurface.empty).hom ≫ map A = (obj T ◁ ε.inv) ≫ (ρ_ (obj T)).hom := by
    rw [hAr, whiskerLeft_inv_hom_assoc]
  have : IsIso (map B) := by rw [hBe]; infer_instance
  have hμ := hZ.μ_natural M I' U' ⟨ψ, hψ, hψ₁, hψ₂, rfl⟩
  rw [← cancel_epi (map B), ← hXY, Linear.comp_smul]
  calc map U' ≫ map A
      = (μ S DecoratedSurface.empty).inv ≫ (map M ⊗ₘ map I') ≫
          (μ T DecoratedSurface.empty).hom ≫ map A := by
        rw [← Category.assoc (map M ⊗ₘ _), hμ, Category.assoc, Iso.inv_hom_id_assoc]
    _ = c • (map B ≫ map M) := by
        rw [hc, hAe, MonoidalCategory.tensorHom_def,
          MonoidalLinear.whiskerLeft_smul (R := k), MonoidalCategory.whiskerLeft_id, hBe]
        simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id]
        rw [← whisker_exchange_assoc, rightUnitor_naturality]
        simp only [Category.assoc]

/-- **The weight acts by non-zero scalars.** -/
theorem exists_smul_reweight (j : ℤ) :
    ∃ a : kˣ, ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
      map ⟨M.toBordismB, M.graph, M.weight + j⟩ = (a : k) • map M := by
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl
    (DecoratedSurface.empty : DecoratedSurface C)
  have hwI : I.weight = 0 := hI.choose_spec.2.2
  choose c hc using fun i : ℤ => exists_eq_smul_id ε (map ⟨I.toBordismB, I.graph, i⟩)
  have hinv : ∀ i, c i * c (-i) = 1 := by
    intro i
    have h := map_addWeight hZ hI (hc i) ⟨I.toBordismB, I.graph, -i⟩
    have hI0 : (⟨I.toBordismB, I.graph, -i + i⟩ : DecoratedCobordism DecoratedSurface.empty
        DecoratedSurface.empty) = I := by
      rw [neg_add_cancel, ← hwI]
    rw [hI0, hZ.map_id _ I hI, hc (-i), smul_smul] at h
    have h1 := congrArg (fun q => (ε.hom ≫ q ≫ ε.inv).hom (1 : k)) h
    simpa using h1.symm
  exact ⟨⟨c j, c (-j), hinv j, by rw [mul_comm, hinv]⟩, fun M => map_addWeight hZ hI (hc j) M⟩

/-- **Composites of mapping cylinders**: they are cylinders of the composite up to a non-zero
scalar, the anomaly. -/
theorem exists_smul_comp (hR : R.marks = ∅) (hS : S.marks = ∅) (hT : T.marks = ∅)
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hg : S.surface.orientation.Preserves T.surface.orientation g)
    {A : DecoratedCobordism R S} {B : DecoratedCobordism S T} {Y : DecoratedCobordism R T}
    (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder g)
    (hY : Y.IsMappingCylinder (f.trans g)) : ∃ a : kˣ, map A ≫ map B = (a : k) • map Y := by
  have hfg : R.surface.orientation.Preserves T.surface.orientation (f.trans g) :=
    Manifold.Orientation.Preserves.diffeomorph_trans hf hg
  obtain ⟨X, j₁, j₂, hj⟩ := BordismB.exists_isGluing ((BordismB.cylinder S.surface).relabelIn f hf)
    ((BordismB.cylinder T.surface).relabelIn g hg)
  have heq : X.Equiv ((BordismB.cylinder T.surface).relabelIn (f.trans g) hfg) := by
    refine Hom.mk_eq_mk_iff.1 ?_
    rw [← Hom.mk_comp_mk_eq_of_isGluing hj,
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf),
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder g hg),
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder (f.trans g) hfg)]
    exact Hom.ofDiffeo_comp_ofDiffeo f hf g hg
  let A₀ := DecoratedCobordism.plain hR hS ((BordismB.cylinder S.surface).relabelIn f hf) 0
  let B₀ := DecoratedCobordism.plain hS hT ((BordismB.cylinder T.surface).relabelIn g hg) 0
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  let n : ℤ := A₀.weight + B₀.weight - β.maslovIndexB
    (A₀.toBordismB.pushLagrangian R.lagrangian) S.lagrangian
    (B₀.toBordismB.pullLagrangian T.lagrangian)
  have hglue : A₀.IsGluing B₀ (DecoratedCobordism.plain hR hT X n) := by
    refine ⟨j₁, j₂, hj, ?_, ?_, ?_, β, hβ, rfl⟩
    · simp only [A₀, B₀, DecoratedCobordism.plain, CobordismGraph.support_withoutRibbons,
        Set.image_empty]
      exact (Set.union_self _).symm
    · simp only [A₀, B₀, DecoratedCobordism.plain, CobordismGraph.figure_withoutRibbons,
        BordismFigure.map, Set.image_empty]
      refine (Set.eq_empty_of_forall_notMem fun z hz => ?_).trans ?_
      · exact Set.notMem_empty z hz.1
      · exact ((congrArg₂ (· ∪ ·) (Set.image_empty _) (Set.image_empty _)).trans
          (Set.union_self _)).symm
    · simp only [A₀, B₀, DecoratedCobordism.plain, CobordismGraph.figure_withoutRibbons,
        BordismFigure.map, Set.image_empty]
      exact (Set.union_self _).symm
  obtain ⟨a, ha⟩ := exists_smul_reweight hZ n
  refine ⟨a, ?_⟩
  rw [map_eq hZ hA (isMappingCylinder_plain hR hS f hf),
    map_eq hZ hB (isMappingCylinder_plain hS hT g hg), ← hZ.map_comp _ _ _ hglue,
    hZ.map_congr _ _ (isDiffeomorphic_plain hR hT heq n),
    map_eq hZ hY (isMappingCylinder_plain hR hT (f.trans g) hfg), ← ha]
  rw [show (DecoratedCobordism.plain hR hT ((BordismB.cylinder T.surface).relabelIn (f.trans g) hfg)
    0).weight + n = n from zero_add n]
  rfl

/-- **A mapping cylinder acts by an isomorphism.** -/
theorem isIso_map (hS : S.marks = ∅) (hT : T.marks = ∅)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    {A : DecoratedCobordism S T} (hA : A.IsMappingCylinder f) : IsIso (map A) := by
  have hf' : T.surface.orientation.Preserves S.surface.orientation f.symm :=
    hf.diffeomorph_symm
  have hB := isMappingCylinder_plain hT hS f.symm hf'
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  obtain ⟨J, -, hJ⟩ := DecoratedCobordism.exists_isMappingCylinder_refl T
  obtain ⟨a, ha⟩ := exists_smul_comp hZ hS hT hS hf hf' hA hB (f.self_trans_symm.symm ▸ hI)
  obtain ⟨b, hb⟩ := exists_smul_comp hZ hT hS hT hf' hf hB hA (f.symm_trans_self.symm ▸ hJ)
  rw [hZ.map_id S I hI] at ha
  rw [hZ.map_id T J hJ] at hb
  set P := map (DecoratedCobordism.plain hT hS
    ((BordismB.cylinder S.surface).relabelIn f.symm hf') 0) with hP
  have hl : map A ≫ (((a⁻¹ : kˣ) : k) • P) = 𝟙 _ := by
    rw [Linear.comp_smul, ha, smul_smul, Units.inv_mul, one_smul]
  have hr : (((b⁻¹ : kˣ) : k) • P) ≫ map A = 𝟙 _ := by
    rw [Linear.smul_comp, hb, smul_smul, Units.inv_mul, one_smul]
  have hab : ((a⁻¹ : kˣ) : k) • P = ((b⁻¹ : kˣ) : k) • P := by
    calc ((a⁻¹ : kˣ) : k) • P
        = ((((b⁻¹ : kˣ) : k) • P) ≫ map A) ≫ (((a⁻¹ : kˣ) : k) • P) := by
          rw [hr, Category.id_comp]
      _ = ((b⁻¹ : kˣ) : k) • P := by rw [Category.assoc, hl, Category.comp_id]
  exact ⟨⟨_, hl, by rw [hab, hr]⟩⟩

/-- **Isotopy invariance**: a diffeomorphism isotopic to the identity acts as the identity. -/
theorem map_eq_id_of_isotopic (hS : S.marks = ∅)
    {f : ClosedOrientedManifold.OrientedDiffeo S.surface S.surface}
    (h : f.Isotopic ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
      fun x => S.surface.orientation.preservesAt_id x⟩)
    {A : DecoratedCobordism S S} (hA : A.IsMappingCylinder f.1) : map A = 𝟙 (obj S) := by
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  rw [← hZ.map_id S I hI, map_eq hZ hA (isMappingCylinder_plain hS hS f.1 f.2),
    map_eq hZ hI (isMappingCylinder_plain hS hS _ fun x => S.surface.orientation.preservesAt_id x)]
  refine hZ.map_congr _ _ (isDiffeomorphic_plain hS hS (Hom.mk_eq_mk_iff.1 ?_) 0)
  exact (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f.1 f.2)).symm.trans
    ((ClosedOrientedManifold.OrientedDiffeo.Isotopic.ofDiffeo_eq h).trans
      (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder _ _)))

end FurtherTheory.RTMappingClasses

end
