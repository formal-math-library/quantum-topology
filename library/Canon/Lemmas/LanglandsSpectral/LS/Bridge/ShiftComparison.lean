import Canon.Lemmas.LanglandsSpectral.LS.Bridge.DeformationEdges
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftEvaluationEdge

/-!
# Deformations over `K ⊕ ΣV` and over the model of `K ⊕ V[1]`

A deformation of a point over `K ⊕ ΣV` corresponds to one over the model of `K ⊕ V[1]` when an
edge over the comparison of the models takes the one to the other.  Every deformation has a
correspondent on either side, the components are the isomorphism classes, and the correspondence
takes maps of deformations to pushforwards.

## Main definitions and results

* `LanglandsSpectral.Corresponds`;
* `LanglandsSpectral.exists_corresponds`, `LanglandsSpectral.exists_corresponds_deformation`;
* `LanglandsSpectral.Corresponds.rel_iff`, `LanglandsSpectral.Corresponds.isPushforward`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk_id)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

/-- An edge between equal vertices has the same edge. -/
private theorem edge_ofEq {B : SSet.{u}} {x y x' y' : B _⦋0⦌} (e : Edge x y) (h₀ : x = x')
    (h₁ : y = y') : (e.ofEq h₀ h₁).edge = e.edge :=
  rfl

/-- The image of two edges over a triangle is the long edge. -/
theorem imageClass_eq_of_triangle {X B : SSet.{u}} [Quasicategory X] [Quasicategory B] (p : X ⟶ B)
    {x y z : X _⦋0⦌} (G : Edge x y) (D : Edge y z) {a b c : B _⦋0⦌} {A : Edge a b} {A' : Edge b c}
    {C : Edge a c} (h : edgeClass A ≫ edgeClass A' = edgeClass C)
    (hG : p.app _ G.edge = A.edge) (hD : p.app _ D.edge = A'.edge)
    (h₀ : a = p.app _ x) (h₁ : c = p.app _ z) :
    imageClass p (edgeClass G ≫ edgeClass D) = edgeClass (C.ofEq h₀ h₁) :=
  (imageClass_comp p _ _).trans
    (edgeClass_triangle_of_edge_eq A A' C (G.map p) (D.map p) _ hG.symm hD.symm rfl h)

section General

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : CommAlgCat.{u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V] {Y : Prestack k} {σ : Y.points _⦋0⦌}

/-- The start of a deformation over `K ⊕ ΣV`. -/
abbrev shiftStart
    (z : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌) : Y.points _⦋0⦌ :=
  Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z))

/-- A deformation over the model of `K ⊕ V[1]` and one over `K ⊕ ΣV` **correspond** when an edge
over the comparison takes the one to the other. -/
def Corresponds (d : ShiftDeformation K V σ)
    (z : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌) : Prop :=
  ∃ g : Edge (resolvedDGPoint d.point).1.1 (shiftStart z),
    Y.proj.app _ g.edge = (shiftModelEdge K V).edge ∧
      edgeClass g ≫ edgeClass (deformationEdge z) = d.map

omit [Algebra ℚ k] [Module k V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V] in
/-- The edge of a deformation lies over the augmentation. -/
theorem proj_deformationEdge
    (z : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌) :
    Y.proj.app _ (deformationEdge z).edge = ((nerve.edgeMk (suspendedAugment K V)).map
      (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge :=
  ((SSet.yonedaEquiv_comp (deformationPath z) Y.proj).symm.trans
    (congrArg SSet.yonedaEquiv (deformationPath_proj z))).trans (yonedaEquiv_augmentationPath K _)

omit [Algebra ℚ k] [Module k V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V] in
/-- The start of a deformation lies over `K ⊕ ΣV`. -/
theorem proj_shiftStart
    (z : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌) :
    Y.proj.app _ (shiftStart z) = simplicialPoint (suspendedAlgebra K V) :=
  (congrArg (Y.proj.app _) (deformationEdge z).src_eq.symm).trans
    ((δ_naturality_apply Y.proj 1 _).trans ((congrArg ((animatedAlgebras k).δ 1)
      (proj_deformationEdge z)).trans
        ((nerve.edgeMk (suspendedAugment K V)).map
          (animatedAlgebras.ofSimplicialAlgebraFunctor k)).src_eq))

/-- The point of a deformation over the model. -/
theorem proj_resolvedDGPoint (p : (algebraFibre Y.obj (squareZeroShift k K V 1)) _⦋0⦌) :
    Y.proj.app _ (resolvedDGPoint p).1.1 = resolvedPoint (squareZeroShift k K V 1) :=
  hom_app_fst p

variable (hσ : Y.proj.app _ σ = constantVertex K)

include hσ

/-- **Every deformation over `K ⊕ ΣV`** corresponds to one over the model. -/
theorem exists_corresponds_deformation
    (z : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌) :
    ∃ d : ShiftDeformation K V σ, Corresponds d z := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let J := shiftModelEdge K V
  obtain ⟨g, hgy, hg⟩ := Y.property.exists_edge_to_of_invertible (shiftStart z) J.edge
    (J.tgt_eq.trans (proj_shiftStart z).symm)
    ((isInvertibleEdge_iff_edge J).1
      ((isInvertibleEdge_iff_isIso_class J).2 (isIso_shiftModelEdge K V)))
  obtain ⟨p, hp⟩ := exists_fibre_point (W := Y.obj) (u := resolvedPoint (squareZeroShift k K V 1))
    (Y.points.δ 1 g) ((δ_naturality_apply Y.proj 1 g).trans
      ((congrArg ((animatedAlgebras k).δ 1) hg).trans J.src_eq))
  let G : Edge (resolvedDGPoint p).1.1 (shiftStart z) := Edge.mk g hp.symm hgy
  let b : Edge (Y.proj.app _ (resolvedDGPoint p).1.1) (Y.proj.app _ σ) :=
    (shiftEvaluationEdge K V).ofEq (proj_resolvedDGPoint p).symm hσ.symm
  obtain ⟨r, hr, hrc⟩ := exists_edge_of_imageClass Y.property
    (edgeClass G ≫ edgeClass (deformationEdge z)) b
    (imageClass_eq_of_triangle Y.proj G (deformationEdge z) (shiftModelEdge_comp_augmentation K V)
      hg (proj_deformationEdge z) (proj_resolvedDGPoint p).symm hσ.symm)
  exact ⟨⟨p, edgeClass r, isEvaluationAlong_of_proj_eq K V hσ r (hr.trans (edge_ofEq _ _ _))⟩,
    G, hg, hrc.symm⟩

/-- **Every deformation over the model** corresponds to one over `K ⊕ ΣV`. -/
theorem exists_corresponds (d : ShiftDeformation K V σ) :
    ∃ z, Corresponds d z := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let J := shiftModelEdge K V
  obtain ⟨g, hgx, hg⟩ := SSet.leftFibrations.exists_lift_edge Y.property
    (resolvedDGPoint d.point).1.1 J.edge (J.src_eq.trans (proj_resolvedDGPoint d.point).symm)
  let G : Edge (resolvedDGPoint d.point).1.1 (Y.points.δ 0 g) := Edge.mk g hgx rfl
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq d.map
  let α := (nerve.edgeMk (suspendedAugment K V)).map (animatedAlgebras.ofSimplicialAlgebraFunctor k)
  let b : Edge (Y.proj.app _ (resolvedDGPoint d.point).1.1) (Y.proj.app _ σ) :=
    (shiftEvaluationEdge K V).ofEq (proj_resolvedDGPoint d.point).symm hσ.symm
  have hrb : edgeClass (r.map Y.proj) = edgeClass b :=
    edgeClass_map_eq_of_isEvaluationAlong K V hσ r
      ((congrArg (fun c => dgPoints.IsEvaluationAlong (w := resolvedDGPoint d.point) c
        (shiftEvaluation K V)) hr).mpr d.isEvaluation) b (edge_ofEq _ _ _)
  have htgt : simplicialPoint (suspendedAlgebra K V) = Y.proj.app _ (Y.points.δ 0 g) :=
    J.tgt_eq.symm.trans ((congrArg ((animatedAlgebras k).δ 0) hg.symm).trans
      (δ_naturality_apply Y.proj 0 g).symm)
  obtain ⟨f, hf, hfc⟩ := exists_edge_conj Y.property G (Edge.id σ) (G.map Y.proj)
    ((Edge.id σ).map Y.proj) rfl rfl
    ((isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.isInvertibleEdge_of_edge_eq hg.symm
      ((isInvertibleEdge_iff_isIso_class J).2 (isIso_shiftModelEdge K V))))
    r (r.map Y.proj) (α.ofEq htgt hσ.symm) rfl (by
      refine (edgeClass_triangle_of_edge_eq J α (shiftEvaluationEdge K V) (G.map Y.proj)
        (α.ofEq htgt hσ.symm) b hg.symm (edge_ofEq _ _ _).symm (edge_ofEq _ _ _).symm
        (shiftModelEdge_comp_augmentation K V)).trans (hrb.symm.trans ?_)
      exact ((congrArg (_ ≫ ·) ((congrArg edgeClass (Edge.map_id σ Y.proj)).trans
        (homMk_id _))).trans (Category.comp_id _)).symm)
  obtain ⟨z, hz⟩ := exists_deformationPath_eq hσ (SSet.yonedaEquiv.symm f.edge)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_augmentationPath]
      exact hf))
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_const, show SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) =
          stdSimplex.δ (0 : Fin 2) from SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl),
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact f.tgt_eq))
  have hedge : SSet.yonedaEquiv (deformationPath z) = f.edge :=
    (congrArg SSet.yonedaEquiv hz).trans (Equiv.apply_symm_apply _ _)
  have hstart : Y.points.δ 0 g = shiftStart z :=
    f.src_eq.symm.trans (congrArg (Y.points.δ 1) hedge.symm)
  refine ⟨z, G.ofEq rfl hstart, hg, Eq.trans ?_ hr⟩
  exact edgeClass_triangle_of_edge_eq G f r (G.ofEq rfl hstart) (deformationEdge z) r rfl
    hedge.symm rfl
    (hfc.trans ((congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _)))

omit hσ in
/-- **Maps of deformations go to pushforwards.** -/
theorem Corresponds.isPushforward {K' : CommAlgCat.{u} k} {V' : Type u} [AddCommGroup V']
    [Module k V'] [Module K' V'] [Module K'ᵐᵒᵖ V'] [IsCentralScalar K' V'] [IsScalarTower k K' V']
    {σ' : Y.points _⦋0⦌} {d : ShiftDeformation K V σ} {d' : ShiftDeformation K' V' σ'}
    {z : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌}
    {z' : (moduleFibre (deformationsOver K' Y σ')
      ((suspendedModules K').obj (ModuleCat.of K' V'))) _⦋0⦌}
    (hd : Corresponds d z) (hd' : Corresponds d' z')
    (h : squareZeroShift k K V 1 ⟶ squareZeroShift k K' V' 1)
    (F : suspendedAlgebra K V ⟶ suspendedAlgebra K' V')
    (hF : F ≫ shiftSimplicialMap K' V' = shiftSimplicialMap K V ≫ cycleAlgebraMap h)
    (η : Edge (shiftStart z) (shiftStart z'))
    (hη : Y.proj.app _ η.edge =
      ((nerve.edgeMk F).map (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge)
    (m : hoObj σ ⟶ hoObj σ')
    (hm : edgeClass η ≫ edgeClass (deformationEdge z') = edgeClass (deformationEdge z) ≫ m) :
    d'.IsPushforward (d.map ≫ m) (resolutionProj _ ≫ h) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨φ, hφ⟩ := exists_map_over (X := resolvedAlgebra (squareZeroShift k K V 1))
    (Y := resolvedAlgebra (squareZeroShift k K' V' 1))
    (q' := resolutionProj _) (surjective_resolutionProj _ eq_zero_of_neg_shift)
    (resolutionProj_exists_primitive _) (resolutionProj _ ≫ h)
  obtain ⟨g, hg, hgd⟩ := hd
  obtain ⟨g', hg', hgd'⟩ := hd'
  obtain ⟨G, hG, hGc⟩ := exists_edge_conj_left Y.property g g' (shiftModelEdge K V)
    (shiftModelEdge K' V') hg hg' (isIso_shiftModelEdge K' V') η
    ((algebraEdge φ).map (toAnimated k)) _ hη (shiftModelEdge_naturality K V h φ hφ F hF)
  refine ⟨φ, G, hφ, hG, ?_⟩
  rw [← hgd', ← hgd]
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hGc.symm).trans ?_))
  exact (Category.assoc _ _ _).trans
    ((congrArg (edgeClass g ≫ ·) hm).trans (Category.assoc _ _ _).symm)

end General

section Field

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V] {Y : Prestack k} {σ : Y.points _⦋0⦌}
  (hσ : Y.proj.app _ σ = constantVertex K)

include hσ

/-- **The components are the isomorphism classes.** -/
theorem Corresponds.rel_iff {d d' : ShiftDeformation K V σ}
    {z z' : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌}
    (hd : Corresponds d z) (hd' : Corresponds d' z') :
    d.Rel d' ↔ π₀.mk z = π₀.mk z' := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨g, hg, hgd⟩ := hd
  obtain ⟨g', hg', hgd'⟩ := hd'
  let J := shiftModelEdge K V
  have hJ := isIso_shiftModelEdge K V
  have hsq : edgeClass J ≫ edgeClass (Edge.id (simplicialPoint (suspendedAlgebra K V))) =
      edgeClass (Edge.id (resolvedPoint (squareZeroShift k K V 1))) ≫ edgeClass J :=
    ((congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _)).trans
      ((congrArg (· ≫ _) (homMk_id _)).trans (Category.id_comp _)).symm
  have hstart : (animatedAlgebras k).δ 1 (SSet.yonedaEquiv
      (augmentationPath ((suspendedModules K).obj (ModuleCat.of K V)))) =
        simplicialPoint (suspendedAlgebra K V) :=
    (congrArg ((animatedAlgebras k).δ 1) (yonedaEquiv_augmentationPath K _)).trans
      ((nerve.edgeMk (suspendedAugment K V)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k)).src_eq
  rw [π₀_mk_eq_iff_exists_edge hσ]
  constructor
  · rintro ⟨ε, hε, hεd⟩
    obtain ⟨f, hf, hfc⟩ := exists_edge_conj Y.property g g' J J hg hg' hJ ε
      (Edge.id _) (Edge.id _) (hε.trans (Edge.id_edge _).symm) hsq
    refine ⟨f, hf.trans ((Edge.id_edge _).trans (congrArg ((animatedAlgebras k).σ 0) hstart.symm)),
      ?_⟩
    have hgiso := isIso_edgeClass_of_map Y.property g J hg hJ
    refine (cancel_epi (edgeClass g)).1 (Eq.trans ?_ hgd.symm)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hfc)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (edgeClass ε ≫ ·) hgd').trans hεd)
  · rintro ⟨f, hf, hfd⟩
    obtain ⟨ε, hε, hεc⟩ := exists_edge_conj_left Y.property g g' J J hg hg' hJ f
      (Edge.id _) (Edge.id _)
      (hf.trans ((congrArg ((animatedAlgebras k).σ 0) hstart).trans (Edge.id_edge _).symm)) hsq
    refine ⟨ε, hε.trans (Edge.id_edge _), ?_⟩
    rw [← hgd', ← hgd]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hεc.symm)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (edgeClass g ≫ ·) hfd)

end Field

end LanglandsSpectral

end
