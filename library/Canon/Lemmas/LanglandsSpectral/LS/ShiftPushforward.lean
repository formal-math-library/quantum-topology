import Canon.Lemmas.LanglandsSpectral.LS.PointLifts
import Canon.Lemmas.LanglandsSpectral.LS.ShiftEvaluation

/-!
# Pushforwards of dg points to deformations over `K ⊕ V[1]`

A map of the algebra of a dg point to `K ⊕ V[1]` over the evaluation along a map of the point to
`σ` pushes it forward to a deformation of `σ`, unique up to isomorphism and depending only on the
homotopy class of the map. For a smooth point every deformation is such a pushforward, of one
class of maps.

## Main results

* `LanglandsSpectral.exists_isPushforward`, `LanglandsSpectral.rel_of_path`;
* `LanglandsSpectral.exists_isPushforward_of_isSmoothPoint`,
  `LanglandsSpectral.exists_path_of_rel`;
* `LanglandsSpectral.isPushforward_comp_edge`, `LanglandsSpectral.isPushforward_trans`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk homMk_id)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

variable {K : CommAlgCat.{u} k} {V : Type u} [AddCommGroup V] [Module k V] [Module K V]
  [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]

/-- The map to `K` on `H₀` of a map to `K ⊕ V[1]`. -/
def shiftBase {R : CommDGAlgCat.{u} k} (F : R ⟶ squareZeroShift k K V 1) :
    R.zeroHomology →ₐ[k] K :=
  (zeroHomologyOfAlgebraEquiv k K).toAlgHom.comp
    (zeroHomologyMap (F ≫ splitAugment k K V 1))

omit [Algebra ℚ k] in
/-- The base of a composite. -/
theorem shiftBase_comp {R R' : CommDGAlgCat.{u} k} (f : R' ⟶ R)
    (F : R ⟶ squareZeroShift k K V 1) :
    shiftBase (f ≫ F) = (shiftBase F).comp (zeroHomologyMap f) := by
  rw [shiftBase, shiftBase, Category.assoc, zeroHomologyMap_comp, AlgHom.comp_assoc]

/-- The evaluation restricts to the base of the projected map. -/
theorem shiftEvaluation_comp {R : CommDGAlgCat.{u} k}
    (φ : R ⟶ (resolvedAlgebra (squareZeroShift k K V 1)).1) :
    (shiftEvaluation K V).comp (zeroHomologyMap φ) = shiftBase (φ ≫ resolutionProj _) :=
  (shiftBase_comp φ _).symm

variable {σ : Y.points _⦋0⦌} {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {h : hoObj x.1.1 ⟶ hoObj σ}

/-- Along a pushforward evaluation is the map to `K` on `H₀`. -/
theorem ShiftDeformation.IsPushforward.isEvaluationAlong {d : ShiftDeformation K V σ}
    {F : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K V 1}
    (hd : d.IsPushforward h F) : dgPoints.IsEvaluationAlong h (shiftBase F) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨φ, g, rfl, hg, rfl⟩ := hd
  obtain ⟨E, hE, rfl⟩ := exists_dgEdge (v := x) (w := resolvedDGPoint d.point) φ g hg
  rw [← shiftEvaluation_comp φ]
  exact isEvaluationAlong_comp_edge d.isEvaluation E hE

/-- **Pushforwards exist.** -/
theorem exists_isPushforward
    (F : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K V 1)
    (hh : dgPoints.IsEvaluationAlong h (shiftBase F)) :
    ∃ d : ShiftDeformation K V σ, d.IsPushforward h F := by
  obtain ⟨φ, hφ⟩ := exists_map_over (X := algebraOf ((dgPoints.algebra Y).app _ x))
    (Y := resolvedAlgebra (squareZeroShift k K V 1))
    (q' := resolutionProj _) (surjective_resolutionProj _ eq_zero_of_neg_shift)
    (resolutionProj_exists_primitive _) F
  obtain ⟨z, E, hE⟩ := exists_dgPoints_edge
    (S := resolvedAlgebra (squareZeroShift k K V 1)) (algebraVertex_algebraOf _).symm φ
  have hz : (dgPoints.algebra Y).app _ z = algebraVertex (resolvedAlgebra _) :=
    (congrArg ((dgPoints.algebra Y).app _) E.tgt_eq.symm).trans
      ((δ_naturality_apply (dgPoints.algebra Y) 0 E.edge).trans
        ((congrArg ((DGAlgebra k).δ 0) hE).trans (algebraEdge φ).tgt_eq))
  obtain ⟨p, hp⟩ := exists_fibre_point (W := Y.obj) z.1.1
    (z.2.trans (congrArg ((toAnimated k).app _) hz))
  obtain rfl : resolvedDGPoint p = z := Subtype.ext (Prod.ext hp hz.symm)
  obtain ⟨r, hr, hrθ⟩ := exists_comp_eq_of_isEvaluationAlong (w := resolvedDGPoint p) (f := φ)
    E hE (θ := shiftEvaluation K V) (h := h)
    ((congrArg (dgPoints.IsEvaluationAlong h)
      ((shiftEvaluation_comp φ).trans (congrArg shiftBase hφ))).mpr hh)
  exact ⟨⟨p, r, hrθ⟩, φ, E.map (dgPoints.point Y), hφ,
    E.edge.2.trans (congrArg ((toAnimated k).app _) hE), hr⟩

/-- **Uniqueness.** Pushforwards along the ends of a path of maps are isomorphic. -/
theorem rel_of_path {d d' : ShiftDeformation K V σ}
    {F₀ F₁ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K V 1}
    (hd : d.IsPushforward h F₀) (hd' : d'.IsPushforward h F₁)
    (H : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
      PathForms.obj (squareZeroShift k K V 1))
    (h₀ : H ≫ PathForms.eval _ 0 = F₀) (h₁ : H ≫ PathForms.eval _ 1 = F₁) : d.Rel d' := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨φ, g, hφ, hg, hh⟩ := hd
  obtain ⟨φ', g', hφ', hg', hh'⟩ := hd'
  obtain ⟨hσ, -⟩ := id d.isEvaluation
  have hcl := classOfHom_eq_of_path_over (X := algebraOf ((dgPoints.algebra Y).app _ x))
    (Z := resolvedAlgebra (squareZeroShift k K V 1)) (q := resolutionProj _)
    (surjective_resolutionProj _ eq_zero_of_neg_shift) (resolutionProj_exists_primitive _)
    (F₀ := φ) (F₁ := φ') H (h₀.trans hφ.symm) (h₁.trans hφ'.symm)
  obtain ⟨ε, hε, hεg⟩ := exists_edge_over_identity Y.property g g'
    ((algebraEdge φ).map (toAnimated k)) ((algebraEdge φ').map (toAnimated k)) hg hg'
    (edgeClass_algebraEdge_eq hcl)
  refine ⟨ε, hε, ?_⟩
  obtain ⟨E, hE, rfl⟩ := exists_dgEdge (v := resolvedDGPoint d.point)
    (w := resolvedDGPoint d'.point) (𝟙 _) ε (hε.trans
      ((σ_naturality_apply (toAnimated k) 0 _).symm.trans
        (congrArg ((toAnimated k).app _) (algebraEdge_id_edge_eq _).symm)))
  refine eq_of_comp_eq_of_piZero_constant hσ (edgeClass g) _ _ ?_ ?_
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ d'.map) hεg)).trans
      (hh'.trans hh.symm)
  · exact map_eq_of_isEvaluationAlong
      ((congrArg (dgPoints.IsEvaluationAlong _)
        ((congrArg (shiftEvaluation K V).comp zeroHomologyMap_id).trans (AlgHom.comp_id _))).mp
          (isEvaluationAlong_comp_edge d'.isEvaluation E hE)) d.isEvaluation

/-- **Pushforwards along composites.** -/
theorem isPushforward_comp_edge {x' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {f : (algebraOf ((dgPoints.algebra Y).app _ x')).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ x)).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) x' x)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge)
    {F : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K V 1}
    {d : ShiftDeformation K V σ} (hd : d.IsPushforward h F) :
    d.IsPushforward (edgeClass (E.map (dgPoints.point Y)) ≫ h) (f ≫ F) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨φ, g, rfl, hg, rfl⟩ := hd
  obtain ⟨F, hF, rfl⟩ := exists_dgEdge (v := x) (w := resolvedDGPoint d.point) φ g hg
  obtain ⟨G, hG, hGc⟩ := exists_dgEdge_comp (z := resolvedDGPoint d.point) E hE F hF
  exact ⟨f ≫ φ, G.map (dgPoints.point Y), Category.assoc _ _ _,
    G.edge.2.trans (congrArg ((toAnimated k).app _) hG),
    (congrArg (· ≫ d.map) hGc.symm).trans (Category.assoc _ _ _)⟩

/-- **Pushforwards of pushforwards.** -/
theorem isPushforward_trans {σ' : Y.points _⦋0⦌} {K' : CommAlgCat.{u} k} {V' : Type u}
    [AddCommGroup V'] [Module k V'] [Module K' V'] [Module K'ᵐᵒᵖ V'] [IsCentralScalar K' V']
    [IsScalarTower k K' V']
    {F : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K V 1}
    {d : ShiftDeformation K V σ} (hd : d.IsPushforward h F) (m : hoObj σ ⟶ hoObj σ')
    {d' : ShiftDeformation K' V' σ'}
    {G : squareZeroShift k K V 1 ⟶ squareZeroShift k K' V' 1}
    (hd' : d'.IsPushforward (d.map ≫ m) (resolutionProj _ ≫ G)) :
    d'.IsPushforward (h ≫ m) (F ≫ G) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨φ, g, rfl, hg, rfl⟩ := hd
  obtain ⟨E, hE, rfl⟩ := exists_dgEdge (v := x) (w := resolvedDGPoint d.point) φ g hg
  have := isPushforward_comp_edge E hE hd'
  exact (congrArg₂ d'.IsPushforward (Category.assoc _ _ _) (Category.assoc _ _ _)).mpr this

section Smooth

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K : CommAlgCat.{u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V] {σ : Y.points _⦋0⦌} {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {h : hoObj x.1.1 ⟶ hoObj σ}

/-- **For a smooth point every deformation is a pushforward.** -/
theorem exists_isPushforward_of_isSmoothPoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hx : IsSmoothPoint Y x.1.1) (h : hoObj x.1.1 ⟶ hoObj σ) (d : ShiftDeformation K V σ) :
    ∃ F, d.IsPushforward h F := by
  obtain ⟨f, E, hE, hEh⟩ := exists_dgEdge_of_isSmoothPoint (w := resolvedDGPoint d.point) hT hx
    d.isEvaluation bijective_shiftEvaluation h
  exact ⟨f ≫ resolutionProj _, f, E.map (dgPoints.point Y), rfl,
    E.edge.2.trans (congrArg ((toAnimated k).app _) hE), hEh⟩

/-- **Isomorphic pushforwards of a smooth point come from homotopic maps.** -/
theorem exists_path_of_rel (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hx : IsSmoothPoint Y x.1.1) {d d' : ShiftDeformation K V σ}
    {F₀ F₁ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K V 1}
    (hd : d.IsPushforward h F₀) (hd' : d'.IsPushforward h F₁) (hr : d.Rel d') :
    ∃ H : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
        PathForms.obj (squareZeroShift k K V 1),
      H ≫ PathForms.eval _ 0 = F₀ ∧ H ≫ PathForms.eval _ 1 = F₁ := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨φ, g, rfl, hg, hh⟩ := hd
  obtain ⟨φ', g', rfl, hg', hh'⟩ := hd'
  obtain ⟨ε, hε, hεm⟩ := hr
  have := isIso_map_of_isEvaluationAlong (w := resolvedDGPoint d'.point) d'.isEvaluation
    bijective_shiftEvaluation
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_comp_eq hT hx
    (R := resolvedAlgebra (squareZeroShift k K V 1)) φ φ' g g' ε d'.map hg hg' hε
    (((congrArg (edgeClass g ≫ ·) hεm).trans hh).trans hh'.symm)
  refine ⟨H ≫ PathForms.map (resolutionProj _), ?_, ?_⟩
  · rw [← h₀]
    exact hom_ext_apply fun a => PathForms.eval_map _ _ _
  · rw [← h₁]
    exact hom_ext_apply fun a => PathForms.eval_map _ _ _

end Smooth

end LanglandsSpectral

end
