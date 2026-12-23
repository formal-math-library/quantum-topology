/-
The space of the sphere without marked points in a Reshetikhin–Turaev theory.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.DefectTQFT.FRS.BareSphere
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.Dimension
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy

/-!
# The space of the sphere without marked points

In every Reshetikhin–Turaev theory the space of the round sphere without marked points is a line:
its dimension is the invariant of `S² × S¹` without graph, which is `1`, since `S² × S¹` is the
surgery on the round circle with framing `0`.

## Main definitions

* `FurtherTheory.FRSCorrelator.plainProduct`: `S² × S¹` without graph.

## Main results

* `FurtherTheory.FRSCorrelator.isSurgeryPresentation_void`: the surgery presentation of `S² × S¹`.
* `FurtherTheory.FRSCorrelator.isGraphInvariant_void`: the invariant of `S² × S¹`.
* `FurtherTheory.FRSCorrelator.map_plainProduct`: its number is the dimension of the space.
* `FurtherTheory.FRSCorrelator.finrank_obj_unmarked`: the space of the sphere is a line.
-/

open CategoryTheory MonoidalCategory TensorCat BordismB DGGPR RibbonGraphB ReshetikhinTuraev
open CGP.Keychain FurtherTheory.GraphTheory FurtherTheory.GraphTheory.MarkedSphere Set
open DefectTQFT.FRS (BareSphere.unmarked)

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

/-- The surgery on the round circle with framing `0` presents `S² × S¹` without graph. -/
theorem isSurgeryPresentation_void {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (U : C) :
    CGP.IsSurgeryPresentation CGP.Keychain.tube surgeryMap (Diagram.roundAnnulus U true)
      (fun _ => (0 : Fin 1)) (InManifold.void CGP.Keychain.orientation : InManifold C _) := by
  refine ⟨isSurgeryMap_surgeryMap, Function.injective_of_subsingleton _,
    fun i => ⟨rfl, rfl, by
      rw [Subsingleton.elim i 0]
      exact isAnnulusOf_tube (fun _ => rfl) fun _ => rfl⟩, ?_⟩
  have he : ({z ∈ (Diagram.roundAnnulus U true).figure.1 | ∀ (i : Fin 1) s,
      z.1 ≠ (Diagram.roundAnnulus U true).strand ((fun _ => (0 : Fin 1)) i) s},
      (Diagram.roundAnnulus U true).figure.2) = ((∅, ∅) : Figure C) := by
    refine Prod.ext (eq_empty_iff_forall_notMem.2 ?_) (eq_empty_iff_forall_notMem.2 ?_)
    · rintro z ⟨⟨r, s, -, a, -, b, -, c, rfl⟩, hz⟩
      exact hz 0 s rfl
    · rintro z ⟨c, -⟩
      exact c.elim0
  rw [he, Figure.image_empty, InManifold.void_figure]

section Invariant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The invariant of `S² × S¹`** without graph is `1`. -/
theorem isGraphInvariant_void (hθ : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (hD0 : D ≠ 0) :
    IsGraphInvariant k θ D (InManifold.void CGP.Keychain.orientation : InManifold C _) 0 1 := by
  have := hθ.2.1
  let : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hval : ∀ U : C, ∃ G, (Diagram.roundAnnulus U true).IsPresentedBy G ∧
      RibbonDiagramB.eval θ G = ribbonScalarDim k θ U • 𝟙 (𝟙_ C) := fun U => by
    obtain ⟨D', hD', hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus U
    refine ⟨_, ⟨D', hD', hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty⟩,
      Eq.trans ?_ (endScalar_smul_id_eq hθ.1.1.unit_end (ribbonDim θ U)).symm⟩
    rw [RibbonDiagramB.eval_closure, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
    rfl
  choose G hG hev using hval
  refine ⟨⟨hθ, hS⟩, hD, inferInstance, 1, _, CGP.Keychain.tube, surgeryMap,
    Diagram.roundAnnulus (𝟙_ C) true, fun _ => (0 : Fin 1),
    fun col => ribbonScalarDim k θ (col 0).out, isSurgeryPresentation_void _,
    fun col => ⟨_, G (col 0).out, ?_, hG _, hev _⟩, ?_⟩
  · rw [funext fun j => congrArg (fun c => (col c).out) (Subsingleton.elim j 0)]
    exact Diagram.isRecolouring_roundAnnulus _ _ true _
  have hlink : ((CGP.roundLink.linkingMatrix fun j =>
      (CGP.Keychain.tube.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)) =
      Matrix.diagonal fun _ => (0 : ℝ) := Matrix.ext fun i j => by
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Knot.Link.linkingMatrix,
      sphereLinkingNumber_corePair_tube]
  have hsum : ∑ col : Fin 1 → SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
      ribbonScalarDim k θ (col 0).out = D ^ 2 := by
    rw [hD, premodularDim, if_pos hθ.1, premodularDimAux, finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun col => by simp [sq]
  rw [anomalyFactor, zpow_zero, one_mul, hsum, hlink, surgeryFactor, Matrix.signature,
    Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  simp
  field_simp

end Invariant

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- `S² × S¹` without graph, as a decorated cobordism of weight `0`. -/
def plainProduct : DGGPR.DecoratedCobordism
    (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C) DGGPR.DecoratedSurface.empty :=
  DecoratedCobordism.plain rfl rfl closedBordism 0

omit [IsAlgClosed k] [CharZero k] in
/-- Its number is the dimension of the space of the sphere. -/
theorem map_plainProduct (Z : DefectTQFT.RTTheory k θ D) :
    Z.unit.hom ≫ Z.map plainProduct ≫ Z.unit.inv =
      (Module.finrank k (Z.obj (BareSphere.unmarked : DGGPR.DecoratedSurface C)) : k) •
        𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨n, ⟨T⟩⟩ := exists_markTubes (BareSphere.unmarked : DGGPR.DecoratedSurface C)
  have hc : circlesFigure (C := C) ∅ univ = ∅ :=
    eq_empty_of_forall_notMem (by rintro _ ⟨_, h, -⟩; exact h)
  exact number_eq_finrank Z.isGraphTQFT.1 (S := ⟨BareSphere.unmarked⟩) T (add_zero 0)
    (coev_braiding_ev_eq (S := ⟨BareSphere.unmarked⟩) T (isGluing_circles T 0 0
      ((CobordismGraph.figure_withoutRibbons rfl rfl _).trans (congrArg (·, ∅) hc.symm))))

/-- **The space of the sphere** without marked points is a line. -/
theorem finrank_obj_unmarked (Z : DefectTQFT.RTTheory k θ D) :
    Module.finrank k (Z.obj (BareSphere.unmarked : DGGPR.DecoratedSurface C)) = 1 := by
  obtain ⟨Q, hQ, ⟨z, hz⟩, hall⟩ := Z.isGraphTQFT.2.2 plainProduct
    (inferInstanceAs (ConnectedSpace Space))
  obtain rfl : Q = InManifold.void CGP.Keychain.orientation :=
    InManifold.ext_figure ((Eq.trans hQ (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans
      (InManifold.void_figure _).symm)
  have hD0 : D ≠ 0 := fun h0 => hz.1.1.premodularDim_ne_zero k (by rw [← hz.2.1, h0]; simp)
  have h := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
    ((map_plainProduct Z).symm.trans (hall 1 (isGraphInvariant_void hz.1.1 hz.1.2 hz.2.1 hD0)))
  exact_mod_cast (by simpa using h :
    (Module.finrank k (Z.obj (BareSphere.unmarked : DGGPR.DecoratedSurface C)) : k) = 1)

end FurtherTheory.FRSCorrelator

end
