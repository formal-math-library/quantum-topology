import Canon.Lemmas.FurtherTheory.LinearFunctors.UnitValue
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy
import Canon.Lemmas.InfinityCat.LinearFibreVertices

/-!
# Transformations out of a monoidal infinity-category

A monoidal infinity-category `A` acts on itself, and every object is the tensor product of itself
with the unit.  So two transformations of functors out of `A` that preserve coCartesian edges agree
as soon as they agree at the unit and have the same image in the base.

## Main results

* `FurtherTheory.UnitValue.natTrans_app_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat leftModuleOfFunctor InfinityCat.HomotopyAction
open InfinityCat.MapEdge (component)
open SSet.Truncated (HomotopyCategory)

namespace FurtherTheory.UnitValue

variable {A B M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {r : M ⟶ B}

/-- An arrow of the homotopy category out of the end of a coCartesian edge is determined by its
image in the base and its composite with the edge. -/
theorem eq_of_homMk_comp_eq [Quasicategory M] {x y : M _⦋0⦌} (e : SSet.Edge x y)
    (he : IsCoCartesianEdge (r ≫ q) e.edge)
    {z : ((truncation 2).obj M).HomotopyCategory}
    {g g' : HomotopyCategory.mk (V := (truncation 2).obj M) y ⟶ z}
    (hr : (toBaseHo r).map g = (toBaseHo r).map g')
    (h : HomotopyCategory.homMk e.toTruncated ≫ g = HomotopyCategory.homMk e.toTruncated ≫ g') :
    g = g' := by
  let P := toBaseHo r ⋙ baseFunctor q
  have hc := isStronglyCocartesian_homMk_of_isCoCartesianEdge (p := q) (r' := r) e he
    (P.map (HomotopyCategory.homMk e.toTruncated)) (IsHomLift.map P _)
  have : P.IsHomLift (P.map g) g' := by
    rw [show P.map g = P.map g' from congrArg (baseFunctor q).map hr]
    infer_instance
  exact Functor.IsStronglyCocartesian.ext P (P.map (HomotopyCategory.homMk e.toTruncated))
    (HomotopyCategory.homMk e.toTruncated) (P.map g) h

/-- An arrow of the homotopy category into a family is determined by its image in the base and its
composite with the edge to the last entry. -/
theorem eq_of_comp_homMk_eq (hM : IsLeftTensored q r) {n : ℕ} {y m : M _⦋0⦌} (e : SSet.Edge y m)
    (he : IsCoCartesianEdge (r ≫ q) e.edge)
    (hn : (r ≫ q).app _ e.edge = (NDelta.lastVertexEdge n).edge)
    {x : ((truncation 2).obj M).HomotopyCategory}
    {g g' : x ⟶ HomotopyCategory.mk (V := (truncation 2).obj M) y}
    (hr : (toBaseHo r).map g = (toBaseHo r).map g')
    (h : g ≫ HomotopyCategory.homMk e.toTruncated = g' ≫ HomotopyCategory.homMk e.toTruncated) :
    g = g' := by
  let P := toBaseHo r ⋙ baseFunctor q
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have hc : P.IsStronglyCocartesian (vertexHom n (Fin.last n))
      (HomotopyCategory.homMk e.toTruncated) := by
    rw [show P = _ from toBaseHo_comp_baseFunctor q r]
    exact IsCoCartesianEdge.isStronglyCocartesian_homMk
      (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ q)) (e := e) he
      (vertexHom n (Fin.last n)) hn
  have hy : P.obj (HomotopyCategory.mk y) = ordinal n :=
    IsHomLift.domain_eq P (vertexHom n (Fin.last n)) (HomotopyCategory.homMk e.toTruncated)
  have hf : P.IsHomLift (P.map g ≫ eqToHom hy) g := inferInstance
  exact (hM.isTensored_homotopy.existsUnique_lift _ (isLastVertex_vertexHom n)
    (HomotopyCategory.homMk e.toTruncated) hc (P.map g ≫ eqToHom hy) ((toBaseHo r).map g)
    (g ≫ HomotopyCategory.homMk e.toTruncated) (SegalAction.isHomLift_map _ g)
    inferInstance).unique ⟨rfl, rfl⟩ ⟨hr.symm, h.symm⟩

/-- **Transformations out of `A` are determined at the unit.**  Let `F` and `F'` be functors out of
`A`, as a module over itself, that preserve coCartesian edges.  Two transformations from `F` to `F'`
with the same image in the base and the same component at the unit agree. -/
theorem natTrans_app_eq (hp : IsDeltaMonoidal 1 p) (hM : IsLeftTensored q r)
    {F F' : leftModuleOfFunctor p (𝟙 A) ⟶ M} (hF' : F' ≫ r ≫ q = toAlgebra p (𝟙 A) ≫ p)
    (hF : ∀ e, IsCoCartesianEdge (toAlgebra p (𝟙 A) ≫ p) e → IsCoCartesianEdge (r ≫ q) (F.app _ e))
    (hFc : ∀ e, IsCoCartesianEdge (toAlgebra p (𝟙 A) ≫ p) e →
      IsCoCartesianEdge (r ≫ q) (F'.app _ e))
    {α β : toBaseHo F ⟶ toBaseHo F'}
    (h : ∀ z, (toBaseHo r).map (α.app z) = (toBaseHo r).map (β.app z))
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (hu : IsMonoidalUnit p ((source₀ p).app _ u₀))
    (h₀ : α.app (HomotopyCategory.mk u₀.1) = β.app (HomotopyCategory.mk u₀.1))
    (z : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌) :
    α.app (HomotopyCategory.mk z.1) = β.app (HomotopyCategory.mk z.1) := by
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have hU := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hp (isMonoidalFunctor_id p)
  have := hU.isCoCartesianFibration.quasicategory_nDelta
  have := hU.isCoCartesianFibration.1
  have := quasicategory_fibre (toAlgebra p (𝟙 A) ≫ p) (NDelta.pt fun _ => ⦋0⦌)
  obtain ⟨E⟩ := nonempty_tensors hU
  have key : ∀ {y y' : (leftModuleOfFunctor p (𝟙 A)) _⦋0⦌} (e : SSet.Edge y y'),
      InfinityCat.IsInvertibleEdge e →
      α.app (HomotopyCategory.mk y) = β.app (HomotopyCategory.mk y) →
      α.app (HomotopyCategory.mk y') = β.app (HomotopyCategory.mk y') := fun {y y'} e he h => by
    have := (SSet.isInvertibleEdge_iff_isIso_homMk e).1 ((isInvertibleEdge_iff_edge _).1 he)
    rw [← cancel_epi ((toBaseHo F).map (HomotopyCategory.homMk e.toTruncated)), α.naturality,
      β.naturality, h]
  obtain ⟨_, _, s, -, hs⟩ := isEquivalence_unit_right E hp hu
  obtain ⟨e, he⟩ := hs.exists_edge z
  refine key (e.map (Subcomplex.ι _)) (he.map _) ?_
  let k : (leftModuleOfFunctor p (𝟙 A) ⊗ (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) :
    SSet.{u}) _⦋0⦌ := ((Subcomplex.ι _).app _ (s.app _ z), u₀)
  -- the edge from the pair to the tensor product
  let a := component ((β_ _ _).hom ≫ E.act) (f := E.start ≫ pullback.fst _ _) (g := E.value)
    (by rw [← E.act_zero]; rfl) rfl k
  have ha : IsCoCartesianEdge (toAlgebra p (𝟙 A) ≫ p) a.edge := by
    have := E.isCoCartesianEdge_act k
    rwa [← lift_braiding_hom_assoc] at this
  -- the edge from the pair to the unit
  let b := component E.transport E.transport_zero E.transport_one (E.start.app _ k)
  have hb : (toAlgebra p (𝟙 A) ≫ p).app _ b.edge = (NDelta.lastVertexEdge 1).edge := by
    have key : ∀ x : (shift p (toAlgebra p (𝟙 A))) _⦋0⦌,
        (pullback.snd (toAlgebra p (𝟙 A) ≫ p) NDelta.addMarked.{u}).app _ x =
          NDelta.pt (fun _ => ⦋0⦌) →
        SSet.yonedaEquiv ((lift (SSet.const x) (𝟙 Δ[1]) ≫ E.transport) ≫ toAlgebra p (𝟙 A) ≫ p) =
          (NDelta.lastVertexEdge 1).edge := fun x hx => by
      rw [Category.assoc, E.transport_comp]
      refine (congrArg SSet.yonedaEquiv (lift_whiskerRight_assoc (SSet.const x) (𝟙 Δ[1])
        (pullback.snd _ _) (nerveHomotopy _))).trans ?_
      rw [const_comp, hx]
      exact (component_nerveHomotopy DeltaN.lastVertex.{u} (op (DeltaN.of fun _ => ⦋0⦌))).trans rfl
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (key _ ((congrArg (fun φ => φ.app _ k)
      E.start_snd).trans ((vertex_mem_fibre_iff _ _ _).1 (s.app _ z).2)))
  have hu' : α.app (HomotopyCategory.mk ((E.last ≫ Subcomplex.ι _).app _ (E.start.app _ k))) =
      β.app (HomotopyCategory.mk ((E.last ≫ Subcomplex.ι _).app _ (E.start.app _ k))) := by
    obtain ⟨e, he⟩ := E.start_last.symm.exists_edge k
    exact key (e.map (Subcomplex.ι _)) (he.map _) h₀
  have hab : α.app (HomotopyCategory.mk ((E.start ≫ pullback.fst _ _).app _ k)) =
      β.app (HomotopyCategory.mk ((E.start ≫ pullback.fst _ _).app _ k)) := by
    refine eq_of_comp_homMk_eq hM (n := 1) (b.map F') (hFc _ (E.isCoCartesianEdge _))
      (Eq.trans ?_ hb) (h _) ?_
    · exact congrArg (fun φ : leftModuleOfFunctor p (𝟙 A) ⟶ _ => φ.app _ b.edge) hF'
    · exact (α.naturality (HomotopyCategory.homMk b.toTruncated)).symm.trans
        ((congrArg (_ ≫ ·) hu').trans (β.naturality (HomotopyCategory.homMk b.toTruncated)))
  have e' : (Subcomplex.ι _).app _ ((s ≫ lift (𝟙 _) (SSet.const u₀) ≫ E.value₀).app _ z) =
      E.value.app _ k := by
    have h₁ : (lift (𝟙 (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}))
        (SSet.const u₀)).app _ (s.app _ z) = (s.app _ z, u₀) :=
      Prod.ext rfl (SSet.const_app_vertex u₀ (s.app _ z))
    exact (congrArg (fun x => (E.value₀ ≫ Subcomplex.ι _).app _ x) h₁).trans
      (congrArg (fun φ => φ.app _ (s.app _ z, u₀)) E.value₀_ι)
  rw [e']
  refine eq_of_homMk_comp_eq (q := q) (r := r) (a.map F) (hF _ ha)
    (g := α.app (HomotopyCategory.mk (E.value.app _ k))) (h _) ?_
  exact (α.naturality (HomotopyCategory.homMk a.toTruncated)).trans
        ((congrArg (· ≫ _) hab).trans (β.naturality (HomotopyCategory.homMk a.toTruncated)).symm)

end FurtherTheory.UnitValue
