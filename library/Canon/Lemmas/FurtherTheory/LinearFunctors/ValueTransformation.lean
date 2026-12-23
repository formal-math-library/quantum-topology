import Canon.Lemmas.FurtherTheory.LinearFunctors.UnitValue
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy

/-!
# Transformations of linear functors with a given value

If taking the value at an object `x` is an equivalence on a full subcategory of the linear
endofunctors of a module, then every edge between the values of two of them at `x` is the value of a
transformation.

## Main results

* `FurtherTheory.UnitValue.exists_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.HomotopyAction
open InfinityCat.MapEdge (component)
open SSet.Truncated (HomotopyCategory)
open MonoidalClosed (uncurry uncurry_natural_left)

namespace FurtherTheory.UnitValue

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- An equivalence is full on edges, up to homotopy. -/
theorem exists_edge_homMk_eq {X Y : SSet.{u}} {F : X ⟶ Y} (hF : InfinityCat.IsEquivalence F)
    {x y : X _⦋0⦌} (e : SSet.Edge (F.app _ x) (F.app _ y)) : ∃ e' : SSet.Edge x y,
      HomotopyCategory.homMk (e'.map F).toTruncated = HomotopyCategory.homMk e.toTruncated := by
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨_, -⟩ := hF
  let m : HomotopyCategory.mk (V := (truncation 2).obj X) x ⟶ HomotopyCategory.mk y :=
    (hoFunctor.map F).toFunctor.preimage (HomotopyCategory.homMk e.toTruncated)
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq m
  exact ⟨e', (congrArg (hoFunctor.map F).toFunctor.map he').trans
    ((hoFunctor.map F).toFunctor.map_preimage _)⟩

/-- Whether two edges are homotopic depends on the edges alone. -/
theorem homMk_eq_of_edge_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {a b : SSet.Edge x y}
    {a' b' : SSet.Edge x' y'} (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (h : HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated) :
    HomotopyCategory.homMk a'.toTruncated = HomotopyCategory.homMk b'.toTruncated := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg _ ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg _ ha).trans a'.tgt_eq)
  obtain rfl := SSet.Edge.ext ha
  obtain rfl := SSet.Edge.ext hb
  exact h

/-- If taking the value at `x` is an equivalence on a full subcategory of linear functors, then an
edge between the values of two of them is the value of a transformation. -/
theorem exists_transformation {Z : ((ihom M).obj M).Subcomplex} (hZ : Z ≤ linearFunctors p r r)
    {x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌}
    (hx : InfinityCat.IsEquivalence
      (Subcomplex.homOfLE hZ ≫ linearFunctorsForget p r r ≫ SSet.evalAt _ x))
    {F F' : M ⟶ M} (hF : homVertexEquiv M M F ∈ Z.obj (op ⦋0⦌))
    (hF' : homVertexEquiv M M F' ∈ Z.obj (op ⦋0⦌))
    (e : SSet.Edge (F.app _ x.1) (F'.app _ x.1))
    (he : (r ≫ p).app _ e.edge = (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌)) :
    ∃ (θ : M ⊗ Δ[1] ⟶ M) (h₀ : ι₀ ≫ θ = F) (h₁ : ι₁ ≫ θ = F'), θ ≫ r = fst _ _ ≫ r ∧
      HomotopyCategory.homMk (component θ h₀ h₁ x.1).toTruncated =
        HomotopyCategory.homMk e.toTruncated := by
  let V : (Z : SSet.{u}) ⟶ tensoredUnderlying p r :=
    Subcomplex.homOfLE hZ ≫ linearFunctorsForget p r r ≫ SSet.evalAt _ x
  have hV : V ≫ (tensoredUnderlying p r).ι = lift (SSet.const x.1) (𝟙 _) ≫ uncurry Z.ι := by
    rw [Category.assoc, Category.assoc, linearFunctorsForget_comp_evalAt,
      ← Subcomplex.homOfLE_ι hZ, uncurry_natural_left, lift_whiskerLeft_assoc, comp_lift_assoc,
      comp_const, Category.comp_id, Category.id_comp]
  have hv : ∀ I : (Z : SSet.{u}) _⦋0⦌, (V.app _ I).1 = ((homVertexEquiv M M).symm I.1).app _ x.1 :=
    fun I => by
      refine (congrArg (fun φ => φ.app _ I) hV).trans ?_
      rw [show I.1 = Z.ι.app _ I from rfl, homVertexEquiv_symm_family]
      exact congrArg ((uncurry Z.ι).app _) (Prod.ext (SSet.const_app_vertex x.1 I)
        (SSet.const_app_vertex I x.1).symm)
  let I : (Z : SSet.{u}) _⦋0⦌ := ⟨_, hF⟩
  let I' : (Z : SSet.{u}) _⦋0⦌ := ⟨_, hF'⟩
  have hI : (V.app _ I).1 = F.app _ x.1 := (hv I).trans (by rw [Equiv.symm_apply_apply])
  have hI' : (V.app _ I').1 = F'.app _ x.1 := (hv I').trans (by rw [Equiv.symm_apply_apply])
  obtain ⟨w, hw⟩ := exists_fibre_edge_of_app_eq (x := V.app _ I) (y := V.app _ I') e.edge
    (e.src_eq.trans hI.symm) (e.tgt_eq.trans hI'.symm) he
  obtain ⟨c, hc⟩ := exists_edge_homMk_eq hx w
  let θ : M ⊗ Δ[1] ⟶ M := uncurry (SSet.yonedaEquiv.symm c.edge ≫ Z.ι)
  have hθ : ∀ i, lift (𝟙 M) (SSet.const i) ≫ θ =
      (homVertexEquiv M M).symm ((SSet.yonedaEquiv.symm c.edge).app _ i).1 := fun i =>
    (homVertexEquiv_symm_family _ _).symm
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · refine (hθ _).trans ((congrArg (fun I => (homVertexEquiv M M).symm I.1)
      ((yonedaEquiv_symm_app_zero c.edge).trans c.src_eq)).trans (Equiv.symm_apply_apply _ _))
  · refine (hθ _).trans ((congrArg (fun I => (homVertexEquiv M M).symm I.1)
      ((yonedaEquiv_symm_app_one c.edge).trans c.tgt_eq)).trans (Equiv.symm_apply_apply _ _))
  · exact uncurry_sections_comp (π := r) (u := r)
      (SSet.yonedaEquiv.symm c.edge ≫ Subcomplex.homOfLE (hZ.trans inf_le_left))
  · refine homMk_eq_of_edge_eq (a := (c.map V).map (tensoredUnderlying p r).ι)
      (b := w.map (tensoredUnderlying p r).ι) ?_ hw
      (congrArg (toBaseHo (tensoredUnderlying p r).ι).map hc)
    have h : lift (SSet.const x.1) (𝟙 Δ[1]) ≫ θ = SSet.yonedaEquiv.symm c.edge ≫
        V ≫ (tensoredUnderlying p r).ι := by
      rw [hV, comp_lift_assoc, comp_const, Category.comp_id]
      refine (congrArg (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ ·) (uncurry_natural_left _ _)).trans ?_
      exact lift_whiskerLeft_assoc _ _ _ _
    exact ((congrArg SSet.yonedaEquiv h).trans ((SSet.yonedaEquiv_comp _ _).trans (by
      rw [Equiv.apply_symm_apply]; rfl))).symm

/-- Taking the value at an object is an equivalence only if it is one at every equivalent object. -/
theorem isEquivalence_comp_evalAt {X Y Z : SSet.{u}} [Quasicategory X]
    {V : Z ⟶ (ihom X).obj Y} {x x' : X _⦋0⦌} {e : SSet.Edge x x'}
    (he : InfinityCat.IsInvertibleEdge e) (h : InfinityCat.IsEquivalence (V ≫ SSet.evalAt Y x)) :
    InfinityCat.IsEquivalence (V ≫ SSet.evalAt Y x') := by
  have := h.2.1
  let ev : X ⊗ (ihom X).obj Y ⟶ Y := (ihom.ev X).app Y
  have key : ∀ y, V ≫ SSet.evalAt Y y = lift (SSet.const y) V ≫ ev := fun y => by
    rw [SSet.evalAt, comp_lift_assoc, comp_const, Category.comp_id]
  refine h.of_areNaturallyEquivalent ?_
  rw [key, key]
  exact ((Operators.areNaturallyEquivalent_lift
    (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge he)
    (areNaturallyEquivalent_refl V)).comp_right ev)

end FurtherTheory.UnitValue
