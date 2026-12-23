import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.Quasicategory.MapSpace

/-!
# A group with two elements and the space with two points

The endomorphisms of the object of the nerve of a group with two elements form a space that is
homotopy equivalent to the space of points of the two-point space, as the mapping spaces of nerves
are constant and sets embed fully faithfully in spaces.  No such equivalence comes from the
constant presheaf at two points, on which the group acts trivially.

## Main results

* `InfinityCat.RepresentableTwoPoints.exists_iso_const`: mapping spaces of nerves are constant.
* `InfinityCat.RepresentableTwoPoints.exists_isHomotopyEquivalence`: the equivalence.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations (IsHomotopyEquivalence)

noncomputable section

namespace InfinityCat

namespace RepresentableTwoPoints

/-- A mapping space of a nerve is the constant simplicial set of the edges. -/
theorem exists_iso_const {E : Type u} [Category.{v} E] (a b : (nerve E) _⦋0⦌) :
    Nonempty (SSet.mapSpace (nerve E) a b ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (Edge a b)) := by
  let M := SSet.mapSpace (nerve E) a b
  have const' : ∀ {n : ℕ} (g : (Δ[n] : SSet.{max u v}) ⟶ M) (t : (Δ[n] : SSet.{max u v}) _⦋0⦌),
      g = (SSet.const t : Δ[n] ⟶ Δ[n]) ≫ g := fun g t => by
    refine SSet.mapSpace.hom_ext ?_
    rw [SSet.mapSpace.arrows_comp, nerve.whiskerLeft_const_comp_of_ends _
      (SSet.mapSpace.lift_const_zero_comp_arrows g) (SSet.mapSpace.lift_const_one_comp_arrows g) t]
  let s : (Functor.const SimplexCategoryᵒᵖ).obj (Edge a b) ⟶ M :=
    { app := fun n => ↾fun e => M.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (SSet.yonedaEquiv ((Equiv.ofBijective _ SSet.mapSpace.edge_bijective).symm e))
      naturality := fun n m f => by
        ext e
        exact (congrArg (fun t => M.map t _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
          (M.map_comp_apply _ f _) }
  have : IsIso s := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ s fun n => ?_
    rw [isIso_iff_bijective]
    obtain ⟨⟨n⟩⟩ := n
    refine ⟨fun e e' h => ?_, fun σ => ?_⟩
    · have h' := congrArg (M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) h
      have key : ∀ z : M _⦋0⦌, M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
          (M.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op z) = z := fun z => by
        refine (M.map_comp_apply _ _ z).symm.trans (Eq.trans ?_ (M.map_id_apply _ z))
        exact congrArg (fun t => M.map t z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      exact (Equiv.ofBijective _ SSet.mapSpace.edge_bijective).symm.injective
        (SSet.yonedaEquiv.injective ((key _).symm.trans (h'.trans (key _))))
    · let g := SSet.yonedaEquiv.symm σ
      let t : (Δ[n] : SSet.{max u v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      refine ⟨SSet.mapSpace.edge ((SSet.const t : Δ[0] ⟶ Δ[n]) ≫ g),
        SSet.yonedaEquiv.symm.injective ?_⟩
      refine Eq.trans ?_ (const' g t).symm
      change SSet.yonedaEquiv.symm (M.map _ (SSet.yonedaEquiv
        ((Equiv.ofBijective _ SSet.mapSpace.edge_bijective).symm (SSet.mapSpace.edge _)))) = _
      rw [Equiv.ofBijective_symm_apply_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        ← NatTrans.naturality_apply]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (g.app _) rfl
  exact ⟨(asIso s).symm⟩

/-- Composites of homotopy equivalences of mapping spaces are homotopy equivalences. -/
theorem isHomotopyEquivalence_comp {A B C : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    [C.Quasicategory] {a a' : A _⦋0⦌} {b b' : B _⦋0⦌} {c c' : C _⦋0⦌}
    {f : SSet.mapSpace A a a' ⟶ SSet.mapSpace B b b'}
    {g : SSet.mapSpace B b b' ⟶ SSet.mapSpace C c c'}
    (hf : IsHomotopyEquivalence f) (hg : IsHomotopyEquivalence g) :
    IsHomotopyEquivalence (f ≫ g) := by
  obtain ⟨f', hf₁, hf₂⟩ := (MapSpace.isHomotopyEquivalence_iff f).1 hf
  obtain ⟨g', hg₁, hg₂⟩ := (MapSpace.isHomotopyEquivalence_iff g).1 hg
  refine (MapSpace.isHomotopyEquivalence_iff _).2 ⟨g' ≫ f', ?_, ?_⟩
  · have h := MapSpace.cls_comp_eq (MapSpace.comp_cls_eq hg₁ f) f'
    simp only [Category.assoc, Category.comp_id] at h ⊢
    exact h.trans hf₁
  · have h := MapSpace.cls_comp_eq (MapSpace.comp_cls_eq hf₂ g') g
    simp only [Category.assoc, Category.comp_id] at h ⊢
    exact h.trans hg₂

/-- Sets embed fully faithfully in spaces. -/
theorem isFullyFaithful_discreteMap : IsFullyFaithful discreteMap.{w} := by
  refine componentsAdjunction.{w}.isFullyFaithful_of_counit ?_
  exact (isInvertibleTransformation_nerveHomotopy_iff componentsConstantIso.hom).2
    fun j => inferInstance

/-- The group with two elements, one universe up. -/
abbrev Group₂ : Type (w + 1) := ULift.{w + 1} (Multiplicative (ZMod 2))

/-- Its opposite category, as a nerve. -/
abbrev groupNerve : SSet.{w + 1} := nerve (SingleObj Group₂.{w})

/-- The edge from the point to the discrete space of a point. -/
theorem exists_isInvertibleEdge_point :
    ∃ g : Edge (X := SSet.infinityCategoryOfSpaces.{w}) SSet.kanComplexNerve.point.{w}
      (discreteMap.app _ (nerveEquiv.symm PUnit.{w + 1})), IsInvertibleEdge g := by
  let p : (SSet.kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩ : Kan.{w}) ⟶
      DerivedGeometry.discreteKanComplex.obj PUnit.{w + 1} :=
    ObjectProperty.homMk { app := fun _ => ↾fun _ => PUnit.unit }
  have : IsIso p.hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => stdSimplex.objEquiv.injective
        (SimplexCategory.isTerminalZero.hom_ext _ _),
      fun _ => ⟨stdSimplex.const 0 0 n, rfl⟩⟩
  have hp : IsHomotopyEquivalence p.hom :=
    ⟨inv p.hom, ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (IsIso.hom_inv_id _))⟩,
      ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (IsIso.inv_hom_id _))⟩⟩
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  exact ⟨Edge.mk ((CoherentNerve.ofNerve Kan.{w}).app (op ⦋1⦌) (ComposableArrows.mk₁ p))
      (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl),
    (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_ofNerve p hp)⟩

/-- The endomorphisms of the object of the group form a space equivalent to the points of the
two-point space. -/
theorem exists_isHomotopyEquivalence (x y : groupNerve.{w}.op.op _⦋0⦌) :
    ∃ φ : SSet.mapSpace groupNerve.{w}.op.op x y ⟶
        SSet.mapSpace SSet.infinityCategoryOfSpaces.{w} SSet.kanComplexNerve.point
          SpacesPoint.twoPoints,
      IsHomotopyEquivalence φ := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_point.{w}
  -- restriction along the edge
  obtain ⟨φ₃, -, hφ₃⟩ := (IsUniversalArrow.of_isInvertibleEdge
    (RepresentableExamples.isUniversalArrow_iso (Iso.refl SSet.infinityCategoryOfSpaces.{w})
      SSet.kanComplexNerve.point)
    g hg (Edge.CompStruct.idComp g)) SpacesPoint.twoPoints.{w}
  let e := opFunctorCompOpFunctorIso.app groupNerve.{w}
  obtain ⟨P, -⟩ := MapSpace.exists_iso_of_iso e (x := x) (y := y) rfl rfl
  obtain ⟨Q⟩ := exists_iso_const (e.hom.app _ x) (e.hom.app _ y)
  let two : (nerve (Type w) : SSet.{w + 1}) _⦋0⦌ := nerveEquiv.symm (ULift.{w} (Fin 2))
  obtain ⟨R⟩ := exists_iso_const.{w, w + 1} (E := Type w) (nerveEquiv.symm PUnit.{w + 1}) two
  let k : Group₂.{w} ≃ (PUnit.{w + 1} ⟶ ULift.{w} (Fin 2)) :=
    { toFun := fun t => ↾fun _ => ULift.up (Multiplicative.toAdd t.down : Fin 2)
      invFun := fun f => ULift.up (Multiplicative.ofAdd ((f PUnit.unit).down : ZMod 2))
      left_inv := fun _ => rfl
      right_inv := fun f => rfl }
  let h₂ : (PUnit.{w + 1} ⟶ ULift.{w} (Fin 2)) ≃ Edge (nerveEquiv.symm PUnit.{w + 1}) two :=
    (nerve.homEquiv (x := nerveEquiv.symm PUnit.{w + 1}) (y := two)).symm
  let b : Edge (e.hom.app _ x) (e.hom.app _ y) ≃ Edge (nerveEquiv.symm PUnit.{w + 1}) two :=
    (show Edge (e.hom.app _ x) (e.hom.app _ y) ≃ Group₂.{w} from nerve.homEquiv).trans
      (k.trans h₂)
  let φ₁ := P ≪≫ Q ≪≫ (Functor.const _).mapIso b.toIso ≪≫ R.symm
  have h₁ : IsHomotopyEquivalence φ₁.hom :=
    ⟨φ₁.inv, ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ φ₁.hom_inv_id)⟩,
      ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ φ₁.inv_hom_id)⟩⟩
  have : groupNerve.{w}.op.op.Quasicategory :=
    let _ : groupNerve.{w}.op.Quasicategory := JoyalHorn.quasicategory_op; JoyalHorn.quasicategory_op
  exact ⟨_, isHomotopyEquivalence_comp (isHomotopyEquivalence_comp h₁
    (isFullyFaithful_iff.1 isFullyFaithful_discreteMap (nerveEquiv.symm PUnit.{w + 1}) two)) hφ₃⟩

end RepresentableTwoPoints

end InfinityCat
