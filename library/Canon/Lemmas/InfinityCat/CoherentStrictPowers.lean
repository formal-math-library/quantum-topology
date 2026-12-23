import Canon.Lemmas.InfinityCat.CoherentSliceNerve
import Canon.Lemmas.InfinityCat.CoherentStrictPullback
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.UnderObjectsOpposite

/-!
# Strict powers over an object of a simplicial category

Let `Q` be a functor from the opposite of finite sets to a simplicial category with Kan mapping
objects, and let `Q n` map to an object `o`, naturally in `n`.  When the maps into `Q n` are the
strict fibre products, over the maps into `o`, of the maps into the value at the point, and
composition with the map of that value to `o` is a Kan fibration, `Q` is a power functor in the
slice of the coherent nerve over `o`.  This is the statement on copowers under an object of
`CoherentSliceNerve`, read in the opposite category.

## Main definitions and results

* `CoherentNerve.unopNerveIso C`: the opposite of the coherent nerve of `Cᵒᵖ` is that of `C`.
* `CoherentNerve.exists_isPowerFunctor_of_strictPowers`: the theorem.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

/-- An isomorphism takes a power functor to a power functor. -/
theorem IsPowerFunctor.comp_isIso {C D : SSet.{u}} {c : C _⦋0⦌}
    {F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ C} (hF : IsPowerFunctor c F) (G : C ⟶ D) [IsIso G] :
    IsPowerFunctor (G.app _ c) (F ≫ G) := by
  obtain ⟨⟨e, he⟩, h⟩ := hF
  refine ⟨⟨e.map G, he.map G⟩, fun n => ?_⟩
  have hp : pointsCocone (F ≫ G) n = pointsCocone F n ≫ opFunctor.map G := by
    simp only [pointsCocone, CategoryTheory.Functor.map_comp, Category.assoc]
  exact hp ▸ (isColimitCocone_comp_iso_iff (opFunctor.map G) _ _).2 (h n)

/-- An isomorphism identifies the slices over a vertex and over its image. -/
theorem altSliceOver.exists_isIso {W W' : SSet.{u}} (I : W ≅ W') {x : W _⦋0⦌} {x' : W' _⦋0⦌}
    (hx : I.hom.app _ x = x') :
    ∃ G : altSliceOver (yonedaEquiv.symm x) ⟶ altSliceOver (yonedaEquiv.symm x'), IsIso G ∧
      G ≫ altSliceOver.forget (yonedaEquiv.symm x') =
        altSliceOver.forget (yonedaEquiv.symm x) ≫ I.hom ∧
      ∀ (ε : W _⦋1⦌) (hε : W.δ 0 ε = x) (ε' : W' _⦋1⦌) (hε' : W'.δ 0 ε' = x'),
        I.hom.app _ ε = ε' → G.app _ (coneVertex x ε hε) = coneVertex x' ε' hε' := by
  obtain ⟨G, hG, hGf, hGv⟩ := altSliceOver.exists_map I.hom hx
  obtain ⟨G', hG', -, -⟩ := altSliceOver.exists_map I.inv (x := x') (x' := x)
    (by rw [← hx]; exact I.hom_inv_id_app_apply _ x)
  refine ⟨G, ⟨G', altSliceOver.hom_ext_cocone ?_, altSliceOver.hom_ext_cocone ?_⟩, hGf,
    fun ε hε ε' hε' h => (hGv ε hε).trans (coneVertex_congr h _ _)⟩
  · rw [comp_whiskerRight_assoc, hG', ← Category.assoc, hG, Category.assoc, I.hom_inv_id,
      Category.comp_id, id_whiskerRight, Category.id_comp]
  · rw [comp_whiskerRight_assoc, hG, ← Category.assoc, hG', Category.assoc, I.inv_hom_id,
      Category.comp_id, id_whiskerRight, Category.id_comp]

end InfinityCat

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

variable (C) in
/-- The opposite of the coherent nerve of the opposite category is the coherent nerve. -/
def unopNerveIso : (SimplicialNerve Cᵒᵖ).op ≅ SimplicialNerve C :=
  opFunctor.mapIso (opNerveIso C) ≪≫ opFunctorCompOpFunctorIso.app (SimplicialNerve C)

/-- The isomorphism takes a chain of morphisms to the reversed chain. -/
theorem unopNerveIso_app_ofNerve {n : ℕ} (x : (nerve Cᵒᵖ) _⦋n⦌) :
    (unopNerveIso C).hom.app _ (opObjEquiv.symm ((ofNerve Cᵒᵖ).app _ x)) =
      (ofNerve C).app _ (opObjEquiv ((nerveOppositeIso C).hom.app _ x)) :=
  enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- The isomorphism takes the vertex of an object to its vertex. -/
theorem unopNerveIso_app_vertexOf (x : C) :
    (unopNerveIso C).hom.app _ (opObjEquiv.symm (vertexOf (op x))) = vertexOf x :=
  (unopNerveIso_app_ofNerve _).trans (congrArg ((ofNerve C).app _) (ComposableArrows.ext₀ rfl))

/-- The isomorphism takes the edge of a morphism to its edge. -/
theorem unopNerveIso_app_morphismEdge {x y : C} (g : x ⟶ y) :
    (unopNerveIso C).hom.app _ (opEdge (morphismEdge g.op)).edge = (morphismEdge g).edge :=
  (unopNerveIso_app_ofNerve _).trans (congrArg ((ofNerve C).app _)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- A morphism is invertible in the opposite category if it is in the category. -/
theorem isInvertibleEdge_morphismEdge_op {x y : C} {g : x ⟶ y}
    (hg : IsInvertibleEdge (morphismEdge g)) : IsInvertibleEdge (morphismEdge g.op) := by
  refine (isInvertibleEdge_opEdge_iff _).1
    (isInvertibleEdge_of_edge_eq ?_ (hg.map (unopNerveIso C).inv))
  refine (congrArg ((unopNerveIso C).inv.app _) (unopNerveIso_app_morphismEdge g).symm).trans ?_
  exact (unopNerveIso C).hom_inv_id_app_apply _ _

variable {A : Type (max u v)} [Category.{max u v} A]

/-- The isomorphism takes a functor read in the opposite categories to the functor. -/
theorem opFunctor_map_nerveFunctor_rightOp (Q : Aᵒᵖ ⥤ C) :
    (nerveOppositeIso A).hom ≫ opFunctor.map (nerveFunctor Q.rightOp) ≫ (unopNerveIso C).hom =
      nerveFunctor Q := by
  refine SSet.hom_ext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (unopNerveIso_app_ofNerve _).trans (congrArg ((ofNerve C).app _) ?_)
  have key : ∀ {i j i' j' : Fin (n + 1)} (f : i ⟶ j) (f' : i' ⟶ j'), i = i' → j = j' →
      HEq ((x ⋙ Q).map f) ((x ⋙ Q).map f') := by
    rintro i j _ _ f f' rfl rfl
    rw [Subsingleton.elim f f']
  refine Functor.hext (fun i => ?_) fun i j f => ?_
  · exact congrArg (x ⋙ Q).obj (Fin.rev_rev i)
  · exact key _ f (Fin.rev_rev i) (Fin.rev_rev j)

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- In the slice under an object the edge of a map under it is invertible as soon as its image
is. -/
theorem exists_isInvertibleEdge_edgeVertex {o a b : C} (i : o ⟶ a) (g : a ⟶ b)
    (hg : IsInvertibleEdge (morphismEdge g)) :
    ∃ e : SSet.Edge (altSlice.edgeVertex (vertexOf o) (morphismEdge (i ≫ g)))
      (altSlice.edgeVertex (vertexOf o) (morphismEdge i)), IsInvertibleEdge e := by
  let P : AsSmall.{max u v} (Fin 2) ⥤ C := AsSmall.down ⋙ ComposableArrows.mk₁ g
  let η : (Functor.const _).obj o ⟶ P :=
    { app := fun a => match a with
        | ⟨0⟩ => i
        | ⟨1⟩ => i ≫ g
      naturality := fun a b h => by
        match a, b with
        | ⟨0⟩, ⟨0⟩ =>
          refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
          exact congrArg (_ ≫ ·) (P.map_id _).symm
        | ⟨0⟩, ⟨1⟩ => exact Category.id_comp _
        | ⟨1⟩, ⟨1⟩ =>
          refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
          exact congrArg (_ ≫ ·) (P.map_id _).symm
        | ⟨1⟩, ⟨0⟩ => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h.down) (by decide) }
  let W := toUnderSlice η
  let ν : SSet.Edge (X := nerve (AsSmall.{max u v} (Fin 2))) (nerveEquiv.symm ⟨0⟩)
      (nerveEquiv.symm ⟨1⟩) := nerve.edgeMk (AsSmall.up.map (homOfLE (Fin.zero_le 1)))
  let f := ν.map W
  have hq := altSlice.leftFibrations_forget
    (SSet.const (vertexOf o) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)
  have : SSet.Quasicategory (underSlice o) := by
    have := hq.innerFibration
    exact SSet.quasicategory_of_innerFibration (altSlice.forget
      (SSet.const (vertexOf o) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C))
  have hW : W ≫ altSlice.forget _ = nerveFunctor P := altSlice.lift_forget' _ _ _ _
  have hf : IsInvertibleEdge f := by
    refine (isInvertibleEdge_iff_isIso_class _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (hq.isInvertibleEdge_of_map ?_))
    refine ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ((isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f' := f.map (altSlice.forget _)) ?_ hg)) :)
    refine Eq.trans ?_ (congrArg (fun η : nerve (AsSmall.{max u v} (Fin 2)) ⟶
      SimplicialNerve C => η.app (op ⦋1⦌) ν.edge) hW).symm
    exact congrArg (fun c => (ofNerve C).app (op ⦋1⦌) c)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  obtain ⟨g', -, ⟨s⟩, -⟩ := id hf
  have hg' : IsInvertibleEdge g' := by
    have := (isInvertibleEdge_iff_isIso_class f).1 hf
    refine (isInvertibleEdge_iff_isIso_class g').2 ?_
    have hs := (SSet.Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
    rw [IsIso.eq_inv_of_hom_inv_id hs]
    infer_instance
  have h₁ : W.app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩) =
      altSlice.edgeVertex (vertexOf o) (morphismEdge (i ≫ g)) := toUnderSlice_app_vertex _ _
  have h₀ : W.app (op ⦋0⦌) (nerveEquiv.symm ⟨0⟩) =
      altSlice.edgeVertex (vertexOf o) (morphismEdge i) := toUnderSlice_app_vertex _ _
  exact ⟨g'.ofEq h₁ h₀, isInvertibleEdge_of_edge_eq (f := g') (f' := g'.ofEq h₁ h₀) rfl hg'⟩

/-- Strict copowers under `o` are powers in the slice of the opposite over `o`. -/
theorem isPowerFunctor_oppositePower_toUnderSlice {o b : C}
    {G : FintypeCat.Skeleton.{max u v} ⥤ C} (η : (Functor.const _).obj o ⟶ G)
    [∀ y : C, Fibration (sPrecomp (η.app (FintypeCat.Skeleton.mk 1)) y)]
    (hη : ∀ (n : ℕ) (y : C) (d : SimplexCategoryᵒᵖ) (z : (sHom o y).obj d)
      (w : ULift.{max u v} (Fin n) → (sHom (G.obj (FintypeCat.Skeleton.mk 1)) y).obj d),
      (∀ i, sComp (constSimplex (η.app (FintypeCat.Skeleton.mk 1)) d) (w i) = z) →
        ∃! x : (sHom (G.obj (FintypeCat.Skeleton.mk n)) y).obj d,
          sComp (constSimplex (η.app (FintypeCat.Skeleton.mk n)) d) x = z ∧
            ∀ i, sComp (constSimplex (G.map (point n i)) d) x = w i)
    (g : G.obj (FintypeCat.Skeleton.mk 1) ⟶ b) (hg : IsInvertibleEdge (morphismEdge g)) :
    IsPowerFunctor (altSliceOver.coneVertex (opObjEquiv.symm (vertexOf o))
        (opEdge (morphismEdge (η.app (FintypeCat.Skeleton.mk 1) ≫ g))).edge
        (opEdge (morphismEdge (η.app (FintypeCat.Skeleton.mk 1) ≫ g))).tgt_eq)
      (altSlice.oppositePower (toUnderSlice η)) := by
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_edgeVertex (η.app (FintypeCat.Skeleton.mk 1)) g hg
  have h := altSlice.isPowerFunctor_oppositePower (toUnderSlice η)
    (altSlice.edgeVertex (vertexOf o) (morphismEdge (η.app (FintypeCat.Skeleton.mk 1) ≫ g)))
    (e.ofEq rfl (toUnderSlice_app_vertex η _).symm)
    (isInvertibleEdge_of_edge_eq (f := e) rfl he)
    (fun n => isColimitCocone_toUnderSlice η n (hη n))
  rwa [altSlice.toOverOp_edgeVertex] at h

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- A power functor given by a functor on the opposite categories, read in the category itself. -/
theorem exists_isPowerFunctor_of_oppositePower {o c : C} (f : c ⟶ o)
    {Q : FintypeCat.Skeleton.{max u v}ᵒᵖ ⥤ C} {η : (Functor.const _).obj (op o) ⟶ Q.rightOp}
    (h : IsPowerFunctor (altSliceOver.coneVertex (opObjEquiv.symm (vertexOf (op o)))
        (opEdge (morphismEdge f.op)).edge (opEdge (morphismEdge f.op)).tgt_eq)
      (altSlice.oppositePower (toUnderSlice η))) :
    ∃ P : nerve FintypeCat.Skeleton.{max u v}ᵒᵖ ⟶ altSliceOver (yonedaEquiv.symm (vertexOf o)),
      IsPowerFunctor (altSliceOver.coneVertex _ (morphismEdge f).edge (morphismEdge f).tgt_eq) P ∧
        P ≫ altSliceOver.forget _ = nerveFunctor Q := by
  obtain ⟨G, _, hGf, hGv⟩ := altSliceOver.exists_isIso (unopNerveIso C)
    (unopNerveIso_app_vertexOf o)
  refine ⟨altSlice.oppositePower (toUnderSlice η) ≫ G, ?_, ?_⟩
  · have h := h.comp_isIso G
    rwa [hGv _ _ _ (morphismEdge f).tgt_eq (unopNerveIso_app_morphismEdge f)] at h
  · have h : toUnderSlice η ≫ altSlice.forget _ = nerveFunctor Q.rightOp :=
      altSlice.lift_forget' _ _ _ _
    have h' : altSlice.oppositePower (toUnderSlice η) ≫ altSliceOver.forget _ =
        (nerveOppositeIso _).hom ≫ opFunctor.map (nerveFunctor Q.rightOp) := by
      rw [altSlice.oppositePower, Category.assoc, Category.assoc, altSlice.toOverOp_forget,
        ← Functor.map_comp, h]
    rw [Category.assoc, hGf, ← Category.assoc, h', Category.assoc]
    exact opFunctor_map_nerveFunctor_rightOp Q

/-- **Strict powers over an object are powers in the slice.**  Let `Q` be a functor on finite sets
with a family of maps to `o`, such that composition with the map of the point is a Kan fibration
and the maps into `Q n` are the strict fibre products over those into `o` of the maps into the
value at the point.  Then `Q` is a power functor in the slice over `o`. -/
theorem exists_isPowerFunctor_of_strictPowers {o c : C}
    {Q : FintypeCat.Skeleton.{max u v}ᵒᵖ ⥤ C} (π : Q ⟶ (Functor.const _).obj o)
    (hπ : ∀ T : C, Fibration (eHomWhiskerLeft SSet T (π.app (op (FintypeCat.Skeleton.mk 1)))))
    (hQ : ∀ (n : ℕ) (T : C) (d : SimplexCategoryᵒᵖ) (z : (sHom T o).obj d)
      (w : ULift.{max u v} (Fin n) → (sHom T (Q.obj (op (FintypeCat.Skeleton.mk 1)))).obj d),
      (∀ i, sComp (w i) (constSimplex (π.app (op (FintypeCat.Skeleton.mk 1))) d) = z) →
        ∃! x : (sHom T (Q.obj (op (FintypeCat.Skeleton.mk n)))).obj d,
          sComp x (constSimplex (π.app (op (FintypeCat.Skeleton.mk n))) d) = z ∧
            ∀ i, sComp x (constSimplex (Q.map (point n i).op) d) = w i)
    {g : c ⟶ Q.obj (op (FintypeCat.Skeleton.mk 1))} (hg : IsInvertibleEdge (morphismEdge g))
    {f : c ⟶ o} (hf : g ≫ π.app _ = f) :
    ∃ P : nerve FintypeCat.Skeleton.{max u v}ᵒᵖ ⟶ altSliceOver (yonedaEquiv.symm (vertexOf o)),
      IsPowerFunctor (altSliceOver.coneVertex _ (morphismEdge f).edge (morphismEdge f).tgt_eq) P ∧
        P ≫ altSliceOver.forget _ = nerveFunctor Q := by
  subst hf
  have : ∀ A B : Cᵒᵖ, KanComplex (sHom A B) := fun A B =>
    inferInstanceAs (KanComplex (sHom B.unop A.unop))
  let η : (Functor.const _).obj (op o) ⟶ Q.rightOp :=
    { app := fun a => (π.app (op a)).op
      naturality := fun a b h => (Quiver.Hom.unop_inj (π.naturality h.op)).symm }
  have : ∀ T : Cᵒᵖ, Fibration (sPrecomp (η.app (FintypeCat.Skeleton.mk 1)) T) := fun T => by
    have := hπ T.unop
    rw [← sPrecomp_op] at this
    exact this
  refine exists_isPowerFunctor_of_oppositePower (η := η) (g ≫ π.app _) ?_
  refine isPowerFunctor_oppositePower_toUnderSlice (C := Cᵒᵖ) η (fun n T d z w hw => ?_) g.op
    (isInvertibleEdge_morphismEdge_op hg)
  obtain ⟨x, ⟨h₁, h₂⟩, hu⟩ := hQ n T.unop d z w hw
  exact ⟨x, ⟨h₁, h₂⟩, fun y hy => hu y hy⟩

end CoherentNerve
