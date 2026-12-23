import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.InfinityCat.DiscreteNerveProducts
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Čech conerves in the homotopy category

In the homotopy category of a quasicategory the points of a finite set make the value there of
a power functor a product, so two power functors of one object induce isomorphic functors to it.
Applied in the opposite slice under an edge, two augmented Čech conerves of that edge induce
isomorphic functors to the homotopy category.

## Main results

* `InfinityCat.IsPowerFunctor.nonempty_iso_hoFunctor`: power functors are unique in the
  homotopy category.
* `InfinityCat.IsAugmentedCechNerve.nonempty_iso_hoFunctor`,
  `InfinityCat.IsAugmentedCechConerve.nonempty_iso_hoFunctor`: so are augmented Čech nerves and
  conerves of one edge.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- Functors out of the homotopy category of a nerve are isomorphic when their restrictions to
the category are. -/
theorem nonempty_iso_of_nerve_components {J : Type u} [Category.{u} J] {D : Type*} [Category D]
    {F G : ((truncation 2).obj (nerve J)).HomotopyCategory ⥤ D}
    (φ : ∀ x : J, F.obj (hoObj (nerveEquiv.symm x)) ≅ G.obj (hoObj (nerveEquiv.symm x)))
    (hφ : ∀ {x y : J} (g : x ⟶ y), F.map (homMk (nerve.edgeMk g).toTruncated) ≫ (φ y).hom =
      (φ x).hom ≫ G.map (homMk (nerve.edgeMk g).toTruncated)) : Nonempty (F ≅ G) := by
  refine ⟨Truncated.HomotopyCategory.mkNatIso
    (fun v => eqToIso (congrArg (fun w => F.obj (hoObj w)) (nerveEquiv.symm_apply_apply v).symm) ≪≫
      φ (nerveEquiv v) ≪≫
      eqToIso (congrArg (fun w => G.obj (hoObj w)) (nerveEquiv.symm_apply_apply v))) ?_⟩
  intro v w e
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective w
  obtain ⟨g, hg⟩ := nerve.edgeMk_surjective (SSet.Edge.ofTruncated e)
  obtain rfl : (nerve.edgeMk g).toTruncated = e := congrArg SSet.Edge.toTruncated hg
  exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans
    ((hφ g).trans (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The classes of the images of composable morphisms of a category compose. -/
theorem homotopyHom_edgeMk_map_comp {J : Type u} [Category.{u} J] (F : nerve J ⟶ C) {x y z : J}
    (g : x ⟶ y) (h : y ⟶ z) :
    homotopyHom ((nerve.edgeMk g).map F) ≫ homotopyHom ((nerve.edgeMk h).map F) =
      homotopyHom ((nerve.edgeMk (g ≫ h)).map F) :=
  Truncated.HomotopyCategory.homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff g h (g ≫ h)).2 rfl).some.map F).toTruncated

/-- **Two power functors of one object induce isomorphic functors to the homotopy category.** -/
theorem IsPowerFunctor.nonempty_iso_hoFunctor [Quasicategory C] {c : C _⦋0⦌}
    {F G : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ C} (hF : IsPowerFunctor c F)
    (hG : IsPowerFunctor c G) :
    Nonempty ((SSet.hoFunctor.map F).toFunctor ≅ (SSet.hoFunctor.map G).toFunctor) := by
  obtain ⟨⟨eF, heF⟩, hF⟩ := hF
  obtain ⟨⟨eG, heG⟩, hG⟩ := hG
  have := (isInvertibleEdge_iff_isIso_class eF).1 heF
  have := (isInvertibleEdge_iff_isIso_class eG).1 heG
  let a := asIso (homMk eF.toTruncated) ≪≫ (asIso (homMk eG.toTruncated)).symm
  let LF (n : ℕ) := (nonempty_isLimit_fan_cofanLeg (pointsCofan n) (hF n)).some
  let LG (n : ℕ) := (nonempty_isLimit_fan_cofanLeg (pointsCofan n) (hG n)).some
  let v (n : ℕ) := Fan.IsLimit.lift (LG n) fun i =>
    homotopyHom (cofanLeg (pointsCofan n) F i) ≫ a.hom
  let w (n : ℕ) := Fan.IsLimit.lift (LF n) fun i =>
    homotopyHom (cofanLeg (pointsCofan n) G i) ≫ a.inv
  have hv (n : ℕ) (i : ULift.{u} (Fin n)) : v n ≫ homotopyHom (cofanLeg (pointsCofan n) G i) =
      homotopyHom (cofanLeg (pointsCofan n) F i) ≫ a.hom :=
    Fan.IsLimit.fac (LG n) _ i
  have hw (n : ℕ) (i : ULift.{u} (Fin n)) : w n ≫ homotopyHom (cofanLeg (pointsCofan n) F i) =
      homotopyHom (cofanLeg (pointsCofan n) G i) ≫ a.inv :=
    Fan.IsLimit.fac (LF n) _ i
  refine nonempty_iso_of_nerve_components (fun I => ⟨v I.unop.len, w I.unop.len,
    Fan.IsLimit.hom_ext (LF _) _ _ fun i => ?_, Fan.IsLimit.hom_ext (LG _) _ _ fun i => ?_⟩)
    fun {I J} g => Fan.IsLimit.hom_ext (LG _) _ _ fun i => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (v _ ≫ ·) (hw _ i)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.inv) (hv _ i))).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a.hom_inv_id).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))))
  · exact (Category.assoc _ _ _).trans ((congrArg (w _ ≫ ·) (hv _ i)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.hom) (hw _ i))).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a.inv_hom_id).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))))
  · have h₁ := (Category.assoc _ _ _).trans ((congrArg
      (homotopyHom ((nerve.edgeMk g).map F) ≫ ·) (hv J.unop.len i)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.hom)
        (homotopyHom_edgeMk_map_comp F g (point J.unop.len i).op))))
    have h₂ := (Category.assoc _ _ _).trans ((congrArg (v I.unop.len ≫ ·)
      (homotopyHom_edgeMk_map_comp G g (point J.unop.len i).op)).trans
        (hv I.unop.len (g.unop i)))
    exact h₁.trans h₂.symm

/-- **Two augmented Čech nerves of one edge induce isomorphic functors to the homotopy
category.** -/
theorem IsAugmentedCechNerve.nonempty_iso_hoFunctor [Quasicategory C] {c d : C _⦋0⦌}
    {f : SSet.Edge c d} {X Y : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C}
    (hX : IsAugmentedCechNerve f X) (hY : IsAugmentedCechNerve f Y) :
    Nonempty ((SSet.hoFunctor.map X).toFunctor ≅ (SSet.hoFunctor.map Y).toFunctor) := by
  obtain ⟨F, hF, hFX⟩ := hX
  obtain ⟨G, hG, hGY⟩ := hY
  have := quasicategory_altSliceOver d
  obtain ⟨α⟩ := hF.nonempty_iso_hoFunctor hG
  obtain ⟨β⟩ := hFX.nonempty_iso_hoFunctor
  obtain ⟨γ⟩ := hGY.nonempty_iso_hoFunctor
  simp only [augmentedSimplicialPower, SSet.hoFunctor.map_comp, Cat.Hom.comp_toFunctor] at β γ
  exact ⟨β.symm ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ α) _ ≪≫ γ⟩

/-- An augmented cosimplicial object, read in the opposite, reverses edges. -/
theorem edge_oppositeAugmentedObject (X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C)
    {x y : AugmentedSimplexCategory} (g : x ⟶ y) :
    ((nerve.edgeMk (AsSmall.up.map g.op)).map (oppositeAugmentedObject X)).edge =
      (opEdge ((nerve.edgeMk (AsSmall.up.map g)).map X)).edge :=
  congrArg (fun z => SSet.opObjEquiv.symm (X.app (op ⦋1⦌) z))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The value at a reversed object. -/
theorem oppositeAugmentedObject_app_vertex
    (X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C) (x : AugmentedSimplexCategory) :
    (oppositeAugmentedObject X).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op x))) =
      SSet.opObjEquiv.symm (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj x))) :=
  congrArg (fun z => SSet.opObjEquiv.symm (X.app (op ⦋0⦌) z)) (ComposableArrows.ext₀ rfl)

/-- **Two augmented Čech conerves of one edge induce isomorphic functors to the homotopy
category.** -/
theorem IsAugmentedCechConerve.nonempty_iso_hoFunctor [Quasicategory C] {a b : C _⦋0⦌}
    {f : SSet.Edge a b} {X Y : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (hX : IsAugmentedCechConerve f X) (hY : IsAugmentedCechConerve f Y) :
    Nonempty ((SSet.hoFunctor.map X).toFunctor ≅ (SSet.hoFunctor.map Y).toFunctor) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨θ⟩ := IsAugmentedCechNerve.nonempty_iso_hoFunctor (C := C.op) (f := opEdge f) hY hX
  have key : ∀ {A A' B B' D D' E E' : (SSet.hoFunctor.obj C.op : Cat)} (m : A ⟶ B) (m' : A' ⟶ B')
      (n : D ⟶ E) (n' : D' ⟶ E') (p : A = A') (q : B' = B) (p' : D = D') (q' : E' = E)
      (t₀ : A ⟶ D) (t₁ : B ⟶ E), m = eqToHom p ≫ m' ≫ eqToHom q →
      n = eqToHom p' ≫ n' ≫ eqToHom q' → m ≫ t₁ = t₀ ≫ n →
      m' ≫ eqToHom q ≫ t₁ ≫ eqToHom q'.symm = (eqToHom p.symm ≫ t₀ ≫ eqToHom p') ≫ n' := by
    intro A A' B B' D D' E E' m m' n n' p q p' q' t₀ t₁ hm hn h
    subst p q p' q'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm hn ⊢
    subst hm hn
    exact h
  let θ' (x : AugmentedSimplexCategory) :=
    eqToIso (congrArg hoObj (oppositeAugmentedObject_app_vertex Y x).symm) ≪≫
      θ.app (hoObj (nerveEquiv.symm (AsSmall.up.obj (op x)))) ≪≫
      eqToIso (congrArg hoObj (oppositeAugmentedObject_app_vertex X x))
  have hθ {x y : AugmentedSimplexCategory} (g : x ⟶ y) :
      homMk (opEdge ((nerve.edgeMk (AsSmall.up.map g)).map Y)).toTruncated ≫ (θ' x).hom =
        (θ' y).hom ≫ homMk (opEdge ((nerve.edgeMk (AsSmall.up.map g)).map X)).toTruncated := by
    obtain ⟨pY, qY, eY⟩ := exists_homMk_eq_of_edge_eq _ _ (edge_oppositeAugmentedObject Y g)
    obtain ⟨pX, qX, eX⟩ := exists_homMk_eq_of_edge_eq _ _ (edge_oppositeAugmentedObject X g)
    have hn := θ.hom.naturality (homMk
      (V := (truncation 2).obj (nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ)))
      (nerve.edgeMk ((AsSmall.up : _ ⥤ AsSmall.{u} AugmentedSimplexCategoryᵒᵖ).map g.op)).toTruncated)
    exact key _ _ _ _ pY qY pX qX _ _ eY eX hn
  choose q hq using fun x => TwoCells.exists_homMk_eq (θ' x).hom
  choose e he using fun x => exists_opEdge_eq (q x)
  have hinv (x) : IsIso (homMk (e x).toTruncated) :=
    (isInvertibleEdge_iff_isIso_class _).1 ((isInvertibleEdge_opEdge_iff _).1
      ((isInvertibleEdge_iff_isIso_class _).2 (he x ▸ hq x ▸ (θ' x).isIso_hom)))
  refine nonempty_iso_of_nerve_components (fun x => @asIso _ _ _ _ _ (hinv (AsSmall.down.obj x)))
    fun {x y} g => ?_
  have he' (x) : homMk (opEdge (e x)).toTruncated = (θ' x).hom :=
    (congrArg (fun z : SSet.Edge (X := C.op) _ _ => homMk z.toTruncated) (he x)).trans (hq x)
  exact (homMk_opEdge_comp_eq ((congrArg (_ ≫ ·) (he' _)).trans
    ((hθ (AsSmall.down.map g)).trans (congrArg (· ≫ _) (he' _).symm)))).symm

end InfinityCat

end
