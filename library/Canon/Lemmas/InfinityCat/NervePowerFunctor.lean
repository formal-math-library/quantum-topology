import Canon.Lemmas.InfinityCat.NerveCechConerve

/-!
# Conerves of a category as conerves in its nerve

An augmented cosimplicial object of a category with the universal property of the Čech conerve of
its augmentation is an augmented Čech conerve in the nerve, with the power functor whose values
are its terms.

## Main definitions and results

* `InfinityCat.conerveTerm`: the term at a finite set.
* `InfinityCat.conervePowers`: the power functor of a conerve, over the opposite category.
* `InfinityCat.exists_powerFunctor_nerve`: the augmented Čech conerve in the nerve.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- The term of an augmented cosimplicial object at a finite set. -/
def conerveTerm (n : ℕ) : AugmentedSimplexCategory :=
  Nat.casesOn n WithInitial.star fun m => WithInitial.of ⦋m⦌

/-- The inclusion of a point in a term. -/
def conervePoint (n : ℕ) : Fin n →
    ((WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ⟶ conerveTerm n) :=
  Nat.casesOn n (fun i => i.elim0) fun m i =>
    WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)

variable {C : Type u} [SmallCategory C] {Φ : AugmentedSimplexCategory ⥤ C}
  (hΦ : ∀ (n : ℕ) (T : C) (g : Fin (n + 1) → (Φ.obj (WithInitial.of ⦋0⦌) ⟶ T)),
    (∀ i j, Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)) ≫ g i =
      Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)) ≫ g j) →
    ∃! h : Φ.obj (WithInitial.of ⦋n⦌) ⟶ T,
      ∀ i, Φ.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ h = g i)

include hΦ in
/-- Maps out of a term are a map out of the augmentation and compatible maps out of the points. -/
theorem existsUnique_desc_conerveTerm (n : ℕ) {T : C} (t : Φ.obj WithInitial.star ⟶ T)
    (g : Fin n → (Φ.obj (WithInitial.of ⦋0⦌) ⟶ T))
    (hg : ∀ i, Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)) ≫ g i = t) :
    ∃! h : Φ.obj (conerveTerm n) ⟶ T,
      Φ.map (WithInitial.starInitial.to (conerveTerm n)) ≫ h = t ∧
        ∀ i, Φ.map (conervePoint n i) ≫ h = g i := by
  cases n with
  | zero =>
    have h₀ : Φ.map (WithInitial.starInitial.to (conerveTerm 0)) = 𝟙 (Φ.obj WithInitial.star) :=
      (congrArg Φ.map (WithInitial.starInitial.hom_ext _ (𝟙 _))).trans (Φ.map_id _)
    refine ⟨t, ⟨?_, fun i => i.elim0⟩, fun h hh => ?_⟩
    · rw [h₀]
      exact Category.id_comp t
    · refine Eq.trans ?_ hh.1
      rw [h₀]
      exact (Category.id_comp h).symm
  | succ n =>
    obtain ⟨h, hh, hu⟩ := hΦ n T g fun i j => (hg i).trans (hg j).symm
    refine ⟨h, ⟨?_, hh⟩, fun h' hh' => hu h' hh'.2⟩
    rw [WithInitial.starInitial.hom_ext (WithInitial.starInitial.to (conerveTerm (n + 1)))
      (WithInitial.starInitial.to _ ≫ conervePoint (n + 1) 0), Φ.map_comp]
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (hh 0)).trans (hg 0)

/-- The terms under the augmentation, with the maps of finite sets. -/
def conerveTermMap {a b : ℕ} (α : Fin a → Fin b) : Φ.obj (conerveTerm a) ⟶ Φ.obj (conerveTerm b) :=
  (existsUnique_desc_conerveTerm hΦ a (Φ.map (WithInitial.starInitial.to (conerveTerm b)))
    (fun i => Φ.map (conervePoint b (α i))) fun i => by
      rw [← Φ.map_comp]
      exact congrArg Φ.map (WithInitial.starInitial.hom_ext _ _)).choose

/-- The map of a map of finite sets commutes with the augmentations and the points. -/
theorem conerveTermMap_spec {a b : ℕ} (α : Fin a → Fin b) :
    Φ.map (WithInitial.starInitial.to (conerveTerm a)) ≫ conerveTermMap hΦ α =
        Φ.map (WithInitial.starInitial.to (conerveTerm b)) ∧
      ∀ i, Φ.map (conervePoint a i) ≫ conerveTermMap hΦ α = Φ.map (conervePoint b (α i)) :=
  (existsUnique_desc_conerveTerm hΦ a (Φ.map (WithInitial.starInitial.to (conerveTerm b)))
    (fun i => Φ.map (conervePoint b (α i))) fun i => by
      rw [← Φ.map_comp]
      exact congrArg Φ.map (WithInitial.starInitial.hom_ext _ _)).choose_spec.1

/-- A map compatible with the augmentations and the points is the map of its map of finite
sets. -/
theorem eq_conerveTermMap {a b : ℕ} {α : Fin a → Fin b}
    {h : Φ.obj (conerveTerm a) ⟶ Φ.obj (conerveTerm b)}
    (h₀ : Φ.map (WithInitial.starInitial.to (conerveTerm a)) ≫ h =
      Φ.map (WithInitial.starInitial.to (conerveTerm b)))
    (h₁ : ∀ i, Φ.map (conervePoint a i) ≫ h = Φ.map (conervePoint b (α i))) :
    h = conerveTermMap hΦ α :=
  (existsUnique_desc_conerveTerm hΦ a _ _ fun i => by
      rw [← Φ.map_comp]
      exact congrArg Φ.map (WithInitial.starInitial.hom_ext _ _)).choose_spec.2 h ⟨h₀, h₁⟩

/-- The power functor of a conerve, over the opposite category. -/
def conervePowers : FintypeCat.Skeleton.{u}ᵒᵖ ⥤ Over (op (Φ.obj WithInitial.star)) where
  obj a := Over.mk (Φ.map (WithInitial.starInitial.to (conerveTerm a.unop.len))).op
  map {a b} α := Over.homMk (conerveTermMap hΦ fun i => (α.unop ⟨i⟩).down).op
    (congrArg Quiver.Hom.op (conerveTermMap_spec hΦ _).1)
  map_id a := by
    ext
    exact congrArg Quiver.Hom.op (eq_conerveTermMap hΦ (Category.comp_id _)
      fun i => Category.comp_id _).symm
  map_comp {a b c} α β := by
    ext
    refine congrArg Quiver.Hom.op (eq_conerveTermMap hΦ ?_ fun i => ?_).symm
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (conerveTermMap_spec hΦ _).1).trans (conerveTermMap_spec hΦ _).1)
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ((conerveTermMap_spec hΦ _).2 i)).trans ((conerveTermMap_spec hΦ _).2 _))

/-- The terms of a conerve are the products of its powers. -/
theorem nonempty_isColimit_conervePowers (n : ℕ) :
    Nonempty (IsColimit ((conervePowers hΦ).rightOp.mapCocone (pointsCofan.{u} n))) := by
  have hp : ∀ i : ULift.{u} (Fin n), conerveTermMap hΦ (fun j => (point n i ⟨j⟩).down) =
      Φ.map (conervePoint n i.down) := fun i => by
    refine (eq_conerveTermMap hΦ ?_ fun j => ?_).symm
    · exact (Φ.map_comp _ _).symm.trans
        (congrArg Φ.map (WithInitial.starInitial.hom_ext _ _))
    · obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
      refine (Φ.map_comp _ _).symm.trans (congrArg Φ.map ?_)
      exact (congrArg (· ≫ conervePoint n i.down) ((congrArg WithInitial.incl.map
        (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))).trans
          (WithInitial.incl.map_id _))).trans (Category.id_comp _)
  have hs : ∀ s : Cocone (Discrete.functor (fun _ : ULift.{u} (Fin n) =>
      FintypeCat.Skeleton.mk.{u} 1) ⋙ (conervePowers hΦ).rightOp),
      ∃! h : Φ.obj (conerveTerm n) ⟶ s.pt.unop.left.unop,
        Φ.map (WithInitial.starInitial.to (conerveTerm n)) ≫ h = s.pt.unop.hom.unop ∧
          ∀ i, Φ.map (conervePoint n i) ≫ h = (s.ι.app ⟨⟨i⟩⟩).unop.left.unop := fun s =>
    existsUnique_desc_conerveTerm hΦ n _ _ fun i =>
      congrArg Quiver.Hom.unop (Over.w (s.ι.app ⟨⟨i⟩⟩).unop)
  refine ⟨⟨fun s => (Over.homMk (hs s).choose.op
    (congrArg Quiver.Hom.op (hs s).choose_spec.1.1) :
      s.pt.unop ⟶ (conervePowers hΦ).obj (op (FintypeCat.Skeleton.mk n))).op, fun s j => ?_,
    fun s m hm => ?_⟩⟩
  · obtain ⟨i⟩ := j
    refine Quiver.Hom.unop_inj (Over.OverMorphism.ext (Quiver.Hom.unop_inj ?_))
    exact (congrArg (· ≫ (hs s).choose) (hp i)).trans ((hs s).choose_spec.1.2 i.down)
  · refine Quiver.Hom.unop_inj (Over.OverMorphism.ext (Quiver.Hom.unop_inj ?_))
    refine (hs s).choose_spec.2 _ ⟨congrArg Quiver.Hom.unop (Over.w m.unop), fun i => ?_⟩
    exact (congrArg (· ≫ m.unop.left.unop) (hp ⟨i⟩).symm).trans
      (congrArg (fun φ => φ.unop.left.unop) (hm ⟨⟨i⟩⟩))

/-- The term at the finite set of an object. -/
theorem conerveTerm_len (x : AugmentedSimplexCategory) :
    conerveTerm (augmentedSimplexToFin.{u}.obj x).len = x := by
  cases x <;> rfl

/-- The powers restrict to the conerve. -/
theorem nonempty_iso_conervePowers :
    Nonempty ((AsSmall.down.{0, 0, u} ⋙ augmentedSimplexToFin.op) ⋙ conervePowers hΦ ⋙
      Over.forget _ ≅ AsSmall.down.{0, 0, u} ⋙ Φ.op) := by
  have key : ∀ {x y : AugmentedSimplexCategory} (φ : x ⟶ y),
      conerveTermMap hΦ (fun i => ((augmentedSimplexToFin.{u}.map φ) ⟨i⟩).down) =
        Φ.map (eqToHom (conerveTerm_len.{u} x)) ≫ Φ.map φ ≫
          Φ.map (eqToHom (conerveTerm_len.{u} y).symm) := fun {x y} φ => by
    refine (eq_conerveTermMap hΦ ?_ fun i => ?_).symm
    · simp only [← Φ.map_comp]
      exact congrArg Φ.map (WithInitial.starInitial.hom_ext _ _)
    · simp only [← Φ.map_comp]
      refine congrArg Φ.map ?_
      rcases x with m | _
      swap
      · exact i.elim0
      rcases y with p | _
      swap
      · exact φ.elim
      · refine (congrArg (fun e => conervePoint _ i ≫ e)
          (show eqToHom (conerveTerm_len.{u} (WithInitial.of m)) ≫ φ ≫
            eqToHom (conerveTerm_len.{u} (WithInitial.of p)).symm = φ from
            (Category.id_comp _).trans (Category.comp_id _))).trans ?_
        exact (WithInitial.incl.map_comp _ _).symm.trans
          (congrArg WithInitial.incl.map (SimplexCategory.const_comp _ _ _))
  refine ⟨NatIso.ofComponents (fun x => (Φ.mapIso
    (eqToIso (conerveTerm_len.{u} (AsSmall.down.obj x).unop).symm)).op) fun {x y} f => ?_⟩
  refine Quiver.Hom.unop_inj ?_
  change Φ.map (eqToHom (conerveTerm_len.{u} (AsSmall.down.obj y).unop).symm) ≫
    conerveTermMap hΦ (fun i => ((augmentedSimplexToFin.{u}.map (AsSmall.down.map f).unop) ⟨i⟩).down) =
      Φ.map (AsSmall.down.map f).unop ≫
        Φ.map (eqToHom (conerveTerm_len.{u} (AsSmall.down.obj x).unop).symm)
  rw [key]
  simp only [← Category.assoc, ← Φ.map_comp, eqToHom_trans, eqToHom_refl, Category.id_comp]

include hΦ in
/-- **A conerve of a category is an augmented Čech conerve in its nerve**, with the power functor
whose edges are the maps out of the augmentation. -/
theorem exists_powerFunctor_nerve :
    ∃ P : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ altSliceOver (SSet.yonedaEquiv.symm
        (opObjEquiv.symm (nerveEquiv.symm (Φ.obj WithInitial.star)) : (nerve C).op _⦋0⦌)),
      IsPowerFunctor (altSliceOver.coneVertex _
        (opEdge (nerve.edgeMk (Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌))))).edge
        (opEdge (nerve.edgeMk (Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌))))).tgt_eq) P ∧
      AreNaturallyEquivalent (augmentedSimplicialPower P ≫ altSliceOver.forget _)
        (oppositeAugmentedObject (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ))) ∧
      ∀ (n : ℕ) (y : (nerve C : SSet.{u}) _⦋0⦌)
        (e : SSet.Edge (nerveEquiv.symm (Φ.obj WithInitial.star)) y),
        P.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n))) =
            altSliceOver.coneVertex _ (opEdge e).edge (opEdge e).tgt_eq →
          e.edge = ComposableArrows.mk₁ (Φ.map (WithInitial.starInitial.to (conerveTerm n))) := by
  let a := op (Φ.obj WithInitial.star)
  let I := nerveOppositeIso C
  have ha : I.hom.app (op ⦋0⦌) (nerveEquiv.symm a) =
      (opObjEquiv.symm (nerveEquiv.symm (Φ.obj WithInitial.star)) : (nerve C).op _⦋0⦌) :=
    congrArg opObjEquiv.symm (ComposableArrows.ext₀ rfl)
  obtain ⟨G, hG, hGforget, hGv⟩ := altSliceOver.exists_map (x := nerveEquiv.symm a) I.hom ha
  obtain ⟨G', hG', -, -⟩ := altSliceOver.exists_map
    (x := (opObjEquiv.symm (nerveEquiv.symm (Φ.obj WithInitial.star)) : (nerve C).op _⦋0⦌)) I.inv
    (x' := nerveEquiv.symm a) (by
      rw [← ha]
      exact congrArg (fun φ : nerve Cᵒᵖ ⟶ nerve Cᵒᵖ => φ.app (op ⦋0⦌) (nerveEquiv.symm a))
        I.hom_inv_id)
  have : IsIso G := ⟨G', altSliceOver.hom_ext_cocone
      (by rw [comp_whiskerRight_assoc, hG', ← Category.assoc, hG, Category.assoc, I.hom_inv_id,
        Category.comp_id, id_whiskerRight, Category.id_comp]),
    altSliceOver.hom_ext_cocone
      (by rw [comp_whiskerRight_assoc, hG, ← Category.assoc, hG', Category.assoc, I.inv_hom_id,
        Category.comp_id, id_whiskerRight, Category.id_comp])⟩
  have := isIso_overToSlice a
  let Q := conervePowers hΦ
  have hmk : ∀ {y : C} (u : Φ.obj WithInitial.star ⟶ y),
      I.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ u.op) =
        (opEdge (nerve.edgeMk u)).edge := fun u =>
    congrArg opObjEquiv.symm (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hv : ∀ n, (nerveMap Q ≫ overToSlice a ≫ G).app (op ⦋0⦌)
      (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n))) = altSliceOver.coneVertex _
        (opEdge (nerve.edgeMk (Φ.map (WithInitial.starInitial.to (conerveTerm n))))).edge
        (opEdge (nerve.edgeMk (Φ.map (WithInitial.starInitial.to (conerveTerm n))))).tgt_eq :=
    fun n => by
      let u := Φ.map (WithInitial.starInitial.to (conerveTerm n))
      refine ((congrArg (fun z => G.app (op ⦋0⦌) ((overToSlice a).app (op ⦋0⦌) z))
        (ComposableArrows.ext₀ rfl : (nerveMap Q).app (op ⦋0⦌)
          (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n))) = nerveEquiv.symm (Over.mk u.op))).trans
        ((congrArg (G.app (op ⦋0⦌)) (overToSlice_app_mk a u.op)).trans (hGv _ _))).trans ?_
      exact altSliceOver.coneVertex_congr (hmk u) _ _
  refine ⟨nerveMap Q ≫ overToSlice a ≫ G, ⟨?_, fun n => ?_⟩, ?_, fun n y e he => ?_⟩
  · rw [hv 1]
    exact ⟨_, isInvertibleEdge_id _⟩
  · have h₀ := (isColimitCocone_nerveCocone_iff _).2 (nonempty_isColimit_conervePowers hΦ n)
    have h₁ := (isColimitCocone_comp_iso_iff (nerveOppositeIso (Over a)).hom _ _).2 h₀
    rw [← nerveCocone_comp_nerveMap, Category.assoc,
      ← nerveReverse_comp_opFunctor_map_nerveMap] at h₁
    have h₂ := (isColimitCocone_comp_iso_iff (SSet.opFunctor.map (overToSlice a ≫ G)) _ _).2 h₁
    simp only [pointsCocone, CategoryTheory.Functor.map_comp, Category.assoc] at h₂ ⊢
    refine Eq.mpr (congrArg (IsColimitCocone _) ?_) h₂
    exact congrArg opObjEquiv.symm (congrArg (fun z => G.app (op ⦋0⦌)
      ((overToSlice a).app (op ⦋0⦌) z)) (ComposableArrows.ext₀ rfl))
  · obtain ⟨θ⟩ := nonempty_iso_conervePowers hΦ
    have hn : AreNaturallyEquivalent
        (nerveMap ((AsSmall.down.{0, 0, u} ⋙ augmentedSimplexToFin.op) ⋙ Q ⋙ Over.forget _))
        (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ.op)) :=
      ⟨nerveHomotopy θ.hom, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
        (isInvertibleTransformation_nerveHomotopy_iff _).2 fun j => inferInstance⟩
    have h := hn.comp_right I.hom
    rwa [show oppositeAugmentedObject (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ)) =
        nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ.op) ≫ I.hom from rfl,
      show augmentedSimplicialPower (nerveMap Q ≫ overToSlice a ≫ G) ≫ altSliceOver.forget _ =
        nerveMap ((AsSmall.down.{0, 0, u} ⋙ augmentedSimplexToFin.op) ⋙ Q ⋙ Over.forget _) ≫
          I.hom by
        simp only [augmentedSimplicialPower, Category.assoc, hGforget]
        rw [← Category.assoc (overToSlice a), overToSlice_comp_forget]
        rfl]
  · have h := congrArg (fun s => (altSliceOver.cocone _).app (op ⦋1⦌)
      (((altSliceOver _).σ 0 s, SSet.yonedaEquiv (𝟙 Δ[1])) : (altSliceOver _ ⊗ Δ[1]) _⦋1⦌))
        ((hv n).symm.trans he)
    rw [altSliceOver.cocone_app_coneVertex, altSliceOver.cocone_app_coneVertex] at h
    exact (opObjEquiv.symm.injective h).symm

end InfinityCat

end
