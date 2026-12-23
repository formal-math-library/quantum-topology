import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.OverSliceNerve
import Canon.Lemmas.InfinityCat.UnderObjectsOpposite

/-!
# Čech conerves in the nerve of a category

In the nerve of a category an augmented Čech conerve has the universal property of the powers of
a morphism: maps out of its `n`-th term are the families of `n + 1` maps out of its zeroth term
that agree on the augmentation.

## Main results

* `InfinityCat.IsAugmentedCechNerve.map_iso`, `InfinityCat.IsAugmentedCechConerve.map_iso`:
  nerves and conerves are carried by isomorphisms.
* `InfinityCat.IsAugmentedCechNerve.existsUnique_lift_nerve`: the universal property of a nerve.
* `InfinityCat.IsAugmentedCechConerve.existsUnique_desc_nerve`: that of a conerve.
* `InfinityCat.IsAugmentedCechConerve.nonempty_arrowIso_nerve`: its augmentation is the edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- An isomorphism carries an augmented Čech nerve to one of the image of its edge. -/
theorem IsAugmentedCechNerve.map_iso {C D : SSet.{u}} (I : C ≅ D) {c d : C _⦋0⦌}
    {f : SSet.Edge c d} {X : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C}
    (hX : IsAugmentedCechNerve f X) : IsAugmentedCechNerve (f.map I.hom) (X ≫ I.hom) := by
  obtain ⟨P, ⟨⟨e, he⟩, hprod⟩, hnat⟩ := hX
  obtain ⟨G, hG, hGforget, hGv⟩ :=
    altSliceOver.exists_map (x := d) I.hom (x' := I.hom.app _ d) rfl
  obtain ⟨G', hG', -, -⟩ := altSliceOver.exists_map (x := I.hom.app _ d) I.inv (x' := d)
    (congrArg (fun φ : C ⟶ C => φ.app (op ⦋0⦌) d) I.hom_inv_id)
  have : IsIso G := ⟨G', altSliceOver.hom_ext_cocone
      (by rw [comp_whiskerRight_assoc, hG', ← Category.assoc, hG, Category.assoc, I.hom_inv_id,
        Category.comp_id, id_whiskerRight, Category.id_comp]),
    altSliceOver.hom_ext_cocone
      (by rw [comp_whiskerRight_assoc, hG, ← Category.assoc, hG', Category.assoc, I.inv_hom_id,
        Category.comp_id, id_whiskerRight, Category.id_comp])⟩
  have hv : G.app _ (altSliceOver.coneVertex d f.edge f.tgt_eq) =
      altSliceOver.coneVertex (I.hom.app _ d) (f.map I.hom).edge (f.map I.hom).tgt_eq :=
    (hGv _ _).trans (altSliceOver.coneVertex_congr rfl _ _)
  refine ⟨P ≫ G, ⟨?_, fun n => ?_⟩, ?_⟩
  · rw [← hv]
    exact ⟨e.map G, he.map G⟩
  · have h : pointsCocone (P ≫ G) n = pointsCocone P n ≫ SSet.opFunctor.map G := by
      simp only [pointsCocone, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [h]
    exact (isColimitCocone_comp_iso_iff (SSet.opFunctor.map G) _ _).2 (hprod n)
  · have h := hnat.comp_right I.hom
    rwa [show (augmentedSimplicialPower P ≫ altSliceOver.forget (yonedaEquiv.symm d)) ≫ I.hom =
      augmentedSimplicialPower (P ≫ G) ≫ altSliceOver.forget (yonedaEquiv.symm (I.hom.app _ d)) by
        simp only [augmentedSimplicialPower, Category.assoc, hGforget]] at h

/-- An isomorphism carries an augmented Čech conerve to one of the image of its edge. -/
theorem IsAugmentedCechConerve.map_iso {C D : SSet.{u}} (I : C ≅ D) {a b : C _⦋0⦌}
    {f : SSet.Edge a b} {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (hX : IsAugmentedCechConerve f X) : IsAugmentedCechConerve (f.map I.hom) (X ≫ I.hom) := by
  have h : IsAugmentedCechNerve _ _ :=
    IsAugmentedCechNerve.map_iso (SSet.opFunctor.mapIso I) hX
  have e : oppositeAugmentedObject (X ≫ I.hom) =
      oppositeAugmentedObject X ≫ SSet.opFunctor.map I.hom := by
    simp only [oppositeAugmentedObject, CategoryTheory.Functor.map_comp, Category.assoc]
  change IsAugmentedCechNerve (opEdge (f.map I.hom)) (oppositeAugmentedObject (X ≫ I.hom))
  rw [e]
  exact h

/-- An augmented Čech conerve of an edge is one of every edge on the same simplex. -/
theorem isAugmentedCechConerve_of_edge_eq {C : SSet.{u}} {a b a' b' : C _⦋0⦌} {f : SSet.Edge a b}
    {f' : SSet.Edge a' b'} (h : f.edge = f'.edge)
    {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C} (hX : IsAugmentedCechConerve f X) :
    IsAugmentedCechConerve f' X := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg _ h).trans f'.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg _ h).trans f'.tgt_eq)
  rwa [SSet.Edge.ext h.symm]

open SSet.Truncated.HomotopyCategory (homMk) in
/-- A commutative square in the homotopy category has a common composite. -/
theorem exists_common_composite {C : SSet.{u}} [Quasicategory C] {x y y' z : C _⦋0⦌}
    {a : SSet.Edge x y} {b : SSet.Edge y z} {c : SSet.Edge x y'} {d : SSet.Edge y' z}
    (h : homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated ≫ homMk d.toTruncated) :
    ∃ g : SSet.Edge x z, Nonempty (a.CompStruct b g) ∧ Nonempty (c.CompStruct d g) := by
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (homMk c.toTruncated ≫ homMk d.toTruncated)
  exact ⟨g, (TwoCells.nonempty_compStruct_iff a b g).2 (h.trans hg.symm),
    (TwoCells.nonempty_compStruct_iff c d g).2 hg.symm⟩

variable {E : Type u} [SmallCategory E]

/-- Read backwards, the nerve of a functor on an opposite category is the nerve of the functor
it gives to the opposite of the target. -/
theorem nerveReverse_comp_opFunctor_map_nerveMap {J : Type u} [SmallCategory J] (Q : Jᵒᵖ ⥤ E) :
    nerveReverse J ≫ SSet.opFunctor.map (nerveMap Q) =
      nerveMap Q.rightOp ≫ (nerveOppositeIso E).hom :=
  rfl

/-- **The universal property of an augmented Čech nerve in the nerve of a category.** -/
theorem IsAugmentedCechNerve.existsUnique_lift_nerve {c d : (nerve E : SSet.{u}) _⦋0⦌}
    {f : SSet.Edge c d} {Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E}
    (hX : IsAugmentedCechNerve f (nerveMap (AsSmall.down.{0, 0, u} ⋙ Ψ))) (n : ℕ) {T : E}
    (g : Fin (n + 1) → (T ⟶ Ψ.obj (op (WithInitial.of ⦋0⦌))))
    (hg : ∀ i j, g i ≫ Ψ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op =
      g j ≫ Ψ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)).op) :
    ∃! h : T ⟶ Ψ.obj (op (WithInitial.of ⦋n⦌)),
      ∀ i, h ≫ Ψ.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op = g i := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective d
  obtain ⟨P, ⟨-, hprod⟩, hnat⟩ := hX
  have := isIso_overToSlice a
  obtain ⟨Q, hQ⟩ : ∃ Q : FintypeCat.Skeleton.{u}ᵒᵖ ⥤ Over a, nerveMap Q ≫ overToSlice a = P :=
    ⟨functorOfNerveMap (P ≫ inv (overToSlice a)),
      by rw [nerveMap_functorOfNerveMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  subst hQ
  rw [augmentedSimplicialPower, Category.assoc, Category.assoc, overToSlice_comp_forget] at hnat
  obtain ⟨θ⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap
    (A := (AsSmall.down.{0, 0, u} ⋙ augmentedSimplexToFin.op) ⋙ Q ⋙ Over.forget a)
    (A' := AsSmall.down.{0, 0, u} ⋙ Ψ) hnat
  have hlim : Nonempty (IsColimit (Q.rightOp.mapCocone (pointsCofan.{u} (n + 1)))) := by
    refine (isColimitCocone_nerveCocone_iff _).1 ?_
    have h := (isColimitCocone_comp_iso_iff (SSet.opFunctor.map (overToSlice a))
      (nerveCocone (pointsCofan.{u} (n + 1)) ≫ nerveReverse _ ≫ SSet.opFunctor.map (nerveMap Q))
      (opObjEquiv.symm ((nerveMap Q).app (op ⦋0⦌)
        (nerveEquiv.symm (op (FintypeCat.Skeleton.mk (n + 1))))))).1
      (by simpa only [pointsCocone, CategoryTheory.Functor.map_comp, Category.assoc] using!
        hprod (n + 1))
    rw [nerveReverse_comp_opFunctor_map_nerveMap, ← Category.assoc,
      nerveCocone_comp_nerveMap] at h
    refine (isColimitCocone_comp_iso_iff (nerveOppositeIso (Over a)).hom _ _).1 ?_
    refine Eq.mp (congrArg (IsColimitCocone _) ?_) h
    exact congrArg opObjEquiv.symm (ComposableArrows.ext₀ rfl)
  obtain ⟨L⟩ := hlim
  let st : AugmentedSimplexCategory := WithInitial.star
  let z : AugmentedSimplexCategory := WithInitial.of ⦋0⦌
  let N : AugmentedSimplexCategory := WithInitial.of ⦋n⦌
  let aug : st ⟶ z := WithInitial.starInitial.to z
  let v : Fin (n + 1) → (z ⟶ N) := fun i => WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
  let S : AugmentedSimplexCategory → FintypeCat.Skeleton.{u}ᵒᵖ :=
    fun x => op (augmentedSimplexToFin.obj x)
  let ev : ∀ x, (Q.obj (S x)).left ≅ Ψ.obj (op x) := fun x => θ.app (AsSmall.up.obj (op x))
  have nat : ∀ {x y : AugmentedSimplexCategory} (φ : x ⟶ y),
      (Q.map (augmentedSimplexToFin.map φ).op).left ≫ (ev x).hom = (ev y).hom ≫ Ψ.map φ.op :=
    fun φ => θ.hom.naturality (AsSmall.up.{0, 0, u}.map φ.op)
  let Q₁ := Q.obj (S z)
  have hw : ∀ (i : Fin (n + 1)) (h : T ⟶ Ψ.obj (op N)), h ≫ Ψ.map (v i).op = g i →
      (h ≫ (ev N).inv) ≫ (Q.map (augmentedSimplexToFin.map (v i)).op).left =
        g i ≫ (ev z).inv := fun i h hh => by
    rw [← hh, Category.assoc, Category.assoc, ← cancel_mono (ev z).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [nat (v i), Iso.inv_hom_id_assoc]
  have common : ∀ i, (g i ≫ (ev z).inv) ≫ Q₁.hom = (g 0 ≫ (ev z).inv) ≫ Q₁.hom := fun i => by
    have e : Q₁.hom = ((ev z).hom ≫ Ψ.map aug.op ≫ (ev st).inv) ≫ (Q.obj (S st)).hom := by
      rw [← Category.assoc, ← nat aug, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      exact (Over.w (Q.map (augmentedSimplexToFin.map aug).op)).symm
    rw [e]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (· ≫ (ev st).inv ≫ (Q.obj (S st)).hom) (hg i 0) |> fun h => by
      simpa only [Category.assoc] using h
  let T' : Over a := Over.mk ((g 0 ≫ (ev z).inv) ≫ Q₁.hom)
  let l : ∀ _ : Discrete (ULift.{u} (Fin (n + 1))), op Q₁ ⟶ op T' :=
    fun i => (Over.homMk (g i.as.down ≫ (ev z).inv) (common _) : T' ⟶ Q₁).op
  let s : Cocone (Discrete.functor (fun _ : ULift.{u} (Fin (n + 1)) =>
      FintypeCat.Skeleton.mk.{u} 1) ⋙ Q.rightOp) :=
    { pt := op T', ι := Discrete.natTrans l }
  have hpt : ∀ i, augmentedSimplexToFin.map (v i) = point (n + 1) ⟨i⟩ := fun i => rfl
  let H : T' ⟶ Q.obj (S N) := (L.desc s).unop
  have hH : ∀ i, H.left ≫ (Q.map (augmentedSimplexToFin.map (v i)).op).left =
      g i ≫ (ev z).inv := fun i => by
    rw [hpt]
    exact congrArg (fun φ => φ.unop.left) (L.fac s ⟨⟨i⟩⟩)
  refine ⟨H.left ≫ (ev N).hom, fun i => ?_, fun h hh => ?_⟩
  · change (H.left ≫ (ev N).hom) ≫ Ψ.map (v i).op = g i
    rw [Category.assoc, ← nat (v i), ← Category.assoc, hH, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · let H' : T' ⟶ Q.obj (S N) := Over.homMk (h ≫ (ev N).inv) (by
      rw [← Over.w (Q.map (augmentedSimplexToFin.map (v 0)).op), ← Category.assoc,
        hw 0 h (hh 0)]
      rfl)
    have : H'.op = L.desc s := L.uniq s H'.op fun i => by
      refine Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_)
      exact (congrArg (fun p => (h ≫ (ev N).inv) ≫ (Q.map p.op).left) (hpt i.as.down)).symm.trans
        (hw i.as.down h (hh i.as.down))
    rw [show H = H' from (congrArg Quiver.Hom.unop this).symm]
    simp [H']

/-- **The universal property of an augmented Čech conerve in the nerve of a category.** -/
theorem IsAugmentedCechConerve.existsUnique_desc_nerve {C : Type u} [SmallCategory C]
    {a b : (nerve C : SSet.{u}) _⦋0⦌} {f : SSet.Edge a b} {Φ : AugmentedSimplexCategory ⥤ C}
    (hX : IsAugmentedCechConerve f (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ))) (n : ℕ) {T : C}
    (g : Fin (n + 1) → (Φ.obj (WithInitial.of ⦋0⦌) ⟶ T))
    (hg : ∀ i j, Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)) ≫ g i =
      Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)) ≫ g j) :
    ∃! h : Φ.obj (WithInitial.of ⦋n⦌) ⟶ T,
      ∀ i, Φ.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ h = g i := by
  have hΦ : nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ.op) ≫ (nerveOppositeIso C).hom =
      oppositeAugmentedObject (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ)) := rfl
  have h := IsAugmentedCechNerve.map_iso (nerveOppositeIso C).symm hX
  rw [Iso.symm_hom, ← hΦ, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  obtain ⟨k, hk, hu⟩ := h.existsUnique_lift_nerve n (fun i => (g i).op)
    fun i j => congrArg Quiver.Hom.op (hg i j)
  exact ⟨k.unop, fun i => congrArg Quiver.Hom.unop (hk i), fun k' hk' =>
    congrArg Quiver.Hom.unop (hu k'.op fun i => congrArg Quiver.Hom.op (hk' i))⟩

open SSet.Truncated.HomotopyCategory (homMk) in
/-- **The augmentation of an augmented Čech conerve in the nerve of a category is isomorphic to
its edge.** -/
theorem IsAugmentedCechConerve.nonempty_arrowIso_nerve {C : Type u} [SmallCategory C] {a b : C}
    {φ : a ⟶ b} {Φ : AugmentedSimplexCategory ⥤ C}
    (hX : IsAugmentedCechConerve (nerve.edgeMk φ) (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ))) :
    Nonempty (Arrow.mk φ ≅
      Arrow.mk (Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)))) := by
  obtain ⟨p, q, hp, hq, h⟩ := hX.exists_homMk_augmentation
  obtain ⟨g, ⟨s₁⟩, ⟨s₂⟩⟩ := exists_common_composite h
  have key : nerve.homEquiv p ≫
      nerve.homEquiv (augmentationEdge.map (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ))) =
      nerve.homEquiv (nerve.edgeMk φ) ≫ nerve.homEquiv q :=
    (nerve.homEquiv_comp s₁).trans (nerve.homEquiv_comp s₂).symm
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk_map_nerveMap] at key
  have iso : ∀ {x y : (nerve C : SSet.{u}) _⦋0⦌} (e : SSet.Edge x y), IsInvertibleEdge e →
      IsIso (nerve.homEquiv e) := fun {x y} e he => by
    refine isIso_of_isInvertibleEdge_edgeMk _ ?_
    refine isInvertibleEdge_of_edge_eq (f := e) ?_ he
    exact (ComposableArrows.mk₁_hom e.edge).symm.trans (nerve.mk₁_homEquiv_apply e).symm
  exact ⟨Arrow.isoMk (@asIso _ _ _ _ (nerve.homEquiv p) (iso p hp))
    (@asIso _ _ _ _ (nerve.homEquiv q) (iso q hq)) key⟩

end InfinityCat

end
