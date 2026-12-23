import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.ConstantCechNerve
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.UnderObjectsOpposite

/-!
# The augmentation of a Čech conerve

In the homotopy category of a quasicategory the map from the augmentation of an augmented Čech
conerve of an edge `f` to its value at `[0]` is isomorphic to `f`.

## Main results

* `InfinityCat.IsAugmentedCechConerve.exists_homMk_augmentation`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

/-- The edge from the augmentation to the object `[0]` of the augmented simplex category. -/
abbrev augmentationEdge :
    SSet.Edge (X := (nerve (AsSmall.{u} AugmentedSimplexCategory) : SSet.{u}))
      (nerveEquiv.symm (AsSmall.up.obj WithInitial.star))
      (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌))) :=
  nerve.edgeMk (AsSmall.up.map (WithInitial.starInitial.to _))

variable {C : SSet.{u}}

/-- A map of simplicial sets on the class of an edge. -/
theorem hoFunctor_map_homMk {D : SSet.{u}} (φ : C ⟶ D) {x y : C _⦋0⦌} (e : SSet.Edge x y) :
    (SSet.hoFunctor.map φ).toFunctor.map (homMk e.toTruncated) = homMk (e.map φ).toTruncated :=
  rfl

/-- Classes of edges of one simplex differ by identifications of their ends. -/
theorem exists_homMk_eq_of_edge_eq {x y x' y' : C _⦋0⦌} (a : SSet.Edge x y)
    (b : SSet.Edge x' y') (h : a.edge = b.edge) :
    ∃ (p : hoObj x = hoObj x') (q : hoObj y' = hoObj y),
      homMk a.toTruncated = eqToHom p ≫ homMk b.toTruncated ≫ eqToHom q := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg _ h).trans b.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg _ h).trans b.tgt_eq)
  obtain rfl := SSet.Edge.ext h
  exact ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The class of a degenerate edge is the identity. -/
theorem homMk_id_toTruncated (x : C _⦋0⦌) :
    homMk (SSet.Edge.id x).toTruncated = 𝟙 (hoObj x) :=
  Truncated.HomotopyCategory.homMk_id _

/-- The class of an edge to the point of the slice that an object is. -/
def sliceLeg (d : C _⦋0⦌) [Quasicategory C] (w : (altSliceOver (yonedaEquiv.symm d)) _⦋0⦌) :
    hoObj ((altSliceOver.forget (yonedaEquiv.symm d)).app _ w) ⟶ hoObj d :=
  homMk ((homotopyEdge (altSliceOver.cocone d) w).ofEq
    (congrArg (fun φ => φ.app (op ⦋0⦌) w) (altSliceOver.ι₀_cocone d))
    ((congrArg (fun φ => φ.app (op ⦋0⦌) w) (altSliceOver.ι₁_cocone d)).trans
      (const_app_vertex _ _))).toTruncated

/-- The legs commute with the morphisms of the slice. -/
theorem map_forget_sliceLeg [Quasicategory C] (d : C _⦋0⦌)
    {v w : (altSliceOver (yonedaEquiv.symm d)) _⦋0⦌} (m : hoObj v ⟶ hoObj w) :
    (SSet.hoFunctor.map (altSliceOver.forget (yonedaEquiv.symm d))).toFunctor.map m ≫
      sliceLeg d w = sliceLeg d v := by
  have : Quasicategory (altSliceOver (yonedaEquiv.symm d)) := quasicategory_altSliceOver d
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  refine Eq.trans ?_ ((congrArg (sliceLeg d v ≫ ·)
    (homMk_id_toTruncated d)).trans (Category.comp_id _))
  let q : SSet.Edge (X := (Δ[1] : SSet.{u})) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)))
      ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _))) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 _)) rfl rfl
  refine HoCat.square_congr (LocalizationExistence.homMk_square (altSliceOver.cocone d) e q)
    ?_ ?_ ?_ ?_
  · conv_rhs => rw [← altSliceOver.ι₀_cocone d]
    exact congrArg ((altSliceOver.cocone d).app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (by
      ext (i : Fin 2); fin_cases i <;> rfl)))
  · show _ = (altSliceOver.cocone d).app (op ⦋1⦌) _
    exact congrArg ((altSliceOver.cocone d).app _) (Prod.ext rfl rfl)
  · show _ = (altSliceOver.cocone d).app (op ⦋1⦌) _
    exact congrArg ((altSliceOver.cocone d).app _) (Prod.ext rfl rfl)
  · refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋1⦌) e.edge)
      (altSliceOver.ι₁_cocone d)).trans (const_app_one d e.edge))
    exact congrArg ((altSliceOver.cocone d).app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (by
      ext (i : Fin 2); fin_cases i <;> rfl)))

/-- The leg at the object of an edge is that edge. -/
theorem sliceLeg_coneVertex [Quasicategory C] {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    ∃ p : hoObj ((altSliceOver.forget (yonedaEquiv.symm d)).app _
        (altSliceOver.coneVertex d f.edge f.tgt_eq)) = hoObj c,
      sliceLeg d (altSliceOver.coneVertex d f.edge f.tgt_eq) =
        eqToHom p ≫ homMk f.toTruncated := by
  obtain ⟨p, q, h⟩ := exists_homMk_eq_of_edge_eq
    ((homotopyEdge (altSliceOver.cocone d) (altSliceOver.coneVertex d f.edge f.tgt_eq)).ofEq
      (congrArg (fun φ => φ.app (op ⦋0⦌) (altSliceOver.coneVertex d f.edge f.tgt_eq))
        (altSliceOver.ι₀_cocone d))
      ((congrArg (fun φ => φ.app (op ⦋0⦌) (altSliceOver.coneVertex d f.edge f.tgt_eq))
        (altSliceOver.ι₁_cocone d)).trans (const_app_vertex _ _))) f
    (altSliceOver.cocone_app_coneVertex d f.edge f.tgt_eq)
  exact ⟨p, h.trans ((congrArg (_ ≫ ·) (Category.comp_id _)))⟩

/-- Classes of opposite edges compose in the opposite order. -/
theorem homMk_opEdge_comp_eq [Quasicategory C] {x y y' z : C _⦋0⦌} {a : SSet.Edge x y}
    {b : SSet.Edge y z} {c : SSet.Edge x y'} {e : SSet.Edge y' z}
    (h : homMk (opEdge b).toTruncated ≫ homMk (opEdge a).toTruncated =
      homMk (opEdge e).toTruncated ≫ homMk (opEdge c).toTruncated) :
    homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated ≫ homMk e.toTruncated := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (homMk a.toTruncated ≫ homMk b.toTruncated)
  obtain ⟨r⟩ := (nonempty_compStruct_opEdge_iff a b g).2
    ((TwoCells.nonempty_compStruct_iff a b g).2 hg.symm)
  have hop := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨r⟩
  rw [h] at hop
  rw [← hg]
  exact ((TwoCells.nonempty_compStruct_iff c e g).1
    ((nonempty_compStruct_opEdge_iff c e g).1 ((TwoCells.nonempty_compStruct_iff _ _ _).2 hop))).symm

/-- The edge from `[0]` to the augmentation, in the opposite indexing. -/
abbrev augmentationOpEdge :
    SSet.Edge (X := (nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) : SSet.{u}))
      (nerveEquiv.symm (AsSmall.up.obj (op (WithInitial.of ⦋0⦌))))
      (nerveEquiv.symm (AsSmall.up.obj (op WithInitial.star))) :=
  nerve.edgeMk (AsSmall.up.map (WithInitial.starInitial.to _).op)

/-- In the homotopy category the augmentation of an augmented Čech nerve of `f` is `f`. -/
theorem IsAugmentedCechNerve.exists_iso_augmentation [Quasicategory C] {c d : C _⦋0⦌}
    {f : SSet.Edge c d} {X : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C}
    (hX : IsAugmentedCechNerve f X) :
    ∃ (P : hoObj (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op WithInitial.star)))) ≅
        hoObj d)
      (Q : hoObj (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op (WithInitial.of ⦋0⦌))))) ≅
        hoObj c),
      homMk (augmentationOpEdge.map X).toTruncated ≫ P.hom = Q.hom ≫ homMk f.toTruncated := by
  obtain ⟨F, ⟨⟨g, hg⟩, hprod⟩, hnat⟩ := hX
  have hO := quasicategory_altSliceOver d
  let p₀ := F.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk 0)))
  have : IsEmpty ((nerve (Discrete (ULift.{u} (Fin 0)))) _⦋0⦌) :=
    ⟨fun x => (nerveEquiv x).as.down.elim0⟩
  have hp₀ : IsStronglyFinal p₀ := (isStronglyFinal_iff_isStronglyInitial_op p₀).2
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 (hprod 0))
  have hv := isStronglyFinal_coneVertex_id d (SSet.Edge.id d).tgt_eq
  obtain ⟨g₀⟩ := hp₀.nonempty_edge
    (altSliceOver.coneVertex d (SSet.Edge.id d).edge (SSet.Edge.id d).tgt_eq)
  have hg₀ : IsInvertibleEdge g₀ := hv.isInvertibleEdge hp₀ g₀
  let j₀ := @asIso _ _ _ _ (homMk g₀.toTruncated) ((isInvertibleEdge_iff_isIso_class g₀).1 hg₀)
  let j₁ := @asIso _ _ _ _ (homMk g.toTruncated) ((isInvertibleEdge_iff_isIso_class g).1 hg)
  let Fg := (SSet.hoFunctor.map (altSliceOver.forget (yonedaEquiv.symm d))).toFunctor
  let aF := augmentedSimplicialPower F
  have h₁ : aF.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op (WithInitial.of ⦋0⦌)))) =
      F.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk 1))) :=
    congrArg (F.app (op ⦋0⦌)) (nerveEquiv.injective rfl)
  have h₀ : aF.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op WithInitial.star))) = p₀ :=
    congrArg (F.app (op ⦋0⦌)) (nerveEquiv.injective rfl)
  obtain ⟨eb, heb⟩ := sliceLeg_coneVertex f
  obtain ⟨ea, hea⟩ := sliceLeg_coneVertex (SSet.Edge.id d)
  let L₀ := Fg.mapIso (eqToIso (congrArg hoObj h₀) ≪≫ j₀.symm) ≪≫ eqToIso ea
  let L₁ := Fg.mapIso (eqToIso (congrArg hoObj h₁) ≪≫ j₁) ≪≫ eqToIso eb
  have hea' := hea.trans ((congrArg (eqToHom ea ≫ ·) (homMk_id_toTruncated d)).trans
    (Category.comp_id _))
  have e₀ : L₀.hom = sliceLeg d _ := (congrArg (_ ≫ ·) hea'.symm).trans
    (map_forget_sliceLeg d (eqToIso (congrArg hoObj h₀) ≪≫ j₀.symm).hom)
  have e₁ : L₁.hom ≫ homMk f.toTruncated = sliceLeg d _ := (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) heb.symm).trans
      (map_forget_sliceLeg d (eqToIso (congrArg hoObj h₁) ≪≫ j₁).hom))
  have hleg : Fg.map (homMk (augmentationOpEdge.map aF).toTruncated) ≫ L₀.hom =
      L₁.hom ≫ homMk f.toTruncated :=
    (congrArg (_ ≫ ·) e₀).trans ((map_forget_sliceLeg d _).trans e₁.symm)
  obtain ⟨θ⟩ := hnat.nonempty_iso_hoFunctor
  have hn := θ.hom.naturality (homMk augmentationOpEdge.toTruncated)
  have h₂ : (SSet.hoFunctor.map (aF ≫ altSliceOver.forget (yonedaEquiv.symm d))).toFunctor.map
      (homMk augmentationOpEdge.toTruncated) =
      Fg.map (homMk (augmentationOpEdge.map aF).toTruncated) :=
    (hoFunctor_map_homMk _ augmentationOpEdge).trans
      (hoFunctor_map_homMk (altSliceOver.forget (yonedaEquiv.symm d))
        (augmentationOpEdge.map aF)).symm
  have key : ∀ {A A' B B' E D : (SSet.hoFunctor.obj C : Cat)} (t t' : A ⟶ B) (x x' : A' ⟶ B')
      (a : A ≅ A') (b : B ≅ B') (l₀ : B ⟶ D) (l₁ : A ⟶ E) (h : E ⟶ D),
      t = t' → x = x' →
      t ≫ b.hom = a.hom ≫ x → t' ≫ l₀ = l₁ ≫ h → x' ≫ b.inv ≫ l₀ = (a.inv ≫ l₁) ≫ h := by
    intro A A' B B' E D t t' x x' a b l₀ l₁ h ht hx' hx hl
    subst ht hx'
    rw [Category.assoc, ← hl, ← Category.assoc, ← Category.assoc, a.eq_inv_comp.2 hx.symm,
      Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
  exact ⟨(θ.app (hoObj _)).symm ≪≫ L₀, (θ.app (hoObj _)).symm ≪≫ L₁,
    key _ _ _ _ (θ.app (hoObj _)) (θ.app (hoObj _)) _ _ _ h₂ (hoFunctor_map_homMk X augmentationOpEdge)
      hn hleg⟩

/-- **The augmentation of an augmented Čech conerve of `f` is `f`**, up to invertible edges. -/
theorem IsAugmentedCechConerve.exists_homMk_augmentation [Quasicategory C] {a b : C _⦋0⦌}
    {f : SSet.Edge a b} {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (hX : IsAugmentedCechConerve f X) :
    ∃ (p : SSet.Edge a (X.app _ (nerveEquiv.symm (AsSmall.up.obj WithInitial.star))))
      (q : SSet.Edge b (X.app _ (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌))))),
      IsInvertibleEdge p ∧ IsInvertibleEdge q ∧
      homMk p.toTruncated ≫ homMk (augmentationEdge.map X).toTruncated =
        homMk f.toTruncated ≫ homMk q.toTruncated := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨P, Q, h⟩ := IsAugmentedCechNerve.exists_iso_augmentation
    (C := C.op) (f := opEdge f) (X := oppositeAugmentedObject X) hX
  obtain ⟨es, et, hu⟩ := exists_homMk_eq_of_edge_eq
    (augmentationOpEdge.map (oppositeAugmentedObject X)) (opEdge (augmentationEdge.map X))
    (congrArg (fun z => SSet.opObjEquiv.symm (X.app (op ⦋1⦌) z))
      (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  obtain ⟨p', hp'⟩ := TwoCells.exists_homMk_eq (eqToIso et ≪≫ P).hom
  obtain ⟨q', hq'⟩ := TwoCells.exists_homMk_eq (eqToIso es.symm ≪≫ Q).hom
  obtain ⟨p, rfl⟩ := exists_opEdge_eq p'
  obtain ⟨q, rfl⟩ := exists_opEdge_eq q'
  refine ⟨p, q, (isInvertibleEdge_opEdge_iff p).1 ((isInvertibleEdge_iff_isIso_class _).2
      (hp' ▸ Iso.isIso_hom _)),
    (isInvertibleEdge_opEdge_iff q).1 ((isInvertibleEdge_iff_isIso_class _).2
      (hq' ▸ Iso.isIso_hom _)), homMk_opEdge_comp_eq ?_⟩
  have key : ∀ {A A' B B' D E : (SSet.hoFunctor.obj C.op : Cat)} (m : A ⟶ B) (n : A' ⟶ B')
      (es : A = A') (et : B' = B) (P : B ⟶ D) (Q : A ⟶ E) (g : E ⟶ D),
      m = eqToHom es ≫ n ≫ eqToHom et → m ≫ P = Q ≫ g →
      n ≫ eqToHom et ≫ P = (eqToHom es.symm ≫ Q) ≫ g := by
    intro A A' B B' D E m n es et P Q g hm hsq
    subst es et
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hm
    subst hm
    rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  exact (congrArg (_ ≫ ·) hp').trans
    ((key _ _ es et _ _ _ hu h).trans (congrArg (· ≫ _) hq'.symm))

end InfinityCat

end
