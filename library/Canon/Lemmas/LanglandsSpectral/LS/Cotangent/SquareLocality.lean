import Canon.Lemmas.DerivedGeometry.DGModule.GroupFibration
import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram
import Canon.Lemmas.InfinityCat.LocalCospanSquare
import Canon.Lemmas.InfinityCat.RelativeFibre
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.CorepresentedFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations

/-!
# Arrows out of an object are local along exact squares

Let a square of cycles in a differential graded category be taken by the morphisms out of `a` to
degreewise pullback squares with one leg surjective in positive degrees.  Then the arrows out of
`a` in the differential graded nerve are local along the square.

## Main results

* `LanglandsSpectral.fibration_familiesSpace`: maps surjective in positive degrees give fibrations.
* `LanglandsSpectral.isLocalAlong_forget_of_exactSquare`: the locality.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.mapOver EnrichedDGCategory HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace LanglandsSpectral

variable {C : Type (u + 1)} [EnrichedDGCategory.{u} ℤ C] (a : C)

/-- The families form a Kan complex. -/
theorem kanComplex_familiesSpace (X : ZeroCycles ℤ C) : KanComplex ((familiesSpace a).obj X) :=
  DerivedGeometry.kanComplex_simplicialAddCommGrp
    ((homFunctor a ⋙ chainFamilies).obj X ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})

/-- **Cycles surjective on morphisms in positive degrees give fibrations of families.** -/
theorem fibration_familiesSpace {X X' : ZeroCycles ℤ C} (f : X ⟶ X')
    (hf : ∀ m : ℕ, Function.Surjective ((postCycle a f).f ((m + 1 : ℕ) : ℤ))) :
    Fibration ((familiesSpace a).map f) := by
  refine DerivedGeometry.fibration_addCommGrp (Functor.whiskerRight
    (chainFamilies.map (postCycle a f)) AddCommGrpCat.uliftFunctor.{u + 1, u}) fun n v b hb => ?_
  obtain ⟨Y, hY⟩ := hf n (b.down.1 (n + 1) (𝟙 _))
  refine ⟨ULift.up (chainFamilies.topFamily v Y),
    fun j hj => ULift.ext _ _ (chainFamilies.δ_topFamily v Y hj), ULift.ext _ _ ?_⟩
  exact chainFamilies.map_topFamily v (postCycle a f) hY fun j hj => congrArg ULift.down (hb j hj)

variable (G : AsSmall.{u + 1} (WithInitial WalkingCospan) ⥤ ZeroCycles ℤ C)

/-- The cospan of a square. -/
abbrev cospanPart : AsSmall.{u + 1} WalkingCospan ⥤ ZeroCycles ℤ C :=
  AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up ⋙ G

/-- The cycle of a map of the square. -/
abbrev squareMap {i j : WithInitial WalkingCospan} (f : i ⟶ j) :
    G.obj (AsSmall.up.obj i) ⟶ G.obj (AsSmall.up.obj j) :=
  G.map (AsSmall.up.map f)

/-- The cone of a part of a cospan under one of its objects. -/
def cospanCone (G₀ : AsSmall.{u + 1} WalkingCospan ⥤ ZeroCycles ℤ C) (P : Set WalkingCospan)
    (z : WalkingCospan) (h : ∀ p ∈ P, Nonempty (z ⟶ p)) :
    PartCone G₀ (G₀.obj (AsSmall.up.obj z)) {i | AsSmall.down.obj i ∈ P} where
  leg _ hi := G₀.map (AsSmall.up.map (h _ hi).some)
  leg_map _ _ _ := (G₀.map_comp _ _).symm.trans
    (congrArg G₀.map (ULift.ext _ _ (Subsingleton.elim _ _)))

/-- The objects of the simplices in a full part. -/
theorem obj_mem_objectSubcomplex {P : Set WalkingCospan} {n : ℕ}
    (σ : (objectSubcomplex.{u + 1} P : SSet.{u + 1}) _⦋n⦌) (i : Fin (n + 1)) :
    (σ.1 : ComposableArrows (AsSmall.{u + 1} WalkingCospan) n).obj i ∈
      {i | AsSmall.down.obj i ∈ P} :=
  (mem_objectSubcomplex_iff σ.1).1 σ.2 i

/-- The families of one object, as sections over a part of the cospan. -/
def partSections (G₀ : AsSmall.{u + 1} WalkingCospan ⥤ ZeroCycles ℤ C)
    {S : (nerve (AsSmall.{u + 1} WalkingCospan)).Subcomplex}
    {P : Set (AsSmall.{u + 1} WalkingCospan)}
    (hS : ∀ {n : ℕ} (σ : (S : SSet.{u + 1}) _⦋n⦌) (i : Fin (n + 1)),
      (σ.1 : ComposableArrows (AsSmall.{u + 1} WalkingCospan) n).obj i ∈ P)
    {Z : ZeroCycles ℤ C} (η : PartCone G₀ Z P) :
    (familiesSpace a).obj Z ⟶ mapOver (S.ι ≫ diagramMap G₀) (underVertex.forget (dgVertex a)) :=
  curry _ _ (arrowsOn a @hS η) ((arrowsOn_forget a @hS η))

/-- Maps over the base out of a vertex, read in the fibre. -/
theorem curry_evalTo_fst {K W B Z : SSet.{u + 1}} {p : K ⟶ B} {q : W ⟶ B} {b : B _⦋0⦌}
    (Φ : K ⊗ Z ⟶ W) (hΦ : Φ ≫ q = fst K Z ≫ p) {v : K _⦋0⦌} (hv : p.app _ v = b) :
    curry p q Φ hΦ ≫ evalTo q hv ≫ pullback.fst _ _ = lift (SSet.const v) (𝟙 Z) ≫ Φ := by
  have h : lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
      Δ[0] ◁ (curry p q Φ hΦ ≫ precomp (SSet.const v) (const_comp_eq hv) q) =
      (curry p q Φ hΦ ≫ precomp (SSet.const v) (const_comp_eq hv) q) ≫
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  rw [evalTo, pointIso, Category.assoc, pullback.lift_fst, ← Category.assoc, ← Category.assoc, ← h,
    Category.assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev, whisker_exchange_assoc,
    whiskerLeft_curry_ev, ← Category.assoc, lift_whiskerRight]
  congr 2

/-- **The sections of families are all sections up to homotopy.** -/
theorem isWeakEquivalence_curry_of_vertex {K : SSet.{u + 1}} {p : K ⟶ dgNerve ℤ C}
    {Z : ZeroCycles ℤ C} (Φ : K ⊗ (familiesSpace a).obj Z ⟶ underVertex (dgVertex a))
    (hΦ : Φ ≫ underVertex.forget (dgVertex a) = fst _ _ ≫ p) {v : K _⦋0⦌} {X : ZeroCycles ℤ C}
    (hv : p.app _ v = cycleVertex X) (ha : leftAnodyne (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ K))
    (f : Z ⟶ X) [IsIso f]
    (hf : lift (SSet.const v) (𝟙 _) ≫ Φ = (familiesSpace a).map f ≫ fibreArrows a X) :
    HigherCat.IsWeakEquivalence (curry p (underVertex.forget (dgVertex a)) Φ hΦ) := by
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_evalTo (underVertex.leftFibrations_forget (dgVertex a)) hv ha) ?_
  have := isIso_fibreArrows a X
  rw [show curry p _ Φ hΦ ≫ evalTo (underVertex.forget (dgVertex a)) hv =
      (familiesSpace a).map f ≫ pullback.lift (fibreArrows a X)
        (SSet.stdSimplex.isTerminalObj₀.from _)
        ((fibreArrows_forget a X).trans (SSet.comp_const _ _).symm) from
    pullback.hom_ext (by rw [Category.assoc, curry_evalTo_fst, hf, Category.assoc,
        pullback.lift_fst]) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)]
  exact HigherCat.isWeakEquivalence_of_isIso _

/-- The families along a degreewise pullback of morphisms out of `a` form a pullback. -/
theorem isPullback_familiesSpace {X Xl Xr Xo : ZeroCycles ℤ C} (l : X ⟶ Xl) (r : X ⟶ Xr)
    (l' : Xl ⟶ Xo) (r' : Xr ⟶ Xo) (w : l ≫ l' = r ≫ r')
    (hsq : ∀ (m : ℤ) (x : (hom (k := ℤ) a Xl.as).X m) (y : (hom (k := ℤ) a Xr.as).X m),
      ((postCycle a l').f m).hom x = ((postCycle a r').f m).hom y →
      ∃! z, ((postCycle a l).f m).hom z = x ∧ ((postCycle a r).f m).hom z = y) :
    IsPullback ((familiesSpace a).map l) ((familiesSpace a).map r) ((familiesSpace a).map l')
      ((familiesSpace a).map r') := by
  have key := @chainFamilies.existsUnique_of_pullback.{u} _ _ _ _ (postCycle a l)
    (postCycle a r) (postCycle a l') (postCycle a r')
    (((homFunctor a).map_comp l l').symm.trans ((congrArg (homFunctor a).map w).trans
      ((homFunctor a).map_comp r r'))) hsq
  have w' : (familiesSpace a).map l ≫ (familiesSpace a).map l' =
      (familiesSpace a).map r ≫ (familiesSpace a).map r' := by
    rw [← Functor.map_comp, ← Functor.map_comp, w]
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app w' n, fun x y ⟨h₁, h₂⟩ => ?_, fun x y h => ?_⟩
  · obtain ⟨z, -, hu⟩ := key _ _ (congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app w' n) x))
    exact ULift.ext _ _ ((hu x.down ⟨rfl, rfl⟩).trans
      (hu y.down ⟨(congrArg ULift.down h₁).symm, (congrArg ULift.down h₂).symm⟩).symm)
  · obtain ⟨z, ⟨hz₁, hz₂⟩, -⟩ := key _ _ (congrArg ULift.down h)
    exact ⟨ULift.up z, ULift.ext _ _ hz₁, ULift.ext _ _ hz₂⟩

/-- The vertex of the least object of the squares is left anodyne. -/
theorem leftAnodyne_star : leftAnodyne (SSet.const
    (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star) :
      (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) _⦋0⦌) :
    (Δ[0] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) :=
  leftAnodyne_const_asSmall WithInitial.starInitial

/-- The shape of squares is thin. -/
theorem subsingleton_hom_squares (i j : WithInitial WalkingCospan) : Subsingleton (i ⟶ j) :=
  ⟨fun f g => by
    rcases i with i | _ <;> rcases j with j | _
    · exact Subsingleton.elim (α := i ⟶ j) f g
    · exact f.elim
    · exact WithInitial.starInitial.hom_ext f g
    · exact WithInitial.starInitial.hom_ext f g⟩

/-- The cone of a square under its first object. -/
def squareCone : (Functor.const _).obj (G.obj (AsSmall.up.obj WithInitial.star)) ⟶ G where
  app j := squareMap G (WithInitial.starInitial.to (AsSmall.down.obj j))
  naturality _ _ f := (Category.id_comp _).trans
    (((G.map_comp _ f).symm.trans (congrArg G.map
      (ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)))).symm)

/-- The sections of families of an object over a part of the cospan that it generates. -/
theorem isWeakEquivalence_partSections (G₀ : AsSmall.{u + 1} WalkingCospan ⥤ ZeroCycles ℤ C)
    {S : (nerve (AsSmall.{u + 1} WalkingCospan)).Subcomplex}
    {P : Set (AsSmall.{u + 1} WalkingCospan)}
    (hS : ∀ {n : ℕ} (σ : (S : SSet.{u + 1}) _⦋n⦌) (i : Fin (n + 1)),
      (σ.1 : ComposableArrows (AsSmall.{u + 1} WalkingCospan) n).obj i ∈ P)
    {z : WalkingCospan} (η : PartCone G₀ (G₀.obj (AsSmall.up.obj z)) P)
    (v : (S : SSet.{u + 1}) _⦋0⦌) (hv : v.1 = ComposableArrows.mk₀ (AsSmall.up.obj z))
    (hz : AsSmall.up.obj z ∈ P) (hη : η.leg _ hz = 𝟙 _)
    (ha : leftAnodyne (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (S : SSet.{u + 1}))) :
    HigherCat.IsWeakEquivalence (partSections a G₀ @hS η) := by
  refine isWeakEquivalence_curry_of_vertex a (arrowsOn a @hS η) (arrowsOn_forget a @hS η)
    (X := G₀.obj (AsSmall.up.obj z)) ?_ ha (𝟙 _) ?_
  · obtain ⟨v, hvS⟩ := v
    obtain rfl : v = ComposableArrows.mk₀ (AsSmall.up.obj z) := hv
    exact congrArg ((nerveToDGNerve ℤ C).app _)
      (ComposableArrows.ext₀ (F := stringAlong G₀ (ComposableArrows.mk₀ (AsSmall.up.obj z))) rfl)
  · rw [lift_arrowsOn a @hS η v _ hv hz, hη]

/-- The sections of families commute with restriction to a smaller part. -/
theorem partSections_precomp (G₀ : AsSmall.{u + 1} WalkingCospan ⥤ ZeroCycles ℤ C)
    {S S' : (nerve (AsSmall.{u + 1} WalkingCospan)).Subcomplex}
    {P Q : Set (AsSmall.{u + 1} WalkingCospan)}
    (hS : ∀ {n : ℕ} (σ : (S : SSet.{u + 1}) _⦋n⦌) (i : Fin (n + 1)),
      (σ.1 : ComposableArrows (AsSmall.{u + 1} WalkingCospan) n).obj i ∈ P)
    (hS' : ∀ {n : ℕ} (σ : (S' : SSet.{u + 1}) _⦋n⦌) (i : Fin (n + 1)),
      (σ.1 : ComposableArrows (AsSmall.{u + 1} WalkingCospan) n).obj i ∈ Q)
    (h : S' ≤ S) (hQ : Q ⊆ P) {Z Z' : ZeroCycles ℤ C} (η : PartCone G₀ Z P)
    (η' : PartCone G₀ Z' Q) (f : Z ⟶ Z') (he : ∀ i hi, f ≫ η'.leg i hi = η.leg i (hQ hi))
    (hh : SSet.Subcomplex.homOfLE h ≫ S.ι ≫ diagramMap G₀ = S'.ι ≫ diagramMap G₀) :
    partSections a G₀ @hS η ≫ precomp (SSet.Subcomplex.homOfLE h) hh _ =
      (familiesSpace a).map f ≫ partSections a G₀ @hS' η' := by
  refine InfinityCat.mapOver.hom_ext _ _ ?_
  rw [partSections, partSections, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_curry_ev, homOfLE_arrowsOn a @hS h hQ @hS',
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_curry_ev, map_arrowsOn]
  refine congrArg (arrowsOn a @hS') ?_
  simp only [PartCone.mk.injEq]
  funext i hi
  exact (he i hi).symm

/-- The sections under the first object restrict to sections of families over a part. -/
theorem squareSections_precomp {S : (nerve (AsSmall.{u + 1} WalkingCospan)).Subcomplex}
    {P : Set (AsSmall.{u + 1} WalkingCospan)}
    (hS : ∀ {n : ℕ} (σ : (S : SSet.{u + 1}) _⦋n⦌) (i : Fin (n + 1)),
      (σ.1 : ComposableArrows (AsSmall.{u + 1} WalkingCospan) n).obj i ∈ P)
    {Z : ZeroCycles ℤ C} (η : PartCone (cospanPart G) Z P)
    (f : G.obj (AsSmall.up.obj WithInitial.star) ⟶ Z)
    (he : ∀ i hi, f ≫ η.leg i hi = (squareCone G).app
      ((AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up).obj i))
    {π : nerve (AsSmall.{u + 1} WalkingCospan) ⟶ dgNerve ℤ C} (h : cospanShape ≫ diagramMap G = π)
    (h' : S.ι ≫ π = S.ι ≫ diagramMap (cospanPart G)) :
    (curry (diagramMap G) (underVertex.forget (dgVertex a)) (arrowsMap a G (squareCone G))
        (arrowsMap_forget a G _) ≫ precomp cospanShape h (underVertex.forget (dgVertex a))) ≫
        precomp S.ι h' _ =
      (familiesSpace a).map f ≫ partSections a (cospanPart G) @hS η := by
  refine InfinityCat.mapOver.hom_ext _ _ ?_
  simp only [partSections, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_curry_ev]
  rw [map_arrowsOn]
  exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext
    (arrowSimplex.congr rfl (heq_of_eq (funext fun i =>
      congrArg (fun g => mapFamily (postCycle a g) ⦋n.unop.len⦌ z.2.down)
        (he _ (hS z.1 i)).symm))
      (isCompatible_images (isConeAlong_app G (squareCone G)
        ((S.ι ≫ cospanShape).app n z.1)) z.2.down)
      (isCompatible_images ((η.precomp f).isConeAlong z.1.1 (hS z.1)) z.2.down))

/-- **Arrows out of an object are local along exact squares.** -/
theorem isLocalAlong_forget_of_exactSquare
    (hsq : ∀ (m : ℤ) x y,
      ((postCycle a (squareMap G (WithInitial.incl.map WalkingCospan.Hom.inl))).f m).hom x =
        ((postCycle a (squareMap G (WithInitial.incl.map WalkingCospan.Hom.inr))).f m).hom y →
      ∃! z, ((postCycle a (squareMap G (WithInitial.homTo WalkingCospan.left))).f m).hom z = x ∧
        ((postCycle a (squareMap G (WithInitial.homTo WalkingCospan.right))).f m).hom z = y)
    (hl : ∀ m : ℕ, Function.Surjective ((postCycle a
      (squareMap G (WithInitial.incl.map WalkingCospan.Hom.inl))).f ((m + 1 : ℕ) : ℤ))) :
    IsLocalAlong (Over.homMk cospanShape rfl :
        Over.mk (cospanShape ≫ diagramMap G) ⟶ Over.mk (diagramMap G))
      (Over.mk (underVertex.forget (dgVertex a))) := by
  have hU := underVertex.leftFibrations_forget (dgVertex a)
  have := fun {A : SSet.{u + 1}} (g : A ⟶ dgNerve ℤ C) => hU.kanComplex_mapOver g
  have := kanComplex_familiesSpace a
  have : KanComplex (mapOver (Over.mk (diagramMap G)).hom
    (Over.mk (underVertex.forget (dgVertex a))).hom) := hU.kanComplex_mapOver _
  have : KanComplex (mapOver (Over.mk (cospanShape ≫ diagramMap G)).hom
    (Over.mk (underVertex.forget (dgVertex a))).hom) := hU.kanComplex_mapOver _
  rw [isLocalAlong_iff_isEquivalence_precomp, SSet.isEquivalence_iff_isWeakEquivalence]
  let q := underVertex.forget (dgVertex a)
  let G₀ := cospanPart G
  let X := G.obj (AsSmall.up.obj WithInitial.star)
  have hΦ : HigherCat.IsWeakEquivalence
      (curry (diagramMap G) q (arrowsMap a G (squareCone G)) (arrowsMap_forget a G _)) := by
    refine isWeakEquivalence_curry_of_vertex a (arrowsMap a G (squareCone G))
      (arrowsMap_forget a G _) (X := X) ?_ leftAnodyne_star (𝟙 _) ?_
    · exact congrArg ((nerveToDGNerve ℤ C).app _) (ComposableArrows.ext₀
        (F := stringAlong G (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star))) rfl)
    · rw [lift_arrowsMap]
      congr 2
      exact (congrArg (squareMap G) (WithInitial.starInitial.hom_ext _ (𝟙 _))).trans
        ((congrArg G.map (AsSmall.up.map_id _)).trans (G.map_id _))
  refine HigherCat.IsWeakEquivalence.of_comp_left hΦ ?_
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, vo, hvo, ao⟩ := exists_leg_vertices.{u + 1}
  let el : ∀ p ∈ ({c | c ≠ WalkingCospan.right} : Set WalkingCospan),
      Nonempty (WalkingCospan.left ⟶ p) := by
    rintro (_ | _ | _) hc
    exacts [⟨WalkingCospan.Hom.inl⟩, ⟨𝟙 _⟩, (hc rfl).elim]
  let er : ∀ p ∈ ({c | c ≠ WalkingCospan.left} : Set WalkingCospan),
      Nonempty (WalkingCospan.right ⟶ p) := by
    rintro (_ | _ | _) hc
    exacts [⟨WalkingCospan.Hom.inr⟩, (hc rfl).elim, ⟨𝟙 _⟩]
  let eo : ∀ p ∈ ({c | c ≠ WalkingCospan.right} ∩ {c | c ≠ WalkingCospan.left} :
      Set WalkingCospan), Nonempty (WalkingCospan.one ⟶ p) := by
    rintro (_ | _ | _) hc
    exacts [⟨𝟙 _⟩, (hc.2 rfl).elim, (hc.1 rfl).elim]
  let ηl := cospanCone G₀ _ _ el
  let ηr := cospanCone G₀ _ _ er
  let ηo := cospanCone G₀ _ _ eo
  have hSo : ∀ {n : ℕ} (σ : ((leftLeg.{u + 1} ⊓ rightLeg : _) : SSet.{u + 1}) _⦋n⦌)
      (i : Fin (n + 1)), (σ.1 : ComposableArrows (AsSmall.{u + 1} WalkingCospan) n).obj i ∈
        {i | AsSmall.down.obj i ∈ ({c | c ≠ WalkingCospan.right} ∩ {c | c ≠ WalkingCospan.left} :
          Set WalkingCospan)} := fun σ i =>
    ⟨(mem_objectSubcomplex_iff σ.1).1 σ.2.1 i, (mem_objectSubcomplex_iff σ.1).1 σ.2.2 i⟩
  have thin : ∀ {i j : AsSmall.{u + 1} (WithInitial WalkingCospan)} (f g : i ⟶ j),
      G.map f = G.map g := fun {i j} f g => congrArg G.map
      (ULift.ext _ _ ((subsingleton_hom_squares (AsSmall.down.obj i)
        (AsSmall.down.obj j)).elim _ _))
  let ml := squareMap G (WithInitial.homTo WalkingCospan.left)
  let mr := squareMap G (WithInitial.homTo WalkingCospan.right)
  let il := squareMap G (WithInitial.incl.map WalkingCospan.Hom.inl)
  let ir := squareMap G (WithInitial.incl.map WalkingCospan.Hom.inr)
  have hfib := fibration_familiesSpace a il hl
  have sqP := isPullback_familiesSpace a ml mr il ir
    ((G.map_comp _ _).symm.trans ((thin _ _).trans (G.map_comp _ _))) hsq
  have sqM := isPullback_precomp_union q (diagramMap G₀) leftLeg_sup_rightLeg.{u + 1}
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι])
      (by rw [← Category.assoc, Subcomplex.homOfLE_ι])
  have := hU.fibration_precomp (Subcomplex.homOfLE
      (inf_le_left : leftLeg.{u + 1} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ diagramMap G₀ = _)
  refine @Export.isWeakEquivalence_of_isPullback_cospan _ _ _ _ _ _ _ _ _ _ _ _
    ((familiesSpace a).map il) ((familiesSpace a).map ir) _ _ hfib _
    (partSections a G₀ (fun σ => obj_mem_objectSubcomplex σ) ηl)
    (partSections a G₀ (fun σ => obj_mem_objectSubcomplex σ) ηr)
    (partSections a G₀ @hSo ηo) ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ sqP sqM _ ?_ ?_
  · exact isWeakEquivalence_partSections a G₀ _ _ vl hvl nofun (G₀.map_id _ ▸ congrArg G₀.map
      (ULift.ext _ _ (Subsingleton.elim _ _))) al
  · exact isWeakEquivalence_partSections a G₀ _ _ vr hvr nofun (G₀.map_id _ ▸ congrArg G₀.map
      (ULift.ext _ _ (Subsingleton.elim _ _))) ar
  · exact isWeakEquivalence_partSections a G₀ _ _ vo hvo ⟨nofun, nofun⟩ (G₀.map_id _ ▸ congrArg
      G₀.map (ULift.ext _ _ (Subsingleton.elim _ _))) ao
  · exact (partSections_precomp a G₀ _ @hSo inf_le_left (fun _ h => h.1) ηl ηo il
      (fun _ _ => (G.map_comp _ _).symm.trans (thin _ _)) _).symm
  · exact (partSections_precomp a G₀ _ @hSo inf_le_right (fun _ h => h.2) ηr ηo ir
      (fun _ _ => (G.map_comp _ _).symm.trans (thin _ _)) _).symm
  · exact squareSections_precomp a G (fun σ => obj_mem_objectSubcomplex σ) ηl ml
      (fun _ _ => (G.map_comp _ _).symm.trans (thin _ _)) rfl rfl
  · exact squareSections_precomp a G (fun σ => obj_mem_objectSubcomplex σ) ηr mr
      (fun _ _ => (G.map_comp _ _).symm.trans (thin _ _)) rfl rfl

end LanglandsSpectral

end
