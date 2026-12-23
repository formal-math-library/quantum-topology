import Canon.Lemmas.HigherCat.ConnectedLegsComponents
import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.LocalCospanSquare
import Canon.Lemmas.InfinityCat.RelativeFibreMaps
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations

/-!
# Components over the apex of a square over a contractible corner

Let `D` be a left fibration, local along a square, with weakly contractible fibre over the end of
the underlying cospan.  The components of the fibre over the apex are then the pairs of components
of the fibres over the feet, by transport along the two edges out of the apex.  For a linear
deformation functor this computes the components on a product.

## Main results

* `LanglandsSpectral.transports_edge_evalTo`: values of maps over the base are transported along
  edges.
* `LanglandsSpectral.exists_squarePoint`: the components over the apex.
* `LanglandsSpectral.IsLinearDeformationFunctor.exists_squarePoint`: the case of simplicial
  modules.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet InfinityCat InfinityCat.mapOver
open scoped SSet.modelCategoryQuillen

namespace LanglandsSpectral

/-- The components of a fibre product along a fibration over a contractible Kan complex are the
pairs of components of the factors. -/
theorem bijective_mapπ₀_of_isPullback {P A B C : SSet.{u}} [KanComplex A] [KanComplex B]
    [KanComplex C] {f : P ⟶ A} {g : P ⟶ B} {a : A ⟶ C} {b : B ⟶ C} [Fibration a]
    (sq : IsPullback f g a b) (hC : HigherCat.IsWeakEquivalence (toUnit C)) :
    Function.Bijective fun s : π₀ P => (mapπ₀ f s, mapπ₀ g s) := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := HigherCat.subsingleton_π₀_stdSimplex_zero.{u}
  have : Subsingleton (π₀ (𝟙_ SSet.{u})) :=
    HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero.bijective_mapπ₀.2.subsingleton
  have hCπ : Subsingleton (π₀ C) := hC.bijective_mapπ₀.1.subsingleton
  have hloops : ∀ z : Δ[0] ⟶ A,
      Subsingleton (π₀ (HigherCat.hoPullback (z ≫ a) (z ≫ a))) := fun z => by
    have h := (HigherCat.isWeakEquivalence_toUnit_fibreProduct_iff
      (IsPullback.of_vert_isIso ⟨rfl⟩ : IsPullback (𝟙 C) (𝟙 C) (𝟙 C) (𝟙 C)) hC hC (z ≫ a)).1 hC
    rw [Category.comp_id, Category.comp_id] at h
    exact h.bijective_mapπ₀.1.subsingleton
  have hl := (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀
  have hb := HigherCat.bijective_π₀_hoPullback_legs (a := a) (b := b) hloops
  let F : {p : π₀ A × π₀ B // mapπ₀ a p.1 = mapπ₀ b p.2} ≃ π₀ A × π₀ B :=
    Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _
  refine (congrArg Function.Bijective (funext fun s => ?_)).mp (F.bijective.comp (hb.comp hl))
  simp only [Function.comp_apply, F, Equiv.subtypeUnivEquiv, Equiv.coe_fn_mk]
  rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, HigherCat.hoPullback.lift_fst,
    HigherCat.hoPullback.lift_snd]

/-- The values of a map over the base at the ends of an edge are transported along its image. -/
theorem transports_edge_evalTo {B K : SSet.{u}} {W : Over B} {p : K ⟶ B} {w v : K _⦋0⦌}
    (a : Edge w v) (m : (mapOver p W.hom) _⦋0⦌) :
    Transports (edgeClass (a.map p)) ((evalTo W.hom (rfl : p.app _ w = _)).app _ m)
      ((evalTo W.hom (rfl : p.app _ v = _)).app _ m) := by
  let σ : K ⟶ W.left :=
    lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const m) ≫ ev p W.hom
  have hσ : σ ≫ W.hom = p := by simp [σ, ev_comp]
  have hev : ∀ z : K _⦋0⦌, σ.app _ z = (pullback.fst _ _ : _ ⟶ W.left).app _
      ((evalTo W.hom (rfl : p.app _ z = _)).app _ m) := fun z => by
    have h : (SSet.const m : (Δ[0] : SSet.{u}) ⟶ _) ≫ evalTo W.hom (rfl : p.app _ z = _) ≫
        pullback.fst _ _ = SSet.const z ≫ σ := by
      rw [evalTo_fst, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ ev p W.hom) ?_
      ext : 1
      · simp [SSet.comp_const]
      · simp [SSet.comp_const]
    rw [SSet.const_comp, SSet.const_comp] at h
    exact ((((SSet.yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv h)).trans
      (SSet.yonedaEquiv_const _))).symm
  refine Transports.of_edge (a.map p) ((a.map σ).ofEq (hev w) (hev v)) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) a.edge

/-- The apex of a square. -/
abbrev squareApex : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)

/-- An object of the cospan of a square. -/
abbrev footVertex (c : WalkingCospan) :
    (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.incl.obj c))

/-- The edge of a square from the apex to an object of the cospan. -/
abbrev apexEdge (c : WalkingCospan) :
    Edge squareApex.{u} (footVertex c) :=
  nerve.edgeMk (AsSmall.up.map (WithInitial.homTo c))

/-- **The components over the apex of a square over a contractible corner** are the pairs of
components over the feet. -/
theorem exists_squarePoint {B : SSet.{u + 1}} [Quasicategory B] {D : Over B}
    (hD : leftFibrations D.hom) {d : nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) ⟶ B}
    (hloc : IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ d) ⟶ Over.mk d) D)
    (hone : HigherCat.IsWeakEquivalence (toUnit (pullback D.hom (SSet.const (X := Δ[0])
      (d.app (op ⦋0⦌) (footVertex WalkingCospan.one))))))
    (xl : (pullback D.hom (SSet.const (X := Δ[0])
      (d.app (op ⦋0⦌) (footVertex WalkingCospan.left)))) _⦋0⦌)
    (xr : (pullback D.hom (SSet.const (X := Δ[0])
      (d.app (op ⦋0⦌) (footVertex WalkingCospan.right)))) _⦋0⦌) :
    ∃ x : (pullback D.hom (SSet.const (X := Δ[0]) (d.app (op ⦋0⦌) squareApex))) _⦋0⦌,
      (Transports (edgeClass ((apexEdge WalkingCospan.left).map d)) x xl ∧
        Transports (edgeClass ((apexEdge WalkingCospan.right).map d)) x xr) ∧
      ∀ x', Transports (edgeClass ((apexEdge WalkingCospan.left).map d)) x' xl →
        Transports (edgeClass ((apexEdge WalkingCospan.right).map d)) x' xr →
        π₀.mk x' = π₀.mk x := by
  have := fun {A : SSet.{u + 1}} (g : A ⟶ B) => hD.kanComplex_mapOver g
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, vo, hvo, ao⟩ := exists_leg_vertices.{u + 1}
  have ha : leftAnodyne (SSet.const squareApex.{u} : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
    CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial
  have hj : HigherCat.IsWeakEquivalence
      (precomp cospanShape (rfl : cospanShape ≫ d = _) D.hom) := by
    rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hloc
    exact hloc
  have := hD.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u + 1} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ cospanShape ≫ d = _)
  have hmeet : HigherCat.IsWeakEquivalence (toUnit (mapOver
      ((leftLeg.{u + 1} ⊓ rightLeg).ι ≫ cospanShape ≫ d) D.hom)) := by
    refine (HigherCat.isWeakEquivalence_toUnit_iff (isWeakEquivalence_evalTo hD ?_ ao)).2 hone
    exact congrArg (fun z => d.app (op ⦋0⦌) (cospanShape.app (op ⦋0⦌) z)) hvo
  have hb := (bijective_mapπ₀_of_isPullback
    (isPullback_precomp_union D.hom (cospanShape ≫ d) leftLeg_sup_rightLeg
      (rfl : _ ≫ leftLeg.ι ≫ cospanShape ≫ d = _)
      (rfl : _ ≫ rightLeg.ι ≫ cospanShape ≫ d = _))
    hmeet).comp
      hj.bijective_mapπ₀
  have hvl' : (leftLeg.ι ≫ cospanShape ≫ d).app _ vl =
    d.app (op ⦋0⦌) (footVertex WalkingCospan.left) :=
    congrArg (fun z => d.app (op ⦋0⦌) (cospanShape.app (op ⦋0⦌) z)) hvl
  have hvr' : (rightLeg.ι ≫ cospanShape ≫ d).app _ vr =
    d.app (op ⦋0⦌) (footVertex WalkingCospan.right) :=
    congrArg (fun z => d.app (op ⦋0⦌) (cospanShape.app (op ⦋0⦌) z)) hvr
  have el := (congrArg (precomp cospanShape (rfl : cospanShape ≫ d = _) D.hom ≫ ·)
    (precomp_evalTo D.hom leftLeg.ι (rfl : leftLeg.ι ≫ cospanShape ≫ d = _) hvl rfl hvl')).trans
    (precomp_evalTo D.hom cospanShape rfl rfl rfl rfl)
  have er := (congrArg (precomp cospanShape (rfl : cospanShape ≫ d = _) D.hom ≫ ·)
    (precomp_evalTo D.hom rightLeg.ι (rfl : rightLeg.ι ≫ cospanShape ≫ d = _) hvr rfl hvr')).trans
    (precomp_evalTo D.hom cospanShape rfl rfl rfl rfl)
  have evl := (isWeakEquivalence_evalTo hD hvl' al).bijective_mapπ₀
  have evr := (isWeakEquivalence_evalTo hD hvr' ar).bijective_mapπ₀
  obtain ⟨sl, hsl⟩ := evl.2 (π₀.mk xl)
  obtain ⟨sr, hsr⟩ := evr.2 (π₀.mk xr)
  obtain ⟨m, hm⟩ := hb.2 (sl, sr)
  obtain ⟨m, rfl⟩ := π₀.mk_surjective m
  simp only [Function.comp_apply, Prod.mk.injEq] at hm
  let footl := (evalTo D.hom (rfl : d.app (op ⦋0⦌) (footVertex WalkingCospan.left) = _))
  have toFootl : ∀ n, π₀.mk (footl.app _ n) =
      mapπ₀ (evalTo D.hom hvl') (mapπ₀ (precomp leftLeg.ι rfl D.hom)
        (mapπ₀ (precomp cospanShape (rfl : cospanShape ≫ d = _) D.hom) (π₀.mk n))) := fun n => by
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, mapπ₀_mk]
    exact congrArg (fun f => π₀.mk (f.app (op ⦋0⦌) n)) el.symm
  let footr := (evalTo D.hom (rfl : d.app (op ⦋0⦌) (footVertex WalkingCospan.right) = _))
  have toFootr : ∀ n, π₀.mk (footr.app _ n) =
      mapπ₀ (evalTo D.hom hvr') (mapπ₀ (precomp rightLeg.ι rfl D.hom)
        (mapπ₀ (precomp cospanShape (rfl : cospanShape ≫ d = _) D.hom) (π₀.mk n))) := fun n => by
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, mapπ₀_mk]
    exact congrArg (fun f => π₀.mk (f.app (op ⦋0⦌) n)) er.symm
  have hl₀ : π₀.mk (footl.app _ m) = π₀.mk xl := by rw [toFootl, hm.1, hsl]
  have hr₀ : π₀.mk (footr.app _ m) = π₀.mk xr := by rw [toFootr, hm.2, hsr]
  let star := evalTo D.hom (rfl : d.app (op ⦋0⦌) squareApex = _)
  refine ⟨star.app _ m,
    ⟨(transports_edge_evalTo _ m).congr hD rfl hl₀, (transports_edge_evalTo _ m).congr hD rfl hr₀⟩,
    fun x' hxl hxr => ?_⟩
  obtain ⟨n, hn⟩ := (isWeakEquivalence_evalTo hD (rfl : d.app (op ⦋0⦌) squareApex = _)
    ha).bijective_mapπ₀.2 (π₀.mk x')
  obtain ⟨n, rfl⟩ := π₀.mk_surjective n
  rw [mapπ₀_mk] at hn
  have hl₁ :=
    (((transports_edge_evalTo (apexEdge WalkingCospan.left) n).congr hD hn rfl).π₀_mk_eq hD
    hxl).trans hl₀.symm
  have hr₁ :=
    (((transports_edge_evalTo (apexEdge WalkingCospan.right) n).congr hD hn rfl).π₀_mk_eq hD
    hxr).trans hr₀.symm
  rw [toFootl, toFootl] at hl₁
  rw [toFootr, toFootr] at hr₁
  have hnm := hb.1 (a₁ := π₀.mk n) (a₂ := π₀.mk m) (Prod.ext (evl.1 hl₁) (evr.1 hr₁))
  rw [← hn, ← mapπ₀_mk, ← mapπ₀_mk, hnm]

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The vertices of a diagram of simplicial modules are its objects. -/
theorem moduleDiagram_app_mk₀ {J : Type} [SmallCategory J]
    (S : J ⥤ SimplicialObject (ModuleCat.{u} K)) (j : J) :
    (moduleDiagram S).app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj j)) =
      moduleVertex (S.obj j) :=
  ComposableArrows.ext₀ rfl

/-- The edges of a diagram of simplicial modules are its maps. -/
theorem moduleDiagram_app_edgeMk {J : Type} [SmallCategory J]
    (S : J ⥤ SimplicialObject (ModuleCat.{u} K)) {i j : J} (f : i ⟶ j) :
    (moduleDiagram S).app (op ⦋1⦌) (nerve.edgeMk
      ((AsSmall.up : J ⥤ AsSmall.{u + 1} J).map f)).edge =
      (nerve.edgeMk (S.map f)).edge :=
  ComposableArrows.ext₁ rfl rfl (by simp [nerveOfAsSmall]; rfl)

/-- An edge equal to an image under a map transports what that image does. -/
theorem exists_squarePoint_of_edges {B : SSet.{u + 1}} [Quasicategory B] {D : Over B}
    (hD : leftFibrations D.hom) {d : nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) ⟶ B}
    (hloc : IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ d) ⟶ Over.mk d) D)
    {b bl br bo : B _⦋0⦌} (hb : d.app (op ⦋0⦌) squareApex = b)
    (hbl : d.app (op ⦋0⦌) (footVertex WalkingCospan.left) = bl)
    (hbr : d.app (op ⦋0⦌) (footVertex WalkingCospan.right) = br)
    (hbo : d.app (op ⦋0⦌) (footVertex WalkingCospan.one) = bo)
    (el : Edge b bl) (hel : d.app (op ⦋1⦌) (apexEdge WalkingCospan.left).edge = el.edge)
    (er : Edge b br) (her : d.app (op ⦋1⦌) (apexEdge WalkingCospan.right).edge = er.edge)
    (hone : HigherCat.IsWeakEquivalence (toUnit (pullback D.hom (SSet.const (X := Δ[0]) bo))))
    (xl : (pullback D.hom (SSet.const (X := Δ[0]) bl)) _⦋0⦌)
    (xr : (pullback D.hom (SSet.const (X := Δ[0]) br)) _⦋0⦌) :
    ∃ x, (Transports (edgeClass el) x xl ∧ Transports (edgeClass er) x xr) ∧
      ∀ x', Transports (edgeClass el) x' xl → Transports (edgeClass er) x' xr →
        π₀.mk x' = π₀.mk x := by
  subst hb hbl hbr hbo
  rw [← Edge.ext (e := (apexEdge WalkingCospan.left).map d) hel,
    ← Edge.ext (e := (apexEdge WalkingCospan.right).map d) her]
  exact exists_squarePoint hD hloc hone xl xr

/-- **The components on the apex of a pullback square over a contractible corner**, for a linear
deformation functor. -/
theorem IsLinearDeformationFunctor.exists_squarePoint
    {D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
    {Lm L₀ L₁ : ModuleCat.{u} K} (h : IsLinearDeformationFunctor D Lm L₀ L₁)
    (S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} K))
    (hS : IsPullback (S.map (WithInitial.homTo WalkingCospan.left))
      (S.map (WithInitial.homTo WalkingCospan.right))
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)))
    (hsurj : ∀ n, Function.Surjective
      ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app n))
    (hone : HigherCat.IsWeakEquivalence
      (toUnit (moduleFibre D (S.obj (WithInitial.incl.obj WalkingCospan.one)))))
    (xl : (moduleFibre D (S.obj (WithInitial.incl.obj WalkingCospan.left))) _⦋0⦌)
    (xr : (moduleFibre D (S.obj (WithInitial.incl.obj WalkingCospan.right))) _⦋0⦌) :
    ∃ x : (moduleFibre D (S.obj WithInitial.star)) _⦋0⦌,
      (Transports (moduleClass (S.map (WithInitial.homTo WalkingCospan.left))) x xl ∧
        Transports (moduleClass (S.map (WithInitial.homTo WalkingCospan.right))) x xr) ∧
      ∀ x', Transports (moduleClass (S.map (WithInitial.homTo WalkingCospan.left))) x' xl →
        Transports (moduleClass (S.map (WithInitial.homTo WalkingCospan.right))) x' xr →
        π₀.mk x' = π₀.mk x :=
  exists_squarePoint_of_edges h.leftFibration (h.pullback S hS hsurj) (moduleDiagram_app_mk₀ S _)
    (moduleDiagram_app_mk₀ S _) (moduleDiagram_app_mk₀ S _) (moduleDiagram_app_mk₀ S _) _
    (moduleDiagram_app_edgeMk S _) _ (moduleDiagram_app_edgeMk S _) hone xl xr

end LanglandsSpectral

end
