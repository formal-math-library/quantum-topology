import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.ClassifiedClasses
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalSurjectionDetect

/-!
# A universal arrow of a crystal on one section

Let a prestack over the points of a reduced algebra of finite type be classified by a functor
presented by projective schemes, and let a crystal on it have no values at the points over fields
off one section.  Then a universal arrow from it to pullback from the algebra restricts along the
section to an isomorphism, and so its value at every dg point joined to an image of the section is
invertible.

See more: Mirković and Vilonen (2007), Lemma 4.4; Gaitsgory and Rozenblyum, *A study in derived
algebraic geometry*, II.4, 2.5.

## Main results

* `LanglandsTheory.isIso_of_bijective_postcomp`: isomorphisms detected on all maps into their start.
* `LanglandsTheory.isIso_sectionPullback_map_of_classified`: the restriction to the section.
* `LanglandsTheory.isInvertibleEdge_valueEdgeAt_of_edge`: values at joined points.
-/

noncomputable section

universe v w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Koszul InfinityCat InfinityFoundations
  LanglandsSpectral
open DerivedGeometry.Prestack

namespace LanglandsTheory

/-- A map along which postcomposition is bijective at every object is an isomorphism. -/
theorem isIso_of_bijective_postcomp {C : Type w} [Category.{v} C] {A B : C} (f : A ⟶ B)
    (h : ∀ Z : C, Function.Bijective fun g : Z ⟶ A => g ≫ f) : IsIso f := by
  obtain ⟨g, hg⟩ := (h B).2 (𝟙 B)
  refine ⟨g, (h A).1 ?_, hg⟩
  simp only [Category.assoc, hg, Category.comp_id, Category.id_comp]

/-- The image of an invertible edge is invertible. -/
theorem isInvertibleEdge_edge_map {X Z : SSet.{u}} {a b : X _⦋0⦌} {e : SSet.Edge a b}
    (h : X.IsInvertibleEdge e.edge) (f : X ⟶ Z) : Z.IsInvertibleEdge (e.map f).edge := by
  obtain ⟨I⟩ := h
  exact ⟨(I.map f).ofEq rfl⟩

/-- **In the image of a product, a map at one end of an invertible edge is invertible when the
same map at the other end is.** -/
theorem isInvertibleEdge_app_prod {P K E : SSet.{u}} [Quasicategory E] (F : P ⊗ K ⟶ E)
    {q q' : P _⦋0⦌} {v w : K _⦋0⦌} (c : SSet.Edge q q') (hc : P.IsInvertibleEdge c.edge)
    (η : SSet.Edge v w) (h : E.IsInvertibleEdge (F.app _ (P.σ 0 q', η.edge))) :
    E.IsInvertibleEdge (F.app _ (P.σ 0 q, η.edge)) := by
  obtain ⟨J₀⟩ := hc
  let J := J₀.ofEq (hom' := c) rfl
  let e : SSet.Edge (X := P ⊗ K) (q, v) (q', w) :=
    SSet.Edge.mk (c.edge, η.edge) (Prod.ext c.src_eq η.src_eq) (Prod.ext c.tgt_eq η.tgt_eq)
  let a : SSet.Edge (X := P ⊗ K) (q, v) (q, w) :=
    SSet.Edge.mk (P.σ 0 q, η.edge) (Prod.ext (SSet.Edge.id q).src_eq η.src_eq)
      (Prod.ext (SSet.Edge.id q).tgt_eq η.tgt_eq)
  let a' : SSet.Edge (X := P ⊗ K) (q', v) (q', w) :=
    SSet.Edge.mk (P.σ 0 q', η.edge) (Prod.ext (SSet.Edge.id q').src_eq η.src_eq)
      (Prod.ext (SSet.Edge.id q').tgt_eq η.tgt_eq)
  let b : ∀ x, SSet.Edge (X := P ⊗ K) (q, x) (q', x) := fun x =>
    SSet.Edge.mk (c.edge, K.σ 0 x) (Prod.ext c.src_eq (SSet.Edge.id x).src_eq)
      (Prod.ext c.tgt_eq (SSet.Edge.id x).tgt_eq)
  let I : ∀ x, (b x).InvStruct := fun x =>
    { inv := SSet.Edge.mk (J.inv.edge, K.σ 0 x)
        (Prod.ext J.inv.src_eq (SSet.Edge.id x).src_eq)
        (Prod.ext J.inv.tgt_eq (SSet.Edge.id x).tgt_eq)
      homInvId := SSet.Edge.CompStruct.mk
        (J.homInvId.simplex, (SSet.Edge.CompStruct.idCompId x).simplex)
        (Prod.ext J.homInvId.d₂ (SSet.Edge.CompStruct.idCompId x).d₂)
        (Prod.ext J.homInvId.d₀ (SSet.Edge.CompStruct.idCompId x).d₀)
        (Prod.ext J.homInvId.d₁ (SSet.Edge.CompStruct.idCompId x).d₁)
      invHomId := SSet.Edge.CompStruct.mk
        (J.invHomId.simplex, (SSet.Edge.CompStruct.idCompId x).simplex)
        (Prod.ext J.invHomId.d₂ (SSet.Edge.CompStruct.idCompId x).d₂)
        (Prod.ext J.invHomId.d₀ (SSet.Edge.CompStruct.idCompId x).d₀)
        (Prod.ext J.invHomId.d₁ (SSet.Edge.CompStruct.idCompId x).d₁) }
  let S : SSet.Edge.CompStruct a (b w) e := SSet.Edge.CompStruct.mk
    ((SSet.Edge.CompStruct.idComp c).simplex, (SSet.Edge.CompStruct.compId η).simplex)
    (Prod.ext (SSet.Edge.CompStruct.idComp c).d₂ (SSet.Edge.CompStruct.compId η).d₂)
    (Prod.ext (SSet.Edge.CompStruct.idComp c).d₀ (SSet.Edge.CompStruct.compId η).d₀)
    (Prod.ext (SSet.Edge.CompStruct.idComp c).d₁ (SSet.Edge.CompStruct.compId η).d₁)
  let S' : SSet.Edge.CompStruct (b v) a' e := SSet.Edge.CompStruct.mk
    ((SSet.Edge.CompStruct.compId c).simplex, (SSet.Edge.CompStruct.idComp η).simplex)
    (Prod.ext (SSet.Edge.CompStruct.compId c).d₂ (SSet.Edge.CompStruct.idComp η).d₂)
    (Prod.ext (SSet.Edge.CompStruct.compId c).d₀ (SSet.Edge.CompStruct.idComp η).d₀)
    (Prod.ext (SSet.Edge.CompStruct.compId c).d₁ (SSet.Edge.CompStruct.idComp η).d₁)
  have hb : ∀ x, IsIso (SSet.Truncated.HomotopyCategory.homMk ((b x).map F).toTruncated) :=
    fun x => (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ⟨((I x).map F).ofEq rfl⟩
  have := hb v
  have := hb w
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk (a'.map F).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 h
  have hsq := (SSet.Truncated.HomotopyCategory.homMk_comp_homMk (S.map F).toTruncated).trans
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk (S'.map F).toTruncated).symm
  refine (SSet.isInvertibleEdge_iff_isIso_homMk (a.map F)).2 ?_
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk (a.map F).toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk ((b w).map F).toTruncated) := hsq ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (SSet.Truncated.HomotopyCategory.homMk ((b w).map F).toTruncated)

section Values

variable {k : Type u} [Field k] [CharZero k] {U Y : Prestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **The value of a map of sheaves at a point joined to an image** by an invertible edge is
invertible when that of its pullback is. -/
theorem isInvertibleEdge_valueEdgeAt_of_edge {q : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hq : (dgPoints.algebra U).app _ q = algebraVertex R) (s : Y ⟶ U)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (c : SSet.Edge q ((dgPointsMap s).app _ y))
    (hc : (dgPoints U : SSet.{u + 1}).IsInvertibleEdge c.edge)
    {v w : (QCoh U : SSet.{u + 1}) _⦋0⦌} (η : SSet.Edge v w)
    (h : IsIso ((sheafPullback s).map (SSet.Truncated.HomotopyCategory.homMk η.toTruncated :
      (SSet.hoObj v : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ⟶ SSet.hoObj w))) :
    (moduleFamily k).IsInvertibleEdge (valueEdgeAt hq η).edge := by
  have := quasicategory_moduleFamily (k := k)
  have := (isStableCategory_qcoh Y).quasicategory
  have hx : (dgPoints.algebra U).app _ ((dgPointsMap s).app _ y) = algebraVertex R :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra s) (op ⦋0⦌)) y).trans hy
  have he := SSet.Truncated.mapHomotopyCategory_homMk
    ((SSet.truncation 2).map (underlyingPullback s)) η.toTruncated
  have hi := (SSet.isInvertibleEdge_iff_isIso_homMk (η.map (underlyingPullback s))).2 (he ▸ h)
  refine (congrArg (moduleFamily k).IsInvertibleEdge (valueEdgeAt_edge hq η)).mpr
    (isInvertibleEdge_app_prod (qcohFamily U) c hc η ?_)
  exact (congrArg (moduleFamily k).IsInvertibleEdge ((valueEdgeAt_pullback hy s rfl hx η).trans
    (valueEdgeAt_edge hx η))).mp (isInvertibleEdge_edge_map (e := η.map (underlyingPullback s)) hi
    (Prestack.pointValue hy ≫ moduleCategoryIncl R))

end Values

section Classified

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {R : CommAlgCat.{u} k}
  {W : ClassicalPrestack k} {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1}}
  {c : ∀ w : W.obj, F.obj (W.p.obj w)}
  (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
  (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
  (hP : ∀ w : W.obj,
    (coyonedaIsoSchemePoints R).inv.app _ (p.app _ (c w)).down = ClassicalPrestack.valueAt P w)
  (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), _root_.IsReduced (W.p.obj w) →
    F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
  (hsurj : ∀ A : CommAlgCat.{u} k, _root_.IsReduced A → ∀ a : F.obj A,
    ∃ (w : W.obj) (e : W.p.obj w = A), F.map (eqToHom e) (c w) = a)
  {D : ULift.{u} ℕ ⥤ Over (Spec (CommRingCat.of k))}
  {κ : ∀ j, (Scheme.schemePoints (CommRingCat.of k)).obj (D.obj j) ⋙ uliftFunctor.{u + 1} ⟶ F}
  (hR : Algebra.FiniteType k R) [_root_.IsReduced R] (hκ : IsIndPresentation D κ)
  (q : ∀ j, D.obj j ⟶ (algSpec (CommRingCat.of k)).obj (op R))
  (hq : ∀ j, IsProjectiveOver (q j))
  (hqκ : ∀ j, Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map (q j))
    uliftFunctor.{u + 1} = κ j ≫ p)
  (G : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ W.toBasedCategory)
  (hG : G.comp P = BasedFunctor.id _)

include hc hP hiso hsurj hR hκ hq hqκ hG in
/-- **A crystal on one section is pushed to its restriction**: a universal arrow from a crystal
without values at the points over fields off the section restricts along it to an isomorphism. -/
theorem isIso_sectionPullback_map_of_classified
    {M : qcohHo.obj (op W.deRham)}
    {N : qcohHo.obj (op ((schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R))))}
    {η : M ⟶ (sheafPullback (classifiedProjection P)).obj N}
    (hη : (sheafPullback (classifiedProjection P)).IsUniversalArrowTo η)
    (hoff : ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra W.deRham).app _ y = algebraVertex R' → IsFieldAlgebra R' →
        (∀ w : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).obj, IsField w.1 →
          IsEmpty (G.obj w ⟶ ClassicalPrestack.classicalPointAt y)) →
        ∀ (d : ℤ) i, ((valueTuple W.deRham M.as.as y).obj i).toDGModule.HomologyVanishes d) :
    IsIso ((sheafPullback (classifiedSection G)).map η) := by
  have hW := isStableCategory_qcoh W.deRham
  have hY := isStableCategory_qcoh ((schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R)))
  have := hW.quasicategory
  have := hY.quasicategory
  obtain ⟨_, _, _, _, _, φ, -, hdist⟩ := exists_isTriangulated_hoFunctor _ hW
  obtain ⟨_, _, _, _, _, φY, -, hdistY⟩ := exists_isTriangulated_hoFunctor _ hY
  obtain ⟨hQs, hQt⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingPullback_field (classifiedProjection P)) hW.exists_zero φY φ
    hY.exists_zero (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _) fun _ => inferInstance)
    hdistY hdist
  obtain ⟨hPs, hPt⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingPullback_field (classifiedSection G)) hY.exists_zero φ φY
    hW.exists_zero (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh W.deRham)
      fun _ => inferInstance) hdist hdistY
  have e : sheafPullback (classifiedProjection P) ⋙ sheafPullback (classifiedSection G) = 𝟭 _ :=
    classifiedSection_comp_projection P G hG
  have := fun _ : Unit => hPs
  have := fun _ : Unit => hPt
  let f := (SSet.hoFunctor.map (underlyingPullback (classifiedSection G))).toFunctor.map η ≫
    eqToHom (CategoryTheory.Functor.congr_obj e N)
  have hbij := fun Z => bijective_sum_of_classified P hc hP hiso hsurj hR hκ q hq hqκ
    (fun _ : Unit => G) (fun _ => hG) (fun i j h => absurd (Subsingleton.elim i j) h) φ hdist
    (Q := (SSet.hoFunctor.map (underlyingPullback (classifiedProjection P))).toFunctor) rfl
    (Ps := fun _ : Unit =>
      (SSet.hoFunctor.map (underlyingPullback (classifiedSection G))).toFunctor)
    (fun _ => rfl) (fun _ => e) hη
    (fun R' y hy hR' h => hoff R' y hy hR' fun w hw => h () w hw)
    (preadditiveCoyoneda.obj (op Z)) 0
  have : IsIso ((shiftFunctor _ (0 : ℤ)).map f) := isIso_of_bijective_postcomp _ fun Z => by
    have key : ∀ g, (∑ _i : Unit, (preadditiveCoyoneda.obj (op Z)).map ((shiftFunctor _ (0 : ℤ)).map f) g) =
        g ≫ (shiftFunctor _ (0 : ℤ)).map f := fun g => (Fintype.sum_unique _).trans rfl
    refine ⟨fun g g' h => ?_, fun g => ?_⟩
    · exact congrFun ((hbij Z).1 (a₁ := fun _ => g) (a₂ := fun _ => g')
        ((key g).trans (h.trans (key g').symm))) ()
    · obtain ⟨x, hx⟩ := (hbij Z).2 g
      exact ⟨x (), (key (x ())).symm.trans hx⟩
  have : IsIso f := isIso_of_reflects_iso f (shiftFunctor _ (0 : ℤ))
  exact (isIso_comp_right_iff _ (eqToHom (CategoryTheory.Functor.congr_obj e N))).1 this

end Classified

end LanglandsTheory

end
