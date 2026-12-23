/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Assembly
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.Model
import Canon.CobordismLurie.FunctorCategory.Proofs.Restriction
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.TargetInvariance
import Canon.Lemmas.InfinityCat.HomotopicEdges
import Canon.Lemmas.Quasicategory.MapSpace

/-!
# Mapping spaces of a localisation of diagrams are spaces of coherent transformations

Let `L` be a localisation of the nerve of a category of diagrams of Kan complexes at the levelwise
weak homotopy equivalences.  The mapping space of the localisation between the images of two
diagrams is the space of homotopy coherent transformations between them.

The mapping spaces are known for diagrams with injectively fibrant values.  Every diagram is
replaced by such a one, and the spaces of coherent transformations are invariant under this.

## Main results

* `CobordismGeneral.Models.exists_mapSpace_coherentNat`
* `CobordismGeneral.Models.exists_edge_and_iff_of_isWeakEquivalence`: the points of such a space.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat HigherCat

noncomputable section

namespace CobordismGeneral.Models

open FibrantObj
open CobordismGeneral.Localisation (π₀_mk_eq_of_homMk_edge_eq)
open SatakeTheory.AnimatedEquivalence (isWeakEquivalence_uliftFunctor_map)
open CobordismLurie.FunctorCategory (mapsToCoherent mapsToCoherent_app_apply
  isWeakEquivalence_mapsToCoherent)

variable {A : Type (u + 1)} [Category.{u} A] {E : Type} [SmallCategory E]
  {U : A ⥤ E ⥤ SSet.{u}} {C : SSet.{u + 1}} {L : nerve A ⟶ C}

/-- The class of an edge in the homotopy category. -/
private abbrev edgeClass {x y : C _⦋0⦌} (e : SSet.Edge x y) :
    (SSet.Truncated.HomotopyCategory.mk x : ((SSet.truncation 2).obj C).HomotopyCategory) ⟶
      SSet.Truncated.HomotopyCategory.mk y :=
  SSet.Truncated.HomotopyCategory.homMk e.toTruncated

/-- The class of the image of a map. -/
private abbrev imageClass (L : nerve A ⟶ C) {a b : A} (f : a ⟶ b) :=
  edgeClass ((nerve.edgeMk f).map L)

/-- The class of the edge that a point of a mapping space gives. -/
private abbrev pointClass {x y : C _⦋0⦌} (v : (C.mapSpace x y) _⦋0⦌) :=
  edgeClass (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v))

private theorem imageClass_comp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    imageClass L f ≫ imageClass L g = imageClass L (f ≫ g) :=
  SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map L).toTruncated

/-- A map out of a lifted space takes points joined by a path to such points. -/
private theorem mk_app_up {K : SSet.{u}} {M : SSet.{u + 1}}
    (c : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ M) {a b : K _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (c.app (op ⦋0⦌) (ULift.up a)) = SSet.π₀.mk (c.app (op ⦋0⦌) (ULift.up b)) :=
  congrArg (SSet.π₀.lift (fun d : K _⦋0⦌ => SSet.π₀.mk (c.app (op ⦋0⦌) (ULift.up d)))
    fun _ _ e => SSet.π₀.sound ((SSet.Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
      (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)).map c)) h

/-- A space that is weakly equivalent to a mapping space has the edges as its points: every edge is
homotopic to the edge of a point, and two points have homotopic edges exactly when they are joined
by a path. -/
theorem exists_edge_and_iff_of_isWeakEquivalence [SSet.Quasicategory C] {K : SSet.{u}}
    {x y : C _⦋0⦌} {c : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ C.mapSpace x y}
    (hc : IsWeakEquivalence c) {Φ : K _⦋0⦌ → SSet.Edge x y}
    (h : ∀ F, SSet.mapSpace.edge (SSet.yonedaEquiv.symm (c.app _ (ULift.up F))) = Φ F) :
    (∀ G, ∃ F, Nonempty (SSet.Edge.CompStruct (Φ F) (.id _) G)) ∧
      ∀ F F', Nonempty (SSet.Edge.CompStruct (Φ F) (.id _) (Φ F')) ↔
        SSet.π₀.mk F = SSet.π₀.mk F' := by
  obtain rfl : Φ = _ := funext fun F => (h F).symm
  refine ⟨fun G => ?_, fun F F' => (nonempty_compStruct_id_iff _ _).trans ⟨fun e =>
    π₀_mk_eq_of_uliftUp (hc.bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans
      ((π₀_mk_eq_of_homMk_edge_eq _ _ e).trans (SSet.mapπ₀_mk _ _).symm))), fun e =>
        homMk_edge_eq_of_π₀_mk_eq (mk_app_up c e)⟩⟩
  obtain ⟨g, rfl⟩ := SSet.mapSpace.edge_bijective.2 G
  obtain ⟨z, hz⟩ := hc.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv g))
  obtain ⟨⟨F⟩, rfl⟩ := z.mk_surjective
  exact ⟨F, (nonempty_compStruct_id_iff _ _).2 ((homMk_edge_eq_of_π₀_mk_eq
    ((SSet.mapπ₀_mk _ _).symm.trans hz)).trans (congrArg (fun t =>
      edgeClass (SSet.mapSpace.edge t)) (SSet.yonedaEquiv.symm_apply_apply g)))⟩

/-- The coherent transformation of a map of diagrams. -/
theorem mapsToCoherent_ofHom {F G : E ⥤ SSet.{u}} (f : F ⟶ G) :
    (mapsToCoherent F G).app (op ⦋0⦌) (Canon.mapSpace.ofHom f) = coherentNat.ofNatTrans f := by
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun r =>
    ConcreteCategory.hom_ext _ _ fun ⟨y, t, s⟩ => ?_)
  refine (mapsToCoherent_app_apply F G _ σ y t s).trans ?_
  exact congrArg (fun g => g.app r y) (f.naturality σ.hom).symm

variable [U.Full] [U.Faithful]

/-- Maps between the replacements of two diagrams, as coherent transformations out of the first
diagram. -/
private def fromMaps (hU : IsKanSaturated U) (a b : A) :
    Canon.mapSpace (U.obj (replacement hU a)) (U.obj (replacement hU b)) ⟶
      coherentNat (U.obj a) (U.obj (replacement hU b)) :=
  Canon.mapSpace.precomp (U.map (toReplacement hU a)) _ ≫ mapsToCoherent _ _

private theorem isWeakEquivalence_fromMaps (hU : IsKanSaturated U) (a b : A) :
    IsWeakEquivalence (fromMaps hU a b) :=
  have h := ((FibrantObj.replace hU).obj b).fibrant
  (Bridge.isWeakEquivalence_iff _).1 ((Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
    (fun d => (Bridge.isWeakEquivalence_iff _).2 (toReplacement_mem hU a d)) h).comp
      (isWeakEquivalence_mapsToCoherent _ h))

omit [U.Faithful] in
private theorem fromMaps_ofHom (hU : IsKanSaturated U) {a b : A}
    (ψ : replacement hU a ⟶ replacement hU b) :
    (fromMaps hU a b).app (op ⦋0⦌) (Canon.mapSpace.ofHom (U.map ψ)) =
      coherentNat.ofNatTrans (U.map (toReplacement hU a ≫ ψ)) :=
  (congrArg ((mapsToCoherent _ _).app _) (Canon.mapSpace.precomp_ofHom _ _)).trans
    ((mapsToCoherent_ofHom _).trans (congrArg coherentNat.ofNatTrans (U.map_comp _ _).symm))

/-- After the replacement of its target a coherent transformation is a map, up to a path. -/
private theorem exists_map_postcomp (hU : IsKanSaturated U) {a b : A}
    (φ : (coherentNat (U.obj a) (U.obj b)) _⦋0⦌) : ∃ ψ : replacement hU a ⟶ replacement hU b,
      SSet.π₀.mk ((coherentNat.postcomp _ (U.map (toReplacement hU b))).app _ φ) =
        SSet.π₀.mk (coherentNat.ofNatTrans (U.map (toReplacement hU a ≫ ψ))) := by
  obtain ⟨x, hx⟩ := (isWeakEquivalence_fromMaps hU a b).bijective_mapπ₀.2
    (SSet.π₀.mk ((coherentNat.postcomp _ (U.map (toReplacement hU b))).app _ φ))
  obtain ⟨v, rfl⟩ := x.mk_surjective
  obtain ⟨f, rfl⟩ := Canon.mapSpace.ofHom_surjective v
  obtain ⟨ψ, rfl⟩ := U.map_surjective f
  exact ⟨ψ, hx.symm.trans ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (fromMaps_ofHom hU ψ)))⟩

variable [SSet.Quasicategory C]

/-- The comparison for two diagrams: followed by the replacement of the target, the image of a
coherent transformation is the image of a map that it becomes. -/
private theorem exists_comparison (hU : IsKanSaturated U)
    (hL : SSet.IsLocalizationAt (nerveEdges (diagramEquivalences U)) L) (a b : A) :
    ∃ c : SSet.uliftFunctor.{u + 1, u}.obj (coherentNat (U.obj a) (U.obj b)) ⟶
        C.mapSpace (imageVertex L a) (imageVertex L b), IsWeakEquivalence c ∧
      ∀ (φ : (coherentNat (U.obj a) (U.obj b)) _⦋0⦌) (ψ : replacement hU a ⟶ replacement hU b),
        SSet.π₀.mk ((coherentNat.postcomp _ (U.map (toReplacement hU b))).app _ φ) =
          SSet.π₀.mk (coherentNat.ofNatTrans (U.map (toReplacement hU a ≫ ψ))) →
        pointClass (c.app _ (ULift.up φ)) ≫ imageClass L (toReplacement hU b) =
          imageClass L (toReplacement hU a ≫ ψ) := by
  obtain ⟨T, hT, hTe⟩ := exists_extension hU hL
  let X : FibrantObj U := (FibrantObj.replace hU).obj a
  let Y : FibrantObj U := (FibrantObj.replace hU).obj b
  let wa : a ⟶ X.obj := toReplacement hU a
  let wb : b ⟶ Y.obj := toReplacement hU b
  have hb : InfinityCat.IsInvertibleEdge ((nerve.edgeMk wb).map L) :=
    isInvertibleEdge_map_edgeMk hL (toReplacement_mem hU b)
  have hi : IsIso (imageClass L wb) := (isInvertibleEdge_iff_isIso_class _).1 hb
  obtain ⟨β, -, hs, -⟩ := id hb
  have hβ : edgeClass β = inv (imageClass L wb) :=
    (IsIso.inv_eq_of_hom_inv_id (((TwoCells.nonempty_compStruct_iff _ _ _).1 hs).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _))).symm
  have hβi : InfinityCat.IsInvertibleEdge β :=
    (isInvertibleEdge_iff_isIso_class _).2 (by
      change IsIso (edgeClass β)
      rw [hβ]
      infer_instance)
  obtain ⟨k, hk, hk'⟩ := exists_mapSpace_comparison hT hTe X Y
    (isInvertibleEdge_map_edgeMk hL (toReplacement_mem hU a)) hβi
  -- both spaces of coherent transformations are the one into the replaced target
  let m : CoherentNerve.liftedHom X Y ⟶
      SSet.uliftFunctor.{u + 1, u}.obj (coherentNat (U.obj a) (U.obj Y.obj)) :=
    SSet.uliftFunctor.{u + 1, u}.map (fromMaps hU a b)
  have hm : IsWeakEquivalence m :=
    isWeakEquivalence_uliftFunctor_map (isWeakEquivalence_fromMaps hU a b)
  let p : SSet.uliftFunctor.{u + 1, u}.obj (coherentNat (U.obj a) (U.obj b)) ⟶
      SSet.uliftFunctor.{u + 1, u}.obj (coherentNat (U.obj a) (U.obj Y.obj)) :=
    SSet.uliftFunctor.{u + 1, u}.map (coherentNat.postcomp _ (U.map wb))
  have hp : IsWeakEquivalence p := isWeakEquivalence_uliftFunctor_map
    (coherentNat.isWeakEquivalence_postcomp _ _ (toReplacement_mem hU b) (hU.kan b) (hU.kan _))
  have : SSet.KanComplex (C.mapSpace (imageVertex L a) (imageVertex L b)) :=
    SSet.kanComplex_homSpace_of_quasicategory _ _
  obtain ⟨q, hq⟩ := (hm (C.mapSpace (imageVertex L a) (imageVertex L b))).2 (HomotopyClass.mk k)
  obtain ⟨c, rfl⟩ := HomotopyClass.mk_surjective q
  rw [HomotopyClass.precomp_mk] at hq
  refine ⟨p ≫ c, hp.comp (.of_comp_left hm (hk.of_homotopyClass_eq hq.symm)), fun φ ψ h => ?_⟩
  -- the value of the comparison at a map
  let v : (CoherentNerve.liftedHom X Y) _⦋0⦌ := ULift.up (Canon.mapSpace.ofHom (U.map ψ))
  let e : (Δ[0] : SSet.{u + 1}) ⟶ CoherentNerve.liftedHom X Y := SSet.const v
  have h₁ : SSet.π₀.mk ((p ≫ c).app (op ⦋0⦌) (ULift.up φ)) = SSet.π₀.mk (k.app _ v) :=
    (mk_app_up c h).trans ((congrArg (fun d => SSet.π₀.mk (c.app (op ⦋0⦌) (ULift.up d)))
      (fromMaps_ofHom hU ψ).symm).trans ((SSet.mapπ₀_mk (m ≫ c) v).symm.trans
        ((congrArg (fun t => t (SSet.π₀.mk v))
          (FurtherTheory.FusionLoops.HigherCat.mapπ₀_eq_of_homotopyClass_mk_eq hq)).trans
            (SSet.mapπ₀_mk k v))))
  have he : SSet.yonedaEquiv.symm (k.app (op ⦋0⦌) v) = e ≫ k :=
    (SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp _ k).symm
  have h₂ : constCls (Δ[0] : SSet.{u + 1}) ((nerve.edgeMk wa).map L) ≫ familyCls hT e =
      constCls Δ[0] ((nerve.edgeMk (wa ≫ ψ)).map L) :=
    (congrArg (_ ≫ ·) (familyCls_const hT (X := X) (Y := Y) ψ)).trans (constCls_comp
      (((nerve.nonempty_compStruct_iff wa ψ (wa ≫ ψ)).2 rfl).some.map L))
  have h₃ := ((MapSpace.cls_eq_constCls_edge (e ≫ k)).symm.trans ((hk' _ e).trans
    (Category.assoc _ _ _).symm)).trans (congrArg (· ≫ constCls Δ[0] β) h₂)
  have h₄ : pointClass (k.app _ v) = imageClass L (wa ≫ ψ) ≫ edgeClass β :=
    (congrArg (fun z => edgeClass (SSet.mapSpace.edge z)) he).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1
        (MapSpace.nonempty_compStruct_of_constCls_eq h₃.symm)).symm
  refine (congrArg (· ≫ imageClass L wb) ((homMk_edge_eq_of_π₀_mk_eq h₁).trans h₄)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)))
  exact (congrArg (· ≫ imageClass L wb) hβ).trans (IsIso.inv_hom_id _)

/-- **The mapping spaces of a localisation of diagrams.**  Let `L` be a localisation at the
levelwise weak homotopy equivalences of a category of diagrams of Kan complexes that is closed under
these equivalences, and let `v a` be the image of the diagram `a`.  A homotopy coherent
transformation `φ` from `a` to `b` gives an edge `Φ φ` from `v a` to `v b`, and `Φ` is the effect on
points of a weak homotopy equivalence from the space of coherent transformations to the mapping
space.  The edge of a map is its image under `L`, and composition with maps on either side goes to
composition with their images. -/
theorem exists_mapSpace_coherentNat (hU : IsKanSaturated U)
    (hL : SSet.IsLocalizationAt (nerveEdges (diagramEquivalences U)) L) {v : A → C _⦋0⦌}
    (hv : ∀ a, imageVertex L a = v a) :
    ∃ Φ : ∀ a b : A, (coherentNat (U.obj a) (U.obj b)) _⦋0⦌ → SSet.Edge (v a) (v b),
      (∀ a b : A, ∃ c : SSet.uliftFunctor.{u + 1, u}.obj (coherentNat (U.obj a) (U.obj b)) ⟶
        C.mapSpace (v a) (v b), IsWeakEquivalence c ∧
          ∀ φ, SSet.mapSpace.edge (SSet.yonedaEquiv.symm (c.app _ (ULift.up φ))) = Φ a b φ) ∧
      (∀ (a b : A) (f : a ⟶ b), Nonempty (SSet.Edge.CompStruct
        (Φ a b (coherentNat.ofNatTrans (U.map f))) (.id _)
          (((nerve.edgeMk f).map L).ofEq (hv a) (hv b)))) ∧
      (∀ (a a' b : A) (f : a ⟶ a') (φ : (coherentNat (U.obj a') (U.obj b)) _⦋0⦌),
        Nonempty (SSet.Edge.CompStruct (((nerve.edgeMk f).map L).ofEq (hv a) (hv a')) (Φ a' b φ)
          (Φ a b ((coherentNat.precomp (U.map f) _).app _ φ)))) ∧
      ∀ (a b b' : A) (φ : (coherentNat (U.obj a) (U.obj b)) _⦋0⦌) (g : b ⟶ b'),
        Nonempty (SSet.Edge.CompStruct (Φ a b φ) (((nerve.edgeMk g).map L).ofEq (hv b) (hv b'))
          (Φ a b' ((coherentNat.postcomp _ (U.map g)).app _ φ))) := by
  obtain rfl : v = fun a => imageVertex L a := funext fun a => (hv a).symm
  choose c hc h using exists_comparison hU hL
  have hw (a : A) : IsIso (imageClass L (toReplacement hU a)) :=
    (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_map_edgeMk hL (toReplacement_mem hU a))
  refine ⟨fun a b φ => SSet.mapSpace.edge (SSet.yonedaEquiv.symm ((c a b).app _ (ULift.up φ))),
    fun a b => ⟨c a b, hc a b, fun _ => rfl⟩, fun a b f => (nonempty_compStruct_id_iff _ _).2 ?_,
    fun a a' b f φ => (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_,
    fun a b b' φ g => (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  · refine (cancel_mono (imageClass L (toReplacement hU b))).1 ((h a b _ (replacementMap hU f)
      ?_).trans (Eq.trans ?_ (imageClass_comp f _).symm))
    · refine congrArg SSet.π₀.mk ((coherentNat.postcomp_ofNatTrans _ _).trans
        (congrArg coherentNat.ofNatTrans ?_))
      rw [← U.map_comp, toReplacement_naturality]
    · rw [toReplacement_naturality]
  · obtain ⟨ψ, hψ⟩ := exists_map_postcomp hU φ
    have e : toReplacement hU a ≫ replacementMap hU f ≫ ψ = f ≫ toReplacement hU a' ≫ ψ := by
      rw [← Category.assoc, ← toReplacement_naturality, Category.assoc]
    have hψ' := h a b ((coherentNat.precomp (U.map f) _).app _ φ) (replacementMap hU f ≫ ψ) <| by
      refine (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) φ)) (coherentNat.precomp_postcomp
        (U.map f) (U.map (toReplacement hU b))).symm).trans
          ((SSet.mapπ₀_mk (coherentNat.precomp (U.map f) _) _).symm.trans
            ((congrArg (SSet.mapπ₀ (coherentNat.precomp (U.map f) _)) hψ).trans
              ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
                ((coherentNat.precomp_ofNatTrans _ _).trans (congrArg _ ?_))))))
      rw [← U.map_comp, e]
    refine (cancel_mono (imageClass L (toReplacement hU b))).1 (Eq.trans ?_ hψ'.symm)
    rw [e]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h a' b φ ψ hψ)).trans
      (imageClass_comp f _))
  · obtain ⟨ψ, hψ⟩ := exists_map_postcomp hU φ
    have hψ' := h a b' ((coherentNat.postcomp _ (U.map g)).app _ φ) (ψ ≫ replacementMap hU g) <| by
      have e : coherentNat.postcomp (U.obj a) (U.map g) ≫
          coherentNat.postcomp _ (U.map (toReplacement hU b')) =
            coherentNat.postcomp _ (U.map (toReplacement hU b)) ≫
              coherentNat.postcomp _ (U.map (replacementMap hU g)) := by
        rw [← coherentNat.postcomp_comp, ← coherentNat.postcomp_comp, ← U.map_comp, ← U.map_comp,
          toReplacement_naturality]
      refine (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) φ)) e).trans
        ((SSet.mapπ₀_mk (coherentNat.postcomp _ (U.map (replacementMap hU g))) _).symm.trans
          ((congrArg (SSet.mapπ₀ (coherentNat.postcomp _ (U.map (replacementMap hU g)))) hψ).trans
            ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
              ((coherentNat.postcomp_ofNatTrans _ _).trans (congrArg _ ?_))))))
      rw [← U.map_comp, Category.assoc]
    refine (cancel_mono (imageClass L (toReplacement hU b'))).1 (Eq.trans ?_ hψ'.symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((imageClass_comp g _).trans
      (Eq.trans ?_ (imageClass_comp _ (replacementMap hU g)).symm))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h a b φ ψ hψ)).trans ?_)))
    · rw [toReplacement_naturality]
    · rw [← Category.assoc (toReplacement hU a)]
      exact imageClass_comp _ _

end CobordismGeneral.Models
