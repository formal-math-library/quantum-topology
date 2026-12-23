import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange
import Canon.Lemmas.InfinityCat.IsofibrationEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.SourceTwist

/-!
# Sections of equivalent isofibrations

Equivalent isofibrations, over bases that may change by an equivalence too, have equivalent fibres.
Applied to the infinity-categories of maps this shows that the sections of an isofibration over a
given map, and those with a property, depend on it up to equivalence only.

## Main results

* `InfinityCat.IsIsofibration.ihom_map`: postcomposition with an isofibration.
* `InfinityCat.isEquivalence_fibre_of_square`: equivalences on fibres.
* `InfinityCat.exists_isEquivalence_sectionsWith`: equivalences of sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  Opposite

namespace InfinityCat

variable {X Y B B' : SSet.{u}}

/-- An invertible edge of the infinity-category of maps is a transformation with invertible
components. -/
theorem isInvertibleTransformation_uncurry [Quasicategory Y] {K : SSet.{u}}
    {x y : ((ihom K).obj Y) _⦋0⦌} {f : Edge x y} (hf : Nonempty f.InvStruct) :
    IsInvertibleTransformation (uncurry (SSet.yonedaEquiv.symm f.edge)) := fun k => by
  obtain ⟨J⟩ := hf
  let ev : (ihom K).obj Y ⟶ Y := lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app Y
  have h : lift (SSet.const k) (𝟙 Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm f.edge) =
      SSet.yonedaEquiv.symm f.edge ≫ ev := by
    rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, comp_const,
      Category.comp_id]
  have e := (congrArg SSet.yonedaEquiv h).trans ((SSet.yonedaEquiv_comp _ ev).trans
    (congrArg (ev.app _) (Equiv.apply_symm_apply _ _)))
  exact (isInvertibleEdge_iff_edge _).2 (e ▸ ⟨(J.map ev).ofEq rfl⟩)

/-- The value of a curried map at an end of the interval. -/
theorem curry_app_obj₀Equiv_symm {K Z : SSet.{u}} (g : K ⊗ Δ[1] ⟶ Z) (i : Fin 2) :
    (curry g).app _ (stdSimplex.obj₀Equiv.symm i) = homVertexEquiv K Z
      (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ g) := by
  refine (homVertexEquiv K _).symm.injective ?_
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_curry, Equiv.symm_apply_apply]

/-- Postcomposition with an isofibration is an isofibration. -/
theorem IsIsofibration.ihom_map {r : X ⟶ Y} (hr : IsIsofibration r) (K : SSet.{u}) :
    IsIsofibration ((ihom K).map r) := by
  obtain ⟨hX, hY, hri, -⟩ := id hr
  refine ⟨inferInstance, inferInstance, inferInstance, fun x y f hf => ?_⟩
  have e₀ : (homVertexEquiv K X).symm x ≫ r = ι₀ ≫ uncurry (SSet.yonedaEquiv.symm f.edge) := by
    refine (homVertexEquiv K Y).injective (Eq.trans ?_ (curry_app_obj₀Equiv_symm _ 0))
    rw [curry_uncurry, yonedaEquiv_symm_app_zero, f.src_eq]
    exact (homVertexEquiv K Y).symm.injective (by
      rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply])
  obtain ⟨H, H₀, Hr, hH⟩ :=
    hr.exists_lift_transformation _ _ e₀ (isInvertibleTransformation_uncurry hf)
  refine ⟨_, Edge.mk (SSet.yonedaEquiv (curry H)) ?_ rfl, ?_, ?_⟩
  · rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    exact (curry_app_obj₀Equiv_symm H 0).trans
      ((congrArg (homVertexEquiv K X) H₀).trans (Equiv.apply_symm_apply _ _))
  · obtain ⟨J⟩ := isInvertibleEdge_curry_of_components H fun k =>
      (isInvertibleEdge_iff_edge _).1 (hH k)
    exact ⟨J.ofEq rfl⟩
  · refine (SSet.yonedaEquiv_comp (curry H) _).symm.trans ?_
    rw [← curry_natural_right, Hr, curry_uncurry, Equiv.apply_symm_apply]

/-- **Equivalences of isofibrations are equivalences on fibres**, also if the base changes by an
equivalence. -/
theorem isEquivalence_fibre_of_square {q : X ⟶ B} {q' : Y ⟶ B'} (hq : IsIsofibration q)
    (hq' : IsIsofibration q') {f : X ⟶ Y} {g : B ⟶ B'} (hf : IsEquivalence f)
    (hg : IsEquivalence g) (w : f ≫ q' = q ≫ g) {b : B _⦋0⦌} {b' : B' _⦋0⦌} (hb : g.app _ b = b')
    {φ : (fibre q b : SSet.{u}) ⟶ fibre q' b'} (hφ : φ ≫ (fibre q' b').ι = (fibre q b).ι ≫ f) :
    IsEquivalence φ := by
  subst hb
  have := hg.1
  let sq := IsPullback.of_hasPullback q' g
  have hs : IsIsofibration (pullback.snd q' g) := hq'.of_isPullback sq
  have hP : IsEquivalence (pullback.fst q' g) :=
    LanglandsTheory.isEquivalence_of_isPullback_precomp
      (LanglandsTheory.isEquivalence_pullbackPrecomp hq' hg (𝟙 B')) sq (IsPullback.id_horiz q')
      (Category.comp_id g).symm _ (Category.comp_id _) pullback.condition
  have ha : IsEquivalence (pullback.lift f q w) :=
    hP.of_comp_right (by rwa [pullback.lift_fst])
  have := hq.2.2.1
  have := hs.2.2.1
  have hF := (ha.isEquivalenceOver_of_isIsofibration hq hs (pullback.lift_snd _ _ _))
    |>.isEquivalence_fibreMap b
  have e : φ = fibreMap (pullback.lift f q w) (pullback.lift_snd _ _ _) b ≫
      (fibreIsoOfIsPullback sq b).hom := by
    rw [← cancel_mono (fibre q' (g.app _ b)).ι, Category.assoc, fibreIsoOfIsPullback_hom_ι, hφ,
      fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, pullback.lift_fst]
  have := hF.1
  have := hF.2.1
  rw [e]
  exact hF.comp (isEquivalence_of_isIso _)

/-- An equivalence between simplicial subsets restricts to one between their parts with given
vertices. -/
theorem IsEquivalence.exists_inf_fullSubcomplex {A : X.Subcomplex} {B : Y.Subcomplex}
    {f : (A : SSet.{u}) ⟶ (B : SSet.{u})} (hf : IsEquivalence f) {P : Set (X _⦋0⦌)}
    {Q : Set (Y _⦋0⦌)} (hPQ : ∀ a : (A : SSet.{u}) _⦋0⦌, a.1 ∈ P ↔ (f.app _ a).1 ∈ Q)
    (hQ : ∀ (a b : (B : SSet.{u}) _⦋0⦌) (g : Edge a b), IsInvertibleEdge g → b.1 ∈ Q → a.1 ∈ Q) :
    ∃ e : ((A ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ⟶
      ((B ⊓ fullSubcomplex Y Q : Y.Subcomplex) : SSet.{u}), IsEquivalence e := by
  have h : ∀ {Z : SSet.{u}} (C : Z.Subcomplex) (R : Set (Z _⦋0⦌)),
      Nonempty (((C ⊓ fullSubcomplex Z R : Z.Subcomplex) : SSet.{u}) ≅
        (fullSubcomplex (C : SSet.{u}) {c | c.1 ∈ R} : SSet.{u})) := fun {Z} C R => by
    refine ⟨⟨Subcomplex.lift (Subcomplex.homOfLE inf_le_left) (range_le_fullSubcomplex _ fun x =>
      (vertex_mem_fullSubcomplex_iff _).1 x.2.2), Subcomplex.lift
        ((fullSubcomplex (C : SSet.{u}) {c | c.1 ∈ R}).ι ≫ C.ι) (le_inf ?_
          (range_le_fullSubcomplex _ fun x => (vertex_mem_fullSubcomplex_iff _).1 x.2)),
      rfl, rfl⟩⟩
    rintro d _ ⟨x, rfl⟩
    exact x.1.2
  obtain ⟨i⟩ := h A P
  obtain ⟨j⟩ := h B Q
  have he := hf.fullMap (P := {a : (A : SSet.{u}) _⦋0⦌ | a.1 ∈ P})
    (Q := {b : (B : SSet.{u}) _⦋0⦌ | b.1 ∈ Q}) (Set.ext hPQ) hQ
  exact ⟨_, he.iso_comp_iso i j.symm⟩

/-- **Sections with a property, along equivalences.**  Let `Φ` be an equivalence of the maps from
`K` to `X` with those from `L` to `Y` that covers an equivalence for the bases of isofibrations.
Then the sections with corresponding properties are equivalent. -/
theorem exists_isEquivalence_sectionsWith {K L : SSet.{u}} {q : X ⟶ B} {q' : Y ⟶ B'}
    (hq : IsIsofibration q) (hq' : IsIsofibration q') {Φ : (ihom K).obj X ⟶ (ihom L).obj Y}
    {Ψ : (ihom K).obj B ⟶ (ihom L).obj B'} (hΦ : IsEquivalence Φ) (hΨ : IsEquivalence Ψ)
    (w : Φ ≫ (ihom L).map q' = (ihom K).map q ≫ Ψ) {b : K ⟶ B} {b' : L ⟶ B'}
    (hb : Ψ.app _ (homVertexEquiv K B b) = homVertexEquiv L B' b') {P : (K ⟶ X) → Prop}
    {Q : (L ⟶ Y) → Prop} (hPQ : ∀ F, F ≫ q = b →
      (P F ↔ Q ((homVertexEquiv L Y).symm (Φ.app _ (homVertexEquiv K X F)))))
    (hQ : ∀ F G, AreNaturallyEquivalentOver q' F G → F ≫ q' = b' → Q G → Q F) :
    ∃ e : (sectionsWith q b P : SSet.{u}) ⟶ (sectionsWith q' b' Q : SSet.{u}),
      IsEquivalence e := by
  have := hq'.1
  have := hq'.2.1
  have := hq'.2.2.1
  have hr : Subcomplex.range ((sections q b).ι ≫ Φ) ≤ sections q' b' :=
    range_le_fibre _ _ _ (by
      rw [Category.assoc, w, ← Category.assoc, fibre_ι_comp, const_comp, hb])
  refine (isEquivalence_fibre_of_square (hq.ihom_map K) (hq'.ihom_map L) hΦ hΨ w hb
    (φ := Subcomplex.lift _ hr) (Subcomplex.lift_ι _ _)).exists_inf_fullSubcomplex
      (fun F => ?_) fun F G g hg => ?_
  · have := hPQ ((homVertexEquiv K X).symm F.1) (by
      rw [← homVertexEquiv_symm_ihom_map, (vertex_mem_fibre_iff _ _ _).1 F.2,
        Equiv.symm_apply_apply])
    rwa [Equiv.apply_symm_apply] at this
  · let H := uncurry (SSet.yonedaEquiv.symm g.edge ≫ (sections q' b').ι)
    have hH : H ≫ q' = fst L Δ[1] ≫ b' := uncurry_sections_comp _
    have hF : (homVertexEquiv L Y).symm F.1 ≫ q' = b' := by
      rw [← homVertexEquiv_symm_ihom_map, (vertex_mem_fibre_iff _ _ _).1 F.2,
        Equiv.symm_apply_apply]
    have hi : IsInvertibleTransformation H := by
      obtain ⟨J⟩ := hg.nonempty_invStruct
      have h := isInvertibleTransformation_uncurry ⟨J.map (sections q' b').ι⟩
      rwa [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h
    refine hQ _ _ (areNaturallyEquivalentOver_of_transformation H ?_ ?_
      (hH.trans (by rw [hF])) hi) hF
    · refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (SSet.yonedaEquiv.symm g.edge ≫
        (sections q' b').ι) (stdSimplex.obj₀Equiv.symm 0)).symm.trans ?_
      rw [NatTrans.comp_app_apply, yonedaEquiv_symm_app_zero, g.src_eq]
      rfl
    · refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (SSet.yonedaEquiv.symm g.edge ≫
        (sections q' b').ι) (stdSimplex.obj₀Equiv.symm 1)).symm.trans ?_
      rw [NatTrans.comp_app_apply, yonedaEquiv_symm_app_one, g.tgt_eq]
      rfl

end InfinityCat
