/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.EdgeSubcomplexNerve
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.InfinityCat.Proofs.DiagramEquivalence
import Canon.Lemmas.InfinityCat.Proofs.MonicFunctor
import Canon.Lemmas.FurtherNotions.ModuleUnit.SectionEquivalences

/-!
# Sections along a monic functor

A monic functor is an equivalence onto a subcategory that is closed under isomorphism.  An
isomorphism of diagrams lies in such a subcategory when one of its ends does, so the diagrams in the
subcategory are a union of path components of the space of all diagrams.  Hence a monic functor of
isofibrations over a base is an equivalence from the space of sections of its source onto a union of
path components of the space of sections of its target.

## Main results

* `InfinityCat.IsIsofibration.comp_edgeSubcomplex_ι`: a subcategory closed under isomorphism.
* `InfinityCat.IsMonic.isComponentEquivalence_coreMap_sectionsWith`: sections along a monic functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

section Homotopies

variable {K Y : SSet.{u}} [Quasicategory Y]
  {W : MorphismProperty ((truncation 2).obj Y).HomotopyCategory} [W.RespectsIso]
  {H : K ⊗ Δ[1] ⟶ Y} (hH : IsInvertibleTransformation H)

include hH

/-- The two ends of an invertible transformation have the same arrows in a set closed under
isomorphism. -/
theorem app_mem_edgesIn_iff_of_isInvertibleTransformation (w : K _⦋1⦌) :
    (ι₀ ≫ H).app _ w ∈ edgesIn W ↔ (ι₁ ≫ H).app _ w ∈ edgesIn W := by
  have hi (k : K _⦋0⦌) : IsIso (edgeClass (MapEdge.component H rfl rfl k)) :=
    (isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH k))
  have hn := MapEdge.edgeClass_component_natural H rfl rfl (Edge.mk' w)
  refine (edge_mem_edgesIn_iff ((Edge.mk' w).map (ι₀ ≫ H))).trans (Iff.trans ?_
    (edge_mem_edgesIn_iff ((Edge.mk' w).map (ι₁ ≫ H))).symm)
  exact W.arrow_mk_iso_iff (Arrow.isoMk (@asIso _ _ _ _ _ (hi _)) (@asIso _ _ _ _ _ (hi _)) hn.symm)

variable [W.IsStableUnderComposition]

/-- An invertible transformation lies in a subcategory closed under isomorphism when one of its ends
does. -/
theorem range_le_of_isInvertibleTransformation (i : Fin 2)
    (h : Subcomplex.range (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H) ≤
      edgeSubcomplex Y (edgesIn W)) : Subcomplex.range H ≤ edgeSubcomplex Y (edgesIn W) := by
  have h₀ (w : K _⦋1⦌) : (ι₀ ≫ H).app _ w ∈ edgesIn W := by
    have hw := edge_mem_of_mem_edgeSubcomplex (h _ ⟨w, rfl⟩)
    fin_cases i
    · exact hw
    · exact (app_mem_edgesIn_iff_of_isInvertibleTransformation hH w).2 hw
  refine range_le_edgeSubcomplex _ _ fun w => app_mem_of_homotopy H rfl rfl
    mem_edgesIn_of_triangle w (h₀ _)
    ((app_mem_edgesIn_iff_of_isInvertibleTransformation hH _).1 (h₀ _)) ?_
  refine edge_mem_of_mem_edgeSubcomplex
    (edge_mem_of_isInvertibleEdge (MapEdge.component H rfl rfl (K.δ 0 w.1))
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH _)) ?_)
  exact range_le_edgeSubcomplex _ _ h₀ _ ⟨_, rfl⟩

omit hH in
/-- A chain of invertible transformations lies in a subcategory closed under isomorphism when one of
its members does. -/
theorem range_le_of_isInvertible_edges {m : ℕ} {S : K ⊗ Δ[m] ⟶ Y}
    (hS : ∀ θ : (Δ[1] : SSet.{u}) ⟶ Δ[m], IsInvertibleTransformation (K ◁ θ ≫ S)) (i : Fin (m + 1))
    (h : Subcomplex.range (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ S) ≤
      edgeSubcomplex Y (edgesIn W)) : Subcomplex.range S ≤ edgeSubcomplex Y (edgesIn W) := by
  have key (θ : (Δ[1] : SSet.{u}) ⟶ Δ[m]) (l : Fin 2)
      (hl : Subcomplex.range (lift (𝟙 K) (SSet.const (θ.app _ (stdSimplex.obj₀Equiv.symm l))) ≫ S) ≤
        edgeSubcomplex Y (edgesIn W)) :
      Subcomplex.range (K ◁ θ ≫ S) ≤ edgeSubcomplex Y (edgesIn W) := by
    refine range_le_of_isInvertibleTransformation (hS θ) l ?_
    rwa [← Category.assoc, lift_whiskerLeft, const_comp]
  have hj (j : Fin (m + 1)) :
      Subcomplex.range (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ S) ≤
        edgeSubcomplex Y (edgesIn W) := by
    have hv (a b : Fin (m + 1)) (hab : a ≤ b) (l : Fin 2) :
        (SSet.yonedaEquiv.symm (stdSimplex.edge m a b hab) : (Δ[1] : SSet.{u}) ⟶ Δ[m]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm l) = stdSimplex.obj₀Equiv.symm (![a, b] l) := by
      ext x
      fin_cases l <;> rfl
    have hθ (θ : (Δ[1] : SSet.{u}) ⟶ Δ[m]) (l : Fin 2) :
        Subcomplex.range (lift (𝟙 K) (SSet.const (θ.app _ (stdSimplex.obj₀Equiv.symm l))) ≫ S) ≤
          Subcomplex.range (K ◁ θ ≫ S) := by
      rw [← const_comp, ← lift_whiskerLeft, Category.assoc, Subcomplex.range_comp]
      exact Subcomplex.image_le_range _ _
    rcases le_total i j with hij | hij
    · have h₁ := hθ (SSet.yonedaEquiv.symm (stdSimplex.edge m i j hij)) 1
      rw [hv] at h₁
      refine h₁.trans (key _ 0 ?_)
      rwa [hv]
    · have h₁ := hθ (SSet.yonedaEquiv.symm (stdSimplex.edge m j i hij)) 0
      rw [hv] at h₁
      refine h₁.trans (key _ 1 ?_)
      rwa [hv]
  refine range_le_edgeSubcomplex _ _ fun w => ?_
  let θ : (Δ[1] : SSet.{u}) ⟶ Δ[m] := SSet.yonedaEquiv.symm w.2
  obtain ⟨j, hθ⟩ := stdSimplex.obj₀Equiv.symm.surjective (θ.app _ (stdSimplex.obj₀Equiv.symm 0))
  refine edge_mem_of_mem_edgeSubcomplex (key θ 0 (hθ ▸ hj j) _
    ⟨(w.1, SSet.yonedaEquiv (𝟙 _)), congrArg (fun t => S.app (op ⦋1⦌) (w.1, t)) ?_⟩)
  exact (SSet.yonedaEquiv_comp (𝟙 _) θ).symm.trans
    ((congrArg SSet.yonedaEquiv (Category.id_comp θ)).trans (Equiv.apply_symm_apply _ _))

end Homotopies

section Inclusion

/-- The simplices whose edges go to a set of arrows of a category closed under composition. -/
theorem innerFibration_edgeSubcomplex_ι_of_nerve {D : Type u} [Category.{u} D]
    (Q : MorphismProperty D) [Q.IsStableUnderComposition] {Y : SSet.{u}} (g : Y ⟶ nerve D) :
    InnerFibration (edgeSubcomplex Y {w | Q (g.app _ w : ComposableArrows D 1).hom}).ι := by
  let P : Set ((nerve D) _⦋1⦌) := {f | Q (ComposableArrows.hom f)}
  have : Quasicategory (edgeSubcomplex (nerve D) P : SSet.{u}) :=
    quasicategory_edgeSubcomplex _ fun (t : ComposableArrows D 2) h₂ h₀ =>
      show Q (t.map' 0 2) from (congrArg (fun f => Q f) (t.map'_comp 0 1 2)).mpr
        (Q.comp_mem (t.map' 0 1) (t.map' 1 2) h₂ h₀)
  have h : edgeSubcomplex Y {w | Q (g.app _ w : ComposableArrows D 1).hom} =
      (Subcomplex.range (edgeSubcomplex (nerve D) P).ι).preimage g := by
    refine Eq.trans ?_ (congrArg (fun R : (nerve D).Subcomplex => R.preimage g)
      (Subfunctor.range_ι (edgeSubcomplex (nerve D) P)).symm)
    ext ⟨⟨n⟩⟩ x
    exact forall_congr' fun e =>
      iff_of_eq (congrArg (· ∈ P) (NatTrans.naturality_apply g e.op x))
  obtain ⟨t, ht⟩ := exists_isPullback_preimage_range (edgeSubcomplex (nerve D) P).ι g
  rw [h]
  exact ⟨MorphismProperty.of_isPullback ht.flip (innerFibration_of_quasicategory_nerve _).mem⟩

variable {Y : SSet.{u}} {W : MorphismProperty ((truncation 2).obj Y).HomotopyCategory}

/-- The inclusion of a subcategory is an inner fibration. -/
theorem innerFibration_edgeSubcomplex_ι [hW : W.IsStableUnderComposition] :
    InnerFibration (edgeSubcomplex Y (edgesIn W)).ι := by
  let Q : MorphismProperty (hoFunctor.obj Y) := W
  have : Q.IsStableUnderComposition := hW
  let g := nerveAdjunction.unit.app Y
  have h : edgesIn W =
      {w | Q (g.app (op ⦋1⦌) w : ComposableArrows (hoFunctor.obj Y) 1).hom} := by
    ext w
    exact (edge_mem_edgesIn_iff (Edge.mk' w)).trans (iff_of_eq (congrArg
      (fun t : ComposableArrows (hoFunctor.obj Y) 1 => Q t.hom)
        (nerveAdjunction_unit_app_edge (Edge.mk' w)).symm))
  rw [h]
  exact innerFibration_edgeSubcomplex_ι_of_nerve Q g

/-- The sections of a composite are the preimage of the sections. -/
theorem sectionsWith_comp {X B K : SSet.{u}} (f : X ⟶ Y) (q : Y ⟶ B) (b : K ⟶ B)
    (Q : (K ⟶ Y) → Prop) :
    sectionsWith (f ≫ q) b (fun t => Q (t ≫ f)) =
      (sectionsWith q b Q).preimage ((ihom K).map f) := by
  ext ⟨⟨n⟩⟩ x
  refine and_congr (iff_of_eq (congrArg (fun g => x ∈ (fibre g (homVertexEquiv K B b)).obj _)
    ((ihom K).map_comp f q))) ?_
  refine forall_congr' fun v => iff_of_eq (congrArg Q ?_)
  rw [← homVertexEquiv_symm_ihom_map]
  exact congrArg _ (NatTrans.naturality_apply ((ihom K).map f) v.op x)

variable [Quasicategory Y]

/-- An isofibration restricts to an isofibration on a subcategory closed under isomorphism. -/
theorem IsIsofibration.comp_edgeSubcomplex_ι {B : SSet.{u}} {q : Y ⟶ B} (hq : IsIsofibration q)
    [W.RespectsIso] [W.IsStableUnderComposition] :
    IsIsofibration ((edgeSubcomplex Y (edgesIn W)).ι ≫ q) := by
  obtain ⟨-, hB, hi, hlift⟩ := hq
  have : Quasicategory (edgeSubcomplex Y (edgesIn W) : SSet.{u}) := quasicategory_edgesIn
  refine ⟨this, hB,
    ⟨innerFibrations.comp_mem _ _ innerFibration_edgeSubcomplex_ι.mem hi.mem⟩, fun x y e he => ?_⟩
  obtain ⟨z, g, ⟨I⟩, hge⟩ := hlift x.1 y e he
  have hg := isInvertibleEdge_of_invStruct I
  have hm := edge_mem_of_isInvertibleEdge g hg x.2
  let g' : Edge x ⟨z, g.tgt_eq ▸ (edgeSubcomplex Y (edgesIn W)).map (SimplexCategory.δ 0).op hm⟩ :=
    Edge.mk ⟨g.edge, hm⟩ (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
  exact ⟨_, g', (isInvertibleEdge_edgesIn g'
    (isInvertibleEdge_of_edge_eq (f := g) rfl hg)).nonempty_invStruct, hge⟩

/-- The sections in a subcategory closed under isomorphism are a union of path components in the
core of the sections. -/
theorem isPathComponentInclusion_coreMap_sectionsWith {B K : SSet.{u}} {q : Y ⟶ B}
    (hq : IsIsofibration q) [W.RespectsIso] [W.IsStableUnderComposition] {b : K ⟶ B}
    {Q : (K ⟶ Y) → Prop}
    {j : (sectionsWith ((edgeSubcomplex Y (edgesIn W)).ι ≫ q) b
      fun t => Q (t ≫ (edgeSubcomplex Y (edgesIn W)).ι) : SSet.{u}) ⟶ sectionsWith q b Q}
    (hj : j ≫ (sectionsWith q b Q).ι =
      (sectionsWith _ b _).ι ≫ (ihom K).map (edgeSubcomplex Y (edgesIn W)).ι) :
    CobordismLurie.IsPathComponentInclusion (coreMap j) := by
  let E := edgeSubcomplex Y (edgesIn W)
  have hm : Mono (coreMap j) := by
    have : Mono (j ≫ (sectionsWith q b Q).ι) := by
      rw [hj]
      infer_instance
    have := mono_of_mono j (sectionsWith q b Q).ι
    have : Mono (coreMap j ≫ (core (sectionsWith q b Q : SSet.{u})).ι) := by
      rw [coreMap_ι]
      infer_instance
    exact mono_of_mono (coreMap j) (core (sectionsWith q b Q : SSet.{u})).ι
  refine ⟨fun l => (mono_iff_injective _).1 inferInstance, fun {m} s v ⟨y, hy⟩ => ?_⟩
  let S : K ⊗ Δ[m] ⟶ Y := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s.1.1)
  have hS (θ : (Δ[1] : SSet.{u}) ⟶ Δ[m]) : IsInvertibleTransformation (K ◁ θ ≫ S) := by
    obtain ⟨e, rfl⟩ : ∃ e : ⦋1⦌ ⟶ ⦋m⦌, SSet.stdSimplex.map e = θ :=
      ⟨stdSimplex.objEquiv (SSet.yonedaEquiv θ), SSet.yonedaEquiv.injective
        ((SSet.yonedaEquiv_map _).trans (Equiv.symm_apply_apply _ _))⟩
    have h := isInvertibleTransformation_uncurry
      (((s.2 e).map (sectionsWith q b Q).ι).nonempty_invStruct)
    rw [← MonoidalClosed.uncurry_natural_left, SSet.yonedaEquiv_symm_naturality_left]
    exact h
  have hv : Subcomplex.range (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (v.toOrderHom 0))) ≫
      S) ≤ E := by
    have h : (SSet.yonedaEquiv.symm s.1.1).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm (v.toOrderHom 0)) = ((ihom K).map E.ι).app _ y.1.1 := by
      have hv : stdSimplex.obj₀Equiv.symm (v.toOrderHom 0) = stdSimplex.objEquiv.symm v :=
        (Equiv.symm_apply_eq _).2 rfl
      have hy' : (j.app _ y.1).1 = ((ihom K).obj Y).map v.op s.1.1 :=
        congrArg (fun t => t.1.1) hy
      refine (congrArg (fun t => (SSet.yonedaEquiv.symm s.1.1).app (op ⦋0⦌) t) hv).trans ?_
      exact hy'.symm.trans (congrArg (fun t => t.app (op ⦋0⦌) y.1) hj)
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry, h, homVertexEquiv_symm_ihom_map]
    rintro d _ ⟨x, rfl⟩
    exact (((homVertexEquiv K (E : SSet.{u})).symm y.1.1).app d x).2
  have hr := range_le_of_isInvertible_edges hS _ hv
  let x : ((ihom K).obj (E : SSet.{u})) _⦋m⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.curry (Subcomplex.lift S hr))
  have hx : ((ihom K).map E.ι).app _ x = s.1.1 := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι, MonoidalClosed.curry_uncurry,
      Equiv.apply_symm_apply]
  have hxs : x ∈ (sectionsWith (E.ι ≫ q) b fun t => Q (t ≫ E.ι)).obj _ := by
    rw [sectionsWith_comp]
    exact (congrArg (· ∈ (sectionsWith q b Q).obj _) hx).mpr s.1.2
  have hxj : j.app _ ⟨x, hxs⟩ = s.1 :=
    Subtype.ext ((congrArg (fun t => t.app (op ⦋m⦌) ⟨x, hxs⟩) hj).trans hx)
  refine ⟨⟨⟨x, hxs⟩, fun e => ?_⟩, Subtype.ext hxj⟩
  have : Quasicategory (E : SSet.{u}) := quasicategory_edgesIn
  have := (hq.comp_edgeSubcomplex_ι (W := W)).2.2.1
  refine isInvertibleEdge_of_isInvertibleTransformation (π := E.ι ≫ q) _
    (h := K ◁ SSet.stdSimplex.map e ≫ Subcomplex.lift S hr) (fun k => ?_) ?_
  · exact isInvertibleEdge_edgesIn _
      (isInvertibleEdge_of_edge_eq rfl (hS (SSet.stdSimplex.map e) k))
  · rw [MonoidalClosed.curry_natural_left, ← SSet.yonedaEquiv_naturality]
    rfl

end Inclusion

section Sections

variable {X Y B K : SSet.{u}} {q : Y ⟶ B} {b : K ⟶ B} {Q : (K ⟶ Y) → Prop}

/-- Isomorphic sections are naturally equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_sections [InnerFibration q] [Quasicategory Y]
    {s t : (sections q b : SSet.{u}) _⦋0⦌} (e : Edge s t) (he : IsInvertibleEdge e) :
    AreNaturallyEquivalentOver q ((homVertexEquiv K Y).symm s.1)
      ((homVertexEquiv K Y).symm t.1) := by
  let f := SSet.yonedaEquiv.symm e.edge ≫ (sections q b).ι
  have hf (v) : (homVertexEquiv K Y).symm (f.app _ v) =
      lift (𝟙 K) (SSet.const v) ≫ MonoidalClosed.uncurry f :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry f v
  have h₀ : f.app _ (stdSimplex.obj₀Equiv.symm 0) = s.1 :=
    congrArg Subtype.val ((yonedaEquiv_symm_app_zero _).trans e.src_eq)
  have h₁ : f.app _ (stdSimplex.obj₀Equiv.symm 1) = t.1 :=
    congrArg Subtype.val ((yonedaEquiv_symm_app_one _).trans e.tgt_eq)
  obtain ⟨J⟩ := he.nonempty_invStruct
  have hi := isInvertibleTransformation_uncurry ⟨J.map (sections q b).ι⟩
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at hi
  have hs : (homVertexEquiv K Y).symm s.1 ≫ q = b := by
    rw [← homVertexEquiv_symm_ihom_map, (vertex_mem_fibre_iff _ _ _).1 s.2, Equiv.symm_apply_apply]
  exact areNaturallyEquivalentOver_of_transformation (MonoidalClosed.uncurry f)
    ((hf _).symm.trans (congrArg _ h₀)) ((hf _).symm.trans (congrArg _ h₁))
    ((uncurry_sections_comp _).trans (by rw [hs])) hi

/-- The sections with a property that is invariant under equivalence are a union of path components
in the core of the sections. -/
theorem isPathComponentInclusion_coreMap_homOfLE (hq : IsIsofibration q)
    (hQ : ∀ s t, AreNaturallyEquivalentOver q s t → s ≫ q = b → t ≫ q = b → (Q s ↔ Q t)) :
    CobordismLurie.IsPathComponentInclusion
      (coreMap (Subcomplex.homOfLE (inf_le_left : sectionsWith q b Q ≤ sections q b))) := by
  obtain ⟨_, -, _, -⟩ := hq
  have hb (c : (sections q b : SSet.{u}) _⦋0⦌) : (homVertexEquiv K Y).symm c.1 ≫ q = b := by
    rw [← homVertexEquiv_symm_ihom_map, (vertex_mem_fibre_iff _ _ _).1 c.2, Equiv.symm_apply_apply]
  refine ⟨fun _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1) h)),
    fun s v ⟨y, hy⟩ => ?_⟩
  have hs := FoundationalLemmas.PrL.mem_fullSubcomplex_of_mem_core
    (P := {c : (sections q b : SSet.{u}) _⦋0⦌ | Q ((homVertexEquiv K Y).symm c.1)})
    (fun e he => hQ _ _ (areNaturallyEquivalentOver_of_sections e he) (hb _) (hb _)) s.2
    (v₀ := v) ?_
  · exact ⟨⟨⟨s.1.1, s.1.2, hs⟩, fun e => isInvertibleEdge_inf_fullSubcomplex _ (s.2 e)⟩, rfl⟩
  · have h := (sectionsWith_vertex y.1).2
    have hy' : y.1.1 = ((sections q b : SSet.{u}).map v.op s.1).1 := congrArg (fun x => x.1.1) hy
    exact (congrArg (fun c => Q ((homVertexEquiv K Y).symm c)) hy').mp h

/-- **Sections along a monic functor.**  Let `F` be a monic functor of isofibrations over a base.
Then the core of the sections of its source with a property is equivalent to a union of path
components of that of the sections of its target. -/
theorem IsMonic.isComponentEquivalence_coreMap_sectionsWith {p : X ⟶ B} {F : X ⟶ Y}
    [Quasicategory Y] (hF : IsMonic F) (hp : IsIsofibration p) (hq : IsIsofibration q)
    (h : F ≫ q = p) {P : (K ⟶ X) → Prop} (hPQ : ∀ s, s ≫ p = b → (P s ↔ Q (s ≫ F)))
    (hQ : ∀ s t, AreNaturallyEquivalentOver q s t → s ≫ q = b → t ≫ q = b → (Q s ↔ Q t))
    {Ψ : (sectionsWith p b P : SSet.{u}) ⟶ sectionsWith q b Q}
    (hΨ : Ψ ≫ (sectionsWith q b Q).ι = (sectionsWith p b P).ι ≫ (ihom K).map F) :
    Supplements.IsComponentEquivalence (coreMap Ψ) := by
  have := hp.1
  have := hF.isStableUnderComposition_valueArrows
  obtain ⟨F', hF', hE⟩ := hF.exists_isEquivalence
  let E := edgeSubcomplex Y (edgesIn (valueArrows F))
  let r := E.ι ≫ q
  have hr : IsIsofibration r := hq.comp_edgeSubcomplex_ι
  have hF'r : F' ≫ r = p := by rw [← Category.assoc, hF', h]
  have := hp.2.2.1
  have := hr.2.2.1
  have := hq.2.2.1
  have hσ : sections p b ≤ (sections r b).preimage ((ihom K).map F') := by
    rw [← hF'r]
    exact (congrArg (fun g => fibre g (homVertexEquiv K B b)) ((ihom K).map_comp F' r)).le
  let σ : (sections p b : SSet.{u}) ⟶ sections r b :=
    Subcomplex.lift ((sections p b).ι ≫ (ihom K).map F') (by rintro d _ ⟨x, rfl⟩; exact hσ _ x.2)
  have hσE : IsEquivalence σ := by
    have hB := hp.2.1
    refine isEquivalence_fibre_of_square (hp.ihom_map K) (hr.ihom_map K) (hE.ihom_map K)
      (isEquivalence_of_isIso (𝟙 ((ihom K).obj B))) ?_ rfl (Subcomplex.lift_ι _ _)
    rw [← Functor.map_comp, hF'r, Category.comp_id]
  have hP := isPathComponentInclusion_coreMap_homOfLE (b := b) (Q := P) hp fun s t hst hs ht => by
    have h' := hst.comp_of_comm F (𝟙 B) (h.trans (Category.comp_id p).symm)
    exact (hPQ s hs).trans ((hQ _ _ h' (by rw [Category.assoc, h, hs])
      (by rw [Category.assoc, h, ht])).trans (hPQ t ht).symm)
  have hQ' := isPathComponentInclusion_coreMap_homOfLE (b := b) (Q := fun t => Q (t ≫ E.ι)) hr
    fun s t hst hs ht => hQ _ _ (hst.comp_of_comm E.ι (𝟙 B) (Category.comp_id r).symm)
      ((Category.assoc _ _ _).trans hs) ((Category.assoc _ _ _).trans ht)
  have hΨ₁ : sectionsWith p b P ≤
      (sectionsWith r b fun t => Q (t ≫ E.ι)).preimage ((ihom K).map F') := fun d x hx => by
    refine ⟨hσ _ hx.1, fun v => ?_⟩
    obtain ⟨h₁, h₂⟩ := sectionsWith_vertex
      ((sectionsWith p b P : SSet.{u}).map v.op ⟨x, hx⟩ : (sectionsWith p b P : SSet.{u}) _⦋0⦌)
    refine (iff_of_eq (congrArg Q ?_)).1 ((hPQ _ h₁).1 h₂)
    rw [← hF', ← Category.assoc, ← homVertexEquiv_symm_ihom_map]
    exact congrArg (fun t => (homVertexEquiv K (E : SSet.{u})).symm t ≫ E.ι)
      (NatTrans.naturality_apply ((ihom K).map F') v.op x)
  let Ψ₁ : (sectionsWith p b P : SSet.{u}) ⟶ sectionsWith r b fun t => Q (t ≫ E.ι) :=
    Subcomplex.lift ((sectionsWith p b P).ι ≫ (ihom K).map F')
      (by rintro d _ ⟨x, rfl⟩; exact hΨ₁ _ x.2)
  let j : (sectionsWith r b fun t => Q (t ≫ E.ι) : SSet.{u}) ⟶ sectionsWith q b Q :=
    Subcomplex.lift ((sectionsWith r b fun t => Q (t ≫ E.ι)).ι ≫ (ihom K).map E.ι)
      (by rintro d _ ⟨x, rfl⟩; exact (sectionsWith_comp E.ι q b Q).le _ x.2)
  have hΨj : Ψ = Ψ₁ ≫ j := by
    rw [← cancel_mono (sectionsWith q b Q).ι, hΨ, ← hF', Functor.map_comp]
    rfl
  have hj := isPathComponentInclusion_coreMap_sectionsWith (W := valueArrows F) (b := b) (Q := Q)
    (j := j) hq (Subcomplex.lift_ι _ _)
  have hσw := Supplements.isComponentEquivalence_iff_toMetComponents.2
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_coreMap_of_isEquivalence hσE)).toMetComponents
  have key {A C : SSet.{u}} {i : A ⟶ C} (hi : CobordismLurie.IsPathComponentInclusion i) :
      Supplements.IsComponentEquivalence i :=
    ⟨_, 𝟙 _, i, Category.id_comp i, HigherCat.isWeakEquivalence_id _, hi⟩
  rw [hΨj, coreMap_comp]
  exact (key hj).comp_iff.2 ((key hQ').comp_iff.1 (hσw.comp_iff.2 (key hP)))

end Sections

end InfinityCat
