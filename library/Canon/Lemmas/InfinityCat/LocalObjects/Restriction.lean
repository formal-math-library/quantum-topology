import Canon.InfinityFoundations.LocalObject
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Colimit-preserving functors out of a reflective part

Let `L : C ⟶ D` and `i : D ⟶ C` be maps of quasicategories, `η` a transformation from the
identity of `C` to `L ≫ i` whose components `L` inverts, and let `i ≫ L` be naturally equivalent
to the identity.  If `C` has small colimits and `L` preserves them, then restriction along `L`
identifies the functors out of `D` that preserve small colimits with those out of `C` that also
invert the components of `η`, or any set of edges that says the same (compare Lurie, *Higher
topos theory*, Proposition 5.5.4.20).

## Main results

* `InfinityCat.preservesSmallColimits_comp_of_reflection`: restriction along `i`.
* `InfinityCat.exists_isEquivalence_restriction_of_reflection`: the equivalence.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

variable {C D E : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory E]
  {L : C ⟶ D} {i : D ⟶ C} {η : C ⊗ Δ[1] ⟶ C}

omit [Quasicategory C] in
/-- A map sends the comparison with a colimit cocone to an invertible edge exactly when it sends
the other cocone to a colimit cocone. -/
theorem isColimitCocone_comp_iff_isInvertibleEdge {K : SSet.{u}} {h c : K ⊗ Δ[1] ⟶ C}
    {a b : C _⦋0⦌} (ha : ι₁ ≫ h = SSet.const a) (hc : ι₀ ≫ c = ι₀ ≫ h)
    (hb : ι₁ ≫ c = SSet.const b)
    (e : Edge (altSlice.coconeVertex h a ha) (altSlice.coconeVertexOf c b hc hb)) {X : SSet.{u}}
    [Quasicategory X] (F : C ⟶ X) (hF : IsColimitCocone (h ≫ F) (F.app _ a)) :
    IsColimitCocone (c ≫ F) (F.app _ b) ↔
      IsInvertibleEdge ((e.map (altSlice.forget (ι₀ ≫ h))).map F) := by
  have ha' := ι₁_comp_comp_eq_const F ha
  have hb' := ι₁_comp_comp_eq_const F hb
  have hp : ι₀ ≫ c ≫ F = ι₀ ≫ h ≫ F := by rw [← Category.assoc, hc, Category.assoc]
  let e' : Edge (altSlice.coconeVertex (h ≫ F) _ ha')
      (altSlice.coconeVertexOf (c ≫ F) _ hp hb') :=
    Edge.mk (e.map (altSlice.postcomp F (Category.assoc ι₀ h F))).edge
      (((e.map _).src_eq).trans (altSlice.postcomp_app_coconeVertex F _ _ ha ha'))
      (((e.map _).tgt_eq).trans (Subtype.ext (Prod.ext (Category.assoc _ _ _) (const_comp _ F))))
  rw [hF.iff_isInvertibleEdge ha' hp hb' e']
  exact ⟨isInvertibleEdge_of_edge_eq (yonedaEquiv_comp e.edge.1.2 F),
    isInvertibleEdge_of_edge_eq (yonedaEquiv_comp e.edge.1.2 F).symm⟩

omit [Quasicategory D] in
/-- A map that inverts the components of `η` inverts an edge as soon as `L` does. -/
theorem isInvertibleEdge_app_of_reflection (h₀ : ι₀ ≫ η = 𝟙 C) (h₁ : ι₁ ≫ η = L ≫ i) (F : C ⟶ E)
    (hF : ∀ x, E.IsInvertibleEdge (F.app _ (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η))))
    {x y : C _⦋0⦌} (m : Edge x y) (hm : D.IsInvertibleEdge (L.app _ m.edge)) :
    E.IsInvertibleEdge (F.app _ m.edge) := by
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let E' : SSet.QCat.{u} := ⟨E, inferInstance⟩
  let f : C' ⟶ E' := ObjectProperty.homMk F
  let g : C' ⟶ E' := ObjectProperty.homMk (L ≫ i ≫ F)
  have g₀ : ι₀ ≫ η ≫ F = f.hom := by rw [← Category.assoc, h₀, Category.id_comp]; rfl
  have g₁ : ι₁ ≫ η ≫ F = g.hom := by rw [← Category.assoc, h₁, Category.assoc]; rfl
  have sq := HoCat.component_natural (C := C') (D := E') (f := f) (g := g) (η ≫ F) g₀ g₁ m
  have hi : ∀ k, IsIso (HoCat.component (f := f) (g := g) (η ≫ F) g₀ g₁ k) := fun k =>
    (isInvertibleEdge_iff_isIso_homMk _).1 (hF k)
  have hm' : IsIso (HomotopyCategory.homMk (m.map g.hom).toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk _).1
      (isInvertibleEdge_app (i ≫ F) hm)
  change E.IsInvertibleEdge (m.map f.hom).edge
  rw [isInvertibleEdge_iff_isIso_homMk]
  have := hi x
  have := hi y
  exact IsIso.of_isIso_fac_right sq

/-- **Restriction along the inclusion.**  A functor out of `C` that preserves small colimits and
inverts the components of `η` preserves small colimits after composition with `i`. -/
theorem preservesSmallColimits_comp_of_reflection (h₀ : ι₀ ≫ η = 𝟙 C) (h₁ : ι₁ ≫ η = L ≫ i)
    (hiL : AreNaturallyEquivalent (i ≫ L) (𝟙 D)) (hC : HasSmallColimits.{w} C)
    (hL : PreservesSmallColimits.{w} L) (F : C ⟶ E) (hF : PreservesSmallColimits.{w} F)
    (hη : ∀ x, E.IsInvertibleEdge (F.app _ (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η)))) :
    PreservesSmallColimits.{w} (i ≫ F) := by
  refine (preservesSmallColimits_iff _).2 fun K hK h d hh => ?_
  obtain ⟨k, y, hk₀, hk⟩ := hasColimitsOfShape_of_isCocomplete hC hK (ι₀ ≫ h ≫ i)
  obtain ⟨hd₁, -⟩ := id hh
  have hc₁ : ι₁ ≫ h ≫ i = SSet.const (i.app _ d) := ι₁_comp_comp_eq_const i hd₁
  obtain ⟨hy, ⟨e⟩⟩ := hk.exists_edge_coconeVertexOf (c := h ≫ i) hk₀.symm hc₁
  have hLh : IsColimitCocone ((h ≫ i) ≫ L) (L.app _ (i.app _ d)) := by
    have := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hiL hd₁).2
      (by simpa using hh)
    simpa using this
  have hLm := (isColimitCocone_comp_iff_isInvertibleEdge hy hk₀.symm hc₁ e L
    ((preservesSmallColimits_iff L).1 hL K hK k y hk)).1 hLh
  have hFm : E.IsInvertibleEdge (F.app _ (e.map (altSlice.forget (ι₀ ≫ k))).edge) :=
    isInvertibleEdge_app_of_reflection h₀ h₁ F hη _
      (let ⟨I⟩ := hLm.nonempty_invStruct; ⟨I.ofEq rfl⟩)
  have := (isColimitCocone_comp_iff_isInvertibleEdge hy hk₀.symm hc₁ e F
    ((preservesSmallColimits_iff F).1 hF K hK k y hk)).2
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (isInvertibleEdge_mk' hFm))
  simpa using this

/-- **Restriction along a reflection.**  Composition with `L` is an equivalence from the functors
out of `D` that preserve small colimits to those out of `C` that also invert `W`. -/
theorem exists_isEquivalence_restriction_of_reflection (h₀ : ι₀ ≫ η = 𝟙 C)
    (h₁ : ι₁ ≫ η = L ≫ i) (hiL : AreNaturallyEquivalent (i ≫ L) (𝟙 D))
    (hC : HasSmallColimits.{w} C) (hL : PreservesSmallColimits.{w} L) (W : Set (C _⦋1⦌))
    (hLW : ∀ e ∈ W, D.IsInvertibleEdge (L.app _ e))
    (hW : ∀ F : C ⟶ E, PreservesSmallColimits.{w} F → (∀ e ∈ W, E.IsInvertibleEdge (F.app _ e)) →
      ∀ x, E.IsInvertibleEdge (F.app _ (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η)))) :
    ∃ h : Subcomplex.range ((cocontinuousFunctors.{w} D E).ι ≫ (pre L).app E) ≤
        cocontinuousInvertingFunctors.{w} W E,
      IsEquivalence (Subcomplex.lift _ h) := by
  let PC : Set (((ihom C).obj E) _⦋0⦌) := {G | PreservesSmallColimits.{w} (homOfVertex G)}
  let PW : Set (((ihom C).obj E) _⦋0⦌) := invertingFunctors W E
  let PD : Set (((ihom D).obj E) _⦋0⦌) := {G | PreservesSmallColimits.{w} (homOfVertex G)}
  have hU : cocontinuousInvertingFunctors.{w} W E = fullSubcomplex _ (PC ∩ PW) := by
    ext n σ
    exact ⟨fun h v => ⟨h.1 v, h.2 v⟩, fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩⟩
  have hinvW : ∀ G : ((ihom C).obj E) _⦋0⦌, G ∈ PW ↔
      ∀ e ∈ W, E.IsInvertibleEdge ((homOfVertex G).app _ e) := fun G =>
    ⟨fun h e he => (let ⟨I⟩ := (h e he).nonempty_invStruct; ⟨I.ofEq rfl⟩),
      fun h e he => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
        (isInvertibleEdge_mk' (h e he))⟩
  have hηF : ∀ G ∈ PC ∩ PW, ∀ x, E.IsInvertibleEdge
      ((homOfVertex G).app _ (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η))) := fun G hG =>
    hW _ hG.1 ((hinvW G).1 hG.2)
  -- restriction along `L`
  let FD := cocontinuousFunctors.{w} D E
  have hP : Subcomplex.range (FD.ι ≫ (pre L).app E) ≤ cocontinuousInvertingFunctors.{w} W E := by
    rw [hU]
    refine range_le_fullSubcomplex _ fun G => ?_
    have hG : PreservesSmallColimits.{w} (homOfVertex (FD.ι.app _ G)) :=
      (vertex_mem_fullSubcomplex_iff (P := PD) _).1 G.2
    change ((pre L).app E).app _ (FD.ι.app _ G) ∈ PC ∩ PW
    refine ⟨?_, (hinvW _).2 ?_⟩
    · change PreservesSmallColimits.{w} _
      rw [homOfVertex_pre_app_vertex]
      exact (preservesSmallColimits_iff _).2 fun K hK h x hh => by
        simpa using (preservesSmallColimits_iff _).1 hG K hK _ _
          ((preservesSmallColimits_iff L).1 hL K hK h x hh)
    · intro e he
      rw [homOfVertex_pre_app_vertex]
      exact isInvertibleEdge_app (homOfVertex (FD.ι.app _ G)) (hLW e he)
  refine ⟨hP, ?_⟩
  -- restriction along `i`
  let FW := cocontinuousInvertingFunctors.{w} W E
  have hFW : ∀ G : (FW : SSet.{u}) _⦋0⦌, FW.ι.app _ G ∈ PC ∩ PW := fun G => by
    have := G.2
    exact (vertex_mem_fullSubcomplex_iff (P := PC ∩ PW) _).1 (hU ▸ this :
      G.1 ∈ (fullSubcomplex _ (PC ∩ PW)).obj _)
  have hQ : Subcomplex.range (FW.ι ≫ (pre i).app E) ≤ FD := by
    refine range_le_fullSubcomplex _ fun G => ?_
    change PreservesSmallColimits.{w} (homOfVertex (((pre i).app E).app _ (FW.ι.app _ G)))
    rw [homOfVertex_pre_app_vertex]
    exact preservesSmallColimits_comp_of_reflection h₀ h₁ hiL hC hL _ (hFW G).1
      (hηF _ (hFW G))
  let P := Subcomplex.lift _ hP
  let Q := Subcomplex.lift _ hQ
  have : Quasicategory (FD : SSet.{u}) := quasicategory_fullSubcomplex PD
  have : Quasicategory (FW : SSet.{u}) := by
    rw [show FW = _ from hU]
    exact quasicategory_fullSubcomplex _
  have hPQ : NatEquiv (FD.ι ≫ 𝟙 _) (FD.ι ≫ (pre L).app E ≫ (pre i).app E) := by
    rw [Category.comp_id, ← swapVariables_swapVariables FD.ι]
    rw [← swapVariables_swapVariables
      (swapVariables (swapVariables FD.ι) ≫ (pre L).app E ≫ (pre i).app E)]
    refine natEquiv_swapVariables ?_
    rw [← Category.assoc, swapVariables_comp_pre, swapVariables_comp_pre,
      swapVariables_swapVariables, ← Category.assoc]
    have := natEquiv_comp_right (natEquiv_of_areNaturallyEquivalent hiL) (swapVariables FD.ι)
    rw [Category.id_comp] at this
    exact natEquiv_symm this
  have hQP : NatEquiv FW.ι (FW.ι ≫ (pre i).app E ≫ (pre L).app E) := by
    rw [← swapVariables_swapVariables (FW.ι ≫ (pre i).app E ≫ (pre L).app E),
      ← Category.assoc, swapVariables_comp_pre, swapVariables_comp_pre, ← Category.assoc]
    nth_rewrite 1 [← swapVariables_swapVariables FW.ι]
    refine natEquiv_swapVariables (natEquiv_of_areNaturallyEquivalent
      ⟨η ≫ swapVariables FW.ι, ?_, ?_, fun x => ?_⟩)
    · rw [← Category.assoc, h₀, Category.id_comp]
    · rw [← Category.assoc, h₁]
    · refine isInvertibleEdge_mk' ?_
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      refine CobordismGeneral.Localisation.isInvertibleEdge_of_components (E := E)
        (K := (FW : SSet.{u})) _ fun G => ?_
      refine Eq.subst (motive := fun z => E.IsInvertibleEdge z) ?_ (hηF _ (hFW G) x)
      rw [homOfVertex, uncurry_eq, lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, comp_const]
      change _ = ((β_ (FW : SSet.{u}) C).hom ≫ uncurry FW.ι).app (op ⦋1⦌)
        ((FW : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op G, C.map (𝟙 _) _)
      rw [Functor.map_id_apply]
      rfl
  refine ⟨inferInstance, inferInstance, Q,
    areNaturallyEquivalent_of_comp_ι (P := PD) (areNaturallyEquivalent_of_natEquiv ?_), ?_⟩
  · change NatEquiv (𝟙 _ ≫ FD.ι) ((P ≫ Q) ≫ FD.ι)
    rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      Category.assoc]
    rwa [Category.comp_id] at hPQ
  · have key : AreNaturallyEquivalent (((Q ≫ P) ≫ (Subcomplex.homOfLE hU.le)))
        (Subcomplex.homOfLE hU.le) := by
      refine areNaturallyEquivalent_of_comp_ι (areNaturallyEquivalent_of_natEquiv ?_)
      simp only [Category.assoc, Subcomplex.homOfLE_ι, Q, P, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc]
      exact natEquiv_symm hQP
    have := areNaturallyEquivalent_of_natEquiv (natEquiv_comp_right
      (natEquiv_of_areNaturallyEquivalent key) (Subcomplex.homOfLE hU.ge))
    rw [Category.assoc, Subcomplex.homOfLE_comp, Subcomplex.homOfLE_refl] at this
    simpa using this

end InfinityCat
