import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalent
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.Proofs.MonicSections
import Canon.Lemmas.InfinityCat.Proofs.MonicTransformation
import Canon.Lemmas.Supplements.PresentableMorita.Spans
import Canon.Lemmas.Links2.InfinityCat.FullSuboperad

/-!
# Algebras in a full suboperad along a monic functor

Let a functor of infinity-operads be monic on a full suboperad.  Then on the spaces of algebras it
is an equivalence onto path components, for every union of components of algebras with values in the
suboperad.

## Main results

* `InfinityCat.IsInfinityOperad.isIsofibration`
* `Supplements.IsComponentEquivalence.comp_of_range`
* `InfinityCat.IsMonic.isComponentEquivalence_comp_coreMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat CobordismLurie

namespace Supplements

/-- Let `g` be an equivalence onto path components that `i` meets.  If `i` and its composite with
`u` are equivalences onto path components, so is the composite of `g` with `u`. -/
theorem IsComponentEquivalence.comp_of_range {N Y Z W : SSet.{u}} {g : N ⟶ Z} {i : Y ⟶ Z}
    {u : Z ⟶ W} (hg : IsComponentEquivalence g) (hi : IsComponentEquivalence i)
    (hu : IsComponentEquivalence (i ≫ u))
    (h : ∀ x : N _⦋0⦌, SSet.π₀.mk (g.app _ x) ∈ Set.range (SSet.mapπ₀ i)) :
    IsComponentEquivalence (g ≫ u) := by
  obtain ⟨V, w, j, rfl, hw, hj⟩ := hi
  obtain ⟨V₂, w₂, j₂, e, hw₂, hj₂⟩ := hu
  have hjm := isPathComponentInclusion_iff.1 hj
  have hjm₂ := isPathComponentInclusion_iff.1 hj₂
  have hmem (c : SSet.π₀ Y) (z : Z _⦋0⦌) (hc : SSet.mapπ₀ (w ≫ j) c = SSet.π₀.mk z) :
      ∃ v, j.app _ v = z := by
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    exact (hjm.mem_range_of_π₀_mk_eq ((SSet.mapπ₀_mk _ _).symm.trans hc)).1 ⟨w.app _ y, rfl⟩
  obtain ⟨g', rfl⟩ := hjm.exists_lift g fun x => by
    obtain ⟨c, hc⟩ := h x
    exact hmem c _ hc
  obtain ⟨v, hv⟩ := hjm₂.exists_lift (j ≫ u) fun z => by
    obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk z)
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    refine (hjm₂.mem_range_of_π₀_mk_eq (a := j₂.app _ (w₂.app _ y)) ?_).1 ⟨w₂.app _ y, rfl⟩
    have h₁ : j₂.app _ (w₂.app _ y) = (j ≫ u).app _ (w.app _ y) :=
      congrArg (fun t => t.app (op ⦋0⦌) y) (e.trans (Category.assoc _ _ _))
    rw [h₁, ← SSet.mapπ₀_mk (j ≫ u), ← SSet.mapπ₀_mk w, hc, SSet.mapπ₀_mk]
  have hwv : w ≫ v = w₂ := hjm₂.eq_of_comp (by rw [Category.assoc, hv, e, Category.assoc])
  have hju : IsComponentEquivalence (j ≫ u) := ⟨V₂, v, j₂, hv, hw.of_comp_left (hwv ▸ hw₂), hj₂⟩
  rw [Category.assoc]
  exact hju.comp_iff.2 ((IsComponentEquivalence.comp_iff
    ⟨_, 𝟙 _, j, Category.id_comp j, isWeakEquivalence_id _, hj⟩).1 hg)

end Supplements

namespace InfinityCat

open Supplements (IsComponentEquivalence)
open Published2 (fullSuboperad)

/-- An infinity-operad is an isofibration. -/
theorem IsInfinityOperad.isIsofibration {O : SSet.{u}} {p : O ⟶ NFin.{u}}
    (hp : IsInfinityOperad p) : IsIsofibration p := by
  have := hp.1
  have hq : InnerFibration p := innerFibration_of_quasicategory_nerve (D := FinPtd) p
  refine ⟨hp.1, inferInstance, hq, fun x y g ⟨I⟩ => ?_⟩
  have : IsIso (ComposableArrows.hom g.edge) := nerve.isIso_hom_of_invStruct I
  obtain ⟨e, he₁, he₂, he₃⟩ := hp.2.1 x g.edge (FinPtd.IsInert.of_isIso _) g.src_eq
  let d : Edge x (O.δ 0 e) := Edge.mk e he₁ rfl
  obtain ⟨J⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base hq d he₃ (he₂.symm ▸ ⟨I.ofEq rfl⟩)
  exact ⟨_, d, ⟨J.ofEq rfl⟩, he₂⟩

/-- Maps that are naturally equivalent over a base are naturally equivalent. -/
theorem AreNaturallyEquivalentOver.toAreNaturallyEquivalent {K X S : SSet.{u}} {p : X ⟶ S}
    {s t : K ⟶ X} (h : AreNaturallyEquivalentOver p s t) : AreNaturallyEquivalent s t := by
  obtain ⟨-, H, h₀, h₁, -, hH⟩ := h
  refine ⟨H, h₀, h₁, fun k => ?_⟩
  obtain ⟨e, he, hi⟩ := hH k
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map (fibre p _).ι) he (hi.map _)

variable {O P : SSet.{u}} {p : O ⟶ NFin.{u}} {q : P ⟶ NFin.{u}} {F : O ⟶ P}
  {K : SSet.{u}} {b : K ⟶ NFin.{u}}

/-- **Algebras along a monic functor.**  Let `F` be monic on the full suboperad that `D` spans, and
consider the sections that take a set of edges to coCartesian ones.  Every union of components of
such sections with values in the suboperad is, by `F`, one for the target of `F`. -/
theorem IsMonic.isComponentEquivalence_comp_coreMap (hFq : F ≫ q = p) {D : Set (Color p)}
    (hF : IsMonic ((fullSuboperad p D).ι ≫ F)) (hp : IsInfinityOperad p) (hq : IsInfinityOperad q)
    (hFc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e)) {E : Set (K _⦋1⦌)}
    {Ψ : (sectionsWith p b (fun s => ∀ e ∈ E, IsCoCartesianEdge p (s.app _ e)) : SSet.{u}) ⟶
      sectionsWith q b (fun s => ∀ e ∈ E, IsCoCartesianEdge q (s.app _ e))}
    (hΨ : Ψ ≫ (sectionsWith q b _).ι = (sectionsWith p b _).ι ≫ (ihom K).map F)
    {N : SSet.{u}} {g : N ⟶ (core (sectionsWith p b
      (fun s => ∀ e ∈ E, IsCoCartesianEdge p (s.app _ e)) : SSet.{u}) : SSet.{u})}
    (hg : IsComponentEquivalence g) (hD : ∀ (x : N _⦋0⦌) (k : K _⦋0⦌),
      ((homVertexEquiv K O).symm (g.app _ x).1.1).app _ k ∈ (fullSuboperad p D).obj (op ⦋0⦌)) :
    IsComponentEquivalence (g ≫ coreMap Ψ) := by
  subst hFq
  have := hp.1
  have := hq.1
  let S := fullSuboperad (F ≫ q) D
  let r := S.ι ≫ F ≫ q
  have hr : IsIsofibration r := (Published2.isInfinityOperad_fullSuboperad hp D).isIsofibration
  have hrq : InnerFibration q := innerFibration_of_quasicategory_nerve (D := FinPtd) q
  have hrp : InnerFibration (F ≫ q) := innerFibration_of_quasicategory_nerve (D := FinPtd) _
  have := hr.1
  have := hr.2.2.1
  let A (s : K ⟶ O) : Prop := ∀ e ∈ E, IsCoCartesianEdge (F ≫ q) (s.app _ e)
  let B (s : K ⟶ P) : Prop := ∀ e ∈ E, IsCoCartesianEdge q (s.app _ e)
  have hA (s t : K ⟶ O) (h : AreNaturallyEquivalent s t) (hs : A s) : A t :=
    fun e he => h.isCoCartesianEdge_app hrp (hs e he)
  have hB (s t : K ⟶ P) (h : AreNaturallyEquivalent s t) (hs : B s) : B t :=
    fun e he => h.isCoCartesianEdge_app hrq (hs e he)
  let Y := sectionsWith r b fun s => A (s ≫ S.ι)
  let Y' := sectionsWith r b fun s => B (s ≫ S.ι ≫ F)
  have hY : Y ≤ Y' := fun d x hx => ⟨hx.1, fun v e he => hFc _ (hx.2 v e he)⟩
  let i : (Y : SSet.{u}) ⟶ sectionsWith (F ≫ q) b A := Subcomplex.lift (Y.ι ≫ (ihom K).map S.ι)
    (by rintro d _ ⟨x, rfl⟩; exact (sectionsWith_comp S.ι (F ≫ q) b A).le _ x.2)
  let i' : (Y' : SSet.{u}) ⟶ sectionsWith q b B :=
    Subcomplex.lift (Y'.ι ≫ (ihom K).map (S.ι ≫ F))
      (by rintro d _ ⟨x, rfl⟩; exact (sectionsWith_comp (S.ι ≫ F) q b B).le _ x.2)
  have hS : IsMonic S.ι :=
    { isComponentEquivalence := fun x y => isComponentEquivalence_of_isHomotopyEquivalence
        (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι _) x y)
      exists_edge := fun {x y} e _ => ⟨Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e
        ((vertex_mem_fullSubcomplex_iff _).1 x.2) ((vertex_mem_fullSubcomplex_iff _).1 y.2)⟩
          (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), rfl⟩ }
  have hi : IsComponentEquivalence (coreMap i) :=
    hS.isComponentEquivalence_coreMap_sectionsWith (P := fun s => A (s ≫ S.ι)) (Q := A) hr
      hp.isIsofibration rfl (fun _ _ => Iff.rfl) (fun s t h _ _ =>
        ⟨hA s t h.toAreNaturallyEquivalent, hA t s h.toAreNaturallyEquivalent.symm⟩)
      (Subcomplex.lift_ι _ _)
  have hi' : IsComponentEquivalence (coreMap i') :=
    hF.isComponentEquivalence_coreMap_sectionsWith (P := fun s => B (s ≫ S.ι ≫ F)) (Q := B) hr
      hq.isIsofibration (Category.assoc _ _ _) (fun _ _ => Iff.rfl) (fun s t h _ _ =>
        ⟨hB s t h.toAreNaturallyEquivalent, hB t s h.toAreNaturallyEquivalent.symm⟩)
      (Subcomplex.lift_ι _ _)
  have key {X Z : SSet.{u}} {j : X ⟶ Z} (hj : IsPathComponentInclusion j) :
      IsComponentEquivalence j := ⟨_, 𝟙 _, j, Category.id_comp j, isWeakEquivalence_id _, hj⟩
  have hj : IsComponentEquivalence (coreMap (Subcomplex.homOfLE hY)) := by
    refine (IsComponentEquivalence.comp_iff (key (isPathComponentInclusion_coreMap_homOfLE (b := b)
      (Q := fun s => B (s ≫ S.ι ≫ F)) hr fun s t h _ _ =>
        ⟨hB _ _ (h.toAreNaturallyEquivalent.comp_right _),
          hB _ _ (h.toAreNaturallyEquivalent.symm.comp_right _)⟩))).1 ?_
    rw [← coreMap_comp]
    exact key (isPathComponentInclusion_coreMap_homOfLE (b := b) (Q := fun s => A (s ≫ S.ι)) hr
      fun s t h _ _ => ⟨hA _ _ (h.toAreNaturallyEquivalent.comp_right _),
        hA _ _ (h.toAreNaturallyEquivalent.symm.comp_right _)⟩)
  refine hg.comp_of_range hi ?_ fun x => ?_
  · have e : i ≫ Ψ = Subcomplex.homOfLE hY ≫ i' := by
      have h₀ : i ≫ (sectionsWith (F ≫ q) b A).ι = Y.ι ≫ (ihom K).map S.ι := Subcomplex.lift_ι _ _
      have h₀' : i' ≫ (sectionsWith q b B).ι = Y'.ι ≫ (ihom K).map (S.ι ≫ F) :=
        Subcomplex.lift_ι _ _
      refine (cancel_mono (sectionsWith q b B).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (i ≫ ·) hΨ).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (ihom K).map F) h₀).trans ((Category.assoc _ _ _).trans ?_)))))
      exact (congrArg (Y.ι ≫ ·) ((ihom K).map_comp S.ι F).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (Subcomplex.homOfLE hY ≫ ·) h₀')).symm
    rw [← coreMap_comp, e, coreMap_comp]
    exact hi'.comp_iff.2 hj
  · let s := (homVertexEquiv K O).symm (g.app _ x).1.1
    have hs := sectionsWith_vertex (g.app _ x).1
    let t : K ⟶ (S : SSet.{u}) := Subcomplex.lift s
      (range_le_fullSubcomplex _ fun k => (vertex_mem_fullSubcomplex_iff _).1 (hD x k))
    have ht : t ≫ S.ι = s := Subcomplex.lift_ι _ _
    let y : (Y : SSet.{u}) _⦋0⦌ := ⟨homVertexEquiv K S t, (vertex_mem_fibre_iff _ _ _).2 (by
      refine (homVertexEquiv K _).symm.injective ?_
      rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F ≫ q) ht).trans hs.1)),
      (vertex_mem_fullSubcomplex_iff _).2 (by
        change A ((homVertexEquiv K S).symm (homVertexEquiv K S t) ≫ S.ι)
        rw [Equiv.symm_apply_apply, ht]
        exact hs.2)⟩
    have hy : y ∈ (core (Y : SSet.{u})).obj (op ⦋0⦌) := fun e => by
      obtain rfl : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
      exact isInvertibleEdge_of_edge_eq (f := Edge.id _) rfl (isInvertibleEdge_id _)
    refine ⟨SSet.π₀.mk ⟨y, hy⟩, (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
      (Subtype.ext (Subtype.ext ((homVertexEquiv K O).symm.injective ?_))))⟩
    refine (homVertexEquiv_symm_ihom_map S.ι (homVertexEquiv K S t)).trans ?_
    rw [Equiv.symm_apply_apply, ht]

end InfinityCat
