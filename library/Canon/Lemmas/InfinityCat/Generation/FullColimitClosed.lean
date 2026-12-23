import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.SSet.CompactIso
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Full subcategories closed under small colimits

A full subcategory of a quasicategory spanned by a set of objects that is closed under small
colimits has small colimits, computed in the whole; its inclusion preserves them; it has small
mapping spaces if the whole has, and an object compact in the whole is compact in it.

See more: Lurie, *Higher topos theory*, Remark 1.2.2.5 and Section 5.3.4.

## Main results

* `InfinityCat.IsClosedUnderSmallColimits`: the closure condition.
* `InfinityCat.IsClosedUnderSmallColimits.exists_isColimitCocone`
* `InfinityCat.IsClosedUnderSmallColimits.preservesSmallColimits_ι`
* `InfinityCat.IsClosedUnderSmallColimits.isCardinalCompact`
* `InfinityCat.exists_small_homSpace_fullSubcomplex`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite Limits SSet

namespace SSet

variable {X Y E F : SSet.{u}} {i : X ⟶ Y}

/-- A full inclusion that reaches every vertex is an isomorphism. -/
theorem IsFullInclusion.isIso_of_surjective (hi : IsFullInclusion i)
    (h : Function.Surjective (i.app (op ⦋0⦌))) : IsIso i := by
  have := hi.mono
  obtain ⟨g, hg⟩ := hi.exists_lift (𝟙 Y) fun t => h t
  exact ⟨g, by rw [← cancel_mono i, Category.assoc, hg, Category.comp_id, Category.id_comp], hg⟩

/-- The identity is a full inclusion. -/
theorem isFullInclusion_id (X : SSet.{u}) : IsFullInclusion (𝟙 X) :=
  ⟨inferInstance, fun f _ => ⟨f, Category.comp_id f⟩⟩

/-- A full inclusion gives isomorphisms of comma objects of maps that factor through it. -/
theorem IsFullInclusion.isIso_commaMap (hi : IsFullInclusion i) (p : E ⟶ X) (q : F ⟶ X) :
    IsIso (commaMap i p q) := by
  have := hi.mono
  have : Mono (eHomWhiskerLeft SSet Δ[0] i) :=
    inferInstanceAs (Mono ((CategoryTheory.ihom Δ[0]).map i))
  have := IsFullInclusion.mono_tensorHom (eHomWhiskerLeft SSet Δ[0] i)
    (eHomWhiskerLeft SSet Δ[0] i)
  have hfull : IsFullInclusion (commaMap i p q) := by
    unfold commaMap
    exact IsFullInclusion.pullbackMap
      (i₃ := eHomWhiskerLeft SSet Δ[0] i ⊗ₘ eHomWhiskerLeft SSet Δ[0] i)
      (hi.ihom Δ[1]) (isFullInclusion_id _) _ _
  refine hfull.isIso_of_surjective fun t => ?_
  let z := (comma.toArrow (p ≫ i) (q ≫ i)).app _ t
  have hc := congrArg (fun φ : comma (p ≫ i) (q ≫ i) ⟶ sHom Δ[0] Y ⊗ sHom Δ[0] Y => φ.app _ t)
    pullback.condition
  have hz : ∃ w, ((CategoryTheory.ihom Δ[1]).map i).app _ w = z := by
    refine hi.exists_ihom_app_eq z fun j => ?_
    obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective j
    let ef := (comma.toProd (p ≫ i) (q ≫ i)).app _ t
    fin_cases j
    · exact ⟨p.app _ ef.1, ((congrArg (fun v => ((ihom.ev Δ[0]).app Y).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0, v.1)) hc).trans (ev_toEHomStdSimplexZero _)).symm⟩
    · exact ⟨q.app _ ef.2, ((congrArg (fun v => ((ihom.ev Δ[0]).app Y).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0, v.2)) hc).trans (ev_toEHomStdSimplexZero _)).symm⟩
  obtain ⟨g, hg⟩ : ∃ g, g ≫ commaMap i p q = yonedaEquiv.symm t := by
    unfold commaMap
    exact IsFullInclusion.exists_pullbackMap_lift
      (i₃ := eHomWhiskerLeft SSet Δ[0] i ⊗ₘ eHomWhiskerLeft SSet Δ[0] i)
      (hi.ihom Δ[1]) (isFullInclusion_id _) _ _
      (yonedaEquiv.symm t)
      (fun o => by
        obtain rfl : o = yonedaEquiv (𝟙 Δ[0]) :=
          SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨w, hw⟩ := hz
        exact ⟨w, hw.trans (congrArg ((comma.toArrow (p ≫ i) (q ≫ i)).app _)
          (yonedaEquiv_symm_app_id t)).symm⟩)
      (fun o => ⟨_, rfl⟩)
  exact ⟨yonedaEquiv g, (yonedaEquiv_comp g _).symm.trans
    ((congrArg yonedaEquiv hg).trans (yonedaEquiv.apply_symm_apply t))⟩

/-- Base changes of the projection of a comma object are weak equivalences before a full inclusion
if they are after it. -/
theorem IsFullInclusion.isWeakEquivalence_fst_comma (hi : IsFullInclusion i) {G : SSet.{u}}
    {p : E ⟶ X} {q : F ⟶ X} {p' : E ⟶ Y} {q' : F ⟶ Y} (hp : p ≫ i = p') (hq : q ≫ i = q')
    (s : G ⟶ E ⊗ F) (h : IsWeakEquivalence (pullback.fst (comma.toProd p' q') s)) :
    IsWeakEquivalence (pullback.fst (comma.toProd p q) s) := by
  subst hp hq
  have := hi.isIso_commaMap p q
  let j := asIso (commaMap i p q)
  let m := pullback.map (comma.toProd p q) s (comma.toProd (p ≫ i) (q ≫ i)) s j.hom (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (commaMap_toProd i p q).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsIso m := pullback.map_isIso ..
  have hm : (asIso m).hom ≫ pullback.fst _ _ ≫ j.symm.hom =
      pullback.fst (comma.toProd p q) s := by
    rw [← Category.assoc, asIso_hom, pullback.lift_fst, Category.assoc, Iso.symm_hom,
      Iso.hom_inv_id, Category.comp_id]
  exact hm ▸ h.of_iso_comp_iso (asIso m) j.symm

/-- A full inclusion gives isomorphisms of mapping spaces. -/
theorem IsFullInclusion.isIso_homSpaceCongrHom (hi : IsFullInclusion i) (a b : X _⦋0⦌) :
    IsIso (homSpaceCongrHom i a b) := by
  have := hi.mono
  have := IsFullInclusion.mono_tensorHom i i
  have hfull : IsFullInclusion (homSpaceCongrHom i a b) := by
    unfold homSpaceCongrHom
    exact IsFullInclusion.pullbackMap (i₃ := i ⊗ₘ i) (hi.ihom Δ[1]) (isFullInclusion_id _) _ _
  refine hfull.isIso_of_surjective fun t => ?_
  obtain ⟨g, hg⟩ := hi.exists_lift (homSpaceCylinder (yonedaEquiv.symm t)) fun x => by
    obtain ⟨v, o⟩ := x
    obtain ⟨v, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective v
    fin_cases v
    · exact ⟨a, ((congrArg (fun e => (homSpaceCylinder (yonedaEquiv.symm t)).app (op ⦋0⦌) (e, o))
        (const_app_vertex (SSet.stdSimplex.obj₀Equiv.symm 0) o)).symm.trans
          ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Y => φ.app _ o)
            (lift_const_zero_homSpaceCylinder (yonedaEquiv.symm t))).trans
              (const_app_vertex _ o))).symm⟩
    · exact ⟨b, ((congrArg (fun e => (homSpaceCylinder (yonedaEquiv.symm t)).app (op ⦋0⦌) (e, o))
        (const_app_vertex (SSet.stdSimplex.obj₀Equiv.symm 1) o)).symm.trans
          ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Y => φ.app _ o)
            (lift_const_one_homSpaceCylinder (yonedaEquiv.symm t))).trans
              (const_app_vertex _ o))).symm⟩
  obtain ⟨m, hm⟩ := exists_homSpaceCylinder_eq (x := a) (y := b) g
    (by rw [← cancel_mono i, Category.assoc, hg, lift_const_zero_homSpaceCylinder, const_comp])
    (by rw [← cancel_mono i, Category.assoc, hg, lift_const_one_homSpaceCylinder, const_comp])
  have hmt : m ≫ homSpaceCongrHom i a b = yonedaEquiv.symm t := by
    refine homSpaceCylinder_injective ?_
    refine Eq.trans ?_ hg
    rw [← hm]
    exact (congrArg uncurry ((Category.assoc _ _ _).trans
      ((congrArg (m ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm))).trans
        (uncurry_natural_right _ _)
  exact ⟨yonedaEquiv m, by rw [← yonedaEquiv_comp, hmt, Equiv.apply_symm_apply]⟩

end SSet

namespace InfinityCat

variable {C : SSet.{u}} {P : Set (C _⦋0⦌)}

/-- A set of objects is closed under small colimits when the vertex of every colimit cocone on a
small diagram in it belongs to it. -/
def IsClosedUnderSmallColimits (C : SSet.{u}) (P : Set (C _⦋0⦌)) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C) (c : (coconeSpace p) _⦋0⦌),
    (∀ k : K _⦋0⦌, p.app _ k ∈ P) → SSet.IsColimitCocone c → coconeApex c ∈ P

/-- If a diagram in a full subcategory has a colimit in the whole whose vertex lies in the
subcategory, the inclusion carries all its colimit cocones to colimit cocones. -/
theorem mapsToColimit_fullSubcomplex_ι [C.Quasicategory] {K : SSet.{u}}
    {p : K ⟶ (fullSubcomplex C P : SSet.{u})} {d : (coconeSpace (p ≫ (fullSubcomplex C P).ι)) _⦋0⦌}
    (hd : SSet.IsColimitCocone d) (hdP : coconeApex d ∈ P)
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) :
    MapsToColimit (fullSubcomplex C P).ι c := by
  let i := (fullSubcomplex C P).ι
  have := quasicategory_fullSubcomplex P
  obtain ⟨c₀, hcd, -, hc₀⟩ := (isFullInclusion_infinityCat_fullSubcomplex P).exists_isColimitCocone
    p hd (x := ⟨coconeApex d, (vertex_mem_fullSubcomplex_iff _).2 hdP⟩) rfl
  subst hcd
  have h := isColimitCocone_of_sset hc
  have h₀ := isColimitCocone_of_sset hc₀
  have hd' := isColimitCocone_of_sset hd
  rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap] at hd'
  refine (mapsToColimit_iff _ c).2 (IsColimitCocone.sset ?_)
  rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap]
  have hp : ι₀ ≫ coconeCylinder c = ι₀ ≫ coconeCylinder c₀ :=
    (ι₀_coconeCylinder c).trans (ι₀_coconeCylinder c₀).symm
  obtain ⟨ha, ⟨e⟩⟩ := h₀.exists_edge_coconeVertexOf hp (ι₁_coconeCylinder c)
  have he : IsInvertibleEdge (e.map (altSlice.forget (ι₀ ≫ coconeCylinder c₀))) :=
    (h₀.iff_isInvertibleEdge ha hp (ι₁_coconeCylinder c) e).1 h
  have ha' := ι₁_comp_comp_eq_const i ha
  have hb' := ι₁_comp_comp_eq_const i (ι₁_coconeCylinder c)
  have hp' : ι₀ ≫ coconeCylinder c ≫ i = ι₀ ≫ coconeCylinder c₀ ≫ i := by
    rw [← Category.assoc, hp, Category.assoc]
  let e' : Edge (altSlice.coconeVertex (coconeCylinder c₀ ≫ i) _ ha')
      (altSlice.coconeVertexOf (coconeCylinder c ≫ i) _ hp' hb') :=
    Edge.mk (e.map (altSlice.postcomp i (Category.assoc ι₀ (coconeCylinder c₀) i))).edge
      (((e.map _).src_eq).trans (altSlice.postcomp_app_coconeVertex i _ _ ha ha'))
      (((e.map _).tgt_eq).trans (Subtype.ext (Prod.ext (Category.assoc _ _ _) (const_comp _ i))))
  refine (hd'.iff_isInvertibleEdge ha' hp' hb' e').2
    (isInvertibleEdge_of_edge_eq ?_ (he.map i))
  exact (yonedaEquiv_comp e.edge.1.2 i).symm

namespace IsClosedUnderSmallColimits

/-- A small diagram in the full subcategory has a colimit there, and it is a colimit in the
whole. -/
theorem exists_isColimitCocone (hP : IsClosedUnderSmallColimits.{w} C P)
    (hC : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C),
      ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ (fullSubcomplex C P : SSet.{u})) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c ∧
      SSet.IsColimitCocone ((coconeSpaceMap (fullSubcomplex C P).ι p).app _ c) := by
  obtain ⟨d, hd⟩ := hC K hK (p ≫ (fullSubcomplex C P).ι)
  have hx : coconeApex d ∈ P := hP K hK _ d (fun k => by
    have h := (p.app _ k).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h) hd
  obtain ⟨c, h, -, hc⟩ := (isFullInclusion_infinityCat_fullSubcomplex P).exists_isColimitCocone p
    hd (x := ⟨coconeApex d, fun v => by
      rwa [Subsingleton.elim v (𝟙 _), op_id, Functor.map_id_apply]⟩) rfl
  exact ⟨c, hc, h.symm ▸ hd⟩

/-- The inclusion preserves small colimits. -/
theorem preservesSmallColimits_ι [C.Quasicategory] (hP : IsClosedUnderSmallColimits.{w} C P)
    (hC : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C),
      ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c) :
    PreservesSmallColimits.{w} (fullSubcomplex C P).ι := by
  intro K hK p c hc
  obtain ⟨d, hd⟩ := hC K hK (p ≫ (fullSubcomplex C P).ι)
  exact mapsToColimit_fullSubcomplex_ι hd (hP K hK _ d (fun k =>
    (vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2) hd) hc

/-- An object compact in the whole is compact in the full subcategory. -/
theorem isCardinalCompact [C.Quasicategory] (hP : IsClosedUnderSmallColimits.{w} C P)
    (hC : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C),
      ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    {κ : Cardinal.{w}} (x : (fullSubcomplex C P : SSet.{u}) _⦋0⦌)
    (hx : SSet.IsCardinalCompact.{w} κ x.1) : SSet.IsCardinalCompact.{w} κ x := by
  intro K hK p c hfil hc
  let i := (fullSubcomplex C P).ι
  have h := hx K hK (p ≫ i) ((coconeSpaceMap i p).app _ c) hfil
    ((mapsToColimit_iff i c).1 (hP.preservesSmallColimits_ι hC K hK p c hc))
  exact (isFullInclusion_infinityCat_fullSubcomplex P).isWeakEquivalence_fst_comma
    (const_comp x i) (coconeHomotopy_coconeSpaceMap i c).symm _ h

end IsClosedUnderSmallColimits

/-- The mapping spaces of a full subcategory are those of the whole. -/
theorem exists_small_homSpace_fullSubcomplex
    (hC : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (a b : (fullSubcomplex C P : SSet.{u}) _⦋0⦌) :
    ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace (fullSubcomplex C P : SSet.{u}) a b), SSet.IsWeakEquivalence f := by
  obtain ⟨Y, hY, f, hf⟩ := hC a.1 b.1
  let j := @asIso _ _ _ _ _
    ((isFullInclusion_infinityCat_fullSubcomplex P).isIso_homSpaceCongrHom a b)
  exact ⟨Y, hY, 𝟙 Y ≫ f ≫ j.inv, hf.of_iso_comp_iso (Iso.refl Y) j.symm⟩

end InfinityCat
