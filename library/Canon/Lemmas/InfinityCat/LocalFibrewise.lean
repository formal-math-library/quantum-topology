import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Comparing left fibrations that are local along a map

A map of left fibrations over `B` which is a weak homotopy equivalence on the fibres over the
vertices met by `T ⟶ B` gives a weak homotopy equivalence of the spaces of maps from `T` over
`B`.  If both fibrations are local along a map `T ⟶ T'` over `B`, the same holds for maps from
`T'`; if moreover the inclusion of a vertex `t'` of `T'` is left anodyne, the map is a weak
homotopy equivalence on the fibre over the image of `t'`.  With `T ⟶ T'` the inclusion of a
diagram in a cone over it, this compares two functors that send the cone to a limit.

## Main results

* `SSet.isEquivalence_iff_isWeakEquivalence`, for maps of Kan complexes.
* `InfinityCat.mapOver.isWeakEquivalence_postcomp_of_fibrewise`.
* `SSet.IsLocalAlong.isWeakEquivalence_fibre`.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace SSet

variable {X Y : SSet.{u}}

/-- Between Kan complexes the equivalences of infinity-categories are the weak homotopy
equivalences. -/
theorem isEquivalence_iff_isWeakEquivalence [KanComplex X] [KanComplex Y] (f : X ⟶ Y) :
    InfinityCat.IsEquivalence f ↔ HigherCat.IsWeakEquivalence f := by
  constructor
  · rintro ⟨-, -, g, ⟨H, h₀, h₁, -⟩, H', h₀', h₁', -⟩
    exact HigherCat.isWeakEquivalence_of_homotopyInverse f g
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk H h₀ h₁)).symm
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk H' h₀' h₁'))
  · intro hf
    obtain ⟨g, hfg, hgf⟩ := hf.exists_homotopyInverse
    obtain ⟨H⟩ := HigherCat.nonempty_homotopy_of_mk_eq hfg.symm
    obtain ⟨H'⟩ := HigherCat.nonempty_homotopy_of_mk_eq hgf
    exact ⟨inferInstance, inferInstance, g,
      ⟨H.h, H.h₀, H.h₁, fun _ ↦ InfinityCat.isInvertibleEdge_of_kanComplex _⟩,
      H'.h, H'.h₀, H'.h₁, fun _ ↦ InfinityCat.isInvertibleEdge_of_kanComplex _⟩

end SSet

namespace InfinityCat.mapOver

variable {S S' T X X' : SSet.{u}} {q : X ⟶ T} {q' : X' ⟶ T}

/-- A map over the base commutes with restriction along a map of sources. -/
theorem postcomp_precomp (j : S ⟶ S') {p : S ⟶ T} {p' : S' ⟶ T} (hj : j ≫ p' = p)
    (f : X ⟶ X') (hf : f ≫ q' = q) :
    postcomp p' f hf ≫ precomp j hj q' = precomp j hj q ≫ postcomp p f hf :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext
    (Category.assoc _ _ _).symm

/-- A map of left fibrations that is a weak homotopy equivalence on the fibres over the vertices
met by `p` gives a weak homotopy equivalence of the spaces of maps from `p`. -/
theorem isWeakEquivalence_postcomp_of_fibrewise (p : S ⟶ T) (hq : leftFibrations q)
    (hq' : leftFibrations q') (f : X ⟶ X') (hf : f ≫ q' = q)
    (h : ∀ s : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map q (SSet.const (X := Δ[0]) (p.app _ s)) q' (SSet.const (p.app _ s)) f (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    HigherCat.IsWeakEquivalence (postcomp p f hf) := by
  have sq := IsPullback.of_hasPullback q p
  have sq' := IsPullback.of_hasPullback q' p
  let fS : pullback q p ⟶ pullback q' p :=
    pullback.map q p q' p f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hf.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hfS : fS ≫ pullback.snd q' p = pullback.snd q p := by
    simp only [fS, pullback.map, pullback.lift_snd, Category.comp_id]
  have hS : leftFibrations (pullback.snd q p) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hq
  have hS' : leftFibrations (pullback.snd q' p) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq' hq'
  have hfib : ∀ s : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map (pullback.snd q p) (SSet.const (X := Δ[0]) s) (pullback.snd q' p)
        (SSet.const s) fS (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hfS.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
    intro s
    have hc : SSet.const (X := Δ[0]) s ≫ p = SSet.const (p.app _ s) := SSet.const_comp _ _
    let e : pullback (pullback.snd q p) (SSet.const (X := Δ[0]) s) ≅
        pullback q (SSet.const (X := Δ[0]) (p.app _ s)) :=
      pullbackLeftPullbackSndIso q p _ ≪≫ pullback.congrHom rfl hc
    let e' : pullback (pullback.snd q' p) (SSet.const (X := Δ[0]) s) ≅
        pullback q' (SSet.const (X := Δ[0]) (p.app _ s)) :=
      pullbackLeftPullbackSndIso q' p _ ≪≫ pullback.congrHom rfl hc
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso e'.hom) ?_
    convert (HigherCat.isWeakEquivalence_of_isIso e.hom).comp (h s) using 1
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [e, e', fS, Iso.trans_hom, pullback.congrHom_hom, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
      pullbackLeftPullbackSndIso_hom_fst, pullbackLeftPullbackSndIso_hom_fst_assoc]
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    leftFibrations.exists_inverse_over hS hS' fS hfS hfib
  have key := isWeakEquivalence_postcomp (𝟙 S) fS hfS g hg Φ hΦ₀ hΦ₁ hΦ Ψ hΨ₀ hΨ₁ hΨ
  have hnat : postcomp (𝟙 S) fS hfS ≫ (mapOverIsoOfIsPullback sq' (𝟙 S)).hom =
      (mapOverIsoOfIsPullback sq (𝟙 S)).hom ≫ postcomp (𝟙 S ≫ p) f hf := by
    apply mapOver.hom_ext
    simp only [mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_curry_ev, whiskerLeft_postcomp_ev]
    rw [reassoc_of% (whiskerLeft_postcomp_ev (𝟙 S) fS hfS)]
    rw [← Category.assoc (S ◁ _), whiskerLeft_curry_ev, Category.assoc]
    simp only [fS, pullback.map, pullback.lift_fst]
  have h' : HigherCat.IsWeakEquivalence (postcomp (𝟙 S ≫ p) f hf) :=
    HigherCat.IsWeakEquivalence.of_comp_left
      (HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sq (𝟙 S)).hom)
      (hnat ▸ key.comp (HigherCat.isWeakEquivalence_of_isIso _))
  rwa [Category.id_comp] at h'

end InfinityCat.mapOver

namespace SSet

open InfinityCat

variable {B : SSet.{u}} {T T' W W' : Over B}

/-- A map of left fibrations local along `j : T ⟶ T'` that is a weak homotopy equivalence on the
fibres over the vertices met by `T` gives a weak homotopy equivalence of the spaces of maps from
`T'`. -/
theorem IsLocalAlong.isWeakEquivalence_postcomp {j : T ⟶ T'} (hW : leftFibrations W.hom)
    (hW' : leftFibrations W'.hom) (hl : IsLocalAlong j W) (hl' : IsLocalAlong j W') (f : W ⟶ W')
    (h : ∀ t : T.left _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map W.hom (SSet.const (X := Δ[0]) (T.hom.app _ t)) W'.hom
        (SSet.const (T.hom.app _ t)) f.left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    HigherCat.IsWeakEquivalence (mapOver.postcomp T'.hom f.left (Over.w f)) := by
  have := leftFibrations.kanComplex_mapOver hW T.hom
  have := leftFibrations.kanComplex_mapOver hW T'.hom
  have := leftFibrations.kanComplex_mapOver hW' T.hom
  have := leftFibrations.kanComplex_mapOver hW' T'.hom
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hl hl'
  refine HigherCat.IsWeakEquivalence.of_comp_right hl' ?_
  rw [mapOver.postcomp_precomp]
  exact hl.comp (mapOver.isWeakEquivalence_postcomp_of_fibrewise T.hom hW hW' f.left (Over.w f) h)

/-- A map of left fibrations local along `j : T ⟶ T'` that is a weak homotopy equivalence on the
fibres over the vertices met by `T` is one on the fibre over the image of a vertex of `T'` whose
inclusion is left anodyne. -/
theorem IsLocalAlong.isWeakEquivalence_fibre {j : T ⟶ T'} (hW : leftFibrations W.hom)
    (hW' : leftFibrations W'.hom) (hl : IsLocalAlong j W) (hl' : IsLocalAlong j W') (f : W ⟶ W')
    (h : ∀ t : T.left _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map W.hom (SSet.const (X := Δ[0]) (T.hom.app _ t)) W'.hom
        (SSet.const (T.hom.app _ t)) f.left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (t' : T'.left _⦋0⦌) (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ T'.left)) :
    HigherCat.IsWeakEquivalence
      (pullback.map W.hom (SSet.const (X := Δ[0]) (T'.hom.app _ t')) W'.hom
        (SSet.const (T'.hom.app _ t')) f.left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let P : Over B := Over.mk (SSet.const (X := Δ[0]) (T'.hom.app _ t'))
  let i : P ⟶ T' := Over.homMk (SSet.const t') (SSet.const_comp _ _)
  have := leftFibrations.kanComplex_mapOver hW P.hom
  have := leftFibrations.kanComplex_mapOver hW T'.hom
  have := leftFibrations.kanComplex_mapOver hW' P.hom
  have := leftFibrations.kanComplex_mapOver hW' T'.hom
  have hi := isLocalAlong_of_leftAnodyne i ht' hW
  have hi' := isLocalAlong_of_leftAnodyne i ht' hW'
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hi hi'
  have key : HigherCat.IsWeakEquivalence (mapOver.postcomp P.hom f.left (Over.w f)) := by
    refine HigherCat.IsWeakEquivalence.of_comp_left hi ?_
    rw [← mapOver.postcomp_precomp]
    exact (IsLocalAlong.isWeakEquivalence_postcomp hW hW' hl hl' f h).comp hi'
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso W.hom (T'.hom.app _ t')).hom) ?_
  rw [← mapOver.pointIso_hom_naturality (T'.hom.app _ t') f.left (Over.w f)]
  exact key.comp (HigherCat.isWeakEquivalence_of_isIso _)

end SSet
