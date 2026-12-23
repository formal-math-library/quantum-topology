import Canon.Lemmas.DerivedGeometry.AffineMorphism.DiagonalSurjective
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineIntersections

/-!
# Closed diagonals over a base

A map of animated algebras is a closed immersion of affines if it is surjective on components.  If
`W` lies over an affine `Z`, then its diagonal over `Z` is a closed immersion exactly when the one
over the ground ring is, as `Z` is separated.  So a map has closed diagonal exactly when its base
changes to affines have closed absolute diagonal.

## Main results

* `FurtherNotions.isAffineMorphismWith_surjections_of_comp`: cancellation.
* `FurtherNotions.isAffineMorphismWith_diagonal_of_isPullback`: base change.
* `FurtherNotions.isAffineMorphismWith_surjections_diagonal_comp`: composites.
* `FurtherNotions.isAffineMorphismWith_diagonal_iff_forall`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat
open InfinityCat.NerveEdge DerivedGeometry.animatedAlgebras

noncomputable section

namespace FurtherNotions

open DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- The maps of animated algebras that are surjective on components. -/
abbrev surjections : Set ((animatedAlgebras k) _⦋1⦌) :=
  {e | Function.Surjective (piZeroMap e)}

theorem edge_mem_surjections_iff {x y : (animatedAlgebras k) _⦋0⦌} (e : Edge x y) :
    e.edge ∈ surjections k ↔ Function.Surjective (hom (e.map (piZero k))).hom :=
  ⟨nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
    (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ Function.Surjective f.hom) (e.map (piZero k)),
    surjective_of_hom (e.map (piZero k))⟩

/-- Surjections of animated algebras compose. -/
theorem edge_mem_surjections_comp {x y z : (animatedAlgebras k) _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z} (s : Edge.CompStruct a b c) (ha : a.edge ∈ surjections k)
    (hb : b.edge ∈ surjections k) : c.edge ∈ surjections k := by
  rw [edge_mem_surjections_iff] at *
  rw [← hom_comp (s.map (piZero k))]
  exact hb.comp ha

/-- The second factor of a surjection is one. -/
theorem edge_mem_surjections_of_comp {x y z : (animatedAlgebras k) _⦋0⦌} {a : Edge x y}
    {b : Edge y z} {c : Edge x z} (s : Edge.CompStruct a b c) (hc : c.edge ∈ surjections k) :
    b.edge ∈ surjections k := by
  rw [edge_mem_surjections_iff] at *
  rw [← hom_comp (s.map (piZero k))] at hc
  exact Function.Surjective.of_comp hc

theorem surjections_comp (t : (animatedAlgebras k) _⦋2⦌)
    (h₂ : (animatedAlgebras k).δ 2 t ∈ surjections k)
    (h₀ : (animatedAlgebras k).δ 0 t ∈ surjections k) :
    (animatedAlgebras k).δ 1 t ∈ surjections k := by
  let a := (animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 2 t)
  let b := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 2 t)
  let c := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 0 t)
  exact edge_mem_surjections_comp
    (a := (Edge.mk ((animatedAlgebras k).δ 2 t) rfl rfl : Edge a b))
    (b := (Edge.mk ((animatedAlgebras k).δ 0 t)
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm rfl : Edge b c))
    (c := (Edge.mk ((animatedAlgebras k).δ 1 t)
      (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm : Edge a c))
    (Edge.CompStruct.mk t rfl rfl rfl) h₂ h₀

/-- Equivalences of animated algebras are surjections. -/
theorem edge_mem_surjections_of_isInvertibleEdge {x y : (animatedAlgebras k) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge e) : e.edge ∈ surjections k := by
  have : IsIso (hom (e.map (piZero k))) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (he.map (piZero k))
  exact (edge_mem_surjections_iff e).2 (ConcreteCategory.bijective_of_isIso _).2

variable {X Y Z : SSet.{u + 1}} {f : X ⟶ Y} {g : Y ⟶ Z} {q : Y ⟶ animatedAlgebras k}
  {p : Z ⟶ animatedAlgebras k}

/-- **Cancellation**: a map whose composite with an affine map is a closed immersion is one. -/
theorem isAffineMorphismWith_surjections_of_comp (hp : leftFibrations p) (hgp : g ≫ p = q)
    (hq : leftFibrations q) (hfq : leftFibrations (f ≫ q)) (hg : IsAffineMorphism g)
    (hfg : IsAffineMorphismWith p (surjections k) (f ≫ g)) :
    IsAffineMorphismWith q (surjections k) f := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations hfq
  refine isAffineMorphismWith_of_forall surjections_comp edge_mem_surjections_of_isInvertibleEdge hq
    hfq fun y ↦ ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex (g.app _ y)
  let τ := altSlice.forget (SSet.const (g.app _ y) : Δ[0] ⟶ Z)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  obtain ⟨c, e, hc, he⟩ := hfg.exists_edge_pullback surjections_comp
    edge_mem_surjections_of_isInvertibleEdge hp hτ hs
  obtain ⟨ρ, hρ⟩ := hg.exists_isStronglyInitial_pullback hτ hs
  let r := pullback.snd τ g
  have hr : leftFibrations r :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) τ g hτ
  have := quasicategory_of_leftFibrations hr
  let h := pullback.fst r f
  let i := pullbackLeftPullbackSndIso τ g f
  have hc' := (isStronglyInitial_app_iff_of_isIso i.inv c).2 hc
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_simplex_of_isPullback (IsPullback.of_hasPullback τ g) s y hsy
  obtain ⟨s', hs', hsr⟩ := exists_slice_vertex r₀
  let τ' := altSlice.forget (SSet.const r₀ : Δ[0] ⟶ pullback τ g)
  have hτ' : leftFibrations τ' := altSlice.leftFibrations_forget _
  have hrq : leftFibrations (r ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hr hq
  have hhq : leftFibrations (h ≫ r ≫ q) := by
    rw [pullback.condition_assoc]
    exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) r f hr) hfq
  have hh : IsAffineMorphism h := isAffineMorphism_of_isStronglyInitial hasPushouts_animatedAlgebras
    h hrq hhq ⟨_, hc'⟩ ⟨ρ, hρ⟩
  obtain ⟨v, hv⟩ := hh.exists_isStronglyInitial_pullback hτ' hs'
  obtain ⟨l₁⟩ := hρ.nonempty_edge (τ'.app _ s')
  obtain ⟨l₂⟩ := hρ.nonempty_edge (h.app _ (i.inv.app _ c))
  obtain ⟨m₁⟩ := hs'.nonempty_edge ((pullback.fst τ' h).app _ v)
  obtain ⟨m₂⟩ := hc'.nonempty_edge ((pullback.snd τ' h).app _ v)
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  have hvq : leftFibrations (pullback.fst τ' h ≫ τ' ≫ r ≫ q) := by
    rw [pullback.condition_assoc]
    exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) τ' h hτ') hhq
  have key := adj.isPushout_of_isPullback (IsPullback.of_hasPullback τ' h) (r ≫ q) hτ' hrq hhq
    hvq hv hs' hc' hρ l₁ l₂ m₁ m₂
  have hl₂ : Function.Surjective (hom ((l₂.map (r ≫ q)).map (piZero k))).hom := by
    refine (edge_mem_surjections_iff (l₂.map (r ≫ q))).1 ?_
    obtain ⟨a⟩ := hs.nonempty_edge ((pullback.fst τ g).app _ ρ)
    have hfst : (pullback.fst τ (f ≫ g)).app _ c =
        (pullback.fst τ g).app _ (h.app _ (i.inv.app _ c)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullbackLeftPullbackSndIso_inv_fst τ g f) _) c).symm
    obtain ⟨t⟩ := hs.nonempty_compStruct a (l₂.map (pullback.fst τ g)) (e.ofEq rfl hfst)
    have := edge_mem_surjections_of_comp ((t.map τ).map p) he
    rw [show r ≫ q = pullback.fst τ g ≫ τ ≫ p by rw [pullback.condition_assoc, hgp]]
    exact this
  have hm := surjective_inl_of_isPushout key hl₂
  let j := pullbackRightPullbackFstIso r f τ'
  refine ⟨_, τ' ≫ r, s', j.hom.app _ v, m₁.ofEq rfl ?_, ?_, hs', ?_,
    (isStronglyInitial_app_iff_of_isIso j.hom v).2 hv, ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullbackRightPullbackFstIso_hom_fst r f τ') _) v).symm
  · exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ' hr
  · exact (congrArg (r.app _) hsr).trans hr₀'
  · exact (edge_mem_surjections_iff (m₁.map (τ' ≫ r ≫ q))).2 hm

/-- The diagonal of `q` to the strict fibre product and to the pullback. -/
theorem isAffineMorphismWith_diagonal_iff {B : SSet.{u + 1}} {q : Y ⟶ B}
    {π : B ⟶ animatedAlgebras k} (hq : leftFibrations q) (hπ : leftFibrations π) :
    IsAffineMorphismWith ((fibreProduct q q).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ q ≫ π)
        (surjections k) (diagonal q) ↔
      IsAffineMorphismWith (pullback.fst q q ≫ q ≫ π) (surjections k) (pullback.diagonal q) := by
  have := animatedAlgebras.quasicategory k
  have hqπ := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hq hπ
  have := quasicategory_of_leftFibrations hqπ
  let e := (isPullback_fibreProduct q q).isoPullback
  have he : diagonal q ≫ e.hom = pullback.diagonal q := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.diagonal_fst]
      rfl
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.diagonal_snd]
      rfl
  have h₁ : leftFibrations (pullback.fst q q ≫ q ≫ π) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) q q hq) hqπ
  have h₂ : e.hom ≫ pullback.fst q q ≫ q ≫ π =
      (fibreProduct q q).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ q ≫ π := by
    rw [IsPullback.isoPullback_hom_fst_assoc]
    rfl
  have h₃ : leftFibrations
      ((fibreProduct q q).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ q ≫ π) := by
    rw [← h₂]
    exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.rlp_of_isIso _ e.hom) h₁
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine h.of_isPullback surjections_comp edge_mem_surjections_of_isInvertibleEdge h₃
      (l := e.inv) (l' := 𝟙 _) ?_ ?_ (MorphismProperty.rlp_of_isIso _ e.inv)
    · rw [← h₂, Iso.inv_hom_id_assoc]
    · exact IsPullback.of_horiz_isIso ⟨by rw [← he, Category.assoc, Iso.hom_inv_id]; simp⟩
  · refine h.of_isPullback surjections_comp edge_mem_surjections_of_isInvertibleEdge h₁
      (l := e.hom) (l' := 𝟙 _) h₂ ?_ (MorphismProperty.rlp_of_isIso _ e.hom)
    exact IsPullback.of_horiz_isIso ⟨by rw [he, Category.id_comp]⟩

/-- The absolute diagonal to the strict product and to the pullback. -/
theorem isAffineMorphismWith_absoluteDiagonal_iff (hq : leftFibrations q) :
    IsAffineMorphismWith ((fibreProduct q q).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ q)
        (surjections k) (diagonal q) ↔
      IsAffineMorphismWith (pullback.fst q q ≫ q) (surjections k) (pullback.diagonal q) := by
  simpa only [Category.comp_id] using
    isAffineMorphismWith_diagonal_iff (π := 𝟙 _) hq (MorphismProperty.rlp_of_isIso _ _)

/-- **Over an affine** the diagonal is a closed immersion exactly when the absolute one is. -/
theorem isAffineMorphismWith_diagonal_comp_iff (hg : leftFibrations g) (hp : leftFibrations p)
    {z : Z _⦋0⦌} (hz : IsStronglyInitial z) :
    IsAffineMorphismWith (pullback.fst g g ≫ g ≫ p) (surjections k) (pullback.diagonal g) ↔
      IsAffineMorphismWith (pullback.fst (g ≫ p) (g ≫ p) ≫ g ≫ p) (surjections k)
        (pullback.diagonal (g ≫ p)) := by
  have := animatedAlgebras.quasicategory k
  have hc : leftFibrations (g ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hg hp
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hc
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hg)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hc)
  have h₀ : leftFibrations (pullback.fst g g ≫ g ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) g g hg) hc
  let m := pullback.map g g (g ≫ p) (g ≫ p) (𝟙 Y) (𝟙 Y) p
    (Category.id_comp _).symm (Category.id_comp _).symm
  have hp' := (isAffineMorphismWith_absoluteDiagonal_iff hp).1 (isAffineMorphismWith_diagonal
    hasPushouts_animatedAlgebras ⟨_, isStronglyInitial_ofAlgebra⟩ hp hz)
  have hm : IsAffineMorphismWith (pullback.fst (g ≫ p) (g ≫ p) ≫ g ≫ p) (surjections k) m :=
    hp'.of_isPullback surjections_comp edge_mem_surjections_of_isInvertibleEdge
      (leftFibrations_diagonalObj hp)
      ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _))
      (pullback_map_diagonal_isPullback g g p)
      (MorphismProperty.pullbackMap (P := leftHornInclusions.{u + 1}.rlp) (f := g ≫ p)
        (g := g ≫ p) (f' := p) (g' := p) hg hg rfl rfl)
  have hd : pullback.diagonal (g ≫ p) = pullback.diagonal g ≫ m := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.diagonal_fst, Category.assoc]
      erw [pullback.lift_fst]
      rw [Category.comp_id, pullback.diagonal_fst]
    · rw [pullback.diagonal_snd, Category.assoc]
      erw [pullback.lift_snd]
      rw [Category.comp_id, pullback.diagonal_snd]
  have hmp : m ≫ pullback.fst (g ≫ p) (g ≫ p) ≫ g ≫ p = pullback.fst g g ≫ g ≫ p :=
    (pullback.lift_fst_assoc _ _ _ _).trans (by rw [Category.comp_id])
  rw [hd]
  refine ⟨fun h ↦ h.comp surjections_comp edge_mem_surjections_of_isInvertibleEdge
    (leftFibrations_diagonalObj hc) h₀ hmp hm, fun h ↦ ?_⟩
  refine isAffineMorphismWith_surjections_of_comp (leftFibrations_diagonalObj hc) hmp h₀ ?_
    (fun y ↦ (hm.exists_initial y).imp fun _ h ↦ h.1) h
  rwa [pullback.diagonal_fst_assoc]

/-- **Descent**: a map is a closed immersion if around each point some base change along a left
fibration is. -/
theorem isAffineMorphismWith_surjections_of_forall_lift (hq : leftFibrations q)
    (hfq : leftFibrations (f ≫ q))
    (h : ∀ y : Y _⦋0⦌, ∃ (W T : SSet.{u + 1}) (l' : W ⟶ X) (f' : W ⟶ T) (l : T ⟶ Y) (t : T _⦋0⦌),
      Quasicategory W ∧ IsPullback l' f' f l ∧ leftFibrations l ∧ l.app _ t = y ∧
        IsAffineMorphismWith (l ≫ q) (surjections k) f') :
    IsAffineMorphismWith q (surjections k) f := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hfq
  refine isAffineMorphismWith_of_forall surjections_comp edge_mem_surjections_of_isInvertibleEdge hq
    hfq fun y ↦ ?_
  obtain ⟨W, T, l', f', l, t, hW, sq, hl, rfl, hf'⟩ := h y
  have hlq : leftFibrations (l ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hl hq
  have := quasicategory_of_leftFibrations hlq
  obtain ⟨s, hs, hst⟩ := exists_slice_vertex t
  let τ := altSlice.forget (SSet.const t : Δ[0] ⟶ T)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  obtain ⟨v, e, hv, he⟩ := hf'.exists_edge_pullback surjections_comp
    edge_mem_surjections_of_isInvertibleEdge hlq hτ hs
  have sq' := ((IsPullback.of_hasPullback τ f').flip.paste_horiz sq).flip
  exact ⟨_, τ ≫ l, s, sq'.isoPullback.hom.app _ v, e.ofEq rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.isoPullback_hom_fst _) v).symm,
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ hl, hs, congrArg (l.app _) hst,
    (isStronglyInitial_app_iff_of_isIso sq'.isoPullback.hom v).2 hv, he⟩

section BaseChange

variable {X' Z' : SSet.{u + 1}} {ζ : X' ⟶ Y} {g' : X' ⟶ Z'} {l : Z' ⟶ Z}

/-- Pairs over a base change map to pairs by a left fibration. -/
theorem leftFibrations_mapPairs (h : IsPullback ζ g' g l) (hl : leftFibrations l) :
    leftFibrations (pullback.map g' g' g g ζ ζ l h.w.symm h.w.symm) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) (isPullback_fst_map h)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) h.flip hl)

theorem mapPairs_comp (h : IsPullback ζ g' g l) :
    pullback.map g' g' g g ζ ζ l h.w.symm h.w.symm ≫ pullback.fst g g ≫ g ≫ p =
      pullback.fst g' g' ≫ g' ≫ l ≫ p :=
  (pullback.lift_fst_assoc _ _ _ _).trans (by rw [Category.assoc, h.w_assoc])

/-- **Base changes** of maps with closed diagonal have closed diagonal. -/
theorem isAffineMorphismWith_diagonal_of_isPullback (hg : leftFibrations g) (hp : leftFibrations p)
    (h : IsPullback ζ g' g l) (hl : leftFibrations l)
    (hd : IsAffineMorphismWith (pullback.fst g g ≫ g ≫ p) (surjections k) (pullback.diagonal g)) :
    IsAffineMorphismWith (pullback.fst g' g' ≫ g' ≫ l ≫ p) (surjections k)
      (pullback.diagonal g') := by
  have := animatedAlgebras.quasicategory k
  have hgp : leftFibrations (g ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hg hp
  have := quasicategory_of_leftFibrations hgp
  have := quasicategory_of_leftFibrations
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) h.flip hl)
  exact hd.of_isPullback surjections_comp edge_mem_surjections_of_isInvertibleEdge
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) g g hg) hgp)
    (mapPairs_comp h) (isPullback_diagonal h) (leftFibrations_mapPairs h hl)

/-- **Composites** of maps with closed diagonal have closed diagonal. -/
theorem isAffineMorphismWith_surjections_diagonal_comp (hf : leftFibrations f)
    (hg : leftFibrations g) (hp : leftFibrations p)
    (h : IsAffineMorphismWith (pullback.fst f f ≫ f ≫ g ≫ p) (surjections k) (pullback.diagonal f))
    (h' : IsAffineMorphismWith (pullback.fst g g ≫ g ≫ p) (surjections k) (pullback.diagonal g)) :
    IsAffineMorphismWith (pullback.fst (f ≫ g) (f ≫ g) ≫ f ≫ g ≫ p) (surjections k)
      (pullback.diagonal (f ≫ g)) := by
  have := animatedAlgebras.quasicategory k
  have hgp : leftFibrations (g ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hg hp
  have hfg : leftFibrations (f ≫ g) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hf hg
  have hfgp : leftFibrations (f ≫ g ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hf hgp
  have hq : ∀ {A B : SSet.{u + 1}} {a : A ⟶ B} {b : A ⟶ animatedAlgebras k}, leftFibrations a →
      leftFibrations b → leftFibrations (pullback.fst a a ≫ b) := fun ha hb ↦
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ ha) hb
  have := quasicategory_of_leftFibrations hgp
  have := quasicategory_of_leftFibrations hfgp
  have := quasicategory_of_leftFibrations (hq hf hfgp)
  let m := pullback.map f f (f ≫ g) (f ≫ g) (𝟙 X) (𝟙 X) g
    (Category.id_comp _).symm (Category.id_comp _).symm
  have hm : IsAffineMorphismWith (pullback.fst (f ≫ g) (f ≫ g) ≫ f ≫ g ≫ p) (surjections k) m :=
    h'.of_isPullback surjections_comp edge_mem_surjections_of_isInvertibleEdge (hq hg hgp)
      ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _))
      (pullback_map_diagonal_isPullback f f g)
      (MorphismProperty.pullbackMap (P := leftHornInclusions.{u + 1}.rlp) (f := f ≫ g)
        (g := f ≫ g) (f' := g) (g' := g) hf hf rfl rfl)
  rw [show pullback.diagonal (f ≫ g) = pullback.diagonal f ≫ m by
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [m, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id]]
  exact IsAffineMorphismWith.comp surjections_comp edge_mem_surjections_of_isInvertibleEdge
    (hq hfg hfgp) (hq hf hfgp) ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _))
    (by simpa only [Category.id_comp] using h) hm

/-- Isomorphic prestacks have closed diagonal together. -/
theorem isAffineMorphismWith_diagonal_iff_of_iso (i : X ≅ Y) (hq : leftFibrations q) :
    IsAffineMorphismWith (pullback.fst (i.hom ≫ q) (i.hom ≫ q) ≫ i.hom ≫ q) (surjections k)
        (pullback.diagonal (i.hom ≫ q)) ↔
      IsAffineMorphismWith (pullback.fst q q ≫ q) (surjections k) (pullback.diagonal q) := by
  have hid : leftFibrations (𝟙 (animatedAlgebras k)) := MorphismProperty.rlp_of_isIso _ _
  have hiq : leftFibrations (i.hom ≫ q) := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp
    _ _ (MorphismProperty.rlp_of_isIso _ i.hom) hq
  constructor <;> intro h
  · simpa only [Category.comp_id] using isAffineMorphismWith_diagonal_of_isPullback (ζ := i.inv)
      (g' := q) (l := 𝟙 _) (p := 𝟙 _) hiq hid (IsPullback.of_horiz_isIso ⟨by simp⟩) hid
      (by simpa only [Category.comp_id] using h)
  · simpa only [Category.comp_id] using isAffineMorphismWith_diagonal_of_isPullback (ζ := i.hom)
      (g' := i.hom ≫ q) (l := 𝟙 _) (p := 𝟙 _) hq hid (IsPullback.of_horiz_isIso ⟨by simp⟩) hid
      (by simpa only [Category.comp_id] using h)

end BaseChange

/-- **Separation is local on the base**: the diagonal of `g` is a closed immersion if those of its
base changes to affines are. -/
theorem isAffineMorphismWith_diagonal_of_forall (hg : leftFibrations g) (hp : leftFibrations p)
    (h : ∀ z : Z _⦋0⦌, IsAffineMorphismWith (pullback.fst (pullback.fst (altSlice.forget
        (SSet.const z : Δ[0] ⟶ Z)) g) (pullback.fst (altSlice.forget _) g) ≫
          pullback.fst (altSlice.forget _) g ≫ altSlice.forget _ ≫ p) (surjections k)
        (pullback.diagonal (pullback.fst (altSlice.forget _) g))) :
    IsAffineMorphismWith (pullback.fst g g ≫ g ≫ p) (surjections k) (pullback.diagonal g) := by
  have := animatedAlgebras.quasicategory k
  have hgp : leftFibrations (g ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hg hp
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hgp
  refine isAffineMorphismWith_surjections_of_forall_lift
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) g g hg) hgp)
    (by rwa [pullback.diagonal_fst_assoc]) fun v ↦ ?_
  obtain ⟨s, -, hs⟩ := exists_slice_vertex (g.app _ ((pullback.fst g g).app _ v))
  let τ := altSlice.forget (SSet.const (g.app _ ((pullback.fst g g).app _ v)) : Δ[0] ⟶ Z)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have sq := (IsPullback.of_hasPullback τ g).flip
  obtain ⟨a, ha, ha'⟩ := exists_simplex_of_isPullback sq.flip s _ hs
  obtain ⟨b, hb, hb'⟩ := exists_simplex_of_isPullback sq.flip s _
    (hs.trans (app_fst_pullback g g v))
  obtain ⟨v', rfl, rfl⟩ := exists_simplex_of_isPullback (IsPullback.of_hasPullback _ _) a b
    (ha.trans hb.symm)
  have h₁ : pullback.map _ _ g g _ _ _ sq.w.symm sq.w.symm ≫ pullback.fst g g =
    pullback.fst _ _ ≫ pullback.snd τ g := pullback.lift_fst _ _ _
  have h₂ : pullback.map _ _ g g _ _ _ sq.w.symm sq.w.symm ≫ pullback.snd g g =
    pullback.snd _ _ ≫ pullback.snd τ g := pullback.lift_snd _ _ _
  refine ⟨_, _, _, _, _, v', quasicategory_of_leftFibrations (MorphismProperty.pullback_snd
    (P := leftHornInclusions.{u + 1}.rlp) τ g hτ), isPullback_diagonal sq,
    leftFibrations_mapPairs sq hτ, simplex_ext_of_isPullback (IsPullback.of_hasPullback g g)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) v').trans ha')
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) v').trans hb'), ?_⟩
  rw [mapPairs_comp sq]
  exact h _

/-- **The diagonal over the base and the absolute ones of the base changes to affines.** -/
theorem isAffineMorphismWith_diagonal_iff_forall (hg : leftFibrations g) (hp : leftFibrations p) :
    IsAffineMorphismWith ((fibreProduct g g).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ g ≫ p)
        (surjections k) (diagonal g) ↔
      ∀ (z : Z _⦋0⦌) (b : (pointFibreProduct g z : SSet.{u + 1}) ⟶ animatedAlgebras k),
        b = (pointFibreProduct g z).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ g ≫ p →
          IsAffineMorphismWith ((fibreProduct b b).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ b)
            (surjections k) (diagonal b) := by
  have hgp : leftFibrations (g ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hg hp
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  have key : ∀ z : Z _⦋0⦌, IsAffineMorphismWith (pullback.fst (pullback.fst (altSlice.forget
        (SSet.const z : Δ[0] ⟶ Z)) g) (pullback.fst (altSlice.forget _) g) ≫
          pullback.fst (altSlice.forget _) g ≫ altSlice.forget _ ≫ p) (surjections k)
        (pullback.diagonal (pullback.fst (altSlice.forget _) g)) ↔
      ∀ b : (pointFibreProduct g z : SSet.{u + 1}) ⟶ animatedAlgebras k,
        b = (pointFibreProduct g z).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ g ≫ p →
          IsAffineMorphismWith ((fibreProduct b b).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ b)
            (surjections k) (diagonal b) := by
    intro z
    let τ := altSlice.forget (SSet.const z : Δ[0] ⟶ Z)
    have hτp : leftFibrations (τ ≫ p) := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp
      _ _ (altSlice.leftFibrations_forget _) hp
    have hw : leftFibrations (pullback.fst τ g) :=
      MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) τ g hg
    have hwp : leftFibrations (pullback.fst τ g ≫ τ ≫ p) :=
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hw hτp
    obtain ⟨s, hs, -⟩ := exists_slice_vertex z
    have sq := (isPullback_fibreProduct g τ).flip
    have hb : sq.isoPullback.hom ≫ pullback.fst τ g ≫ τ ≫ p =
        (pointFibreProduct g z).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ g ≫ p := by
      rw [pullback.condition_assoc, sq.isoPullback_hom_snd_assoc, Category.assoc]
      rfl
    have hbl : leftFibrations (sq.isoPullback.hom ≫ pullback.fst τ g ≫ τ ≫ p) :=
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
        (MorphismProperty.rlp_of_isIso _ _) hwp
    rw [isAffineMorphismWith_diagonal_comp_iff hw hτp hs,
      ← isAffineMorphismWith_diagonal_iff_of_iso sq.isoPullback hwp,
      ← isAffineMorphismWith_absoluteDiagonal_iff hbl, ← hb]
    exact ⟨fun h b hb ↦ hb ▸ h, fun h ↦ h _ rfl⟩
  rw [isAffineMorphismWith_diagonal_iff hg hp]
  refine ⟨fun h z ↦ (key z).1 ?_, fun h ↦ isAffineMorphismWith_diagonal_of_forall hg hp
    fun z ↦ (key z).2 (h z)⟩
  exact isAffineMorphismWith_diagonal_of_isPullback hg hp (IsPullback.of_hasPullback _ g).flip
    (altSlice.leftFibrations_forget _) h

end FurtherNotions

end
