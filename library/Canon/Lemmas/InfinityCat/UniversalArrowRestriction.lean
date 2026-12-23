import Canon.InfinityCat.FilteredExtension
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Universal arrows along restrictions and compact objects

An arrow `e : x ⟶ G a` is universal exactly when the arrows out of `a` and the arrows from `x` to
values of `G` are the two images of one simplicial set by trivial fibrations over their targets.
So if `e` is universal, `x` is compact and `G` preserves filtered colimits, then `a` is compact.
When `G` is an equivalence on the mapping spaces out of `d`, a universal arrow out of `G d` to a
composite with `G` comes from one out of `d`, and `d` is compact as soon as `G d` is.

See more: Lurie, *Higher topos theory*, Propositions 5.2.4.2 and 5.5.7.2.

## Main results

* `InfinityCat.IsUniversalArrow.exists_isUniversalArrow_of_comp`: universal arrows to a composite.
* `InfinityCat.IsUniversalArrow.isCardinalCompact`: universal arrows out of compact objects.
* `InfinityCat.isCardinalCompact_of_isHomotopyEquivalence_mapSpaceMap`: compactness reflected by
  a functor that is an equivalence on the mapping spaces out of an object.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SSet

/-- If `A` and `M` are the images of one `P` by trivial fibrations over a base and the base
change of `M` along `ι : G ⟶ Q` is a weak equivalence, so is that of `A`. -/
theorem isWeakEquivalence_fst_of_trivialFibrations_span {S P A M G Q A' M' : SSet.{u}} {a : A ⟶ S}
    {m : M ⟶ S} {g : Q ⟶ S} {aA : A' ⟶ A} {a' : A' ⟶ Q} {mM : M' ⟶ M} {m' : M' ⟶ Q}
    (hA : IsPullback aA a' a g) (hM : IsPullback mM m' m g) (ι : G ⟶ Q) {pA : P ⟶ A} {pM : P ⟶ M}
    (hpA : trivialFibrations pA) (hpM : trivialFibrations pM) (h : pA ≫ a = pM ≫ m)
    (hw : IsWeakEquivalence (pullback.fst m' ι)) : IsWeakEquivalence (pullback.fst a' ι) := by
  let q := pullback.snd (pA ≫ a) g
  have key : ∀ {B B' : SSet.{u}} {b : B ⟶ S} {bB : B' ⟶ B} {b' : B' ⟶ Q}
      (hB : IsPullback bB b' b g) {pB : P ⟶ B}, trivialFibrations pB → pB ≫ b = pA ≫ a →
        (IsWeakEquivalence (pullback.fst q ι) ↔ IsWeakEquivalence (pullback.fst b' ι)) := by
    intro B B' b bB b' hB pB hpB hb
    let φ : pullback (pA ≫ a) g ⟶ B' := hB.lift (pullback.fst _ _ ≫ pB) q
      (by rw [Category.assoc, hb, pullback.condition])
    have hφ : φ ≫ b' = q := hB.lift_snd _ _ _
    have hφt : trivialFibrations φ := by
      refine trivialFibrations_of_isPullback (t := pullback.fst _ _) (p := pB) (g := bB) ?_ hpB
      refine IsPullback.of_bot ?_ (hB.lift_fst _ _ _).symm hB
      rw [hφ, hb]
      exact IsPullback.of_hasPullback _ _
    let ψ : pullback q ι ⟶ pullback b' ι := pullback.lift (pullback.fst _ _ ≫ φ)
      (pullback.snd _ _) (by rw [Category.assoc, hφ, pullback.condition])
    have hψt : trivialFibrations ψ := by
      refine trivialFibrations_of_isPullback (t := pullback.fst _ _) (p := φ)
        (g := pullback.fst b' ι) ?_ hφt
      refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
      rw [pullback.lift_snd, hφ]
      exact IsPullback.of_hasPullback _ _
    have wφ := (Ulift.isWeakEquivalence_iff_higherCat φ).1 (isWeakEquivalence_of_trivialFibrations hφt)
    have wψ := (Ulift.isWeakEquivalence_iff_higherCat ψ).1 (isWeakEquivalence_of_trivialFibrations hψt)
    have hsq : ψ ≫ pullback.fst b' ι = pullback.fst q ι ≫ φ := pullback.lift_fst _ _ _
    simp only [Ulift.isWeakEquivalence_iff_higherCat]
    exact ⟨fun hq => wψ.of_comp_left (hsq ▸ hq.comp wφ),
      fun hb => wφ.of_comp_right (hsq ▸ wψ.comp hb)⟩
  exact (key hA hpA rfl).1 ((key hM hpM h.symm).2 hw)

end SSet

namespace InfinityCat

variable {C D E : SSet.{u}}

/-- The objects under a vertex are the comma object of the arrows out of it. -/
theorem exists_isIso_underObjects_to_comma (G : D ⟶ C) (x : C _⦋0⦌) :
    ∃ σ : underObjects G x ⟶ comma (SSet.const (X := Δ[0]) x) G, IsIso σ ∧
      σ ≫ comma.toProd _ G =
        lift (stdSimplex.isTerminalObj₀.from _) (underObjects.base G x) := by
  let Φ : comma (SSet.const (X := Δ[0]) x) G ⟶ underObjects G x :=
    underObjects.mk (comma.toProd _ G ≫ snd _ _) (commaCylinder (𝟙 _))
      (by rw [ι₀_commaCylinder]; simp only [comp_const])
      (by rw [ι₁_commaCylinder, Category.id_comp, Category.assoc])
  obtain ⟨σ, hσ, hσe⟩ := exists_commaCylinder_eq (p := SSet.const (X := (Δ[0] : SSet.{u})) x)
    (q := G) (lift (stdSimplex.isTerminalObj₀.from _) (underObjects.base G x))
    (underObjects.homotopy (𝟙 _))
    (by rw [(underObjects.homotopy_ends _).1]; simp only [comp_const])
    (by rw [(underObjects.homotopy_ends _).2, lift_snd_assoc, Category.id_comp])
  refine ⟨σ, ⟨Φ, underObjects.hom_ext ?_ ?_, comma_hom_ext ?_ ?_⟩, hσe⟩
  · rw [Category.assoc, underObjects.mk_base, reassoc_of% hσe, lift_snd, Category.id_comp]
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← commaCylinder_comp,
      Category.comp_id, hσ]
  · rw [commaCylinder_comp, hσ, ← underObjects.homotopy_comp, Category.comp_id,
      underObjects.homotopy_mk]
  · rw [Category.assoc, hσe, Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, underObjects.mk_base]

variable [Quasicategory C] [Quasicategory D]

/-- **The target of a universal arrow out of a compact object is compact** when the functor
preserves filtered colimits. -/
theorem IsUniversalArrow.isCardinalCompact {G : D ⟶ C} {x : C _⦋0⦌} {a : D _⦋0⦌}
    {e : Edge x (G.app _ a)} (he : IsUniversalArrow G e) (hG : PreservesFilteredColimits.{w} G)
    (hx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 x) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 a := by
  rw [← underObjects.base_ofEdge e]
  intro K hK p c hfil hcol
  obtain ⟨c', -, hl, hc'⟩ := hG K hK p c hfil hcol
  have hcoc : coconeHomotopy c' = coconeHomotopy c ≫ G := by
    rw [← coconeHomotopy_coconeSpaceMap]
    exact congrArg (fun l => ((Δ[1] : SSet.{u}) ◁
      (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm l))) ≫ (ihom.ev Δ[1]).app C)
      (hl.trans (coconeLegs_coconeSpaceMap G p c).symm)
  have := underObjects.quasicategory G x
  let v := underObjects.ofEdge e
  let b := (underObjects.base G x).app _ v
  obtain ⟨rA, hA⟩ := exists_isPullback_comma_precomp
    (SSet.const (X := Δ[0]) b) (𝟙 D) (coconeHomotopy c) (Category.comp_id _)
  obtain ⟨rM, hM⟩ := exists_isPullback_comma_precomp (SSet.const (X := Δ[0]) x) G
    (coconeHomotopy c) hcoc.symm
  obtain ⟨σA, hσA, hA'⟩ := exists_isIso_underObjects_to_comma (𝟙 D) b
  obtain ⟨σM, hσM, hM'⟩ := exists_isIso_underObjects_to_comma G x
  refine isWeakEquivalence_fst_of_trivialFibrations_span hA hM _
    (trivialFibrations_comp (underObjects.trivialFibrations_postcomp
      (underObjects.leftFibrations_base G x) v) (trivialFibrations_of_isIso σA))
    (trivialFibrations_comp (underObjects.trivialFibrations_base_of_isStronglyInitial
      (underObjects.isStronglyInitial_of_isUniversalArrow he)) (trivialFibrations_of_isIso σM))
    ?_ (hx K hK (p ≫ G) c' hfil hc')
  rw [Category.assoc, hA', Category.assoc, hM', comp_lift, comp_lift, underObjects.postcomp,
    underObjects.mk_base]
  exact congrArg (lift · _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An object is compact when its image is compact under a functor that preserves filtered
colimits and is an equivalence on the mapping spaces out of it. -/
theorem isCardinalCompact_of_isHomotopyEquivalence_mapSpaceMap {G : D ⟶ C} {d : D _⦋0⦌}
    (hd : ∀ z : D _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G d z))
    (hG : PreservesFilteredColimits.{w} G)
    (hx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (G.app _ d)) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 d := by
  refine IsUniversalArrow.isCardinalCompact (e := Edge.id (G.app _ d))
    (fun z => ⟨_, (isComparisonMap_iff _).2 ?_, hd z⟩) hG hx
  have he : edgeCls (Edge.id (G.app _ d)) (SSet.mapSpace D d z) = 𝟙 _ := constCls_id _ _
  rw [he, Category.id_comp]
  refine congrArg Truncated.HomotopyCategory.homMk
    (Truncated.Edge.ext (congrArg TwoCells.funSimplex ?_))
  rw [MapSpace.family_id]
  exact (whiskerRight_mapSpaceMap_comp_eval G d z).symm

/-- **A universal arrow out of `G d` to a composite with `G` comes from one out of `d`** when `G`
is an equivalence on the mapping spaces from `d` to the values of the first map. -/
theorem IsUniversalArrow.exists_isUniversalArrow_of_comp [Quasicategory E] {F : C ⟶ D}
    {G : D ⟶ E} {d : D _⦋0⦌}
    (hd : ∀ y : C _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G d (F.app _ y)))
    {a : C _⦋0⦌} {e' : Edge (G.app _ d) ((F ≫ G).app _ a)} (he : IsUniversalArrow (F ≫ G) e') :
    ∃ e : Edge d (F.app _ a), IsUniversalArrow F e := by
  obtain ⟨g, -, hg⟩ := (MapSpace.isHomotopyEquivalence_iff _).1 (hd a)
  obtain ⟨v', hv'⟩ := MapSpace.exists_vertexEdge_eq (a := G.app _ d) (b := G.app _ (F.app _ a)) e'
  have h := MapSpace.homMk_vertexEdge_eq hg v'
  let v := g.app _ v'
  have hm : MapSpace.vertexEdge ((mapSpaceMap G d (F.app _ a)).app _ v) =
      (MapSpace.vertexEdge v).map G := by
    refine Edge.ext ?_
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _)
    rw [← const_comp, ← Category.comp_id (𝟙 Δ[1]), ← lift_whiskerRight, Category.assoc,
      whiskerRight_mapSpaceMap_comp_eval, Category.assoc, Category.comp_id]
  have : IsIso (Truncated.HomotopyCategory.homMk (Edge.id a).toTruncated) :=
    (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C) a).symm ▸ inferInstance
  refine ⟨MapSpace.vertexEdge v,
    IsUniversalArrow.of_map_of_isHomotopyEquivalence hd (he.of_homMk_eq (Edge.id a) ?_)⟩
  rw [Edge.map_id, ← hm]
  refine ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).trans ?_
  exact (congrArg (fun t => Truncated.HomotopyCategory.homMk t.toTruncated) hv').symm.trans h.symm

end InfinityCat
