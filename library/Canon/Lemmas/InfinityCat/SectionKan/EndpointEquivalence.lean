import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.LastVertexEdges
import Canon.Lemmas.InfinityCat.SectionKan.ProductFibration
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# A base change that becomes a product with one fibre

Let `r : M ⟶ A` preserve coCartesian edges over `N(D)` and let the map `j : T ⟶ N(D)` have a
homotopy to a constant map at `o`.  If over each vertex `t` the pair of `r` and of transport
along the homotopy is an equivalence from the fibre of `M` to the product of the fibre of `A`
and the fibre of `M` over `o`, then so is the pair on the whole base change along `j`: for a
left-tensored infinity-category and the maps that keep the last vertex this makes the base
change a product of the monoidal infinity-category with the underlying one (Lurie, *Higher
algebra*, Remark 4.2.2.19).

## Main results

* `InfinityCat.SectionKan.exists_isEquivalence_endpoint`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.MapEdge (component)
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.SectionKan

variable {D : Type u} [Category.{0} D] {A M T : SSet.{u}}

/-- Pairing with a fixed map keeps natural equivalences. -/
theorem areNaturallyEquivalent_lift_right {X Y Z : SSet.{u}} [Quasicategory Y] [Quasicategory Z]
    (φ : X ⟶ Y) {f g : X ⟶ Z} (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalent (lift φ f) (lift φ g) := by
  obtain ⟨h, h₀, h₁, hh⟩ := h
  refine ⟨lift (fst _ _ ≫ φ) h, by rw [comp_lift, ι₀_fst_assoc, h₀],
    by rw [comp_lift, ι₁_fst_assoc, h₁], fun k => ?_⟩
  let ε := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ lift (fst _ _ ≫ φ) h))
  refine IsInvertibleEdge.of_prod (e := ε) ?_ ?_
  · refine isInvertibleEdge_of_edge_eq (f := Edge.id (φ.app _ k)) ?_ (isInvertibleEdge_id _)
    rw [Edge.map_edge]
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    rw [Category.assoc, lift_fst]
    exact (component_fst_comp φ k).symm
  · refine isInvertibleEdge_of_edge_eq (f' := ε.map (snd Y Z)) ?_ (hh k)
    rw [Edge.map_edge]
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    rw [Category.assoc, lift_snd]
    rfl

variable (p : A ⟶ nerve D) (r : M ⟶ A) (j : T ⟶ nerve D)

/-- The map of base changes along `j` induced by `r`. -/
noncomputable abbrev baseChangeMap : pullback (r ≫ p) j ⟶ pullback p j :=
  pullback.map (r ≫ p) j p j r (𝟙 T) (𝟙 _) (Category.comp_id _)
    ((Category.comp_id j).trans (Category.id_comp j).symm)

variable {p r j}

/-- **The base change is a product.**  Transport along a homotopy from `j` to a constant map,
paired with `r`, is an equivalence on the base change along `j` as soon as functors associated
to the components of the homotopy, paired with `r`, are equivalences; it sends coCartesian edges
to invertible ones. -/
theorem exists_isEquivalence_endpoint [Quasicategory T] (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration (r ≫ p))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    {o : (nerve D) _⦋0⦌} (H : T ⊗ Δ[1] ⟶ nerve D) (H₀ : ι₀ ≫ H = j)
    (H₁ : ι₁ ≫ H = SSet.const o)
    (hseg : ∀ t : T _⦋0⦌, ∃ (f : Edge (j.app _ t) o)
      (F : (fibre (r ≫ p) (j.app _ t) : SSet.{u}) ⟶ fibre (r ≫ p) o),
      f.edge = SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ H) ∧
        IsAssociatedFunctor (r ≫ p) f F ∧
        IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl (j.app _ t)) F)) :
    ∃ (Ψ : pullback (r ≫ p) j ⟶ (fibre (r ≫ p) o : SSet.{u}))
      (g : pullback (r ≫ p) j ⊗ Δ[1] ⟶ M),
      g ≫ r ≫ p = (pullback.snd (r ≫ p) j ▷ Δ[1]) ≫ H ∧
        ι₀ ≫ g = pullback.fst (r ≫ p) j ∧ ι₁ ≫ g = Ψ ≫ (fibre (r ≫ p) o).ι ∧
        (∀ k, IsCoCartesianEdge (r ≫ p)
          (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))) ∧
        (∀ e, IsCoCartesianEdge (pullback.snd (r ≫ p) j) e →
          (fibre (r ≫ p) o : SSet.{u}).IsInvertibleEdge (Ψ.app _ e)) ∧
        IsEquivalence (lift (baseChangeMap p r j) Ψ) := by
  let q : M ⟶ nerve D := r ≫ p
  change IsCoCartesianFibration q at hq
  change ∀ e, IsCoCartesianEdge q e → _ at hr
  have := hq.1
  have := hp.1
  have : Quasicategory M := quasicategory_of_innerFibration q
  have : ∀ s, Quasicategory (fibre q s : SSet.{u}) := fun s => quasicategory_fibre q s
  have : ∀ s, Quasicategory (fibre p s : SSet.{u}) := fun s => quasicategory_fibre p s
  have sqM := IsPullback.of_hasPullback q j
  have sqA := IsPullback.of_hasPullback p j
  have hqT := IsCoCartesianFibration.of_isPullback sqM hq
  have hpT := IsCoCartesianFibration.of_isPullback sqA hp
  obtain ⟨g, hgq, hg₀, hgc⟩ := hq.exists_coCartesian_homotopy (pullback.fst q j)
    ((pullback.snd q j ▷ Δ[1]) ≫ H) (by rw [ι₀_comp_assoc, H₀]; exact pullback.condition.symm)
  have hg₁q : (ι₁ ≫ g) ≫ q = SSet.const o := by
    rw [Category.assoc, hgq, ι₁_comp_assoc, H₁, comp_const]
  let Ψ : pullback q j ⟶ (fibre q o : SSet.{u}) :=
    Subcomplex.lift (ι₁ ≫ g) (range_le_fibre q o _ hg₁q)
  have hΨ : ι₁ ≫ g = Ψ ≫ (fibre q o).ι := (Subcomplex.lift_ι _ _).symm
  have hinv : ∀ e, IsCoCartesianEdge (pullback.snd q j) e →
      (fibre q o : SSet.{u}).IsInvertibleEdge (Ψ.app _ e) := fun e he => by
    have hfst : IsCoCartesianEdge q ((pullback.fst q j).app _ e) :=
      (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sqM e).2 he
    let E : Edge ((pullback q j).δ 1 e) ((pullback q j).δ 0 e) := Edge.mk' e
    let c := component g hg₀ hΨ
    have hsq := homMk_component_square g hg₀ hΨ E
    obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk (E.map (pullback.fst q j)).toTruncated ≫
        HomotopyCategory.homMk (c ((pullback q j).δ 0 e)).toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ e').2 he'.symm
    have he'c : IsCoCartesianEdge q e'.edge := s.d₁ ▸
      IsCoCartesianEdge.long_of_triangle hq.1 s.simplex (s.d₂.symm ▸ hfst)
        (s.d₀.symm ▸ hgc _)
    have hk : q.app _ (E.map (Ψ ≫ (fibre q o).ι)).edge = (nerve D).σ 0 o :=
      (congrArg (fun φ : (fibre q o : SSet.{u}) ⟶ nerve D => φ.app _ (Ψ.app _ e))
        (fibre_ι_comp q o)).trans (const_app_one o _)
    have hi : M.IsInvertibleEdge (E.map (Ψ ≫ (fibre q o).ι)).edge :=
      IsCoCartesianEdge.isInvertibleEdge_of_comp (p := q) (e := c _) (hgc _) he'c hk
        (hsq.trans he'.symm)
    obtain ⟨e₂, he₂, he₂i⟩ :=
      exists_invertible_fibre_edge ((isInvertibleEdge_iff_edge _).2 hi) hk
    have : Ψ.app _ e = e₂ := Subtype.ext he₂.symm
    change (fibre q o : SSet.{u}).IsInvertibleEdge (Ψ.app _ e)
    rw [this]
    exact (isInvertibleEdge_iff_edge _).1 he₂i
  refine ⟨Ψ, g, hgq, hg₀, hΨ, hgc, hinv, ?_⟩
  let rT : pullback q j ⟶ pullback p j := baseChangeMap p r j
  have hrT : rT ≫ pullback.snd p j = pullback.snd q j :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hrT' : rT ≫ pullback.fst p j = pullback.fst q j ≫ r := pullback.lift_fst _ _ _
  let π : (pullback p j ⊗ (fibre q o : SSet.{u}) : SSet.{u}) ⟶ T :=
    fst _ _ ≫ pullback.snd p j
  have hπ : IsCoCartesianFibration π := isCoCartesianFibration_fst_comp hpT
  let Φ : pullback q j ⟶ (pullback p j ⊗ (fibre q o : SSet.{u}) : SSet.{u}) := lift rT Ψ
  have hΦ : Φ ≫ π = pullback.snd q j := by rw [lift_fst_assoc, hrT]
  change IsEquivalence Φ
  refine isEquivalence_of_fibrewise (q := π) hπ (hΦ.symm ▸ hqT) (fun e he => ?_) fun t => ?_
  · -- coCartesian edges go to pairs of a coCartesian and an invertible edge
    rw [hΦ] at he
    have hfst : IsCoCartesianEdge q ((pullback.fst q j).app _ e) :=
      (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sqM e).2 he
    refine isCoCartesianEdge_fst_comp (IsCoCartesianEdge.of_isPullback sqA ?_) ?_
    · change IsCoCartesianEdge p ((rT ≫ pullback.fst p j).app _ e)
      rw [hrT']
      exact hr _ hfst
    · exact hinv e he
  · -- the fibres
    obtain ⟨f, F, hf, hF, hFe⟩ := hseg t
    let a := fibreIsoOfIsPullback sqM t
    let b := fibreIsoOfIsPullback sqA t
    let G : (fibre q (j.app _ t) : SSet.{u}) ⟶ fibre q o :=
      a.inv ≫ (fibre (pullback.snd q j) t).ι ≫ Ψ
    have hGF : AreNaturallyEquivalent F G := by
      obtain ⟨h, hh, h₀, h₁⟩ := hF
      refine hq.areNaturallyEquivalent_transport f (h := h)
        (h' := (a.inv ≫ (fibre (pullback.snd q j) t).ι) ▷ Δ[1] ≫ g) hh ⟨?_, fun k => ?_⟩
        ?_ h₁ ?_
      · rw [Category.assoc, hgq, ← comp_whiskerRight_assoc, Category.assoc, fibre_ι_comp,
          comp_const]
        refine Eq.trans ?_ (congrArg (snd _ _ ≫ SSet.yonedaEquiv.symm ·) hf.symm)
        rw [Equiv.symm_apply_apply, comp_lift_assoc, Category.comp_id, comp_const]
        refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · rw [whiskerRight_fst, lift_fst, comp_const]
        · rw [whiskerRight_snd, lift_snd]
      · rw [lift_whiskerRight_assoc, const_comp]
        exact hgc _
      · rw [h₀, ι₀_comp_assoc, hg₀, Category.assoc]
        exact (fibreIsoOfIsPullback_inv_ι sqM t).symm
      · rw [ι₁_comp_assoc, hΨ]
        simp only [G, Category.assoc]
    have hG : IsEquivalence (lift (fibreMap (p := q) (q := p) r rfl (j.app _ t)) G) :=
      hFe.of_areNaturallyEquivalent (areNaturallyEquivalent_lift_right _ hGF)
    have hΦt : fibreMap Φ (rfl : Φ ≫ π = Φ ≫ π) t ≫ (fibreFstCompIso _ _ t).hom ≫
        b.hom ▷ (fibre q o : SSet.{u}) =
          (Subcomplex.lift ((fibre (Φ ≫ π) t).ι) (range_le_fibre _ t _
            (by rw [← hΦ, fibre_ι_comp]))) ≫ a.hom ≫
            lift (fibreMap (p := q) (q := p) r rfl (j.app _ t)) G := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [← cancel_mono (fibre p (j.app _ t)).ι]
        simp only [π, Φ, a, b, fibreFstCompIso, fibreMap, Category.assoc, whiskerRight_fst_assoc,
          lift_fst_assoc, lift_fst, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
          fibreIsoOfIsPullback_hom_ι, reassoc_of% fibreIsoOfIsPullback_hom_ι sqM t, hrT']
      · simp only [π, Φ, a, b, G, fibreFstCompIso, fibreMap, Category.assoc, whiskerRight_snd,
          lift_snd, Subcomplex.lift_ι_assoc, Iso.hom_inv_id_assoc]
    let c : (fibre (Φ ≫ π) t : SSet.{u}) ≅ (fibre (pullback.snd q j) t : SSet.{u}) :=
      { hom := Subcomplex.lift ((fibre (Φ ≫ π) t).ι)
          (range_le_fibre _ t _ (by rw [← hΦ, fibre_ι_comp]))
        inv := Subcomplex.lift ((fibre (pullback.snd q j) t).ι)
          (range_le_fibre _ t _ (by rw [hΦ, fibre_ι_comp]))
        hom_inv_id := by
          rw [← cancel_mono (fibre (Φ ≫ π) t).ι, Category.assoc, Subcomplex.lift_ι,
            Subcomplex.lift_ι, Category.id_comp]
        inv_hom_id := by
          rw [← cancel_mono (fibre (pullback.snd q j) t).ι, Category.assoc, Subcomplex.lift_ι,
            Subcomplex.lift_ι, Category.id_comp] }
    have he := hG.iso_comp_iso (c ≪≫ a)
      ((whiskerRightIso b.symm (fibre q o : SSet.{u})) ≪≫ (fibreFstCompIso _ _ t).symm)
    convert he using 1
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.symm_hom,
      Category.assoc, ← reassoc_of% hΦt, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

end InfinityCat.SectionKan
