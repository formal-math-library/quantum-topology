import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedFamily
import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues

/-!
# The descent of a coCartesian family of symmetric monoidal infinity-categories

A localisation meets every object up to equivalence, and being symmetric monoidal is invariant
under equivalence over pointed finite sets.  So a coCartesian fibration over `A × N(Fin_*)` is
a family of symmetric monoidal infinity-categories as soon as its pullback along a localisation
of `A` is equivalent to one.

## Main results

* `InfinityCat.exists_isInvertibleEdge_of_isLocalizationAt`
* `InfinityCat.IsSymmetricMonoidal.of_isEquivalenceOver`
* `InfinityCat.IsCoCartesianFamily.of_isLocalizationAt`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CobordismGeneral.Localisation

namespace InfinityCat

/-- The target of a localisation has no vertices beyond equivalence of those of the source. -/
theorem exists_isInvertibleEdge_of_isLocalizationAt {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {S : C _⦋1⦌ → Prop} {L : C ⟶ D} (hL : IsLocalizationAt S L) (a : D _⦋0⦌) :
    ∃ (c : C _⦋0⦌) (e : Edge (L.app _ c) a), IsInvertibleEdge e := by
  let P : Set (D _⦋0⦌) := {y | ∃ (c : C _⦋0⦌) (e : Edge (L.app _ c) y), IsInvertibleEdge e}
  have hr : Subcomplex.range L ≤ fullSubcomplex D P :=
    range_le_fullSubcomplex _ fun c =>
      ⟨c, Edge.id _, isInvertibleEdge_id _⟩
  let L' : C ⟶ (fullSubcomplex D P : SSet.{u}) := Subcomplex.lift L hr
  have hL' : L' ≫ (fullSubcomplex D P).ι = L := Subcomplex.lift_ι _ _
  obtain ⟨g, hg⟩ := exists_extension hL inferInstance L' fun e he =>
    (isInvertibleEdge_iff_edge (Edge.mk' (L'.app (op ⦋1⦌) e))).1
      (isInvertibleEdge_fullSubcomplex _ (isInvertibleEdge_mk' (hL.1 e he)))
  have h := (areNaturallyEquivalent_of_natEquiv hg).comp_right (fullSubcomplex D P).ι
  rw [Category.assoc, hL'] at h
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hL
    (inferInstance : Quasicategory D) (f := g ≫ (fullSubcomplex D P).ι) (g := 𝟙 D)
    (natEquiv_of_areNaturallyEquivalent (by rw [Category.comp_id]; exact h)))
  obtain ⟨c, e, he⟩ := (vertex_mem_fullSubcomplex_iff (P := P) (g.app _ a).1).1 (g.app _ a).2
  have hv : ∀ j : (Δ[1] : SSet.{u}) _⦋0⦌,
      (lift (SSet.const a) (𝟙 Δ[1]) ≫ H).app _ j = H.app _ (a, j) := fun j =>
    congrArg (fun w => H.app (op ⦋0⦌) (w, j)) (SSet.const_app_vertex a j)
  let k : Edge ((g ≫ (fullSubcomplex D P).ι).app _ a) ((𝟙 D : D ⟶ D).app _ a) :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))
      (((δ_one_yonedaEquiv _).trans (hv _)).trans
        (congrArg (fun φ : D ⟶ D => φ.app (op ⦋0⦌) a) h₀))
      (((δ_zero_yonedaEquiv _).trans (hv _)).trans
        (congrArg (fun φ : D ⟶ D => φ.app (op ⦋0⦌) a) h₁))
  obtain ⟨e', he'⟩ := exists_isInvertibleEdge_composite he
    (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))) (f' := k) rfl (hH a))
  exact ⟨c, e', he'⟩

/-- **Symmetric monoidal infinity-categories are invariant under equivalence over pointed finite
sets.** -/
theorem IsSymmetricMonoidal.of_isEquivalenceOver {X Y : SSet.{u}} {p : X ⟶ NFin.{u}}
    {q : Y ⟶ NFin.{u}} (hp : IsSymmetricMonoidal p) (hq : IsCoCartesianFibration q) {e : X ⟶ Y}
    (he : IsEquivalenceOver p q e) : IsSymmetricMonoidal q := by
  obtain ⟨he₀, hec, -⟩ := CatTransfer.exists_inverse_preserving hp.isCoCartesianFibration hq he
  have := hp.isCoCartesianFibration.1
  have := hq.1
  choose F hF hE using hp.segal
  refine isSymmetricMonoidal_of_values hq (fun n => fibreMap e he₀ (NFin.pt n))
    (fun n => he.isEquivalence_fibreMap _) F (fun n i G hG => ?_) hE
  exact (IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap hq e he₀ hec (hF n i) hG).symm

variable {A C M N X : SSet.{u}}

/-- Equivalent vertices have naturally equivalent slices. -/
theorem areNaturallyEquivalent_slice {x y : A _⦋0⦌} {e : Edge x y} (he : IsInvertibleEdge e)
    (Z : SSet.{u}) :
    AreNaturallyEquivalent (lift (SSet.const x) (𝟙 Z)) (lift (SSet.const y) (𝟙 Z)) := by
  refine ⟨lift (snd Z Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (fst Z Δ[1]), ?_, ?_, fun z => ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    simp [ι₀_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const ((δ_one_yonedaEquiv _).symm.trans (by
      rw [Equiv.apply_symm_apply, e.src_eq]))
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    simp [ι₁_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const ((δ_zero_yonedaEquiv _).symm.trans (by
      rw [Equiv.apply_symm_apply, e.tgt_eq]))
  · refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_pairEdge_id he z)
    refine Prod.ext ?_ ?_
    · change e.edge = SSet.yonedaEquiv
        (lift (SSet.const z) (𝟙 Δ[1]) ≫ snd Z Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
      rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    · change Z.σ 0 z = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ fst Z Δ[1])
      rw [lift_fst]
      exact congrArg (fun w => Z.map w.op z) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)

/-- **A coCartesian fibration whose pullback along a localisation of the parameters is equivalent
to a family of symmetric monoidal infinity-categories is one.** -/
theorem IsCoCartesianFamily.of_isLocalizationAt [Quasicategory A] [Quasicategory C]
    {S : C _⦋1⦌ → Prop} {L : C ⟶ A} (hL : IsLocalizationAt S L)
    {q : X ⟶ C ⊗ NFin.{u}} (hq : IsCoCartesianFamily q) {q₂ : M ⟶ A ⊗ NFin.{u}}
    (hq₂ : IsCoCartesianFibration q₂) {t : N ⟶ M} {r : N ⟶ C ⊗ NFin.{u}}
    (sq : IsPullback t r q₂ (L ▷ NFin.{u})) {Ψ : N ⟶ X} (hΨ : IsEquivalenceOver r q Ψ) :
    IsCoCartesianFamily q₂ := by
  refine ⟨hq₂, fun a => ?_⟩
  obtain ⟨c, e, he⟩ := exists_isInvertibleEdge_of_isLocalizationAt hL a
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := quasicategory_tensorObj A NFin.{u}
  have := hq.1.1
  have hr := hq₂.of_isPullback sq
  have := hr.1
  -- the fibre of the pullback over `c` is equivalent to that of the given family
  have sX := isPullback_fibre_slice q c
  let sN := IsPullback.of_hasPullback r (lift (SSet.const c) (𝟙 NFin.{u}))
  let F : pullback r (lift (SSet.const c) (𝟙 NFin.{u})) ⟶
      (fibre (q ≫ fst C NFin.{u}) c : SSet.{u}) :=
    sX.lift (pullback.fst _ _ ≫ Ψ) (pullback.snd _ _) (by rw [Category.assoc, hΨ.1, sN.w])
  have hF₂ : F ≫ familyFibreProj q c = pullback.snd _ _ := sX.lift_snd _ _ _
  have hF := (hΨ.isEquivalence_baseChange sN sX (sX.lift_fst _ _ _) hF₂).isEquivalenceOver
    (hr.of_isPullback sN) (hq.2 c).isCoCartesianFibration hF₂
  obtain ⟨-, -, G, hG, -, hFG, hGF⟩ := CatTransfer.exists_inverse_preserving
    (hr.of_isPullback sN) (hq.2 c).isCoCartesianFibration hF
  have hN : IsSymmetricMonoidal (pullback.snd r (lift (SSet.const c) (𝟙 NFin.{u}))) :=
    (hq.2 c).of_isEquivalenceOver (hr.of_isPullback sN)
      ⟨hG, F, hF₂, CatTransfer.areNaturallyEquivalentOver_symm
        (hq.2 c).isCoCartesianFibration hGF,
        CatTransfer.areNaturallyEquivalentOver_symm (hr.of_isPullback sN) hFG⟩
  -- it is also that of the descended fibration over `L c`, so is equivalent to that over `a`
  have hw : lift (SSet.const c) (𝟙 NFin.{u}) ≫ L ▷ NFin.{u} =
      lift (SSet.const (L.app _ c)) (𝟙 NFin.{u}) := by
    rw [lift_whiskerRight, const_comp]
  have sL : IsPullback (pullback.fst r (lift (SSet.const c) (𝟙 NFin.{u})) ≫ t)
      (pullback.snd r (lift (SSet.const c) (𝟙 NFin.{u}))) q₂
      (lift (SSet.const (L.app _ c)) (𝟙 NFin.{u})) := hw ▸ sN.paste_horiz sq
  obtain ⟨E, hE, -⟩ := hq₂.exists_isEquivalenceOver_of_areNaturallyEquivalent
    (areNaturallyEquivalent_slice he NFin.{u}) sL (isPullback_fibre_slice q₂ a)
  exact hN.of_isEquivalenceOver (hq₂.of_isPullback (isPullback_fibre_slice q₂ a)) hE

end InfinityCat
