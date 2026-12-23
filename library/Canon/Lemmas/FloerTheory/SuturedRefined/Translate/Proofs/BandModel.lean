/-
Lemmas only: selected generators along the small translates of a band model.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SamePaths
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedPart
import Canon.Lemmas.FloerTheory.SuturedRefined.Translate.Proofs.Shift

/-!
# Selected generators of a band model

The signed map of the triangles of a small translate has units from each generator to the one
moved along the short shift and no cycle among its other entries.  So sets of generators closed
under the hat classes that correspond under the shift are partners in both directions.

## Main results

* `FarFloer.Sutured.eventually_hasSelectedPartners_bandModel`: small translates of a band model.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.Based FarFloer.Based.Isotopy
open FloerAnalysis.Isotopy (bandCurve)
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Sutured

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **Selected generators of a band model.**  For all small waves some shift of the crossings
into given neighbourhoods makes corresponding closed sets of generators of the cores and of the
wave partners in both directions. -/
theorem eventually_hasSelectedPartners_bandModel {r φ η₀ : ℝ} (hmaps : HasHatTranslateMaps D)
    (hη₀ : 0 < η₀)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D ((∅ : Finset D.Surface) : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))])
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), U p ∈ 𝓝 p) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, ∃ T : D.Surface → D.Surface,
      (∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), T p ∈ U p) ∧
      (∀ x : (bandQuadruple (h η hη)).Generator 0 1, ∃ v : (bandQuadruple (h η hη)).Generator 0 3,
        Signs.IsTranslateBy D.lower T x.1 v.1) ∧
      ∀ (S : Set ((bandQuadruple (h η hη)).pair 0 1 (by decide)).Generator)
        (S' : Set ((bandQuadruple (h η hη)).pair 0 3 (by decide)).Generator),
        IsClassClosed S → IsClassClosed S' →
        (∀ x v, Signs.IsTranslateBy D.lower T x.1 v.1 → (x ∈ S ↔ v ∈ S')) →
          HasSelectedPartners ((bandQuadruple (h η hη)).pair 0 1 (by decide))
              ((bandQuadruple (h η hη)).pair 0 3 (by decide)) S S' ∧
            HasSelectedPartners ((bandQuadruple (h η hη)).pair 0 3 (by decide))
              ((bandQuadruple (h η hη)).pair 0 1 (by decide)) S' S := by
  filter_upwards [eventually_translateShiftCounts hη₀ h hU] with η hη' hη
  set M := h η hη
  set N := bandQuadruple M
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData N
  obtain ⟨O, hO, T, e, hTU, -, he, htr, hcount⟩ := hη' hη Δ
  refine ⟨T, hTU, fun x => ⟨e x, he x⟩, fun S S' hS hS' hcompat => ?_⟩
  obtain ⟨hmap, hmap'⟩ := hmaps ∅ Q G _ _ M Δ
  have key : ∀ o₁ o₃, HasHatTranslateMap M Δ o₁ o₃ → ∀ Good Good' :
    EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) → Prop,
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath Good →
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧
        Nonempty (hatGroupOn o₁ J' S ≃+ hatGroupOn o₃ J S') := by
    intro o₁ o₃ hm Good Good' hG hG'
    obtain ⟨J₁, hJ₁, J₂, hJ₂, J₃, hJ₃, p₁, p₂, p₃, hg₁, hg₃, Pr, hPr, hF⟩ :=
      hm _ _ hG hG' O hO
    obtain ⟨K, ⟨hK, W, hW⟩, hone⟩ := hcount J₁ hJ₁ J₂ hJ₂ J₃ hJ₃ p₁ p₂ p₃
      (fun K => Pr K ∧ ∃ W, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
        (range ∘ N.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ W K) fun W hW => by
      obtain ⟨hne, V, hV, hd, hVP⟩ := hPr W hW
      exact ⟨hne, V, hV, hd, fun K hK => ⟨hVP K hK, W, K.2⟩⟩
    obtain ⟨F, hFne, hFunit, hcomm⟩ := hF K hK
    refine ⟨J₃, J₁, hg₃, hg₁, nonempty_hatGroupOn_equiv_of_triangular hcomm
      ((Equiv.Set.univ _).trans (e.trans (Equiv.Set.univ _).symm))
      (fun x => hFunit x _ (hone x.1)) (fun x hx => ?_) hS' hS
      fun x => hcompat x.1 (e x.1) (he x.1)⟩
    refine htr.acyclic x.1 (Relation.TransGen.lift Subtype.val (fun a b hab => ?_) _ _ hx)
    obtain ⟨hne, hab⟩ := hab
    obtain ⟨u, ψ, hψ, -, hu⟩ := hFne a _ hab
    obtain ⟨f, hf, hfw, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ (i := 0) (j := 1)
      (l := 3) hW hψ hu
    exact ⟨fun hh => hne (Subtype.ext hh), f, hf, hfw, hnn⟩
  have h₁ := hasSelectedPartners_self (D := N.pair 0 1 (by decide)) (M.isAdmissible_pair 0) hS
  have h₃ := hasSelectedPartners_self (D := N.pair 0 3 (by decide)) (M.isAdmissible_pair 2) hS'
  refine ⟨hasSelectedPartners_of_pairs h₁ h₃ (Δ.pairData 0 1 _) (Δ.pairData 0 3 _) fun o₃ => ?_,
    hasSelectedPartners_of_pairs h₃ h₁ (Δ.pairData 0 3 _) (Δ.pairData 0 1 _) fun o₁ => ?_⟩
  · obtain ⟨o₁, ho⟩ := hmap' o₃
    refine ⟨o₁, fun Good Good' hG hG' => ?_⟩
    obtain ⟨J, J', hJ, hJ', ⟨f⟩⟩ := key o₁ o₃ ho Good' Good hG' hG
    exact ⟨J', J, hJ', hJ, ⟨f.symm⟩⟩
  · obtain ⟨o₃, ho⟩ := hmap o₁
    exact ⟨o₃, key o₁ o₃ ho⟩

end FarFloer.Sutured

end
