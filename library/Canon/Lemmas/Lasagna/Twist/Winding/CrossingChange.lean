/-
Crossing changes by two bands.
-/
import Canon.Lemmas.Lasagna.Twist.Winding.FirstBand
import Canon.Lemmas.Lasagna.Twist.Winding.SecondBand

/-!
# A crossing change as two bands

A property of framed links which passes along isotopies of the sphere and forward along merges,
holds for the linked pair of ovals and passes to split unions passes along crossing changes.

## Main definitions and results

* `Lasagna.SphereLink.IsLinkedOvals q H`: the linked pair of ovals in a chart.
* `Lasagna.SphereLink.IsCrossingChange.of_bands`: the crossing change.
-/

open scoped Manifold ContDiff
open Set Function Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.SphereLink

open Winding

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The link is, in the chart `q`, the oval of the plane and the oval of the second plane, both
directed and framed as planar levels. -/
def IsLinkedOvals (q : Slice → S3) (H : SphereLink) : Prop :=
  ∃ N M : SphereLink,
    N.carrier = (q ∘ secondMap) '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) ∧
    N.IsPlanarLevel (q ∘ secondMap) ovalPart (fun w => -straightLevel w) ∧
    M.carrier = q '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) ∧
    M.IsPlanarLevel q ovalPart (fun w => -straightLevel w) ∧
    Disjoint N.carrier M.carrier ∧
    H.tangents = N.tangents ∪ M.tangents ∧ H.framing = N.framing ∪ M.framing

/-- **A crossing change by two bands.**  Let a property pass along isotopies of the sphere,
forward along merges in `O`, to unions of a link in a chart ball with one off its closure, and
hold for linked ovals.  Then it passes along crossing changes in `O`. -/
theorem IsCrossingChange.of_bands {P : SphereLink → Prop} {O : Set S3}
    (hiso : ∀ {d : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {K K' : SphereLink},
      Manifold.IsSmoothlyIsotopicRefl d → K.IsMappedTo d K' → P K → P K')
    (hband : ∀ {q : Slice → S3} {V : Set Slice} {G : ℝ × ℂ → ℝ} {K K' : SphereLink},
      range q ⊆ O → K.carrier ⊆ O → K'.carrier ⊆ O → IsMergeMove q V G K K' → P K → P K')
    (hsplit : ∀ {q : Slice → S3} {a : Slice} {r : ℝ} {K H U : SphereLink},
      ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q → Injective q →
      (∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) → 0 < r →
      H.carrier ⊆ q '' ball a r → Disjoint K.carrier (q '' closedBall a r) →
      U.tangents = K.tangents ∪ H.tangents → U.framing = K.framing ∪ H.framing →
      P K → P H → P U)
    (hovals : ∀ {q : Slice → S3} {H : SphereLink}, ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q →
      Injective q → (∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) → IsLinkedOvals q H → P H)
    {q : Slice → S3} {K K' : SphereLink} (h : IsCrossingChange q K K') (hqO : range q ⊆ O)
    (hKO : K.carrier ⊆ O) (hK'O : K'.carrier ⊆ O) (hK : P K) : P K' := by
  obtain ⟨M, hMc, hM⟩ := exists_ovalLink h.contMDiff h.injective h.mfderiv_injective
  have hKM : Disjoint K.carrier M.carrier := Set.disjoint_right.2 fun x hx hxK => by
    rw [hMc] at hx
    obtain ⟨_, ⟨θ, rfl⟩, rfl⟩ := hx
    obtain ⟨h1, h0⟩ := mem_range_ovalPoint_iff.1 ⟨θ, rfl⟩
    rcases (h.picture.mem_carrier h.injective _).1 hxK with e | ⟨y, e⟩
    · refine bandLevel_ne_zero (s := 0) (by simp) (w := ovalPoint θ) ?_
        (Or.inr (Or.inl ⟨?_, ?_⟩)) h0 <;> rw [show ovalPoint θ = 1 from e] <;> simp
    · have e' := congrArg (fun p : Slice => p.1.re) e
      simp [graphPoint] at e'
      linarith
  obtain ⟨U, ht, hf⟩ := K.exists_union M hKM
  obtain ⟨g, d₂, e₂, K₁, N, H, T, L₂, E₂, hg, hgK, hgO, hNc, hN, hNM, hHt, hHf, hHB, hK₁B, hTt,
    hTf, hd₂, hTL, hd₂O, he₂, hUE, he₂O, hmerge₂⟩ := h.exists_secondBand hMc ht hf
  obtain ⟨d₁, e₁, L₁, E₁, hd₁, hUL, hd₁O, he₁, hKE, he₁O, hmerge₁⟩ :=
    h.exists_isMergeMove hMc hM ht hf
  have hfix : ∀ {d : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}, (∀ y ∉ range q, d y = y) → ∀ y ∉ O, d y = y :=
    fun hd y hy => hd y fun hy' => hy (hqO hy')
  have hrange₂ : range (q ∘ secondMap) ⊆ O := (range_comp_subset_range _ _).trans hqO
  have hUO : U.carrier ⊆ O := by
    rw [carrier_eq_union ht, hMc]
    exact union_subset hKO ((image_subset_range _ _).trans hqO)
  have hTO : T.carrier ⊆ O := by
    rw [carrier_eq_union hTt]
    exact union_subset (carrier_subset_of_isMappedTo hgK hKO (hfix hgO)) (hHB.trans ((image_subset_range _ _).trans hrange₂))
  have hT : P T := hsplit (h.contMDiff.comp contDiff_secondMap.contMDiff)
    (h.injective.comp secondMap_injective)
    (mfderiv_comp_secondMap_injective h.contMDiff h.mfderiv_injective) (by norm_num) hHB
    (by rwa [linkedBall, closure_ball _ (by norm_num)] at hK₁B) hTt hTf (hiso hg hgK hK)
    (hovals h.contMDiff h.injective h.mfderiv_injective
      ⟨N, M, hNc, hN, hMc, hM, hNM, hHt, hHf⟩)
  have hU : P U := by
    have hE₂ : P E₂ := hband hrange₂ (carrier_subset_of_isMappedTo hTL hTO (hfix hd₂O))
      (carrier_subset_of_isMappedTo hUE hUO (hfix he₂O)) hmerge₂ (hiso hd₂ hTL hT)
    exact hiso he₂.symm hUE.symm hE₂
  have hE₁ : P E₁ := hband hqO
    (carrier_subset_of_isMappedTo hUL hUO (hfix hd₁O))
    (carrier_subset_of_isMappedTo hKE hK'O (hfix he₁O)) hmerge₁ (hiso hd₁ hUL hU)
  exact hiso he₁.symm hKE.symm hE₁

end Lasagna.SphereLink

end
