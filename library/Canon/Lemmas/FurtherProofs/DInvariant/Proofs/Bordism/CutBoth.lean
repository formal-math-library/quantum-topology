import Canon.Bordism.Category
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Laws
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.LevelBicollar.LevelManifold

/-!
# Both parts of a cut

A bicollar of the level `g = 0` of a bordism `W` cuts it into the part `g ≤ 0` and the part
`0 ≤ g`: both are bordisms, the first being the upper part of the reversed bordism cut along the
reflected bicollar, and they glue to `W`.

## Main results

* `FurtherProofs.DInvariant.BordismB.exists_isGluing_both_of_bicollar`: the two parts, with their
  inclusions. -/

open scoped Manifold ContDiff

open Set Function

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant

variable {m : ℕ} {M N L : ClosedOrientedManifold m}

/-- **Both parts of a cut.**  A bicollar `β` of the level `g = 0` which preserves orientation cuts
the bordism `W` into the parts `g ≤ 0` and `0 ≤ g`, two bordisms whose gluing is `W`; near the new
ends their collars are the two halves of the bicollar. -/
theorem exists_isGluing_both_of_bicollar (W : BordismB M N) (β : ℝ × L.carrier → W.carrier)
    (g : W.carrier → ℝ) {δ : ℝ} (hδ : 0 < δ) (hg : Continuous g)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p)
    (hβinj : Set.InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : ℝ × L.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt W.orientation β p)
    (hgβ : ∀ p : ℝ × L.carrier, |p.1| < δ → g (β p) = p.1)
    (hcover : ∀ x, |g x| < δ → x ∈ β '' {p | |p.1| < δ})
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      g (W.inCollar p) ≤ -δ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      δ ≤ g (W.outCollar p)) :
    ∃ (W₁ : BordismB M L) (W₂ : BordismB L N) (j₁ : W₁.carrier → W.carrier)
      (j₂ : W₂.carrier → W.carrier),
      IsGluing W₁ W₂ W j₁ j₂ ∧ ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ ∧
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ ∧
      Set.range j₁ = {x | g x ≤ 0} ∧ Set.range j₂ = {x | 0 ≤ g x} ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        j₁ (W₁.outCollar p) = β (-(p.1.1 0), p.2)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        j₂ (W₂.inCollar p) = β (p.1.1 0, p.2) := by
  have hnn : ∀ p : EuclideanHalfSpace 1 × L.carrier, (0 : ℝ) ≤ p.1.1 0 := fun p =>
    Manifold.halfLineCoord_nonneg p.1
  obtain ⟨W₂, j₂, hj₂, -, hr₂, -, hc₂, -, hglue⟩ :=
    exists_isGluing_of_bicollar W β g hδ hg hβ hβinj
      (fun p hp => (hβo (p.1.1 0, p.2) (by rw [abs_of_nonneg (hnn p)]; exact hp)).halfCollar
        ((hβ (p.1.1 0, p.2) (by rw [abs_of_nonneg (hnn p)]; exact hp)).mdifferentiableAt
          (by simp)))
      hgβ hcover hin hout
  let σ : ℝ × L.carrier → ℝ × L.carrier := Prod.map Neg.neg id
  have hσ : ∀ p : ℝ × L.carrier, |(σ p).1| = |p.1| := fun p => abs_neg p.1
  have hneg : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Neg.neg : ℝ → ℝ) :=
    (Diffeomorph.mk (Equiv.neg ℝ) contDiff_neg.contMDiff
      contDiff_neg.contMDiff).isLocalDiffeomorph
  obtain ⟨V, j, hj, hji, hr, hl, hc, ⟨ε, hε, ho⟩, -⟩ :=
    exists_isGluing_of_bicollar W.reverse (β ∘ σ) (fun x => -g x) hδ hg.neg
      (fun p hp => ((hneg p.1).prodMap ((Diffeomorph.refl (𝓡 m) L.carrier ∞).isLocalDiffeomorph p.2)).comp _ _
        (hβ (σ p) (by rw [hσ]; exact hp)))
      (fun p hp q hq h => by
        have e := hβinj (show |(σ p).1| < δ by rw [hσ]; exact hp)
          (show |(σ q).1| < δ by rw [hσ]; exact hq) h
        exact Prod.ext (neg_injective (congrArg Prod.fst e :)) (congrArg Prod.snd e :))
      (fun p hp => (hβo (-(p.1.1 0), p.2) (by rw [abs_neg, abs_of_nonneg (hnn p)]; exact hp))
        |>.halfCollar_neg ((hβ (-(p.1.1 0), p.2)
          (by rw [abs_neg, abs_of_nonneg (hnn p)]; exact hp)).mdifferentiableAt (by simp)))
      (fun p hp => by
        show -g (β (σ p)) = p.1
        rw [hgβ (σ p) (by rw [hσ]; exact hp)]
        exact neg_neg p.1)
      (fun x hx => by
        rw [abs_neg] at hx
        obtain ⟨p, hp, hpx⟩ := hcover x hx
        refine ⟨σ p, show |(σ p).1| < δ by rw [hσ]; exact hp, ?_⟩
        show β (σ (σ p)) = x
        rwa [show σ (σ p) = p from Prod.ext (neg_neg p.1) rfl])
      (hout.imp fun ε h => ⟨h.1, fun p hp => neg_le_neg (h.2 p hp)⟩)
      (hin.imp fun ε h => ⟨h.1, fun p hp => le_neg_of_le_neg (h.2 p hp)⟩)
  have hr₁ : Set.range j = {x | g x ≤ 0} := hr.trans (Set.ext fun x => show 0 ≤ -g x ↔ g x ≤ 0 from neg_nonneg)
  refine ⟨V.reverse, W₂, j, j₂, ?_, hj, hj₂, hr₁, hr₂, hc, hc₂⟩
  exact hglue V.reverse j hj.continuous hji hr₁
    (fun w hw => ⟨(hl w hw).1, by
      have h := Manifold.Orientation.preservesAt_neg_neg_iff.2 (hl w hw).2
      rwa [show -W.reverse.orientation = W.orientation from
        Manifold.Orientation.neg_neg _] at h⟩)
    hc ⟨ε, hε, ho⟩

end FurtherProofs.DInvariant.BordismB

end
