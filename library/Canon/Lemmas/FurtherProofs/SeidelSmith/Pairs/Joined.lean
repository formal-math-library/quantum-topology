import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Steps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Braids

/-!
# Pairs over a path in the base

Two pairs of graded Lagrangian products of spheres in members of a tame family, joined over one path
in the base, are connected by an isotopy and a diffeomorphism.

## Main results

* `SeidelSmith.IsPairOf.isSame`
-/

open Set Function Module EmbeddedKahler HeegaardFloer FurtherTheory.SymplecticKhovanov
open SeidelSmith.Transport
open scoped ContDiff Manifold

namespace SeidelSmith

variable {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {S : Set T} {P Q : MarkedPair T} {d n : ℕ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {A B A' B' : Set E} {a b a' b' : E → ℝ}

/-- **Invariance over a path in the base of a tame family.**  The marks are the ends of a family of
functions on the members with values in `S`. -/
theorem IsPairOf.isSame {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {G : X × E → W} {O : Set X} (hG : IsTameFamily G O) (hη : IsVolumeFamily G O η)
    (hd : finrank ℂ E = d + finrank ℂ W) {β : ℝ → X} (hβ : ContDiff ℝ ∞ β)
    (hO : ∀ r ∈ Icc (0 : ℝ) 1, β r ∈ O) (hA : AreJoined η (fun r => level G (β r)) A a A' a')
    (hB : AreJoined η (fun r => level G (β r)) B b B' b') {v : ℝ × E → T} (hv : ContDiff ℝ ∞ v)
    (hS : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (β r), v (r, y) ∈ S)
    (hP : IsPairOf n η (level G (β 0)) A a B b (fun y => v (0, y)) P)
    (hQ : IsPairOf n η (level G (β 1)) A' a' B' b' (fun y => v (1, y)) Q) : P.IsSame S Q 0 := by
  obtain @⟨M, _, _, _, _, ι, _, _, _, _, hr, hj, h⟩ := hP
  obtain @⟨M', _, _, _, _, ι', _, _, _, deg', hr', hj', h'⟩ := hQ
  obtain ⟨γ, e, L, c, J, O', hγ, hγ0, hγm, he, hL, hp, hO', hJ, him₀, him₁, hLO, hc, hc'⟩ :=
    (hr' ▸ h'.toIsRegularPair).exists_pullback hG hη hd hβ hO hA (hB.change hG hη hβ hO hj hj')
      h.isKahlerEmbedding hr
  have h1 : IsSpherePair n η A a L c ι J (deg' ∘ e) := by
    obtain ⟨f, θ, hf, hθ, -⟩ := hL.right
    exact ⟨hr ▸ hp, h.dim_eq, h.isVolumeFormOn, h.isGradedLagrangian_fst,
      hr ▸ hf.isGradedLagrangian hθ, h.isSpherePower_fst,
      isSpherePower_of_areJoined hL h.isSpherePower_snd⟩
  have hw : ContDiff ℝ ∞ fun q : ℝ × E =>
      v (q.1.smoothTransition, γ q.1.smoothTransition q.2) := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × E => q.1.smoothTransition :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact hv.comp (h2.prodMk (hγ.comp (h2.prodMk contDiff_snd)))
  have h2 := MarkedPair.IsSame.isotopy (S := S)
    (hr ▸ hG.isRegularFibre (hO 0 (left_mem_Icc.2 zero_le_one))) h h1 (hr ▸ hL)
    (hw.contMDiff.comp (contMDiff_fst.prodMk_space (h.isKahlerEmbedding.1.contMDiff.comp
      contMDiff_snd))) fun q => hS _ (smoothTransition_mem _) _
        (hγm _ (smoothTransition_mem _) (hr ▸ mem_range_self _))
  simp only [comp_def, Real.smoothTransition.zero, Real.smoothTransition.one, hγ0, ← he] at h2
  exact h2.trans (.diffeomorph h1 h' e hO' hJ him₀ him₁ (subset_union_left.trans hLO)
    (subset_union_right.trans hLO) hc hc' (fun _ _ => rfl) (v := (fun y => v (1, y)) ∘ ι')
    ((hv.comp (contDiff_prodMk_right 1)).contMDiff.comp h'.isKahlerEmbedding.1.contMDiff)
    fun p => hS 1 (right_mem_Icc.2 zero_le_one) _ (hr' ▸ mem_range_self p))

end SeidelSmith
