/-
The contact class of an open book whose monodromy is a product of positive twists.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.Existence
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.ExplicitPage
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Proofs.FillingBook
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.TwistArc
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.PlainSurface
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.TwistSurfaceExists
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.OneClass
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.PlainSurface
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Monodromy
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.ThinTube

/-!
# Positive monodromy

The class of a contact structure is not zero if the monodromy of a supporting open book is a product
of positive twists: one twist after another is taken away, until the monodromy is trivial.  In
particular the class of a Stein fillable structure is not zero.

## Main results

* `FurtherProofs.ContactClass.hasNonzeroClass_of_monodromy`
* `FurtherProofs.ContactClass.hasNonzeroClass_of_isSteinFillable`
-/

open Set Function Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- A turned open book supports a contact structure. -/
theorem IsTurnedBook.exists_isSupportingOpenBook {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M}
    {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : IsTurnedBook o T ρ H)
    (hn : 0 < n) : ∃ α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsContactForm o α ∧
      IsSupportingOpenBook o α L ρ := by
  obtain ⟨T', H', P, _, _, _, _, _, _, j, d, e, Y, _, _, _, _, B, lam, φ, hb⟩ :=
    _root_.ContactClass.exists_isBookPage h.isOpenBook hn
  obtain ⟨α, C, hα, hα', -⟩ := hb.exists_isSlabChart
  exact ⟨α, hα, hn, h.isOpenBook, α, ⟨inferInstance, inferInstance, fun _ => α, fun x =>
    (hα.1 x).comp contDiffOn_snd fun _ hp => hp.2, fun _ => hα, rfl, rfl⟩, hα'⟩

/-- **Positive monodromy gives a non-zero class.** -/
theorem hasNonzeroClass_of_monodromy (m : ℕ) : ∀ {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ}
    {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
    IsTurnedBook o T ρ H → IsContactForm o α → IsSupportingOpenBook o α L ρ →
    ∀ l : List (ℂ → M), l.length = m → (∀ A ∈ l, IsTwistAnnulus o L ρ A) →
    (∀ q ∉ L.carrier, ρ q = -1 → H π (H π q) = (l.map annulusTwist).foldr (· ∘ ·) id q) →
      HasNonzeroClass o α := by
  induction m with
  | zero =>
    intro M _ _ _ _ _ _ n L o T ρ H α h hα hb l hl hA hm
    obtain rfl := List.length_eq_zero_iff.1 hl
    obtain ⟨S, _, _, _, _, d, a, G, κ, z, θ, H₁, H₂, hκ, hG, hpos, hdis, hz, ha, hp⟩ :=
      exists_plainSurface h hb hm
    exact hp.hasNonzeroClass_of_graphs hκ hG hpos hdis hz ha (hasOneClass _ _)
  | succ m ih =>
    intro M _ _ _ _ _ _ n L o T ρ H α h hα hb l hl hA hm
    obtain ⟨A, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hA₀ := hA A List.mem_cons_self
    have hA' : ∀ B ∈ l, IsTwistAnnulus o L ρ B := fun B hB => hA B (List.mem_cons_of_mem A hB)
    -- the tube is made thin
    obtain ⟨s, hs, h, hT⟩ := h.exists_squeeze (O := (cutRing H A)ᶜ)
      (hA₀.isCompact_cutRing h.contMDiff).isClosed.isOpen_compl
      fun q hq => h.notMem_cutRing hA₀ (Or.inl hq)
    -- the twist is taken away
    obtain ⟨N, _, _, _, _, _, o', L', T', ρ', H', ι, h', hU⟩ := h.exists_isUntwisted hA₀ hT
    have := hU.connectedSpace h hA₀ h' hb.1
    obtain ⟨α', hα', hb'⟩ := h'.exists_isSupportingOpenBook hb.1
    have hN : HasNonzeroClass o' α' := ih h' hα' hb' (l.map (ι ∘ ·)) (by simpa using hl)
      (fun B hB => by
        obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hB
        exact hU.isTwistAnnulus h hA₀ (hA' B hB'))
      fun x hx hρ => hU.monodromy_eq h hA₀ hA' hm hx hρ
    -- both books have diagrams on one surface
    obtain ⟨d, F, δ, P, c, i₀, e, hF, hP, ⟨g, hd, hg⟩, hAF⟩ := exists_twistArcBasis hb.1
      h.preservesOrientation
      (fun x hx => ⟨h.contMDiffAt_angle x hx, h.norm_angle x hx, h.mfderiv_angle_ne_zero hx⟩)
      h.angle_tube hA₀
    obtain ⟨w, hw⟩ := exists_basepoint hF hP
    obtain ⟨S, _, _, _, _, a, G, B, Q, κ, z, θ, hS, -, -, hp, ε₀, hε₀, hp'⟩ :=
      exists_isTwistSurface h hA₀ h' hU hb hb' hF hP hd hg hAF hw
    exact hS.hasNonzeroClass hp hε₀ hp' (hasOneClass _ _) hN

/-- **The class of a Stein fillable contact structure is not zero.** -/
theorem hasNonzeroClass_of_isSteinFillable {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h : IsSteinFillable o α) :
    HasNonzeroClass o α := by
  obtain ⟨n, L, ρ, T, H, hb, hT, hρT, hH, hadd, hturn, hHT, l, hl, hm⟩ :=
    exists_hasPositiveMonodromy_of_isSteinFillable h
  exact hasNonzeroClass_of_monodromy l.length (T := T) (H := H)
    ⟨fun x hx => (hb.2.1.1 x hx).1, fun x hx => (hb.2.1.1 x hx).2.1, hT, hρT, hH, hadd, hturn, hHT⟩
    h.1 hb l rfl hl hm

end FurtherProofs.ContactClass

end
