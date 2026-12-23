/-
Two coordinates of sign one that run together under a correspondence of two spaces of rectangles.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TangentOrder

/-!
# A pair of coordinates under a correspondence

Let the rectangles of an open piece of a space map to a second space, and let the linearisations
at readings of a rectangle and of its image correspond.  If both are onto with kernels of
dimension one, then there are coordinates of sign one at the two rectangles, and they run together
up to the sign of the orientations times that of the rate of the height.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.mono`: parts of spaces are spaces.
* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_order_pair`: **the pair**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e a' b' c' e' : Fin d → Circle → S} {J J' : RectangleFields S d}
  {x y z v x' y' z' v' : SymmetricProductSpace S d}
  {M M' N : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}

/-- A part of a space of rectangles is a space. -/
theorem IsRectangleSpace.mono (hS : IsRectangleSpace a b c e J x y z v M) (h : N ⊆ M) :
    IsRectangleSpace a b c e J x y z v N where
  smooth q hq := hS.smooth q (h hq)
  coeff := hS.coeff
  nearby J₀ x y z v h' δ hC u hu hh hδ hsm Φ Ψ V W ρ R hc ξ hs hF O hO :=
    (hS.nearby J₀ x y z v h' δ hC u (h hu) hh hδ hsm Φ Ψ V W ρ R hc ξ hs hF O hO).mono
      fun _ hq hN => hq (h hN)

variable [CompactSpace S] {o o' : RectangleSignFunction S d} {h h' : ℝ} {hh : 1 / 5 ≤ h}
  {hh' : 1 / 5 ≤ h'} {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {ξ : RectangleW d hh}
  {ξ' : RectangleW d hh'}

/-- **The pair.** -/
theorem IsRectangleSpace.exists_order_pair (hS : IsRectangleSpace a b c e J x y z v M)
    (ho : IsRectangleOrientation a b c e J M o)
    (hS' : IsRectangleSpace a' b' c' e' J' x' y' z' v' M')
    (ho' : IsRectangleOrientation a' b' c' e' J' M' o') (hN : N ⊆ M)
    (hopen : Topology.IsOpenEmbedding (inclusion hN))
    (hM : ∀ w : M, ∃ φ : OpenPartialHomeomorph M ℝ, w ∈ φ.source)
    (hM' : ∀ w : M', ∃ φ : OpenPartialHomeomorph M' ℝ, w ∈ φ.source)
    (f : N → M') (hf : Continuous f) (hfi : Function.Injective f) {φ : ℝ → ℝ} {κ : ℝ}
    (hκ : κ ≠ 0) (hφ : HasDerivAt φ κ h) (hheight : ∀ w : N, (f w).1.1 = φ w.1.1) {u : N}
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ 0 ξ)
    (hr' : IsRectangleReading a' b' c' e' J' (f u).1 hh' Φ' Ψ' 0 ξ')
    (hD : Function.Surjective (heightLinearization J hh Φ 0 ξ))
    (hker : Module.finrank ℝ (heightLinearization J hh Φ 0 ξ).ker = 1)
    (hD' : Function.Surjective (heightLinearization J' hh' Φ' 0 ξ'))
    (hker' : Module.finrank ℝ (heightLinearization J' hh' Φ' 0 ξ').ker = 1)
    (P : RectangleW d hh ≃L[ℝ] RectangleW d hh') (Q : RectangleE d h ≃L[ℝ] RectangleE d h')
    {Δ : RectangleW d hh'}
    (hcor : ∀ t η, Q (heightLinearization J hh Φ 0 ξ (t, η)) =
      heightLinearization J' hh' Φ' 0 ξ' (κ * t, P η + t • Δ))
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hturn : ∀ g : RectangleBorder d hh,
      IsRectangleFraming g (sliceLinearization J hh Φ 0 ξ) →
      o' h' hh' Φ' 0 ξ' ((operatorEquiv P Q).push g) = σ * o h hh Φ 0 ξ g)
    (hcoord : ∀ α' p₁, p₁ ∈ interior strip → ∀ (ℓ' : (Fin d → ℂ) →L[ℝ] ℝ)
      (γ : ℝ → ℝ × RectangleW d hh) (t : ℝ) (η : RectangleW d hh) (s₀ : ℝ),
      HasDerivAt γ (t, η) s₀ → γ s₀ = (0, ξ) →
      ∃ (G : ℝ → ℝ) (m : ℝ), HasDerivAt G m s₀ ∧
        (∀ᶠ s in 𝓝 s₀, ∀ w : N, IsRectangleReading a b c e J w.1 hh Φ Ψ (γ s).1 (γ s).2 →
          rectangleCoordinate h' Ψ' α' p₁ ℓ' (f w).1 = G s) ∧
        (t = 0 → m = ℓ' (Punctured.rep (P η) p₁))) :
    ∃ cc ∈ positiveRectangleCoordinates a b c e J M o,
      ∃ cd ∈ positiveRectangleCoordinates a' b' c' e' J' M' o',
        inclusion hN u ∈ cc.1 ∧ f u ∈ cd.1 ∧ ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V,
          cd.2 (f a) < cd.2 (f b) ↔
            ((σ * (SignType.sign κ : ℤ) : ℤ) : ℝ) * cc.2 (inclusion hN a) <
              ((σ * (SignType.sign κ : ℤ) : ℤ) : ℝ) * cc.2 (inclusion hN b) := by
  have : Module.Free ℝ (heightLinearization J hh Φ 0 ξ).ker := Module.Free.of_divisionRing ℝ _
  have : Module.Free ℝ (heightLinearization J' hh' Φ' 0 ξ').ker :=
    Module.Free.of_divisionRing ℝ _
  obtain ⟨⟨n, hn⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hker
  obtain ⟨α, p₀, ℓ, hp₀, hfr, hs⟩ := exists_interior_sign_one (u := inclusion hN u) ho hr hD hn
    (fun h0 => hne (Subtype.ext h0))
    fun w hw => (hspan ⟨w, hw⟩).imp fun _ h => congrArg Subtype.val h
  obtain ⟨⟨n', hn'⟩, hne', hspan'⟩ := finrank_eq_one_iff'.1 hker'
  obtain ⟨α', p₁, ℓ', hp₁, hfr', hs'⟩ := exists_interior_sign_one (u := f u) ho' hr' hD' hn'
    (fun h0 => hne' (Subtype.ext h0))
    fun w hw => (hspan' ⟨w, hw⟩).imp fun _ h => congrArg Subtype.val h
  obtain ⟨χ₀, hχ₀⟩ := hM (inclusion hN u)
  obtain ⟨χ', hχ'⟩ := hM' (f u)
  obtain ⟨cc, hcc, hucc, ecc⟩ :=
    hS.exists_positiveRectangleCoordinate_of_sign ho χ₀ hχ₀ hr hp₀ hfr hs
  obtain ⟨cd, hcd, hucd, ecd⟩ :=
    hS'.exists_positiveRectangleCoordinate_of_sign ho' χ' hχ' hr' hp₁ hfr' hs'
  have : Nonempty N := ⟨u⟩
  obtain ⟨V, hV, hord⟩ := (hS.mono hN).exists_nhds_order_of_correspondence hS' ho' f hf hfi hκ hφ
    hheight ((hopen.toOpenPartialHomeomorph _).trans χ₀) (u := u) ⟨trivial, hχ₀⟩ hr hr' P Q hcor hσ
    hturn (mem_rectangleStrip_of_interior hp₀) (mem_rectangleStrip_of_interior hp₁)
    (hcoord α' p₁ hp₁ ℓ') hfr hfr' hs hs'
  refine ⟨cc, hcc, cd, hcd, hucc, hucd, V, hV, fun a ha b hb => ?_⟩
  rw [ecc, ecd]
  exact hord a ha b hb

end FloerTheory.RectangleSigns

end
