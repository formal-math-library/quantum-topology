/-
Instanton homology modulo two of a slice which is cut along a sphere and glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.DualTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Sides
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Independence
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.KeptSlice
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Proofs.OfCrossing
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Symmetry
import Canon.Lemmas.FurtherProofs.WebHomology.RingSlice
import Canon.Lemmas.FurtherProofs.WebHomology.Visible

/-!
# Homology of crossings

A closed orbifold with instanton homology modulo two is cut along a two-sphere with three cone
points of order two, and glued crosswise to a closed orbifold with one generator.  Then the result
has instanton homology modulo two.

## Main result

* `FurtherProofs.WebHomology.HasHomology.of_isCrossing`
-/

open scoped Manifold ContDiff Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace Orbifold.Join

/-- **Crossings have homology.**  The sphere does not separate the first part, and it is the
boundary of the set `D` in the second part. -/
theorem HasHomology.of_isCrossing {N C Y : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [OrbifoldSpace (𝓡 3) N] [IsNearlyDouble (𝓡 3) N] [TopologicalSpace C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C] [OrbifoldSpace (𝓡 3) C] [IsNearlyDouble (𝓡 3) C]
    {TN : MetricFrame (𝓡 3) N 3} {FN : QuaternionBundle TN} {TC : MetricFrame (𝓡 3) C 3}
    {FC : QuaternionBundle TC} (h : HasHomology FN)
    (hN : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N))ᶜ)
    (hC : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) C))ᶜ)
    -- the crossing
    {TS : MetricFrame (𝓡 2) Turnover 2} {G : QuaternionBundle TS}
    (hG : ∀ z : ℝ × Turnover, (lift z.2 : Cover (𝓡 2) Turnover) ∉ regular →
      G.cylinder.IsTwistedAt z) {ξ : Turnover → ℍ[ℝ]} (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T}
    {u : Bool → OpenPartialHomeomorph (ℝ × Turnover) Y}
    {v : Bool → OpenPartialHomeomorph (ℝ × Turnover) C} {Ψ : Y ≃ C} (hΨ : IsCrossing G F FC u v Ψ)
    -- the two parts
    {B : ModTwoSlice} (hB : Nonempty (Unique B.Generator)) {y : N → Y}
    {m : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {z : B.datum.Slice → Y} {n : B.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hy : ∀ x, FN.IsCoveredAt F.toMetricBundle y m x) (hm : ∀ x p q, m x (p * q) = m x p * m x q)
    (hz : ∀ x, B.datum.bundle.IsCoveredAt F.toMetricBundle z n x)
    (hn : ∀ x p q, n x (p * q) = n x p * n x q) (hyz : Bijective (Sum.elim y z))
    (hu : ∀ p, u false p ∈ range y) (hu' : ∀ p, u true p ∈ range z)
    -- the surface separates the second part only
    (hc : IsPreconnected {x | ∀ p, u false p = y x → 1 < |p.1|}) {D : Set Y} (hD : IsOpen D)
    (hD' : IsOpen {x | x ∉ D ∧ ∀ s, u true (0, s) ≠ x}) (huD : ∀ t s, u true (t, s) ∈ D ↔ 0 < t)
    -- irreducible connections
    {R : Set N} (hR : IsOpen R) (hR' : IsPreconnected R) (hR0 : R.Nonempty)
    (hRu : ∀ x ∈ R, ∀ p, u false p ≠ y x)
    (hirr : ∀ a, FN.IsConnection a → FN.IsIrreducibleOver R a) {R' : Set C} (hRC : IsOpen R')
    (hRC' : IsPreconnected R') (hRC0 : R'.Nonempty)
    (hirr' : ∀ a, FC.IsConnection a → FC.IsIrreducibleOver R' a) : HasHomology FC := by
  obtain ⟨Y₀, j₀, hj, hj', hY₀, hex⟩ := h
  let N' : SliceDatum (𝓡 3) := { Slice := N, frame := TN, bundle := FN, term := 0 }
  let C' : SliceDatum (𝓡 3) := { Slice := C, frame := TC, bundle := FC, term := 0 }
  have : ConnectedSpace N'.Slice := ‹ConnectedSpace N›
  have : ConnectedSpace C'.Slice := ‹ConnectedSpace C›
  have hs := hΨ.isPair.source_eq
  have hξ' : G.IsSmooth (-ξ) := hξ.neg
  have h1' : ∀ s, ‖(-ξ) s‖ = 1 ∧ ((-ξ) s).re = 0 := fun s => by simpa using h1 s
  have : ConnectedSpace Turnover := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 zero_le_one)
  -- the data over the first part
  obtain ⟨U, b, hU, hUy⟩ := exists_isTurn_dual (hs false) (hΨ.agreesAlong false) hξ' h1' hy hm
  obtain ⟨A, hA, hA₂, hAs, -⟩ := N'.exists_isRegularModTwo hN hR hR' hR0
    (fun a ha => hirr a ha.1) (Γ := Unit) (U := fun _ => U) (b := fun _ => b) (fun _ => hU)
    fun _ x hx => by
      have h2 : collarRotor (u false) (-ξ) (y x) = 1 := if_neg fun h2 => by
        obtain ⟨p, -, hp⟩ := (u false).image_source_eq_target.ge h2
        exact hRu x hx p hp
      ext1 q
      apply (m x).injective
      rw [hUy, h2]
      simp
  let a : hA.slice.datum.Symmetries Unit := ⟨fun _ => U, fun _ => b, fun _ => hU, hAs⟩
  -- the data over the second part
  obtain ⟨b', hb'⟩ := exists_symmetries_dual (N := B.datum) (hs true) (hΨ.agreesAlong true) hξ h1 hz
    hn hD hD' huD
  -- the data over the crossing
  by_contra hex'
  obtain ⟨A', hA', -⟩ := C'.exists_isRegularModTwo hC hRC hRC' hRC0 (fun a ha => hirr' a ha.1)
    (Γ := Empty) (U := fun g => g.elim) (b := fun g => g.elim) (fun g => g.elim) fun g => g.elim
  have hex'' : hA'.slice.IsExact := by
    by_contra h2
    exact hex' ⟨hA'.slice, .refl _, rfl, rfl, .refl _, h2⟩
  obtain ⟨K, k, l, κ, hk, hκ, hκD, hK, hK₂⟩ := Turnover.exists_isRing hG hξ h1
  have h3 : hA.slice.IsExact := by
    refine hex''.of_isCrossing hΨ hξ h1 (A := hA.slice) (B := B) (K := K) (y := y) (m := m)
      (z := z) (n := n) (y' := id) (m' := fun _ => .refl ℝ _) (k := k) (l := l) ⟨?_, ?_, ?_⟩
      ⟨?_, ?_, ?_⟩ hk hu hu' a hUy (a.detects_of_areClosed hN fun _ _ => ?_)
      (fun s => SliceDatum.Symmetries.perm_ne a ?_ s) b' hb' κ hκ hκD hA₂ hB hK hK₂
    · exact Sum.rec (fun _ => hy) fun _ => hz
    · exact Sum.rec (fun _ => hm) fun _ => hn
    · refine ⟨?_, fun p => ?_⟩
      · rintro ⟨_ | _, x⟩ ⟨_ | _, x'⟩ hx
        · obtain ⟨⟩ := @hyz.1 (.inl x) (.inl x') hx
          rfl
        · cases @hyz.1 (.inl x) (.inr x') hx
        · cases @hyz.1 (.inr x) (.inl x') hx
        · obtain ⟨⟩ := @hyz.1 (.inr x) (.inr x') hx
          rfl
      · obtain ⟨x | x, hx⟩ := hyz.2 p
        exacts [⟨⟨.inl (), x⟩, hx⟩, ⟨⟨.inr (), x⟩, hx⟩]
    · exact fun _ _ =>
        ((MetricBundle.AgreesAlong.refl FC.toMetricBundle).agreesAt trivial).isCoveredAt
    · exact fun _ _ _ _ => rfl
    · exact (Equiv.uniqueSigma fun _ : Unit => C).bijective
    · obtain ⟨v, hv, h⟩ := exists_mem_gaugeGroup_dual (hs false) (hΨ.agreesAlong false) hξ' h1' hy
        hm hUy
      exact ⟨v, hv, .inl h⟩
    · exact not_isInner_dual (N := N') (hs false) (hΨ.agreesAlong false) hξ' h1' hy hm
        (fun x x' hx => Sum.inl_injective (hyz.1 hx)) hu hc hU hUy
  exact hex (h3.of_isCovered (φ := j₀.symm) hj' hj hY₀.symm.isPositive (fun _ _ _ => rfl)
    hY₀.symm.isCovered)

end FurtherProofs.WebHomology
