/-
Connected halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Spectrum
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.ConnectedTori
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClampedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HoledHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumHalf

/-!
# Connected halves

A connected half remains connected if its neck is cut off at some time.  The disjoint union of two
connected halves hangs together as soon as a point of one half is joined to a point of the other
one.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.isConnected_restrict`
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.eq_univ_of_isClopen`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace TwistedHalf

section Restrict

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **A connected half up to a time on its neck is connected.** -/
theorem isConnected_restrict (L : TwistedHalf f A c) (hL : L.toPiece.IsConnected)
    {r : ℝ} (hr : 0 < r) {U : Opens L.toPiece}
    (hU : (U : Set L.toPiece) = {x | L.neckTime x < r})
    (hUg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) : (L.toPiece.restrict U hUg).IsConnected := by
  have hmem : ∀ x : L.toPiece, x ∈ U ↔ L.neckTime x < r := fun x => Set.ext_iff.1 hU x
  intro V hV hVg hv
  obtain ⟨v, hv⟩ : ∃ v : U, v ∈ V := hv
  refine eq_univ_of_forall fun w : U => ?_
  set t := max (r / 2) (max (L.neckTime v) (L.neckTime w))
  have ht : 0 < t := lt_max_of_lt_left (half_pos hr)
  have htr : t < r := max_lt (half_lt_self hr) (max_lt ((hmem _).1 v.2) ((hmem _).1 w.2))
  let ρ : L.toPiece → U := fun x => ⟨L.pushNeck t x, (hmem _).2
    ((L.neckTime_pushNeck ht x).trans_lt ((min_le_right _ _).trans_lt htr))⟩
  have h1 : ∀ u : U, L.neckTime u ≤ t → ρ u = u := fun u hu => Subtype.ext (L.pushNeck_of_le hu)
  have h2 : ρ ⁻¹' V = univ := by
    refine hL _ (hV.preimage ((L.continuous_pushNeck ht).subtype_mk _)) (fun g x hx => ?_) ⟨v, ?_⟩
    · have h3 : ρ (g • x) = (⟨g • L.pushNeck t x, hUg g _ (ρ x).2⟩ : U) :=
        Subtype.ext (L.pushNeck_smul ht g x)
      change ρ (g • x) ∈ V
      rw [h3]
      exact hVg g _ hx
    · change ρ v ∈ V
      rwa [h1 v ((le_max_left _ _).trans (le_max_right _ _))]
  have h3 : ρ w ∈ V := (Set.ext_iff.1 h2 w).2 (mem_univ _)
  rwa [h1 w ((le_max_right _ _).trans (le_max_right _ _))] at h3

end Restrict

section Sum

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {K : Bool → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]} {L : TwistedHalf f A c}
  {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N} {j : ∀ a, (M a).toPiece → L.toPiece}

/-- **Two connected halves hang together** if a point of one half is joined to a point of the other
one. -/
theorem IsSum.eq_univ_of_isClopen (h : L.IsSum M φ j) (hM : ∀ a, (M a).toPiece.IsConnected)
    {U : Set L.toPiece} (hU : IsClopen U) (hUg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U)
    (hne : U.Nonempty) {x : (M false).toPiece} {x' : (M true).toPiece}
    (hx : j false x ∈ U ↔ j true x' ∈ U) : U = univ := by
  have h1 (a) (hne : (j a ⁻¹' U).Nonempty) : j a ⁻¹' U = univ :=
    hM a _ (hU.preimage (h.isEmbedding a).contMDiff.continuous) (fun g y hy => by
      rw [mem_preimage, (h.isEmbedding a).map_smul]
      exact hUg g _ hy) hne
  have h2 : ∀ a, j a ⁻¹' U = univ := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨⟨a, z⟩, rfl⟩ := h.bijective.2 y
    have h3 := h1 a ⟨z, hy⟩
    cases a
    · exact Bool.forall_bool.2 ⟨h3, h1 true ⟨x', hx.1 (h3.superset (mem_univ x))⟩⟩
    · exact Bool.forall_bool.2 ⟨h1 false ⟨x, hx.2 (h3.superset (mem_univ x'))⟩, h3⟩
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨⟨a, z⟩, rfl⟩ := h.bijective.2 y
  exact (h2 a).superset (mem_univ z)

end Sum

end TwistedHalf

end FurtherProofs.PropertyP
