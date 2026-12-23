/-
The composite of the maps of two bordisms whose union contains a line of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LateEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.OnCircuit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LatitudeOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.NeckSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.JoinedImages

/-!
# Composites in a surgery triangle

Two bordisms follow each other in the closed four-manifold of a surgery triangle, and their union
contains a line of the projective plane.  The reflection in this line is a homotopy from the
composite of their maps to zero, up to a factor.

## Main result

* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.eventually_exists_nullHomotopy`: **composites
  are homotopic to zero**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold Function
open Kirby (ProjectivePlane)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.IsTriangle.IsBundle

open Circuit Bordism Join QuaternionBundle.Ends

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T} (hF : h.IsBundle F) {i : Fin 3}
  {A B C : FloerSlice} {L : Bordism (fun _ : Unit => A) fun _ : Unit => B}
  {R : Bordism (fun _ : Unit => B) fun _ : Unit => C}
  {X : Bordism (fun _ : Unit => A) fun _ : Unit => C} {U U₁ U₂ : Set (Circuit hτ)}
  {e : Unit → OpenPartialHomeomorph (ℝ × A.Space) (Circuit hτ)}
  {c : Unit → OpenPartialHomeomorph (ℝ × B.Space) (Circuit hτ)}
  {e' : Unit → OpenPartialHomeomorph (ℝ × C.Space) (Circuit hτ)}
  {j : OpenPartialHomeomorph X.Space (Circuit hτ)} {j₁ : OpenPartialHomeomorph L.Space (Circuit hτ)}
  {j₂ : OpenPartialHomeomorph R.Space (Circuit hτ)} {o₀ : ∀ N : FloerSlice, N.datum.Signs}
  {r r' r₁ r₁' r₂ r₂' : Unit → ℕ}
include hF

/-- **The composite of the maps of two bordisms** is homotopic to zero if their union contains a
line of the plane. -/
theorem eventually_exists_nullHomotopy [Nonempty L.Space] [Nonempty R.Space]
    (hX : X.IsEmbedded F U e e' j) (hL : L.IsEmbedded F U₁ e (fun k => lateEnd (c k)) j₁)
    (hR : R.IsEmbedded F U₂ (fun k => earlyEnd (c k)) e' j₂) (hLR : AreAdjacent F c U₁ U₂ U)
    (hi : ∀ q : planePart, share i q = 0 → plane hτ q ∈ U)
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    (hσ : ∀ (m : X.Model) (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ r r')) :
    ∀ᶠ ρ in atTop, ∀ (m₁ : L.Model) (m₂ : R.Model), m₁.HasLateEnds ρ → m₂.HasLateEnds ρ →
      ∀ {Q₁ : Perturbation m₁.bundle} {Q₂ : Perturbation m₂.bundle}
        (σ₁ : SignSystem m₁.ends Q₁ o₀ r₁ r₁') (σ₂ : SignSystem m₂.ends Q₂ o₀ r₂ r₂') {ρ₁ : ℝ},
        0 < ρ₁ → (1, Q₁.toFun) ∈ m₁.ends.lateData ρ₁ → (1, Q₂.toFun) ∈ m₂.ends.lateData ρ₁ →
        ∀ {p₁ : Family m₁.bundle Unit} {p₂ : Family m₂.bundle Unit}
          (h₁ : p₁.IsRegularIn m₁.ends Q₁ (m₁.ends.cylindricalData ρ₁) 0)
          (h₂ : p₂.IsRegularIn m₂.ends Q₂ (m₂.ends.cylindricalData ρ₁) 0),
          ∃ (g : (A.Generator →₀ ℂ) →ₗ[ℂ] C.Generator →₀ ℂ) (a : ℂ), a ≠ 0 ∧
            C.orientation.differential ∘ₗ g + g ∘ₗ A.orientation.differential =
              a • (Entries.chainMap fun x y => (σ₂.number h₂.toIsOver univ (limits x y) : ℂ)) ∘ₗ
                Entries.chainMap fun x y => (σ₁.number h₁.toIsOver univ (limits x y) : ℂ) := by
  have hUo : IsOpen U := hX.target_eq ▸ j.open_target
  obtain ⟨b, hb, hb1, hb2⟩ := ((hF.eventually_exists_isReflectionOn (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    (M := X.Space) isOriented_latitudeFrame i).and (eventually_isCompact_nearLine hUo hi)).exists
  filter_upwards [eventually_time_nonpos (hX.isCompact_preimage hb1 hb2), eventually_ge_atTop 0]
    with ρ h1 hρ m₁ m₂ hm₁ hm₂ Q₁ Q₂ σ₁ σ₂ ρ₁ hρ₁ hQ₁ hQ₂ p₁ p₂ hp₁ hp₂
  obtain ⟨s, hs⟩ := m₁.ends.outgoing.isEndSystem.exists_isEndTime .inl
  obtain ⟨s', hs'⟩ := m₂.ends.outgoing.swap.isEndSystem.exists_isEndTime .inl
  obtain ⟨m, Y, hY, hY', hl, hr⟩ := hX.exists_joinsEnds hL hR hLR m₁ m₂ hs hs' one_pos
  have hm := h1 m (hm₁.joined hm₂ hρ hX hL hR hY' hl hr)
  -- the reflection
  have h2 := m.agreesAlong.symm.trans hX.agreesAlong
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h2
  obtain ⟨u, V, hC, hu, -, hsu⟩ := hb (hX.target_eq ▸ hb2) h2.isPositive (fun _ _ _ => rfl)
    h2.isCovered
  -- a late term, and signs
  obtain ⟨Q, hQR, hQl, hQ, hQ'⟩ := m.ends.exists_isLate hρ₁
  obtain ⟨σ⟩ := hσ m Q
  have hl : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨χ, hχ, hχ'⟩ := exists_isNeckSign hY hY' ⟨0, 1, le_rfl, one_pos, by norm_num⟩
    (fun n : ℕ => n.cast_nonneg) σ σ₁ σ₂ m.ends.isReindexed_swap_outgoing
    m₁.ends.isReindexed_outgoing m₂.ends.isReindexed_swap_outgoing hl (by simp) (by simp) (by simp)
    hρ₁ hQR hQl hQ'
  obtain ⟨n, -, -, -, u, v, -, -, -, -, h8⟩ := (eventually_exists_isJoinedAt_image hχ' hl (by simp)
    (by simp) (by simp) (fun _ => m.exists_time_pos) (fun _ => m₁.exists_time_pos)
    (fun _ => m₂.exists_time_pos) hρ₁ hQR hQl hQ hQ' ho₀ hC (fun x hx => hm x hx.2) hu hsu hQ₁ hQ₂
    hp₁ hp₂).exists
  refine ⟨_, _, ?_, h8⟩
  have h9 : χ n * homotopySign Unit ≠ 0 := left_ne_zero_of_mul (b := χ n * homotopySign Unit)
    (by rw [mul_mul_mul_comm, hχ, homotopySign_mul_self]; simp)
  rw [mul_left_comm]
  exact mul_ne_zero (by norm_num) (mod_cast h9)

end FurtherProofs.InstantonKnot.IsTriangle.IsBundle
