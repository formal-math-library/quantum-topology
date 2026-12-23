/-
The positive unit normal field of an oriented surface with several components.
-/
import Canon.Lemmas.Knot.SeifertNormal

/-!
# The normal field of an oriented surface with several components

Let `F` be a smooth surface in `ℝ³` whose boundary is a link `L`, and let `ν` and `ν'` be two
fields of unit vectors, continuous on `F`, that are orthogonal to the curves of `F` and satisfy
the determinant rule at the points of the link.  At a point of `F` whose connected component in
`F` meets the link, the two fields agree
(`Knot.normal_eq_of_orientedSurface_of_inter_nonempty`): they agree at the point of the link, are
equal or opposite everywhere, and the sign is constant on the component.  The surface need not
be connected.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- **The positive normal field is determined on every component that meets the link.**  Let
`F` be a smooth surface in `ℝ³` with boundary curve the link `L`, and let `ν`, `ν'` be vector
fields, continuous on `F`, that have length one at the points of `F`, are orthogonal there to
the velocity `w` of every curve that starts at time `0` and stays in `F`, and satisfy
`det (w, ν, L_i'(t)) ≥ 0`, respectively `det (w, ν', L_i'(t)) ≥ 0`, whenever such a curve starts
at the point `L i t`.  Then `ν` and `ν'` agree at every point `p` of `F` whose connected
component in `F` contains a point of the link. -/
theorem normal_eq_of_orientedSurface_of_inter_nonempty {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p)
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν : ContinuousOn ν F) (hν' : ContinuousOn ν' F)
    (h1 : ∀ p ∈ F, ‖ν p‖ = 1) (h1' : ∀ p ∈ F, ‖ν' p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L i t →
          0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    (ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν' (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L i t →
          0 ≤ (Matrix.of ![w.ofLp, (ν' (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F)
    (hq : (connectedComponentIn F p ∩ L.carrier).Nonempty) : ν p = ν' p := by
  -- at every point of the surface the two normals are equal or opposite
  have hdich : ∀ q ∈ F, ν' q = ν q ∨ ν' q = -ν q := by
    intro q hq
    have hchart : IsSurfaceAt F q ∨ IsSurfaceWithEdgeAt F L.carrier q := by
      by_cases hqL : q ∈ L.carrier
      · exact Or.inr (hedge q hqL)
      · exact Or.inl (hint q ⟨hq, hqL⟩)
    refine normal_eq_or_eq_neg hq hchart (h1 q hq) (h1' q hq) (fun γ w hγ h0 hd => ?_)
      (fun γ w hγ h0 hd => ?_)
    · have h := (ho γ w hγ hd).1
      rwa [h0] at h
    · have h := (ho' γ w hγ hd).1
      rwa [h0] at h
  have hsign : ∀ q ∈ F, inner ℝ (ν q) (ν' q) = (1 : ℝ) ∨ inner ℝ (ν q) (ν' q) = (-1 : ℝ) := by
    intro q hq
    rcases hdich q hq with h | h
    · left
      rw [h, real_inner_self_eq_norm_sq, h1 q hq]
      norm_num
    · right
      rw [h, inner_neg_right, real_inner_self_eq_norm_sq, h1 q hq]
      norm_num
  -- they are equal at a point of the link in the component of `p`
  obtain ⟨q₀, hq₀C, hq₀L⟩ := hq
  obtain ⟨i₀, t₀, rfl⟩ := Set.mem_iUnion.1 hq₀L
  have hp₀ : L i₀ t₀ ∈ F := connectedComponentIn_subset F p hq₀C
  have heq₀ : ν' (L i₀ t₀) = ν (L i₀ t₀) := by
    have hcC : ∀ t, L i₀ t ∈ L.carrier := fun t => Set.mem_iUnion.2 ⟨i₀, t, rfl⟩
    refine normal_eq_of_edge (F := F) (c := L i₀) (ℓ := deriv (L i₀) t₀) (t₀ := t₀) hcC
      (((L.contDiff i₀).differentiable (by simp)).differentiableAt.hasDerivAt)
      (L.deriv_ne_zero i₀ t₀) (hedge _ hq₀L) (h1 _ hp₀) (h1' _ hp₀)
      (fun γ w hγ h0 hd => ?_) (fun γ w hγ h0 hd => ?_)
    · have h := ho γ w hγ hd
      have h2 := h.2 i₀ t₀ h0
      rw [h0] at h h2
      exact ⟨h.1, h2⟩
    · have h := ho' γ w hγ hd
      have h2 := h.2 i₀ t₀ h0
      rw [h0] at h h2
      exact ⟨h.1, h2⟩
  have hs₀ : inner ℝ (ν (L i₀ t₀)) (ν' (L i₀ t₀)) = (1 : ℝ) := by
    rw [heq₀, real_inner_self_eq_norm_sq, h1 _ hp₀]
    norm_num
  -- the sign is constant on the component of `p`
  have hs : inner ℝ (ν p) (ν' p) = (1 : ℝ) := by
    rcases hsign p hp with h | h
    · exact h
    · exfalso
      have hcont : ContinuousOn (fun q => inner ℝ (ν q) (ν' q)) (connectedComponentIn F p) :=
        (hν.inner hν').mono (connectedComponentIn_subset F p)
      have hIcc := isPreconnected_connectedComponentIn.intermediate_value
        (mem_connectedComponentIn hp) hq₀C hcont
      rw [h, hs₀] at hIcc
      obtain ⟨q, hq, hq0⟩ := hIcc (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from
        ⟨by norm_num, by norm_num⟩)
      have hq0' : inner ℝ (ν q) (ν' q) = (0 : ℝ) := hq0
      rcases hsign q (connectedComponentIn_subset F p hq) with h' | h' <;> rw [h'] at hq0' <;>
        norm_num at hq0'
  rcases hdich p hp with h | h
  · exact h.symm
  · exfalso
    rw [h, inner_neg_right, real_inner_self_eq_norm_sq, h1 p hp] at hs
    norm_num at hs

end Knot
