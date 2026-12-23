import Canon.Lemmas.FurtherTheory.PointDefects.Raise
import Canon.Lemmas.DefectTQFT.Bord.Suspension

/-!
# Suspensions of modelled vertices

* `FurtherTheory.PointDefects.isModelledAt_of_cones`: a vertex whose link consists of an incoming
  and an outgoing cone on the link of a modelled vertex is modelled, in every shift.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory.PointDefects

/-- A vertex whose link consists of an incoming and an outgoing end cone on the link of the vertex
`v` of a complex modelled on defect data, glued along it, is modelled on them, in every shift. -/
theorem isModelledAt_of_cones {n c : ℕ} {D : DefectData.{u} n}
    {K : StratifiedComplex D.Label (c + 1)} (hK : ∀ v ∈ K.vertices, IsModelledAt D.adjacency K v)
    {v : ℕ} (hv : v ∈ K.vertices) (P : StratifiedComplex D.Label c) (w : ℕ)
    (hlab : P.label {w} = K.label {v}) (K₁ K₂ : StratifiedComplex D.Label (c + 1))
    (h₁ : Sub K₁ (P.link w)) (h₂ : Sub K₂ (P.link w))
    (hcov : (P.link w).faces ⊆ K₁.faces ∪ K₂.faces) (f : ℕ → ℕ)
    (hcap : ∀ s ∈ K₁.faces, s ∈ K₂.faces → ∃ t ∈ (K.link v).faces, t.image f = s)
    (e₁ : EquivalentRel (K.link v).faces (K₁, f) (K.endCone v (-1), (· + 1)))
    (e₂ : EquivalentRel (K.link v).faces (K₂, f) (K.endCone v 1, (· + 1))) :
    IsModelledAt D.adjacency P w := by
  induction c generalizing n with
  | zero =>
    exact isModelledAt_of_link_cones (M := ⟨K, hK⟩) hv P w hlab K₁ K₂ h₁ h₂ hcov f hcap e₁ e₂
  | succ c ih =>
    rcases n with _ | n
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
      have h := K.card_le hx
      have := x.1.isLt
      rw [card_singleton] at h
      omega
    obtain ⟨K, rfl⟩ := exists_raise_eq K
    obtain ⟨P, rfl⟩ := exists_raise_eq P
    obtain ⟨K₁, rfl⟩ := exists_raise_eq K₁
    obtain ⟨K₂, rfl⟩ := exists_raise_eq K₂
    rw [link_raise] at h₁ h₂ hcov e₁ e₂ hcap
    rw [endCone_raise] at e₁ e₂
    simp only [faces_raise] at hcov hcap e₁ e₂
    exact isModelledAt_tail_iff.1 (ih (D := tail D)
      (fun u hu => isModelledAt_tail_iff.2 (hK u (faces_raise.superset hu))) (faces_raise.subset hv)
      P (Option.map_injective raiseLabel_injective hlab) K₁ K₂ (sub_of_raise h₁) (sub_of_raise h₂)
      hcov hcap (equivalentRel_of_raise e₁) (equivalentRel_of_raise e₂))

end FurtherTheory.PointDefects

end
