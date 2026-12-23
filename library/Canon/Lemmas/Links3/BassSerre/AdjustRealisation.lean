/-
Realisations of a graph of groups over a maximal tree.
-/
import Canon.Lemmas.Links3.BassSerre.ExistsLift
import Canon.Published3.BassSerre.Realisation

/-!
# Realisations over a maximal tree

* `Published3.BassSerre.Realisation.adjust`: other representatives of the vertices.
* `Published3.BassSerre.Realisation.nonempty_of_isMaximalTree`: a realisation can be changed to one
  for which the chosen edges over a maximal tree go from a chosen vertex to a chosen vertex.
-/

universe u

namespace Published3.BassSerre.Realisation

variable {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E} {G V : Type*} [Group G] [MulAction G V]
  {X : SimpleGraph V}

/-- Other representatives of the vertices. -/
def adjust (R : Realisation Γ ∅ G X) (p : Γ.V → G)
    (hp : ∀ e ∈ T, p (Γ.head e) = p (Γ.tail e) * R.γ e) : Realisation Γ T G X where
  toQuotientLift := R.toQuotientLift.adjust p hp
  vertexIso v := (R.vertexIso v).trans (MulAction.stabilizerEquivStabilizer rfl)
  mem_range_α e g := by
    rw [R.mem_range_α]
    show _ ↔ (p (Γ.tail e) * R.vertexIso _ g * (p (Γ.tail e))⁻¹) •
      (p (Γ.tail e) * R.γ e * (p (Γ.head e))⁻¹) • p (Γ.head e) • R.vertex (Γ.head e) =
      (p (Γ.tail e) * R.γ e * (p (Γ.head e))⁻¹) • p (Γ.head e) • R.vertex (Γ.head e)
    simp [mul_smul]
  map_ω e c := by
    show p (Γ.head e) * R.vertexIso _ (Γ.ω e c) * (p (Γ.head e))⁻¹ =
      (p (Γ.tail e) * R.γ e * (p (Γ.head e))⁻¹)⁻¹ *
        (p (Γ.tail e) * R.vertexIso _ (Γ.α e c) * (p (Γ.tail e))⁻¹) *
        (p (Γ.tail e) * R.γ e * (p (Γ.head e))⁻¹)
    rw [R.map_ω]
    simp [mul_assoc]

/-- A realisation can be changed to one for which the chosen edges over a maximal tree go from a
chosen vertex to a chosen vertex. -/
theorem nonempty_of_isMaximalTree (R : Realisation Γ ∅ G X)
    (hT : IsMaximalTree Γ.tail Γ.head T) : Nonempty (Realisation Γ T G X) := by
  obtain ⟨v⟩ := Γ.nonempty
  obtain ⟨p, -, hp⟩ := hT.exists_potential R.γ v
  exact ⟨R.adjust p hp⟩

end Published3.BassSerre.Realisation
