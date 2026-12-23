/-
Framings of the base point of singular instanton homology.
-/
import Canon.InstantonFloer.CobordismMap
import Canon.Lemmas.FurtherProofs.SingularSigns.OfficialSigns

/-!
# Framings of base points

The operator which orients a connection of a link with an arc is a Fredholm operator over the
orbifold of the link, so it has framings.

## Main result

* `SingularInstanton.AuxData.nonempty_baseFramings`: **the base point has framings**.
-/

namespace SingularInstanton

/-- **The base point has framings** for tame auxiliary data. -/
theorem AuxData.nonempty_baseFramings {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) (J : TangentField Γ.link) :
    (baseFramings a J).Nonempty := by
  obtain ⟨σ, hσ, b, hb⟩ := a.exists_hasFramingSigns ha J
  obtain ⟨o, ho, hb⟩ := hσ.exists_mem_orientations hb
  exact ⟨b, o, ⟨ho, .inr fun _ _ _ => rfl⟩, hb⟩

end SingularInstanton
