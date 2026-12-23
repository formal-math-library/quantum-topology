import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.TruncatedCusp

/-!
# The horoballs of the model of a rank two cusp

In the orbit space of hyperbolic 3-space by a lattice of translations, every horizontal plane
bounds a horoball that covers the cusp.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- In the orbit space of hyperbolic 3-space by the translations by `m w₁ + n w₂`, with `m` and `n`
integers, the closed horoball of height `a` about the point at infinity covers the cusp. -/
theorem isCuspHoroball_cuspModel {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) {a : ℝ}
    (ha : 0 < a) : (cuspModel w₁ w₂ h).IsCuspHoroball (dilationMatrix a ha) := by
  have hhor : closedHoroball (dilationMatrix a ha) = {p : UpperHalfSpace | a ≤ p.t} :=
    image_dilationMatrix_smul a ha
  have himg : ∀ γ ∈ (cuspModel w₁ w₂ h).Γ,
      γ '' closedHoroball (dilationMatrix a ha) = closedHoroball (dilationMatrix a ha) := by
    intro γ hγ
    rw [hhor]
    exact image_setOf_le_t_of_forall_t_eq γ (fun p => cuspModel_apply_t hγ p) a
  exact ⟨fun γ hγ => Or.inl (himg γ hγ), translation w₁, translation w₂, w₁ / a, w₂ / a,
    fun p => translation_dilationMatrix_smul a ha w₁ p,
    fun p => translation_dilationMatrix_smul a ha w₂ p,
    linearIndependent_pair_div h ha.ne', fun γ => ⟨fun hγ => hγ.1, fun hγ => ⟨hγ, himg γ hγ⟩⟩⟩

end Published3.Hyperbolic
