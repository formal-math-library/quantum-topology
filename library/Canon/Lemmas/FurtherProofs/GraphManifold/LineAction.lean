/-
Left orders and homeomorphisms of the line, without a central element.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.DynamicalRealisation
import Mathlib.Algebra.Order.Group.End

/-!
# Countable groups with a left order act on the line

The automorphisms of a countable dense order without ends extend to the line, compatibly with
products, and a countable group with a left order acts on such an order.

## Main results

* `exists_monoidHom_orderIso`: automorphisms extend to the line.
* `exists_orderIso_of_isPositiveCone`: a countable group with a left order acts on the line so that
  some point is moved up by all positive elements.
-/

open Set Function

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The automorphisms of an order with a dense coordinate extend to the line. -/
theorem exists_monoidHom_orderIso {S : Type*} [LinearOrder S] {j : S → ℝ} (hj : StrictMono j)
    (hd : DenseRange j) : ∃ E : (S ≃o S) →* (ℝ ≃o ℝ), ∀ τ s, E τ (j s) = j (τ s) := by
  choose F hF hFj using exists_monotone_lift hj hd
  have huniq : ∀ (τ : S ≃o S) (u : ℝ → ℝ), Monotone u → (∀ s, u (j s) = j (τ s)) → u = F τ :=
    fun τ u hu h => eq_of_monotone hu (hF τ) (fun s => (h s).trans (hFj τ s).symm) (by
      simp only [h]
      exact (congrArg Dense (τ.surjective.range_comp j)).mpr hd)
  have hone : F 1 = id := (huniq 1 id monotone_id fun s => rfl).symm
  have hmul : ∀ τ τ', F (τ * τ') = F τ ∘ F τ' := fun τ τ' =>
    (huniq _ _ ((hF τ).comp (hF τ')) fun s => by
      rw [comp_apply, hFj, hFj, RelIso.mul_apply]).symm
  have hinv : ∀ τ τ', τ * τ' = 1 → LeftInverse (F τ) (F τ') := fun τ τ' h x => by
    rw [← comp_apply (f := F τ), ← hmul, h, hone, id]
  let E : (S ≃o S) →* (ℝ ≃o ℝ) :=
    { toFun := fun τ => Equiv.toOrderIso
        ⟨F τ, F τ⁻¹, hinv _ _ (inv_mul_cancel τ), hinv _ _ (mul_inv_cancel τ)⟩ (hF τ) (hF τ⁻¹)
      map_one' := RelIso.ext fun x => congrFun hone x
      map_mul' := fun τ τ' => RelIso.ext fun x => congrFun (hmul τ τ') x }
  exact ⟨E, hFj⟩

open Group in
/-- A countable group with a left order acts on the line so that some point is moved up by all
positive elements. -/
theorem exists_orderIso_of_isPositiveCone {G : Type*} [Group G] [Countable G] {P : Set G}
    (hP : IsPositiveCone P) : ∃ (ρ : G →* (ℝ ≃o ℝ)) (x : ℝ), ∀ g ∈ P, x < ρ g x := by
  obtain ⟨_, θ, hlt, hθ⟩ := exists_lexAction hP
  have : Countable (G ×ₗ ℚ) := inferInstanceAs (Countable (G × ℚ))
  obtain ⟨e⟩ := Order.iso_of_countable_dense (G ×ₗ ℚ) ℚ
  obtain ⟨E, hE⟩ := exists_monoidHom_orderIso (j := fun s => ((e s : ℚ) : ℝ))
    (Rat.cast_strictMono.comp e.strictMono)
    ((congrArg Dense (e.surjective.range_comp ((↑) : ℚ → ℝ))).mpr
      Rat.isDenseEmbedding_coe_real.dense)
  refine ⟨E.comp θ, e (toLex (1, 0)), fun g hg => ?_⟩
  rw [MonoidHom.comp_apply, hE, hθ, mul_one]
  exact_mod_cast e.strictMono (Prod.Lex.toLex_lt_toLex.2 (Or.inl ((hlt _ _).2 (by simpa using hg))))

end FurtherProofs.GraphManifold
