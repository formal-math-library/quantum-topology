/-
Level classes under relabellings and under the reflection in the diagonal.
-/
import Canon.Lemmas.Grid.Concordance.WeightCycle
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.SymmetryHomology

/-!
# Level classes and relabellings

A relabelling of the states and the columns that keeps the gradings and commutes with the
differentials carries the level classes of a diagram of a knot to those of the other diagram, the
marked column relabelled.  The reflection in the diagonal is one.

## Main results

* `Grid.Diagram.IsGradedRelabelling.hasLevelClass`: relabellings.
* `Grid.Diagram.hasLevelClass_transpose_iff`: the reflection in the diagonal.
-/

open MvPolynomial Equiv

namespace Grid.Diagram

variable {m : ℕ} {G G' : Diagram (m + 2)}
  {e : Perm (Fin (m + 2)) ≃ Perm (Fin (m + 2))} {σ : Perm (Fin (m + 2))}

/-- **Relabellings carry level classes.** -/
theorem IsGradedRelabelling.hasLevelClass (h : IsGradedRelabelling G G' e σ)
    (hG : ∀ i j, G.comp i = G.comp j)
    (hd : ∀ v, relabelChains (ZMod 2) e σ (G.differential (ZMod 2) (fun _ => 1) v) =
      G'.differential (ZMod 2) (fun _ => 1) (relabelChains (ZMod 2) e σ v))
    {μ : Fin (m + 2)} {t s : ℝ} (hs : G.HasLevelClass μ t s) :
    G'.HasLevelClass (σ μ) t s := by
  classical
  obtain ⟨p, z₀, b, hz, hM, h1, hb, hbound⟩ := hs
  set Φ := relabelChains (ZMod 2) e σ
  have hG' : ∀ i j, G'.comp i = G'.comp j := fun i j => by
    rw [← σ.apply_symm_apply i, ← σ.apply_symm_apply j, h.comp]
    exact hG _ _
  have hA : ∀ x, G'.totalAlexander (e x) = G.totalAlexander x := fun x => by
    have h2 := h.alexander x 0
    rw [alexander_eq_totalAlexander _ hG', alexander_eq_totalAlexander _ hG] at h2
    exact_mod_cast h2
  refine ⟨p, Φ z₀, Φ b, by rw [← hd, hz, map_zero], h.relabelChains_mem_maslovPiece hM, ?_,
    h.relabelChains_mem_maslovPiece hb, fun x a ha => ?_⟩
  · refine (zmod_two_eq_zero_or_one _).resolve_left fun h0 => ?_
    obtain ⟨v, -, hv⟩ := G'.exists_differential_eq le_rfl (h.relabelChains_mem_maslovPiece hM)
      (by rw [← hd, hz, map_zero]) h0
    have h2 : G.differential (ZMod 2) (fun _ => 1) (Φ.symm v) = z₀ :=
      Φ.injective (by rw [hd, Φ.apply_symm_apply, hv])
    rw [← h2, topCoeff_differential] at h1
    exact zero_ne_one h1
  · obtain ⟨y, rfl⟩ := e.surjective x
    rw [← hd, show (MvPolynomial.X (σ μ) : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p • Φ z₀ =
      Φ ((MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p • z₀) by
        rw [relabelChains_smul, map_pow, rename_X], ← map_add] at ha
    obtain ⟨a', ha', rfl⟩ : ∃ a' ∈ ((((MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p •
        z₀ + G.differential (ZMod 2) (fun _ => 1) b)) y).support, a'.mapDomain σ = a := by
      have h2 : ∀ v : Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2),
          Φ v (e y) = rename σ (v y) := fun v => by
        simp [Φ, relabelChains, Finsupp.domLCongr]
      rw [h2, support_rename_of_injective σ.injective, Finset.mem_image] at ha
      exact ha
    have h3 := hbound y a' ha'
    have h4 : ∀ i, a'.mapDomain σ (σ i) = a' i := fun i =>
      Finsupp.mapDomain_apply σ.injective a' i
    rw [hA, h4, ← Equiv.sum_comp σ fun i => ((a'.mapDomain σ i : ℕ) : ℤ)]
    simpa only [h4] using h3

/-- The reflection in the diagonal carries level classes. -/
private theorem HasLevelClass.transpose (hG : ∀ i j, G.comp i = G.comp j) {μ : Fin (m + 2)}
    {t s : ℝ} (h : G.HasLevelClass μ t s) : G.transpose.HasLevelClass (G.O μ) t s := by
  obtain ⟨A⟩ := nonempty_signAssignment (m + 2)
  obtain ⟨ρ, hsrc, htgt, -, hO, -⟩ := exists_emptyRect_equiv_of_inv (G := G) (G' := G.transpose)
    rfl rfl A
  exact (isGradedRelabelling_of_inv (G := G) (G' := G.transpose) rfl rfl).hasLevelClass hG
    (fun v => relabelChains_differential_of_equiv G (ZMod 2) G.transpose _ _ ρ (fun _ => 1)
      (fun _ => 1) hsrc htgt hO (fun _ => rfl) v) h

/-- **The reflection in the diagonal keeps the level classes.** -/
theorem hasLevelClass_transpose_iff (hG : ∀ i j, G.comp i = G.comp j) (μ : Fin (m + 2))
    (t s : ℝ) : G.transpose.HasLevelClass (G.O μ) t s ↔ G.HasLevelClass μ t s := by
  refine ⟨fun h => ?_, fun h => h.transpose hG⟩
  have hr := isGradedRelabelling_of_inv (G := G) (G' := G.transpose) rfl rfl
  have h1 := h.transpose (G := G.transpose) fun i j => by
    rw [← G.O.apply_symm_apply i, ← G.O.apply_symm_apply j, hr.comp]
    exact hG _ _
  have h2 : G.transpose.transpose = G := by
    cases G
    simp [Diagram.transpose]
  have h3 : G.transpose.O (G.O μ) = μ := G.O.symm_apply_apply μ
  rw [h3] at h1
  exact h2 ▸ h1

end Grid.Diagram
