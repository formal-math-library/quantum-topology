/-
Curves of words through a word that glues an irreducible bundle.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.WordFamily

/-!
# Curves of words and irreducible bundles

The words of a curve through a word that glues an irreducible bundle glue irreducible bundles near
it, which depend smoothly on the time.

## Main result

* `LaszloVacuum.exists_isWordFamilyAt_of_affine`
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection LaszloRoute QuantumRep.SUn Filter Topology
open scoped ContDiff Manifold MatrixGroups

namespace LaszloVacuum

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **Curves of words glue irreducible bundles** near a time at which they glue one. -/
theorem exists_isWordFamilyAt_of_affine (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h)
    {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ))}
    (hL : ∀ f ∈ L, ∃ α β : ℂ, ∀ t, f.2.2 t = α + t * β) {ρ : IrreducibleRep g N 0}
    (hw : Glues h ρ.1 (wordAt L 0)) :
    ∃ γ r A B, γ 0 = ρ ∧ IsWordFamilyAt (fun _ : ℝ => h) 0 L γ r A B ∧
      IsSmoothFamilyAt 𝓘(ℝ) γ 0 ∧ ∀ᶠ t in 𝓝 0, Glues h (γ t).1 (wordAt L t) := by
  obtain ⟨γ, r, A, B, hγ, hF⟩ := exists_isWordFamilyAt (h := fun _ : ℝ => h) hg hN
    (.of_forall fun _ => hh) (fun _ _ _ => contDiffAt_const) (fun f hf => by
      obtain ⟨α, β, h1⟩ := hL f hf
      rw [funext h1]
      exact contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)) hw
  have hval : ∀ t x, Rep.value (γ t).1 x = (γ t).holonomy (FreeGroup.of x) := fun t =>
    values_tuple (γ t)
  exact ⟨γ, r, A, B, hγ, hF, fun x i j => by
    simpa only [hval] using (hF.contDiffAt_value x i j).contMDiffAt,
    hF.isGluingData.mono fun t ht => ht.isGluingOf hF.pos⟩

end LaszloVacuum

end
