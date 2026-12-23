import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Isotopic
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Proofs.Monodromy

/-!
# Monodromies are the maps isotopic to parallel transport

On the fibres of the slice parallel transport without rescaling is defined everywhere.  The
monodromies of a loop of configurations, which are compared with rescaled transports on balls, are
exactly the maps of the whole fibre that are Hamiltonian isotopic to it.

## Main results

* `SeidelSmith.isMonodromy_iff_isotopic_transport`
-/

open Braid EmbeddedKahler Function FurtherProofs.SeidelSmith Set SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ} {μ : Fin (2 * n) → ℂ} {γ : ℝ → Fin (2 * n) → ℂ} {Φ : Slice n → Slice n}

/-- **Monodromy is parallel transport up to isotopy.**  A map is a monodromy of a loop of
configurations in the sense of `SymplecticKhovanov.IsMonodromy` exactly when it is Hamiltonian
isotopic to parallel transport without rescaling, which takes each point to the end of its line. -/
theorem isMonodromy_iff_isotopic_transport (hn : 1 ≤ n) (hγ : IsCentredLoop μ γ) :
    IsMonodromy (fun s => fibre n (γ s)) Φ ↔ ∃ T : Slice n → Slice n,
      (∀ y ∈ fibre n μ, ∃ u, IsTransportLine (fun s => fibre n (γ s)) 0 u (Icc 0 1) ∧
        u 0 = y ∧ u 1 = T y) ∧
      AreHamiltonianIsotopicMaps (fibre n μ) T Φ := by
  obtain ⟨T, hT, hTu⟩ := exists_naive_isMonodromy hn hγ
  have ht := Transport.isTameFamily_fibreEquation hn
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ s) := fun s hs => (hγ.2.2.2 s hs).1
  refine ⟨fun hΦ => ⟨T, hTu, ?_⟩, fun ⟨S, hSu, hS⟩ => ?_⟩
  · rw [fibre_comp_eq_level hn] at hT hΦ
    rw [← Transport.level_fibreEquation hn]
    exact ht.areHamiltonianIsotopicMaps_of_homotopy (b := fun p => γ p.2) (b₁ := γ 1)
      (hγ.1.comp contDiff_snd) (fun _ _ => hi) (fun _ _ => hγ.2.1) (fun _ _ => rfl) hT hΦ
  · have hST : EqOn S T (fibre n μ) := fun y hy => by
      obtain ⟨u, hu, hu0, hu1⟩ := hSu y hy
      obtain ⟨w, hw, hw0, hw1⟩ := hTu y hy
      rw [← hu1, ← hw1, eq_of_isTransportLine hn hγ.1 zero_le_one hi hu hw (hu0.trans hw0.symm)]
    refine hT.of_isotopic (Transport.level_fibreEquation hn _ ▸
      (ht.isRegularFibre (hi 0 (left_mem_Icc.2 zero_le_one))).isClosed) ?_
    rw [hγ.2.1]
    exact hS.congr hST fun _ _ => rfl

end SeidelSmith
