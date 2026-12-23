/-
Uniqueness of the prequantum line bundle over the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.QuantumModuli
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Reducible
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts

/-!
# The prequantum line bundle is unique

Flat circle bundles over the moduli space of flat `SU(n)`-connections are trivial, so a line bundle
over it is determined, with its connection, by the curvature.

## Main result

* `FurtherNotions.exists_prequantum_iso`: two prequantum line bundles over the moduli space are
  isomorphic, with their connections.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold

namespace FurtherNotions

variable {g n : ℕ} {d : ZMod n}

/-- **The prequantum line bundle is unique.**  Two prequantum line bundles over the moduli space are
isomorphic over its identity: some homeomorphism of their circle bundles commutes with the
rotations and is, over the irreducible locus, a diffeomorphism that takes one connection to the
other. -/
theorem exists_prequantum_iso (P P' : PrequantumModuli g n d) :
    ∃ (Ψ : P.Total ≃ₜ P'.Total)
      (Φ : {p : P.Total // P.proj p ∈ irreducibleModuli g n d}
        ≃ₘ⟮𝓡 (moduliDim g n + 1), 𝓡 (moduliDim g n + 1)⟯
        {p : P'.Total // P'.proj p ∈ irreducibleModuli g n d}),
      (∀ (c : Circle) p, Ψ (c • p) = c • Ψ p) ∧ (∀ p, P'.proj (Ψ p) = P.proj p) ∧
      (∀ p, (Φ p).1 = Ψ p.1) ∧ ∀ p (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
        P'.θ (Φ p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Φ p v) = P.θ p v := by
  obtain ⟨Q, rfl⟩ := exists_quantumModuli P
  obtain ⟨Q', rfl⟩ := exists_quantumModuli P'
  have h := (LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos).hasPhaseFunctions
  let _ := Q.charted
  have := Q.isManifold
  obtain ⟨Ψ⟩ := h.nonempty_bundleIso (Q := Q) (f := id) Q' (fun _ hγ => hγ) (Equiv.refl _)
    continuous_id (fun _ => rfl) (Equiv.refl _) (fun _ => rfl) contMDiff_id contMDiff_id
    (fun m v w => by
      rw [show ⇑(Equiv.refl (irreducibleModuli g n d)) = id from rfl, mfderiv_id]
      rfl)
    (R := fun m m' => m' = m) fun _ => rfl
  exact ⟨Ψ.toHomeomorph, ⟨Ψ.restrict, Ψ.contMDiff_restrict, Ψ.contMDiff_restrict_symm⟩, Ψ.map_smul,
    Ψ.rel_proj, Ψ.restrict_apply, Ψ.map_θ⟩

end FurtherNotions
