/-
The surgery triangle in instanton homology for signs which extend to all bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Numbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.Exactness
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.Matrices

/-!
# The surgery triangle

The maps of the three bordisms of a surgery triangle are exact, and the sum of the indices of real
one-forms on them is odd.  So the surgery triangle exists, as soon as the trajectories on the slices
can be counted with signs which extend to all bordisms.

## Main result

* `FurtherProofs.InstantonKnot.triangleLaw_of_signs`: **the surgery triangle**.
-/

open Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open Bordism

/-- **The surgery triangle**, for coherent signs on the slices which are the official ones and which
extend to all bordisms. -/
theorem triangleLaw_of_signs {o₀ : ∀ N : FloerSlice, N.datum.Signs}
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    (hσ : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
      {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}, Injective r → Injective r' →
      ∀ Q : Perturbation m.bundle, Nonempty (SignSystem m.ends Q o₀ r r'))
    (hS : ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
      Official.IsCarried N.orientation d τ) (L : OperatorLaws) : TriangleLaw := by
  refine (numbers ho₀ hσ hS).triangleLaw L fun h _ _ _ _ hb hF hW =>
    ⟨fun i hi k hk => hW.odd_sum hF hb hi hk, fun i => ?_⟩
  obtain ⟨c, c', h1, h2, hc, hc', he⟩ := hW.exists_range_eq_ker hF hb ho₀
    (fun m => hσ m (injective_of_subsingleton _) (injective_of_subsingleton _)) i
  exact ⟨c, c', h1, h2, ⟨1, one_ne_zero, c, hc, (one_smul _ c).symm⟩,
    ⟨1, one_ne_zero, c', hc', (one_smul _ c').symm⟩, he⟩

end FurtherProofs.InstantonKnot
