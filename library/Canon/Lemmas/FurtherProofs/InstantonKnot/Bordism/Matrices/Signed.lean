/-
The numbers of solutions on bordisms, which are determined up to signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Numbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SignedNumbers

/-!
# Signed numbers of solutions

For official orientations the numbers of solutions on bordisms satisfy the laws of signed numbers.

## Main definition

* `FurtherProofs.InstantonKnot.signedNumbers`: these numbers.
-/

open Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The numbers of solutions on bordisms and their laws**, for coherent signs on the slices which
are the official ones and which extend to all bordisms. -/
def signedNumbers {o₀ : ∀ N : FloerSlice, N.datum.Signs}
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    (hσ : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
      {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}, Injective r → Injective r' →
      ∀ Q : Perturbation m.bundle, Nonempty (Bordism.SignSystem m.ends Q o₀ r r'))
    (hS : ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
      Official.IsCarried N.orientation d τ) : SignedNumbers where
  toNumbers := numbers ho₀ hσ hS
  IsCount := Bordism.IsCount o₀
  isMatrix h := ⟨1, one_ne_zero, _, h, (one_smul ℂ _).symm⟩
  exists_isCount X _ _ hr hr' := X.exists_isCount hr hr' fun m => hσ m hr hr'
  isHomotopic h _ _ _ _ hc hc' := by
    obtain ⟨m, hm⟩ := hc.exists_model
    obtain ⟨m', hm'⟩ := hc'.exists_model
    exact h.isHomotopic ho₀ (fun m => hσ m hc.1 hc.2.1) hm hm'
  isCount_reindex h := h.of_reindex
  isHomotopic_of_isCylinder h hc := by
    obtain ⟨m, hm⟩ := hc.exists_model
    exact h.isHomotopic ho₀ (fun m => hσ m hc.1 hc.2.1) (ho₀ _).isCoherent hm
  exists_isCount_of_isComposite h hL hR _ _ _ _ _ _ hr hr' _ _ hk hi _ _ ha hb := by
    obtain ⟨n, σ, -, hn, h1⟩ := h.exists_isCount hr hr' (fun m => hσ m hr hr') hk hi
      (fun j j' hj => (hj.ne rfl).elim) ha hb
    exact ⟨σ, by simpa only [hn, Nat.cast_one, one_mul] using h1⟩

end FurtherProofs.InstantonKnot
