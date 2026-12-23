/-
The matrices of bordisms obey the laws of numbers.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.ChainMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Composite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.MovedOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Reindex

/-!
# The laws of the matrices of bordisms

The matrices of bordisms consist of signed numbers of solutions, up to homotopy and a factor.  They
are chain maps, they depend on the bordism alone up to homotopy, they are products for composites,
and surfaces and points may be moved through a bordism.

## Main definitions

* `FurtherProofs.InstantonKnot.numbers`: the matrices of bordisms and their laws.
-/

open Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open Bordism

/-- **The matrices of bordisms and their laws**, for coherent signs on the slices which are the
official ones and which extend to all bordisms. -/
def numbers {o₀ : ∀ N : FloerSlice, N.datum.Signs} (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    (hσ : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
      {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}, Injective r → Injective r' →
      ∀ Q : Perturbation m.bundle, Nonempty (SignSystem m.ends Q o₀ r r'))
    (hS : ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
      Official.IsCarried N.orientation d τ) : Numbers where
  differential_mul_self N := (ho₀ N).differential_mul_self
  parity_of_differential_ne_zero := FloerSlice.parity_of_differential_ne_zero
  commute_surfaceMatrix {N} _ hθ := by
    obtain ⟨_, d, τ, h, h'⟩ := hS N
    exact h.commute_surfaceMatrix h' (ho₀ N) hθ
  parity_of_surfaceMatrix_ne_zero _ := FloerSlice.parity_of_surfaceMatrix_ne_zero
  commute_pointMatrix := FloerSlice.commute_pointMatrix fun N => (hS N).imp
    fun _ ⟨d, τ, h, h'⟩ => ⟨d, τ, o₀ N, h, h', ho₀ N⟩
  parity_of_pointMatrix_ne_zero := FloerSlice.parity_of_pointMatrix_ne_zero
  IsMatrix := IsMatrix o₀
  exists_isMatrix X _ _ hr hr' := X.exists_isMatrix hr hr' fun m => hσ m hr hr'
  exists_degree := IsMatrix.exists_degree
  degree_eq h hs _ _ := h.degree_eq hs
  differentialRight_eq h := ⟨1, fun _ _ => one_ne_zero, fun x y => by
    rw [h.differentialRight_eq ho₀ fun m => hσ m h.injective.1 h.injective.2]
    exact (one_mul _).symm⟩
  isNullHomotopic_sub h _ _ _ _ hc hc' := hc.isNullHomotopic_sub ho₀
    (fun m => hσ m hc.injective.1 hc.injective.2) h hc'
  exists_order h _ _ := h.exists_order
  isMatrix_reindex := IsMatrix.of_reindex
  isNullHomotopic_of_isCylinder {N} _ _ _ _ hX h := h.isNullHomotopic_of_isCylinder ho₀
    (fun m => hσ m h.injective.1 h.injective.2) (ho₀ N).isCoherent hX
  exists_of_isComposite h _ _ _ _ _ _ _ _ hr hr' _ _ _ _ hk hi hj _ _ ha hb :=
    h.exists_isMatrix hr hr' (fun m => hσ m hr hr') hk hi hj ha hb
  isNullHomotopic_surfaceMatrix hc h := hc.isNullHomotopic_surfaceMatrix ho₀
    (fun m => hσ m hc.injective.1 hc.injective.2) hS h
  isNullHomotopic_pointMatrix hc := hc.isNullHomotopic_pointMatrix ho₀
    (fun m => hσ m hc.injective.1 hc.injective.2) hS

end FurtherProofs.InstantonKnot
