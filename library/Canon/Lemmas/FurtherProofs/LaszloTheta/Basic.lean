/-
Sections with a pole of flat bundles.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.RegularSeries
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# Sections with a pole and fermions

The notions in which vacua without common zero are built: the sections of a flat bundle on the
curve of `h` with a pole of bounded order at the marked point, beside the vectors of power series
of `LaszloTheta.regularSeries`.

## Main definitions

* `LaszloTheta.polarSections`: the sections with a pole of order at most `n`.
* `LaszloTheta.IsIrreducibleSystem`: multipliers without invariant subspace.
* `LaszloTheta.IsGoodDegree`: orders of the pole for which subspaces of sections are not too large.
-/

noncomputable section

open scoped MatrixGroups Topology
open FlatConnection UpperHalfPlane QuantumRep.SUn

namespace LaszloTheta

variable {g : ℕ}

/-- The sections over the curve of `h` of the flat bundle with the multipliers `R`, holomorphic off
the marked point, where they have a pole of order at most `n`; a section is read on the upper
half-plane off the orbit of `i` and is zero elsewhere. -/
def polarSections (h : SurfaceGroupExtension g →* SL(2, ℝ)) {M : ℕ}
    (R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ) (n : ℕ) : Submodule ℂ (ℂ → Fin M → ℂ) where
  carrier := {f | (∀ i, IsHolomorphicOffOrbit h fun z => f z i) ∧
    (∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
      f ((markedGenerator h x • z : ℍ) : ℂ) = (R x).mulVec (f z)) ∧
    (∀ z, z.im ≤ 0 ∨ z ∈ markedOrbit h → f z = 0) ∧
    ∃ b : ℂ → Fin M → ℂ, AnalyticAt ℂ b 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ^ n • f (Complex.I + s) = b s}
  zero_mem' := ⟨fun i => differentiableOn_const 0, fun x z _ => by simp, fun z _ => rfl, 0,
    analyticAt_const, Filter.Eventually.of_forall fun s => smul_zero _⟩
  add_mem' := by
    rintro f f' ⟨h1, h2, h3, b, hb, hfb⟩ ⟨h1', h2', h3', b', hb', hfb'⟩
    refine ⟨fun i => (h1 i).add (h1' i), fun x z hz => ?_, fun z hz => ?_, b + b', hb.add hb', ?_⟩
    · simp only [Pi.add_apply, h2 x z hz, h2' x z hz, Matrix.mulVec_add]
    · simp [h3 z hz, h3' z hz]
    · filter_upwards [hfb, hfb'] with s hs hs'
      rw [Pi.add_apply, smul_add, hs, hs', Pi.add_apply]
  smul_mem' := by
    rintro c f ⟨h1, h2, h3, b, hb, hfb⟩
    refine ⟨fun i => (h1 i).const_smul c, fun x z hz => ?_, fun z hz => ?_, c • b,
      hb.const_smul, ?_⟩
    · simp only [Pi.smul_apply, h2 x z hz, Matrix.mulVec_smul]
    · simp [h3 z hz]
    · filter_upwards [hfb] with s hs
      rw [Pi.smul_apply, smul_comm, hs, Pi.smul_apply]

/-- The multipliers `R` have no invariant subspace but zero and the whole space. -/
def IsIrreducibleSystem {M : ℕ} (R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∀ S : Submodule ℂ (Fin M → ℂ), (∀ x, ∀ v ∈ S, (R x).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤

/-- The points lie off the marked orbit and in different orbits. -/
def InDifferentOrbits (h : SurfaceGroupExtension g →* SL(2, ℝ)) {ι : Type*} (x : ι → ℍ) : Prop :=
  (∀ i, (x i : ℂ) ∉ markedOrbit h) ∧ ∀ i j y, h y • x i = x j → i = j

/-- The dimension of the space of the functions with a pole of order at most `n`. -/
def functionCount (h : SurfaceGroupExtension g →* SL(2, ℝ)) (n : ℕ) : ℕ :=
  Module.finrank ℂ (polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n)

/-- The order `n` of the pole is good for the irreducible unitary bundles of rank at most `N` on the
curve of `h`: a space of sections with values in a subbundle of rank `k` has at most `k` times the
dimension of the functions, less if it is not the space of all sections; its values span the
subbundle at all but `k * n` points; a linear map of sections that respects zeros at many points is
given by a map of bundles; and functions have poles of every larger order. -/
structure IsGoodDegree (h : SurfaceGroupExtension g →* SL(2, ℝ)) (N n : ℕ) : Prop where
  finiteDimensional : ∀ {M : ℕ}, M ≤ N → ∀ {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ},
    (∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ) → FiniteDimensional ℂ (polarSections h R n)
  exists_rank : ∀ {M : ℕ}, M ≤ N → ∀ {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ},
    (∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ) → IsIrreducibleSystem R →
    ∀ S ≤ polarSections h R n, S ≠ ⊥ → ∃ k ≤ M, Module.finrank ℂ S ≤ k * functionCount h n ∧
      (S ≠ polarSections h R n → Module.finrank ℂ S < k * functionCount h n) ∧
      (∀ z, Module.finrank ℂ (S.map (LinearMap.proj z)) ≤ k) ∧
      ∀ {q : ℕ} {x : Fin q → ℍ}, InDifferentOrbits h x →
        Nat.card {i | Module.finrank ℂ (S.map (LinearMap.proj (x i : ℂ))) < k} ≤ k * n
  exists_intertwiner : ∀ {M M' : ℕ}, M ≤ N → M' ≤ N →
    ∀ {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
      {R' : Fin g × Fin 2 → Matrix (Fin M') (Fin M') ℂ},
    (∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ) → (∀ x, R' x ∈ Matrix.unitaryGroup (Fin M') ℂ) →
    IsIrreducibleSystem R → IsIrreducibleSystem R' →
    Module.finrank ℂ (polarSections h R n) = M * functionCount h n →
    Module.finrank ℂ (polarSections h R' n) = M' * functionCount h n →
    ∀ F : polarSections h R n →ₗ[ℂ] polarSections h R' n, F ≠ 0 →
    ∀ {q : ℕ} {x : Fin q → ℍ}, InDifferentOrbits h x → (M + 1) * n < q →
      (∀ i f, f.1 (x i) = 0 → (F f).1 (x i) = 0) →
      ∃ A : Matrix (Fin M') (Fin M) ℂ, A ≠ 0 ∧ ∀ x, R' x * A = A * R x
  exists_pole : ∀ m, n ≤ m →
    ∃ f ∈ polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (m + 1),
      f ∉ polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) m

end LaszloTheta

end
