import Canon.Lemmas.JonesRep.SuAbsorb
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# A maximal subspace carrying `su`

Let `L` be a real subspace of complex square matrices that absorbs: whenever `L` contains
`su(S)` for a subspace `S` of dimension at least three, and `W` is a skew-Hermitian matrix of
`L`, then `L` contains `su(S + W S)`.  If `L` contains `su(U)` for a subspace `U` of dimension at
least three, then a subspace `S ⊇ U` that is maximal with `su(S) ⊆ L` is carried into itself

* by every skew-Hermitian matrix of `L`, and
* by every unitary matrix `g` whose conjugation carries `L` into itself, unless `g S` is
  orthogonal to `S`.

The first holds because `S + W S` is not larger than `S`; the second because `su(g S)` lies in
`L`, hence carries `S` into itself, while it acts irreducibly on `g S`
(`JonesRep.mem_span_suOn_mulVec`).

* `JonesRep.exists_invariant_suOn_of_absorb`: the statement, with the absorption as a hypothesis.
* `JonesRep.exists_invariant_suOn`: the statement for a real subspace of matrices closed under
  commutators, which absorbs by `JonesRep.suOn_absorb`.
-/

namespace JonesRep

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **A maximal subspace carrying `su`**, from the absorption property.  Let `L` be a real
subspace of matrices such that, whenever it contains `su(S)` for a subspace `S` of dimension at
least three and `W` is a skew-Hermitian matrix of `L`, it contains `su(S + W S)`.  If `L`
contains `su(U)` with `U` of dimension at least three, there is a subspace `S ⊇ U` with
`su(S) ⊆ L` which every skew-Hermitian matrix of `L` carries into itself, and which a unitary
matrix `g` whose conjugation carries `L` into itself carries into itself as soon as `g S` is not
orthogonal to `S`. -/
theorem exists_invariant_suOn_of_absorb {L : Submodule ℝ (Matrix N N ℂ)}
    (habs : ∀ S : Submodule ℂ (N → ℂ), 3 ≤ Module.finrank ℂ S → (∀ X, SuOn S X → X ∈ L) →
      ∀ W ∈ L, Wᴴ = -W → ∀ X, SuOn (S ⊔ S.map (Matrix.mulVecLin W)) X → X ∈ L)
    {U : Submodule ℂ (N → ℂ)} (hU : 3 ≤ Module.finrank ℂ U) (hsu : ∀ X, SuOn U X → X ∈ L) :
    ∃ S : Submodule ℂ (N → ℂ), U ≤ S ∧ (∀ X, SuOn S X → X ∈ L) ∧
      (∀ W ∈ L, Wᴴ = -W → ∀ v ∈ S, W *ᵥ v ∈ S) ∧
      ∀ g ∈ Matrix.unitaryGroup N ℂ, (∀ X ∈ L, g * X * star g ∈ L) →
        (∃ v ∈ S, ∃ w ∈ S, star w ⬝ᵥ (g *ᵥ v) ≠ 0) → ∀ v ∈ S, g *ᵥ v ∈ S := by
  -- a maximal subspace containing `U` whose `su` lies in `L`
  have hne : {S : Submodule ℂ (N → ℂ) | U ≤ S ∧ ∀ X, SuOn S X → X ∈ L}.Nonempty :=
    ⟨U, le_rfl, hsu⟩
  obtain ⟨S, ⟨hUS, hS⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule ℂ (N → ℂ))).has_min _ hne
  have h3 : 3 ≤ Module.finrank ℂ S := hU.trans (Submodule.finrank_mono hUS)
  -- skew-Hermitian matrices of `L` carry it into itself
  have hW : ∀ W ∈ L, Wᴴ = -W → ∀ v ∈ S, W *ᵥ v ∈ S := by
    intro W hWL hWs v hv
    have hle : S ≤ S ⊔ S.map (Matrix.mulVecLin W) := le_sup_left
    have hmem : S ⊔ S.map (Matrix.mulVecLin W) ∈
        {S : Submodule ℂ (N → ℂ) | U ≤ S ∧ ∀ X, SuOn S X → X ∈ L} :=
      ⟨hUS.trans hle, habs S h3 hS W hWL hWs⟩
    have heq : S ⊔ S.map (Matrix.mulVecLin W) = S :=
      (eq_of_le_of_not_lt hle (hmax _ hmem)).symm
    rw [← heq]
    exact le_sup_right (α := Submodule ℂ (N → ℂ)) (Submodule.mem_map_of_mem hv)
  refine ⟨S, hUS, hS, hW, ?_⟩
  rintro g hg hgL ⟨v, hv, w, hw, hvw⟩ z hz
  have hg' : star g * g = 1 := mem_unitaryGroup_iff'.1 hg
  have hinj : Function.Injective (Matrix.mulVecLin g) := by
    intro a b hab
    have h := congrArg (fun x => star g *ᵥ x) hab
    simpa only [Matrix.mulVecLin_apply, mulVec_mulVec, hg', one_mulVec] using h
  have h2 : 2 ≤ Module.finrank ℂ (S.map (Matrix.mulVecLin g)) := by
    rw [← (Submodule.equivMapOfInjective _ hinj S).finrank_eq]
    omega
  have hyw : star (g *ᵥ v) ⬝ᵥ w ≠ 0 := by
    rw [star_dotProduct]
    exact star_ne_zero.2 hvw
  have hspan := mem_span_suOn_mulVec h2 (w := w)
    (Submodule.mem_map_of_mem (f := Matrix.mulVecLin g) hv) hyw
    (Submodule.mem_map_of_mem (f := Matrix.mulVecLin g) hz)
  refine (Submodule.span_le.2 ?_) hspan
  rintro x ⟨X, hX, rfl⟩
  exact hW X (forall_mem_of_suOn_map hS hg hgL hX) hX.1 w hw

/-- **A maximal subspace carrying `su`.**  Let `L` be a real subspace of complex square matrices
closed under commutators.  If `L` contains `su(U)` for a subspace `U` of dimension at least
three, there is a subspace `S ⊇ U` with `su(S) ⊆ L` which every skew-Hermitian matrix of `L`
carries into itself, and which a unitary matrix `g` whose conjugation carries `L` into itself
carries into itself as soon as `g S` is not orthogonal to `S`. -/
theorem exists_invariant_suOn {L : Submodule ℝ (Matrix N N ℂ)} (hL : LieClosed L)
    {U : Submodule ℂ (N → ℂ)} (hU : 3 ≤ Module.finrank ℂ U) (hsu : ∀ X, SuOn U X → X ∈ L) :
    ∃ S : Submodule ℂ (N → ℂ), U ≤ S ∧ (∀ X, SuOn S X → X ∈ L) ∧
      (∀ W ∈ L, Wᴴ = -W → ∀ v ∈ S, W *ᵥ v ∈ S) ∧
      ∀ g ∈ Matrix.unitaryGroup N ℂ, (∀ X ∈ L, g * X * star g ∈ L) →
        (∃ v ∈ S, ∃ w ∈ S, star w ⬝ᵥ (g *ᵥ v) ≠ 0) → ∀ v ∈ S, g *ᵥ v ∈ S :=
  exists_invariant_suOn_of_absorb
    (fun _ hS hsuS _ hW hWs => suOn_absorb hL hS hsuS hW hWs) hU hsu

end JonesRep
