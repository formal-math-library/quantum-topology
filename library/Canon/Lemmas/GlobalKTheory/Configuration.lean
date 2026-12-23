import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Elementary facts about configurations of orthogonal subspaces

The projections of a configuration, its finitely many nonzero labels, the value of a class
`[E₁, …, Eₙ; k₁, …, kₙ]` at a label, and the fact that every labelled configuration is such a class.
-/

open scoped InnerProductSpace

noncomputable section

namespace GlobalKTheory.Config

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {A : Type*} {a₀ : A}

/-- Each member of a configuration is finite-dimensional. -/
theorem finiteDimensional_space (E : OrthogonalConfiguration U A a₀) (a : A) :
    FiniteDimensional ℂ (E.space a) :=
  have := E.finiteDimensional_iSup
  Submodule.finiteDimensional_of_le (le_iSup E.space a)

/-- The projection lands in the member. -/
theorem projection_mem (E : OrthogonalConfiguration U A a₀) (a : A) (x : U) :
    E.projection a x ∈ E.space a := by
  haveI := finiteDimensional_space E a
  haveI := FiniteDimensional.complete ℂ (E.space a)
  exact Submodule.starProjection_apply_mem (E.space a) x

/-- The projection is characterised by membership and orthogonality. -/
theorem projection_eq (E : OrthogonalConfiguration U A a₀) (a : A) {x y : U}
    (hy : y ∈ E.space a) (h : ∀ z ∈ E.space a, ⟪x - y, z⟫_ℂ = 0) : E.projection a x = y := by
  haveI := finiteDimensional_space E a
  haveI := FiniteDimensional.complete ℂ (E.space a)
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy h

/-- The defining orthogonality of a projection. -/
theorem inner_projection (E : OrthogonalConfiguration U A a₀) (a : A) (x : U) {z : U}
    (hz : z ∈ E.space a) : ⟪E.projection a x, z⟫_ℂ = ⟪x, z⟫_ℂ := by
  haveI := finiteDimensional_space E a
  haveI := FiniteDimensional.complete ℂ (E.space a)
  have h := Submodule.starProjection_inner_eq_zero x z hz (K := E.space a)
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

/-- The projection fixes the member. -/
theorem projection_self (E : OrthogonalConfiguration U A a₀) (a : A) {x : U} (hx : x ∈ E.space a) :
    E.projection a x = x :=
  projection_eq E a hx fun z _ => by rw [sub_self, inner_zero_left]

/-- Only finitely many members are nonzero. -/
theorem finite_support (E : OrthogonalConfiguration U A a₀) : {a | E.space a ≠ ⊥}.Finite := by
  have := E.finiteDimensional_iSup
  choose w hwE hw0 using fun a : {a // E.space a ≠ ⊥} =>
    Submodule.exists_mem_ne_zero_of_ne_bot a.2
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ)
    (v := fun a => (⟨w a, le_iSup E.space a.1 (hwE a)⟩ : ↥(⨆ a, E.space a)))
    (fun a h => hw0 a (congrArg Subtype.val h))
    (fun a b hab => (E.pairwise_isOrtho fun h => hab (Subtype.ext h)).inner_eq (hwE a) (hwE b))
  exact Set.finite_coe_iff.1 hli.finite_of_isNoetherian

variable {K : Type*} {k₀ : K} {n : ℕ}

/-- A class is determined by the sums over equal labels. -/
theorem space_mk' (k : Fin n → K) (E : OrthogonalConfiguration U (Option (Fin n)) none) {b : K}
    (hb : b ≠ k₀) : (LabelledConfiguration.mk' k₀ k E).space b =
      ⨆ i, ⨆ (_ : k i = b), E.space (some i) := by
  classical
  show (if b = k₀ then ⊥ else ⨆ a : {a : Option (Fin n) // a.elim k₀ k = b}, E.space a) = _
  rw [if_neg hb]
  refine le_antisymm (iSup_le fun ⟨a, ha⟩ => ?_) (iSup₂_le fun i hi => ?_)
  · cases a with
    | none => exact absurd ha.symm hb
    | some i => exact le_iSup₂_of_le i ha le_rfl
  · exact le_iSup (fun a : {a : Option (Fin n) // a.elim k₀ k = b} => E.space a) ⟨some i, hi⟩

/-- Labelled configurations agree when they agree away from the basepoint. -/
theorem ext_off_base {E F : LabelledConfiguration U K k₀}
    (h : ∀ b, b ≠ k₀ → E.space b = F.space b) : E = F := by
  refine OrthogonalConfiguration.ext (funext fun b => ?_)
  by_cases hb : b = k₀
  · subst hb
    rw [E.space_basepoint, F.space_basepoint]
  · exact h b hb

/-- Every labelled configuration is a class of finitely many subspaces. -/
theorem exists_mk'_eq (E : LabelledConfiguration U K k₀) :
    ∃ (n : ℕ) (k : Fin n → K) (C : OrthogonalConfiguration U (Option (Fin n)) none),
      LabelledConfiguration.mk' k₀ k C = E ∧ ∀ i, C.space (some i) = E.space (k i) := by
  obtain ⟨n, e, he⟩ := (finite_support E).fin_embedding
  refine ⟨n, e, {
    space := fun o => o.elim ⊥ fun i => E.space (e i)
    space_basepoint := rfl
    pairwise_isOrtho := fun a b hab => by
      rcases a with _ | i
      · exact Submodule.isOrtho_bot_left
      rcases b with _ | j
      · exact Submodule.isOrtho_bot_right
      exact E.pairwise_isOrtho fun h => hab (congrArg some (e.injective h))
    finiteDimensional_iSup := by
      have := E.finiteDimensional_iSup
      refine Submodule.finiteDimensional_of_le (S₂ := ⨆ a, E.space a) (iSup_le fun o => ?_)
      cases o with
      | none => exact bot_le
      | some i => exact le_iSup E.space (e i) }, ?_, fun i => rfl⟩
  refine ext_off_base fun b hb => ?_
  rw [space_mk' _ _ hb]
  refine le_antisymm (iSup₂_le fun i hi => hi ▸ le_rfl) ?_
  by_cases hz : E.space b = ⊥
  · rw [hz]; exact bot_le
  · obtain ⟨i, hi⟩ : b ∈ Set.range e := he ▸ hz
    exact le_iSup₂_of_le i hi (by rw [← hi]; exact le_rfl)

/-- The projection of a class at a label is the sum of the projections with that label. -/
theorem projection_mk' [DecidableEq K] (k : Fin n → K)
    (E : OrthogonalConfiguration U (Option (Fin n)) none) {b : K} (hb : b ≠ k₀) (x : U) :
    (LabelledConfiguration.mk' k₀ k E).projection b x =
      ∑ i ∈ Finset.univ.filter (fun i => k i = b), E.projection (some i) x := by
  refine projection_eq _ b (Submodule.sum_mem _ fun i hi => ?_) fun z hz => ?_
  · rw [space_mk' k E hb]
    exact le_iSup₂ (f := fun i (_ : k i = b) => E.space (some i)) i (Finset.mem_filter.1 hi).2
      (projection_mem E (some i) x)
  rw [space_mk' k E hb, iSup_subtype'] at hz
  induction hz using Submodule.iSup_induction' with
  | mem j z hz =>
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single j.1]
    · rw [inner_projection E _ x hz, sub_self]
    · intro i _ hij
      exact (E.pairwise_isOrtho fun h => hij (Option.some.inj h)).inner_eq
        (projection_mem E (some i) x) hz
    · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j.1, j.2⟩) h
  | zero => rw [inner_zero_right]
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]

end GlobalKTheory.Config
