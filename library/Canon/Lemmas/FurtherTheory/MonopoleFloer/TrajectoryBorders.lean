/-
The border that orients a monopole trajectory and the sign that it gives.
-/
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.Supplements.Monopole.GluingSign
import Canon.MonopoleFloer.Orientation

/-!
# The border of a trajectory

A border that orients a trajectory compares the orientations of its ends.  So its index is that of
the end minus that of the start, up to an even number.  A reversed equation reverses the sign.

## Main results

* `FurtherTheory.neg_one_pow_mul_of_isGluingSign`: **the parities** of the indices.
* `FurtherTheory.isGluingSign_negRow`: the border with a reversed equation.
-/

open scoped Manifold ContDiff
open Manifold MonopoleFloer Set
open Supplements (IsGluingSign)
open SingularInstanton (Border)

namespace FurtherTheory

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {γ : ℝ → BlownUp Y} {b f g : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}

/-- **The parity of the index at the end** of a trajectory is that at its start times that of the
border between them. -/
theorem neg_one_pow_mul_of_isGluingSign {k k' : ExtendedPath Y → ExtendedPath Y}
    (h : IsGluingSign he u q γ b f (g.transport k k') σ) :
    (-1 : ℤ) ^ (b.n + b.m) * (-1) ^ (f.n + f.m) = (-1) ^ (g.n + g.m) := by
  obtain ⟨hσ, ⟨c, ⟨i, l, ψ, Q, M, rfl, -, -⟩, T, hT⟩, -⟩ := h
  have h1 := (hT T le_rfl).index_eq hσ.ne_zero
  rcases b with ⟨m₁, n₁, _, _, _⟩
  rcases f with ⟨m₂, n₂, _, _, _⟩
  rcases g with ⟨m₃, n₃, _, _, _⟩
  change n₁ + n₂ + (i * 2 + m₃) = l * 2 + n₃ + (m₁ + m₂) at h1
  change (-1 : ℤ) ^ (n₁ + m₁) * (-1) ^ (n₂ + m₂) = (-1) ^ (n₃ + m₃)
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n₃ + m₃)]
  congr 1
  omega

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- The forms that evaluate paths are closed under negation. -/
theorem neg_mem_evalForms {l : ExtendedPath Y → ℝ} (hl : l ∈ evalForms Y) :
    (fun v => -l v) ∈ evalForms Y := by
  obtain ⟨p, a, w, z, rfl⟩ := hl
  refine ⟨p, -a, -w, -z, funext fun v => ?_⟩
  simp [inner_neg_left, Finset.sum_neg_distrib]
  ring

/-- A reversed equation reverses the sign with which the border glues. -/
private theorem gluesWithSign_negRow {c : Border (ExtendedPath Y) (ExtendedPath Y)}
    (h : GluesWithSign he u q γ b c f g σ) (i : Fin b.n) :
    GluesWithSign he u q γ (b.negRow i) c f g (-σ) := by
  obtain ⟨T₀, hT⟩ := h
  refine ⟨T₀, fun T hT₀ => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, (b.negRow i).transport (shift T) (shift (-T)) =
      (b.transport (shift T) (shift (-T))).negRow j := by
    obtain ⟨m, n, ψ, Q, N⟩ := b
    exact ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := Border.negRow_append (b.transport (shift T) (shift (-T)))
    (f.transport (shift (-T)) (shift T)) j
  obtain ⟨-, F, hF⟩ := (hT T hT₀).1 0 ⟨le_rfl, zero_le_one⟩
  rw [hj, hk]
  exact (hT T hT₀).negRow_left (fun _ => neg_mem_evalForms) (hF ▸ F.zero_mem)
    (fun a ha a' ha' => by rw [← hF] at ha ha' ⊢; exact F.sub_mem ha ha') k

/-- **A reversed equation** of the border reverses the sign of the trajectory. -/
theorem isGluingSign_negRow (h : IsGluingSign he u q γ b f g σ) (i : Fin b.n) :
    IsGluingSign he u q γ (b.negRow i) f g (-σ) := by
  obtain ⟨hu, ⟨c, hc, hg⟩, huniq⟩ := h
  refine ⟨hu.neg, ⟨c, hc, gluesWithSign_negRow hg i⟩, fun c' τ hc' hτ hg' => ?_⟩
  have h' := gluesWithSign_negRow hg' i
  rw [Border.negRow_negRow] at h'
  rw [← huniq c' (-τ) hc' hτ.neg h', neg_neg]

end FurtherTheory
