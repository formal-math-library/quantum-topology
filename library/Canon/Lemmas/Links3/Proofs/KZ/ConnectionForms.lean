import Canon.KZ.FormalEquation
import Canon.Lemmas.StrandChord.Chords
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Configuration
import Canon.StrandChord.KZConnection
import Canon.Topology.Knot.Kontsevich.KZOneForm

/-!
# The Knizhnik–Zamolodchikov form on real configurations

`Canon.NilpotentODE.configForm T` is the form `∑_{i < j} T i j d log (x i - x j)` on configurations
of distinct real points, for a symmetric family `T` of elements of a normed algebra. It is made of
the official forms `KnizhnikZamolodchikov.oneForm`; for the chords divided by `2 π i` it is the form
`KZ.IsFormalSolutionOn.form` of the formal equation, and on three points in the positions `0`, `t`
and `1` it is the reduced form `StrandChord.kzConnectionForm`.

## Main results

* `configForm_eq_sum_oneForm`: the form in terms of the forms `ω i j`.
* `configForm_eq_form`: the form of the formal equation.
* `configForm_eq_kzConnectionForm`: the reduced form.
-/

noncomputable section

open Canon.NilpotentODE

namespace Published3.Links.KZ

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- A sum over ordered pairs of a symmetric function is twice the sum over the pairs in
increasing order. -/
theorem sum_sum_eq_two_smul {M : Type*} [AddCommMonoid M] {f : Fin n → Fin n → M}
    (hf : ∀ a b, f a b = f b a) (h0 : ∀ a, f a a = 0) :
    ∑ a, ∑ b, f a b = 2 • ∑ a, ∑ b, if a < b then f a b else 0 := by
  have h (a b : Fin n) :
      f a b = (if a < b then f a b else 0) + if b < a then f b a else 0 := by
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [hab, hab.not_gt]
    · simp [h0]
    · simp [hab, hab.not_gt, hf a b]
  rw [two_smul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b

/-- The form as a sum over the pairs in increasing order. -/
theorem configForm_eq_sum_lt {T : Fin n → Fin n → 𝔸} (hT : ∀ a b, T a b = T b a)
    (x v : Fin n → ℝ) :
    configForm T x v = ∑ a, ∑ b, if a < b then dlogSub x a b v • T a b else 0 := by
  rw [configForm_apply, sum_sum_eq_two_smul (fun a b => by rw [dlogSub_comm, hT])
    (fun a => by simp [dlogSub]), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- **The Knizhnik–Zamolodchikov form is made of the forms `ω i j`**: at a configuration `x` of
distinct real points the form `Canon.NilpotentODE.configForm` of a symmetric family `T` is the sum
over the pairs `i < j` of `T i j` times the value of the official form
`KnizhnikZamolodchikov.oneForm`. -/
theorem configForm_eq_sum_oneForm {T : Fin n → Fin n → 𝔸} (hT : ∀ a b, T a b = T b a)
    {x : Fin n → ℝ} (hx : Function.Injective x) (v : Fin n → ℝ) :
    configForm T x v = ∑ a, ∑ b, if h : a < b then
      KnizhnikZamolodchikov.oneForm a b h.ne
        ⟨fun c => (x c : ℂ), fun _ _ hij e => hij (hx (Complex.ofReal_injective e))⟩
        (fun c => (v c : ℂ)) • T a b else 0 := by
  rw [configForm_eq_sum_lt hT]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a < b
  · rw [if_pos h, dif_pos h, ← Complex.coe_smul]
    congr 1
    simp [dlogSub, KnizhnikZamolodchikov.oneForm, div_eq_inv_mul]
  · rw [if_neg h, dif_neg h]

/-- The values at the chords `u i j`, divided by `2 π i`, of a linear map on the completed algebra
of horizontal chord diagrams. -/
def chordFamily (φ : GradedCompletion (ChordDiagram.HorizontalAlgebra.gradedPart ℂ n) →ₗ[ℂ] 𝔸)
    (a b : Fin n) : 𝔸 :=
  if h : a = b then 0
  else φ ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • KZ.IsFormalSolutionOn.chord n a b h)

/-- **The Knizhnik–Zamolodchikov form is the form of the formal equation**: for the chords divided
by `2 π i`, seen in a normed algebra through any linear map `φ` on the completed algebra of
horizontal chord diagrams, the form `Canon.NilpotentODE.configForm` is the value of `φ` at the
official form `KZ.IsFormalSolutionOn.form`, at all configurations of real points. -/
theorem configForm_eq_form
    (φ : GradedCompletion (ChordDiagram.HorizontalAlgebra.gradedPart ℂ n) →ₗ[ℂ] 𝔸)
    (x v : Fin n → ℝ) :
    configForm (chordFamily φ) x v =
      φ (KZ.IsFormalSolutionOn.form n (fun c => (x c : ℂ)) fun c => (v c : ℂ)) := by
  have hT (a b : Fin n) : chordFamily φ a b = chordFamily φ b a := by
    rcases eq_or_ne a b with rfl | h
    · rfl
    · have hc : KZ.IsFormalSolutionOn.chord n a b h = KZ.IsFormalSolutionOn.chord n b a h.symm :=
        congrArg (GradedCompletion.ofHomogeneous _ 1)
          (Subtype.ext (ChordDiagram.HorizontalAlgebra.chord_comm ℂ a b h))
      rw [chordFamily, chordFamily, dif_neg h, dif_neg h.symm, hc]
  rw [configForm_eq_sum_lt hT, KZ.IsFormalSolutionOn.form, LinearMap.smul_apply,
    LinearMap.sum_apply, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.sum_apply, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a < b
  · rw [if_pos h, dif_pos h, chordFamily, dif_neg h.ne, ← Complex.coe_smul,
      LinearMap.smulRight_apply, smul_comm, map_smul]
    simp [dlogSub, div_eq_inv_mul]
  · rw [if_neg h, dif_neg h, LinearMap.zero_apply, smul_zero, map_zero]

/-- **The Knizhnik–Zamolodchikov form restricts to the reduced form**: for three points in the
positions `0`, `t` and `1`, of which the middle one moves, and for the chords on three strands
divided by `2 π i`, seen in a normed algebra through any linear map `φ`, the form
`Canon.NilpotentODE.configForm` is the value of `φ` at the official form
`StrandChord.kzConnectionForm`. -/
theorem configForm_eq_kzConnectionForm
    (φ : StrandChord.CompletedChordAlgebra ℂ (Fin 3) →ₗ[ℂ] 𝔸) (t s : ℝ) :
    configForm (fun a b => φ ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        StrandChord.CompletedChordAlgebra.ofDiagram ℂ (StrandChord.Diagram.chord a b)))
        ![0, t, 1] ![0, s, 0] =
      φ (StrandChord.kzConnectionForm t s) := by
  rw [configForm_eq_sum_lt fun a b => ?_]
  · simp only [Fin.sum_univ_three]
    simp [dlogSub, StrandChord.kzConnectionForm, div_eq_mul_inv, ← Complex.coe_smul, mul_comm]
  · rcases eq_or_ne a b with rfl | h
    · rfl
    · rw [StrandChord.Diagram.chord_comm h]

end Published3.Links.KZ

end
