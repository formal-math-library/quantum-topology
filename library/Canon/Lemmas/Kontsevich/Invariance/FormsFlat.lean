/-
The Knizhnik–Zamolodchikov forms of the edges of a picture commute and are closed.
-/
import Canon.Lemmas.StrandChord.Flat
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.Analysis.PartialDeriv

/-!
# The Knizhnik–Zamolodchikov forms are flat

The connection of the Kontsevich integral is `∑ d log (z_e - z_f) t_{ef}`, the sum over the
pairs `e < f` of edges, with `t_{ef}` the chord joining the two edges.  Its coefficients along
two directions commute in the algebra of chord diagrams (the four-term relation and Arnold's
identity), and each form `d log (z_e - z_f)` is closed.

## Main definitions

* `Kontsevich.Invariance.chordLetter`: the chord of a pair `e < f`, of degree one.
* `Kontsevich.Invariance.kzCoeff`: the coefficient `(u_e - u_f) / (z_e - z_f)` of a pair of
  edges of a set `S`.

## Main results

* `Kontsevich.Invariance.chord_forms_commute`: the coefficients of the connection along two
  directions commute.
* `Kontsevich.Invariance.deriv_logDeriv_comm`: the logarithmic form is closed.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The chord joining the two edges of a pair `e < f`, an element of degree one of the algebra
of chord diagrams on the edges; zero for the other pairs. -/
def chordLetter (c : ℕ) (q : Fin c × Fin c) : StrandChord.ChordAlgebra.degreePart ℂ (Fin c) 1 :=
  if q.1 < q.2 then StrandChord.ChordAlgebra.chordPart ℂ 1 q.1 q.2 else 0

/-- The coefficient of the pair `q` in the form of the edges in `S` at the positions `z` with the
velocities `u`. -/
def kzCoeff {c : ℕ} (S : Finset (Fin c)) (z u : Fin c → ℂ) (q : Fin c × Fin c) : ℂ :=
  if q.1 ∈ S ∧ q.2 ∈ S then (u q.1 - u q.2) / (z q.1 - z q.2) else 0

/-- The form of the edges in `S` at the positions `z` with the velocities `u` is the sum over the
increasing pairs `e < f` of different edges of `S` of `(u_e - u_f) / (z_e - z_f)` times the
chord of the pair. -/
theorem sum_kzCoeff_smul_chordLetter {c : ℕ} (S : Finset (Fin c)) (z u : Fin c → ℂ) :
    ∑ q, kzCoeff S z u q • (chordLetter c q : StrandChord.ChordAlgebra ℂ (Fin c)) =
      ∑ e ∈ S.offDiag with e.1 < e.2, ((u e.1 - u e.2) / (z e.1 - z e.2)) •
        StrandChord.ChordAlgebra.of ℂ (Fin c) (StrandChord.Diagram.chord e.1 e.2) := by
  have key (q : Fin c × Fin c) :
      kzCoeff S z u q • (chordLetter c q : StrandChord.ChordAlgebra ℂ (Fin c)) =
        if q ∈ S.offDiag then (if q.1 < q.2 then ((u q.1 - u q.2) / (z q.1 - z q.2)) •
          StrandChord.ChordAlgebra.of ℂ (Fin c) (StrandChord.Diagram.chord q.1 q.2) else 0)
        else 0 := by
    unfold kzCoeff chordLetter
    by_cases hlt : q.1 < q.2
    · by_cases hS : q.1 ∈ S ∧ q.2 ∈ S
      · simp [hlt, hS, hlt.ne, StrandChord.ChordAlgebra.coe_chordPart]
      · have : ¬ (q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 ≠ q.2) := fun h => hS ⟨h.1, h.2.1⟩
        simp [hS, this]
    · simp [hlt]
  rw [Finset.sum_filter]
  simp_rw [key]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **The Knizhnik–Zamolodchikov forms commute.**  For points `z e` of the plane, pairwise
distinct for `e` in `S`, and two families `u`, `v` of velocities, the sums over the pairs
`e < f` in `S` of `(u_e - u_f) / (z_e - z_f)` and of `(v_e - v_f) / (z_e - z_f)` times the chord
of the pair commute: the four-term relation and Arnold's identity. -/
theorem chord_forms_commute {c : ℕ} (S : Finset (Fin c)) (z u v : Fin c → ℂ)
    (hz : Set.InjOn z S) :
    (∑ q, kzCoeff S z u q • (chordLetter c q : StrandChord.ChordAlgebra ℂ (Fin c))) *
      (∑ q, kzCoeff S z v q • (chordLetter c q : StrandChord.ChordAlgebra ℂ (Fin c))) =
    (∑ q, kzCoeff S z v q • (chordLetter c q : StrandChord.ChordAlgebra ℂ (Fin c))) *
      ∑ q, kzCoeff S z u q • (chordLetter c q : StrandChord.ChordAlgebra ℂ (Fin c)) := by
  rw [sum_kzCoeff_smul_chordLetter, sum_kzCoeff_smul_chordLetter]
  exact (StrandChord.ChordAlgebra.commute_sum_dlog S z u v hz).eq

/-- **The logarithmic form is closed.**  For a jointly smooth function `ζ` without zeros the
derivative in `ξ` of `∂_t ζ / ζ` is the derivative in `t` of `∂_ξ ζ / ζ`. -/
theorem deriv_logDeriv_comm {ζ : ℝ → ℝ → ℂ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hζ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ζ p.1 p.2) O) {ξ t : ℝ} (h : (ξ, t) ∈ O)
    (hne : ζ ξ t ≠ 0) :
    deriv (fun x => deriv (fun s => ζ x s) t / ζ x t) ξ =
      deriv (fun s => deriv (fun x => ζ x s) ξ / ζ ξ s) t := by
  have h1 := ((Analysis.hasDerivAt_fst_of_contDiffOn (f := fun x s => deriv (fun s' => ζ x s') s)
    hO (Analysis.contDiffOn_deriv_snd hO hζ) h).fun_div
    (Analysis.hasDerivAt_fst_of_contDiffOn hO hζ h) hne).deriv
  have h2 := ((Analysis.hasDerivAt_snd_of_contDiffOn (f := fun x s => deriv (fun x' => ζ x' s) x)
    hO (Analysis.contDiffOn_deriv_fst hO hζ) h).fun_div
    (Analysis.hasDerivAt_snd_of_contDiffOn hO hζ h) hne).deriv
  rw [h1, h2, Analysis.deriv_deriv_comm hO hζ h, mul_comm (deriv (fun s => ζ ξ s) t)]

end Invariance

end Kontsevich

end
