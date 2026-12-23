import Canon.Lemmas.Kontsevich.Milnor.ConnectionChart
import Canon.Lemmas.Kontsevich.Milnor.ConnectionFlat
import Canon.Published2.FormalConnection.Fuchsian
import Canon.Published2.FormalConnection.Strands

/-!
# Formal connection forms

The proofs on the Milnor invariants write the formal connection forms of a punctured plane and of
the complement of a string picture by the coefficients of their words.  These are the coefficients
of the official forms.

## Main statements

* `Published2.Links.Kontsevich.faceForm_eq`: the form of a punctured plane.
* `Published2.Links.Kontsevich.connection_eq`: the form of a string picture.
-/

open Kontsevich.Milnor

namespace Published2.Links.Kontsevich

variable {m : ℕ}

/-- **The connection form of a plane with punctures on the real line** of the proofs is the official
one with the opposite residues: at every word they have the same coefficient. -/
theorem faceForm_eq (p : Fin m → ℝ) (r : Fin m → List (Fin m) → ℂ) (w : List (Fin m)) (z v : ℂ) :
    faceForm p r w z v = FormalConnection.fuchsianForm (fun l => (p l : ℂ)) (-r) z v w := by
  simp [faceForm_apply, FormalConnection.fuchsianForm, div_eq_inv_mul, mul_comm]

open Classical in
/-- **The connection form of a string picture** of the proofs has at every word and every height the
coefficient of the official form of the strands at this height, with their directions. -/
theorem connection_eq (M : StringPicture m) (Θ : Fin M.c → ℝ → List (Fin m) → ℂ)
    (w : List (Fin m)) (x v : ℂ × ℝ) :
    M.connection Θ w x v = FormalConnection.strandForm (F := {f // M.Alive f x.2})
      (fun f => if M.up f then 1 else -1) (fun f => M.pos f) (fun f => Θ f) x v w := by
  rw [M.connection_apply, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  rw [FormalConnection.strandForm, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Finset.subtype_univ]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  cases h : M.up f <;> simp [StringPicture.dir, h] <;> ring

end Published2.Links.Kontsevich
