import Canon.Lemmas.Cluster.PathOrdered
import Canon.Lemmas.Cluster.Positivity.Exponents
import Canon.Published3.Cluster.WallDerivation

/-!
# The skew form of an exchange matrix

The proof of positivity packs a skew-symmetric exchange matrix into the form
`Cluster.Positivity.classicalForm`: an exponent and a linear form for each degree. These are the
data of the official derivations `Published3.Cluster.wallDerivation`, which determine them.

## Main results

* `Published3.Links.SkewForm.eq_classicalForm_iff`: the form is the one read off the derivations.
-/

namespace Published3.Links.SkewForm

open AddMonoidAlgebra Cluster.Positivity

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  (hB : ∀ i j : ex, B i j = -B j i)

/-- The derivation of a degree multiplies a monomial by the value of the linear form and adds the
exponent. -/
theorem wallDerivation_single_one (v : ex →₀ ℕ) (m : ι → ℤ) :
    Published3.Cluster.wallDerivation ℚ B (fun j => v j) (single m 1) =
      single (m + (classicalForm hB).expo v) ((classicalForm hB).normal v m) := by
  rw [Published3.Cluster.wallDerivation, Derivation.smul_apply, eulerDerivation_single, smul_eq_mul,
    single_mul_single, one_mul, add_comm, classicalForm_normal, Cluster.wallHeight,
    Cluster.dotProduct_wallNormal_eq]
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply,
    Pi.evalAddMonoidHom_apply, Int.coe_castAddHom, mul_one]
  push_cast
  simp only [zsmul_eq_mul, mul_comm, Int.cast_natCast]
  rfl

/-- **The skew form agrees.**  The form of the proofs is the only one whose exponents and linear
forms are those of the official derivations. -/
theorem eq_classicalForm_iff (S : SkewForm ex (ι → ℤ)) :
    S = classicalForm hB ↔ ∀ v m,
      Published3.Cluster.wallDerivation ℚ B (fun j => v j) (single m 1) =
        single (m + S.expo v) (S.normal v m) := by
  refine ⟨fun h v m => h ▸ wallDerivation_single_one hB v m, fun h => ?_⟩
  simp only [wallDerivation_single_one hB, single_inj, add_right_inj] at h
  have hn : S.normal = (classicalForm hB).normal := by
    refine AddMonoidHom.ext fun v => AddMonoidHom.ext fun m => ?_
    rcases h v m with h | h
    exacts [h.2.symm, h.2.trans h.1.symm]
  have he : S.expo = (classicalForm hB).expo := by
    classical
    refine Finsupp.addHom_ext fun j n => ?_
    rcases h (.single j n) (Pi.single j 1) with h | h
    · exact h.1.symm
    · have h0 := h.1
      rw [classicalForm_normal, Cluster.wallHeight, Cluster.dotProduct_wallNormal_eq,
        Finset.sum_eq_single j (fun i _ hi => by simp [Finsupp.single_eq_of_ne hi]) (by simp)] at h0
      obtain rfl : n = 0 := by simpa using h0
      simp
  obtain ⟨e, n, hen⟩ := S
  subst hn
  subst he
  rfl

end Published3.Links.SkewForm
