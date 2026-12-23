import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# The signs of the crossings of black and red strands

For a Stendhal triple `s`, let `N(s)` be the number of pairs of a black strand and a red strand
in which the black strand stands on the left. A crossing of a black strand with a red strand
changes `N` by one; the other generating diagrams keep it. So the element
`u = ∑ (-1)^{N(s)} e(s)` of `T^λ`, whose square is `1`, conjugates every diagram to itself up
to the sign `(-1)^c`, where `c` is the number of its crossings of black with red strands:
`x ↦ u x u` is the automorphism of `T^λ` that changes the sign of these crossings.

* `KLR.StendhalTriple.redLeftCount s`: the number `N(s)`.
* `KLR.TensorProductAlgebra.signUnit Q lam ν`: the element `u`.
* `KLR.TensorProductAlgebra.signConj Q lam ν`: the map `x ↦ u x u`.
* `KLR.TensorProductAlgebra.signConj_mk_up`: the crossing `up` of a step goes to its negative.
-/

universe u v

namespace KLR

variable {I : Type u}

namespace StendhalTriple

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The number of pairs of a black strand and a red strand of the triple in which the black
strand stands on the left of the red strand. -/
def redLeftCount (s : StendhalTriple lam ν) : ℕ :=
  ∑ m, (s.kappa m : ℕ)

/-- A step moves one black strand from the right of a red strand to its left. -/
theorem Step.redLeftCount_eq {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    t.redLeftCount = s.redLeftCount + 1 := by
  have h1 : ∑ x ∈ Finset.univ.erase m, (t.kappa x : ℕ) =
      ∑ x ∈ Finset.univ.erase m, (s.kappa x : ℕ) :=
    Finset.sum_congr rfl fun m' hm' => congrArg Fin.val (h.2.2 m' (Finset.ne_of_mem_erase hm'))
  unfold StendhalTriple.redLeftCount
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
    ← Finset.add_sum_erase _ (fun m => (s.kappa m : ℕ)) (Finset.mem_univ m), h1, h.2.1]
  omega

end StendhalTriple

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- The sum of the idempotents `e(s)` of `T^λ` with the signs `(-1)^{N(s)}`, where `N(s)` counts
the pairs of a black strand on the left of a red strand. -/
noncomputable def signUnit : TensorProductAlgebra Q lam ν :=
  ∑ s : StendhalTriple lam ν, (-1 : k) ^ s.redLeftCount • idem Q lam s

variable {ν}

/-- The element `u` acts on the idempotent `e(s)` from the left by the sign `(-1)^{N(s)}`. -/
theorem signUnit_mul_idem (s : StendhalTriple lam ν) :
    signUnit Q lam ν * idem Q lam s = (-1 : k) ^ s.redLeftCount • idem Q lam s := by
  refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single s (fun t _ hts => ?_)
    fun h => absurd (Finset.mem_univ s) h).trans ?_)
  · rw [smul_mul_assoc, idem_mul_idem_of_ne Q lam hts, smul_zero]
  · rw [smul_mul_assoc, idem_mul_idem]

/-- The element `u` acts on the idempotent `e(s)` from the right by the sign `(-1)^{N(s)}`. -/
theorem idem_mul_signUnit (s : StendhalTriple lam ν) :
    idem Q lam s * signUnit Q lam ν = (-1 : k) ^ s.redLeftCount • idem Q lam s := by
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single s (fun t _ hts => ?_)
    fun h => absurd (Finset.mem_univ s) h).trans ?_)
  · rw [mul_smul_comm, idem_mul_idem_of_ne Q lam hts.symm, smul_zero]
  · rw [mul_smul_comm, idem_mul_idem]

variable (ν)

/-- The square of the element `u` is the unit. -/
theorem signUnit_mul_self : signUnit Q lam ν * signUnit Q lam ν = 1 := by
  refine (Finset.sum_mul _ _ _).trans (Eq.trans ?_ (sum_idem Q lam))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc, idem_mul_signUnit, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_smul]

/-- The conjugation `x ↦ u x u` of `T^λ` with the element `u`: the linear and multiplicative map
that changes the sign of every crossing of a black strand with a red strand. -/
noncomputable def signConj : TensorProductAlgebra Q lam ν →ₙₐ[k] TensorProductAlgebra Q lam ν where
  toFun x := signUnit Q lam ν * x * signUnit Q lam ν
  map_smul' c x := by
    simp only [mul_smul_comm, smul_mul_assoc, MonoidHom.id_apply]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' x y := by rw [mul_add, add_mul]
  map_mul' x y := by
    calc signUnit Q lam ν * (x * y) * signUnit Q lam ν
        = signUnit Q lam ν * x * 1 * (y * signUnit Q lam ν) := by
          simp only [mul_assoc, one_mul]
      _ = signUnit Q lam ν * x * signUnit Q lam ν * (signUnit Q lam ν * y * signUnit Q lam ν) := by
          rw [← signUnit_mul_self Q lam ν]
          simp only [mul_assoc]

/-- The conjugation with `u` is the map `x ↦ u x u`. -/
theorem signConj_apply (x : TensorProductAlgebra Q lam ν) :
    signConj Q lam ν x = signUnit Q lam ν * x * signUnit Q lam ν :=
  rfl

variable {ν}

/-- The conjugation with `u` changes the sign of the crossing `up` of a step. -/
theorem signConj_mk_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    signConj Q lam ν (mk Q lam (StendhalAlgebra.up Q lam h)) =
      -mk Q lam (StendhalAlgebra.up Q lam h) := by
  have h1 : mk Q lam (StendhalAlgebra.up Q lam h) =
      idem Q lam t * mk Q lam (StendhalAlgebra.up Q lam h) * idem Q lam s := by
    conv_lhs => rw [← StendhalAlgebra.idem_mul_up_mul_idem Q lam h, map_mul, map_mul]
    rfl
  rw [signConj_apply]
  conv_lhs => rw [h1]
  calc signUnit Q lam ν * (idem Q lam t * mk Q lam (StendhalAlgebra.up Q lam h) * idem Q lam s) *
        signUnit Q lam ν
      = signUnit Q lam ν * idem Q lam t * mk Q lam (StendhalAlgebra.up Q lam h) *
          (idem Q lam s * signUnit Q lam ν) := by simp only [mul_assoc]
    _ = -(idem Q lam t * mk Q lam (StendhalAlgebra.up Q lam h) * idem Q lam s) := by
        have h2 : (-1 : k) ^ (s.redLeftCount + 1 + s.redLeftCount) = -1 := by
          rw [show s.redLeftCount + 1 + s.redLeftCount = 2 * s.redLeftCount + 1 by ring, pow_succ,
            pow_mul, neg_one_sq, one_pow, one_mul]
        rw [signUnit_mul_idem, idem_mul_signUnit, h.redLeftCount_eq, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul, ← pow_add, h2]
        rw [Algebra.smul_def, map_neg, map_one, neg_one_mul]
    _ = -mk Q lam (StendhalAlgebra.up Q lam h) := by rw [← h1]

variable (ν)

/-- The element `u` has degree `0`. -/
theorem signUnit_mem_grading (c : I → I → ℤ) (d : I → ℤ) :
    signUnit Q lam ν ∈ grading c d Q lam ν 0 :=
  Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
    (mk_mem_grading Q lam c d (StendhalAlgebra.idem_mem_grading Q lam c d s))

end TensorProductAlgebra

end KLR
