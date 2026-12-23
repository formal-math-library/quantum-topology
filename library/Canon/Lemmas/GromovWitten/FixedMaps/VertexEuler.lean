/-
The part of a vertex in the virtual normal bundle of the fixed maps.
-/
import Canon.Lemmas.GromovWitten.ELSV.EulerClasses
import Canon.Lemmas.FurtherNotions.FixedLocus.Vertex

/-!
# The bundles of a vertex

A torus acts on the vector spaces of a curve bundle with a weight `a`.  Then the bundle has an
equivariant Euler class, the value at `a` of the polynomial whose coefficients are its Chern
classes.  The bundles over the space of a contracted curve `C` that enter the virtual normal bundle
are the space `H¹(C, 𝒪)`, dual to that of the differentials, and the tangent lines at the nodes.

## Main definitions

* `GromovWitten.CurveBundle.eulerAt`: the Euler class for a weight.

## Main results

* `GromovWitten.eulerAt_dual_hodgeBundle`, `GromovWitten.eulerAt_tangentBundle`.
* `GromovWitten.FixedMaps.vertexClass_mul_eulerAt`: the class of a vertex is a quotient of Euler
  classes of bundles.
-/

open Finset FurtherTheory Polynomial FurtherNotions StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

variable {g n : ℕ} {ι : Type} [Fintype ι]

/-- The **equivariant Euler class** of a curve bundle on whose fibres a torus acts with the weight
`a`: the sum of the `c_(r - j) a ^ j`, for the Chern classes `c_j` and the rank `r`. -/
def CurveBundle.eulerAt (V : CurveBundle g n fun _ : ι => 1) (hg : 2 < 2 * g + n) (a : ℂ) :
    evenRing (Moduli g n) :=
  ∑ j ∈ range (Fintype.card ι + 1), a ^ j •
    ⟨(V.eulerPolynomial (fun _ => one_pos) hg).coeff j, isEvenClass_of_isPureDegree
      (even_two_mul _) (V.isPureDegree_coeff_eulerPolynomial (fun _ => one_pos) hg j)⟩

theorem CurveBundle.coe_eulerAt (V : CurveBundle g n fun _ : ι => 1) (hg : 2 < 2 * g + n) (a : ℂ) :
    (V.eulerAt hg a : ComplexCohomology (Moduli g n)) =
      (V.eulerPolynomial (fun _ => one_pos) hg).eval (algebraMap ℂ _ a) := by
  rw [eulerAt, coe_sum_evenRing, eval_eq_sum_range' (Nat.lt_succ_of_le
    (V.natDegree_eulerPolynomial_le (fun _ => one_pos) hg))]
  refine sum_congr rfl fun j _ => ?_
  rw [Subalgebra.coe_smul, ← map_pow, ← Algebra.commutes, Algebra.smul_def]

/-- The Euler class of a trivial bundle. -/
theorem CurveBundle.eulerAt_trivial (hg : 2 < 2 * g + n) (a : ℂ) :
    (trivial g n fun _ : ι => 1).eulerAt hg a = algebraMap ℂ _ (a ^ Fintype.card ι) := by
  refine Subtype.ext ?_
  rw [coe_eulerAt, eulerPolynomial_trivial, Nat.cast_one, prod_const_one, one_smul, C_1, one_mul,
    ← monomial_one_right_eq_X_pow, eval_monomial, one_mul, ← map_pow]
  rfl

/-- The space `H¹(C, 𝒪)` of the curves, dual to that of the regular differentials. -/
theorem eulerAt_dual_hodgeBundle (hg : 2 < 2 * g + n) (a : ℂ) :
    (hodgeBundle g n).dual.eulerAt hg a = dualHodgeClass g n a := by
  refine Subtype.ext ?_
  rw [CurveBundle.eulerAt, dualHodgeClass, coe_sum_evenRing, coe_sum_evenRing, Fintype.card_fin,
    ← sum_range_reflect, (existsUnique_hodgeClasses g n).unique
      (existsUnique_hodgeClasses g n).choose_spec.1 (isHodgeClasses_hodgeClass g n)]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ g := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [show g + 1 - 1 - j = g - j by omega, Subalgebra.coe_smul, Subalgebra.coe_smul]
  refine (congrArg (_ • ·) (CurveBundle.coeff_eulerPolynomial_dual _ hg
    (fun _ => one_pos) _)).trans ?_
  rw [← coe_hodgeClass hg hj, Fintype.card_fin, smul_smul]
  refine congrArg (· • _) ?_
  rw [mul_comm, show g + (g - j) = j + 2 * (g - j) by omega, pow_add, pow_mul, neg_one_sq,
    one_pow, mul_one]

/-- The tangent lines of the curves at a marked point. -/
theorem eulerAt_tangentBundle (hg : 2 < 2 * g + n) (i : Fin n) (a : ℂ) :
    (tangentBundle (g := g) i).eulerAt hg a = algebraMap ℂ _ a - cotangentClass i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  refine Subtype.ext ?_
  rw [CurveBundle.coe_eulerAt, eulerPolynomial_tangentBundle, eval_sub, eval_X, eval_C]
  rfl

namespace FixedMaps

variable {r : ℕ} (w : Fin r → ℂ) (z : List ℂ) (a : List ℕ)

/-- The special points of a contracted curve are its nodes and its marked points. -/
theorem numPoints_eq (h : 2 < 2 * g + z.length + a.length) :
    FixedLocus.numPoints g z.length a.length = z.length + a.length := by
  rw [FixedLocus.numPoints]
  split_ifs <;> omega

/-- The **part of a contracted curve** `C` in the integral over a fixed locus, for the torus weights
`w` of the tangent space `T` at its image and `z` of the tangent lines `T_j` of the other components
at its nodes.  It is the product of the powers of the cotangent line classes at the marked points
with the Euler classes of `H¹(C, 𝒪) ⊗ T` and of `T` at every node, over those of `T = H⁰(C, 𝒪) ⊗ T`
and of the smoothings `T_(x_j) C ⊗ T_j` of the nodes. -/
theorem vertexClass_mul_eulerAt (h : 2 < 2 * g + z.length + a.length) (hw : ∀ t, w t ≠ 0)
    (hz : ∀ x ∈ z, x ≠ 0) :
    have hN := numPoints_eq z a h
    have hg : 2 < 2 * g + FixedLocus.numPoints g z.length a.length := by omega
    FixedLocus.vertexClass g w z a * (algebraMap ℂ _ (∏ t, w t) *
      ∏ j : Fin z.length, (tangentBundle (g := g) ⟨j, by omega⟩).eulerAt hg z[j]) =
      (∏ t, (hodgeBundle g _).dual.eulerAt hg (w t)) * algebraMap ℂ _ ((∏ t, w t) ^ z.length) *
        ∏ j : Fin a.length, cotangentClass ⟨z.length + j, by omega⟩ ^ a[j] := by
  intro hN hg
  have hψ : ∀ j (hj : j < FixedLocus.numPoints g z.length a.length),
      FixedLocus.psi g z a j = cotangentClass ⟨j, hj⟩ := fun j hj => dif_pos hj
  have hu : ∀ j : Fin z.length, IsUnit (algebraMap ℂ (evenRing (Moduli g _)) z[j] -
      cotangentClass (⟨j, by omega⟩ : Fin (FixedLocus.numPoints g z.length a.length))) := by
    intro j
    rw [sub_eq_add_neg]
    refine IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ⟨_, Subtype.ext
      (DeligneMumford.psi_pow_eq_zero _ (Nat.lt_succ_self _))⟩) ?_ (Commute.all _ _)
    exact (IsUnit.mk0 z[j] (hz _ (List.getElem_mem _))).map _
  have h1 : (∏ t, w t) ^ ((z.length : ℤ) - 1) * ∏ t, w t = (∏ t, w t) ^ z.length := by
    rw [← zpow_add_one₀ (prod_ne_zero_iff.2 fun t _ => hw t), sub_add_cancel, zpow_natCast]
  have h2 : (∏ j : Fin z.length, Ring.inverse (algebraMap ℂ (evenRing (Moduli g _)) z[j] -
      FixedLocus.psi g z a j)) * ∏ j : Fin z.length, (algebraMap ℂ _ z[j] -
        cotangentClass ⟨j, by omega⟩) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j _ => by rw [hψ j (by omega)]; exact Ring.inverse_mul_cancel _ (hu j)
  simp only [eulerAt_dual_hodgeBundle, eulerAt_tangentBundle]
  rw [FixedLocus.vertexClass, FixedLocus.mapClass, FixedLocus.curveClass, if_pos h, ← h1, map_mul]
  simp only [FixedLocus.markClass, if_pos h]
  have h3 : ∏ j : Fin a.length, FixedLocus.psi g z a (z.length + j) ^ a[j] =
      ∏ j : Fin a.length, cotangentClass ⟨z.length + j, by omega⟩ ^ a[j] :=
    prod_congr rfl fun j _ => by rw [hψ]
  rw [← h3]
  linear_combination (algebraMap ℂ _ ((∏ t, w t) ^ ((z.length : ℤ) - 1)) *
    (∏ t, dualHodgeClass g _ (w t)) * algebraMap ℂ _ (∏ t, w t) *
      ∏ j : Fin a.length, FixedLocus.psi g z a (z.length + j) ^ a[j]) * h2

end FixedMaps

end GromovWitten
