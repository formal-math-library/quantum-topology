/-
The leading coefficient of the equivariant Euler class.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Euler
import Canon.Lemmas.GromovWitten.Orbibundle.FibreEuler

/-!
# The leading coefficient of the Euler class

The equivariant Euler class of an orbibundle is a polynomial whose leading coefficient is the
product of the weights.  It is the only polynomial of its degree with this coefficient that
vanishes on the non-zero vectors.

## Main results

* `GromovWitten.Orbibundle.coeff_eulerPolynomial`: the leading coefficient.
* `GromovWitten.Orbibundle.eq_eulerPolynomial`: uniqueness.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

variable {D m : ℕ} {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B]
  {chart : B → OrbifoldChart D B} {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)

/-- The degree of the Euler class is at most the rank. -/
theorem natDegree_eulerPolynomial_le : E.eulerPolynomial.natDegree ≤ m + 1 := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => DFinsupp.ext fun i => ?_
  by_contra h
  have := add_eq_of_coeff_ne_zero _ h
  omega

omit [CompactSpace B] [Nonempty B] in
/-- A class of degree zero that vanishes at all points is zero. -/
theorem eq_zero_of_map_pointMap {a : singularCohomologyB ℂ B ℂ 0}
    (h : ∀ b, singularCohomologyB.map ℂ ℂ 0 (pointMap b) a = 0) : a = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  refine (singularCohomologyZeroEquiv ℂ B ℂ).injective (funext fun c => ?_)
  induction c with
  | mk b =>
    rw [singularCohomologyZeroEquiv_mk, map_zero]
    have h' := congrFun (congrArg (singularCohomologyZeroEquiv ℂ Unit ℂ) (h b))
      (ZerothHomotopy.mk ())
    rw [singularCohomologyB.map_mk, singularCohomologyZeroEquiv_mk, map_zero] at h'
    exact (congrArg φ.1 (SingularSimplex.ext_toMap fun _ => rfl)).trans h'

/-- A space with the trivial action lies over the space. -/
def ofStill (B : Type) [TopologicalSpace B] : C(Still B, B) :=
  ⟨fun b => b, continuous_id⟩

omit [CompactSpace B] [Nonempty B] in
/-- The value of a polynomial on the space itself. -/
theorem borelPullback_ofStill (f : (ComplexCohomology B)[X]) :
    borelPullback (ofStill B) (fun _ _ => rfl) f = ofPolynomial B f := by
  rw [borelPullback_apply, show homotopyQuotientMap id (toStill (ofStill B)) (fun _ _ => rfl) =
    ContinuousMap.id (HomotopyQuotient Unit (Still B)) from ContinuousMap.ext fun z => by
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective z
      rfl]
  exact DFunLike.congr_fun (singularCohomologyRingMap_id ..) _

omit [CompactSpace B] [Nonempty B] in
/-- Polynomials restrict to the points. -/
theorem pullback_ofPolynomial (b : B) (f : (ComplexCohomology B)[X]) :
    ComplexCohomology.pullback (homotopyQuotientMap (P := Still Unit) (P' := Still B) id
      (pointMap b) fun _ _ => rfl) (ofPolynomial B f) =
        ofPolynomial Unit (f.map (ComplexCohomology.pullback (pointMap b)).toRingHom) := by
  rw [← borelPullback_ofStill, ← borelPullback_ofStill]
  exact pullback_borelPullback (p := ofStill B) _ (p' := ofStill Unit) _ (pointMap b) (pointMap b) _
    (fun _ => rfl) f

/-- The Euler class restricts to the points. -/
theorem map_pointMap_eulerPolynomial (b : B) :
    E.eulerPolynomial.map (ComplexCohomology.pullback (pointMap b)).toRingHom =
      C ((∏ i, (w i : ℂ)) • 1) * X ^ (m + 1) := by
  have h : eulerClass E.borelZero E.borelThom = E.borelEuler := congrArg (fun c =>
    singularCohomologyB.map ℂ ℂ (2 * (m + 1)) E.borelZero (relativeCohomology.forget ℂ _ ℂ _ _ c))
    (Quotient.out_eq (E.borelAtlas.thomClass ℂ))
  refine (bijective_ofPolynomial Unit).1 ?_
  rw [← pullback_ofPolynomial, eulerPolynomial, ofPolynomial_toPolynomial, map_mul, map_pow,
    ofPolynomial_C, ofPolynomial_X, map_smul, map_one, smul_mul_assoc, one_mul,
    ← of_borelEuler_pointBundle E.weight_pos, ← E.map_borelEuler b, h]
  exact singularCohomologyRingMap_of _ _ _ _

/-- **The leading coefficient** of the Euler class is the product of the weights. -/
theorem coeff_eulerPolynomial : E.eulerPolynomial.coeff (m + 1) = (∏ i, (w i : ℂ)) • 1 := by
  refine DFinsupp.ext fun i => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine sub_eq_zero.1 (eq_zero_of_map_pointMap fun b => ?_)
    have h := congrArg (fun f => f.coeff (m + 1)) (E.map_pointMap_eulerPolynomial b)
    rw [coeff_map, coeff_C_mul_X_pow, if_pos rfl] at h
    rw [map_sub, ← StableMappingClass.ComplexCohomology.pullback_apply,
      ← StableMappingClass.ComplexCohomology.pullback_apply, map_smul, map_one]
    exact sub_eq_zero.2 (congrArg (fun a => a 0) h)
  · have h1 : E.eulerPolynomial.coeff (m + 1) i = 0 := by
      by_contra h
      have := add_eq_of_coeff_ne_zero _ h
      omega
    rw [h1, DirectSum.smul_apply, DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ hi.ne', smul_zero]

variable {E}

/-- **The Euler class is determined** by its degree, its leading coefficient and its vanishing on
the non-zero vectors. -/
theorem eq_eulerPolynomial [T2Space B] {f : (ComplexCohomology B)[X]} (hd : f.natDegree ≤ m + 1)
    (hf : f.coeff (m + 1) = (∏ i, (w i : ℂ)) • 1)
    (h : borelPullback (E.proj.comp (subInclusion E.nonzero))
      (comp_subInclusion_smul (fun t x => E.proj_scale (t ()) x) _) f = 0) :
    f = E.eulerPolynomial := by
  have hc : (∏ i, (w i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (E.weight_pos i).ne'
  obtain ⟨a, rfl⟩ := E.borelPullback_nonzero_eq_zero_iff.1 h
  have hk : ∀ k, a.natDegree ≤ k → (a * E.eulerPolynomial).coeff (k + (m + 1)) =
      (∏ i, (w i : ℂ)) • a.coeff k := fun k hk => by
    rw [coeff_mul_add_eq_of_natDegree_le hk E.natDegree_eulerPolynomial_le,
      E.coeff_eulerPolynomial, mul_smul_comm, mul_one]
  have h0 : a.natDegree = 0 := by
    by_contra h0
    have h1 := hk _ le_rfl
    rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h1
    exact h0 (by rw [leadingCoeff_eq_zero.1 ((smul_eq_zero.1 h1.symm).resolve_left hc),
      natDegree_zero])
  have h1 := hk 0 h0.le
  rw [zero_add, hf] at h1
  rw [eq_C_of_natDegree_eq_zero h0, ← smul_right_injective _ hc h1, C_1, one_mul]

end GromovWitten.Orbibundle
