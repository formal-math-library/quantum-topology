import Canon.FoamCategories.Webster.Coevaluation
import Canon.KLR.ParameterPolynomials
import Canon.Lemmas.KLR.BraidCorrection
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# The scalar of a strand under a cap when the parameters are not symmetric

For type `A₂` the parameters with `Q 0 1 = u + b v`, `b ≠ 0`, have `t 0 1 = 1` and
`t 1 0 = b`, so for `b ≠ 1` they tell apart the two orders of the indices in the scalar of a
strand that goes under a cap. The cap of the first fundamental weight has one strand of each
label, and the moving strand of label `0` meets the one of label `1` in the braid relation of
three strands labelled `0 1 0`.

`KhovanovStudies.WebsterCapScalar.braid_ne_printed` shows that the scalar in that relation, as we formalise it, is
`FoamCat.Webster.capScalar`, with the moving label first, and differs from minus `t 1 0`, the value for
the opposite order: the latter would make an idempotent vanish, which a representation of rank six
forbids.

## Main results

* `KhovanovStudies.WebsterCapScalar.asymmetricRep`: the representation.
* `KhovanovStudies.WebsterCapScalar.capScalar_asymmetric`: the two candidate scalars.
* `KhovanovStudies.WebsterCapScalar.braid_ne_printed`: as we formalise it, the relation holds with the first, fails in Lean with
  the second.
-/

namespace KhovanovStudies.WebsterCapScalar

open QuantumGroup KLR KLRAlgebra FoamCat.Webster MvPolynomial

universe v

variable {k : Type v} [Field k] (b : k)

/-- The parameters of type `A₂` with `Q 0 1 = u + b v`. -/
noncomputable def asymmetricDatum : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k := fun i j =>
  if i = j then 0 else if i = 0 then X 0 + C b * X 1 else C b * X 0 + X 1

theorem asymmetricDatum_zero_one : asymmetricDatum b 0 1 = X 0 + C b * X 1 := by
  simp [asymmetricDatum]

theorem asymmetricDatum_one_zero : asymmetricDatum b 1 0 = C b * X 0 + X 1 := by
  simp [asymmetricDatum]

theorem coeff_asymmetricDatum :
    (asymmetricDatum b 0 1).coeff (Finsupp.single 0 1) = 1 ∧
      (asymmetricDatum b 1 0).coeff (Finsupp.single 0 1) = b := by
  rw [asymmetricDatum_zero_one, asymmetricDatum_one_zero]
  have h : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun e => by
    simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) e
  constructor <;> simp [coeff_X, coeff_C_mul, h]

/-- For `b ≠ 0` these are parameter polynomials of type `A₂`, and symmetric ones only for
`b = 1`. -/
theorem isParameterPolynomials (hb : b ≠ 0) :
    KLR.IsParameterPolynomials (CartanDatum.typeA 2) (asymmetricDatum b) := by
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := by decide
  have hc : (CartanDatum.typeA 2).cartan = !![2, -1; -1, 2] := by decide
  refine ⟨fun i => by simp [asymmetricDatum], fun i j hij => ?_, fun i j hij => ?_,
    fun i j => ?_⟩
  · have hw : ∀ t : Fin 2, (X t : MvPolynomial (Fin 2) k).IsWeightedHomogeneous
        (![2 * ((CartanDatum.typeA 2).d i : ℤ), 2 * ((CartanDatum.typeA 2).d j : ℤ)]) 2 := by
      intro t
      have := isWeightedHomogeneous_X k
        (![2 * ((CartanDatum.typeA 2).d i : ℤ), 2 * ((CartanDatum.typeA 2).d j : ℤ)]) t
      fin_cases t <;> simpa [hd] using this
    have hC := fun t => (hw t).C_mul (r := b)
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp only [hd, hc] at *
    all_goals simp [asymmetricDatum]
    · exact (hw 0).add (hC 1)
    · exact (hC 0).add (hw 1)
  · obtain ⟨h0, h1⟩ := coeff_asymmetricDatum b
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · simp [hc, h0]
    · simpa [hc, h1, isUnit_iff_ne_zero] using hb
  · fin_cases i <;> fin_cases j <;>
      simp [asymmetricDatum, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]

theorem evalTwo_C_mul_X {A : Type*} [Semiring A] [Algebra k A] (t : Fin 2) (e x y : A) :
    evalTwo (C b * X t) e x y = b • evalTwo (X t : MvPolynomial (Fin 2) k) e x y := by
  rw [C_mul_X_eq_monomial, evalTwo_monomial, X, evalTwo_monomial, one_smul]

theorem divDiff_C_mul_X_one {A : Type*} [Semiring A] [Algebra k A] (e x y z : A) :
    divDiff (C b * X 1 : MvPolynomial (Fin 2) k) e x y z = 0 := by
  rw [C_mul_X_eq_monomial, divDiff_monomial]
  simp

theorem edgeX_mul_edgeE_of_col : ∀ a p, edgeCol p a = 1 → edgeE p * edgeX a = 0 := by
  decide +kernel

theorem asymmetricRep_rel ⦃p q : FreeAlgebra k (Gen edgeNu)⦄
    (h : Rel (asymmetricDatum b) edgeNu p q) :
    FreeAlgebra.lift k (genMap (fun s => edgeCast k (edgeE (edgePos s)))
      (fun a => edgeCast k (edgeX a)) (fun a => edgeCast k (edgeT a))) p =
    FreeAlgebra.lift k (genMap (fun s => edgeCast k (edgeE (edgePos s)))
      (fun a => edgeCast k (edgeX a)) (fun a => edgeCast k (edgeT a))) q := by
  have hcol := edgeCol_edgePos
  have := genMap_rel (asymmetricDatum b)
    (fun s => edgeCast k (edgeE (edgePos s)))
    (fun a => edgeCast k (edgeX a)) (fun a => edgeCast k (edgeT a)) 1
    (fun s => by rw [← map_mul, edgeE_mul_self])
    (fun s t hst => by
      rw [← map_mul, edgeE_mul_of_ne _ _ fun h' => hst (edgePos_bijective.1 h'), map_zero])
    (by
      rw [Fintype.sum_bijective edgePos edgePos_bijective _
        (fun p => edgeCast k (edgeE p)) fun _ => rfl, ← map_sum, sum_edgeE, map_one])
    (fun a s => by rw [← map_mul, ← map_mul, edgeX_mul_edgeE])
    (fun a s => by rw [← map_mul, ← map_mul, edgeT_mul_edgeE, edgePos_swap])
    (fun a c s => by simp only [← map_mul]; rw [edgeX_comm])
    (fun a s h' => by
      simp only [← map_mul]
      rw [edgeT_sq_of_eq a _ (by rw [← hcol, ← hcol]; exact h'), map_zero])
    (fun a s h' => by
      have key := edgeT_sq_of_ne a (edgePos s) (by rw [← hcol, ← hcol]; exact h')
      have hz := fun x => edgeX_mul_edgeE_of_col x (edgePos s)
      simp only [← hcol] at hz
      rcases Fin.exists_fin_two.1 ⟨s (lo a), rfl⟩ with h0 | h0
      · have h1 : s (hi a) = 1 := by omega
        rw [h0, h1, asymmetricDatum_zero_one, evalTwo_add, evalTwo_X_zero, evalTwo_C_mul_X,
          evalTwo_X_one]
        simp only [← map_mul, key, hz _ h1, add_zero, map_zero, smul_zero]
      · have h1 : s (hi a) = 0 := by omega
        rw [h0, h1, asymmetricDatum_one_zero, evalTwo_add, evalTwo_X_one, evalTwo_C_mul_X,
          evalTwo_X_zero]
        simp only [← map_mul, key, hz _ h0, zero_add, map_zero, smul_zero])
    (fun a c s h' => by
      exfalso
      have := c.2
      have hcard : Multiset.card edgeNu = 3 := rfl
      omega)
    (fun a c s h1 h2 => by simp only [← map_mul]; rw [edgeT_mul_edgeX_far a c _ h1 h2])
    (fun a s h' => by
      simp only [← map_mul]
      rw [edgeT_mul_edgeX_lo_of_ne a _ (by rw [← hcol, ← hcol]; exact h')])
    (fun a s h' => by
      simp only [← map_mul]
      rw [edgeT_mul_edgeX_hi_of_ne a _ (by rw [← hcol, ← hcol]; exact h')])
    (fun a s h' => by
      simp only [← map_mul, ← map_add]
      rw [edgeT_mul_edgeX_lo_of_eq a _ (by rw [← hcol, ← hcol]; exact h')])
    (fun a s h' => by
      simp only [← map_mul, ← map_add]
      rw [edgeT_mul_edgeX_hi_of_eq a _ (by rw [← hcol, ← hcol]; exact h')])
    (fun a c s hac h' => by
      simp only [← map_mul]
      rw [edgeT_braid a c _ hac (by rw [← hcol, ← hcol, ← hcol]; exact h')])
    (fun a c s hac h1 h2 => by
      have h01 : s (lo a) = 0 ∧ s (hi a) = 1 := by
        have hc' := edgeCol_edgePos s
        have : ∀ (a c : Fin (Multiset.card edgeNu - 1)) p, c.1 = a.1 + 1 →
            edgeCol p (lo a) = edgeCol p (hi c) → edgeCol p (lo a) ≠ edgeCol p (hi a) →
              edgeCol p (lo a) = 0 ∧ edgeCol p (hi a) = 1 := by decide +kernel
        simpa [← hc'] using this a c (edgePos s) hac (by rw [← hc', ← hc']; exact h1)
          (by rw [← hc', ← hc']; exact h2)
      rw [h01.1, h01.2, asymmetricDatum_zero_one, divDiff_add, divDiff_X_zero,
        divDiff_C_mul_X_one, add_zero]
      simp only [← map_mul, ← map_add]
      rw [edgeT_braid_of_eq a c _ hac (by rw [← hcol, ← hcol]; exact h1)
        (by rw [← hcol, ← hcol]; exact h2)]) h
  simpa using this

/-- The representation of rank six of `R(2α₀ + α₁)` for these parameters, by the matrices of
`KLRAlgebra.edgeRep`. -/
noncomputable def asymmetricRep :
    KLRAlgebra (asymmetricDatum b) edgeNu →ₐ[k]
      Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) k :=
  lift _ _ (asymmetricRep_rel b)

theorem smul_klrIdem_ne_zero {c : k} (hc : c ≠ 0) (s : Seq edgeNu) :
    c • KLRAlgebra.idem (asymmetricDatum b) s ≠ 0 := fun h => by
  have h1 := congrArg (asymmetricRep b) h
  have he : ∀ p, edgeE p (p, 0) (p, 0) = 1 := by decide
  have h2 := congrFun (congrFun h1 (edgePos s, 0)) (edgePos s, 0)
  rw [map_smul, map_zero, Matrix.smul_apply] at h2
  simp [asymmetricRep, genMap] at h2
  rcases h2 with h2 | h2
  · exact hc h2
  · rw [edgeCast_apply, he, Int.cast_one] at h2
    exact one_ne_zero h2

/-- With one red strand, no non-zero multiple of an idempotent of three strands `0`, `0`, `1`
vanishes. -/
theorem smul_idem_ne_zero (lam : Fin 1 → Fin 2 → ℕ) {c : k} (hc : c ≠ 0)
    (s : StendhalTriple lam edgeNu) :
    c • StendhalAlgebra.idem (asymmetricDatum b) lam s ≠ 0 := fun h => by
  have h1 := congrArg (fun x => StendhalAlgebra.matrixRep (asymmetricDatum b) lam
    (AlgHom.id k (KLRAlgebra (asymmetricDatum b) edgeNu)) x (s.kappa 0) (s.kappa 0)) h
  simp only [map_smul, StendhalAlgebra.matrixRep_idem, AlgHom.id_apply, Matrix.smul_apply,
    Matrix.single_apply_same, map_zero, Matrix.zero_apply] at h1
  exact smul_klrIdem_ne_zero b hc s.seq h1

/-- The scalar of the cap for a moving strand of label `0` is minus `t 0 1 = 1`; with the indices
exchanged it would be minus `t 1 0 = b`. -/
theorem capScalar_asymmetric :
    capScalar (CartanDatum.typeA 2) (asymmetricDatum b) [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]]
        0 0 = -1 ∧
      -(asymmetricDatum b 1 0).coeff (Finsupp.single 0 1) = -b := by
  have e : capContent (CartanDatum.typeA 2) [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]] 0 =
      ({0, 1} : Multiset (Fin 2)) := by decide
  refine ⟨?_, by rw [(coeff_asymmetricDatum b).2]⟩
  rw [capScalar, e]
  simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, (coeff_asymmetricDatum b).1]

/-- For `b ≠ 1` the relation of the strands `0 1 0` holds with the scalar of the cap and fails
with the scalar whose indices are exchanged. -/
theorem braid_ne_printed (hb : b ≠ 1) (lam : Fin 1 → Fin 2 → ℕ)
    {p q : Fin (Multiset.card edgeNu - 1)} {s : StendhalTriple lam edgeNu}
    (hp : s.Adjacent p) (hq : s.Adjacent q) (hpq : hi p = lo q)
    (h0 : s.seq (lo p) = 0) (h1 : s.seq (hi p) = 1) (h2 : s.seq (hi q) = 0) :
    let Q := asymmetricDatum b
    let left := StendhalAlgebra.cross Q lam p ((s.swap p).swap q) hp *
      StendhalAlgebra.cross Q lam q (s.swap p) hq * StendhalAlgebra.cross Q lam p s hp
    let right := StendhalAlgebra.cross Q lam q ((s.swap q).swap p) hq *
      StendhalAlgebra.cross Q lam p (s.swap q) hp * StendhalAlgebra.cross Q lam q s hq
    left = right - capScalar (CartanDatum.typeA 2) Q [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]] 0 0 •
        StendhalAlgebra.idem Q lam s ∧
      left ≠ right - (-(Q 1 0).coeff (Finsupp.single 0 1)) • StendhalAlgebra.idem Q lam s := by
  intro Q left right
  obtain ⟨hs, hs'⟩ := capScalar_asymmetric b
  have hleft : left = right + StendhalAlgebra.idem Q lam s := by
    refine (StendhalAlgebra.braid_of_eq Q lam hp hq hpq (h0.trans h2.symm)
      (by rw [h0, h1]; decide)).trans ?_
    rw [h0, h1]
    show _ + divDiff (asymmetricDatum b 0 1) _ _ _ _ = _
    rw [asymmetricDatum_zero_one, divDiff_add, divDiff_X_zero, divDiff_C_mul_X_one,
      add_zero]
  refine ⟨by rw [hleft, hs]; simp [Algebra.smul_def], fun h => ?_⟩
  rw [hleft, hs'] at h
  refine smul_idem_ne_zero b lam (sub_ne_zero.2 hb) s ?_
  simp only [Algebra.smul_def, map_neg, map_sub, map_one, neg_mul, sub_neg_eq_add,
    add_left_cancel_iff] at h ⊢
  rw [sub_mul, one_mul, ← h, sub_self]

/-- The hypotheses of `braid_ne_printed` on the three strands hold for the red strand on the left
of the strands `0 1 0`. -/
theorem exists_triple (lam : Fin 1 → Fin 2 → ℕ) :
    ∃ (p q : Fin (Multiset.card edgeNu - 1)) (s : StendhalTriple lam edgeNu),
      s.Adjacent p ∧ s.Adjacent q ∧ hi p = lo q ∧
        s.seq (lo p) = 0 ∧ s.seq (hi p) = 1 ∧ s.seq (hi q) = 0 := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩,
    ⟨edgeSeq ⟨1, by decide⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩,
    fun m => ?_, fun m => ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact (Nat.succ_ne_zero _).symm

end KhovanovStudies.WebsterCapScalar
