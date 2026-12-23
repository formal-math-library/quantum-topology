import Canon.Homfly.SkeinTower
import Canon.Lemmas.Hecke.Tower
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The limit of the skein tower and the limit of the Hecke tower

Two directed systems of algebras that are isomorphic stage by stage, compatibly with their
transition maps, have isomorphic direct limits.  The standard isomorphisms between the HOMFLY
skein algebras and the Hecke algebras are compatible with the two towers, so the inductive limit
of the skein algebras is isomorphic to the inductive limit of the Hecke algebras.  For a complex
`t ≠ 0` and a real `q > 0` with `√q - 1 / √q = x` the standard isomorphism
`Homfly.SkeinAlgebra.stdEquiv` sends the class of `σ_i` to `t⁻¹ (√q)⁻¹ g_i`.  The file also
records that the power series with coefficients `k !` has radius of convergence zero.
-/

namespace DirectLimit.Algebra

variable {R : Type*} [CommSemiring R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {G G' : ι → Type*} [∀ i, Semiring (G i)] [∀ i, Algebra R (G i)] [∀ i, Semiring (G' i)]
  [∀ i, Algebra R (G' i)] (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) (f' : ∀ i j, i ≤ j → G' i →ₐ[R] G' j)
  [DirectedSystem G (fun _ _ h => ⇑(f _ _ h))] [DirectedSystem G' (fun _ _ h => ⇑(f' _ _ h))]

/-- Two directed systems of algebras that are isomorphic stage by stage, compatibly with the
transition maps, have isomorphic direct limits. -/
noncomputable def equivOfEquiv (e : ∀ i, G i ≃ₐ[R] G' i)
    (he : ∀ i j (h : i ≤ j) (x : G i), e j (f i j h x) = f' i j h (e i x)) :
    DirectLimit G (fun _ _ h => f _ _ h) ≃ₐ[R] DirectLimit G' (fun _ _ h => f' _ _ h) :=
  AlgEquiv.ofAlgHom
    (DirectLimit.Algebra.lift G (fun _ _ h => f _ _ h) _
      (fun i => (DirectLimit.Algebra.of G' (fun _ _ h => f' _ _ h) i).comp (e i).toAlgHom)
      (fun i j h x => by
        change DirectLimit.Algebra.of G' (fun _ _ h => f' _ _ h) j (e j (f i j h x)) =
          DirectLimit.Algebra.of G' (fun _ _ h => f' _ _ h) i (e i x)
        rw [he]
        exact DirectLimit.Algebra.of_f h (e i x)))
    (DirectLimit.Algebra.lift G' (fun _ _ h => f' _ _ h) _
      (fun i => (DirectLimit.Algebra.of G (fun _ _ h => f _ _ h) i).comp (e i).symm.toAlgHom)
      (fun i j h x => by
        change DirectLimit.Algebra.of G (fun _ _ h => f _ _ h) j ((e j).symm (f' i j h x)) =
          DirectLimit.Algebra.of G (fun _ _ h => f _ _ h) i ((e i).symm x)
        have h1 : (e j).symm (f' i j h x) = f i j h ((e i).symm x) := by
          rw [AlgEquiv.symm_apply_eq, he, AlgEquiv.apply_symm_apply]
        rw [h1]
        exact DirectLimit.Algebra.of_f h ((e i).symm x)))
    (by
      apply DirectLimit.Algebra.hom_ext
      intro i
      ext x
      simp)
    (by
      apply DirectLimit.Algebra.hom_ext
      intro i
      ext x
      simp)

end DirectLimit.Algebra

namespace Homfly

namespace SkeinAlgebra

variable {K : Type*} [Field K] (t x : K)

/-- The tower map of skein algebras sends the class of an Artin generator to the class of the
generator with the same index. -/
theorem incl_ofBraid_σ {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    incl t x h (ofBraid t x (Braid.BraidGroup.σ i)) =
      ofBraid t x (Braid.BraidGroup.σ (Fin.castLE (Nat.sub_le_sub_right h 1) i)) := by
  simp [incl, lift_ofBraid]

/-- The standard isomorphisms from the Hecke algebras onto the skein algebras commute with the
tower maps on both sides. -/
theorem heckeEquiv_incl (ht : t ≠ 0) (c : K) (hc : c ≠ 0) (a b : K) (ha : a * t = c * x)
    (hb : b * (t * t) = c * c) {m n : ℕ} (h : m ≤ n) (y : HeckeAlgebraB K a b m) :
    heckeEquiv t x ht c hc a b ha hb n (HeckeAlgebraB.incl a b h y) =
      incl t x h (heckeEquiv t x ht c hc a b ha hb m y) := by
  have key : ((heckeEquiv t x ht c hc a b ha hb n).toAlgHom.comp (HeckeAlgebraB.incl a b h)) =
      (incl t x h).comp (heckeEquiv t x ht c hc a b ha hb m).toAlgHom :=
    HeckeAlgebraB.algHom_ext a b fun i => by
      change heckeEquiv t x ht c hc a b ha hb n (HeckeAlgebraB.incl a b h (HeckeAlgebraB.T a b i)) =
        incl t x h (heckeEquiv t x ht c hc a b ha hb m (HeckeAlgebraB.T a b i))
      rw [HeckeAlgebraB.incl_T, heckeEquiv_T, heckeEquiv_T, map_smul, incl_ofBraid_σ]
  exact congrArg (fun g => g y) key

/-- The standard isomorphisms from the skein algebras onto the Hecke algebras commute with the
tower maps on both sides. -/
theorem heckeEquiv_symm_incl (ht : t ≠ 0) (c : K) (hc : c ≠ 0) (a b : K) (ha : a * t = c * x)
    (hb : b * (t * t) = c * c) {m n : ℕ} (h : m ≤ n) (y : SkeinAlgebra K t x m) :
    (heckeEquiv t x ht c hc a b ha hb n).symm (incl t x h y) =
      HeckeAlgebraB.incl a b h ((heckeEquiv t x ht c hc a b ha hb m).symm y) := by
  rw [AlgEquiv.symm_apply_eq, heckeEquiv_incl, AlgEquiv.apply_symm_apply]

variable {t x} {a b : K}

/-- A family of isomorphisms from the skein algebras onto the Hecke algebras that commutes with
the tower maps induces an isomorphism from the limit of the skein tower onto the limit of the
Hecke tower. -/
noncomputable def limitEquiv (φ : ∀ k : ℕ, SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K a b k)
    (hφ : ∀ (m n : ℕ) (h : m ≤ n) (y : SkeinAlgebra K t x m),
      φ n (incl t x h y) = HeckeAlgebraB.incl a b h (φ m y)) :
    SkeinLimit K t x ≃ₐ[K] HeckeAlgebraB.Limit K a b :=
  DirectLimit.Algebra.equivOfEquiv (fun _ _ h => incl t x h)
    (fun _ _ h => HeckeAlgebraB.incl a b h) φ hφ

/-- The isomorphism of the limits restricts to the given isomorphism at every stage. -/
theorem limitEquiv_toSkeinLimit (φ : ∀ k : ℕ, SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K a b k)
    (hφ : ∀ (m n : ℕ) (h : m ≤ n) (y : SkeinAlgebra K t x m),
      φ n (incl t x h y) = HeckeAlgebraB.incl a b h (φ m y)) (k : ℕ) (y : SkeinAlgebra K t x k) :
    limitEquiv φ hφ (toSkeinLimit t x k y) = HeckeAlgebraB.toLimit a b k (φ k y) :=
  rfl

section Standard

variable (t : ℂ) (ht : t ≠ 0) (x q : ℝ) (hq : 0 < q) (hqx : Real.sqrt q - (Real.sqrt q)⁻¹ = x)

include hq hqx in
/-- The first relation between the parameters of the skein algebra and of the Hecke algebra that
the standard isomorphism needs: `(q - 1) t = (t √q) x` when `√q - 1 / √q = x`. -/
theorem stdEquiv_aux₁ :
    ((q : ℂ) - 1) * t = t * ((Real.sqrt q : ℝ) : ℂ) * (x : ℂ) := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have h : (q - 1 : ℝ) = Real.sqrt q * x := by
    rw [← hqx, mul_sub, mul_inv_cancel₀ hs, Real.mul_self_sqrt hq.le]
  rw [mul_assoc, ← Complex.ofReal_mul, ← h]
  push_cast
  ring

include hq in
/-- The second relation between the parameters of the skein algebra and of the Hecke algebra
that the standard isomorphism needs: `q t ^ 2 = (t √q) ^ 2`. -/
theorem stdEquiv_aux₂ :
    (q : ℂ) * (t * t) = t * ((Real.sqrt q : ℝ) : ℂ) * (t * ((Real.sqrt q : ℝ) : ℂ)) := by
  have h : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq.le]
  rw [← h]
  ring

/-- The standard isomorphism from the skein algebra with parameters `t ≠ 0` and `x` onto the
Hecke algebra with quadratic relation `g ^ 2 = (q - 1) g + q`, for a real `q > 0` with
`√q - 1 / √q = x`: the inverse of `Homfly.SkeinAlgebra.heckeEquiv` with the scalar `t √q`. -/
noncomputable def stdEquiv (k : ℕ) :
    SkeinAlgebra ℂ t x k ≃ₐ[ℂ] HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) k :=
  (heckeEquiv t (x : ℂ) ht (t * ((Real.sqrt q : ℝ) : ℂ))
    (mul_ne_zero ht (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')) ((q : ℂ) - 1) (q : ℂ)
    (stdEquiv_aux₁ t x q hq hqx) (stdEquiv_aux₂ t q hq) k).symm

/-- The standard isomorphism sends the class of the Artin generator `σ i` to
`t⁻¹ (√q)⁻¹ • g_i`. -/
theorem stdEquiv_ofBraid_σ {k : ℕ} (i : Fin (k - 1)) :
    stdEquiv t ht x q hq hqx k (ofBraid t (x : ℂ) (Braid.BraidGroup.σ i)) =
      (t⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹) • HeckeAlgebraB.T ((q : ℂ) - 1) (q : ℂ) i := by
  rw [stdEquiv, heckeEquiv_symm_ofBraid_σ, mul_inv]

/-- The standard isomorphisms commute with the tower maps on both sides. -/
theorem stdEquiv_incl {m n : ℕ} (h : m ≤ n) (y : SkeinAlgebra ℂ t x m) :
    stdEquiv t ht x q hq hqx n (incl t (x : ℂ) h y) =
      HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h (stdEquiv t ht x q hq hqx m y) :=
  heckeEquiv_symm_incl t (x : ℂ) ht _ _ _ _ _ _ h y

end Standard

end SkeinAlgebra

/-- The power series with coefficients `k !` has radius of convergence zero. -/
theorem radius_ofScalars_factorial :
    (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => ((k.factorial : ℕ) : ℂ))).radius = 0 := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_zero_of_tendsto
  have h : (fun n : ℕ => ‖((n.succ.factorial : ℕ) : ℂ)‖ / ‖((n.factorial : ℕ) : ℂ)‖) =
      fun n : ℕ => ((n : ℝ) + 1) := by
    funext n
    rw [Complex.norm_natCast, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul,
      mul_div_assoc, div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_one]
    push_cast
    ring
  rw [h]
  exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

end Homfly
