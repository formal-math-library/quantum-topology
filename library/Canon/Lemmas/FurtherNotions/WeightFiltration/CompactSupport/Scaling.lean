/-
Zeros of polynomials in the Plücker coordinates that need not be bihomogeneous.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.RegularMap

/-!
# The zeros of a polynomial at all coframes

The Plücker coordinates of a point of a product of two Grassmannians are defined up to a factor
for each of the two.  A polynomial in them that is not bihomogeneous has no value at a point, but
the points at all coframes of which it vanishes are a Zariski closed set: they are the common zeros
of its multiples in the two families of variables.

## Main results

* `FurtherNotions.WeightFiltration.exists_isCoframe_mul`: the coordinates of a coframe can be
  multiplied by any non-zero number.
* `FurtherNotions.WeightFiltration.isZariskiClosedPair_forall_eval_eq_zero`.
-/

open Module MvPolynomial Module.Grassmannian FurtherTheory

namespace FurtherNotions.WeightFiltration

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b l : ℕ}

/-- The Plücker coordinates of a coframe times a non-zero number are those of another one.  In
codimension `0` there is one coordinate and it is `1`. -/
theorem exists_isCoframe_mul {W : Grassmannian K V l} {φ : Fin l → Dual K V} (h : W.IsCoframe φ)
    {c : K} (hc : c ≠ 0) (hl : l = 0 → c = 1) :
    ∃ φ', W.IsCoframe φ' ∧ ∀ v, pluckerCoord φ' v = c * pluckerCoord φ v := by
  rcases l with _ | l
  · exact ⟨φ, h, fun v => by rw [hl rfl, one_mul]⟩
  refine ⟨Function.update φ 0 (c • φ 0), ?_, fun v => ?_⟩
  · ext x
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, h.mem_iff]
    refine forall_congr' fun i => ?_
    by_cases hi : i = 0
    · subst hi
      simp [hc]
    · simp [hi]
  · have hM : (Matrix.of fun i j => Function.update φ 0 (c • φ 0) i (v j)) =
        (Matrix.of fun i j => φ i (v j)).updateRow 0 (c • (Matrix.of fun i j => φ i (v j)) 0) := by
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp
      · simp [hi]
    rw [pluckerCoord, hM, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    rfl

/-- The points at all coframes of which a polynomial in the Plücker coordinates vanishes are Zariski
closed. -/
theorem isZariskiClosedPair_forall_eval_eq_zero (p : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K) :
    IsZariskiClosedPair {W : Grassmannian K V a × Grassmannian K V b |
      ∀ φ ψ, W.1.IsCoframe φ → W.2.IsCoframe ψ → eval (pairCoord φ ψ) p = 0} := by
  let q (c d : K) : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K :=
    bind₁ (Sum.elim (fun v => C c * X (Sum.inl v)) fun w => C d * X (Sum.inr w)) p
  have hq : ∀ c d e, eval e (q c d) = eval (biscale c d e) p := fun c d e => by
    rw [← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    congr 2
    funext s
    rcases s with s | s <;> simp [biscale]
  refine ⟨{r | ∃ c d, c ≠ 0 ∧ d ≠ 0 ∧ (a = 0 → c = 1) ∧ (b = 0 → d = 1) ∧ r = q c d},
    fun W φ ψ hφ hψ => ⟨?_, fun h φ' ψ' hφ' hψ' => ?_⟩⟩
  · rintro h r ⟨c, d, hc, hd, ha, hb, rfl⟩
    obtain ⟨φ', hφ', hc'⟩ := exists_isCoframe_mul hφ hc ha
    obtain ⟨ψ', hψ', hd'⟩ := exists_isCoframe_mul hψ hd hb
    rw [hq, ← h φ' ψ' hφ' hψ']
    congr 2
    funext s
    rcases s with s | s
    · exact (hc' s).symm
    · exact (hd' s).symm
  · obtain ⟨c, d, hc, hd, hcd⟩ := exists_pairCoord_eq_biscale hφ hψ hφ' hψ'
    rw [hcd, ← hq]
    refine h _ ⟨c, d, hc, hd, fun ha => ?_, fun hb => ?_, rfl⟩
    · subst ha
      simpa [pairCoord, biscale, pluckerCoord] using (congrFun hcd (Sum.inl 0)).symm
    · subst hb
      simpa [pairCoord, biscale, pluckerCoord] using (congrFun hcd (Sum.inr 0)).symm

end FurtherNotions.WeightFiltration
