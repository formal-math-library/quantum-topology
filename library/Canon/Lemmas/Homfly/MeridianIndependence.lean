import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Lemmas.Hecke.MeridianEigen
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Independence from the values with parallel strands around a closed braid

Let `τ n` be linear maps on the skein algebras of braids into one space, with linear functionals
`g k` on that space such that `g k (τ n u)` is the framed HOMFLY value of `u` with `k` parallel
strands going once around it.  If the values of each `τ n` are combinations of a family indexed by
the partitions of `n`, then these families, all degrees together, are linearly independent
(`Homfly.linearIndependent_of_linking_factor`).

The parameters are generic: `x` and `s` lie in a subfield over which `v` is transcendental, and
`s` is transcendental over the integers.  The reason is that the values separate all Young
diagrams: `k` strands around a braid multiply the block of `μ` by the `k`-th power of
`x ^ (2|μ|) (δ + (z / v) Σ s ^ (2c))`, the sum over the contents `c`.
-/

namespace Homfly

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial

variable {K : Type*} [Field K] {x v s : Kˣ}

/-- The eigenvalue of a circle around the closure of the block of the diagram `μ`. -/
noncomputable def circleEigen (x v s : Kˣ) (μ : YoungDiagram) : K :=
  (x : K) ^ (2 * μ.card) *
    (circleValue v s + ((s : K) - (s : K)⁻¹) / v * shapeSum (s ^ 2) μ)

/-- If a graded independent family lies in the spans of a second one with as many members in
each degree, the second one is independent, all degrees together. -/
theorem linearIndependent_sigma_of_card_eq {V : Type*} [AddCommGroup V] [Module K V]
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] (B : ∀ n, ι n → V)
    (A : ∀ n, κ n → V) (hcard : ∀ n, Fintype.card (κ n) = Fintype.card (ι n))
    (hind : LinearIndependent K fun p : Σ n, ι n => B p.1 p.2)
    (hspan : ∀ n i, B n i ∈ Submodule.span K (Set.range (A n))) :
    LinearIndependent K fun p : Σ n, κ n => A p.1 p.2 := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro S
  obtain ⟨N, hN⟩ : ∃ N, ∀ p ∈ S, p.1 < N :=
    ⟨S.sup (fun p => p.1) + 1, fun p hp => Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hp)⟩
  have hB : LinearIndependent K fun p : Σ i : Fin N, ι i => B p.1 p.2 :=
    hind.comp (fun p : Σ i : Fin N, ι i => ⟨p.1, p.2⟩) (by
      rintro ⟨i, y⟩ ⟨i', y'⟩ h
      obtain rfl : i = i' := Fin.ext (congrArg Sigma.fst h)
      exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  have hA : LinearIndependent K fun p : Σ i : Fin N, κ i => A p.1 p.2 := by
    rw [linearIndependent_iff_card_le_finrank_span]
    have : Module.Finite K (Submodule.span K (Set.range fun p : Σ i : Fin N, κ i => A p.1 p.2)) :=
      Module.Finite.span_of_finite K (Set.finite_range _)
    calc Fintype.card (Σ i : Fin N, κ i) = Fintype.card (Σ i : Fin N, ι i) := by
          simp only [Fintype.card_sigma, hcard]
      _ = Module.finrank K (Submodule.span K (Set.range fun p : Σ i : Fin N, ι i => B p.1 p.2)) :=
        (finrank_span_eq_card hB).symm
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.2 (by
          rintro _ ⟨p, rfl⟩
          refine Submodule.span_mono ?_ (hspan _ p.2)
          rintro _ ⟨q, rfl⟩
          exact ⟨⟨p.1, q⟩, rfl⟩))
  refine hA.comp (fun p : S => ⟨⟨p.1.1, hN p.1 p.2⟩, p.1.2⟩) ?_
  rintro ⟨⟨a, y⟩, h₁⟩ ⟨⟨a', y'⟩, h₂⟩ h
  obtain rfl : a = a' := congrArg (fun r : Σ i : Fin N, κ i => (r.1 : ℕ)) h
  exact Subtype.ext (congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj_iff.1 h).2))

section Generic

variable {k : Subfield K} (hv : Transcendental k (v : K)) (hs : Transcendental ℤ (s : K))

include hs in
/-- The square of `s` is transcendental over the integers. -/
theorem injective_eval₂_sq :
    Function.Injective (eval₂ (Int.castRingHom K) ((s ^ 2 : Kˣ) : K)) := by
  have h : Transcendental ℤ ((s : K) ^ 2) := hs.pow two_pos
  rw [Units.val_pow_eq_pow_val]
  exact fun p q e => transcendental_iff_injective.1 h (by simpa [aeval_def] using e)

include hs in
/-- The square of `s` is admissible. -/
theorem admissible_sq : Admissible (s ^ 2) := by
  refine admissible_of_pow_ne_one _ fun j hj h => ?_
  have h1 : (X : ℤ[X]) ^ j = 1 := injective_eval₂_sq hs (by simpa using h)
  simpa [hj.ne'] using congrArg natDegree h1

include hs in
/-- `s - s⁻¹` is not zero. -/
theorem sub_inv_ne_zero : (s : K) - (s : K)⁻¹ ≠ 0 := by
  intro h
  have h1 : (X : ℤ[X]) = 1 := injective_eval₂_sq hs (by
    have e : (s : K) * (s : K) = 1 := by
      rw [sub_eq_zero] at h
      nth_rewrite 2 [h]
      exact mul_inv_cancel₀ (Units.ne_zero s)
    simpa [pow_two] using e)
  exact Polynomial.X_ne_C 1 (h1.trans C_1.symm)

include hv in
/-- The square of `v` is not in the subfield. -/
theorem sq_notMem : (v : K) ^ 2 ∉ k := fun h =>
  (hv.pow two_pos) (isAlgebraic_algebraMap (A := K) (⟨(v : K) ^ 2, h⟩ : k))

include hv in
/-- `1 - v²` is not zero. -/
theorem one_sub_sq_ne_zero : 1 - (v : K) ^ 2 ≠ 0 := fun h =>
  sq_notMem hv (by rw [← sub_eq_zero.1 h]; exact k.one_mem)

variable (hxk : (x : K) ∈ k) (hsk : (s : K) ∈ k)

include hsk in
/-- The shape sum lies in the subfield. -/
theorem shapeSum_mem (μ : YoungDiagram) : shapeSum (s ^ 2) μ ∈ k := by
  refine k.sum_mem fun c _ => ?_
  rw [zp, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
  exact zpow_mem (pow_mem hsk 2) _

include hv hs hxk hsk in
/-- **The eigenvalues separate all diagrams.** -/
theorem circleEigen_injective : Function.Injective (circleEigen x v s) := by
  intro μ ν h
  have hz := sub_inv_ne_zero hs
  have hzk : (s : K) - (s : K)⁻¹ ∈ k := k.sub_mem hsk (k.inv_mem hsk)
  simp only [circleEigen, circleValue] at h
  have h' : (1 - (v : K) ^ 2) * ((x : K) ^ (2 * μ.card) - (x : K) ^ (2 * ν.card)) =
      ((s : K) - (s : K)⁻¹) ^ 2 * ((x : K) ^ (2 * ν.card) * shapeSum (s ^ 2) ν -
        (x : K) ^ (2 * μ.card) * shapeSum (s ^ 2) μ) := by
    generalize (s : K) - (s : K)⁻¹ = z at h hz
    field_simp at h
    linear_combination h
  have hd : (x : K) ^ (2 * μ.card) - (x : K) ^ (2 * ν.card) = 0 := by
    by_contra hne
    refine sq_notMem hv ?_
    have e : (v : K) ^ 2 = 1 - ((s : K) - (s : K)⁻¹) ^ 2 *
        ((x : K) ^ (2 * ν.card) * shapeSum (s ^ 2) ν -
          (x : K) ^ (2 * μ.card) * shapeSum (s ^ 2) μ) /
        ((x : K) ^ (2 * μ.card) - (x : K) ^ (2 * ν.card)) := by
      rw [← h', mul_div_assoc, div_self hne]
      ring
    rw [e]
    exact k.sub_mem k.one_mem (k.div_mem (k.mul_mem (pow_mem hzk 2)
      (k.sub_mem (k.mul_mem (pow_mem hxk _) (shapeSum_mem hsk ν))
        (k.mul_mem (pow_mem hxk _) (shapeSum_mem hsk μ))))
      (k.sub_mem (pow_mem hxk _) (pow_mem hxk _)))
  rw [hd, mul_zero, eq_comm, mul_eq_zero, sub_eq_zero, sub_eq_zero.1 hd] at h'
  rcases h' with h' | h'
  · exact absurd h' (pow_ne_zero _ hz)
  · exact (shapeSum_injective (injective_eval₂_sq hs)
      (mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero x)) h')).symm

include hv hs hsk in
/-- The parameter of the trace in Hecke coordinates is transcendental over the subfield. -/
theorem transcendental_heckeParam : Transcendental k (heckeParam v s) := by
  intro h
  refine hv.pow two_pos ?_
  rw [← mem_algebraicClosure_iff] at h ⊢
  have hmem : ∀ y : K, y ∈ k → y ∈ algebraicClosure k K := fun y hy =>
    (algebraicClosure k K).algebraMap_mem (⟨y, hy⟩ : k)
  have hz := sub_inv_ne_zero hs
  have h1 := one_sub_sq_ne_zero hv
  have e : (v : K) ^ 2 = 1 - (s : K) * ((s : K) - (s : K)⁻¹) / heckeParam v s := by
    rw [heckeParam, div_div_eq_mul_div, mul_div_assoc, mul_comm, div_mul_cancel₀ _
      (mul_ne_zero (Units.ne_zero s) hz)]
    ring
  rw [e]
  exact sub_mem (one_mem _) (div_mem (hmem _ (k.mul_mem hsk (k.sub_mem hsk (k.inv_mem hsk)))) h)

include hv hs hsk in
/-- The weights of the trace are not zero. -/
theorem trGen_weight_ne_zero {m : ℕ} (U : Std (m + 1)) :
    Induced.trGen (heckeParam v s) m (matUnit (admissible_sq hs) U U) ≠ 0 := by
  have hs0 : (⟨(s : K), hsk⟩ : k) ≠ 0 := fun h => Units.ne_zero s (congrArg Subtype.val h)
  have ht0 : Admissible ((Units.mk0 (⟨(s : K), hsk⟩ : k) hs0) ^ 2) := by
    refine admissible_of_pow_ne_one _ fun j hj h => ?_
    have h1 : ((s ^ 2 : Kˣ) : K) ^ j = 1 := by simpa using congrArg Subtype.val h
    have h2 : (X : ℤ[X]) ^ j = 1 := injective_eval₂_sq hs (by simpa using h1)
    simpa [hj.ne'] using congrArg natDegree h2
  have hφ := transcendental_iff_injective.1 (transcendental_heckeParam hv hs hsk)
  have key := trGen_matUnit_self_ne_zero (evalRingHom (0 : k)) (z := X) (by simp)
    (φ := (aeval (heckeParam v s) : k[X] →ₐ[k] K).toRingHom) hφ (ht0.map C) U
  have e : ∀ (t' : Kˣ) (ht' : Admissible t'), t' = s ^ 2 →
      Induced.trGen (heckeParam v s) m (matUnit ht' U U) ≠ 0 →
      Induced.trGen (heckeParam v s) m (matUnit (admissible_sq hs) U U) ≠ 0 := by
    rintro _ ht' rfl h
    exact h
  refine e _ ((ht0.map C).map (aeval (heckeParam v s) : k[X] →ₐ[k] K).toRingHom) ?_ ?_
  · ext
    simp
    rfl
  · simpa using key

/-- The eigenvalue at the empty diagram is the value of a circle. -/
theorem circleEigen_bot : circleEigen x v s (⊥ : YoungDiagram) = circleValue v s := by
  simp [circleEigen, shapeSum, YoungDiagram.card]

include hs in
/-- The value of the element over a diagonal matrix unit with `j` parallel strands around it. -/
theorem value_matUnit (h1 : 1 - (v : K) ^ 2 ≠ 0) {m : ℕ} (U : Std (m + 1))
    {u : SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) (m + 1)}
    (hu : skeinToHecke x s (m + 1) u = matUnit (admissible_sq hs) U U) (j : ℕ) :
    skeinTrace x v s (m + j + 1)
        (SkeinAlgebra.incl _ _ (by omega) u * SkeinAlgebra.ofBraid _ _ (linkingBraid m j)) =
      circleValue v s ^ (m + 1) * Induced.trGen (heckeParam v s) m (matUnit (admissible_sq hs) U U) *
        circleEigen x v s U.shape ^ j := by
  have hz := sub_inv_ne_zero hs
  have he : circleValue v s * ((x * s⁻¹ : Kˣ) : K) ^ (2 * (m + 1)) *
      meridianEigen (s ^ 2) (heckeParam v s) m U.shape = circleEigen x v s U.shape := by
    simp only [circleValue, meridianEigen, circleEigen, heckeParam, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_pow, inv_pow,
      show U.shape.card = m + 1 from U.card_shape]
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, pow_add]
    field_simp
  rw [skeinTrace_mul_linkingBraid, hu, trGen_matUnit_mul_meridian_pow, ← he]
  ring

include hv hs hxk hsk in
/-- **Independence from parallel strands.**  Let `τ n` be linear maps on the skein algebras into
one space and `g j` functionals on it giving the values with `j` strands around; if each `τ n`
takes combinations of a family indexed by the partitions of `n`, all these families together are
linearly independent. -/
theorem linearIndependent_of_linking_factor {V : Type*} [AddCommGroup V] [Module K V]
    (τ : ∀ n, SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n →ₗ[K] V) (g : ℕ → V →ₗ[K] K)
    (hg0 : ∀ j, g j (τ 0 1) = circleValue v s ^ j)
    (hg : ∀ m j (u : SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) (m + 1)),
      g j (τ (m + 1) u) = skeinTrace x v s (m + j + 1)
        (SkeinAlgebra.incl _ _ (by omega) u * SkeinAlgebra.ofBraid _ _ (linkingBraid m j)))
    (A : ∀ n, Nat.Partition n → V) (hA : ∀ n u, τ n u ∈ Submodule.span K (Set.range (A n))) :
    LinearIndependent K fun p : Σ n, Nat.Partition n => A p.1 p.2 := by
  have hfin : ∀ n, Finite {μ : YoungDiagram // μ.card = n} := finite_card_eq
  let _ : ∀ n, Fintype {μ : YoungDiagram // μ.card = n} := fun n => Fintype.ofFinite _
  have hcv : circleValue v s ≠ 0 := by
    refine div_ne_zero (fun h => one_sub_sq_ne_zero hv ?_) (sub_inv_ne_zero hs)
    rw [sub_eq_zero, pow_two]
    nth_rewrite 2 [← sub_eq_zero.1 h]
    rw [mul_inv_cancel₀ (Units.ne_zero v)]
  have hB : ∀ p : Σ n, {μ : YoungDiagram // μ.card = n},
      ∃ u : SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) p.1, ∃ c : K, c ≠ 0 ∧
        ∀ j, g j (τ p.1 u) = c * circleEigen x v s p.2.1 ^ j := by
    rintro ⟨n, μ, hμ⟩
    cases n with
    | zero =>
      obtain rfl := YoungDiagram.eq_bot_of_card_eq_zero hμ
      exact ⟨1, 1, one_ne_zero, fun j => by rw [hg0, one_mul, circleEigen_bot]⟩
    | succ m =>
      obtain ⟨U, hU, -⟩ := exists_std_rowReading μ hμ
      obtain ⟨u, hu⟩ := skeinToHecke_surjective x s (m + 1) (matUnit (admissible_sq hs) U U)
      exact ⟨u, _, mul_ne_zero (pow_ne_zero _ hcv) (trGen_weight_ne_zero hv hs hsk U), fun j => by
        rw [hg, value_matUnit hs (one_sub_sq_ne_zero hv) U hu, hU]⟩
  choose u c hc hgu using hB
  have hind : LinearIndependent K fun p : Σ n, {μ : YoungDiagram // μ.card = n} =>
      τ p.1 (u p) := by
    refine LinearIndependent.of_comp
      ((LinearMap.funLeft K K fun j : Multiplicative ℕ => j.toAdd).comp (LinearMap.pi g)) ?_
    have hinj : Function.Injective fun p : Σ n, {μ : YoungDiagram // μ.card = n} =>
        powersHom K (circleEigen x v s p.2.1) := by
      rintro ⟨n, μ, hμ⟩ ⟨n', μ', hμ'⟩ h
      obtain rfl := circleEigen_injective hv hs hxk hsk ((powersHom K).injective h)
      obtain rfl : n = n' := hμ.symm.trans hμ'
      rfl
    have h := ((linearIndependent_monoidHom (Multiplicative ℕ) K).comp _ hinj).units_smul
      fun p => Units.mk0 _ (hc p)
    have e : (((LinearMap.funLeft K K fun j : Multiplicative ℕ => j.toAdd).comp (LinearMap.pi g)) ∘
        fun p : Σ n, {μ : YoungDiagram // μ.card = n} => τ p.1 (u p)) =
        ((fun p => Units.mk0 _ (hc p)) • ((fun f : Multiplicative ℕ →* K => (f : _ → K)) ∘
          fun p : Σ n, {μ : YoungDiagram // μ.card = n} =>
            powersHom K (circleEigen x v s p.2.1))) := by
      funext p j
      simp [hgu, powersHom_apply, Units.smul_def]
    rw [e]
    exact h
  exact linearIndependent_sigma_of_card_eq (fun n μ => τ n (u ⟨n, μ⟩)) A
    (fun n => by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_card_eq])
    hind (fun n μ => hA n _)

end Generic

end Homfly
