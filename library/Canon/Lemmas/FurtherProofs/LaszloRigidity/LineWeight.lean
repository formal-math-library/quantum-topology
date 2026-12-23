/-
The weight of a holomorphic vector field on a projective line whose ends are zeros.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LineBracket
import Mathlib.LinearAlgebra.Trace

/-!
# The weight of a vector field on a line

Let a holomorphic vector field be `c b ∂/∂b` along a projective line.  It acts by the bracket on the
holomorphic fields along the line, and the values of these at the two ends compare the sum of the
eigenvalues of this action with the sums of the eigenvalues at the ends.  So these differ by a
multiple of `c`.

## Main definition

* `LaszloRigidity.lineFields`: holomorphic fields along a line.

## Main results

* `LaszloRigidity.exists_lineOperator`: the action;
* `LaszloRigidity.trace_sub_trace`: the difference of the ends.
-/

open Complex Filter FurtherTheory.Faithful Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace LaszloRigidity

/-- The sums of the eigenvalues in an exact sequence. -/
theorem trace_eq_add {K R S E : Type*} [Field K] [AddCommGroup R] [Module K R] [AddCommGroup S]
    [Module K S] [AddCommGroup E] [Module K E] [FiniteDimensional K R] [FiniteDimensional K S]
    [FiniteDimensional K E] {i : R →ₗ[K] S} {e : S →ₗ[K] E} (hi : Injective i) (he : Surjective e)
    (hie : LinearMap.range i = LinearMap.ker e) {f : S →ₗ[K] S} {f' : R →ₗ[K] R} {g : E →ₗ[K] E}
    (h1 : i ∘ₗ f' = f ∘ₗ i) (h2 : e ∘ₗ f = g ∘ₗ e) :
    LinearMap.trace K S f = LinearMap.trace K R f' + LinearMap.trace K E g := by
  obtain ⟨t, ht⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 he)
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hei : e ∘ₗ i = 0 := LinearMap.ext fun x => by
    have h3 : i x ∈ LinearMap.ker e := hie ▸ ⟨x, rfl⟩
    exact h3
  have h3 : i ∘ₗ (r ∘ₗ (LinearMap.id - t ∘ₗ e)) + t ∘ₗ e = LinearMap.id := LinearMap.ext fun s => by
    have h4 : s - t (e s) ∈ LinearMap.range i := by
      rw [hie, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun ht (e s)).symm
    obtain ⟨x, hx⟩ := h4
    have h5 : r (i x) = x := LinearMap.congr_fun hr x
    simp [← hx, h5]
    rw [hx, sub_add_cancel]
  have h4 : (r ∘ₗ (LinearMap.id - t ∘ₗ e)) ∘ₗ i = LinearMap.id := by
    rw [LinearMap.comp_assoc, LinearMap.sub_comp, LinearMap.comp_assoc, hei, LinearMap.comp_zero,
      sub_zero, LinearMap.id_comp, hr]
  have h5 : f = (i ∘ₗ f') ∘ₗ (r ∘ₗ (LinearMap.id - t ∘ₗ e)) + (f ∘ₗ t) ∘ₗ e := by
    rw [h1, LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add, h3, LinearMap.comp_id]
  rw [h5, map_add, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h4, LinearMap.id_comp,
    LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc, ht,
    LinearMap.comp_id]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The pairs of holomorphic fields `σ` along `m` and `σ'` along `m'` with `σ' b⁻¹ = b ^ k σ b`. -/
def lineFields (J : M → E → E) (m m' : ℂ → M) (k : ℕ) : Submodule ℝ ((ℂ → E) × (ℂ → E)) where
  carrier := {p | IsHolomorphicAlong I J m p.1 ∧ IsHolomorphicAlong I J m' p.2 ∧
    ∀ b ≠ 0, ∀ f : M → ℂ, (∀ᶠ y in 𝓝 (m b), IsHolomorphicFunctionAt I J f y) →
      dComplex I f (m b) (p.2 b⁻¹) = b ^ k * dComplex I f (m b) (p.1 b)}
  add_mem' {p q} hp hq := by
    refine ⟨fun f b hf => ?_, fun f b hf => ?_, fun b hb f hf => ?_⟩
    · simp only [Prod.fst_add, Pi.add_apply, map_add]
      exact (hp.1 f b hf).add (hq.1 f b hf)
    · simp only [Prod.snd_add, Pi.add_apply, map_add]
      exact (hp.2.1 f b hf).add (hq.2.1 f b hf)
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add]
      rw [hp.2.2 b hb f hf, hq.2.2 b hb f hf, mul_add]
  zero_mem' := by
    refine ⟨fun f b hf => ?_, fun f b hf => ?_, fun b hb f hf => ?_⟩
    · simp
    · simp
    · simp
  smul_mem' c p hp := by
    refine ⟨fun f b hf => ?_, fun f b hf => ?_, fun b hb f hf => ?_⟩
    · simp only [Prod.smul_fst, Pi.smul_apply, map_smul]
      exact (hp.1 f b hf).const_smul c
    · simp only [Prod.smul_snd, Pi.smul_apply, map_smul]
      exact (hp.2.1 f b hf).const_smul c
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, map_smul]
      rw [hp.2.2 b hb f hf, mul_smul_comm]

variable {I} {J : M → E → E} {X : M → E} {m m' : ℂ → M}
  {N : ℕ} {z : OpenPartialHomeomorph M (Fin N → ℂ)} {b : ℂ}

section

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  (hJ : ∀ x, HasHolomorphicFunctionsAt I J x)

include hJ

/-- A holomorphic field along a curve that vanishes outside of `0` is zero. -/
theorem eq_zero_of_forall_ne {τ : ℂ → E} (hτ : IsHolomorphicAlong I J m τ) (h : ∀ b ≠ 0, τ b = 0) :
    τ = 0 := by
  funext b
  obtain rfl | hb := eq_or_ne b 0
  · obtain ⟨N, z, hz0, hz⟩ := exists_chart (hJ (m 0))
    refine eq_of_dComplex_eq hz hz0 fun f hf => ?_
    refine tendsto_nhds_unique ((hτ f 0 hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_) (l := 𝓝[≠] 0)
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [h a ha, Pi.zero_apply, map_zero, map_zero]
  · exact h b hb

/-- Complex multiples of a sum. -/
theorem complexMul_add (x : M) (c : ℂ) (v w : E) :
    complexMul J x c (v + w) = complexMul J x c v + complexMul J x c w := by
  obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ x)
  refine hz.vectorIn_injective hx ?_
  rw [vectorIn_add, hz.vectorIn_complexMul hx, hz.vectorIn_complexMul hx, hz.vectorIn_complexMul hx,
    vectorIn_add, smul_add]

/-- Complex multiples of a real multiple. -/
theorem complexMul_smul (x : M) (c : ℂ) (r : ℝ) (v : E) :
    complexMul J x c (r • v) = r • complexMul J x c v := by
  obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ x)
  refine hz.vectorIn_injective hx ?_
  rw [vectorIn_smul, hz.vectorIn_complexMul hx, hz.vectorIn_complexMul hx, vectorIn_smul,
    smul_comm]

variable (hX : IsHolomorphicField I J X) (hm : IsHolomorphicInto I J m)
  (hm' : IsHolomorphicInto I J m') (hinv : ∀ b ≠ 0, m' b⁻¹ = m b) {c : ℝ}
  (hc : ∀ b, X (m b) = complexMul J (m b) (c * b) (velocity I m b))
  (hc' : ∀ b, X (m' b) = complexMul J (m' b) (-c * b) (velocity I m' b))

include hX hm hm' hinv hc hc'

/-- The bracket with a vector field on the fields along a line. -/
theorem lineBracket_mem {k : ℕ} {p : (ℂ → E) × (ℂ → E)} (hp : p ∈ lineFields I J m m' k) :
    (lineBracket I J X m (fun b => c * b) p.1,
      lineBracket I J X m' (fun b => -c * b) p.2 - (k * c : ℝ) • p.2) ∈ lineFields I J m m' k := by
  have h2 := isHolomorphicAlong_lineBracket hJ hX hm' hc' hp.2.1 (by fun_prop)
  refine ⟨isHolomorphicAlong_lineBracket hJ hX hm hc hp.1 (by fun_prop), fun f b hf => ?_,
    fun b hb f hf => ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
    exact (h2 f b hf).sub ((hp.2.1 f b hf).const_smul (k * c))
  · obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun a => dComplex I f (m a) (p.1 a) := ⟨_, rfl⟩
    have h3 := dComplex_lineBracket (b := b⁻¹) hJ hX hm' hc' hp.2.1 (f := f) (hinv b hb ▸ hf)
    have h4 : HasDerivAt (fun a => dComplex I f (m' a) (p.2 a))
        ((k * b ^ (k - 1) * G b + b ^ k * deriv G b) * -b ^ 2) b⁻¹ := by
      have h5 := (hasDerivAt_pow k b).mul (hG ▸ (hp.1 f b hf).hasDerivAt : HasDerivAt G _ b)
      have h6 : HasDerivAt ((fun x => x ^ k) * G) (k * b ^ (k - 1) * G b + b ^ k * deriv G b)
          b⁻¹⁻¹ := by rwa [inv_inv]
      refine (h6.comp b⁻¹ (hasDerivAt_inv (inv_ne_zero hb))).congr_of_eventuallyEq ?_ |>.congr_deriv
        (by rw [inv_pow, inv_inv])
      filter_upwards [eventually_ne_nhds (inv_ne_zero hb), hm'.1.continuousAt.eventually
        ((hinv b hb).symm ▸ hf.eventually_nhds)] with a ha hfa
      have h7 := hinv a⁻¹ (inv_ne_zero ha)
      rw [inv_inv] at h7
      have h8 := hp.2.2 a⁻¹ (inv_ne_zero ha) f (h7 ▸ hfa)
      rw [inv_inv] at h8
      rw [h7, h8, hG]
      rfl
    change dComplex I f (m b) (lineBracket I J X m' (fun b => -c * b) p.2 b⁻¹ -
      (k * c : ℝ) • p.2 b⁻¹) =
        b ^ k * dComplex I f (m b) (lineBracket I J X m (fun b => c * b) p.1 b)
    rw [h4.deriv, hinv b hb, hp.2.2 b hb _ (hX f _ hf)] at h3
    rw [map_sub, map_smul, h3, dComplex_lineBracket hJ hX hm hc hp.1 hf, hp.2.2 b hb f hf,
      real_smul, ← hG]
    have h5 : (k : ℂ) * b ^ (k - 1) * b = k * b ^ k := by
      cases k with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
    have h6 : b⁻¹ * b ^ 2 = b := by field_simp
    rw [show dComplex I f (m b) (p.1 b) = G b by rw [hG]]
    push_cast
    linear_combination (c * (k * b ^ (k - 1) * G b + b ^ k * deriv G b)) * h6 + c * G b * h5

/-- The bracket is a linear map. -/
theorem exists_lineOperator (k : ℕ) : ∃ F : lineFields I J m m' k →ₗ[ℝ] lineFields I J m m' k,
    ∀ p, (F p).1 = (lineBracket I J X m (fun b => c * b) p.1.1,
      lineBracket I J X m' (fun b => -c * b) p.1.2 - (k * c : ℝ) • p.1.2) := by
  refine ⟨{ toFun := fun p => ⟨_, lineBracket_mem hJ hX hm hm' hinv hc hc' p.2⟩
            map_add' := fun p q => Subtype.ext (Prod.ext (funext fun b => ?_) (funext fun b => ?_))
            map_smul' := fun r p => Subtype.ext (Prod.ext (funext fun b => ?_)
              (funext fun b => ?_)) }, fun p => rfl⟩
  · exact lineBracket_add hJ hX hm hc p.2.1 q.2.1 b
  · have h1 := lineBracket_add hJ hX hm' hc' p.2.2.1 q.2.2.1 b
    change lineBracket I J X m' (fun b => -c * b) (fun b => p.1.2 b + q.1.2 b) b -
      (k * c : ℝ) • (p.1.2 b + q.1.2 b) = (_ - _) + (_ - _)
    rw [h1, smul_add]
    exact add_sub_add_comm _ _ _ _
  · exact lineBracket_smul hJ hX hm hc p.2.1 r b
  · have h1 := lineBracket_smul hJ hX hm' hc' p.2.2.1 r b
    change lineBracket I J X m' (fun b => -c * b) (fun b => r • p.1.2 b) b -
      (k * c : ℝ) • (r • p.1.2 b) = r • (_ - _)
    rw [h1, smul_sub, smul_comm]
    rfl

omit hX hm hm' hinv hc hc' in
/-- The fields along a line that vanish at the end `∞`. -/
theorem exists_inclusion (hm' : IsHolomorphicInto I J m') (hinv : ∀ b ≠ 0, m' b⁻¹ = m b) :
    ∃ i : lineFields I J m m' 1 →ₗ[ℝ] lineFields I J m m' 0,
      (∀ p, (i p).1 = (p.1.1, fun b => complexMul J (m' b) b (p.1.2 b))) ∧ Injective i ∧
        ∀ p, p.1.2 0 = 0 ↔ p ∈ LinearMap.range i := by
  have h1 : ∀ p : lineFields I J m m' 1,
      (p.1.1, fun b => complexMul J (m' b) b (p.1.2 b)) ∈ lineFields I J m m' 0 := fun p => by
    refine ⟨p.2.1, isHolomorphicAlong_complexMul hm' p.2.2.1 differentiable_id, fun b hb f hf => ?_⟩
    rw [pow_zero, one_mul]
    change dComplex I f (m b) (complexMul J (m' b⁻¹) b⁻¹ (p.1.2 b⁻¹)) = _
    rw [hinv b hb, dComplex_complexMul hf.self_of_nhds, p.2.2.2 b hb f hf, pow_one,
      inv_mul_cancel_left₀ hb]
  let i : lineFields I J m m' 1 →ₗ[ℝ] lineFields I J m m' 0 :=
    { toFun := fun p => ⟨_, h1 p⟩
      map_add' := fun p q => Subtype.ext (Prod.ext rfl (funext fun b => complexMul_add hJ _ _ _ _))
      map_smul' := fun r p => Subtype.ext (Prod.ext rfl
        (funext fun b => complexMul_smul hJ _ _ _ _)) }
  refine ⟨i, fun p => rfl, (injective_iff_map_eq_zero i).2 fun p hp => ?_, fun p => ⟨fun hp => ?_,
    ?_⟩⟩
  · refine Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) hp :)
      (eq_zero_of_forall_ne hJ p.2.2.1 fun b hb => ?_))
    obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ (m' b))
    have h2 : complexMul J (m' b) b (p.1.2 b) = 0 := congrArg (fun p => p.1.2 b) hp
    have h3 : vectorIn I z (m' b) (0 : E) = 0 := funext fun a => map_zero _
    refine hz.vectorIn_injective hx (((smul_eq_zero.1 ?_).resolve_left hb).trans h3.symm)
    rw [← hz.vectorIn_complexMul hx, h2, h3]
  · obtain ⟨σ, hσ, h2⟩ := exists_eq_complexMul hJ hm' p.2.2.1 hp
    refine ⟨⟨(p.1.1, σ), p.2.1, hσ, fun b hb f hf => ?_⟩,
      Subtype.ext (Prod.ext rfl (funext fun b => (h2 b).symm))⟩
    have h3 := p.2.2.2 b hb f hf
    rw [h2, hinv b hb, dComplex_complexMul hf.self_of_nhds, pow_zero, one_mul] at h3
    rw [pow_one, ← h3, mul_inv_cancel_left₀ hb]
  · rintro ⟨q, rfl⟩
    change complexMul J (m' 0) 0 (q.1.2 0) = 0
    simp [complexMul]

omit hm hc in
/-- **The sum of the eigenvalues at an end.** -/
theorem trace_lineOperator_eq [FiniteDimensional ℝ (lineFields I J m m' 0)]
    (hz : IsHolomorphicChart I J z) (hx : m' 0 ∈ z.source)
    (hspan : ∀ v, ∃ p ∈ lineFields I J m m' 0, p.2 0 = v)
    {F₀ : lineFields I J m m' 0 →ₗ[ℝ] lineFields I J m m' 0}
    {F₁ : lineFields I J m m' 1 →ₗ[ℝ] lineFields I J m m' 1}
    (hF₀ : ∀ p, (F₀ p).1 = (lineBracket I J X m (fun b => c * b) p.1.1,
      lineBracket I J X m' (fun b => -c * b) p.1.2 - ((0 : ℕ) * c : ℝ) • p.1.2))
    (hF₁ : ∀ p, (F₁ p).1 = (lineBracket I J X m (fun b => c * b) p.1.1,
      lineBracket I J X m' (fun b => -c * b) p.1.2 - ((1 : ℕ) * c : ℝ) • p.1.2)) :
    FiniteDimensional ℝ (lineFields I J m m' 1) ∧ LinearMap.trace ℝ _ F₀ =
      LinearMap.trace ℝ _ F₁ - LinearMap.trace ℝ (Fin N → ℂ)
        ((fderiv ℂ (fieldIn I z X) (z (m' 0))).toLinearMap.restrictScalars ℝ) := by
  obtain ⟨i, hi, hinj, hker⟩ := exists_inclusion hJ hm' hinv
  have : FiniteDimensional ℝ (lineFields I J m m' 1) := FiniteDimensional.of_injective i hinj
  refine ⟨this, ?_⟩
  let e : lineFields I J m m' 0 →ₗ[ℝ] Fin N → ℂ :=
    { toFun := fun p => vectorIn I z (m' 0) (p.1.2 0)
      map_add' := fun p q => vectorIn_add z _ _ _
      map_smul' := fun r p => vectorIn_smul z _ _ _ }
  rw [sub_eq_add_neg, ← map_neg]
  refine trace_eq_add (i := i) (e := e) hinj (fun w => ?_) (Submodule.ext fun p => ?_)
    (LinearMap.ext fun p => Subtype.ext (Prod.ext ?_ (funext fun b => ?_)))
    (LinearMap.ext fun p => ?_)
  · obtain ⟨v, hv⟩ := hz.exists_dComplex_eq hx w
    obtain ⟨p, hp, rfl⟩ := hspan v
    exact ⟨⟨p, hp⟩, funext hv⟩
  · rw [← hker]
    obtain ⟨N', z', hx', hz'⟩ := exists_chart (hJ (m' 0))
    have h3 : vectorIn I z (m' 0) (0 : E) = 0 := funext fun a => map_zero _
    exact ⟨fun h => (congrArg (vectorIn I z (m' 0)) h).trans h3,
      fun h => hz.vectorIn_injective hx (h.trans h3.symm)⟩
  · change (i (F₁ p)).1.1 = (F₀ (i p)).1.1
    rw [hi, hF₁, hF₀, hi]
  · change (i (F₁ p)).1.2 b = (F₀ (i p)).1.2 b
    rw [hi, hF₁, hF₀, hi]
    obtain ⟨N', z', hx', hz'⟩ := exists_chart (hJ (m' b))
    have h4 := lineBracket_complexMul (s := fun b => -c * b) hJ hX hm' hc' p.2.2.1
      differentiable_id b
    change complexMul J (m' b) b (lineBracket I J X m' (fun b => -c * b) p.1.2 b -
      ((1 : ℕ) * c : ℝ) • p.1.2 b) = lineBracket I J X m' (fun b => -c * b)
        (fun b => complexMul J (m' b) (id b) (p.1.2 b)) b - ((0 : ℕ) * c : ℝ) • _
    refine hz'.vectorIn_injective hx' ?_
    rw [h4, deriv_id, hz'.vectorIn_complexMul hx', sub_eq_add_neg, ← neg_smul, vectorIn_add,
      vectorIn_smul, Nat.cast_zero, zero_mul, zero_smul, sub_zero, vectorIn_add,
      hz'.vectorIn_complexMul hx', hz'.vectorIn_complexMul hx']
    ext a
    simp only [id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, real_smul, ofReal_neg, Nat.cast_one,
      one_mul, mul_one]
    ring
  · refine Eq.trans (congrArg (vectorIn I z (m' 0)) ?_)
      (vectorIn_lineBracket (s := fun b => -c * b) hJ hX hm' hc' p.2.2.1 hz hx (mul_zero _))
    rw [hF₀, Nat.cast_zero, zero_mul, zero_smul, sub_zero]

omit hX hm hm' hc hc' hJ [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The ends of a line can be interchanged. -/
theorem swap_mem {k : ℕ} {p : (ℂ → E) × (ℂ → E)} (hp : p ∈ lineFields I J m m' k) :
    p.swap ∈ lineFields I J m' m k := by
  refine ⟨hp.2.1, hp.1, fun b hb f hf => ?_⟩
  have h1 := hinv b⁻¹ (inv_ne_zero hb)
  rw [inv_inv] at h1
  have h2 := hp.2.2 b⁻¹ (inv_ne_zero hb) f (h1 ▸ hf)
  rw [inv_inv] at h2
  rw [h1, Prod.snd_swap, Prod.fst_swap, h2, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero k hb)]

/-- **The weight of a vector field on a line** is a difference of sums of eigenvalues. -/
theorem trace_sub_trace [FiniteDimensional ℝ (lineFields I J m m' 0)]
    (hz : IsHolomorphicChart I J z) (hx : m 0 ∈ z.source) {N' : ℕ}
    {z' : OpenPartialHomeomorph M (Fin N' → ℂ)} (hz' : IsHolomorphicChart I J z')
    (hx' : m' 0 ∈ z'.source)
    (hspan : ∀ v, ∃ p ∈ lineFields I J m m' 0, p.1 0 = v)
    (hspan' : ∀ v, ∃ p ∈ lineFields I J m m' 0, p.2 0 = v) :
    FiniteDimensional ℝ (lineFields I J m m' 1) ∧ LinearMap.trace ℝ (Fin N → ℂ)
        ((fderiv ℂ (fieldIn I z X) (z (m 0))).toLinearMap.restrictScalars ℝ) =
      LinearMap.trace ℝ (Fin N' → ℂ)
        ((fderiv ℂ (fieldIn I z' X) (z' (m' 0))).toLinearMap.restrictScalars ℝ) +
          c * finrank ℝ (lineFields I J m m' 1) := by
  obtain ⟨F₀, hF₀⟩ := exists_lineOperator hJ hX hm hm' hinv hc hc' 0
  obtain ⟨F₁, hF₁⟩ := exists_lineOperator hJ hX hm hm' hinv hc hc' 1
  obtain ⟨hfin, h1⟩ := trace_lineOperator_eq hJ hX hm' hinv hc' hz' hx' hspan' hF₀ hF₁
  have hinv' : ∀ b ≠ 0, m b⁻¹ = m' b := fun b hb => by
    rw [← hinv b⁻¹ (inv_ne_zero hb), inv_inv]
  let e : ∀ k, lineFields I J m m' k ≃ₗ[ℝ] lineFields I J m' m k := fun k =>
    { toFun := fun p => ⟨p.1.swap, swap_mem hinv p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨p.1.swap, swap_mem hinv' p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := Module.Finite.equiv (e 0)
  have := Module.Finite.equiv (e 1)
  have h2 := trace_lineOperator_eq (c := -c) (F₀ := (e 0).conj F₀)
    (F₁ := (e 1).conj F₁ + c • LinearMap.id) hJ hX hm hinv' (by simpa using hc) hz hx
    (fun v => ?_) (fun p => ?_) fun p => ?_
  · refine ⟨hfin, ?_⟩
    rw [map_add, map_smul, LinearMap.trace_id, LinearMap.trace_conj', LinearMap.trace_conj', h1,
      smul_eq_mul, ← (e 1).finrank_eq] at h2
    linarith [h2.2]
  · obtain ⟨p, hp, hv⟩ := hspan v
    exact ⟨p.swap, swap_mem hinv hp, hv⟩
  · refine Eq.trans (congrArg Prod.swap (hF₀ ((e 0).symm p))) (Prod.ext ?_ ?_)
    · change lineBracket I J X m' (fun b => -c * b) p.1.1 - ((0 : ℕ) * c : ℝ) • p.1.1 = _
      simp only [ofReal_neg, Nat.cast_zero, zero_mul, zero_smul, sub_zero]
    · change lineBracket I J X m (fun b => c * b) p.1.2 = _
      simp only [ofReal_neg, Nat.cast_zero, zero_mul, zero_smul, sub_zero, neg_neg]
  · refine Eq.trans (congrArg (fun q => q.swap + c • p.1) (hF₁ ((e 1).symm p))) (Prod.ext ?_ ?_)
    · change lineBracket I J X m' (fun b => -c * b) p.1.1 - ((1 : ℕ) * c : ℝ) • p.1.1 +
        c • p.1.1 = _
      simp only [ofReal_neg, Nat.cast_one, one_mul, sub_add_cancel]
    · change lineBracket I J X m (fun b => c * b) p.1.2 + c • p.1.2 = _
      simp only [ofReal_neg, Nat.cast_one, one_mul, neg_neg, neg_smul, sub_neg_eq_add]

end

end LaszloRigidity
