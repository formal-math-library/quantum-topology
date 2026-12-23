/-
Holomorphic vector fields on a projective line with the same divergence at both ends.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LineWeight

/-!
# Equal divergences at the ends of a line

The fields along a standard line are a finite dimensional space and take all values at both ends.
So a holomorphic vector field with zeros of the same divergence at both ends has weight zero: it
vanishes along the line.

## Main results

* `LaszloRigidity.IsStandardLine.re_divergence_eq`: the weight of a field;
* `LaszloRigidity.IsStandardLine.eq_zero_of_divergence_eq`: fields of weight zero.
-/

open Complex Filter FurtherTheory.Faithful Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace LaszloRigidity

/-- The sum of the real eigenvalues of a complex linear map. -/
theorem trace_restrictScalars_eq {N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] Fin N → ℂ) :
    LinearMap.trace ℝ (Fin N → ℂ) (L.restrictScalars ℝ) =
      2 * (LinearMap.trace ℂ (Fin N → ℂ) L).re := by
  have h1 : L.restrictScalars ℝ = ∑ i, ((LinearMap.toSpanSingleton ℂ _
      (L (Pi.single i 1))).restrictScalars ℝ) ∘ₗ (LinearMap.proj (R := ℝ) i) := by
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.proj_apply]
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    simp
  rw [h1, map_sum, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin N)), Matrix.trace, re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  have h2 : LinearMap.proj (R := ℝ) i ∘ₗ ((LinearMap.toSpanSingleton ℂ _
      (L (Pi.single i 1))).restrictScalars ℝ) = Algebra.lmul ℝ ℂ (L (Pi.single i 1) i) := by
    refine LinearMap.ext fun c => ?_
    simp [mul_comm]
  rw [h2]
  refine (Algebra.trace_complex_apply _).trans ?_
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {J : M → E → E} {X : M → E}
  {m m' : ℂ → M} {N : ℕ} {z : OpenPartialHomeomorph M (Fin N → ℂ)}
  (hJ : ∀ x, HasHolomorphicFunctionsAt I J x)

include hJ

/-- The fields along a line as pairs. -/
theorem mem_lineFields_zero {p : (ℂ → E) × (ℂ → E)} :
    p ∈ lineFields I J m m' 0 ↔ IsLineField I J m m' p.1 p.2 := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun b hb => ?_⟩, fun h => ⟨h.left, h.right, fun b hb f hf => ?_⟩⟩
  · obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ (m b))
    exact eq_of_dComplex_eq hz hx fun f hf => by simpa using h.2.2 b hb f hf
  · rw [h.inv b hb, pow_zero, one_mul]

/-- Constant multiples of fields along a line. -/
theorem complexMul_mem (hm : IsHolomorphicInto I J m) (hm' : IsHolomorphicInto I J m')
    (hinv : ∀ b ≠ 0, m' b⁻¹ = m b) {p : (ℂ → E) × (ℂ → E)} (hp : p ∈ lineFields I J m m' 0)
    (c : ℂ) : (fun b => complexMul J (m b) c (p.1 b), fun b => complexMul J (m' b) c (p.2 b)) ∈
      lineFields I J m m' 0 := by
  rw [mem_lineFields_zero hJ] at hp ⊢
  exact ⟨isHolomorphicAlong_complexMul hm hp.left (differentiable_const c),
    isHolomorphicAlong_complexMul hm' hp.right (differentiable_const c), fun b hb => by
      simp only [hinv b hb, hp.inv b hb]⟩

omit hJ [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A complex subspace of the tangent space that no differential of a holomorphic function kills. -/
theorem eq_top_of_dComplex_eq_zero {x : M} (hz : IsHolomorphicChart I J z) (hx : x ∈ z.source)
    {T : Submodule ℝ E} (hT : ∀ (c : ℂ), ∀ v ∈ T, complexMul J x c v ∈ T)
    (h : ∀ f : M → ℂ, (∀ᶠ y in 𝓝 x, IsHolomorphicFunctionAt I J f y) →
      (∀ v ∈ T, dComplex I f x v = 0) → dComplex I f x = 0) : T = ⊤ := by
  let W : Submodule ℂ (Fin N → ℂ) :=
    { carrier := vectorIn I z x '' T
      add_mem' := by
        rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨v + w, T.add_mem hv hw, vectorIn_add z x v w⟩
      zero_mem' := ⟨0, T.zero_mem, funext fun a => map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨v, hv, rfl⟩
        exact ⟨_, hT c v hv, hz.vectorIn_complexMul hx c v⟩ }
  have h1 := span_vectorIn_eq_top hz hx (σ := fun v : T => v.1) fun f hf h2 =>
    h f hf fun v hv => h2 ⟨v, hv⟩
  have h2 : W = ⊤ := top_le_iff.1 (h1 ▸ Submodule.span_le.2
    (range_subset_iff.2 fun v => ⟨v.1, v.2, rfl⟩))
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨w, hw, hwv⟩ : vectorIn I z x v ∈ W := h2 ▸ Submodule.mem_top
  exact hz.vectorIn_injective hx hwv ▸ hw

namespace IsStandardLine

variable (h : IsStandardLine I J m m')

include h

/-- The fields along a standard line are a finite dimensional space. -/
theorem finiteDimensional_lineFields : FiniteDimensional ℝ (lineFields I J m m' 0) := by
  let e : lineFields I J m m' 0 →ₗ[ℝ] E × E :=
    ((LinearMap.proj 0).prodMap (LinearMap.proj 0)) ∘ₗ (lineFields I J m m' 0).subtype
  let t : ℂ →ₗ[ℝ] ℂ → E :=
    { toFun := fun c b => complexMul J (m b) (c * b) (velocity I m b)
      map_add' := fun c c' => funext fun b => by
        simp only [complexMul, add_mul, add_re, add_im, add_smul, Pi.add_apply]
        abel
      map_smul' := fun r c => funext fun b => by
        simp only [complexMul, smul_mul_assoc, smul_re, smul_im, smul_eq_mul, mul_smul,
          RingHom.id_apply, Pi.smul_apply, smul_add] }
  have ht : ∀ p : LinearMap.ker e, p.1.1.1 ∈ LinearMap.range t := fun p => by
    have h1 : (p.1.1.1 0, p.1.1.2 0) = 0 := p.2
    obtain ⟨c, hc⟩ := h.exists_eq _ _ ((mem_lineFields_zero hJ).1 p.1.2) (congrArg Prod.fst h1)
      (congrArg Prod.snd h1)
    exact ⟨c, (funext hc).symm⟩
  have : FiniteDimensional ℝ (LinearMap.ker e) := by
    refine FiniteDimensional.of_injective (LinearMap.codRestrict (LinearMap.range t)
      (LinearMap.fst ℝ (ℂ → E) (ℂ → E) ∘ₗ (lineFields I J m m' 0).subtype ∘ₗ
        (LinearMap.ker e).subtype) ht) ((injective_iff_map_eq_zero _).2 fun p hp => ?_)
    have h1 : p.1.1.1 = 0 := congrArg Subtype.val hp
    have h2 : (p.1.1.1 0, p.1.1.2 0) = 0 := p.2
    refine Subtype.ext (Subtype.ext (Prod.ext h1 (funext fun b => ?_)))
    obtain rfl | hb := eq_or_ne b 0
    · exact congrArg Prod.snd h2
    · have h3 := ((mem_lineFields_zero hJ).1 p.1.2).inv b⁻¹ (inv_ne_zero hb)
      rw [inv_inv, h1] at h3
      exact h3
  have := Module.Finite.equiv e.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker e)

/-- The fields along a standard line take all values at the end `0`. -/
theorem exists_mem_eq (v : E) : ∃ p ∈ lineFields I J m m' 0, p.1 0 = v := by
  obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ (m 0))
  have h1 := eq_top_of_dComplex_eq_zero hz hx (T := (lineFields I J m m' 0).map
    (LinearMap.proj 0 ∘ₗ LinearMap.fst ℝ (ℂ → E) (ℂ → E))) ?_ ?_
  · exact (h1 ▸ Submodule.mem_top : v ∈ _)
  · rintro c _ ⟨p, hp, rfl⟩
    exact ⟨_, complexMul_mem hJ h.left h.right h.inv hp c, rfl⟩
  · exact fun f hf h2 => h.dComplex_eq_zero 0 f hf fun τ τ' hτ =>
      h2 _ ⟨(τ, τ'), (mem_lineFields_zero hJ).2 hτ, rfl⟩

/-- The fields along a standard line take all values at the end `∞`. -/
theorem exists_mem_eq' (v : E) : ∃ p ∈ lineFields I J m m' 0, p.2 0 = v := by
  obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ (m' 0))
  have h1 := eq_top_of_dComplex_eq_zero hz hx (T := (lineFields I J m m' 0).map
    (LinearMap.proj 0 ∘ₗ LinearMap.snd ℝ (ℂ → E) (ℂ → E))) ?_ ?_
  · exact (h1 ▸ Submodule.mem_top : v ∈ _)
  · rintro c _ ⟨p, hp, rfl⟩
    exact ⟨_, complexMul_mem hJ h.left h.right h.inv hp c, rfl⟩
  · exact fun f hf h2 => h.dComplex_eq_zero' f hf fun τ τ' hτ =>
      h2 _ ⟨(τ, τ'), (mem_lineFields_zero hJ).2 hτ, rfl⟩

variable (hX : IsHolomorphicField I J X) (h0 : HasZeroOfOrder I J X 1 (m 0))
  (h0' : HasZeroOfOrder I J X 1 (m' 0))

include hX h0 h0'

/-- **The weight of a field** on a line with real weight. -/
theorem re_divergence_eq {c : ℝ}
    (hc : ∀ b, X (m b) = complexMul J (m b) (c * b) (velocity I m b)) :
    2 * (divergence I J X (m 0)).re = 2 * (divergence I J X (m' 0)).re +
      c * finrank ℝ (lineFields I J m m' 1) ∧ 0 < finrank ℝ (lineFields I J m m' 1) := by
  have hv := fun b hb => (IsLineField.velocity hJ h.left h.right h.inv).inv b hb
  have hc' : ∀ b, X (m' b) = complexMul J (m' b) (-c * b) (velocity I m' b) := fun b => by
    obtain rfl | hb := eq_or_ne b 0
    · rw [← leadingTerm_zero hX (hasZeroOfOrder_zero (hJ _) X) Fin.elim0,
        leadingTerm_eq_zero_of_lt hX h0' one_pos]
      simp [complexMul]
    · have h2 := h.inv b⁻¹ (inv_ne_zero hb)
      have h3 := hv b⁻¹ (inv_ne_zero hb)
      rw [inv_inv] at h2 h3
      obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ (m' b))
      refine hz.vectorIn_injective hx ?_
      rw [h2, hc, ← h3, ← h2, hz.vectorIn_complexMul hx, hz.vectorIn_complexMul hx,
        hz.vectorIn_complexMul hx, smul_smul]
      congr 1
      field_simp
  obtain ⟨N, z, hz, hx, -⟩ := id h0
  obtain ⟨N', z', hz', hx', -⟩ := id h0'
  have := h.finiteDimensional_lineFields hJ
  obtain ⟨hfin, h1⟩ := trace_sub_trace hJ hX h.left h.right h.inv hc hc' hz hx hz' hx'
    (h.exists_mem_eq hJ) (h.exists_mem_eq' hJ)
  rw [divergence_eq hX h0 hz hx, divergence_eq hX h0' hz' hx', ← trace_restrictScalars_eq,
    ← trace_restrictScalars_eq]
  refine ⟨h1, finrank_pos_iff_exists_ne_zero.2 ⟨⟨(velocity I m,
    fun b => complexMul J (m' b) (-b) (velocity I m' b)), isHolomorphicAlong_velocity hJ h.left,
      isHolomorphicAlong_complexMul h.right (isHolomorphicAlong_velocity hJ h.right)
        differentiable_neg, fun b hb f hf => ?_⟩, fun h2 => h.velocity_ne_zero
          (congrArg (fun p => p.1.1 0) h2)⟩⟩
  have h2 := hf.self_of_nhds
  rw [← h.inv b hb] at h2 ⊢
  change dComplex I f (m' b⁻¹) (complexMul J (m' b⁻¹) (-b⁻¹) (velocity I m' b⁻¹)) =
    b ^ 1 * dComplex I f (m' b⁻¹) (velocity I m b)
  rw [← hv b hb, dComplex_complexMul h2, dComplex_complexMul h2]
  field_simp

/-- **Fields with the same divergence at both ends** of a standard line are zero along it. -/
theorem eq_zero_of_divergence_eq (hdiv : divergence I J X (m 0) = divergence I J X (m' 0)) (b : ℂ) :
    X (m b) = 0 := by
  have hzero : ∀ {x}, HasZeroOfOrder I J X 1 x → X x = 0 := fun {x} hx => by
    rw [← leadingTerm_zero hX (hasZeroOfOrder_zero (hJ x) X) Fin.elim0,
      leadingTerm_eq_zero_of_lt hX hx one_pos]
  have hline : IsLineField I J m m' (fun b => X (m b)) fun b => X (m' b) :=
    ⟨fun f b hf => h.left.2 _ b (hX f _ hf), fun f b hf => h.right.2 _ b (hX f _ hf),
      fun b hb => by rw [h.inv b hb]⟩
  obtain ⟨c, hc⟩ := h.exists_eq _ _ hline (hzero h0) (hzero h0')
  obtain ⟨h1, h2⟩ := divergence_complexMul hX h0 (star c)
  obtain ⟨h1', h2'⟩ := divergence_complexMul hX h0' (star c)
  obtain ⟨h3, h4⟩ := h.re_divergence_eq hJ (isHolomorphicField_complexMul hX (star c)) h1 h1'
    (c := normSq c) fun b => by
      obtain ⟨N, z, hx, hz⟩ := exists_chart (hJ (m b))
      refine hz.vectorIn_injective hx ?_
      rw [hc, hz.vectorIn_complexMul hx, hz.vectorIn_complexMul hx, hz.vectorIn_complexMul hx,
        smul_smul, ← mul_assoc, star_def, mul_comm _ c, mul_conj]
  rw [h2, h2', hdiv, left_eq_add, mul_eq_zero, map_eq_zero, Nat.cast_eq_zero] at h3
  rw [hc, h3.resolve_right h4.ne']
  simp [complexMul]

end IsStandardLine

end LaszloRigidity
