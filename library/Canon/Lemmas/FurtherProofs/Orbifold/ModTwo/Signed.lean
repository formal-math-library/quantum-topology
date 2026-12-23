/-
Data of instanton homology modulo two from data with signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Slice
import Canon.Lemmas.FurtherProofs.SingularDetection.Rank

/-!
# Homology modulo two from homology with signs

The numbers of trajectories of a slice with signs are integers.  Modulo two they are the numbers of
trajectories without signs.  If the complex modulo two is exact, then so is the complex over the
complex numbers.

## Main definition

* `FurtherProofs.Orbifold.FloerSlice.modTwo`: the data modulo two.

## Main results

* `FurtherProofs.Orbifold.Family.Signs.intCast_number`: the number of solutions modulo two.
* `FurtherProofs.Orbifold.FloerSlice.exists_eq_vecMul_of_isExact_modTwo`: exactness.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold Matrix

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (corner_bordered isInvertible_bordered)
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.SingularDetection (mem_span_of_vecMul_eq_zero)

/-- A sum of signs modulo two is the number of its terms. -/
private theorem intCast_finsum_ite {ι : Type*} {s : Set ι} [DecidablePred (· ∈ s)] {f : ι → ℤ}
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    ((∑ᶠ i, if i ∈ s then f i else 0 : ℤ) : ZMod 2) = s.ncard := by
  have h1 : (Function.support fun i => if i ∈ s then f i else 0) = s := by
    ext i
    by_cases hi : i ∈ s
    · rcases hf i hi with h | h <;> simp [hi, h]
    · simp [hi]
  by_cases hs : s.Finite
  · rw [finsum_eq_sum_of_support_subset (s := hs.toFinset) _ (by rw [h1, hs.coe_toFinset]),
      Int.cast_sum, ncard_eq_toFinset_card s hs, Finset.cast_card]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := hs.mem_toFinset.1 hi
    rcases hf i hi with h | h <;> simp [hi, h]
  · rw [finsum_of_infinite_support (h1.symm ▸ hs : (Function.support _).Infinite),
      Set.Infinite.ncard hs, Int.cast_zero, Nat.cast_zero]

section Number

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : Family F Λ} {S : Set (M → FormSpace)}

/-- **The number of solutions modulo two** does not depend on the signs. -/
theorem Family.Signs.intCast_number (o : P.Signs S) (C : Λ → (M → FormSpace) → Φ) :
    (((P.problem C).number {z | z.2 ∈ S} o.sgn : ℤ) : ZMod 2) =
      (P.problem C).parity {z | z.2 ∈ S} := by
  classical
  let Q := P.problem C
  refine (intCast_finsum_ite (s := {c : Quotient (Q.setoid {z | z.2 ∈ S}) | Q.IsRegular c.out.1})
    fun c hc => ?_).trans (intCast_finsum_ite fun _ _ => .inl rfl).symm
  obtain ⟨L, hL, hi⟩ := hc
  change o.sgn _ (Q.linearization _) = 1 ∨ o.sgn _ (Q.linearization _) = -1
  rw [hL.linearization_eq, Problem.Signs.sgn, dif_pos c.out.2.2]
  exact o.sign_eq_one_or ((corner_bordered _).trans (fst_comp_eq_fieldOperator hL
    c.out.2.1.isField)) (isInvertible_bordered hi)

end Number

namespace SliceDatum

/-- The numbers of trajectories modulo two. -/
theorem IsCount.isCountModTwo {N : SliceDatum (𝓡 3)} {o : N.Signs}
    {n : N.CriticalClass → N.CriticalClass → ℤ} (h : IsCount o n) :
    IsCountModTwo fun s t => (n s t : ZMod 2) := by
  have h1 {s t : N.CriticalClass} {f} {Z : Set N.CriticalClass}
      (h : HasNumber o s t f ((Z.indicator 1 s - Z.indicator 1 t) * n s t)) :
      HasNumberModTwo s t f ((Z.indicator 1 s - Z.indicator 1 t) * n s t) := by
    refine ⟨h.1, ((o _).intCast_number _).symm.trans ?_⟩
    rw [h.2]
    classical simp [indicator_apply]
  exact ⟨fun hS => (h.outgoing hS).mono fun _ h c hc R hR s t => h1 (h c hc R hR s t),
    fun hS => (h.incoming hS).mono fun _ h c hc R hR s t => h1 (h c hc R hR s t)⟩

end SliceDatum

/-- If the differential modulo two is exact, then so is the differential over the complex
numbers. -/
private theorem exists_eq_vecMul_of_modTwo {S : Type*} [Fintype S] {D : Matrix S S ℤ}
    (h0 : D * D = 0) (h : ∀ b : S → ZMod 2, b ᵥ* D.map (↑) = 0 → ∃ c, b = c ᵥ* D.map (↑))
    {a : S → ℂ} (ha : a ᵥ* D.map (↑) = 0) : ∃ b, a = b ᵥ* D.map (↑) := by
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := Ideal.span {(2 : ℤ)}) (N := D.vecMulLinear.range) (N' := D.vecMulLinear.ker)
    (P := D.vecMulLinear.ker) (IsNoetherian.noetherian _) le_rfl fun z hz => by
      have hz' : z ᵥ* D = 0 := hz
      obtain ⟨c, hc⟩ := h (fun s => z s) (by
        funext t
        simpa [vecMul, dotProduct] using congrArg (Int.cast : ℤ → ZMod 2) (congrFun hz' t))
      choose c' hc' using fun s => ZMod.intCast_surjective (c s)
      have h1 s : (2 : ℤ) ∣ z s - (c' ᵥ* D) s := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
        rw [Int.cast_sub, congrFun hc s]
        simp [vecMul, dotProduct, hc']
      choose w hw using h1
      have hw' : z = c' ᵥ* D + (2 : ℤ) • w := funext fun s => by
        simp [← hw s]
      rw [hw']
      refine Submodule.add_mem_sup ⟨c', rfl⟩ (Submodule.smul_mem_smul
        (Ideal.mem_span_singleton_self _) ?_)
      have h2 : (2 : ℤ) • w ᵥ* D = 0 := by
        rw [← Matrix.smul_vecMul, ← hz', hw', Matrix.add_vecMul, vecMul_vecMul, h0]
        simp
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hr0 : (r : ℂ) ≠ 0 := fun h1 => by
    rw [Int.cast_eq_zero.1 h1, Ideal.mem_span_singleton] at hr
    omega
  refine (?_ : a ∈ (D.map ((↑) : ℤ → ℂ)).vecMulLinear.range).imp fun _ => Eq.symm
  refine Submodule.span_le.2 ?_ (mem_span_of_vecMul_eq_zero D ha)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨b, hb⟩ := hr' (Submodule.smul_mem_pointwise_smul z r _ hz)
  refine ⟨(r : ℂ)⁻¹ • fun s => (b s : ℂ), funext fun t => ?_⟩
  have h1 := congrArg (Int.cast : ℤ → ℂ) (congrFun hb t)
  rw [vecMulLinear_apply, smul_vecMul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hr0]
  simpa [vecMul, dotProduct] using h1

namespace FloerSlice

variable (N : FloerSlice)

/-- The data modulo two of a slice with signs. -/
def modTwo : ModTwoSlice where
  datum := N.datum
  isSmoothTerm_term := N.isSmoothTerm_term
  isRegular := N.isRegular
  isRegularTo x z hz L hL hF hk := N.isRegularTo x z hz L hL hF (hk.trans one_le_two)
  exists_isSmoothTerm_detects := N.exists_isSmoothTerm_detects
  exists_isSmoothTerm_isClock := N.exists_isSmoothTerm_isClock
  differential := N.differential.map (Int.cast : ℤ → ZMod 2)
  differential_self s := by rw [Matrix.map_apply, N.differential_self, Int.cast_zero]
  isCount := N.isCount.isCountModTwo

/-- **If the complex modulo two is exact**, so is the complex over the complex numbers. -/
theorem exists_eq_vecMul_of_isExact_modTwo (h0 : N.differential * N.differential = 0)
    (h : N.modTwo.IsExact) {a : N.Generator → ℂ} (ha : a ᵥ* N.differential.map (↑) = 0) :
    ∃ b : N.Generator → ℂ, a = b ᵥ* N.differential.map (↑) := by
  have h1 (c : N.modTwo.Generator →₀ ZMod 2) :
      ⇑(N.modTwo.boundary c) = c ᵥ* N.differential.map ((↑) : ℤ → ZMod 2) := by
    funext t
    rw [ModTwoSlice.boundary, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact Finsupp.finsetSum_apply _ _ _
  refine exists_eq_vecMul_of_modTwo h0 (fun b hb => ?_) ha
  obtain ⟨c, hc⟩ := h (x := Finsupp.equivFunOnFinite.symm b)
    (DFunLike.coe_injective ((h1 _).trans hb))
  exact ⟨c, (congrArg DFunLike.coe hc).symm.trans (h1 c)⟩

end FloerSlice

end FurtherProofs.Orbifold
