/-
Conditional expectations are compressions of representations.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Stinespring
import Canon.Lemmas.Subfactor.ConditionalExpectation
import Canon.Lemmas.VonNeumann.DirectedSup
import Canon.Lemmas.VonNeumann.NormalHom.CompletelyAdditive
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The dilation of a conditional expectation

A conditional expectation `E` of `M` onto `N` is completely positive, so it is the compression
`V⋆ π V` of a representation `π` of `M`. If `E` preserves the suprema of directed sets, then `π`
is normal.

## Main results

* `FurtherNotions.kosakiIndex.re_sum_inner_expectation_nonneg`: complete positivity.
* `FurtherNotions.kosakiIndex.exists_isDilation`: the dilation.
* `FurtherNotions.kosakiIndex.IsDilation.isNormalMap`: normality of the representation.
* `FurtherNotions.kosakiIndex.IsDilation.exists_extension`: bounded maps out of the dilation.
-/

universe u

open scoped InnerProductSpace Topology ComplexOrder
open Filter VonNeumannAlgebra Subfactor

namespace FurtherNotions.kosakiIndex

section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

/-- A bounded family of operators that converges to zero on a dense set converges to zero. -/
theorem tendsto_apply_zero_of_dense {α : Type*} {l : Filter α} {T : α → H →L[ℂ] K} {r : ℝ}
    (hr : ∀ a, ‖T a‖ ≤ r) {s : Set H} (hs : Dense s)
    (h : ∀ ξ ∈ s, Tendsto (fun a => T a ξ) l (𝓝 0)) (ξ : H) :
    Tendsto (fun a => T a ξ) l (𝓝 0) := by
  have h1 : (∃ C, ∀ i, ‖T i‖ ≤ C) ↔ Equicontinuous ((↑) ∘ T) :=
    (NormedSpace.equicontinuous_TFAE T).out 5 1
  exact ((h1.mp ⟨r, hr⟩).isClosed_setOfPred_tendsto continuous_const).closure_subset_iff.mpr h
    (hs ξ)

end

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]

/-- An increasing net of bounded operators that converges pointwise has its limit as least upper
bound. -/
theorem isLUB_range_of_tendsto_apply {g : ι → H →L[ℂ] H} (hg : Monotone g) {x : H →L[ℂ] H}
    (hx : ∀ η, Tendsto (fun i => g i η) atTop (𝓝 (x η))) : IsLUB (Set.range g) x := by
  refine ⟨?_, fun u hu => ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine sub_nonneg.mp (nonneg_of_tendsto_apply_of_eventually (F := fun j => g j - g i)
      ((eventually_ge_atTop i).mono fun j hj => sub_nonneg.mpr (hg hj)) fun η => ?_)
    exact (hx η).sub tendsto_const_nhds
  · refine sub_nonneg.mp (nonneg_of_tendsto_apply_of_eventually (F := fun j => u - g j)
      (l := atTop) (Eventually.of_forall fun j => sub_nonneg.mpr (hu ⟨j, rfl⟩)) fun η => ?_)
    exact tendsto_const_nhds.sub (hx η)

/-- An increasing net of bounded operators converges pointwise to its least upper bound. -/
theorem tendsto_apply_of_isLUB_range {g : ι → H →L[ℂ] H} (hg : Monotone g) {x : H →L[ℂ] H}
    (hx : IsLUB (Set.range g) x) (η : H) : Tendsto (fun i => g i η) atTop (𝓝 (x η)) := by
  refine (tendsto_apply_of_isLUB (Set.range_nonempty g) (directedOn_range.mpr hg.directed_le)
    hx η).comp (f := Set.rangeFactorization g)
    (tendsto_atTop_atTop_of_monotone (fun i j hij => hg hij) ?_)
  rintro ⟨_, i, rfl⟩
  exact ⟨i, le_rfl⟩

variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- **A conditional expectation is completely positive.** -/
theorem re_sum_inner_expectation_nonneg (hE : IsExpectation N M E) {ι : Type*} [Fintype ι]
    (x : ι → H →L[ℂ] H) (hx : ∀ i, x i ∈ M) (v : ι → H) :
    0 ≤ (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re := by
  classical
  have := N.isClosed_toStarSubalgebra
  have hxx : ∀ i j, star (x i) * x j ∈ M := fun i j => mul_mem (star_mem (hx i)) (hx j)
  let a : CStarMatrix ι ι N.toStarSubalgebra :=
    CStarMatrix.ofMatrix fun i j => ⟨E (star (x i) * x j), hE.map_mem (hxx i j)⟩
  have haij : ∀ i j, ((a i j : N.toStarSubalgebra) : H →L[ℂ] H) = E (star (x i) * x j) :=
    fun _ _ => rfl
  have ha : star a = a := CStarMatrix.ext fun i j => Subtype.ext <| by
    rw [CStarMatrix.star_apply]
    change star (E (star (x j) * x i)) = E (star (x i) * x j)
    rw [← hE.map_star (hxx j i), star_mul, star_star]
  let := CStarAlgebra.spectralOrder N.toStarSubalgebra
  have := CStarAlgebra.spectralOrderedRing N.toStarSubalgebra
  let := CStarAlgebra.spectralOrder (CStarMatrix ι ι N.toStarSubalgebra)
  have := CStarAlgebra.spectralOrderedRing (CStarMatrix ι ι N.toStarSubalgebra)
  -- otherwise some `-(c a c)` is `d⋆ d`, and its diagonal entries are negatives of values of `E`
  obtain ⟨n, hn⟩ := exists_eq_star_mul_self a ha fun c d hc hdd => by
    have hcN : ∀ i j, ((c i j : N.toStarSubalgebra) : H →L[ℂ] H) ∈ N := fun i j => (c i j).2
    refine CStarMatrix.ext fun k i => ?_
    set z : H →L[ℂ] H := ∑ j, x j * (c j i : N.toStarSubalgebra) with hz
    have hzM : z ∈ M := sum_mem fun j _ => mul_mem (hx j) (hE.le (hcN j i))
    have h1 : (((c * a * c) i i : N.toStarSubalgebra) : H →L[ℂ] H) = E (star z * z) := by
      have e1 : ∀ j, ((c i j : N.toStarSubalgebra) : H →L[ℂ] H) =
          star ((c j i : N.toStarSubalgebra) : H →L[ℂ] H) := fun j => by
        conv_lhs => rw [← hc]
        rfl
      have e2 : star z * z = ∑ j, ∑ k, star ((c j i : N.toStarSubalgebra) : H →L[ℂ] H) *
          (star (x j) * x k) * (c k i : N.toStarSubalgebra) := by
        rw [hz, star_sum, Finset.sum_mul_sum]
        simp only [star_mul, mul_assoc]
      rw [e2, hE.map_sum _ fun j _ => sum_mem fun k _ =>
        mul_mem (mul_mem (star_mem (hE.le (hcN j i))) (hxx j k)) (hE.le (hcN k i))]
      simp only [CStarMatrix.mul_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
        Finset.sum_mul, haij, e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hE.map_sum _ fun k _ =>
        mul_mem (mul_mem (star_mem (hE.le (hcN j i))) (hxx j k)) (hE.le (hcN k i))]
      exact Finset.sum_congr rfl fun k _ =>
        (hE.map_mul_mul (star_mem (hcN j i)) (hxx j k) (hcN k i)).symm
    have h2 : (((star d * d) i i : N.toStarSubalgebra) : H →L[ℂ] H) =
        ∑ k, star ((d k i : N.toStarSubalgebra) : H →L[ℂ] H) * (d k i : N.toStarSubalgebra) := by
      simp only [CStarMatrix.mul_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
      rfl
    have h3 : ∑ k, star ((d k i : N.toStarSubalgebra) : H →L[ℂ] H) *
        (d k i : N.toStarSubalgebra) = -E (star z * z) := by
      rw [← h2, hdd, ← h1]
      rfl
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => star_mul_self_nonneg
      ((d k i : N.toStarSubalgebra) : H →L[ℂ] H)).mp (le_antisymm
        (h3 ▸ neg_nonpos.mpr (hE.map_nonneg (mul_mem (star_mem hzM) hzM) (star_mul_self_nonneg z)))
        (Finset.sum_nonneg fun k _ => star_mul_self_nonneg _)) k (Finset.mem_univ k)
    exact Subtype.ext ((CStarRing.star_mul_self_eq_zero_iff _).mp h4)
  have key : matrixForm N.toStarSubalgebra.subtype a v =
      ∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ := by
    simp only [matrixForm, matrixAct, inner_sum]
    rfl
  rw [← key, hn, matrixForm_star_mul_self, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- A conditional expectation preserves the order of the elements of `M`. -/
theorem expectation_le_expectation (hE : IsExpectation N M E) {x y : H →L[ℂ] H} (hx : x ∈ M)
    (hy : y ∈ M) (h : x ≤ y) : E x ≤ E y := by
  have := hE.map_nonneg (sub_mem hy hx) (sub_nonneg.mpr h)
  rwa [hE.map_sub hy hx, sub_nonneg] at this

/-- A normal expectation is continuous along pointwise convergent increasing nets. -/
theorem tendsto_expectation_apply (hE : IsExpectation N M E) (hn : IsNormalOn M E)
    {g : ι → H →L[ℂ] H} (hg : Monotone g) (hgM : ∀ i, g i ∈ M) {x : H →L[ℂ] H}
    (hx : ∀ η, Tendsto (fun i => g i η) atTop (𝓝 (x η))) (η : H) :
    Tendsto (fun i => E (g i) η) atTop (𝓝 (E x η)) := by
  refine tendsto_apply_of_isLUB_range (g := fun i => E (g i))
    (fun i j hij => expectation_le_expectation hE (hgM i) (hgM j) (hg hij)) ?_ η
  have := hn (Set.range g) (by rintro _ ⟨i, rfl⟩; exact hgM i) (Set.range_nonempty g)
    (directedOn_range.mpr hg.directed_le) x (isLUB_range_of_tendsto_apply hg hx)
  rwa [← Set.range_comp] at this

end

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- A representation `π` of `M` and a map `V` of `H` into its space that *dilate* the map `E` of
`M`: the compression `V⋆ π(x) V` is `E x`, and the vectors `π(x) V v` are total. -/
structure IsDilation (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : Prop where
  /-- The compression is `E`. -/
  inner_eq : ∀ x v w, ⟪V v, π x (V w)⟫_ℂ = ⟪v, E x w⟫_ℂ
  /-- The dilation is minimal. -/
  dense_span : Dense (Submodule.span ℂ
    (Set.range fun p : M.toStarSubalgebra × H => π p.1 (V p.2)) : Set K)

/-- An expectation has a dilation. -/
theorem exists_isDilation (hE : IsExpectation N M E) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K), IsDilation E π V := by
  have := M.isClosed_toStarSubalgebra
  let φ : M.toStarSubalgebra →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun x => E x
      map_add' := fun x y => hE.map_add x.2 y.2
      map_smul' := fun c x => hE.map_smul c x.2 }
  obtain ⟨K, _, _, _, π, V, hV, hd⟩ := exists_stinespring φ (fun x => hE.map_star x.2) fun s => by
    have h := re_sum_inner_expectation_nonneg hE (ι := s) (fun p => p.1.1) (fun p => p.1.1.2)
      fun p => p.1.2
    have e : ∀ f : M.toStarSubalgebra × H → ℂ, ∑ p : s, f p = ∑ p ∈ s, f p :=
      fun f => Finset.sum_coe_sort s f
    rw [← e]
    simp_rw [← e]
    exact h
  exact ⟨K, inferInstance, inferInstance, inferInstance, π, V, hV, hd⟩

namespace IsDilation

variable {π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)} {V : H →L[ℂ] K} (D : IsDilation E π V)
include D

/-- The inner products of the total vectors. -/
theorem inner_apply_apply (x y : M.toStarSubalgebra) (v w : H) :
    ⟪π x (V v), π y (V w)⟫_ℂ = ⟪v, E (star (x : H →L[ℂ] H) * y) w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    ← mul_apply_eq_comp, ← map_mul]
  exact D.inner_eq _ v w

/-- The norm of a sum of total vectors. -/
theorem norm_sum_sq {ι : Type*} (s : Finset ι) (x : ι → M.toStarSubalgebra) (v : ι → H) :
    ‖∑ i ∈ s, π (x i) (V (v i))‖ ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, ⟪v i, E (star (x i : H →L[ℂ] H) * x j) (v j)⟫_ℂ).re := by
  have h : ⟪∑ i ∈ s, π (x i) (V (v i)), ∑ i ∈ s, π (x i) (V (v i))⟫_ℂ =
      ∑ i ∈ s, ∑ j ∈ s, ⟪v i, E (star (x i : H →L[ℂ] H) * x j) (v j)⟫_ℂ := by
    simp only [sum_inner, inner_sum, D.inner_apply_apply]
    exact Finset.sum_comm
  rw [← h, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The representation in a dilation of a normal expectation is normal. -/
theorem isNormalMap (hE : IsExpectation N M E) (hn : IsNormalOn M E) :
    IsNormalMap fun x => π x := by
  classical
  refine isNormalMap_of_isCompletelyAdditive π fun P e hP horth hsup η ε hε => ?_
  -- the remainders of the partial sums
  let q : Finset P → M.toStarSubalgebra := fun F => e - ∑ p ∈ F, (p : M.toStarSubalgebra)
  let S : Finset P → Finset (H →L[ℂ] H) := fun F => F.image fun p => (p.1 : H →L[ℂ] H)
  have hinj : Function.Injective fun p : P => (p.1 : H →L[ℂ] H) := fun a b h =>
    Subtype.ext (Subtype.ext h)
  have hS : ∀ F, ↑(S F) ⊆ Subtype.val '' P := fun F a ha => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    exact ⟨p.1, p.2, rfl⟩
  have hqS : ∀ F, (q F : H →L[ℂ] H) = e - ∑ p ∈ S F, p := fun F => by
    rw [Finset.sum_image fun a _ b _ h => hinj h]
    simp [q]
  have hP' : ∀ p ∈ Subtype.val '' P, IsStarProjection (p : H →L[ℂ] H) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨congrArg Subtype.val (hP p hp).isIdempotentElem.eq,
      congrArg Subtype.val (hP p hp).isSelfAdjoint.star_eq⟩
  have horth' : ∀ p ∈ Subtype.val '' P, ∀ r ∈ Subtype.val '' P, p ≠ r →
      (p : H →L[ℂ] H) * r = 0 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨r, hr, rfl⟩ hne
    exact congrArg Subtype.val (horth p hp r hr fun h => hne (congrArg _ h))
  have hq : ∀ F, IsStarProjection (q F : H →L[ℂ] H) := fun F => by
    rw [hqS]
    exact hsup.isStarProjection_sub_sum hP' horth' (hS F)
  have hqe : ∀ w : H, Tendsto (fun F => (q F : H →L[ℂ] H) w) atTop (𝓝 0) := by
    intro w
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨T, hT, hG⟩ := exists_finset_norm_apply_sub_sum_lt hsup hP' horth' w hδ
    refine ⟨T.preimage (fun p : P => (p.1 : H →L[ℂ] H)) hinj.injOn, fun F hF => ?_⟩
    rw [dist_zero_right, hqS]
    refine hG (S F) (hS F) fun p hp => ?_
    obtain ⟨r, hr, rfl⟩ := hT hp
    exact Finset.mem_image.mpr ⟨⟨r, hr⟩, hF (Finset.mem_preimage.mpr hp), rfl⟩
  have hmono : Monotone fun F => (e : H →L[ℂ] H) - q F := by
    intro F G hFG
    simp only [hqS, sub_sub_cancel]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image hFG)
      fun p hp _ => (hP' p (hS G hp)).nonneg
  have hqM : ∀ F, (q F : H →L[ℂ] H) ∈ M := fun F => (q F).2
  have heM : (e : H →L[ℂ] H) ∈ M := e.2
  -- they tend to zero on the total vectors, hence everywhere
  have h1 : ∀ ξ ∈ Submodule.span ℂ (Set.range fun p : M.toStarSubalgebra × H => π p.1 (V p.2)),
      Tendsto (fun F => π (q F) ξ) atTop (𝓝 0) := by
    intro ξ hξ
    induction hξ using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simpa using ha.add hb
    | smul c a _ ha => simpa using ha.const_smul c
    | mem ξ h =>
      obtain ⟨⟨x, v⟩, rfl⟩ := h
      have hxM : (x : H →L[ℂ] H) ∈ M := x.2
      have hlim := tendsto_expectation_apply hE hn (ι := Finset P)
        (g := fun F => star (x : H →L[ℂ] H) * ((e : H →L[ℂ] H) - q F) * x)
        (fun F G hFG => star_left_conjugate_le_conjugate (hmono hFG) _)
        (fun F => mul_mem (mul_mem (star_mem hxM) (sub_mem heM (hqM F))) hxM)
        (x := star (x : H →L[ℂ] H) * e * x) (fun w => by
          have h7 := ((star (x : H →L[ℂ] H)).continuous.tendsto _).comp
            ((tendsto_const_nhds (x := (e : H →L[ℂ] H) ((x : H →L[ℂ] H) w))).sub (hqe (x.1 w)))
          rw [sub_zero] at h7
          exact h7) v
      have h3 : ∀ F, ‖π (q F) (π x (V v))‖ ^ 2 =
          (⟪v, E (star (x : H →L[ℂ] H) * e * x) v⟫_ℂ -
            ⟪v, E (star (x : H →L[ℂ] H) * ((e : H →L[ℂ] H) - q F) * x) v⟫_ℂ).re := by
        intro F
        have e1 : star (q F : H →L[ℂ] H) * q F = q F := by
          rw [(hq F).isSelfAdjoint.star_eq, (hq F).isIdempotentElem.eq]
        have e2 : ⟪π (q F) (π x (V v)), π (q F) (π x (V v))⟫_ℂ =
            ⟪v, E (star (x : H →L[ℂ] H) * q F * x) v⟫_ℂ := by
          rw [← mul_apply_eq_comp, ← map_mul, D.inner_apply_apply]
          change ⟪v, E (star ((q F : H →L[ℂ] H) * x) * ((q F : H →L[ℂ] H) * x)) v⟫_ℂ = _
          rw [star_mul, mul_assoc, ← mul_assoc (star (q F : H →L[ℂ] H)), e1, mul_assoc]
        rw [← inner_sub_right, ← sub_apply, ← hE.map_sub (mul_mem (mul_mem (star_mem hxM) heM) hxM)
            (mul_mem (mul_mem (star_mem hxM) (sub_mem heM (hqM F))) hxM), ← sub_mul, ← mul_sub,
          sub_sub_cancel, ← e2, inner_self_eq_norm_sq_to_K]
        norm_cast
      have h4 : Tendsto (fun F => ‖π (q F) (π x (V v))‖ ^ 2) atTop (𝓝 0) := by
        simp only [h3]
        have h5 := (Complex.continuous_re.tendsto _).comp
          ((tendsto_const_nhds (x := ⟪v, E (star (x : H →L[ℂ] H) * e * x) v⟫_ℂ)).sub
            ((tendsto_const_nhds (x := v)).inner hlim (𝕜 := ℂ)))
        simpa only [Function.comp_def, sub_self, Complex.zero_re] using h5
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h6 := (Real.continuous_sqrt.tendsto 0).comp h4
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h6
  have h2 := tendsto_apply_zero_of_dense (T := fun F => π (q F)) (r := 1)
    (fun F => (norm_starAlgHom_le π _).trans (hq F).norm_le) D.dense_span h1 η
  obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.mp h2 ε hε).exists
  refine ⟨F.image Subtype.val, by simp, ?_⟩
  rw [dist_zero_right] at hF
  rwa [Finset.sum_image fun a _ b _ h => Subtype.ext h, ← sum_apply, ← map_sum, ← sub_apply,
    ← map_sub]

/-- A map of the total vectors that is linear in `H` and bounded on finite sums extends to the
dilation. -/
theorem exists_extension (f : M.toStarSubalgebra → H →ₗ[ℂ] L) {C : ℝ}
    (hf : ∀ (n : ℕ) (x : Fin n → M.toStarSubalgebra) (v : Fin n → H),
      ‖∑ i, f (x i) (v i)‖ ≤ C * ‖∑ i, π (x i) (V (v i))‖) :
    ∃ T : K →L[ℂ] L, ∀ x v, T (π x (V v)) = f x v := by
  let e : (M.toStarSubalgebra × H →₀ ℂ) →ₗ[ℂ] K :=
    Finsupp.linearCombination ℂ fun p => π p.1 (V p.2)
  let g : (M.toStarSubalgebra × H →₀ ℂ) →ₗ[ℂ] L := Finsupp.linearCombination ℂ fun p => f p.1 p.2
  have he : DenseRange e := by
    have h := D.dense_span
    rwa [← Finsupp.range_linearCombination] at h
  have hg : ∀ c, ‖g c‖ ≤ C * ‖e c‖ := by
    intro c
    let σ : Fin c.support.card ≃ c.support := c.support.equivFin.symm
    have h := hf _ (fun i => (σ i).1.1) fun i => c (σ i).1 • (σ i).1.2
    have h1 : g c = ∑ i, f (σ i).1.1 (c (σ i).1 • (σ i).1.2) := by
      rw [Equiv.sum_comp σ fun p => f p.1.1 (c p.1 • p.1.2),
        Finset.sum_coe_sort c.support fun p => f p.1 (c p • p.2)]
      simp only [map_smul]
      rfl
    have h2 : e c = ∑ i, π (σ i).1.1 (V (c (σ i).1 • (σ i).1.2)) := by
      rw [Equiv.sum_comp σ fun p => π p.1.1 (V (c p.1 • p.1.2)),
        Finset.sum_coe_sort c.support fun p => π p.1 (V (c p • p.2))]
      simp only [map_smul]
      rfl
    rw [h1, h2]
    exact h
  refine ⟨g.extendOfNorm e, fun x v => ?_⟩
  have h := LinearMap.extendOfNorm_eq he ⟨C, hg⟩ (Finsupp.single (x, v) 1)
  simpa [e, g] using h

end IsDilation

end FurtherNotions.kosakiIndex
