import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets
import Canon.Published2.WeightedEulerChar

/-!
# Sums over sets of subspaces

A function on a set of subspaces is summed against the Euler characteristic with compact supports.
When the function takes each of its values on an algebraic set, this is its weighted Euler
characteristic: sets of orthogonal projectors are bounded, so algebraic ones are compact.  The
value on other sets follows from that on algebraic sets, as it is additive, and can differ from the
Euler characteristic.

## Main results

* `Published2.Links.WeightedEulerChar.subspaceSum_eq_weightedEulerChar`: the two sums agree for
  functions with algebraic level sets.
* `Published2.Links.WeightedEulerChar.exists_indicator_eq_sum`,
  `Published2.Links.WeightedEulerChar.subspaceChi_eq_sum`: the weight of any constructible level set
  from Euler characteristics of algebraic sets.
* `Published2.Links.WeightedEulerChar.subspaceSum_realLine`,
  `Published2.Links.WeightedEulerChar.weightedEulerChar_realLine`: an example where the sums differ.
-/

open Set AlgebraicTopology Matrix SkeinStructure.PlaneCurve SkeinStructure.Constructible
open SkeinStructure.Constructible (IsConstructible)

namespace Published2.Links.WeightedEulerChar

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates of a subspace are at most one. -/
theorem abs_subspaceCoord_le (W : Submodule ℂ (ι → ℂ)) (t : ι × ι × Bool) :
    |subspaceCoord W t| ≤ 1 := by
  set W' : Submodule ℂ (EuclideanSpace ℂ ι) :=
    W.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap
  set p : ℂ := (W'.starProjection (EuclideanSpace.single t.2.1 1)).ofLp t.1
  have hp : ‖p‖ ≤ 1 := by
    refine (PiLp.norm_apply_le _ _).trans ((W'.norm_starProjection_apply_le _).trans ?_)
    simp
  show |if t.2.2 then p.im else p.re| ≤ 1
  split_ifs
  exacts [(Complex.abs_im_le_norm p).trans hp, (Complex.abs_re_le_norm p).trans hp]

/-- An algebraic set of subspaces is compact, and its weight is its Euler characteristic. -/
theorem subspaceChi_eq_eulerCharacteristic {T : Set (Submodule ℂ (ι → ℂ))}
    (hT : IsAlgebraic (subspaceCoord '' T)) :
    subspaceChi T = eulerCharacteristic (subspaceCoord '' T) := by
  refine chi_eq_eulerCharacteristic hT ((isCompact_closedBall 0 1).of_isClosed_subset
    hT.isClosed ?_)
  rintro _ ⟨W, -, rfl⟩
  exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2
    (abs_subspaceCoord_le W))

/-- **The sum over a set of subspaces is the weighted Euler characteristic**, for functions that
take each value on an algebraic set. The set of subspaces is the range of `p`, with the topology for
which the orthogonal projector onto a subspace depends continuously on it. -/
theorem subspaceSum_eq_weightedEulerChar {X : Type} [TopologicalSpace X]
    {A : Type*} [AddCommGroup A] {p : X → Submodule ℂ (ι → ℂ)}
    (hp : Topology.IsEmbedding (subspaceCoord ∘ p)) {φ : Submodule ℂ (ι → ℂ) → A}
    (hφ : ∀ a, IsAlgebraic (subspaceCoord '' (range p ∩ φ ⁻¹' {a}))) :
    subspaceSum (range p) φ = Published2.WeightedEulerChar.weightedEulerChar (φ ∘ p) := by
  refine finsum_congr fun a => congrArg (· • a) ?_
  have hset : subspaceCoord '' (range p ∩ φ ⁻¹' {a}) =
      (subspaceCoord ∘ p) '' ((φ ∘ p) ⁻¹' {a}) := by
    rw [image_comp, preimage_comp, image_preimage_eq_range_inter]
  rw [subspaceChi_eq_eulerCharacteristic (hφ a), hset]
  exact (eulerCharacteristic_eq_of_homeomorph (hp.homeomorphImage _)).symm

/-! ### Other level sets -/

/-- The indicator of a constructible set of subspaces is a combination of the indicators of
algebraic sets of subspaces. -/
theorem exists_indicator_eq_sum {S : Set (Submodule ℂ (ι → ℂ))}
    (hS : IsConstructible (subspaceCoord '' S)) :
    ∃ l : {T : Set (Submodule ℂ (ι → ℂ)) // IsAlgebraic (subspaceCoord '' T)} →₀ ℤ,
      ∀ W, S.indicator (1 : Submodule ℂ (ι → ℂ) → ℤ) W =
        l.sum fun T n => n * T.1.indicator 1 W := by
  obtain ⟨l, hl⟩ := hS
  refine ⟨l.mapDomain fun A => ⟨subspaceCoord ⁻¹' A.1, ?_⟩, fun W => ?_⟩
  · rw [image_preimage_eq_inter_range]
    exact A.2.inter isAlgebraic_range_subspaceCoord
  · rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    have := congrFun hl (subspaceCoord W)
    rw [combination, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at this
    rw [indicator_image subspaceCoord_injective] at this
    exact this.symm

/-- **The weight of a constructible set of subspaces** is the same combination of the Euler
characteristics of these algebraic sets. -/
theorem subspaceChi_eq_sum {S : Set (Submodule ℂ (ι → ℂ))}
    (l : {T : Set (Submodule ℂ (ι → ℂ)) // IsAlgebraic (subspaceCoord '' T)} →₀ ℤ)
    (h : ∀ W, S.indicator (1 : Submodule ℂ (ι → ℂ) → ℤ) W =
      l.sum fun T n => n * T.1.indicator 1 W) :
    subspaceChi S = l.sum fun T n => n * eulerCharacteristic (subspaceCoord '' T.1) := by
  let F (T : {T : Set (Submodule ℂ (ι → ℂ)) // IsAlgebraic (subspaceCoord '' T)}) :
    {A : Set (ι × ι × Bool → ℝ) // IsAlgebraic A} := ⟨_, T.2⟩
  have e : (subspaceCoord '' S).indicator 1 = combination (ι × ι × Bool) (l.mapDomain F) := by
    rw [combination, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
    funext x
    rw [Finsupp.sum, Finset.sum_apply]
    by_cases hx : x ∈ range (subspaceCoord : Submodule ℂ (ι → ℂ) → _)
    · obtain ⟨W, rfl⟩ := hx
      have hi (T : Set (Submodule ℂ (ι → ℂ))) :
          (subspaceCoord '' T).indicator (1 : (ι × ι × Bool → ℝ) → ℤ) (subspaceCoord W) =
            T.indicator 1 W := indicator_image subspaceCoord_injective
      rw [hi, h, Finsupp.sum]
      exact Finset.sum_congr rfl fun T _ => congrArg (l T * ·) (hi T.1).symm
    · have hi (T : Set (Submodule ℂ (ι → ℂ))) :
          (subspaceCoord '' T).indicator (1 : (ι × ι × Bool → ℝ) → ℤ) x = 0 :=
        indicator_of_notMem (fun h => hx (image_subset_range _ _ h)) _
      rw [hi]
      exact (Finset.sum_eq_zero fun T _ => (congrArg (l T * ·) (hi T.1)).trans (mul_zero _)).symm
  rw [subspaceChi, chi, e, integral_combination, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun T _ => congrArg (l T * ·) ?_
  exact (chi_eq_closedValue T.2).symm.trans (subspaceChi_eq_eulerCharacteristic T.2)

/-! ### The lines of the real plane except one -/

/-- The coordinates of the complex line through a real point. -/
theorem subspaceCoord_span_singleton {w : ι → ℝ} (hw : w ⬝ᵥ w ≠ 0) :
    subspaceCoord (Submodule.span ℂ {fun i => (w i : ℂ)}) =
      fun i => if i.2.2 then 0 else w i.1 * w i.2.1 / (w ⬝ᵥ w) := by
  have hw' : ((w ⬝ᵥ w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw
  have hs : (fun i => (w i : ℂ)) ⬝ᵥ (fun i => (w i : ℂ)) = ((w ⬝ᵥ w : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [subspaceCoord_eq_matrixCoord _
    (q := ((w ⬝ᵥ w : ℝ) : ℂ)⁻¹ • vecMulVec (fun i => (w i : ℂ)) fun i => (w i : ℂ))]
  · funext i
    have h : (((w ⬝ᵥ w : ℝ) : ℂ)⁻¹ • vecMulVec (fun i => (w i : ℂ)) fun i => (w i : ℂ)) i.1 i.2.1 =
        ((w i.1 * w i.2.1 / (w ⬝ᵥ w) : ℝ) : ℂ) := by
      rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      push_cast
      ring
    rw [matrixCoord, h, Complex.ofReal_im, Complex.ofReal_re]
  · rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, hs, vecMulVec_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hw', mul_one]
  · ext i j
    simp [vecMulVec_apply, mul_comm]
  · intro v
    rw [Submodule.mem_span_singleton, Matrix.smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
    constructor
    · intro h
      refine ⟨((w ⬝ᵥ w : ℝ) : ℂ)⁻¹ * ((fun i => (w i : ℂ)) ⬝ᵥ v), ?_⟩
      rw [mul_smul]
      exact h
    · rintro ⟨c, rfl⟩
      rw [dotProduct_smul, hs, smul_smul, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hw', mul_one]

/-- The complex line through the real point `(1, t)` of the plane. -/
noncomputable def realLine (t : ℝ) : Submodule ℂ (Fin 2 → ℂ) :=
  Submodule.span ℂ {fun i => ((![1, t] : Fin 2 → ℝ) i : ℂ)}

/-- The coordinates of the line through `(1, t)`. -/
theorem subspaceCoord_realLine (t : ℝ) : subspaceCoord (realLine t) =
    fun i => if i.2.2 then 0 else ![1, t] i.1 * ![1, t] i.2.1 / (1 + t ^ 2) := by
  have h : (![1, t] : Fin 2 → ℝ) ⬝ᵥ ![1, t] = 1 + t ^ 2 := by simp [sq]
  rw [realLine, subspaceCoord_span_singleton (by rw [h]; positivity), h]

/-- The line through `(1, t)` depends continuously on `t`, and `t` on the line. -/
theorem isEmbedding_realLine : Topology.IsEmbedding (subspaceCoord ∘ realLine) := by
  have hc : Continuous (subspaceCoord ∘ realLine) := by
    have e : subspaceCoord ∘ realLine = fun t i =>
        if i.2.2 then 0 else ![1, t] i.1 * ![1, t] i.2.1 / (1 + t ^ 2) :=
      funext subspaceCoord_realLine
    rw [e]
    refine continuous_pi fun ⟨i, j, b⟩ => ?_
    have ht (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
    fin_cases i <;> fin_cases j <;> cases b <;> simp <;> fun_prop (disch := exact ht _)
  have h0 (t : ℝ) : subspaceCoord (realLine t) (0, 0, false) ≠ 0 := by
    rw [subspaceCoord_realLine]
    simp
    positivity
  let U : Set (Fin 2 × Fin 2 × Bool → ℝ) := {x | x (0, 0, false) ≠ 0}
  let f (t : ℝ) : U := ⟨subspaceCoord (realLine t), h0 t⟩
  let g (x : U) : ℝ := x.1 (0, 1, false) / x.1 (0, 0, false)
  have hfg : Function.LeftInverse g f := fun t => by
    simp only [f, g, subspaceCoord_realLine]
    have ht : 1 + t ^ 2 ≠ 0 := by positivity
    simp
    field_simp
  exact Topology.IsEmbedding.subtypeVal.comp (hfg.isEmbedding
    (((continuous_apply _).comp continuous_subtype_val).div
      ((continuous_apply _).comp continuous_subtype_val) fun x => x.2) (hc.subtype_mk _))

open MvPolynomial in
/-- The lines through the points `(1, t)` form a constructible set. -/
theorem isConstructible_realLine : IsConstructible (subspaceCoord '' range realLine) := by
  let p (i : Fin 2 × Fin 2 × Bool) : MvPolynomial (Fin 2 × Fin 2 × Bool) ℝ :=
    X i * (X (0, 0, false) ^ 2 + X (0, 1, false) ^ 2) - if i.2.2 then 0 else
      ![X (0, 0, false), X (0, 1, false)] i.1 * ![X (0, 0, false), X (0, 1, false)] i.2.1
  have hp (i : Fin 2 × Fin 2 × Bool) (x : Fin 2 × Fin 2 × Bool → ℝ) : eval x (p i) =
      x i * (x (0, 0, false) ^ 2 + x (0, 1, false) ^ 2) - if i.2.2 then 0 else
        ![x (0, 0, false), x (0, 1, false)] i.1 * ![x (0, 0, false), x (0, 1, false)] i.2.1 := by
    obtain ⟨i, j, b⟩ := i
    fin_cases i <;> fin_cases j <;> cases b <;> simp [p]
  have h : subspaceCoord '' range realLine =
      (⋂ i ∈ Finset.univ, {x | eval x (p i) = 0}) \
        {x : Fin 2 × Fin 2 × Bool → ℝ | eval x (X (0, 0, false)) = 0} := by
    ext x
    simp only [mem_image, mem_range, exists_exists_eq_and, Finset.mem_univ, iInter_true, mem_sdiff,
      mem_iInter, mem_ofPred_eq, hp, eval_X]
    constructor
    · rintro ⟨t, rfl⟩
      rw [subspaceCoord_realLine]
      have ht : 1 + t ^ 2 ≠ 0 := by positivity
      refine ⟨fun ⟨i, j, b⟩ => ?_, by simpa using ht⟩
      fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring
    · rintro ⟨h, h0⟩
      refine ⟨x (0, 1, false) / x (0, 0, false), ?_⟩
      rw [subspaceCoord_realLine]
      have hs : x (0, 0, false) ^ 2 + x (0, 1, false) ^ 2 ≠ 0 := by positivity
      funext ⟨i, j, b⟩
      have hi := h (i, j, b)
      rw [sub_eq_zero, ← eq_div_iff hs] at hi
      rw [hi]
      fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp
  rw [h]
  exact (IsAlgebraic.iInter_finset _ fun i _ => ⟨p i, rfl⟩).isConstructible.diff
    (IsAlgebraic.isConstructible ⟨_, rfl⟩)

open MvPolynomial in
/-- The Euler characteristic with compact supports of this set is that of the real line. -/
theorem subspaceChi_realLine : subspaceChi (range realLine) = -1 := by
  have h0 (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
  have he (t : ℝ) : subspaceCoord (realLine t) (0, 1, false) /
      subspaceCoord (realLine t) (0, 0, false) = t := by
    have := h0 t
    rw [subspaceCoord_realLine]
    simp
    field_simp
  have h1 (t : ℝ) : subspaceCoord (realLine t) (0, 0, false) ≠ 0 := by
    rw [subspaceCoord_realLine]
    simpa using h0 t
  rw [chi_subspaceCoord_eq_of_bijOn (σ := Unit) (Y := univ)
    (fun W _ => subspaceCoord W (0, 1, false) / subspaceCoord W (0, 0, false))
    isConstructible_realLine isConstructible_univ]
  · rw [chi_univ]
    simp
  · refine ⟨fun _ _ => mem_univ _, ?_, fun y _ => ⟨_, ⟨y (), rfl⟩, funext fun _ => he _⟩⟩
    rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ h
    have := congrFun h ()
    simp only [he] at this
    rw [this]
  · refine ⟨fun x _ => x (0, 1, false) / x (0, 0, false), isRegularOn_of_rational
      (fun _ => X (0, 1, false)) (X (0, 0, false)) ?_ ?_, fun _ _ => rfl⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [eval_X]
      exact h1 t
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ _
      rw [eval_X, eval_X, div_mul_cancel₀ _ (h1 t)]
  · refine ⟨fun y i => if i.2.2 then 0 else ![1, y ()] i.1 * ![1, y ()] i.2.1 / (1 + y () ^ 2),
      isRegularOn_of_rational (fun i => if i.2.2 then 0 else ![1, X ()] i.1 * ![1, X ()] i.2.1)
        (1 + X () ^ 2) ?_ ?_, ?_⟩
    · intro y _
      simpa using h0 (y ())
    · rintro y _ ⟨i, j, b⟩
      have := h0 (y ())
      fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp
    · rintro _ ⟨t, rfl⟩
      simp only [he]
      exact (subspaceCoord_realLine t).symm

/-- **The sums differ** for the function `1` on the set of the lines through the points `(1, t)`,
where the sum of the proofs is `-1`. -/
theorem subspaceSum_realLine : subspaceSum (range realLine) (fun _ => (1 : ℤ)) = -1 := by
  rw [subspaceSum_eq_sum (fun _ : Fin 1 => range realLine) (fun _ => 1)
    (fun _ => isConstructible_realLine) (fun k k' h => (h (Subsingleton.elim k k')).elim)
    (iUnion_const _).symm fun _ _ _ => rfl]
  simp [subspaceChi_realLine]

/-- The weighted Euler characteristic of the function `1` on the same set is `1`. -/
theorem weightedEulerChar_realLine :
    Published2.WeightedEulerChar.weightedEulerChar ((fun _ => (1 : ℤ)) ∘ realLine) = 1 := by
  rw [Published2.WeightedEulerChar.weightedEulerChar, finsum_eq_single _ 1]
  · have : ContractibleSpace ↥(((fun _ => (1 : ℤ)) ∘ realLine) ⁻¹' {1}) := by
      rw [show ((fun _ => (1 : ℤ)) ∘ realLine) ⁻¹' {1} = univ from eq_univ_of_forall fun _ => rfl]
      exact (Homeomorph.Set.univ ℝ).contractibleSpace
    rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace, one_smul]
  · intro a ha
    have : IsEmpty ↥(((fun _ => (1 : ℤ)) ∘ realLine) ⁻¹' {a}) := ⟨fun x => ha x.2.symm⟩
    rw [eulerCharacteristic_of_isEmpty, zero_smul]

end Published2.Links.WeightedEulerChar
