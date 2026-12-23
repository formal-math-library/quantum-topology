/-
Infinite-volume flows of dominated paths of interactions.
-/
import Canon.Lemmas.LatticeDynamics.InfiniteVolume
import Canon.Lemmas.LatticeDynamics.LiebRobinson
import Canon.Lemmas.LatticeDynamics.Propagator
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Infinite-volume flows of dominated paths of interactions

For a net of local algebras with dense union and a path of interactions whose terms through two
sites are bounded by a summable weight closed under convolution, the conjugations by the
finite-volume propagators converge along all finite volumes, in whatever way they grow.  Dropping a
norm-summable family of terms changes the limit by conjugation with one unitary, the limit of the
propagators in the interaction picture.

* `LatticeDynamics.IsDominatedPath`: the paths of interactions.
* `LatticeDynamics.exists_norm_commutator_conj_le`: the locality of the flows.
* `LatticeDynamics.exists_forall_norm_conj_sub_le`: the Cauchy property, uniform in the element.
* `LatticeDynamics.exists_volumeFlow`: the limit automorphisms.
* `LatticeDynamics.exists_unitary_tendsto`: limits of solutions in the interaction picture.
* `LatticeDynamics.exists_interactionPicture`: dropping a summable family of terms.
-/

open Set Filter Finset
open scoped Topology NNReal

namespace LatticeDynamics

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A]

/-- A weight on pairs of sites that is summable in the second one and closed under convolution. -/
structure IsSummableWeight (F : V → V → ℝ) : Prop where
  /-- The weight is nonnegative. -/
  nonneg : ∀ x y, 0 ≤ F x y
  /-- The weight is closed under convolution. -/
  convolution : ∃ C > 0, ∀ (x y : V) (W : Finset V), ∑ z ∈ W, F x z * F z y ≤ C * F x y
  /-- The weight is summable. -/
  summable : ∀ x, Summable (F x)

/-- A continuous path of self-adjoint terms, the term of a set in its local algebra, bounded by
numbers whose sums over the sets through two sites are dominated by the weight. -/
structure IsDominatedPath (P : Finset V → StarSubalgebra ℂ A) (F : V → V → ℝ)
    (b : Finset V → ℝ) (Φ : Finset V → ℝ → A) : Prop where
  /-- The terms are local. -/
  mem : ∀ X t, Φ X t ∈ P X
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ X t, IsSelfAdjoint (Φ X t)
  /-- The terms are continuous. -/
  continuous : ∀ X, Continuous (Φ X)
  /-- The terms are bounded. -/
  norm_le : ∀ X t, ‖Φ X t‖ ≤ b X
  /-- The bounds of the sets through two sites are dominated by the weight. -/
  pair : ∃ K, 0 ≤ K ∧ ∀ (x y : V) (S : Finset (Finset V)), (∀ X ∈ S, x ∈ X ∧ y ∈ X) →
    ∑ X ∈ S, b X ≤ K * F x y

/-- `U` is the propagator of the terms inside the volume `Λ`, that is of `U' = i H U`. -/
structure IsVolumePropagator (Φ : Finset V → ℝ → A) (Λ : Finset V) (U : ℝ → ℝ → A) : Prop where
  /-- It starts at the unit. -/
  self : ∀ s, U s s = 1
  /-- It consists of unitaries. -/
  mem_unitary : ∀ s t, U s t ∈ unitary A
  /-- It solves the equation. -/
  hasDerivAt : ∀ s t,
    HasDerivAt (U s) (generatorField (fun r => -∑ X ∈ Λ.powerset, Φ X r) t (U s t)) t
  /-- It is a cocycle. -/
  cocycle : ∀ r s t, U r t * U s r = U s t

variable {P : Finset V → StarSubalgebra ℂ A} {F : V → V → ℝ} {b : Finset V → ℝ}
  {Φ : Finset V → ℝ → A}

namespace IsDominatedPath

variable (hΦ : IsDominatedPath P F b Φ)
include hΦ

omit [DecidableEq V] in
/-- The bounds are nonnegative. -/
theorem bound_nonneg (X : Finset V) : 0 ≤ b X :=
  (norm_nonneg _).trans (hΦ.norm_le X 0)

omit [DecidableEq V] in
/-- Keeping some of the terms gives a dominated path. -/
theorem restrict (q : Finset V → Prop) [DecidablePred q] :
    IsDominatedPath P F b (fun X t => if q X then Φ X t else 0) where
  mem X t := by split_ifs <;> [exact hΦ.mem X t; exact zero_mem _]
  isSelfAdjoint X t := by split_ifs <;> [exact hΦ.isSelfAdjoint X t; exact IsSelfAdjoint.zero A]
  continuous X := by split_ifs <;> [exact hΦ.continuous X; exact continuous_const]
  norm_le X t := by
    split_ifs
    · exact hΦ.norm_le X t
    · rw [norm_zero]
      exact hΦ.bound_nonneg X
  pair := hΦ.pair

omit [DecidableEq V] in
/-- The generator of a volume is continuous. -/
theorem continuous_generator (Λ : Finset V) :
    Continuous fun r => -∑ X ∈ Λ.powerset, Φ X r :=
  (continuous_finsetSum _ fun X _ => hΦ.continuous X).neg

omit [DecidableEq V] in
/-- The generator of a volume is self-adjoint. -/
theorem isSelfAdjoint_generator (Λ : Finset V) (r : ℝ) :
    IsSelfAdjoint (-∑ X ∈ Λ.powerset, Φ X r) := by
  simp [isSelfAdjoint_iff, star_sum, (hΦ.isSelfAdjoint _ r).star_eq]

omit [DecidableEq V] in
/-- The generator of a volume is bounded. -/
theorem norm_generator_le (Λ : Finset V) :
    ∃ C : ℝ≥0, ∀ r, ‖-∑ X ∈ Λ.powerset, Φ X r‖ ≤ C :=
  ⟨⟨_, sum_nonneg fun X (_ : X ∈ Λ.powerset) => hΦ.bound_nonneg X⟩, fun r => by
    rw [norm_neg]
    exact norm_sum_le_of_le _ fun X _ => hΦ.norm_le X r⟩

omit [DecidableEq V] in
/-- Every volume has a propagator. -/
theorem exists_isVolumePropagator (Λ : Finset V) : ∃ U, IsVolumePropagator Φ Λ U := by
  obtain ⟨C, hC⟩ := hΦ.norm_generator_le Λ
  obtain ⟨U, h1, h2, h3, h4, -⟩ := exists_propagator (hΦ.continuous_generator Λ)
    (hΦ.isSelfAdjoint_generator Λ) hC
  exact ⟨U, h1, h2, h3, h4⟩

omit [DecidableEq V] in
/-- A solution of the equation of a volume through the unit on `[0, 1]` is its propagator. -/
theorem eqOn_propagator {Λ : Finset V} {U : ℝ → ℝ → A} (hU : IsVolumePropagator Φ Λ U)
    {V' : ℝ → A}
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V'
      (generatorField (fun r => -∑ X ∈ Λ.powerset, Φ X r) t (V' t)) (Set.Icc 0 1) t)
    (h0 : V' 0 = 1) : Set.EqOn V' (U 0) (Set.Icc 0 1) := by
  obtain ⟨C, hC⟩ := hΦ.norm_generator_le Λ
  exact propagator_unique hC hV (fun t _ => (hU.hasDerivAt 0 t).hasDerivWithinAt)
    (by rw [h0, hU.self])

/-- The terms of an empty or distant set are negligible: the sum over all sets of the bound times
its interaction with a fixed finite set converges. -/
theorem summable_meeting (hF : IsSummableWeight F) (X₀ : Finset V) :
    Summable fun X => b X *
      ((if (X ∩ X₀).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X₀, ∑ y ∈ X, F x y) := by
  obtain ⟨K, hK0, hK⟩ := hΦ.pair
  obtain ⟨C, hC, hconv⟩ := hF.convolution
  have hb := hΦ.bound_nonneg
  have hdiag : ∀ y, F y y ≤ C := fun y => by
    have h := hconv y y {y}
    rw [sum_singleton] at h
    rcases (hF.nonneg y y).eq_or_lt with h0 | h0
    · rw [← h0]
      exact hC.le
    · exact le_of_mul_le_mul_right h h0
  have hone : ∀ (S : Finset (Finset V)) (y : V), ∑ X ∈ S, (if y ∈ X then b X else 0) ≤ K * C :=
    fun S y => by
      rw [← sum_filter]
      refine (hK y y _ fun X hX => ?_).trans (mul_le_mul_of_nonneg_left (hdiag y) hK0)
      exact ⟨(Finset.mem_filter.1 hX).2, (Finset.mem_filter.1 hX).2⟩
  have hnn : ∀ X, 0 ≤ b X *
      ((if (X ∩ X₀).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X₀, ∑ y ∈ X, F x y) := fun X =>
    mul_nonneg (hb X) (add_nonneg (by split_ifs <;> norm_num)
      (sum_nonneg fun x _ => sum_nonneg fun y _ => hF.nonneg x y))
  refine summable_of_sum_le hnn (c := ∑ x ∈ X₀, (K * C + (∑' y, F x y) * (K * C))) fun S => ?_
  calc ∑ X ∈ S, b X * ((if (X ∩ X₀).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X₀, ∑ y ∈ X, F x y)
      ≤ ∑ X ∈ S, ∑ x ∈ X₀, ((if x ∈ X then b X else 0) +
          ∑ y ∈ S.biUnion id, F x y * if y ∈ X then b X else 0) := by
        refine sum_le_sum fun X hX => ?_
        rw [mul_add, sum_add_distrib]
        refine add_le_add ?_ ?_
        · split_ifs with h
          · obtain ⟨x, hx⟩ := h
            rw [Finset.mem_inter] at hx
            rw [mul_one]
            refine le_trans (le_of_eq ?_) (single_le_sum (f := fun x => if x ∈ X then b X else 0)
              (fun x _ => by split_ifs <;> [exact hb X; exact le_rfl]) hx.2)
            rw [if_pos hx.1]
          · rw [mul_zero]
            exact sum_nonneg fun x _ => by split_ifs <;> [exact hb X; exact le_rfl]
        · rw [mul_sum]
          refine (sum_congr rfl fun x _ => ?_).le
          simp only [mul_ite, mul_zero]
          have hsub : X ⊆ S.biUnion id := Finset.subset_biUnion_of_mem id hX
          rw [mul_sum, ← sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
          exact sum_congr rfl fun y _ => mul_comm _ _
    _ = ∑ x ∈ X₀, ((∑ X ∈ S, if x ∈ X then b X else 0) +
          ∑ y ∈ S.biUnion id, F x y * ∑ X ∈ S, if y ∈ X then b X else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_add_distrib, sum_comm (s := S) (t := S.biUnion id)]
        simp_rw [mul_sum]
    _ ≤ ∑ x ∈ X₀, (K * C + (∑' y, F x y) * (K * C)) := by
        refine sum_le_sum fun x _ => add_le_add (hone S x) ?_
        refine (sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hone S y) (hF.nonneg x y)).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((hF.summable x).sum_le_tsum _ fun y _ => hF.nonneg x y)
          (mul_nonneg hK0 hC.le)

end IsDominatedPath

namespace IsVolumePropagator

variable {Λ : Finset V} {U : ℝ → ℝ → A} (hU : IsVolumePropagator Φ Λ U)
include hU

omit [DecidableEq V] in
/-- The inverse of the propagator from `s` to `t` goes from `t` to `s`. -/
theorem star_eq (s t : ℝ) : star (U s t) = U t s := by
  have h := hU.cocycle t s s
  rw [hU.self] at h
  rw [← one_mul (star (U s t)), ← h, mul_assoc,
    Unitary.mul_star_self_of_mem (hU.mem_unitary s t), mul_one]

omit [DecidableEq V] in
/-- The propagator is continuous. -/
protected theorem continuous (s : ℝ) : Continuous (U s) :=
  continuous_iff_continuousAt.2 fun t => (hU.hasDerivAt s t).continuousAt

omit [DecidableEq V] in
/-- In the interaction picture of some of the terms the remaining ones generate. -/
theorem hasDerivAt_interactionPicture (hΦ : IsDominatedPath P F b Φ) (q : Finset V → Prop)
    [DecidablePred q] {U' : ℝ → ℝ → A}
    (hU' : IsVolumePropagator (fun X t => if q X then Φ X t else 0) Λ U') (t : ℝ) :
    HasDerivAt (fun r => star (U' 0 r) * U 0 r) (Complex.I • (star (U' 0 t) *
      (∑ X ∈ Λ.powerset, if q X then 0 else Φ X t) * U' 0 t * (star (U' 0 t) * U 0 t))) t := by
  refine ((hU'.hasDerivAt 0 t).star.mul (hU.hasDerivAt 0 t)).congr_deriv ?_
  rw [star_generatorField ((hΦ.restrict q).isSelfAdjoint_generator Λ)]
  have hsplit : ∑ X ∈ Λ.powerset, Φ X t = (∑ X ∈ Λ.powerset, if q X then Φ X t else 0) +
      ∑ X ∈ Λ.powerset, (if q X then 0 else Φ X t) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun X _ => by by_cases h : q X <;> simp [h]
  have huu : U' 0 t * star (U' 0 t) = 1 := Unitary.mul_star_self_of_mem (hU'.mem_unitary 0 t)
  simp only [generatorField, hsplit, mul_assoc, ← mul_assoc (U' 0 t) (star (U' 0 t)), huu, one_mul,
    mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_neg, smul_add, neg_neg]
  abel

end IsVolumePropagator

omit [DecidableEq V] in
/-- An endomorphism fixing the terms fixes their propagators. -/
theorem IsDominatedPath.map_propagator (hΦ : IsDominatedPath P F b Φ) {Λ : Finset V}
    {U : ℝ → ℝ → A} (hU : IsVolumePropagator Φ Λ U) (f : A →⋆ₐ[ℂ] A)
    (hf : ∀ X t, f (Φ X t) = Φ X t) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : f (U 0 t) = U 0 t :=
  hΦ.eqOn_propagator hU (fun s _ => (hasDerivAt_map_propagator f
    (by rw [map_neg, map_sum]; simp [hf]) (hU.hasDerivAt 0 s)).hasDerivWithinAt)
    (by rw [hU.self, map_one]) ht

omit [DecidableEq V] in
/-- An automorphism fixing the terms commutes with their flow. -/
theorem IsDominatedPath.flow_map (hΦ : IsDominatedPath P F b Φ) {U : Finset V → ℝ → ℝ → A}
    (hU : ∀ Λ, IsVolumePropagator Φ Λ (U Λ)) {τ : A ≃⋆ₐ[ℂ] A}
    (hτ : ∀ a, Tendsto (fun Λ => star (U Λ 0 1) * a * U Λ 0 1) atTop (𝓝 (τ a)))
    (f : A ≃⋆ₐ[ℂ] A) (hf : ∀ X t, f (Φ X t) = Φ X t) (a : A) : τ (f a) = f (τ a) := by
  refine tendsto_nhds_unique (hτ (f a))
    (((((StarAlgEquiv.isometry f).continuous).tendsto _).comp (hτ a)).congr fun Λ => ?_)
  have h : f (U Λ 0 1) = U Λ 0 1 :=
    hΦ.map_propagator (hU Λ) (f : A →⋆ₐ[ℂ] A) hf (Set.right_mem_Icc.2 zero_le_one)
  simp [h, map_star]

/-- The difference of two finite sums is the sum over the sets in only one of them. -/
theorem norm_sum_powerset_sub_le {E : Type*} [SeminormedAddCommGroup E] (f : Finset V → E)
    (g : Finset V → ℝ) (hg : ∀ X, ‖f X‖ ≤ g X) (Λ Λ' : Finset V) :
    ‖∑ X ∈ Λ.powerset, f X - ∑ X ∈ Λ'.powerset, f X‖ ≤
      ∑ X ∈ (Λ.powerset \ Λ'.powerset) ∪ (Λ'.powerset \ Λ.powerset), g X := by
  rw [← Finset.sum_sdiff_sub_sum_sdiff, sum_union disjoint_sdiff_sdiff]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_sum_le_of_le _ fun X _ => hg X) (norm_sum_le_of_le _ fun X _ => hg X))

/-- Sets in only one of two volumes containing a union of sets are none of these sets. -/
theorem disjoint_symmDiff_powerset {𝒮 : Finset (Finset V)} {Λ Λ' : Finset V}
    (h : 𝒮.biUnion id ⊆ Λ) (h' : 𝒮.biUnion id ⊆ Λ') :
    Disjoint ((Λ.powerset \ Λ'.powerset) ∪ (Λ'.powerset \ Λ.powerset)) 𝒮 := by
  refine Finset.disjoint_left.2 fun X hX hX' => ?_
  have h1 := Finset.subset_biUnion_of_mem id hX'
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_powerset, id] at hX h1
  rcases hX with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact h2 (h1.trans h')
  · exact h2 (h1.trans h)

/-- The commutator of a local element with an evolved one is bounded by their norms and the weight
between their sets, uniformly in the volume and in the two times in `[0, 1]`. -/
theorem exists_norm_commutator_conj_le (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hΦ : IsDominatedPath P F b Φ) : ∃ M > 0, ∀ Λ U, IsVolumePropagator Φ Λ U → ∀ X₀, ∀ a ∈ P X₀,
      ∀ X, ∀ B ∈ P X, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖B * (star (U r t) * a * U r t) - star (U r t) * a * U r t * B‖ ≤ 2 * ‖a‖ * M *
          (‖B‖ * ((if (X ∩ X₀).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X₀, ∑ y ∈ X, F x y)) := by
  classical
  obtain ⟨K, hK0, hK⟩ := hΦ.pair
  obtain ⟨C, hC, hconv⟩ := hF.convolution
  set M : ℝ := 1 + (Real.exp (2 * K * C) - 1) / C with hM
  have hE0 : 0 ≤ (Real.exp (2 * K * C) - 1) / C :=
    div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hC.le
  refine ⟨M, add_pos_of_pos_of_nonneg one_pos hE0, fun Λ U hU X₀ a ha X B hB r hr t ht => ?_⟩
  have hFnn : 0 ≤ ∑ x ∈ X₀, ∑ y ∈ X, F x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => hF.nonneg x y
  by_cases hX : (X ∩ X₀).Nonempty
  · refine (norm_commutator_le _ _).trans ?_
    rw [if_pos hX]
    calc 2 * ‖B‖ * ‖star (U r t) * a * U r t‖ ≤ 2 * ‖B‖ * ‖a‖ := by
          gcongr
          exact norm_star_mul_mul_le (hU.mem_unitary r t) a
      _ = 2 * ‖a‖ * 1 * (‖B‖ * 1) := by ring
      _ ≤ 2 * ‖a‖ * M * (‖B‖ * (1 + ∑ x ∈ X₀, ∑ y ∈ X, F x y)) := by
        gcongr
        · exact le_add_of_nonneg_right hE0
        · exact le_add_of_nonneg_right hFnn
  · have hd : Disjoint X₀ X := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
      exact Finset.not_nonempty_iff_eq_empty.1 hX
    have h := norm_commutator_evolution_le hP.commute (ι := ↥Λ.powerset) (S := fun i => i.1)
      (Φ := fun i q => -Φ i.1 q) (fun i q => neg_mem (hΦ.mem _ q))
      (fun i q => (hΦ.isSelfAdjoint _ q).neg) (fun i => (hΦ.continuous _).neg)
      (b := fun i => b i.1) (fun i q => by simpa using hΦ.norm_le i.1 q) (hU.self r)
      (hU.mem_unitary r) (fun q => by
        convert hU.hasDerivAt r q using 2
        funext z
        rw [Finset.sum_neg_distrib, Finset.sum_coe_sort Λ.powerset fun X => Φ X z])
      hF.nonneg hC hconv hK0 (fun x y => by
        refine le_trans (le_of_eq ?_) (hK x y (Λ.powerset.filter fun X => x ∈ X ∧ y ∈ X)
          fun X hX => (Finset.mem_filter.1 hX).2)
        rw [Finset.sum_filter, Finset.sum_filter]
        exact Finset.sum_coe_sort Λ.powerset fun X => if x ∈ X ∧ y ∈ X then b X else 0)
      hd ha hB t
    rw [norm_sub_rev]
    refine h.trans ?_
    rw [if_neg hX, zero_add]
    have htr : |t - r| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [ht.2, hr.1], by
      linarith [ht.1, hr.2]⟩
    have hexp : (Real.exp (2 * K * C * |t - r|) - 1) / C ≤ M :=
      le_trans ((div_le_div_iff_of_pos_right hC).2 (sub_le_sub_right (Real.exp_le_exp.2
        (mul_le_of_le_one_right (by positivity) htr)) 1)) (le_add_of_nonneg_left zero_le_one)
    calc 2 * ‖a‖ * ‖B‖ *
          ((Real.exp (2 * K * C * |t - r|) - 1) / C * ∑ x ∈ X₀, ∑ y ∈ X, F x y)
        ≤ 2 * ‖a‖ * ‖B‖ * (M * ∑ x ∈ X₀, ∑ y ∈ X, F x y) := by gcongr
      _ = _ := by ring

/-- **The finite-volume flows of a local element are Cauchy**, uniformly in the element and in
the two times in `[0, 1]`. -/
theorem exists_forall_norm_conj_sub_le (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hΦ : IsDominatedPath P F b Φ) (X₀ : Finset V) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ₀ : Finset V, ∀ Λ Λ', Λ₀ ⊆ Λ → Λ₀ ⊆ Λ' → ∀ U U', IsVolumePropagator Φ Λ U →
      IsVolumePropagator Φ Λ' U' → ∀ a ∈ P X₀, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖star (U s t) * a * U s t - star (U' s t) * a * U' s t‖ ≤ ε * ‖a‖ := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_norm_commutator_conj_le hP hF hΦ
  set c : Finset V → ℝ := fun X =>
    b X * ((if (X ∩ X₀).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X₀, ∑ y ∈ X, F x y) with hc
  obtain ⟨𝒮, h𝒮⟩ := summable_iff_vanishing_norm.1 (hΦ.summable_meeting hF X₀) (ε / (2 * M))
    (by positivity)
  refine ⟨𝒮.biUnion id, fun Λ Λ' hΛ hΛ' U U' hU hU' a ha s hs t ht => ?_⟩
  set T := (Λ.powerset \ Λ'.powerset) ∪ (Λ'.powerset \ Λ.powerset)
  have hT : ∑ X ∈ T, c X ≤ ε / (2 * M) :=
    (le_abs_self _).trans (h𝒮 T (disjoint_symmDiff_powerset hΛ hΛ')).le
  refine (norm_conj_sub_le (hΦ.continuous_generator Λ) (hΦ.continuous_generator Λ')
    (hΦ.isSelfAdjoint_generator Λ) (hΦ.isSelfAdjoint_generator Λ') hU.self hU.mem_unitary
    hU.hasDerivAt hU'.self hU'.mem_unitary hU'.hasDerivAt hU'.cocycle a s t (fun _ => ε * ‖a‖)
    continuous_const fun r hr => ?_).trans ?_
  · set Y := star (U' r t) * a * U' r t with hY
    have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc hs ht hr
    have hterm : ∀ X, ‖Φ X r * Y - Y * Φ X r‖ ≤ 2 * ‖a‖ * M * c X := fun X => by
      refine (hM Λ' U' hU' X₀ a ha X _ (hΦ.mem X r) r hr' t ht).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hΦ.norm_le X r) ?_)
        (by positivity)
      exact add_nonneg (by split_ifs <;> norm_num)
        (sum_nonneg fun x _ => sum_nonneg fun y _ => hF.nonneg x y)
    calc ‖((-∑ X ∈ Λ.powerset, Φ X r) - (-∑ X ∈ Λ'.powerset, Φ X r)) * Y -
          Y * ((-∑ X ∈ Λ.powerset, Φ X r) - (-∑ X ∈ Λ'.powerset, Φ X r))‖
        = ‖∑ X ∈ Λ'.powerset, (Φ X r * Y - Y * Φ X r) -
            ∑ X ∈ Λ.powerset, (Φ X r * Y - Y * Φ X r)‖ := by
          congr 1
          simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, sub_mul, mul_sub, neg_mul, mul_neg]
          abel
      _ ≤ ∑ X ∈ T, 2 * ‖a‖ * M * c X :=
          (norm_sub_rev _ _).trans_le (norm_sum_powerset_sub_le _ _ hterm Λ Λ')
      _ ≤ ε * ‖a‖ := by
          rw [← mul_sum]
          refine (mul_le_mul_of_nonneg_left hT (by positivity)).trans (le_of_eq ?_)
          field_simp
  · rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul,
      abs_of_nonneg (mul_nonneg hε.le (norm_nonneg a))]
    exact mul_le_of_le_one_left (by positivity)
      (abs_sub_le_iff.2 ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩)

/-- The finite-volume flows of every element are Cauchy, uniformly in the two times. -/
theorem exists_forall_norm_conj_sub_lt (hP : IsLocalNet P)
    (hD : Dense (⋃ X, (P X : Set A))) (hF : IsSummableWeight F) (hΦ : IsDominatedPath P F b Φ)
    (a : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ₀ : Finset V, ∀ Λ Λ', Λ₀ ⊆ Λ → Λ₀ ⊆ Λ' → ∀ U U', IsVolumePropagator Φ Λ U →
      IsVolumePropagator Φ Λ' U' → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖star (U s t) * a * U s t - star (U' s t) * a * U' s t‖ < ε := by
  obtain ⟨a', ha', hd⟩ := Metric.mem_closure_iff.1 (hD a) (ε / 4) (by positivity)
  obtain ⟨X₀, ha'⟩ := Set.mem_iUnion.1 ha'
  rw [dist_eq_norm] at hd
  obtain ⟨Λ₀, h⟩ := exists_forall_norm_conj_sub_le hP hF hΦ X₀
    (ε := ε / 4 / (‖a'‖ + 1)) (by positivity)
  refine ⟨Λ₀, fun Λ Λ' hΛ hΛ' U U' hU hU' s hs t ht => ?_⟩
  have h1 := h Λ Λ' hΛ hΛ' U U' hU hU' a' ha' s hs t ht
  have h2 : ε / 4 / (‖a'‖ + 1) * ‖a'‖ ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg a']
  calc ‖star (U s t) * a * U s t - star (U' s t) * a * U' s t‖
      = ‖star (U s t) * (a - a') * U s t + (star (U s t) * a' * U s t -
          star (U' s t) * a' * U' s t) - star (U' s t) * (a - a') * U' s t‖ := by
        simp only [mul_sub, sub_mul]
        congr 1
        abel
    _ ≤ ‖a - a'‖ + ε / 4 + ‖a - a'‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          (norm_star_mul_mul_le (hU.mem_unitary s t) _) (h1.trans h2)))
          (norm_star_mul_mul_le (hU'.mem_unitary s t) _))
    _ < ε := by linarith

/-- **The infinite-volume flow.** -/
theorem exists_volumeFlow [Countable V] (hP : IsLocalNet P)
    (hD : Dense (⋃ X, (P X : Set A))) (hF : IsSummableWeight F) (hΦ : IsDominatedPath P F b Φ)
    {U : Finset V → ℝ → ℝ → A} (hU : ∀ Λ, IsVolumePropagator Φ Λ (U Λ)) :
    ∃ α : ℝ → ℝ → (A ≃⋆ₐ[ℂ] A), (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a,
        Tendsto (fun Λ => star (U Λ s t) * a * U Λ s t) atTop (𝓝 (α s t a))) ∧
      ∀ a, α 0 1 (α 1 0 a) = a := by
  classical
  obtain ⟨L, hL⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset V))
  have hevent : ∀ a, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        dist (star (U (L m) p.1 p.2) * a * U (L m) p.1 p.2)
          (star (U (L n) p.1 p.2) * a * U (L n) p.1 p.2) < ε := by
    intro a ε hε
    obtain ⟨Λ₀, h⟩ := exists_forall_norm_conj_sub_lt hP hD hF hΦ a hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually (eventually_ge_atTop Λ₀))
    refine ⟨N, fun m hm n hn p hp => ?_⟩
    rw [dist_eq_norm]
    exact h _ _ (hN m hm) (hN n hn) _ _ (hU _) (hU _) _ hp.1 _ hp.2
  obtain ⟨α, hα, hid, hcocycle, -⟩ := exists_limit_automorphisms (S := Set.Icc (0 : ℝ) 1)
    (U := fun n => U (L n)) (fun n s _ t _ => (hU _).mem_unitary s t) (fun n s _ => (hU _).self s)
    (fun n r _ s _ t _ => (hU _).cocycle r s t)
    (fun n => by
      have hc : Continuous fun p : ℝ × ℝ => U (L n) 0 p.2 * star (U (L n) 0 p.1) := by
        have h0 : Continuous (U (L n) 0) :=
          continuous_iff_continuousAt.2 fun t => ((hU _).hasDerivAt 0 t).continuousAt
        exact (h0.comp continuous_snd).mul (h0.comp continuous_fst).star
      refine hc.continuousOn.congr fun p _ => ?_
      change U (L n) p.1 p.2 = U (L n) 0 p.2 * star (U (L n) 0 p.1)
      conv_rhs => rw [← (hU (L n)).cocycle p.1 0 p.2]
      rw [mul_assoc, Unitary.mul_star_self_of_mem ((hU _).mem_unitary 0 p.1), mul_one])
    hD fun a _ => Metric.uniformCauchySeqOn_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hevent a ε hε
      exact ⟨N, hN⟩
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  refine ⟨α, fun s hs t ht a => ?_, fun a => ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨Λ₀, h⟩ := exists_forall_norm_conj_sub_lt hP hD hF hΦ a (half_pos hε)
    obtain ⟨n, hn1, hn2⟩ := ((hL.eventually (eventually_ge_atTop Λ₀)).and
      (Metric.tendsto_nhds.1 ((hα a).tendsto_at (x := (s, t)) ⟨hs, ht⟩) _ (half_pos hε))).exists
    filter_upwards [eventually_ge_atTop Λ₀] with Λ hΛ
    calc dist (star (U Λ s t) * a * U Λ s t) (α s t a)
        ≤ dist (star (U Λ s t) * a * U Λ s t) (star (U (L n) s t) * a * U (L n) s t) +
          dist (star (U (L n) s t) * a * U (L n) s t) (α s t a) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by
          rw [dist_eq_norm]
          exact h _ _ hΛ hn1 _ _ (hU _) (hU _) _ hs _ ht) hn2
      _ = ε := add_halves ε
  · rw [← hcocycle 1 h11 0 h01 0 h01 a, hid 0 h01]

/-- Solutions of `W' = i G W` through the unit whose generators are Cauchy in integral converge to a
unitary. -/
theorem exists_unitary_tendsto {W G : Finset V → ℝ → A}
    (hWu : ∀ Λ t, W Λ t ∈ unitary A) (hW0 : ∀ Λ, W Λ 0 = 1)
    (hW : ∀ Λ t, HasDerivAt (W Λ) (Complex.I • (G Λ t * W Λ t)) t)
    (hGsa : ∀ Λ t, IsSelfAdjoint (G Λ t)) (hGc : ∀ Λ, Continuous (G Λ))
    (hG : ∀ ε > 0, ∃ Λ₀ : Finset V, ∀ Λ Λ', Λ₀ ⊆ Λ → Λ₀ ⊆ Λ' →
      ∫ t in (0 : ℝ)..1, ‖G Λ t - G Λ' t‖ ≤ ε) :
    ∃ w ∈ unitary A, Tendsto (fun Λ => W Λ 1) atTop (𝓝 w) := by
  have hdist : ∀ Λ Λ', ‖W Λ 1 - W Λ' 1‖ ≤ ∫ t in (0 : ℝ)..1, ‖G Λ t - G Λ' t‖ := fun Λ Λ' => by
    have hd : ∀ t, HasDerivAt (fun r => star (W Λ' r) * W Λ r)
        (Complex.I • (star (W Λ' t) * (G Λ t - G Λ' t) * W Λ t)) t := fun t => by
      refine ((hW Λ' t).star.mul (hW Λ t)).congr_deriv ?_
      simp only [star_smul, star_mul, (hGsa _ _).star_eq, RCLike.star_def, Complex.conj_I,
        neg_smul, neg_mul, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub, mul_assoc]
      abel
    have hc : ∀ L, Continuous (W L) := fun L =>
      continuous_iff_continuousAt.2 fun t => (hW L t).continuousAt
    have hint : Continuous fun t => ‖G Λ t - G Λ' t‖ := ((hGc Λ).sub (hGc Λ')).norm
    have h1 : ‖star (W Λ' 1) * W Λ 1 - 1‖ ≤ ∫ t in (0 : ℝ)..1, ‖G Λ t - G Λ' t‖ := by
      have h0 : star (W Λ' 0) * W Λ 0 = 1 := by simp [hW0]
      rw [← h0, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (((((hc Λ').star.mul ((hGc Λ).sub (hGc Λ'))).mul (hc Λ)).const_smul
          Complex.I).intervalIntegrable 0 1)]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (.of_forall fun t _ => ?_) (hint.intervalIntegrable 0 1)
      rw [norm_smul, Complex.norm_I, one_mul]
      calc ‖star (W Λ' t) * (G Λ t - G Λ' t) * W Λ t‖
          ≤ ‖star (W Λ' t)‖ * ‖G Λ t - G Λ' t‖ * ‖W Λ t‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖G Λ t - G Λ' t‖ * 1 := by
            gcongr
            · rw [norm_star]
              exact norm_le_one_of_mem_unitary (hWu _ _)
            · exact norm_le_one_of_mem_unitary (hWu _ _)
        _ = _ := by ring
    calc ‖W Λ 1 - W Λ' 1‖ = ‖W Λ' 1 * (star (W Λ' 1) * W Λ 1 - 1)‖ := by
          rw [mul_sub, mul_one, ← mul_assoc, Unitary.mul_star_self_of_mem (hWu Λ' 1), one_mul]
      _ ≤ 1 * ∫ t in (0 : ℝ)..1, ‖G Λ t - G Λ' t‖ := (norm_mul_le _ _).trans
          (mul_le_mul (norm_le_one_of_mem_unitary (hWu _ _)) h1 (norm_nonneg _) zero_le_one)
      _ = _ := one_mul _
  have hcauchy : CauchySeq fun Λ => W Λ 1 := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨Λ₀, h⟩ := hG (ε / 2) (half_pos hε)
    exact ⟨Λ₀, fun Λ hΛ Λ' hΛ' => by
      rw [dist_eq_norm]
      exact ((hdist Λ Λ').trans (h Λ Λ' hΛ hΛ')).trans_lt (half_lt_self hε)⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, Unitary.mem_iff.2 ⟨?_, ?_⟩, hw⟩
  · exact tendsto_nhds_unique (hw.star.mul hw) (tendsto_const_nhds.congr fun Λ =>
      (Unitary.star_mul_self_of_mem (hWu Λ 1)).symm)
  · exact tendsto_nhds_unique (hw.mul hw.star) (tendsto_const_nhds.congr fun Λ =>
      (Unitary.mul_star_self_of_mem (hWu Λ 1)).symm)

/-- **The interaction picture.** If the terms outside `q` are norm-summable, the propagators of
all terms differ from those of the kept ones by unitaries that converge as the volume grows. -/
theorem exists_interactionPicture (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hΦ : IsDominatedPath P F b Φ) (q : Finset V → Prop) [DecidablePred q]
    (hsum : Summable fun X => if q X then 0 else b X)
    {U U' : Finset V → ℝ → ℝ → A} (hU : ∀ Λ, IsVolumePropagator Φ Λ (U Λ))
    (hU' : ∀ Λ, IsVolumePropagator (fun X t => if q X then Φ X t else 0) Λ (U' Λ)) :
    ∃ W ∈ unitary A, Tendsto (fun Λ => star (U' Λ 0 1) * U Λ 0 1) atTop (𝓝 W) := by
  classical
  set Ψ : Finset V → ℝ → A := fun X t => if q X then Φ X t else 0 with hΨdef
  have hΨ : IsDominatedPath P F b Ψ := hΦ.restrict q
  set W : Finset V → ℝ → A := fun Λ t => star (U' Λ 0 t) * U Λ 0 t with hW
  set G : Finset V → ℝ → A := fun Λ t =>
    star (U' Λ 0 t) * (∑ X ∈ Λ.powerset, if q X then 0 else Φ X t) * U' Λ 0 t with hG
  have hWu : ∀ Λ t, W Λ t ∈ unitary A := fun Λ t =>
    mul_mem (Unitary.star_mem ((hU' Λ).mem_unitary 0 t)) ((hU Λ).mem_unitary 0 t)
  have hWd : ∀ Λ t, HasDerivAt (W Λ) (Complex.I • (G Λ t * W Λ t)) t := fun Λ t =>
    (hU Λ).hasDerivAt_interactionPicture hΦ q (hU' Λ) t
  have hkey : ∀ ε > 0, ∃ Λ₀ : Finset V, ∀ Λ Λ', Λ₀ ⊆ Λ → Λ₀ ⊆ Λ' →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖G Λ t - G Λ' t‖ ≤ ε := by
    intro ε hε
    obtain ⟨𝒮, h𝒮⟩ := summable_iff_vanishing_norm.1 hsum (ε / 4) (by positivity)
    set m : ℝ := ε / (4 * (∑ X ∈ 𝒮, b X + 1))
    have hm : 0 < m := by
      have : 0 ≤ ∑ X ∈ 𝒮, b X := sum_nonneg fun X _ => hΦ.bound_nonneg X
      positivity
    choose Λ₁ hΛ₁ using fun X => exists_forall_norm_conj_sub_le hP hF hΨ X hm
    refine ⟨𝒮.biUnion id ∪ 𝒮.biUnion Λ₁, fun Λ Λ' hΛ hΛ' t ht => ?_⟩
    have hsub : ∀ {L : Finset V}, 𝒮.biUnion id ∪ 𝒮.biUnion Λ₁ ⊆ L → 𝒮 ⊆ L.powerset :=
      fun hL X hX => Finset.mem_powerset.2
        ((Finset.subset_biUnion_of_mem id hX).trans (Finset.subset_union_left.trans hL))
    set f : Finset V → A := fun X => if q X then 0 else Φ X t
    have hf : ∀ X, ‖f X‖ ≤ if q X then 0 else b X := fun X => by
      simp only [f]
      split_ifs <;> simp [hΦ.norm_le]
    have hsplit : ∀ L : Finset V, 𝒮.biUnion id ∪ 𝒮.biUnion Λ₁ ⊆ L →
        ‖G L t - star (U' L 0 t) * (∑ X ∈ 𝒮, f X) * U' L 0 t‖ ≤ ε / 4 := fun L hL => by
      have h1 : ∑ X ∈ L.powerset, f X - ∑ X ∈ 𝒮, f X = ∑ X ∈ L.powerset \ 𝒮, f X :=
        (sub_eq_iff_eq_add.2 (Finset.sum_sdiff (hsub hL)).symm)
      rw [hG, ← sub_mul, ← mul_sub, h1]
      refine (norm_star_mul_mul_le ((hU' L).mem_unitary 0 t) _).trans ?_
      refine (norm_sum_le_of_le _ fun X _ => hf X).trans ?_
      exact (le_abs_self _).trans (h𝒮 _ Finset.sdiff_disjoint).le
    have hcore : ‖star (U' Λ 0 t) * (∑ X ∈ 𝒮, f X) * U' Λ 0 t -
        star (U' Λ' 0 t) * (∑ X ∈ 𝒮, f X) * U' Λ' 0 t‖ ≤ ε / 4 := by
      simp only [mul_sum, sum_mul, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ X ∈ 𝒮, ‖star (U' Λ 0 t) * f X * U' Λ 0 t - star (U' Λ' 0 t) * f X * U' Λ' 0 t‖
          ≤ ∑ X ∈ 𝒮, m * b X := sum_le_sum fun X hX => by
            have hmem : f X ∈ P X := by
              simp only [f]
              split_ifs
              · exact zero_mem _
              · exact hΦ.mem X t
            have hs : Λ₁ X ⊆ 𝒮.biUnion id ∪ 𝒮.biUnion Λ₁ :=
              (Finset.subset_biUnion_of_mem Λ₁ hX).trans Finset.subset_union_right
            refine (hΛ₁ X Λ Λ' (hs.trans hΛ) (hs.trans hΛ') _ _ (hU' Λ) (hU' Λ') _ hmem 0
              (Set.left_mem_Icc.2 zero_le_one) t ht).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ hm.le
            refine (hf X).trans ?_
            split_ifs
            · exact hΦ.bound_nonneg X
            · exact le_rfl
        _ ≤ ε / 4 := by
            have h0 : 0 ≤ ∑ X ∈ 𝒮, b X := sum_nonneg fun X _ => hΦ.bound_nonneg X
            rw [← mul_sum, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
    have h2 := hsplit Λ' hΛ'
    rw [norm_sub_rev] at h2
    calc ‖G Λ t - G Λ' t‖ = ‖(G Λ t - star (U' Λ 0 t) * (∑ X ∈ 𝒮, f X) * U' Λ 0 t) +
          (star (U' Λ 0 t) * (∑ X ∈ 𝒮, f X) * U' Λ 0 t -
            star (U' Λ' 0 t) * (∑ X ∈ 𝒮, f X) * U' Λ' 0 t) +
          (star (U' Λ' 0 t) * (∑ X ∈ 𝒮, f X) * U' Λ' 0 t - G Λ' t)‖ := by congr 1; abel
      _ ≤ ε / 4 + ε / 4 + ε / 4 :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (hsplit Λ hΛ) hcore)) h2)
      _ ≤ ε := by linarith
  have hGc : ∀ Λ, Continuous (G Λ) := fun Λ =>
    (((hU' Λ).continuous 0).star.mul (continuous_finsetSum _ fun X _ => by
      split_ifs <;> [exact continuous_const; exact hΦ.continuous X])).mul ((hU' Λ).continuous 0)
  refine exists_unitary_tendsto hWu (fun Λ => by simp [hW, (hU _).self, (hU' _).self]) hWd
    (fun Λ t => ?_) hGc fun ε hε => ?_
  · have hs : ∀ X, star (if q X then 0 else Φ X t) = if q X then 0 else Φ X t := fun X => by
      split_ifs
      · exact star_zero A
      · exact (hΦ.isSelfAdjoint X t).star_eq
    simp [isSelfAdjoint_iff, hG, star_sum, hs, mul_assoc]
  · obtain ⟨Λ₀, h⟩ := hkey ε hε
    exact ⟨Λ₀, fun Λ Λ' hΛ hΛ' => (intervalIntegral.integral_mono_on zero_le_one
      ((((hGc Λ).sub (hGc Λ')).norm).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) (h Λ Λ' hΛ hΛ')).trans (by simp)⟩

end LatticeDynamics
