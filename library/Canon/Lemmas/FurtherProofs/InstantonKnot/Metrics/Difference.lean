/-
The product rule for fields of linear maps between bundles over two Riemannian metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field

/-!
# The product rule for fields of linear maps

Let `Y` be a field of linear maps between the fibres of two metric bundles over one manifold, for
two Riemannian metrics.  If it carries smooth sections to smooth sections, then the covariant
derivative of `Y u` is that of `u`, carried over by `Y`, up to a term of order zero.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_deriv_field`: the term of order zero, which is
  measurable and bounded on compact sets.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

/-- A function is measurable if near each point it agrees with a measurable one. -/
private theorem stronglyMeasurable_of_forall_nhds {X V : Type*} [TopologicalSpace X]
    [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace V]
    [TopologicalSpace.PseudoMetrizableSpace V] [SecondCountableTopology V] {f : X → V}
    (h : ∀ x, ∃ g : X → V, StronglyMeasurable g ∧ g =ᶠ[𝓝 x] f) : StronglyMeasurable f := by
  choose g hg hgf using h
  choose U hU hUo hxU using fun x => eventually_nhds_iff.1 (hgf x)
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds_of_sigmaCompact fun x => (hUo x).mem_nhds (hxU x)
  borelize V
  refine (measurable_of_isOpen fun O hO => ?_).stronglyMeasurable
  have h1 : f ⁻¹' O = ⋃ x ∈ s, U x ∩ g x ⁻¹' O := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
    refine ⟨fun h => ?_, fun ⟨x, _, h1, h2⟩ => by rwa [hU x y h1] at h2⟩
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ y))
    exact ⟨x, hx, hy, by rwa [hU x y hy]⟩
  rw [h1]
  exact MeasurableSet.biUnion hs fun x _ =>
    (hUo x).measurableSet.inter ((hg x).measurable hO.measurableSet)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' W}

/-- The covariant derivative of a sum. -/
theorem deriv_finsetSum {ι : Type*} (s : Finset ι) {f : ι → M → V} {x : M}
    (hf : ∀ j ∈ s, F.IsDiffAt (f j) x) : F.IsDiffAt (fun y => ∑ j ∈ s, f j y) x ∧
      ∀ i, F.deriv i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, F.deriv i (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : F.IsDiffAt (fun _ => 0) x := isSmooth_zero.isDiffAt x
    refine ⟨by simpa using h1, fun i => ?_⟩
    have h2 := deriv_const_smul (i := i) h1 0
    simpa using h2
  | insert a s ha ih =>
    have h1 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h2 := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨h2.add h1.1, fun i => (deriv_add h2 h1.1).trans (congrArg _ (h1.2 i))⟩

variable [FiniteDimensional ℝ E] [T2Space M]

variable (F) in
/-- Near each point there are smooth sections which are an orthonormal basis of the fibres. -/
private theorem exists_basis (x₀ : M) : ∃ (u : Fin (finrank ℝ V) → M → V) (O : Set M),
    (∀ j, F.IsSmooth (u j)) ∧ IsOpen O ∧ x₀ ∈ O ∧ (∀ x ∈ O, ∀ j, ‖u j x‖ = 1) ∧
      (∀ x ∈ O, ∀ v, ∑ j, ⟪u j x, v⟫ • u j x = v) ∧ ∀ x ∈ O, ∀ v, F.IsDiffAt v x → ∀ j,
        MDifferentiableAt I 𝓘(ℝ) (fun y => ⟪u j y, v y⟫) x := by
  set k := T.index x₀
  set b := stdOrthonormalBasis ℝ V
  choose u hu h1 using fun j => F.exists_read_eventuallyEq (T.mem_source_index x₀) (b j)
  obtain ⟨O, hO, hOo, hx₀⟩ := eventually_nhds_iff.1
    ((eventually_all.2 h1).and ((T.isOpen_source k).mem_nhds (T.mem_source_index x₀)))
  have h2 (x) (hx : x ∈ O) (j) (v : V) : ⟪u j x, v⟫ = ⟪b j, F.turn k x v⟫ := by
    rw [← (F.turn k x).inner_map_map, ← (hO x hx).1 j]
    rfl
  refine ⟨u, O, hu, hOo, hx₀, fun x hx j => ?_, fun x hx v => ?_, fun x hx v hv j => ?_⟩
  · rw [← (F.turn k x).norm_map]
    exact (congrArg norm ((hO x hx).1 j)).trans (b.norm_eq_one j)
  · refine (F.turn k x).injective (.trans ?_ (b.sum_repr' (F.turn k x v)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, h2 x hx]
    exact congrArg _ ((hO x hx).1 j)
  · refine ((innerSL ℝ (b j)).mdifferentiableAt.comp x
      ((isDiffAt_iff (hO x hx).2).1 hv)).congr_of_eventuallyEq ?_
    filter_upwards [hOo.mem_nhds hx] with y hy using h2 y hy j (v y)

variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The product rule for fields of linear maps**, for any two metrics. -/
theorem exists_deriv_field {S : M → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i x, T'.frame i x = ∑ l, S x i l • T.frame l x)
    (hSm : ∀ i l, StronglyMeasurable fun x => S x i l)
    (hSb : ∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i l, |S x i l| ≤ C) {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) : ∃ R : Fin n → M → V →L[ℝ] W,
      (∀ i, StronglyMeasurable (R i)) ∧
        (∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i, ‖R i x‖ ≤ C) ∧ ∀ x u, F.IsDiffAt u x →
          F'.IsDiffAt (fun y => Y y (u y)) x ∧ ∀ i, F'.deriv i (fun y => Y y (u y)) x =
            ∑ l, S x i l • Y x (F.deriv l u x) + R i x (u x) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  choose u O hu hO hxO h1 h2 h3 using F.exists_basis
  let w (x₀ : M) (i : Fin n) (j : Fin (finrank ℝ V)) (x : M) : W :=
    F'.deriv i (fun y => Y y (u x₀ j y)) x - ∑ l, S x i l • ∑ m,
      ⟪u x₀ m x, F.deriv l (u x₀ j) x⟫ • Y x (u x₀ m x)
  let L (x₀ : M) (i : Fin n) (x : M) : V →L[ℝ] W :=
    ∑ j, (innerSL ℝ (u x₀ j x)).smulRight (w x₀ i j x)
  have hL (x₀ i x v) : L x₀ i x v = ∑ j, ⟪u x₀ j x, v⟫ • w x₀ i j x := by
    simp [L]
  have hw (x₀ i j x) (hx : x ∈ O x₀) : w x₀ i j x = F'.deriv i (fun y => Y y (u x₀ j y)) x -
      ∑ l, S x i l • Y x (F.deriv l (u x₀ j) x) := by
    refine congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ ?_)
    conv_rhs => rw [← h2 x₀ x hx (F.deriv l (u x₀ j) x), map_sum]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).symm
  have key (x₀ x) (hx : x ∈ O x₀) (v : M → V) (hv : F.IsDiffAt v x) :
      F'.IsDiffAt (fun y => Y y (v y)) x ∧ ∀ i, F'.deriv i (fun y => Y y (v y)) x =
        ∑ l, S x i l • Y x (F.deriv l v x) + L x₀ i x (v x) := by
    set f : Fin (finrank ℝ V) → M → ℝ := fun j y => ⟪u x₀ j y, v y⟫
    have hf := h3 x₀ x hx v hv
    have h4 : (fun y => ∑ j, f j y • u x₀ j y) =ᶠ[𝓝 x] v := by
      filter_upwards [(hO x₀).mem_nhds hx] with y hy using h2 x₀ y hy (v y)
    have h5 : (fun y => ∑ j, f j y • Y y (u x₀ j y)) =ᶠ[𝓝 x] fun y => Y y (v y) := by
      filter_upwards [h4] with y hy
      rw [← hy, map_sum]
      exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
    have h6 (l) : F.deriv l v x =
        ∑ j, (frameDeriv T.frame l (f j) x • u x₀ j x + f j x • F.deriv l (u x₀ j) x) :=
      (deriv_congr_of_eventuallyEq h4 l).symm.trans (((deriv_finsetSum _ fun j _ =>
        ((hu x₀ j).isDiffAt x).smul (hf j)).2 l).trans (Finset.sum_congr rfl fun j _ =>
          deriv_smul (hf j) ((hu x₀ j).isDiffAt x)))
    have h7 (j) := (hY _ (hu x₀ j)).isDiffAt x
    have h8 := deriv_finsetSum (F := F') Finset.univ fun j _ => (h7 j).smul (hf j)
    refine ⟨MDifferentiableAt.congr_of_eventuallyEq h8.1 (h5.symm.mono fun y hy => congrArg _ hy),
      fun i => ?_⟩
    have h9 (j) : frameDeriv T'.frame i (f j) x = ∑ l, S x i l * frameDeriv T.frame l (f j) x := by
      unfold frameDeriv
      rw [hS, map_sum]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    have h10 (l) : S x i l • Y x (F.deriv l v x) = ∑ j, ((S x i l * frameDeriv T.frame l (f j) x) •
        Y x (u x₀ j x) + f j x • S x i l • Y x (F.deriv l (u x₀ j) x)) := by
      rw [h6, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_comm (f j x)]
    rw [← deriv_congr_of_eventuallyEq h5, h8.2, hL, ← sub_eq_iff_eq_add',
      Finset.sum_congr rfl fun l _ => h10 l, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [deriv_smul (hf j) (h7 j), hw x₀ i j x hx, h9, Finset.sum_add_distrib, Finset.sum_smul,
      add_sub_add_left_eq_sub, smul_sub, Finset.smul_sum]
  have hLL (x₀ x₁ x) (hx : x ∈ O x₀) (hx' : x ∈ O x₁) (i) : L x₀ i x = L x₁ i x := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h4 : F.IsDiffAt (fun y => ∑ j, ⟪u x₀ j x, v⟫ • u x₀ j y) x :=
      (deriv_finsetSum _ fun j _ => ((hu x₀ j).const_smul _).isDiffAt x).1
    have h5 := (key x₀ x hx _ h4).2 i
    rw [(key x₁ x hx' _ h4).2 i, add_right_inj] at h5
    rw [h2 x₀ x hx v] at h5
    exact h5.symm
  refine ⟨fun i x => L x i x, fun i => ?_, fun K hK => ?_, fun x v hv => key x x (hxO x) v hv⟩
  · refine stronglyMeasurable_of_forall_nhds fun x₀ => ⟨L x₀ i, ?_, ?_⟩
    · have m1 (j) : StronglyMeasurable (u x₀ j) := (hu x₀ j).stronglyMeasurable
      have m2 (j) : StronglyMeasurable (w x₀ i j) :=
        ((hY _ (hu x₀ j)).stronglyMeasurable_deriv i).sub <|
          Finset.stronglyMeasurable_fun_sum _ fun l _ => (hSm i l).smul <|
            Finset.stronglyMeasurable_fun_sum _ fun m _ =>
              ((m1 m).inner ((hu x₀ j).stronglyMeasurable_deriv l)).smul
                (hY _ (hu x₀ m)).stronglyMeasurable
      have h4 : Continuous fun p : V × W => (innerSL ℝ p.1).smulRight p.2 :=
        (ContinuousLinearMap.smulRightL ℝ V W).continuous₂.comp
          (((innerSL ℝ).continuous.comp continuous_fst).prodMk continuous_snd)
      exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        h4.comp_stronglyMeasurable ((m1 j).prodMk (m2 j))
    · filter_upwards [(hO x₀).mem_nhds (hxO x₀)] with x hx using hLL x₀ x x hx (hxO x) i
  · obtain ⟨B₀, hB₀⟩ := hSb K hK
    refine hK.induction_on (p := fun K => ∃ C, ∀ x ∈ K, ∀ i, ‖L x i x‖ ≤ C)
      ⟨0, fun x hx => hx.elim⟩ (fun s s' h ⟨C, hC⟩ => ⟨C, fun x hx => hC x (h hx)⟩)
      (fun s s' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun x hx i => hx.elim
        (fun h => (hC x h i).trans (le_max_left _ _))
        fun h => (hC' x h i).trans (le_max_right _ _)⟩) fun x₀ _ => ?_
    obtain ⟨K', hKx, hKO, hK'⟩ := local_compact_nhds ((hO x₀).mem_nhds (hxO x₀))
    choose B₁ hB₁ using fun j => (hu x₀ j).exists_norm_deriv_le hK'
    choose B₂ hB₂ using fun j => (hY _ (hu x₀ j)).exists_norm_deriv_le hK'
    choose B₃ hB₃ using fun j => hK'.exists_bound_of_continuousOn
      (hY _ (hu x₀ j)).continuous_norm.continuousOn
    refine ⟨K ∩ K', inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hKx),
      ∑ j, (B₂ j + ∑ _l : Fin n, B₀ * ∑ m, B₁ j * B₃ m), fun x ⟨hx, hx'⟩ i => ?_⟩
    have hxO' := hKO hx'
    rw [← hLL x₀ x x hxO' (hxO x)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, h1 x₀ x hxO', one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hB₂ j x hx' i) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => ?_)))
    rw [norm_smul]
    refine mul_le_mul (hB₀ x hx i l) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))
      (norm_nonneg _) ((abs_nonneg _).trans (hB₀ x hx i l))
    have h4 := hB₃ m x hx'
    rw [norm_norm] at h4
    rw [norm_smul]
    refine mul_le_mul ?_ h4 (norm_nonneg _) ((norm_nonneg _).trans (hB₁ j x hx' l))
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [h1 x₀ x hxO', one_mul]
    exact hB₁ j x hx' l

/-- The term of order zero vanishes where the covariant derivatives agree. -/
theorem exists_deriv_field_of_isCompact {S : M → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i x, T'.frame i x = ∑ l, S x i l • T.frame l x)
    (hSm : ∀ i l, StronglyMeasurable fun x => S x i l)
    (hSb : ∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i l, |S x i l| ≤ C) {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, ∀ u, F.IsSmooth u → ∀ i, F'.deriv i (fun y => Y y (u y)) x =
      ∑ l, S x i l • Y x (F.deriv l u x)) : ∃ R : Fin n → M → V →L[ℝ] W,
        (∀ i, StronglyMeasurable (R i)) ∧ (∃ C, ∀ x i, ‖R i x‖ ≤ C) ∧ (∀ x ∉ K, ∀ i, R i x = 0) ∧
          ∀ x u, F.IsDiffAt u x → ∀ i, F'.deriv i (fun y => Y y (u y)) x =
            ∑ l, S x i l • Y x (F.deriv l u x) + R i x (u x) := by
  obtain ⟨R, hR, hRb, hd⟩ := exists_deriv_field hS hSm hSb hY
  have h0 (x) (hx : x ∉ K) (i) : R i x = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, hu, h1⟩ := F.exists_read_eventuallyEq (T.mem_source_index x) (F.turn (T.index x) x v)
    have h2 : u x = v := (F.turn (T.index x) x).injective h1.self_of_nhds
    have h3 := (hd x u (hu.isDiffAt x)).2 i
    rw [h x hx u hu, left_eq_add, h2] at h3
    exact h3
  obtain ⟨C, hC⟩ := hRb K hK
  refine ⟨R, hR, ⟨max C 0, fun x i => ?_⟩, h0, fun x u hu => (hd x u hu).2⟩
  by_cases hx : x ∈ K
  · exact (hC x hx i).trans (le_max_left _ _)
  · rw [h0 x hx, norm_zero]
    exact le_max_right _ _

end FurtherProofs.InstantonKnot.MetricBundle
