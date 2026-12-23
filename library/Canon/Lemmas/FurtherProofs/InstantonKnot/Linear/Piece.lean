/-
Sections with support in the domain of a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceTwist
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Sections in a gauge

In a gauge a section of a metric bundle is a function on an open subset with a smooth frame.  In
this way functions with compact support there are sections over the whole manifold, and the
covariant derivatives of a section and the derivatives of the function bound each other on compact
sets.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.ofPiece`: a function on the domain of a gauge as a
  section.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_ofPiece`: it is smooth.
* `FurtherProofs.InstantonKnot.MetricBundle.eLpNorm_ofPiece`: it has the same norms.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_norm_deriv_le`,
  `FurtherProofs.InstantonKnot.MetricBundle.exists_norm_frameDeriv_le`: derivatives bound each
  other.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricFrame

/-- The entries of a rotation are bounded by one. -/
theorem abs_turn_le_one (T : MetricFrame I M n) (k : T.Index) (x : M) (i j : Fin n) :
    |T.turn k x i j| ≤ 1 :=
  entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).1 i j

/-- The rotation of the frame is undone by its transpose. -/
theorem sum_turn_smul_sum (T : MetricFrame I M n) (k : T.Index) (x : M) (v : Fin n → V)
    (j : Fin n) : ∑ i, T.turn k x i j • ∑ l, T.turn k x i l • v l = v j := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).1
  have hr (l : Fin n) : ∑ i, T.turn k x i j * T.turn k x i l =
      (1 : Matrix (Fin n) (Fin n) ℝ) j l := by
    rw [← h, Matrix.mul_apply]
    rfl
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hr, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Derivatives along the frame and along that of a gauge bound each other. -/
theorem norm_frameDeriv_le {f : M → V} {x : T.piece k} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (i : Fin n) : ‖frameDeriv T.frame i f x‖ ≤
      ∑ j, ‖frameDeriv (T.gaugeFrame k) j (fun y => f y) x‖ := by
  rw [← T.sum_turn_smul_sum k x (fun j => frameDeriv T.frame j f x) i]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, ← T.frameDeriv_gaugeFrame k hf]
  exact mul_le_of_le_one_left (norm_nonneg _) (T.abs_turn_le_one k x j i)

theorem norm_frameDeriv_gaugeFrame_le {f : M → V} {x : T.piece k}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (i : Fin n) :
    ‖frameDeriv (T.gaugeFrame k) i (fun y => f y) x‖ ≤ ∑ j, ‖frameDeriv T.frame j f x‖ := by
  rw [T.frameDeriv_gaugeFrame k hf]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (T.abs_turn_le_one k x i j)

/-- **Partition**: a smooth function with compact support is a finite sum of such functions with
support in the domains of gauges. -/
theorem exists_sum_eq [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (T : MetricFrame I M n) {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hc : HasCompactSupport θ) :
    ∃ (s : Finset T.Index) (χ : T.Index → M → ℝ), (∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k)) ∧
      (∀ k, HasCompactSupport (χ k)) ∧ (∀ k, tsupport (χ k) ⊆ T.source k) ∧
      ∀ x, ∑ k ∈ s, χ k x = θ x := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ T.source
    T.isOpen_source fun x _ => mem_iUnion.2 (T.exists_mem_source x)
  have hfin : {k | (support (ρ k) ∩ tsupport θ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hc
  refine ⟨hfin.toFinset, fun k x => ρ k x * θ x, fun k => (ρ k).contMDiff.mul hθ,
    fun k => hc.mul_left, fun k => tsupport_mul_subset_left.trans (hρ k), fun x => ?_⟩
  by_cases hx : x ∈ tsupport θ
  · rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun k hk => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
      exact ⟨x, hk, hx⟩, ρ.sum_eq_one (mem_univ x), one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end MetricFrame

namespace MetricBundle

variable {F : MetricBundle T V}

/-- A function on the domain of a gauge as a section, which is zero elsewhere. -/
def ofPiece (F : MetricBundle T V) (k : T.Index) (u : T.piece k → V) : M → V :=
  extend Subtype.val (fun x => (F.turn k x).symm (u x)) 0

variable {u : T.piece k → V}

theorem ofPiece_apply (F : MetricBundle T V) (u : T.piece k → V) (x : T.piece k) :
    F.ofPiece k u x = (F.turn k x).symm (u x) :=
  Subtype.val_injective.extend_apply _ _ x

theorem read_ofPiece (F : MetricBundle T V) (u : T.piece k → V) (x : T.piece k) :
    F.read k (F.ofPiece k u) x = u x := by
  rw [read, ofPiece_apply, LinearIsometryEquiv.apply_symm_apply]

theorem norm_ofPiece (F : MetricBundle T V) (u : T.piece k → V) (x : T.piece k) :
    ‖F.ofPiece k u x‖ = ‖u x‖ := by
  rw [ofPiece_apply, LinearIsometryEquiv.norm_map]

theorem ofPiece_eq_zero (F : MetricBundle T V) (u : T.piece k → V) {x : M}
    (hx : x ∉ T.source k) : F.ofPiece k u x = 0 :=
  extend_apply' _ _ _ fun ⟨y, hy⟩ => hx (hy ▸ y.2)

theorem ofPiece_sub (F : MetricBundle T V) (u v : T.piece k → V) :
    F.ofPiece k (u - v) = F.ofPiece k u - F.ofPiece k v := by
  funext x
  by_cases hx : x ∈ T.source k
  · lift x to T.piece k using hx
    rw [Pi.sub_apply, ofPiece_apply, ofPiece_apply, ofPiece_apply, Pi.sub_apply, map_sub]
  · rw [Pi.sub_apply, F.ofPiece_eq_zero _ hx, F.ofPiece_eq_zero _ hx, F.ofPiece_eq_zero _ hx,
      sub_zero]

/-- The section of the reading of a section with support in the domain of the gauge. -/
theorem ofPiece_read (F : MetricBundle T V) {f : M → V} (hf : support f ⊆ T.source k) :
    F.ofPiece k (fun x => F.read k f x) = f := by
  funext x
  by_cases hx : x ∈ T.source k
  · lift x to T.piece k using hx
    rw [ofPiece_apply, read, LinearIsometryEquiv.symm_apply_apply]
  · rw [F.ofPiece_eq_zero _ hx, notMem_support.1 fun h => hx (hf h)]

private theorem tsupport_turn_symm (F : MetricBundle T V) (u : T.piece k → V) :
    tsupport (fun x : T.piece k => (F.turn k x).symm (u x)) = tsupport u := by
  refine congrArg closure (Set.ext fun x => ?_)
  simp

variable [T2Space M]

theorem tsupport_ofPiece_subset (F : MetricBundle T V) (hc : HasCompactSupport u) :
    tsupport (F.ofPiece k u) ⊆ Subtype.val '' tsupport u := by
  rw [HasCompactSupport, ← F.tsupport_turn_symm u] at hc
  rw [← F.tsupport_turn_symm u]
  exact HasCompactSupport.tsupport_extend_zero_subset hc continuous_subtype_val

theorem hasCompactSupport_ofPiece (F : MetricBundle T V) (hc : HasCompactSupport u) :
    HasCompactSupport (F.ofPiece k u) :=
  HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_subtype_val)
    ((subset_tsupport _).trans (F.tsupport_ofPiece_subset hc))

/-- **Functions with compact support in the domain of a gauge are sections.** -/
theorem isSmooth_ofPiece [FiniteDimensional ℝ V] (F : MetricBundle T V)
    (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) (hc : HasCompactSupport u) : F.IsSmooth (F.ofPiece k u) :=
  isSmooth_of_forall fun x => by
    by_cases hx : x ∈ tsupport (F.ofPiece k u)
    · obtain ⟨y, -, rfl⟩ := F.tsupport_ofPiece_subset hc hx
      refine ⟨k, y.2, contMDiffAt_subtype_iff.1 ((hu y).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => F.read_ofPiece u z))⟩
    · refine ⟨T.index x, T.mem_source_index x,
        (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_⟩
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      rw [read, image_eq_zero_of_notMem_tsupport hy, map_zero]

omit [T2Space M] in
/-- **The potentials are bounded on compact sets.** -/
theorem exists_norm_form_le [FiniteDimensional ℝ V] (F : MetricBundle T V) {K : Set M}
    (hK : IsCompact K) (hKk : K ⊆ T.source k) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ i p, ‖F.form k i x p‖ ≤ C * ‖p‖ := by
  let b := stdOrthonormalBasis ℝ V
  choose c hc using fun i l => hK.exists_bound_of_continuousOn
    ((F.contMDiffOn_form k i (b l)).continuousOn.mono hKk)
  have h1 {x : M} (hx : x ∈ K) (i : Fin n) (p : V) :
      ‖∑ j, T.turn k x i j • F.form k j x p‖ ≤ (∑ l, |c i l|) * ‖p‖ := by
    have h : ∑ j, T.turn k x i j • F.form k j x p =
        ∑ l, ⟪b l, p⟫ • ∑ j, T.turn k x i j • F.form k j x (b l) := by
      conv_lhs => rw [← b.sum_repr p]
      simp only [map_sum, map_smul, Finset.smul_sum, b.repr_apply_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [h, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul, mul_comm]
    refine mul_le_mul ((hc i l x hx).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
    exact (norm_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one, one_mul])
  refine ⟨∑ i, ∑ l, |c i l|, by positivity, fun x hx i p => ?_⟩
  rw [← T.sum_turn_smul_sum k x (fun j => F.form k j x p) i, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (T.abs_turn_le_one k x j i)).trans (h1 hx j p)

omit [T2Space M] in
/-- The covariant derivative of a section is bounded by the derivatives of its reading. -/
theorem norm_deriv_le_add [FiniteDimensional ℝ V] {f : M → V} {x : T.piece k}
    (hf : F.IsDiffAt f x) (i : Fin n) : ‖F.deriv i f x‖ ≤
      ∑ j, ‖frameDeriv (T.gaugeFrame k) j (fun y => F.read k f y) x‖ +
        ‖F.form k i x (F.read k f x)‖ := by
  rw [← (F.turn k x).norm_map, turn_deriv x.2 hf]
  exact (norm_add_le _ _).trans
    (add_le_add (T.norm_frameDeriv_le ((isDiffAt_iff x.2).1 hf) i) le_rfl)

omit [T2Space M] in
/-- The derivatives of the reading of a section are bounded by its covariant derivatives. -/
theorem norm_frameDeriv_read_le_add [FiniteDimensional ℝ V] {f : M → V} {x : T.piece k}
    (hf : F.IsDiffAt f x) (i : Fin n) :
    ‖frameDeriv (T.gaugeFrame k) i (fun y => F.read k f y) x‖ ≤
      ∑ j, (‖F.deriv j f x‖ + ‖F.form k j x (F.read k f x)‖) := by
  refine (T.norm_frameDeriv_gaugeFrame_le ((isDiffAt_iff x.2).1 hf) i).trans
    (Finset.sum_le_sum fun j _ => ?_)
  rw [eq_sub_of_add_eq (turn_deriv x.2 hf j).symm, ← (F.turn k x).norm_map (F.deriv j f x)]
  exact norm_sub_le _ _

end MetricBundle

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

namespace MetricFrame

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
theorem measurableEmbedding_val (T : MetricFrame I M n) (k : T.Index) :
    MeasurableEmbedding (Subtype.val : T.piece k → M) :=
  MeasurableEmbedding.subtype_coe (T.isOpen_source k).measurableSet

/-- Properties almost everywhere on the domain of a gauge. -/
theorem ae_gaugeFrame_iff (T : MetricFrame I M n) (k : T.Index) {p : M → Prop} :
    (∀ᵐ x : T.piece k ∂frameVolume (T.gaugeFrame k), p x) ↔
      ∀ᵐ x ∂T.volume, x ∈ T.source k → p x := by
  rw [← ae_restrict_iff' (T.isOpen_source k).measurableSet, ← T.map_frameVolume_gaugeFrame,
    (T.measurableEmbedding_val k).ae_map_iff]

omit [InnerProductSpace ℝ V] in
/-- The norms of a function which vanishes outside the domain of a gauge. -/
theorem eLpNorm_comp_val (T : MetricFrame I M n) {k : T.Index} {f : M → V}
    (hf : support f ⊆ T.source k) (p : ℝ≥0∞) :
    eLpNorm (fun x : T.piece k => f x) p (frameVolume (T.gaugeFrame k)) =
      eLpNorm f p T.volume := by
  have h := eLpNorm_indicator_eq_eLpNorm_restrict (f := f) (p := p) (μ := T.volume)
    (T.isOpen_source k).measurableSet
  rw [indicator_eq_self.2 hf, ← T.map_frameVolume_gaugeFrame,
    (T.measurableEmbedding_val k).eLpNorm_map_measure] at h
  exact h.symm

end MetricFrame

namespace MetricBundle

variable {u : T.piece k → V}

theorem eLpNorm_ofPiece (F : MetricBundle T V) (u : T.piece k → V) (p : ℝ≥0∞) :
    eLpNorm (F.ofPiece k u) p T.volume = eLpNorm u p (frameVolume (T.gaugeFrame k)) := by
  rw [← T.eLpNorm_comp_val fun x hx => by_contra fun h => hx (F.ofPiece_eq_zero u h)]
  exact eLpNorm_congr_norm_ae (ae_of_all _ (F.norm_ofPiece u))

variable [FiniteDimensional ℝ V]

theorem memLp_ofPiece (F : MetricBundle T V) {p : ℝ≥0∞}
    (hu : MemLp u p (frameVolume (T.gaugeFrame k))) : MemLp (F.ofPiece k u) p T.volume := by
  refine ⟨?_, (F.eLpNorm_ofPiece u p).trans_lt hu.2⟩
  obtain ⟨v, hv, huv⟩ := hu.1
  have h1 : StronglyMeasurable (extend (Subtype.val : T.piece k → M) v 0) :=
    (T.measurableEmbedding_val k).stronglyMeasurable_extend hv stronglyMeasurable_zero
  refine ⟨fun x => (F.turn k x).symm (extend Subtype.val v 0 x),
    F.stronglyMeasurable_turn_symm k h1, ?_⟩
  filter_upwards [(T.ae_gaugeFrame_iff k (p := fun x => F.ofPiece k u x =
    (F.turn k x).symm (extend Subtype.val v 0 x))).1 (huv.mono fun x hx => by
      rw [ofPiece_apply, hx, Subtype.val_injective.extend_apply])] with x hx
  by_cases h : x ∈ T.source k
  · exact hx h
  · rw [F.ofPiece_eq_zero u h, extend_apply' _ _ _ fun ⟨y, hy⟩ => h (hy ▸ y.2), Pi.zero_apply,
      map_zero]

end MetricBundle

end Volume

end FurtherProofs.InstantonKnot
