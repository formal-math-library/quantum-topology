/-
Glued sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Rellich
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Halves

/-!
# Glued sections of class `L²_1`

Two sections of class `L²_1` over the halves of an orbifold with a long neck are glued to a section
over the orbifold.  As the neck grows, the glued section tends to the given sections on the halves.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.glueLeft X`: the part of a glued section which comes from
  the left half.
* `FurtherProofs.Orbifold.LongNeck.defect X`: the difference of the glued section from the
  section on the left half.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isJet_defect`: the difference as a function.
* `FurtherProofs.Orbifold.LongNeck.tendsto_defect`: it tends to zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.InstantonKnot (edge edge_eq_one neckSlope neckSlope_nonneg abs_edge_le
  edge_eq_zero)
open FurtherProofs.PropertyP (neckLeft)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Functions with compact support vanish far out. -/
private theorem eventually_norm_le {X V ι : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    {s : X → ℝ} {u : X → V} {l : Filter ι} {r : ι → ℝ} (hs : Continuous s) (hr : Tendsto r l atTop)
    {c : ℝ} (hc : 0 < c) (hu : HasCompactSupport u) :
    ∀ᶠ i in l, ∀ x, r i / c ≤ s x → ‖u x‖ ≤ 0 := by
  obtain ⟨C, hC⟩ := (hu.isCompact.image hs).bddAbove
  filter_upwards [(hr.atTop_div_const hc).eventually_gt_atTop C] with i hi x hx
  refine (norm_eq_zero.2 (image_eq_zero_of_notMem_tsupport fun h => ?_)).le
  exact (hi.trans_le hx).not_ge (hC (mem_image_of_mem s h))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] {n : ℕ}
  {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : L → V} {v : R → V}

namespace LongNeck

section Section

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M n} {r : ℝ} (X : LongNeck T' s T'' s' T r) {x : L}

/-- Points of the left half, seen on the orbifold. -/
theorem left_symm_left (hx : s x < 2 * r) : X.left.symm (X.left x) = x :=
  X.left.left_inv (by rwa [X.isNeckHalf_left.source_eq])

/-- The time of points of the left half, seen on the right half. -/
theorem time_right_symm_left (h0 : 0 < s x) (hx : s x < 2 * r) :
    s' (X.right.symm (X.left x)) = 2 * r - s x := by
  have h1 : X.time (X.left x) = s x - r := X.isNeckHalf_left.apply_eq x hx
  have h2 : X.left x ∈ X.right.target := by
    rw [X.isNeckHalf_right.target_eq]
    show -X.time (X.left x) < r
    linarith
  have h3 := X.right.map_target h2
  rw [X.isNeckHalf_right.source_eq] at h3
  have h4 : -X.time (X.right (X.right.symm (X.left x))) = s' (X.right.symm (X.left x)) - r :=
    X.isNeckHalf_right.apply_eq _ h3
  rw [X.right.right_inv h2, h1] at h4
  linarith

/-- The difference of the glued section from the one on the left half, cut off late. -/
def sectionDefect (u : L → V) (v : R → V) (x : L) : V :=
  edge (13 / 16) (s x / r - 1) • X.glue u v (X.left x) - u x

/-- The glued section on the left half. -/
theorem sectionDefect_eq (hx : s x < 7 / 4 * r) : X.sectionDefect u v x =
    X.swap.weight (X.left x) • (v (X.right.symm (X.left x)) - u x) := by
  have hr := X.pos
  have h1 := X.glue_sub u v (X.left x)
  rw [X.left_symm_left (by linarith)] at h1
  rw [sectionDefect, edge_eq_one, one_smul, h1]
  rw [sub_le_iff_le_add, div_le_iff₀ hr]
  linarith

/-- Before the neck the glued section is the one on the left half. -/
theorem sectionDefect_eq_zero (hx : s x < r / 2) : X.sectionDefect u v x = 0 := by
  have hr := X.pos
  have h1 : X.time (X.left x) = s x - r := X.isNeckHalf_left.apply_eq x (by linarith)
  rw [X.sectionDefect_eq (by linarith), X.swap.weight_eq_zero, zero_smul]
  show r / 2 ≤ -X.time (X.left x)
  linarith

/-- The glued section is close to the one on the left half if both are small on the neck. -/
theorem norm_sectionDefect_le {ε : ℝ} (hu : ∀ x, r / 2 ≤ s x → ‖u x‖ ≤ ε)
    (hv : ∀ x, r / 8 ≤ s' x → ‖v x‖ ≤ ε) (hε : 0 ≤ ε) (x : L) :
    ‖X.sectionDefect u v x‖ ≤ 2 * ε := by
  have hr := X.pos
  rcases lt_or_ge (s x) (r / 2) with h1 | h1
  · rw [X.sectionDefect_eq_zero h1, norm_zero]
    positivity
  have h2 : ‖edge (13 / 16) (s x / r - 1) • X.glue u v (X.left x)‖ ≤ ε := by
    rcases le_or_gt (15 / 8 * r) (s x) with h3 | h3
    · rw [edge_eq_zero, zero_smul, norm_zero]
      · exact hε
      · rw [le_sub_iff_add_le, le_div_iff₀ hr]
        linarith
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (abs_edge_le _ _)).trans ?_
      have h4 := hv (X.right.symm (X.left x)) (by
        rw [X.time_right_symm_left (by linarith) (by linarith)]
        linarith)
      have h5 := hu x h1
      have h6 := X.weight_nonneg (X.left x)
      have h7 := X.swap.weight_nonneg (X.left x)
      rw [glue, X.left_symm_left (by linarith)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h6, Real.norm_of_nonneg h7]
      nlinarith [X.weight_add (X.left x)]
  exact (norm_sub_le _ _).trans (by linarith [hu x h1])

end Section

end LongNeck

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L]
  [BorelSpace L] [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {J : F'.jets}

/-- Bounded linear maps on sections of class `L²_1` tend to zero if they do on sections with compact
support. -/
theorem tendsto_norm_of_compact {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] {A : ∀ i, F'.jets →L[ℝ] X i}
    {C : ℝ} (hC : ∀ᶠ i in l, ∀ J, ‖A i J‖ ≤ C * ‖J‖)
    (h : ∀ (J : F'.jets) w, HasCompactSupport w → F'.IsJet J.1 w → ∀ᶠ i in l, A i J = 0)
    (J : F'.jets) : Tendsto (fun i => ‖A i J‖) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  obtain ⟨K, ⟨w, hw, hK⟩, hJK⟩ := Metric.mem_closure_iff.1 J.2 (ε / (|C| + 1)) (by positivity)
  lift K to F'.jets using subset_closure ⟨w, hw, hK⟩
  change dist J K < _ at hJK
  filter_upwards [hC, h K w hw hK] with i h2 h3
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hJK
  have h4 := h2 (J - K)
  rw [map_sub, h3, sub_zero] at h4
  nlinarith [norm_nonneg (J - K), le_abs_self C]

variable [T2Space L] [I'.Boundaryless]

namespace LongNeck

section Jets

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M n} {F : MetricBundle T V} {r : ℝ}
  (X : LongNeck T' s T'' s' T r) (hF' : F'.IsIdentification F X.left)
  (hF'' : F''.IsIdentification F X.right)

/-- The part of a glued section which comes from the left half. -/
def glueLeft : F'.jets →L[ℝ] F.jets :=
  X.isSharedCutoff.symm.cutJets hF'.symm ∘L X.isSharedCutoff_self.cutJets F'.isIdentification_refl

theorem isJet_glueLeft (hJ : F'.IsJet J.1 u) :
    F.IsJet (X.glueLeft hF' J).1 fun y => X.weight y • u (X.left.symm y) := by
  have h := X.isSharedCutoff.symm.isJet_cutJets hF'.symm
    (X.isSharedCutoff_self.isJet_cutJets F'.isIdentification_refl hJ)
  refine (congrArg (F.IsJet _) (funext fun y => ?_)).mp h
  rw [weight, sq, mul_smul, OpenPartialHomeomorph.refl_apply]
  by_cases hy : y ∈ X.left.target
  · have h1 := X.isSharedCutoff.apply_eq _ (X.left.map_target hy)
    rw [X.left.right_inv hy] at h1
    rw [← h1]
    rfl
  · rw [X.isSharedCutoff.symm.eq_zero hy, zero_smul, zero_smul]

theorem norm_glueLeft_le (hr : neckSlope ≤ r) (J : F'.jets) : ‖X.glueLeft hF' J‖ ≤ 4 * ‖J‖ := by
  have h1 : neckSlope / r ≤ 1 := (div_le_one X.pos).2 hr
  have h2 := (X.isSharedCutoff_self.norm_cutJets_le F'.isIdentification_refl J).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right h1 1) (norm_nonneg J))
  have h3 := (X.isSharedCutoff.symm.norm_cutJets_le hF'.symm
    (X.isSharedCutoff_self.cutJets F'.isIdentification_refl J)).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right h1 1) (norm_nonneg _))
  exact h3.trans (by linarith)

variable [I''.Boundaryless] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {K : F''.jets}

/-- The difference of the glued section from the one on the left half. -/
def defect : F'.jets × F''.jets →L[ℝ] F'.jets :=
  X.leftJets hF' ∘L (X.glueLeft hF').coprod (X.swap.glueLeft hF'') - .fst ℝ _ _

theorem isJet_defect (hJ : F'.IsJet J.1 u) (hK : F''.IsJet K.1 v) :
    F'.IsJet (X.defect hF' hF'' (J, K)).1 (X.sectionDefect u v) :=
  ((X.isSharedCutoff_edge (a := 13 / 16) (by norm_num)).isJet_cutJets hF'
    ((X.isJet_glueLeft hF' hJ).add (X.swap.isJet_glueLeft hF'' hK))).sub hJ

theorem norm_defect_le (hr : 8 * neckSlope ≤ r) (p : F'.jets × F''.jets) :
    ‖X.defect hF' hF'' p‖ ≤ 17 * ‖p‖ := by
  have h0 : neckSlope ≤ r := by linarith [neckSlope_nonneg]
  have h1 := X.norm_leftJets_le hF' hr (X.glueLeft hF' p.1 + X.swap.glueLeft hF'' p.2)
  have h2 := norm_add_le (X.glueLeft hF' p.1) (X.swap.glueLeft hF'' p.2)
  have h3 := X.norm_glueLeft_le hF' h0 p.1
  have h4 := X.swap.norm_glueLeft_le hF'' h0 p.2
  have h5 := norm_fst_le p
  have h6 := norm_snd_le p
  exact (norm_sub_le (X.leftJets hF' (X.glueLeft hF' p.1 + X.swap.glueLeft hF'' p.2)) p.1).trans
    (by linarith)

end Jets

variable [I''.Boundaryless] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [I.Boundaryless]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V} {r : ι → ℝ}

/-- **The glued sections tend to the given ones** as the necks grow. -/
theorem tendsto_defect (X : ∀ i, LongNeck T' s T'' s' (T i) (r i)) (hr : Tendsto r l atTop)
    (hF' : ∀ i, F'.IsIdentification (F i) (X i).left)
    (hF'' : ∀ i, F''.IsIdentification (F i) (X i).right) (p : F'.jets × F''.jets) :
    Tendsto (fun i => (X i).defect (hF' i) (hF'' i) p) l (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact tendsto_of_isEmpty
  have hs : Continuous s := (X i₀).isNeckTime_left.contMDiff.continuous
  have hs' : Continuous s' := (X i₀).isNeckTime_right.contMDiff.continuous
  have hC : ∀ᶠ i in l, ∀ p, ‖(X i).defect (hF' i) (hF'' i) p‖ ≤ 17 * ‖p‖ := by
    filter_upwards [hr.eventually_ge_atTop (8 * neckSlope)] with i hi p
    exact (X i).norm_defect_le (hF' i) (hF'' i) hi p
  have h0 {i} {J : F'.jets} {K : F''.jets} {u v} (hJ : F'.IsJet J.1 u) (hK : F''.IsJet K.1 v)
      (hu : ∀ x, r i / 2 ≤ s x → ‖u x‖ ≤ 0) (hv : ∀ x, r i / 8 ≤ s' x → ‖v x‖ ≤ 0) :
      (X i).defect (hF' i) (hF'' i) (J, K) = 0 := by
    refine Subtype.ext (MetricBundle.IsJet.eq ((X i).isJet_defect (hF' i) (hF'' i) hJ hK) ?_)
    have h1 : (X i).sectionDefect u v = 0 := funext fun x => norm_le_zero_iff.1
      (((X i).norm_sectionDefect_le hu hv le_rfl x).trans_eq (mul_zero 2))
    exact h1 ▸ .zero
  have h1 : Tendsto (fun i => ‖(X i).defect (hF' i) (hF'' i) (p.1, 0)‖) l (𝓝 0) := by
    refine tendsto_norm_of_compact (C := 17)
      (A := fun i => (X i).defect (hF' i) (hF'' i) ∘L .inl ℝ _ _) ?_ (fun J w hw hJ => ?_) p.1
    · filter_upwards [hC] with i hi J
      exact (hi (J, 0)).trans_eq (by simp)
    · filter_upwards [eventually_norm_le hs hr two_pos hw] with i hi
      exact h0 hJ .zero hi fun _ _ => norm_zero.le
  have h2 : Tendsto (fun i => ‖(X i).defect (hF' i) (hF'' i) (0, p.2)‖) l (𝓝 0) := by
    refine tendsto_norm_of_compact (C := 17)
      (A := fun i => (X i).defect (hF' i) (hF'' i) ∘L .inr ℝ _ _) ?_ (fun J w hw hJ => ?_) p.2
    · filter_upwards [hC] with i hi J
      exact (hi (0, J)).trans_eq (by simp)
    · filter_upwards [eventually_norm_le hs' hr (c := 8) (by norm_num) hw] with i hi
      exact h0 .zero hJ (fun _ _ => norm_zero.le) hi
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun i => ?_) h3)
  refine (congrArg norm ?_).trans_le (norm_add_le _ _)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

end LongNeck

end FurtherProofs.Orbifold
