/-
Isometries of open pieces become identifications in other frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Push

/-!
# Isometries

A partial diffeomorphism between Riemannian manifolds is an isometry which preserves orientation
if it carries the frames to the frames up to rotations.  Frames need not be continuous, so on its
image they can be chosen to be the ones which are carried over.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry`: isometries.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.exists_regauge`: after a change of the
  frames an isometry is an identification.
-/

open scoped Manifold ContDiff Topology Matrix MeasureTheory
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

/-- A partial diffeomorphism which carries the frames to the frames up to rotations. -/
structure MetricFrame.IsIsometry (T' : MetricFrame I' N n) (T : MetricFrame I M n)
    (j : OpenPartialHomeomorph N M) : Prop where
  contMDiffOn : ContMDiffOn I' I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I I' ∞ j.symm j.target
  exists_turn (x : N) : x ∈ j.source → ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ i,
    mfderiv I' I j x (T'.frame i x) = ∑ l, R i l • T.frame l (j x)

/-- A function is measurable if its restrictions to the sets of a countable measurable cover are. -/
theorem measurable_of_forall_restrict {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable ι] {s : ι → Set α} (hs : ∀ k, MeasurableSet (s k)) (hcov : ∀ x, ∃ k, x ∈ s k)
    {f : α → β} (h : ∀ k, Measurable fun x : s k => f x) : Measurable f := by
  intro t ht
  have h1 : f ⁻¹' t = ⋃ k, Subtype.val '' ((fun x : s k => f x) ⁻¹' t) := by
    ext x
    simp only [mem_iUnion, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun h => (hcov x).imp fun k hk => ⟨hk, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [h1]
  exact MeasurableSet.iUnion fun k => (hs k).subtype_image (h k ht)

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
theorem push_apply (v : (x : N) → TangentSpace I' x) {x : N} (hx : x ∈ j.source) :
    push I I' j v (j x) = mfderiv I' I j x (v x) :=
  congrArg (fun z => (mfderiv I' I j z (v z) : E)) (j.left_inv hx)

namespace MetricFrame

/-- The matrix of a gauge which is carried over in a gauge. -/
def pushMatrix (T' : MetricFrame I' N n) (T : MetricFrame I M n) (j : OpenPartialHomeomorph N M)
    (k : T.Index) (m : T'.Index) (y : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i p => (T.isLocalFrameOn k).coeff p y
    (push I I' j (fun x => ∑ q, T'.turn m x i q • T'.frame q x) y)

theorem pushMatrix_eq {k : T.Index} (m : T'.Index) {y : M} (hk : y ∈ T.source k)
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i, push I I' j (T'.frame i) y = ∑ l, B i l • T.frame l y) :
    T'.pushMatrix T j k m y = T'.turn m (j.symm y) * B * (T.turn k y)ᵀ := by
  refine eq_of_sum_smul_eq ((T.isLocalFrameOn k).linearIndependent hk) fun i =>
    ((T.isLocalFrameOn k).coeff_sum_eq (push I I' j _) hk).symm.trans ?_
  rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k y), mul_one,
    sum_mul_smul]
  refine (map_sum (mfderiv I' I j (j.symm y)) _ _).trans (Finset.sum_congr rfl fun q _ => ?_)
  exact (map_smul (mfderiv I' I j (j.symm y)) _ _).trans (congrArg (_ • ·) (hB q))

theorem contMDiffOn_pushMatrix (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) (k : T.Index) (m : T'.Index) (i p : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => T'.pushMatrix T j k m y i p)
      (j.target ∩ j.symm ⁻¹' T'.source m ∩ T.source k) := fun _ hy =>
  (contMDiffAt_coeff (T.isLocalFrameOn k) (T.isOpen_source k) hy.2
    ((contMDiffOn_push hj hj' ((T'.isLocalFrameOn m).contMDiffOn i)).contMDiffAt
      ((j.isOpen_inter_preimage_symm (T'.isOpen_source m)).mem_nhds hy.1)) p).contMDiffWithinAt

/-- **After a change of the frames an isometry is an identification.** -/
theorem IsIsometry.exists_regauge (h : T'.IsIsometry T j) :
    ∃ (S : M → Matrix (Fin n) (Fin n) ℝ)
      (hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel M] fun y => S y i l),
      T'.IsIdentification (T.regauge S hS hm) j ∧ ∀ y ∉ j.target, S y = 1 := by
  classical
  choose! R hR hframe using h.exists_turn
  let S : M → Matrix (Fin n) (Fin n) ℝ := fun y => if y ∈ j.target then R (j.symm y) else 1
  have hSj {x : N} (hx : x ∈ j.source) : S (j x) = R x := by
    simp only [S, if_pos (j.map_source hx), j.left_inv hx]
  have hS (y : M) : S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    by_cases hy : y ∈ j.target
    · simpa only [S, if_pos hy] using hR _ (j.map_target hy)
    · simpa only [S, if_neg hy] using one_mem _
  have hm (i l : Fin n) : Measurable[borel M] fun y => S y i l := by
    borelize M
    borelize N
    have := T.countable_index
    have := T'.countable_index
    let s : Option (T.Index × T'.Index) → Set M := fun p => p.elim j.targetᶜ fun p =>
      j.target ∩ j.symm ⁻¹' T'.source p.2 ∩ T.source p.1
    refine measurable_of_forall_restrict (s := s) ?_ ?_ ?_
    · rintro (_ | ⟨k, m⟩)
      · exact j.open_target.measurableSet.compl
      · exact ((j.isOpen_inter_preimage_symm (T'.isOpen_source m)).inter
          (T.isOpen_source k)).measurableSet
    · intro y
      by_cases hy : y ∈ j.target
      · exact ⟨some (T.index y, T'.index (j.symm y)), ⟨hy, T'.mem_source_index _⟩,
          T.mem_source_index y⟩
      · exact ⟨none, hy⟩
    · rintro (_ | ⟨k, m⟩)
      · have h1 : (fun y : s none => S y i l) = fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i l :=
          funext fun y => by simp only [S, if_neg (show (y : M) ∉ j.target from y.2)]
        rw [h1]
        exact measurable_const
      · have h1 : (fun y : s (some (k, m)) => S y i l) = fun y : s (some (k, m)) =>
            ((T'.turn m (j.symm y))ᵀ * T'.pushMatrix T j k m y * T.turn k y) i l := by
          funext ⟨y, ⟨hy, _⟩, hk⟩
          obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y :=
            ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
          rw [pushMatrix_eq m hk fun q => (push_apply (T'.frame q) hx).trans (hframe x hx q), hSj hx,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_mul_of_mem (T'.turn_mem m _),
            one_mul, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k _), mul_one]
        rw [h1]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        have h2 : Measurable fun y : s (some (k, m)) => j.symm y :=
          (j.continuousOn_symm.mono fun y hy => hy.1.1).domRestrict.measurable
        have h3 (i p : Fin n) : Measurable fun y : s (some (k, m)) => T'.pushMatrix T j k m y i p :=
          (contMDiffOn_pushMatrix h.contMDiffOn h.contMDiffOn_symm k m i p).continuousOn
            |>.domRestrict.measurable
        exact Finset.measurable_fun_sum _ fun p _ => (Finset.measurable_fun_sum _ fun q _ =>
          ((T'.measurable_turn m q i).comp h2).mul (h3 q p)).mul
            ((T.measurable_turn k p l).comp measurable_subtype_coe)
  refine ⟨S, hS, hm, ⟨h.contMDiffOn, h.contMDiffOn_symm, fun i x hx => ?_⟩, fun y hy => if_neg hy⟩
  rw [hframe x hx i]
  show _ = ∑ l, S (j x) i l • T.frame l (j x)
  rw [hSj hx]

end MetricFrame

end FurtherProofs.InstantonKnot
