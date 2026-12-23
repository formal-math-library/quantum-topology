/-
Bundles which are carried to a manifold with another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactorUnion

/-!
# Bundles over another metric

A bundle of quaternion algebras with a connection is carried along a diffeomorphism which keeps the
orientation, to a manifold with a given metric.  Only the gauges of the metric become smaller, since
they have to be gauges of the bundle, too.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.refine`: the same metric with smaller gauges.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_refine`: the bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace MetricFrame

variable {n : ℕ} {ι : Type} [Countable ι] {s : ι → Set M}

/-- The same metric with gauges on smaller sets. -/
def refine (T : MetricFrame I M n) (hs : ∀ a, IsOpen (s a)) (h : ∀ x, ∃ a, x ∈ s a) :
    MetricFrame I M n where
  frame := T.frame
  Index := T.Index × ι
  countable_index := have := T.countable_index; inferInstance
  source k := T.source k.1 ∩ s k.2
  isOpen_source k := (T.isOpen_source k.1).inter (hs k.2)
  exists_mem_source x := (h x).elim fun a ha => ⟨(T.index x, a), T.mem_source_index x, ha⟩
  turn k := T.turn k.1
  turn_mem k := T.turn_mem k.1
  measurable_turn k := T.measurable_turn k.1
  isLocalFrameOn k := (T.isLocalFrameOn k.1).mono inter_subset_left

/-- Smaller gauges of the product of a surface and a plane. -/
theorem HasPlaneFactor.refine [CompleteSpace E] {T : MetricFrame I M 4} {κ : M → ℝ}
    (hT : T.HasPlaneFactor κ) (hs : ∀ a, IsOpen (s a)) (h : ∀ x, ∃ a, x ∈ s a) :
    (T.refine hs h).HasPlaneFactor κ := by
  have key {k : (T.refine hs h).Index} {x : M} (hk : x ∈ (T.refine hs h).source k) :=
    hT.of_gauge (isIdentification_refl_iff.2 rfl : T.IsIdentification (T.refine hs h) (.refl M))
      (mem_univ x) hk.1 hk fun _ _ => rfl
  exact ⟨fun hk a b hb => (key hk).1 a b hb, fun hk a m b hb => (key hk).2.1 a b m hb,
    fun hk => (key hk).2.2⟩

end MetricFrame

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {j : OpenPartialHomeomorph N M}

/-- **A bundle is carried to a manifold with another metric**, over smaller gauges. -/
theorem QuaternionBundle.exists_refine {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
    (F : QuaternionBundle T) (hj : T'.IsPositive T j) (hs : j.source = univ) :
    ∃ (ι : Type) (_ : Countable ι) (s : ι → Set N) (hs : ∀ a, IsOpen (s a)) (h : ∀ x, ∃ a, x ∈ s a)
      (F₁ : QuaternionBundle (T'.refine hs h)), F₁.AgreesAlong F.toMetricBundle j := by
  have hmem (x : N) : x ∈ j.source := hs ▸ mem_univ x
  have hmaps {k : T'.Index} {x : N} (hx : x ∈ T'.source k) :
      j x ∈ j.target ∩ j.symm ⁻¹' T'.source k :=
    ⟨j.map_source (hmem x), by rwa [mem_preimage, j.left_inv (hmem x)]⟩
  have hc : ContMDiff I' I ∞ j := contMDiffOn_univ.1 (hs ▸ hj.contMDiffOn)
  choose B _ hB using fun x => hj.exists_matrix x (hmem x)
  have := T.countable_index
  have hopen (k : T.Index) : IsOpen (j ⁻¹' T.source k) := (T.isOpen_source k).preimage hc.continuous
  have hcov (x : N) : ∃ k, x ∈ j ⁻¹' T.source k := T.exists_mem_source (j x)
  let F₁ : QuaternionBundle (T'.refine hopen hcov) :=
    { turn k x := F.turn k.2 (j x)
      measurable_turn k p := by
        borelize N M ℍ[ℝ]
        exact (F.measurable_turn k.2 p).comp hc.continuous.measurable
      contMDiffOn_turn k l p := (F.contMDiffOn_turn k.2 l.2 p).comp hc.contMDiffOn fun _ hx =>
        ⟨hx.1.2, hx.2.2⟩
      form k i x := ∑ m, B x i m • F.form k.2 m (j x)
      contMDiffOn_form k i p := by
        have h1 : ContMDiffOn I' 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => ∑ l, T'.pushMatrix T j k.2 k.1 (j x) i l •
            ∑ m, T.turn k.2 (j x) l m • F.form k.2 m (j x) p) ((T'.refine hopen hcov).source k) :=
          contMDiffOn_finsetSum fun l _ => ((MetricFrame.contMDiffOn_pushMatrix hj.contMDiffOn
            hj.contMDiffOn_symm k.2 k.1 i l).comp hc.contMDiffOn fun _ hx =>
              ⟨hmaps hx.1, hx.2⟩).smul ((F.contMDiffOn_form k.2 l p).comp hc.contMDiffOn
                fun _ hx => hx.2)
        refine h1.congr fun x hx => ?_
        rw [MetricFrame.pushMatrix_eq k.1 hx.2 fun q => (push_apply _ (hmem x)).trans (hB x q),
          ← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem _ _), mul_one,
          j.left_inv (hmem x), sum_mul_smul]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        rfl
      inner_form k i x p q := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
          real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib, ← mul_add,
          F.inner_form, mul_zero, Finset.sum_const_zero]
      turn_form k l i x p hk hl := by
        set f : M → ℍ[ℝ] := fun y => F.turn k.2 y ((F.turn l.2 y).symm p)
        have hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f (j x) :=
          ((F.contMDiffOn_turn k.2 l.2 p).contMDiffAt (((T.isOpen_source k.2).inter
            (T.isOpen_source l.2)).mem_nhds ⟨hk.2, hl.2⟩)).mdifferentiableAt (by simp)
        have h1 : frameDeriv T'.frame i (fun y => f (j y)) x =
            ∑ m, B x i m • frameDeriv T.frame m f (j x) := by
          refine (congrArg (fun L : TangentSpace I' x →L[ℝ] ℍ[ℝ] => L (T'.frame i x))
            (mfderiv_comp x hf (hc.mdifferentiableAt (by simp)))).trans ?_
          refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f (j x)) (hB x i)).trans ?_
          rw [map_sum]
          exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
        refine Eq.trans ?_ (congrArg (· + _) h1.symm)
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
          F.turn_form k.2 l.2 _ _ p hk.2 hl.2, smul_add, Finset.sum_add_distrib, f]
      turn_mul k x := F.turn_mul k.2 (j x)
      form_mul k i x p q := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, F.form_mul, smul_add,
          Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm] }
  exact ⟨T.Index, this, _, hopen, hcov, F₁, ⟨hj.contMDiffOn, hj.contMDiffOn_symm, hj.exists_matrix⟩,
    fun k l x _ hk hl => (F.contMDiffAt_change hk hl.2).comp x hc.contMDiffAt⟩

/-- The same for a metric with a plane factor. -/
theorem QuaternionBundle.exists_agreesAlong_of_isPositive [CompleteSpace E']
    {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} (F : QuaternionBundle T)
    (hj : T'.IsPositive T j) (hs : j.source = univ) :
    ∃ (T₁ : MetricFrame I' N 4) (F₁ : QuaternionBundle T₁), T₁.IsIsometry T' (.refl N) ∧
      F₁.AgreesAlong F.toMetricBundle j ∧ ∀ κ, T'.HasPlaneFactor κ → T₁.HasPlaneFactor κ := by
  obtain ⟨ι, _, s, hs, h, F₁, hF₁⟩ := F.exists_refine hj hs
  have h1 : (T'.refine hs h).IsIdentification T' (.refl N) :=
    MetricFrame.isIdentification_refl_iff.2 rfl
  exact ⟨_, F₁, h1.isIsometry, hF₁, fun κ hκ => hκ.refine hs h⟩

end FurtherProofs.InstantonKnot
