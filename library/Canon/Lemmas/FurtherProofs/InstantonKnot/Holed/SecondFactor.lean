/-
Bundles over the second factor of a product.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductConnection

/-!
# Bundles over the second factor of a product

A bundle with connection over a Riemannian manifold `N` is pulled back to the product `M × N`.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.ofSnd`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.ofSnd`: the bundles pulled back.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsParallelAlong.ofSnd`: parallel sections along maps.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {m n : ℕ} {T' : MetricFrame I' N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- **A bundle over the second factor** pulled back to the product. -/
def MetricBundle.ofSnd (T : MetricFrame I M m) (F : MetricBundle T' V) :
    MetricBundle (T.prod T') V where
  turn k p := F.turn k.2 p.2
  measurable_turn k v :=
    @Measurable.comp _ _ _ (borel _) (borel _) (borel _) _ _ (F.measurable_turn k.2 v)
      (@Continuous.borel_measurable (M × N) N _ _ _ continuous_snd)
  contMDiffOn_turn k l v :=
    (F.contMDiffOn_turn k.2 l.2 v).comp contMDiff_snd.contMDiffOn fun _ hp => ⟨hp.1.2, hp.2.2⟩
  form k := Fin.append 0 fun i p => F.form k.2 i p.2
  contMDiffOn_form k i v := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine (contMDiffOn_const (c := (0 : V))).congr fun p _ => ?_
      simp [Fin.sum_univ_add, MetricFrame.prod]
    · refine ((F.contMDiffOn_form k.2 i v).comp contMDiff_snd.contMDiffOn fun _ hp => hp.2).congr
        fun p _ => ?_
      simp [Fin.sum_univ_add, MetricFrame.prod]
  inner_form k i p v w := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · simpa using F.inner_form k.2 i p.2 v w
  turn_form k l i p v hk hl := by
    have h : MDifferentiableAt I' 𝓘(ℝ, V) (fun y => F.turn k.2 y ((F.turn l.2 y).symm v)) p.2 :=
      ((F.contMDiffOn_turn k.2 l.2 v).contMDiffAt (((T'.isOpen_source k.2).inter
        (T'.isOpen_source l.2)).mem_nhds ⟨hk.2, hl.2⟩)).mdifferentiableAt (by simp)
    refine Eq.trans ?_
      (congrArg (· + _) (frameDeriv_productFrame_comp_snd T.frame T'.frame h i).symm)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · simpa using F.turn_form k.2 l.2 i p.2 v hk.2 hl.2

/-- A bundle of quaternion algebras over the second factor pulled back to the product. -/
def QuaternionBundle.ofSnd (T : MetricFrame I M m) (F : QuaternionBundle T') :
    QuaternionBundle (T.prod T') where
  toMetricBundle := F.toMetricBundle.ofSnd T
  turn_mul k p := F.turn_mul k.2 p.2
  form_mul k i p v w := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [MetricBundle.ofSnd]
    · simpa [MetricBundle.ofSnd] using F.form_mul k.2 i p.2 v w

namespace MetricBundle

variable [FiniteDimensional ℝ V] {T : MetricFrame I M m} {F : MetricBundle T' V} {s : N → V}
  {p : M × N}

/-- Sections of the second factor are sections of the product. -/
theorem IsSmoothAt.ofSnd (hs : F.IsSmoothAt s p.2) : (F.ofSnd T).IsSmoothAt (fun q => s q.2) p :=
  ((isSmoothAt_iff ((T.prod T').mem_source_index p).2).1 hs).comp p contMDiffAt_snd

/-- The derivatives of a section of the second factor. -/
theorem deriv_ofSnd (hs : F.IsSmoothAt s p.2) (i : Fin (m + n)) :
    (F.ofSnd T).deriv i (fun q => s q.2) p = Fin.append 0 (fun i => F.deriv i s p.2) i := by
  set k := (T.prod T').index p
  have hk : p ∈ (T.prod T').source k := (T.prod T').mem_source_index p
  have h1 := (isDiffAt_iff hk.2).1 hs.isDiffAt
  refine ((F.ofSnd T).turn k p).injective (((F.ofSnd T).turn_deriv hk hs.ofSnd.isDiffAt i).trans ?_)
  refine (congrArg (· + _) (frameDeriv_productFrame_comp_snd T.frame T'.frame h1 i)).trans ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [MetricBundle.ofSnd]
  · simpa [MetricBundle.ofSnd, read] using (F.turn_deriv hk.2 hs.isDiffAt i).symm

/-- Parallel sections of the second factor are parallel over the product. -/
theorem IsParallelAt.ofSnd (hs : F.IsParallelAt s p.2) :
    (F.ofSnd T).IsParallelAt (fun q => s q.2) p := by
  refine ⟨hs.1.ofSnd, PiLp.ext fun i => (deriv_ofSnd hs.1 i).trans ?_⟩
  have h (i : Fin n) : F.deriv i s p.2 = 0 :=
    congrArg (fun a : PiLp 2 fun _ : Fin n => V => a i) hs.2
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [h]

/-- **Parallel sections along a map** into the second factor are parallel over the product. -/
theorem IsParallelAlong.ofSnd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : Y → N}
    {u : Y → V} (hu : F.IsParallelAlong f u) (g : X → M) :
    (F.ofSnd T).IsParallelAlong (Prod.map g f) fun x => u x.2 := fun x => by
  obtain ⟨s, hs, hus⟩ := hu x.2
  exact ⟨fun q => s q.2, (continuous_snd.tendsto (Prod.map g f x)).eventually hs |>.mono
    fun q hq => hq.ofSnd, (continuous_snd.tendsto x).eventually hus⟩

end MetricBundle

end FurtherProofs.InstantonKnot
