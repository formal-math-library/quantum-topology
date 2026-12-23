/-
Static variations of a connection on the side of the cylinder of a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LocalConjugate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.StaticForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.StaticSide
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalTransform
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Variations on the side of the cylinder

Let a connection on the cylinder be flat near the core of a solid torus at the time zero.  If its
curvature and the covariant exterior derivative of a square integrable one-form have no components
in the direction of the time off the core, then the connection is constant there in some gauge, and
the one-form is a covariant derivative.  So on the side of the cylinder of a sum along a circle such
a variation of the connection comes from a gauge transformation.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_covForm_eq_of_curvature_eq_zero`: the
  one-forms on the cylinder.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_covForm_outer_eq`: the variations on a
  sum along a circle.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Cylinder

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {T : MetricFrame (𝓡 3) Y 3}
  {F : QuaternionBundle T} {τ : Circle × ℂ → Y}

namespace QuaternionBundle

variable [MeasurableSpace Y] [BorelSpace Y] {B : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {b₀ b₁ b₂ : ℝ}

/-- **A static variation of a static connection** off the core of a solid torus is a covariant
derivative. -/
theorem exists_covForm_eq_of_curvature_eq_zero (hτ : IsTube τ) (h0 : 0 < b₀) (h1 : b₀ < b₁)
    (h2 : b₁ < b₂) {A a : ℝ × Y → FormSpace} (hA : F.cylinder.IsConnection A)
    (ha : F.cylinder.IsConnection a)
    (ha' : MemLp ((tubeBox τ b₀)ᶜ.indicator a) 2 T.cylinder.volume)
    (hs : ∀ q ∉ tubeBox τ b₀, ∀ i : Fin 3, F.cylinder.curvature A 0 i.succ q = 0 ∧
      F.cylinder.covExtDeriv A a 0 i.succ q = 0)
    (hf : ∀ q ∈ tubeBox τ b₂, q ∉ tubeBox τ b₀ → ∀ i j, F.cylinder.curvature A i j q = 0)
    (hB : F.IsIrreducible B)
    (hAB : F.cylinder.IsGaugeEquivalentOn (tubeBox τ b₂)ᶜ A fun q => liftForm (B q.2)) :
    ∃ η : ℝ × Y → ℍ[ℝ], F.cylinder.IsSmooth η ∧
      (∀ q ∉ tubeBox τ b₁, (η q).re = 0 ∧ F.cylinder.covForm A η q = a q) ∧
        MemLp ({q | b₁ < |q.1|}.indicator η) 2 T.cylinder.volume := by
  obtain ⟨c, hc, hc'⟩ := exists_between h1
  have h02 := h1.trans h2
  have hopen (b : ℝ) : IsOpen (tubeBox τ b)ᶜ := (hτ.isCompact_tubeBox b).isClosed.isOpen_compl
  have hint {b b' : ℝ} (h : b < b') : (interior (tubeBox τ b'))ᶜ ⊆ (tubeBox τ b)ᶜ :=
    compl_subset_compl.2 (hτ.tubeBox_subset_interior h)
  -- the connection in a gauge in which it is constant
  obtain ⟨B', hB', hAB'⟩ := exists_isGaugeEquivalentOn_constant hτ h0 h02 hA
    (fun q hq i => (hs q hq i).1) fun t ht p hp hq i j => hf _ ⟨ht.le, p, hp.le, rfl⟩ hq i j
  obtain ⟨v, hv, hvA⟩ := id hAB'
  have hv0 {q} (hq : q ∈ (tubeBox τ b₀)ᶜ) : v q ≠ 0 := norm_ne_zero_iff.1 (by simp [(hv q hq).2])
  have hev {q} (hq : q ∈ (tubeBox τ b₀)ᶜ) :
      F.cylinder.gaugeTransform v A =ᶠ[𝓝 q] fun q => liftForm (B' q.2) := by
    filter_upwards [(hopen b₀).mem_nhds hq] with p hp using hvA p hp
  have hirr : F.IsIrreducible B' := by
    have h := (hAB'.mono (compl_subset_compl.2 (tubeBox_mono h02.le))).symm.trans hAB
    obtain ⟨g, hg, rfl⟩ := (h.isGaugeEquivalent_of_liftForm (t := b₂ + 1) fun y hy =>
      (lt_add_one b₂).not_ge ((le_abs_self _).trans hy.1)).symm
    exact hB.gaugeTransform hg
  have hflat (p : Circle × ℂ) (hp : ‖p.2‖ < b₂) (i j : Fin 3) : F.curvature B' i j (τ p) = 0 := by
    obtain ⟨t, ht, ht'⟩ := exists_between h02
    have hq : (t, τ p) ∈ (tubeBox τ b₀)ᶜ := fun h => ht.not_ge ((le_abs_self t).trans h.1)
    have h3 : F.cylinder.curvature (fun q => liftForm (B' q.2)) i.succ j.succ (t, τ p) =
        F.curvature B' i j (τ p) :=
      curvature_cylinder_succ (hB'.path.isConnection_pathForm.1.isDiffAt _) i j
    rw [← h3, ← curvature_congr (hev hq), curvature_gaugeTransform (hA.1.isDiffAt _) (hv _ hq).1
      (hv0 hq), hf _ ⟨(abs_of_pos (h0.trans ht)).trans_le ht'.le, p, hp.le, rfl⟩ hq, mul_zero,
      zero_mul]
  -- the variation in this gauge
  obtain ⟨a', ha1, ha2, ha3⟩ := exists_isConnection_conjForm (F := F.cylinder)
    isOpen_interior.isClosed_compl (hopen b₀) (hint hc) hv ha
  have hc0 {q} (hq : q ∈ (tubeBox τ c)ᶜ) : q ∈ (tubeBox τ b₀)ᶜ := fun h => hq (tubeBox_mono hc.le h)
  have hca {q} (hq : q ∈ (tubeBox τ c)ᶜ) := ha3 q fun h => hq (interior_subset h)
  obtain ⟨ξ, hξ, hξ'⟩ := exists_covForm_eq_of_static hτ (h0.trans hc) (hc'.trans h2) hB' hirr hflat
    ha1 (ha'.of_le ha1.1.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ ha2)) fun q hq i => by
      have h3 := covExtDeriv_gaugeTransform (A := A) (ha.1.isDiffAt q) (hv q (hc0 hq)).1
        (hv0 (hc0 hq)) 0 i.succ
      rw [(hs q (hc0 hq) i).2, mul_zero, zero_mul] at h3
      rw [← h3, covExtDeriv, covExtDeriv, (hev (hc0 hq)).eq_of_nhds, (hca hq).eq_of_nhds,
        MetricBundle.extDeriv, MetricBundle.extDeriv,
        MetricBundle.deriv_congr_of_eventuallyEq (hca hq),
        MetricBundle.deriv_congr_of_eventuallyEq (hca hq)]
  -- its primitive in the first gauge
  have hw (q) (hq : q ∈ (tubeBox τ c)ᶜ) : F.cylinder.IsSmoothAt (fun q => v q * ξ q * (v q)⁻¹) q :=
    isSmoothAt_mul (isSmoothAt_mul (hv q (hc0 hq)).1 (hξ q hq).1)
      (isSmoothAt_inv (hv q (hc0 hq)).1 (hv0 (hc0 hq)))
  obtain ⟨η, hη, hηw⟩ := MetricBundle.exists_isSmooth_eventuallyEq
    isOpen_interior.isClosed_compl (hopen c) (hint hc') hw
  have hηb {q} (hq : q ∈ (tubeBox τ b₁)ᶜ) := hηw q fun h => hq (interior_subset h)
  have hbc {q} (hq : q ∈ (tubeBox τ b₁)ᶜ) : q ∈ (tubeBox τ c)ᶜ := fun h =>
    hq (tubeBox_mono hc'.le h)
  refine ⟨η, hη, fun q hq => ⟨?_, PiLp.ext fun i => ?_⟩, hξ'.of_le
    (hη.stronglyMeasurable.aestronglyMeasurable.indicator
      (measurableSet_lt measurable_const measurable_fst.abs)) (ae_of_all _ fun q => ?_)⟩
  · rw [(hηb hq).eq_of_nhds, PropertyP.re_mul_comm, inv_mul_cancel_left₀ (hv0 (hc0 (hbc hq))),
      (hξ q (hbc hq)).2.1]
  · have hq0 := hc0 (hbc hq)
    have h3 := covForm_gaugeTransform (A := A) (hv q hq0).1 (hv0 hq0) (hw q (hbc hq)).isDiffAt i
    have h4 : (fun y => (v y)⁻¹ * (v y * ξ y * (v y)⁻¹) * v y) =ᶠ[𝓝 q] ξ := by
      filter_upwards [(hopen b₀).mem_nhds hq0] with y hy
      simp only [mul_assoc, inv_mul_cancel₀ (hv0 hy), mul_one, inv_mul_cancel_left₀ (hv0 hy)]
    rw [covForm_apply, (hev hq0).eq_of_nhds, MetricBundle.deriv_congr_of_eventuallyEq h4,
      h4.eq_of_nhds] at h3
    have h5 := h3.symm.trans (congrArg (fun b : FormSpace => b i)
      ((hξ q (hbc hq)).2.2.trans (hca (hbc hq)).eq_of_nhds))
    rw [← mul_left_cancel₀ (inv_ne_zero (hv0 hq0)) (mul_right_cancel₀ (hv0 hq0) h5), covForm_apply,
      covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq (hηb hq), (hηb hq).eq_of_nhds]
  · by_cases hq : b₁ < |q.1|
    · have hq1 : q ∈ (tubeBox τ b₁)ᶜ := fun h => hq.not_ge h.1
      rw [indicator_of_mem (s := {q : ℝ × Y | b₁ < |q.1|}) hq,
        indicator_of_mem (s := {q : ℝ × Y | c < |q.1|}) (hc'.trans hq), (hηb hq1).eq_of_nhds]
      simp [(hv q (hc0 (hbc hq1))).2]
    · rw [indicator_of_notMem (s := {q : ℝ × Y | b₁ < |q.1|}) hq, norm_zero]
      exact norm_nonneg _

end QuaternionBundle

end Cylinder

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4}
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} {S : CircleSum N.Slice L M u ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A a : M → FormSpace}
  {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Static variations on the side of the cylinder** come from gauge transformations. -/
theorem CircleSum.IsSplit.exists_covForm_outer_eq (h : S.IsSplit W G Q F' Q')
    (hA : F.IsConnection A) (ha : F.IsConnection a) (ha' : MemLp a 2 T.volume)
    (hB : N.bundle.IsIrreducible B)
    (hAB : N.bundle.cylinder.IsGaugeEquivalentOn S.outerPart (A ∘ S.outer)
      fun q => liftForm (B q.2))
    (h0 : ∀ q ∈ S.outer.source, ∀ i : Fin 3, F.curvature A 0 i.succ (S.outer q) = 0 ∧
      F.covExtDeriv A a 0 i.succ (S.outer q) = 0)
    (h1 : ∀ q ∈ S.outer.source, q ∈ tubeBox S.tube (S.size 2) → ∀ i j,
      F.curvature A i j (S.outer q) = 0) :
    ∃ η : ℝ × N.Slice → ℍ[ℝ],
      (∀ q ∉ tubeBox S.tube (S.size 1), N.bundle.cylinder.IsSmoothAt η q ∧ (η q).re = 0 ∧
        N.bundle.cylinder.covForm (A ∘ S.outer) η q = a (S.outer q)) ∧
      MemLp ({q | S.size 1 < |q.1|}.indicator η) 2 N.frame.cylinder.volume := by
  have hid := h.isIdentification_outer
  obtain ⟨b, hb, hb'⟩ := exists_between (S.strictMono_size (show (0 : Fin 3) < 1 by decide))
  have h12 : S.size 1 < S.size 2 := S.strictMono_size (by decide)
  have hC : (interior (tubeBox S.tube b))ᶜ ⊆ S.outer.source :=
    S.source_outer ▸ compl_subset_compl.2 (S.isTube.tubeBox_subset_interior hb)
  obtain ⟨X, hX, hXA⟩ := QuaternionBundle.exists_isConnection_comp (F' := N.bundle.cylinder) hid hA
    isOpen_interior.isClosed_compl hC
  obtain ⟨x, hx, hxa⟩ := QuaternionBundle.exists_isConnection_comp (F' := N.bundle.cylinder) hid ha
    isOpen_interior.isClosed_compl hC
  have hbi {q} (hq : q ∉ tubeBox S.tube b) : q ∈ (interior (tubeBox S.tube b))ᶜ := fun h =>
    hq (interior_subset h)
  have hx' : MemLp ((tubeBox S.tube b)ᶜ.indicator x) 2 N.frame.cylinder.volume := by
    refine ((hid.toIsIdentification.memLp_indicator_comp ha').indicator
      (S.isTube.isCompact_tubeBox b).measurableSet.compl).ae_eq (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ tubeBox S.tube b
    · simp [hq]
    · simp [hq, hC (hbi hq), (hxa q (hbi hq)).eq_of_nhds]
  have h2 {q} (hq : q ∉ tubeBox S.tube b) (i j : Fin 4) :
      N.bundle.cylinder.curvature X i j q = F.curvature A i j (S.outer q) :=
    (QuaternionBundle.curvature_congr (hXA q (hbi hq)) i j).trans
      (QuaternionBundle.curvature_comp hid (hC (hbi hq)) (hA.1.isDiffAt _) i j)
  have h3 {q} (hq : q ∉ tubeBox S.tube b) (i j : Fin 4) :
      N.bundle.cylinder.covExtDeriv X x i j q = F.covExtDeriv A a i j (S.outer q) := by
    have h4 := hxa q (hbi hq)
    have h5 := hid.extDeriv_comp (hC (hbi hq)) (ha.1.isDiffAt _) i j
    rw [MetricBundle.extDeriv, ← MetricBundle.deriv_congr_of_eventuallyEq h4,
      ← MetricBundle.deriv_congr_of_eventuallyEq h4] at h5
    rw [QuaternionBundle.covExtDeriv, QuaternionBundle.covExtDeriv, (hXA q (hbi hq)).eq_of_nhds,
      h4.eq_of_nhds, ← h5]
    rfl
  obtain ⟨g, hg, hgA⟩ := hAB
  have hb1 {q} (hq : q ∉ tubeBox S.tube (S.size 1)) : q ∉ tubeBox S.tube b := fun h =>
    hq (tubeBox_mono hb'.le h)
  have hb2 {q} (hq : q ∉ tubeBox S.tube (S.size 2)) : q ∉ tubeBox S.tube b := fun h =>
    hq (tubeBox_mono (hb'.trans h12).le h)
  have hout {q} (hq : q ∉ tubeBox S.tube (S.size 2)) : q ∈ S.outerPart :=
    ⟨hC (hbi (hb2 hq)), fun p hp he => (S.outer_notMem hq (he ▸ S.inner.map_source hp)).elim⟩
  obtain ⟨η, hη, hηx, hη'⟩ := QuaternionBundle.exists_covForm_eq_of_curvature_eq_zero S.isTube
    (S.size_pos.trans hb) hb' h12 hX hx hx' (fun q hq i => ⟨(h2 hq 0 _).trans
      (h0 q (hC (hbi hq)) i).1, (h3 hq 0 _).trans (h0 q (hC (hbi hq)) i).2⟩)
    (fun q hq' hq i j => (h2 hq i j).trans (h1 q (hC (hbi hq)) hq' i j)) hB
    ⟨g, fun q hq => hg q (hout hq), fun q hq => (QuaternionBundle.gaugeTransform_apply_congr g
      (hXA q (hbi (hb2 hq))).eq_of_nhds).trans (hgA q (hout hq))⟩
  refine ⟨η, fun q hq => ⟨hη.isSmoothAt q, (hηx q hq).1, ?_⟩, hη'⟩
  refine Eq.trans ?_ ((hηx q hq).2.trans (hxa q (hbi (hb1 hq))).eq_of_nhds)
  exact PiLp.ext fun i => congrArg (fun b : FormSpace => _ + ⁅b i, η q⁆)
    (hXA q (hbi (hb1 hq))).eq_of_nhds.symm

end FurtherProofs.InstantonKnot
