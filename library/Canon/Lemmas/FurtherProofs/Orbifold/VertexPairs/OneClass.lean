/-
Closed three-orbifolds which are two cones and a collar have one flat connection.
-/
import Canon.Lemmas.Analysis.IncreasingEmbedding
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SimplyConnected
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidUnion
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverFourfold

/-!
# Two cones with a common collar

Two cones over the two-sphere with three cone points are glued along a collar.  Flat connections are
rigid over each of them and over the collar, so they are rigid over the closed three-orbifold.  Then
all flat connections are gauge equivalent and non-degenerate.

## Main results

* `FurtherProofs.WebHomology.Turnover.isRigidOver_collar`,
  `FurtherProofs.WebHomology.Turnover.isRigidOver_half`: collars and their ends.
* `FurtherProofs.WebHomology.Turnover.isRigidOver_univ`: two cones.
* `FurtherProofs.Orbifold.SliceDatum.isRegular_of_isRigidOver`,
  `FurtherProofs.Orbifold.SliceDatum.subsingleton_criticalClass`: **one class**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs

open Orbifold Orbifold.OrbifoldSpace

namespace WebHomology.Turnover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {TS : MetricFrame (𝓡 2) Turnover 2} {w : OpenPartialHomeomorph (ℝ × Turnover) X}
  (hw : w.source = univ) (hT : TS.cylinder.IsPositive T w) (hF : ∀ p : ℝ × Turnover,
    (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular → F.toMetricBundle.IsTwistedAt (w p))
include hw hT hF

/-- **Flat connections are rigid** over collars. -/
theorem isRigidOver_collar : F.IsRigidOver w.target := by
  have := simplyConnectedSpace_cover
  obtain ⟨T₁, F₁, -, h1⟩ := F.exists_carried hT.symm hw
  obtain ⟨T₂, F₂, h2, h3⟩ := QuaternionBundle.exists_isIdentification_of_agreesAlong h1.symm hw
  exact (isFourfold fun p hp => MetricBundle.IsCovered.isTwistedAt h2.symm (mem_univ p)
    (h1.symm.isCovered.isTwistedAt (hw ▸ mem_univ p) (hF p hp))).isRigidOver h3 hw

/-- They are rigid over the ends of collars. -/
theorem isRigidOver_half {c : ℝ} (hc : c * c = 1) (a : ℝ) :
    F.IsRigidOver (w '' {p | a < c * p.1}) := by
  have h0 (t : ℝ) : HasDerivAt (fun t => c * (a + Real.exp (c * t))) (Real.exp (c * t)) t := by
    refine ((((hasDerivAt_id t).const_mul c).exp.const_add a).const_mul c).congr_deriv ?_
    rw [id, mul_one, mul_left_comm, hc, mul_one]
  obtain ⟨σ, hσ, hσc, -, hσ'⟩ := exists_openPartialHomeomorph_of_deriv_pos
    (τ := fun t => c * (a + Real.exp (c * t))) (by fun_prop) fun t => (h0 t).deriv ▸ Real.exp_pos _
  have h1 := (MetricBundle.AgreesAlong.refl (MetricBundle.trivial TS ℝ)).prod (τ := σ)
    (hσc ▸ ContDiff.contDiffOn (by fun_prop)) hσ' fun t _ => hσc ▸ (h0 t).deriv ▸ Real.exp_pos _
  have hs : ((σ.prod (.refl Turnover)).trans w).source = univ :=
    eq_univ_of_forall fun p => ⟨⟨hσ ▸ mem_univ _, mem_univ _⟩, hw ▸ mem_univ _⟩
  convert isRigidOver_collar hs (h1.isPositive.trans hT) (fun p hp => hF (σ p.1, p.2) hp) using 1
  rw [← OpenPartialHomeomorph.image_source_eq_target, hs]
  ext x
  constructor
  · rintro ⟨⟨t, s⟩, ht, rfl⟩
    refine ⟨(c * Real.log (c * t - a), s), mem_univ _, congrArg w (Prod.ext ?_ rfl)⟩
    show σ (c * Real.log (c * t - a)) = t
    rw [hσc]
    beta_reduce
    rw [← mul_assoc, hc, one_mul, Real.exp_log (sub_pos.2 ht), add_sub_cancel, ← mul_assoc, hc,
      one_mul]
  · rintro ⟨⟨t, s⟩, -, rfl⟩
    refine ⟨(σ t, s), ?_, rfl⟩
    show a < c * σ t
    rw [hσc, ← mul_assoc, hc, one_mul]
    exact lt_add_of_pos_right a (Real.exp_pos _)

/-- **Flat connections are rigid** over two cones with a common collar. -/
theorem isRigidOver_univ {D : Bool → Set X} (hD : ∀ b, F.IsRigidOver (D b))
    (hwD : ∀ b p, w p ∈ D b ↔ 0 < cond b 1 (-1) * p.1) (hd : Disjoint (D false) (D true))
    (hU : ∀ x ∉ w.target, ∃ b, x ∈ D b) : F.IsRigidOver univ := by
  have h1 (b : Bool) : w.target ∩ D b = w '' {p | 0 < cond b 1 (-1) * p.1} := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨_, (hwD b _).1 ((w.right_inv hx).symm ▸ hx'), w.right_inv hx⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨w.map_source (hw ▸ mem_univ p), (hwD b p).2 hp⟩
  have h2 (b : Bool) : F.IsRigidOver (w.target ∩ D b) :=
    h1 b ▸ isRigidOver_half hw hT hF (by cases b <;> norm_num) 0
  convert ((isRigidOver_collar hw hT hF).union (hD true) (h2 true)).union (hD false) ?_ using 1
  · refine (eq_univ_of_forall fun x => ?_).symm
    by_cases hx : x ∈ w.target
    · exact .inl (.inl hx)
    · obtain ⟨b, hb⟩ := hU x hx
      cases b
      exacts [.inr hb, .inl (.inr hb)]
  · rw [union_inter_distrib_right, hd.symm.inter_eq, union_empty]
    exact h2 false

end WebHomology.Turnover

namespace Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : SliceDatum I} (h : N.bundle.IsRigidOver univ) (hN : N.term = 0)
include h hN

/-- **Rigid flat connections** are non-degenerate. -/
theorem isRegular_of_isRigidOver : N.term.IsRegular := by
  rw [hN]
  have hA' {A} (hA : (0 : SliceTerm N.bundle).IsCritical A) : N.bundle.IsFlatOver univ A :=
    (SliceTerm.isCritical_zero_iff.1 hA).imp_right fun h1 i j x _ => h1 i j x
  refine SliceTerm.isRegular_zero (fun A hA f hf h0 hfA => ?_) fun A hA a ha hd => ?_
  · obtain ⟨r, hr⟩ := h.exists_eq_const (hA' hA) fun x _ => ⟨hf.isSmoothAt x, congrFun hfA x⟩
    refine funext fun x => ?_
    have h1 := h0 x
    rw [hr x (mem_univ x), Quaternion.re_coe] at h1
    rw [hr x (mem_univ x), h1, Quaternion.coe_zero, Pi.zero_apply]
  · obtain ⟨f, hf⟩ := h.exists_covForm_eq (hA' hA) ha fun i j x _ => hd i j x
    exact ⟨f, MetricBundle.isSmooth_iff.2 fun x => (hf x (mem_univ x)).1,
      funext fun x => (hf x (mem_univ x)).2.2⟩

/-- **Rigid flat connections** form one class. -/
theorem subsingleton_criticalClass : Subsingleton N.CriticalClass := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | _ a
  induction b using Quotient.inductionOn with | _ b
  have hA (a : {A // N.term.IsCritical A}) : N.bundle.IsFlatOver univ a.1 :=
    (SliceTerm.isCritical_zero_iff.1 (hN ▸ a.2)).imp_right fun h1 i j x _ => h1 i j x
  obtain ⟨u, hu⟩ := h.exists_isTransformOver (hA a) (hA b)
  exact Quotient.sound ⟨u, ⟨MetricBundle.isSmooth_iff.2 fun x => (hu x (mem_univ x)).1,
    fun x => (hu x (mem_univ x)).2.1⟩, funext fun x => (hu x (mem_univ x)).2.2⟩

end Orbifold.SliceDatum

end FurtherProofs
