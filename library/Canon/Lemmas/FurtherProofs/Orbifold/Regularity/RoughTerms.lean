/-
The terms of perturbations at forms which are square integrable on compact sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.LocalLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Approximation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Powers

/-!
# Terms of perturbations at forms of low regularity

The term of a perturbation varies on a compact set at most as much as the connection on a larger
one, in square mean.  So it is defined for forms which are square integrable on compact sets, as the
limit of the terms of smooth connections.  It has as many derivatives as the form.

## Main definition

* `FurtherProofs.Orbifold.Perturbation.IsTerm P a κ`: the section `κ` is the term at `a`.

## Main results

* `FurtherProofs.Orbifold.Perturbation.exists_eLpNorm_sub_le`: the term is local and depends
  continuously on the form.
* `FurtherProofs.Orbifold.Perturbation.exists_isTerm`: every limit of connections has a term.
* `FurtherProofs.Orbifold.Perturbation.IsTerm.memLoc`: it has as many derivatives as the
  form.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.InstantonKnot
  (ae_mem_of_convergesInMean exists_convergesLocally imaginary valuesIn)
open FurtherProofs.PropertyP (ConvergesLocally FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Perturbation

open OrbifoldSpace

section Mean

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] {ν : Measure X} {u v : ℕ → X → V}
  {f g : X → V}

/-- Bounds of the differences of two sequences pass to the limit. -/
private theorem tendsto_eLpNorm_sub [NormedSpace ℝ V] (hu : ConvergesInMean 2 ν u f)
    (hv : ConvergesInMean 2 ν v g) :
    Tendsto (fun n => eLpNorm (u n - v n) 2 ν) atTop (𝓝 (eLpNorm (f - g) 2 ν)) := by
  have h := (hu.add (hv.clm (-ContinuousLinearMap.id ℝ V))).congr
    (fun n => ae_of_all _ fun x => (sub_eq_add_neg (u n x) (v n x)).symm)
    (ae_of_all _ fun x => (sub_eq_add_neg (f x) (g x)).symm)
  have h1 := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h.1 _ h.2.1).2 h.2.2).enorm
  simp only [Lp.enorm_toLp] at h1
  exact h1

end Mean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {P : Perturbation F} {A B a b κ η : X → FormSpace} {K : Set X}

/-- The variation of the term of a perturbation. -/
theorem enorm_toFun_sub_le (hA : F.IsConnection A) (hB : F.IsConnection B) (x : X) :
    ‖P.toFun A x - P.toFun B x‖ₑ ≤ P.majorant.toFun (fun y => ‖A y - B y‖ₑ) x := by
  have h := P.enorm_mul_sub_le x hB hA QuaternionBundle.isSmooth_one
  simp only [QuaternionBundle.deriv_one, one_mul, mul_one, zero_add] at h
  refine le_trans (le_of_eq rfl) (h.trans (le_of_eq ?_))
  refine congrArg (fun f => P.majorant.toFun f x) (funext fun y => ?_)
  rw [← enorm_neg]
  refine congrArg enorm (PiLp.ext fun i => ?_)
  simp

/-- The section `κ` is the term of the perturbation at the form `a`: connections which tend to `a`
in square mean on compact sets have terms which tend to `κ`. -/
def IsTerm (P : Perturbation F) (a κ : X → FormSpace) : Prop :=
  ∃ B : ℕ → X → FormSpace, (∀ n, F.IsConnection (B n)) ∧ ConvergesLocally 2 T.volume B a ∧
    ConvergesLocally 2 T.volume (fun n => P.toFun (B n)) κ

variable [T2Space X]

/-- The term varies on a compact set at most as much as the connection on a larger one. -/
private theorem exists_eLpNorm_toFun_sub_le (P : Perturbation F) (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ A B, F.IsConnection A → F.IsConnection B →
      eLpNorm (P.toFun A - P.toFun B) 2 (T.volume.restrict K) ≤
        P.majorant.bound * eLpNorm (A - B) 2 (T.volume.restrict L) := by
  obtain ⟨L, hL, hLK⟩ := P.exists_isCompact hK
  refine ⟨L, hL, fun A B hA hB => ?_⟩
  set f : X → ℝ≥0∞ := L.indicator fun y => ‖A y - B y‖ₑ
  have hf : Measurable f := ((hA.1.stronglyMeasurable.sub hB.1.stronglyMeasurable).enorm).indicator
    hL.measurableSet
  have h1 : ∀ x ∈ K, ‖(P.toFun A - P.toFun B) x‖ₑ ≤ ‖P.majorant.toFun f x‖ₑ := fun x hx => by
    rw [enorm_eq_self, hLK f _ eqOn_indicator hx]
    exact enorm_toFun_sub_le hA hB x
  calc eLpNorm (P.toFun A - P.toFun B) 2 (T.volume.restrict K)
      ≤ eLpNorm (P.majorant.toFun f) 2 (T.volume.restrict K) :=
        eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem hK.measurableSet h1)
    _ ≤ eLpNorm (P.majorant.toFun f) 2 T.volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ P.majorant.bound * eLpNorm f 2 T.volume := P.majorant.eLpNorm_le hf one_le_two
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet, ← eLpNorm_enorm (A - B)]
      rfl

/-- **Continuity and locality**: the terms at two forms differ on a compact set at most as much as
the forms on a larger one. -/
theorem exists_eLpNorm_sub_le (P : Perturbation F) (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ a b κ η, P.IsTerm a κ → P.IsTerm b η →
      eLpNorm (κ - η) 2 (T.volume.restrict K) ≤
        P.majorant.bound * eLpNorm (a - b) 2 (T.volume.restrict L) := by
  obtain ⟨L, hL, h⟩ := P.exists_eLpNorm_toFun_sub_le hK
  refine ⟨L, hL, fun a b κ η ⟨A, hA, hAa, hAκ⟩ ⟨B, hB, hBb, hBη⟩ => ?_⟩
  exact le_of_tendsto_of_tendsto' (tendsto_eLpNorm_sub (hAκ K hK) (hBη K hK))
    (ENNReal.Tendsto.const_mul (tendsto_eLpNorm_sub (hAa L hL) (hBb L hL))
      (Or.inr ENNReal.coe_ne_top)) fun n => h _ _ (hA n) (hB n)

variable [I.Boundaryless]

/-- **Existence**: if connections converge in square mean on compact sets, so do their terms. -/
theorem exists_isTerm (P : Perturbation F) {B : ℕ → X → FormSpace}
    (hB : ∀ n, F.IsConnection (B n)) (h : ConvergesLocally 2 T.volume B a) :
    ∃ κ, P.IsTerm a κ := by
  have := locallyCompactSpace_quotient I X
  have := sigmaCompactSpace_quotient I X
  have key (K : Set X) (hK : IsCompact K) : Tendsto (fun p : ℕ × ℕ =>
      eLpNorm (P.toFun (B p.1) - P.toFun (B p.2)) 2 (T.volume.restrict K)) atTop (𝓝 0) := by
    obtain ⟨L, hL, hLK⟩ := P.exists_eLpNorm_toFun_sub_le hK
    have h1 := (h L hL).2.2
    have h2 := ENNReal.Tendsto.const_mul (a := P.majorant.bound)
      ((h1.comp tendsto_fst).add (h1.comp tendsto_snd)) (Or.inr ENNReal.coe_ne_top)
    rw [prod_atTop_atTop_eq, add_zero, mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun p => (hLK _ _ (hB p.1) (hB p.2)).trans (mul_le_mul' le_rfl ?_)
    have h3 (n : ℕ) := (((h L hL).1 n).sub (h L hL).2.1).1
    rw [← sub_sub_sub_cancel_right (B p.1) (B p.2) a]
    exact eLpNorm_sub_le (h3 _) (h3 _) one_le_two
  obtain ⟨κ, hκ⟩ := exists_convergesLocally (fun K hK n =>
    (P.isSmooth (hB n)).memLp_restrict 2 hK) key
  exact ⟨κ, B, hB, h, hκ⟩

/-- **The term at a connection.** -/
theorem isTerm_toFun (hA : F.IsConnection A) : P.IsTerm A (P.toFun A) :=
  ⟨fun _ => A, fun _ => hA, fun _ hK => .const (hA.1.memLp_restrict 2 hK),
    fun _ hK => .const ((P.isSmooth hA).memLp_restrict 2 hK)⟩

namespace IsTerm

omit [T2Space X] [I.Boundaryless] in
/-- Forms which are almost everywhere equal have the same terms. -/
theorem congr_ae (h : P.IsTerm a κ) (ha : a =ᵐ[T.volume] b) (hκ : κ =ᵐ[T.volume] η) :
    P.IsTerm b η := by
  obtain ⟨B, hB, h1, h2⟩ := h
  exact ⟨B, hB, fun K hK => (h1 K hK).congr (fun _ => ae_eq_refl _) (ae_restrict_of_ae ha),
    fun K hK => (h2 K hK).congr (fun _ => ae_eq_refl _) (ae_restrict_of_ae hκ)⟩

omit [T2Space X] [I.Boundaryless] in
/-- The form has imaginary values. -/
theorem ae_mem (h : P.IsTerm a κ) :
    ∀ᵐ x ∂T.volume, a x ∈ valuesIn 4 imaginary := by
  have := sigmaCompactSpace_quotient I X
  obtain ⟨B, hB, h, -⟩ := h
  have h1 := (ae_restrict_iUnion_iff (compactCovering X) fun x => a x ∈ valuesIn 4 imaginary).2
    fun n => ae_mem_of_convergesInMean two_ne_zero (h _ (isCompact_compactCovering X n))
      (Submodule.closed_of_finiteDimensional _) fun k => (hB k).2
  rwa [iUnion_compactCovering, Measure.restrict_univ] at h1

omit [I.Boundaryless] in
/-- **The term is determined.** -/
theorem ae_eq (h : P.IsTerm a κ) (h' : P.IsTerm a η) :
    κ =ᵐ[T.volume] η := by
  have := sigmaCompactSpace_quotient I X
  have key (K : Set X) (hK : IsCompact K) : ∀ᵐ x ∂T.volume.restrict K, κ x = η x := by
    obtain ⟨L, -, hL⟩ := P.exists_eLpNorm_sub_le hK
    have h1 := hL a a κ η h h'
    obtain ⟨B, -, -, h2⟩ := h
    obtain ⟨B', -, -, h2'⟩ := h'
    rw [sub_self, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff
      ((h2 K hK).2.1.sub (h2' K hK).2.1).1 two_ne_zero] at h1
    exact h1.mono fun x hx => sub_eq_zero.1 hx
  have h1 := (ae_restrict_iUnion_iff (compactCovering X) fun x => κ x = η x).2 fun n =>
    key _ (isCompact_compactCovering X n)
  rwa [iUnion_compactCovering, Measure.restrict_univ] at h1

end IsTerm

omit [T2Space X] in
/-- **Terms are bounded in `L²_m`** on compact sets, for connections with supports in one compact
set which are bounded in `L²_m`. -/
theorem exists_eLpNorm_orderSize_toFun_le (P : Perturbation F) (hE : finrank ℝ E = 4) (m : ℕ)
    {S : Set X} (hS : IsCompact S) (hK : IsCompact K) (B : ℝ≥0) : ∃ D : ℝ≥0, ∀ A,
      F.IsConnection A → tsupport A ⊆ S → eLpNorm (F.forms.orderSize m A) 2 T.volume ≤ B →
        eLpNorm (F.values.orderSize m (P.toFun A)) 2 (T.volume.restrict K) ≤ D := by
  obtain ⟨C, hC⟩ := P.orderSize_le m
  set Q := {A : X → FormSpace // F.IsConnection A ∧ tsupport A ⊆ S ∧
    eLpNorm (F.forms.orderSize m A) 2 T.volume ≤ B}
  have h (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) : ∃ D : ℝ≥0, ∀ A : Q,
      eLpNorm (F.forms.orderSize i A.1) (2 * ENNReal.ofReal (m / i)) T.volume ≤ D := by
    obtain ⟨D, hD⟩ := F.forms.exists_eLpNorm_orderSize_le (K' := univ) hE hS (by simp) hi him
    refine ⟨D * B, fun A => ?_⟩
    have h0 : Function.support (F.forms.orderSize i A.1) ⊆ S := fun x hx => by_contra fun h => hx
      (MetricBundle.orderSize_eq_zero_of_notMem_tsupport i fun h' => h (A.2.2.1 h'))
    rw [← eLpNorm_restrict_eq_of_support_subset h0, ENNReal.coe_mul]
    refine (hD A.1 A.2.1.1).trans (mul_le_mul' le_rfl ?_)
    rw [Measure.restrict_univ]
    exact A.2.2.2
  obtain ⟨D, hD⟩ := P.majorant.exists_eLpNorm_le (g := fun i (A : Q) => F.forms.orderSize i A.1)
    hK.measure_ne_top (fun i A => MetricBundle.measurable_orderSize i A.2.1.1) h
    fun A x R => hC A.1 x R A.2.1
  exact ⟨D, fun A hA hS hB => hD ⟨A, hA, hS, hB⟩⟩

/-- **Perturbations keep the Sobolev classes.** -/
theorem IsTerm.memLoc (hE : finrank ℝ E = 4) (h : P.IsTerm a κ) {m : ℕ} (ha : F.forms.MemLoc m a) :
    F.values.MemLoc m κ := by
  -- the projection to the forms with imaginary values
  have hi := F.isInvariant_imaginary.forms
  set V₀ := valuesIn 4 imaginary
  set π : FormSpace →L[ℝ] V₀ := V₀.orthogonalProjectionOnto
  have hb : (MetricBundle.restrict hi).MemLoc m fun x => π (a x) :=
    (MetricBundle.isParallel_projection hi).memLoc ha
  have hκ : P.IsTerm (fun x => (π (a x) : FormSpace)) κ :=
    h.congr_ae (h.ae_mem.mono fun x hx => (V₀.starProjection_eq_self_iff.2 hx).symm) (ae_eq_refl _)
  obtain ⟨A, -, -, hlκ⟩ := h
  refine MetricBundle.memLoc_of_forall_exists_seq fun K hK => ?_
  obtain ⟨L, hL, hLK⟩ := P.exists_eLpNorm_sub_le hK
  obtain ⟨S, w, C, hS, hw, hwS, hC, hlim⟩ := hb.exists_seq hL
  have hB (n : ℕ) : F.IsConnection fun x => (w n x : FormSpace) :=
    ⟨(MetricBundle.isSmooth_restrict hi).1 (hw n), fun x => (w n x).2⟩
  obtain ⟨D, hD⟩ := P.exists_eLpNorm_orderSize_toFun_le hE m hS hK C
  refine ⟨fun n => P.toFun fun x => (w n x : FormSpace), D, fun n => P.isSmooth (hB n),
    fun n => hD _ (hB n) ?_ ?_, fun n => (P.isSmooth (hB n)).memLp_restrict 2 hK, (hlκ K hK).2.1,
    ?_⟩
  · exact (tsupport_comp_subset (g := fun p : V₀ => (p : FormSpace)) rfl (w n)).trans (hwS n)
  · exact (eLpNorm_mono_enorm fun x => (MetricBundle.isParallel_subtype hi).orderSize_le
      (fun p => le_rfl) m (hw n) x).trans (hC n)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => P.majorant.bound * eLpNorm (w n - fun x => π (a x)) 2 (T.volume.restrict L))
      (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top))
      (fun _ => zero_le) fun n => ?_
    exact hLK _ _ _ _ (isTerm_toFun (hB n)) hκ

end FurtherProofs.Orbifold.Perturbation
