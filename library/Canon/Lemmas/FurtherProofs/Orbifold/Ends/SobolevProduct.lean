/-
Products of sections in the Sobolev norms of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Smooth
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Ends

/-!
# Products in Sobolev norms

In dimension four the sections of class `L²_1` lie in `L⁴`.  So the derivatives up to the order `m`
of a product of two sections are square integrable when the factors have `m + 1` square integrable
derivatives.  If one of these factors is bounded, then `m` derivatives suffice for the other one.

## Main results

* `FurtherProofs.Orbifold.IsParallelPairing.exists_eLpNorm_orderSize_le`
* `FurtherProofs.Orbifold.IsParallelPairing.exists_eLpNorm_orderSize_le_of_norm_le`
-/

open scoped ENNReal NNReal
open MeasureTheory Set

noncomputable section

universe u

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {τ : M → ℝ}

omit [I.Boundaryless] in
/-- The norm in `L⁴` by that of class `L²_1`. -/
private theorem eLpNorm_four_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : M → V} {C : ℝ≥0} (hf : F.IsSmooth f)
    (hτ : T.IsExhaustion τ) (hC : T.IsSobolevPiece univ C) (m : ℕ) :
    eLpNorm f 4 T.volume ≤ (2 * (C + 1) : ℝ≥0) * eLpNorm (F.orderSize (m + 1) f) 2 T.volume := by
  have h1 : eLpNorm f 2 T.volume ≤ eLpNorm (F.orderSize (m + 1) f) 2 T.volume :=
    eLpNorm_mono_enorm fun x => F.enorm_le_orderSize _ f x
  have h2 : eLpNorm (F.gradient f) 2 T.volume ≤ eLpNorm (F.orderSize (m + 1) f) 2 T.volume :=
    eLpNorm_mono_enorm fun x => (F.forms.enorm_le_orderSize m _ x).trans le_add_self
  refine (hf.eLpNorm_four_le_of_isExhaustion hτ hC).trans
    ((mul_le_mul' le_rfl (add_le_add h1 h2)).trans_eq ?_)
  push_cast
  ring

variable {V V' V'' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup V'']
  [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V''] {F : MetricBundle T V}
  {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}

omit [T2Space M] in
/-- One derivative more of a product. -/
private theorem IsParallelPairing.eLpNorm_orderSize_succ_le (hB : IsParallelPairing F F' F'' B)
    (m : ℕ) {f : M → V} {g : M → V'} (hf : F.IsSmooth f) (hg : F'.IsSmooth g) :
    eLpNorm (F''.orderSize (m + 1) fun x => B (f x) (g x)) 2 T.volume ≤
      eLpNorm (fun x => B (f x) (g x)) 2 T.volume +
        (eLpNorm (F''.forms.orderSize m fun x => InstantonKnot.mapForm n (B (f x))
            (F'.gradient g x)) 2 T.volume +
          eLpNorm (F''.forms.orderSize m fun x => InstantonKnot.mapForm n (B.flip (g x))
            (F.gradient f x)) 2 T.volume) := by
  have h1 : F''.gradient (fun y => B (f y) (g y)) = fun y =>
      InstantonKnot.mapForm n (B (f y)) (F'.gradient g y) +
        InstantonKnot.mapForm n (B.flip (g y)) (F.gradient f y) :=
    funext fun y => hB.gradient (hf.isDiffAt y) (hg.isDiffAt y)
  have h2 := hB.forms.isSmooth hf (MetricBundle.isSmooth_gradient hg)
  have h3 := hB.flip.forms.isSmooth hg (MetricBundle.isSmooth_gradient hf)
  refine (eLpNorm_mono_enorm fun x => ?_).trans ((eLpNorm_add_le
    (hB.isSmooth hf hg).stronglyMeasurable.enorm.aestronglyMeasurable
    ((MetricBundle.measurable_orderSize m h2).add
      (MetricBundle.measurable_orderSize m h3)).aestronglyMeasurable one_le_two).trans
    (add_le_add (eLpNorm_congr_enorm_ae (ae_of_all _ fun x => by simp)).le (eLpNorm_add_le
      (MetricBundle.measurable_orderSize m h2).aestronglyMeasurable
      (MetricBundle.measurable_orderSize m h3).aestronglyMeasurable one_le_two)))
  exact add_le_add_right ((congrArg (F''.forms.orderSize m · x) h1).trans_le
    (MetricBundle.orderSize_add_le m h2 h3 x)) _

omit [T2Space M] [I.Boundaryless] in
private theorem eLpNorm_gradient_le (m : ℕ) (f : M → V) :
    eLpNorm (F.forms.orderSize m (F.gradient f)) 2 T.volume ≤
      eLpNorm (F.orderSize (m + 1) f) 2 T.volume :=
  eLpNorm_mono_enorm fun _ => le_add_self

omit [T2Space M] [I.Boundaryless] in
private theorem eLpNorm_orderSize_le_succ (m : ℕ) (f : M → V) :
    eLpNorm (F.orderSize m f) 2 T.volume ≤ eLpNorm (F.orderSize (m + 1) f) 2 T.volume :=
  eLpNorm_mono_enorm fun _ => MetricBundle.orderSize_le_orderSize m.le_succ

/-- **Products in Sobolev norms.** -/
theorem IsParallelPairing.exists_eLpNorm_orderSize_le (hB : IsParallelPairing F F' F'' B)
    (hτ : T.IsExhaustion τ) {C : ℝ≥0} (hC : T.IsSobolevPiece univ C) (m : ℕ) :
    ∃ K : ℝ≥0, ∀ f g, F.IsSmooth f → F'.IsSmooth g →
      eLpNorm (F''.orderSize m fun x => B (f x) (g x)) 2 T.volume ≤
        K * (eLpNorm (F.orderSize (m + 1) f) 2 T.volume *
          eLpNorm (F'.orderSize (m + 1) g) 2 T.volume) := by
  have := SeibergWitten.holderTriple_four
  -- the product in square mean
  have h0 {V V' V'' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
      [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
      {F : MetricBundle T V} {F' : MetricBundle T V'} (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') {f : M → V}
      {g : M → V'} (hf : F.IsSmooth f) (hg : F'.IsSmooth g) (m : ℕ) :
      eLpNorm (fun x => B (f x) (g x)) 2 T.volume ≤
        (‖B.toContinuousBilinearMap‖₊ * (2 * (C + 1)) ^ 2 : ℝ≥0) *
          (eLpNorm (F.orderSize (m + 1) f) 2 T.volume *
            eLpNorm (F'.orderSize (m + 1) g) 2 T.volume) := by
    refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 4) (q := 4) (r := 2)
      hf.stronglyMeasurable.aestronglyMeasurable hg.stronglyMeasurable.aestronglyMeasurable
      (fun v w => B v w) ‖B.toContinuousBilinearMap‖₊ (ae_of_all _ fun x =>
        B.toContinuousBilinearMap.le_opNorm₂ (f x) (g x))).trans ?_
    refine (mul_le_mul' (mul_le_mul' le_rfl (eLpNorm_four_le hf hτ hC m))
      (eLpNorm_four_le hg hτ hC m)).trans_eq ?_
    push_cast
    ring
  induction m generalizing V V' V'' with
  | zero => exact ⟨_, fun f g hf hg => (eLpNorm_congr_enorm_ae (ae_of_all _ fun x => by simp
      [MetricBundle.orderSize_zero])).trans_le (h0 B hf hg 0)⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih hB.forms
    obtain ⟨L, hL⟩ := ih hB.flip.forms
    refine ⟨‖B.toContinuousBilinearMap‖₊ * (2 * (C + 1)) ^ 2 + (K + L), fun f g hf hg => ?_⟩
    have h1 := (hK f _ hf (MetricBundle.isSmooth_gradient hg)).trans (mul_le_mul' le_rfl
      (mul_le_mul' (eLpNorm_orderSize_le_succ _ f) (eLpNorm_gradient_le _ g)))
    have h2 := (hL g _ hg (MetricBundle.isSmooth_gradient hf)).trans (mul_le_mul' le_rfl
      (mul_le_mul' (eLpNorm_orderSize_le_succ _ g) (eLpNorm_gradient_le _ f)))
    refine (hB.eLpNorm_orderSize_succ_le m hf hg).trans
      ((add_le_add (h0 B hf hg (m + 1)) (add_le_add h1 h2)).trans_eq ?_)
    push_cast
    ring

/-- **Products with a bounded section** in Sobolev norms. -/
theorem IsParallelPairing.exists_eLpNorm_orderSize_le_of_norm_le
    (hB : IsParallelPairing F F' F'' B) (hτ : T.IsExhaustion τ) {C : ℝ≥0}
    (hC : T.IsSobolevPiece univ C) (m : ℕ) :
    ∃ K : ℝ≥0, ∀ (S : ℝ≥0) (f : M → V) (g : M → V'), F.IsSmooth f → F'.IsSmooth g →
      (∀ x, ‖f x‖₊ ≤ S) → eLpNorm (F''.orderSize m fun x => B (f x) (g x)) 2 T.volume ≤
        K * ((S + eLpNorm (F.orderSize (m + 1) f) 2 T.volume) *
          eLpNorm (F'.orderSize m g) 2 T.volume) := by
  -- the product in square mean
  have h0 {V V' V'' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
      [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
      {F' : MetricBundle T V'} (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') {S : ℝ≥0} {f : M → V} {g : M → V'}
      (hf : ∀ x, ‖f x‖₊ ≤ S) (m : ℕ) (s : ℝ≥0∞) : eLpNorm (fun x => B (f x) (g x)) 2 T.volume ≤
        ‖B.toContinuousBilinearMap‖₊ * ((S + s) * eLpNorm (F'.orderSize m g) 2 T.volume) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := ‖B.toContinuousBilinearMap‖₊ * S)
      (g := F'.orderSize m g) (ae_of_all _ fun x => ?_) 2).trans ?_
    · have h1 : ‖B (f x) (g x)‖₊ ≤ ‖B.toContinuousBilinearMap‖₊ * ‖f x‖₊ * ‖g x‖₊ :=
        B.toContinuousBilinearMap.le_opNorm₂ (f x) (g x)
      refine (ENNReal.coe_le_coe.2 h1).trans ?_
      rw [ENNReal.coe_mul]
      exact mul_le_mul' (ENNReal.coe_le_coe.2 (mul_le_mul' le_rfl (hf x)))
        (F'.enorm_le_orderSize m g x)
    · rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_self_add le_rfl)
  induction m generalizing V V' V'' with
  | zero => exact ⟨_, fun S f g hf hg hS => (eLpNorm_congr_enorm_ae (ae_of_all _ fun x => by simp
      [MetricBundle.orderSize_zero])).trans_le (h0 B hS 0 _)⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih hB.forms
    obtain ⟨L, hL⟩ := hB.flip.forms.exists_eLpNorm_orderSize_le hτ hC m
    refine ⟨‖B.toContinuousBilinearMap‖₊ + (K + L), fun S f g hf hg hS => ?_⟩
    have h1 := (hK S f _ hf (MetricBundle.isSmooth_gradient hg) hS).trans (mul_le_mul' le_rfl
      (mul_le_mul' (add_le_add_right (eLpNorm_orderSize_le_succ _ f) _) (eLpNorm_gradient_le _ g)))
    have h2 := (hL g _ hg (MetricBundle.isSmooth_gradient hf)).trans (mul_le_mul' le_rfl
      (mul_le_mul' le_rfl ((eLpNorm_gradient_le _ f).trans (le_add_self (b := (S : ℝ≥0∞))))))
    refine (hB.eLpNorm_orderSize_succ_le m hf hg).trans ((add_le_add (h0 (F' := F') B hS (m + 1)
      (eLpNorm (F.orderSize (m + 2) f) 2 T.volume)) (add_le_add h1 h2)).trans_eq ?_)
    push_cast
    ring

end FurtherProofs.Orbifold
