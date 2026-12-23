/-
Functions on the cylinder that decay at a given rate, as elements of Banach spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CylinderSpace
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.UniformLimit
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming
import Canon.Lemmas.FloerApplications.Taubes.Surface.Vanishing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# Decaying functions on the cylinder

The functions on which the operators of ends act decay exponentially as `s → ∞` and grow less than
every exponential as `s → -∞`.  Their products with an exponential of small rate tend to zero at
both ends, and so lie in the Banach spaces of functions on the cylinder.

## Main definitions

* `FarFloer.Taubes.decayingFields δ`: the functions that decay at the rate `δ`.
* `FarFloer.Taubes.weightedFields`: their products with an exponential.

## Main results

* `FarFloer.Taubes.isPeriodicField_of_mem_fields`: fields with smooth right-hand sides are smooth.
-/

open Filter Set Topology
open FurtherProofs.InstantonKnot (WeakSpaces)
open scoped ContDiff

noncomputable section

namespace FarFloer.Taubes

variable {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {f g : CylinderField} {r δ : ℝ}

/-- A field is the limit of smooth functions together with their images. -/
theorem exists_seq_of_mem_cylinderSpace_fields (hS : IsCylinderPotential S)
    (w : cylinderSpace.fields) : ∃ f : ℕ → CylinderField, (∀ n, IsPeriodicField (f n)) ∧
      TendstoUniformly (fun n (q : ℝ × ℝ) => f n q.1 q.2) (fun q => w.1.1 q) atTop ∧
        TendstoUniformly (fun n (q : ℝ × ℝ) => cylinderOperator S (f n) q.1 q.2)
          (fun q => (cylinderSpace.operator hS.toPotential w).1 q) atTop := by
  obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.1 (TestSpace.denseRange_graph w)
  choose f hf using hx
  obtain rfl : (fun n => (⟨cylinderSpace.graph (f n), TestSpace.graph_mem _⟩ :
    cylinderSpace.fields)) = x := funext hf
  exact ⟨fun n s t => (f n).1 (s, t), fun n => (f n).2.1,
    BoundedMap.tendsto_iff.1 (((continuous_fst.comp continuous_subtype_val).tendsto w).comp hxw),
    BoundedMap.tendsto_iff.1 (((continuous_subtype_val.comp
      (cylinderSpace.operator hS.toPotential).continuous).tendsto w).comp hxw)⟩

/-- **A field is determined by its function.** -/
theorem injective_cylinderSpace_incl : Function.Injective cylinderSpace.incl := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h0 : IsCylinderPotential fun _ _ => 0 :=
    ⟨contDiff_const, fun _ _ => rfl, 0, fun _ => norm_zero.le⟩
  obtain ⟨f, h1, h2, h3⟩ := exists_seq_of_mem_cylinderSpace_fields h0 w
  have h4 (q : ℝ × ℝ) : w.1.1 q = 0 := congrArg (fun g : cylinderSpace.values => g.1 q) hw
  refine Subtype.ext (Prod.ext (BoundedMap.ext h4) (BoundedMap.ext fun q => ?_))
  have h5 := cylinderOperator_eq_of_tendstoUniformlyOn isOpen_univ h0.smooth.contDiffOn
    (fun n => (h1 n).smooth.contDiffOn) (g := fun _ _ => 0) (h2.tendstoUniformlyOn.congr_right
      fun q _ => h4 q) (h := fun s t => w.1.2 (s, t)) (h3.tendstoUniformlyOn.congr_right
        fun q _ => add_zero _) contDiffOn_const q (mem_univ q)
  exact h5.symm.trans (by simp [cylinderOperator])

/-- **Fields with smooth right-hand sides** are smooth solutions. -/
theorem isPeriodicField_of_mem_fields (hS : IsCylinderPotential S) {w : cylinderSpace.fields}
    (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2)
    (hw : ∀ q, (cylinderSpace.operator hS.toPotential w).1 q = g q.1 q.2) :
    IsPeriodicField (fun s t => w.1.1 (s, t)) ∧
      cylinderOperator S (fun s t => w.1.1 (s, t)) = g := by
  obtain ⟨f, h1, h2, h3⟩ := exists_seq_of_mem_cylinderSpace_fields hS w
  have h4 := contDiffOn_of_tendstoUniformlyOn isOpen_univ hS.smooth.contDiffOn
    (fun n => (h1 n).smooth.contDiffOn) (g := fun s t => w.1.1 (s, t)) h2.tendstoUniformlyOn
      (h3.tendstoUniformlyOn.congr_right fun q _ => hw q) hg.contDiffOn
  refine ⟨⟨contDiffOn_univ.1 h4.1, fun s t => ?_⟩, funext₂ fun s t => h4.2 (s, t) (mem_univ _)⟩
  exact tendsto_nhds_unique (h2.tendsto_at (s, t + 1)) ((h2.tendsto_at (s, t)).congr fun n =>
    ((h1 n).periodic s t).symm)

/-- **Functions that tend to zero** at both ends are values. -/
theorem mem_cylinderSpace_values {w : Bounded (ℝ × ℝ)} (hw : IsPeriodicField fun s t => w (s, t))
    (h : Tendsto w cylinderEnds (𝓝 0)) : w ∈ cylinderSpace.values := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_slowCutoff
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := tendsto_cylinderEnds.1 h (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  obtain ⟨C, hC⟩ := hφ1 n
  refine ⟨_, ⟨⟨fun q => (φ n q.1 : ℂ) * w q, GaugeAnalysis.isPeriodicField_axis_mul (hφ n) hw, C,
    fun s t hs => by simp [hC s hs]⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine ((BoundedMap.norm_le (half_pos hε).le).2 fun q => ?_).trans_lt (half_lt_self hε)
  change ‖w q - φ n q.1 * w q‖ ≤ ε / 2
  have h2 := (hφ0 n q.1).1
  rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 h2.2)]
  rcases le_total (n : ℝ) |q.1| with h3 | h3
  · exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 h2.1)).trans
      (hR q.1 q.2 (hn.trans h3))
  · rw [(hφ0 n q.1).2.1 h3, sub_self, zero_mul]
    exact (half_pos hε).le

/-- The functions on the cylinder that decay at the rate `δ`. -/
def decayingFields (δ : ℝ) : Submodule ℝ CylinderField where
  carrier := {f | IsPeriodicField f ∧
    ∀ a ∈ Ioc 0 δ, ∃ C : ℝ, ∀ s t, ‖f s t‖ ≤ C * Real.exp (-a * s)}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun a ha => by
    obtain ⟨C, hC⟩ := hf.2 a ha
    obtain ⟨D, hD⟩ := hg.2 a ha
    exact ⟨C + D, fun s t => (norm_add_le _ _).trans
      ((add_le_add (hC s t) (hD s t)).trans_eq (add_mul _ _ _).symm)⟩⟩
  zero_mem' := ⟨⟨contDiff_const, fun _ _ => rfl⟩, fun _ _ => ⟨0, fun _ _ => by simp⟩⟩
  smul_mem' c f hf := ⟨hf.1.const_mul c, fun a ha => by
    obtain ⟨C, hC⟩ := hf.2 a ha
    refine ⟨|c| * C, fun s t => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC s t) (abs_nonneg c)⟩

/-- Functions of compact support decay at all rates. -/
theorem mem_decayingFields_of_forall_eq_zero (hf : IsPeriodicField f) {R : ℝ}
    (h : ∀ s t, R < |s| → f s t = 0) : f ∈ decayingFields δ := by
  obtain ⟨B, hB⟩ := hf.exists_bound R
  refine ⟨hf, fun a ha => ⟨|B| * Real.exp (a * R), fun s t => ?_⟩⟩
  rcases le_or_gt |s| R with hs | hs
  · refine ((hB s t hs).trans (le_abs_self B)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (abs_nonneg B) (Real.one_le_exp ?_)
    nlinarith [le_abs_self s, ha.1]
  · rw [h s t hs, norm_zero]
    positivity

theorem monotone_decayingFields {δ' : ℝ} (h : δ' ≤ δ) : decayingFields δ ≤ decayingFields δ' :=
  fun _ hf => ⟨hf.1, fun a ha => hf.2 a ⟨ha.1, ha.2.trans h⟩⟩

theorem decayingFields_le (hδ : 0 < δ) : decayingFields δ ≤ cylinderSubmodule :=
  fun _ hf => mem_cylinderFields hf.1 hδ fun a ha h => hf.2 a ⟨ha, h⟩

theorem exists_mem_decayingFields (hf : f ∈ cylinderFields) : ∃ δ > 0, f ∈ decayingFields δ := by
  obtain ⟨δ, hδ, h⟩ := exists_exp_bound hf
  exact ⟨δ, hδ, isPeriodicField_of_mem hf, fun a ha => h a ha.1 ha.2⟩

end FarFloer.Taubes
