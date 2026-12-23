/-
The value of a face where a vertex runs into a leg.
-/
import Canon.Lemmas.Jacobi.Invariance.MergedIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A vertex runs into a leg

The window of the face is the product of a shell of offsets and the configurations of the merged
places, and the kernel has integral one over the shell.

## Main results

* `Jacobi.Invariance.faceValue_legVertex`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Classical

noncomputable section

namespace Jacobi.Invariance

open Diagram
open Convergence renaming Space → Vec
open Convergence (Config)

/-- The kernel has integral one over the shell of radii between `1` and `e`. -/
theorem integral_vertexKernel_shell :
    ∫ x in {x : Vec | ‖x‖ ∈ Ioo 1 (Real.exp 1)}, Face.vertexKernel x = 1 := by
  have hm : MeasurableSet {x : Vec | ‖x‖ ∈ Ioo 1 (Real.exp 1)} :=
    measurableSet_Ioo.preimage measurable_norm
  rw [← integral_indicator hm]
  have he : {x : Vec | ‖x‖ ∈ Ioo 1 (Real.exp 1)}.indicator Face.vertexKernel =
      fun x => (Ioo 1 (Real.exp 1)).indicator (fun r : ℝ => (4 * Real.pi * r ^ 3)⁻¹) ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ ∈ Ioo 1 (Real.exp 1)
    · rw [indicator_of_mem hx, indicator_of_mem (by exact hx)]
      rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem (by exact hx)]
  rw [he, integral_fun_norm_addHaar, finrank_euclideanSpace_fin, measureReal_def,
    EuclideanSpace.volume_ball_fin_three]
  have hr : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) •
      (Ioo 1 (Real.exp 1)).indicator (fun r : ℝ => (4 * Real.pi * r ^ 3)⁻¹) r =
        (4 * Real.pi)⁻¹ := by
    rw [show (fun r : ℝ => r ^ (3 - 1) •
        (Ioo 1 (Real.exp 1)).indicator (fun r : ℝ => (4 * Real.pi * r ^ 3)⁻¹) r) =
          (Ioo 1 (Real.exp 1)).indicator fun r : ℝ => r ^ (3 - 1) • (4 * Real.pi * r ^ 3)⁻¹ from
        funext fun r => (indicator_smul_apply _ (fun r : ℝ => r ^ (3 - 1)) _ r).symm,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 fun r hr => mem_Ioi.2 (one_pos.trans hr.1),
      setIntegral_congr_fun measurableSet_Ioo (g := fun r => (4 * Real.pi)⁻¹ * r⁻¹)
        fun r hr => ?_, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Real.one_le_exp zero_le_one),
      integral_inv_of_pos one_pos (Real.exp_pos 1)]
    · simp
    · have : r ≠ 0 := (one_pos.trans hr.1).ne'
      simp only [smul_eq_mul]
      field_simp
  rw [hr]
  simp
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp

variable {t m : ℕ} (v : Fin (t + 1)) (l : Fin (m + 1))

/-- The offset of the vertex and the configuration without it. -/
def vertexSplit : Config (t + 1) (m + 1) ≃ᵐ Vec × Config t (m + 1) :=
  ((((MeasurableEquiv.refl (Fin (m + 1) → ℝ)).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ => Vec) v)).trans
      MeasurableEquiv.prodAssoc.symm).trans
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _))).trans
      MeasurableEquiv.prodAssoc

theorem vertexSplit_apply (c : Config (t + 1) (m + 1)) :
    vertexSplit v c = (c.2 v, dropVertex v c) := rfl

theorem measurePreserving_vertexSplit : MeasurePreserving (vertexSplit (m := m) v) :=
  ((((MeasurePreserving.id (volume : Measure (Fin (m + 1) → ℝ))).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (t + 1) => Vec) v)).trans
      (measurePreserving_prodAssoc volume volume volume).symm).trans
    ((Measure.measurePreserving_swap (μ := (volume : Measure (Fin (m + 1) → ℝ)))
      (ν := (volume : Measure Vec))).prod (MeasurePreserving.id _))).trans
      (measurePreserving_prodAssoc volume volume volume)

/-- The points of the face: a nonzero offset and distinct places. -/
theorem mem_domain_legVertex (γ : ℝ → Vec) (c : Config (t + 1) (m + 1)) :
    c ∈ (Face.legVertex v l).domain γ ↔
      c.2 v ≠ 0 ∧ Function.Injective (knotPosition γ (dropVertex v c)) := by
  set F := Face.legVertex v l
  have hv : Sum.inl v ∈ F.moving := (Face.mem_legVertex_moving v l).2 rfl
  have hl : Sum.inr l ∉ F.moving := fun h => Sum.inr_ne_inl ((Face.mem_legVertex_moving v l).1 h)
  set p : Fin (t + 1) ⊕ Fin (m + 1) → Fin t ⊕ Fin (m + 1) :=
    Sum.elim (Fin.insertNth (α := fun _ => Fin t ⊕ Fin (m + 1)) v (Sum.inr l) Sum.inl) Sum.inr
  have hp : ∀ a, F.collapsed γ c a = knotPosition γ (dropVertex v c) (p a) := fun a => by
    rcases a with x | a
    · rcases Fin.eq_self_or_eq_succAbove v x with rfl | ⟨x, rfl⟩
      · rw [Face.collapsed, if_pos (F.mem_moving.1 hv).1]
        simp [p, Face.basePoint, F, Face.legVertex, knotPosition, dropVertex_fst]
      · rw [Face.collapsed, if_neg (by simp [F, Face.mem_legVertex, Fin.succAbove_ne])]
        simp [p, knotPosition, dropVertex_snd]
    · by_cases ha : a = l
      · subst ha
        rw [Face.collapsed, if_pos (show Sum.inr a ∈ F.A from F.a_mem)]
        simp [p, Face.basePoint, F, Face.legVertex, knotPosition, dropVertex_fst]
      · rw [Face.collapsed, if_neg (by simp [F, Face.mem_legVertex, ha])]
        simp [p, knotPosition, dropVertex_fst]
  have hfib : ∀ a b, p a = p b → a = b ∨ a ∈ F.A ∧ b ∈ F.A := by
    rintro (x | a) (y | b) h
    · rcases Fin.eq_self_or_eq_succAbove v x with rfl | ⟨x', rfl⟩
      · rcases Fin.eq_self_or_eq_succAbove x y with rfl | ⟨y', rfl⟩ <;>
          simp_all [p, F, Face.mem_legVertex]
      · rcases Fin.eq_self_or_eq_succAbove v y with rfl | ⟨y', rfl⟩ <;>
          simp_all [p, F, Face.mem_legVertex]
    · rcases Fin.eq_self_or_eq_succAbove v x with rfl | ⟨x, rfl⟩ <;>
        simp_all [p, F, Face.mem_legVertex]
    · rcases Fin.eq_self_or_eq_succAbove v y with rfl | ⟨y, rfl⟩ <;>
        simp_all [p, F, Face.mem_legVertex]
    · exact Or.inl (congrArg Sum.inr (Sum.inr_injective h))
  constructor
  · rintro ⟨hs, hcol⟩
    refine ⟨fun h0 => ?_, fun a b hab => ?_⟩
    · refine Sum.inl_ne_inr (hs (F.mem_moving.1 hv).1 F.a_mem ?_)
      show F.screen γ c _ = F.screen γ c (Sum.inr l)
      simp [Face.screen, hv, hl, h0]
    · have hpl : ∀ a, p (Sum.map v.succAbove id a) = a := by rintro (x | a) <;> simp [p]
      have h := hcol (Sum.map v.succAbove id a) (Sum.map v.succAbove id b)
        (by rw [hp, hp, hpl, hpl, hab])
      rcases h with h | ⟨ha, hb⟩
      · exact (Sum.map_injective.2
          ⟨Fin.succAbove_right_injective, fun _ _ => id⟩) h
      · have hA : ∀ a, Sum.map v.succAbove id a ∈ F.A → a = Sum.inr l := by
          rintro (x | a) <;> simp [F, Face.mem_legVertex, Fin.succAbove_ne]
        rw [hA a ha, hA b hb]
  · rintro ⟨h0, hinj⟩
    refine ⟨?_, fun a b hab => hfib a b (hinj (by rw [← hp, ← hp, hab]))⟩
    intro a ha b hb h
    rcases (Face.mem_legVertex v l).1 ha with rfl | rfl <;>
      rcases (Face.mem_legVertex v l).1 hb with rfl | rfl <;>
      simp_all [Face.screen, F, Face.mem_legVertex_moving, eq_comm]

/-- The window: a shell of offsets and configurations of the merged places. -/
theorem window_legVertex (γ : ℝ → Vec) :
    (Face.legVertex v l).window γ (Face.vertexGauge v) =
      vertexSplit v ⁻¹' ({x | ‖x‖ ∈ Ioo 1 (Real.exp 1)} ×ˢ knotTupleDomain γ) := by
  ext c
  simp only [Face.window, mem_ofPred_eq, mem_domain_legVertex, mem_preimage, vertexSplit_apply,
    mem_prod, knotTupleDomain, dropVertex_fst, Face.mem_legVertex_moving, reduceCtorEq,
    not_false_eq_true, forall_const, Face.vertexGauge, mem_Ioo]
  constructor
  · rintro ⟨⟨h0, hi⟩, hθ, h1, h2⟩
    exact ⟨⟨(Real.log_pos_iff (norm_nonneg _)).1 h1,
      (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).1 h2⟩, hθ, hi⟩
  · rintro ⟨⟨h1, h2⟩, hθ, hi⟩
    have h0 : c.2 v ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
    exact ⟨⟨h0, hi⟩, hθ, Real.log_pos h1,
      (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 h2⟩

variable (q : Fin (m + 2)) {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀)

/-- **The value where a vertex runs into a leg is minus the integral on the merged places.** -/
theorem faceValue_legVertex (i : Fin 3) {R : Diagram (Fin t) (Fin (m + 2))} (hR : R.IsLoopFree)
    (hne : R.pair (Sum.inr (q - 1)) ≠ Sum.inr q) :
    faceValue V (stuDiagram v i q l R) (cyclicWeight (m + 1)) (Face.legVertex v l).A =
      -mergedIntegral q l V R := by
  set F := Face.legVertex v l
  have hv : Sum.inl v ∈ F.moving := (Face.mem_legVertex_moving v l).2 rfl
  have hρ : F.IsGauge (Γ.curve u₀) (Face.vertexGauge v) := by
    have h := Face.isGauge_screen (F := F) (Γ := Γ) (u₀ := u₀) hv
    convert h using 2 with c
    simp [Face.vertexGauge, Face.screen, hv]
  rw [faceValue_eq V ((isLoopFree_stuDiagram_iff v i q l R).2 ⟨hR, hne⟩)
    (isSectorWeight_cyclicWeight Γ u₀ (t + 1) (m + 1)) F hρ (F.hasWeight_cyclicFaceWeight _)
    (Face.isEdgeDirection_stuTails v q l i (isEdgeDirection_edgeTails R))]
  set G : Vec × Config t (m + 1) → ℝ := fun p =>
    Face.vertexKernel p.1 * (cyclicWeight (m + 1) p.2.1 *
      mergedForm q l V R (isEdgeDirection_edgeTails R) p.2)
  have hlegs : ∀ a b, Sum.inr a ∈ F.A → Sum.inr b ∈ F.A → a = b := fun a b ha hb => by
    simp [F, Face.mem_legVertex] at ha hb
    rw [ha, hb]
  rw [setIntegral_congr_fun (g := fun c => -G (vertexSplit v c))
      (Face.measurableSet_window (F.isOpen_domain Γ u₀) hρ) fun c hc => by
    rw [Face.cyclicFaceWeight_eq_of_legs_subsingleton hc.1 hlegs,
      Face.density_legVertex v q l V i R hne (isEdgeDirection_edgeTails R) c
        ((mem_domain_legVertex v l _ c).1 hc.1).1]
    simp only [G, vertexSplit_apply, dropVertex_fst]
    ring]
  rw [integral_neg, window_legVertex, (measurePreserving_vertexSplit v).setIntegral_preimage_emb
      (vertexSplit v).measurableEmbedding G, Measure.volume_eq_prod]
  simp only [G]
  rw [setIntegral_prod_mul Face.vertexKernel
    (fun z : Config t (m + 1) => cyclicWeight (m + 1) z.1 *
      mergedForm q l V R (isEdgeDirection_edgeTails R) z),
    integral_vertexKernel_shell, one_mul, mergedIntegral]

end Jacobi.Invariance
