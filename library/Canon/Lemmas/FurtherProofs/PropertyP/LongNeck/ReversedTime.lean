/-
Connections on a cylinder with the time reversed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.ReversedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ProductNeck
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Steep
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietSlices

/-!
# The time reversed

The cylinder over a three-manifold with the opposite frame is the cylinder over the three-manifold
with the time reversed.  So a quiet system of flat connections is also one for the opposite frame,
and the levels of flat connections change their signs.

## Main definitions

* `FurtherProofs.PropertyP.reverseForm c B`: the form `B` with the time reversed.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.neg`: quiet systems for the opposite frame.
* `FurtherProofs.PropertyP.SliceTerm.IsSteep.neg`: levels for the opposite frame.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {hf' : IsLocalFrameOn J E ∞ (fun i y => -f i y) univ} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {c t : ℝ}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {O : Set ℝ}

/-- The form `B` on a cylinder in the opposite frame, with the time reversed. -/
def reverseForm (c : ℝ) (B : Fin 4 → ℝ × N → ℍ[ℝ]) (k : Fin 4) (p : ℝ × N) : ℍ[ℝ] :=
  -B k (reverseNeck N c p)

omit [TopologicalSpace N] in
/-- The slices with the time reversed. -/
theorem timeSlice_reverseForm (c t : ℝ) (B : Fin 4 → ℝ × N → ℍ[ℝ]) :
    timeSlice (reverseForm c B) (c - t) = -timeSlice B t :=
  funext fun i => funext fun y =>
    congrArg (fun s => -B i.succ (s, y)) (sub_sub_cancel c t)

namespace IsConnectionOver

omit [FiniteDimensional ℝ E] [IsManifold J ∞ N] in
/-- Connections with the time reversed. -/
theorem reverseForm (hB : IsConnectionOver J q O B) (c : ℝ) :
    IsConnectionOver J q ((c - ·) ⁻¹' O) (reverseForm c B) where
  contMDiffAt i p hp := ((hB.contMDiffAt i (reverseNeck N c p) hp).comp p
    (contMDiff_reverseNeck c p)).neg
  re_eq_zero i p hp := by
    rw [PropertyP.reverseForm, Quaternion.re_neg, hB.re_eq_zero i (reverseNeck N c p) hp, neg_zero]
  smul i g t y ht := by
    simp only [PropertyP.reverseForm, reverseNeck, hB.smul i g _ y ht, mul_neg, neg_mul]

variable (hf hf')

/-- **The curvature** with the time reversed. -/
theorem curvature_reverseForm (hB : IsConnectionOver J q O B) (ht : t ∈ O) (i k : Fin 4) (y : N) :
    curvature (isLocalFrameOn_cylinderFrame hf) (PropertyP.reverseForm c B) i k (c - t, y) =
      curvature (isLocalFrameOn_cylinderFrame hf') B i k (t, y) := by
  have := FiniteDimensional.complete ℝ E
  have h1 : reverseNeck N c (c - t, y) = (t, y) := Prod.ext (sub_sub_cancel c t) rfl
  rw [← curvature_neg_frame (isLocalFrameOn_cylinderFrame hf')
    (isLocalFrameOn_neg_fun (isLocalFrameOn_cylinderFrame hf')), ← h1]
  refine curvature_eq_of_mfderiv (A := -B) (Φ := reverseNeck N c) _ _ (contMDiff_reverseNeck c)
    (fun p k => mfderiv_reverseNeck_cylinderFrame c p k) (fun k => ?_) i k
  rw [h1]
  exact ((hB.contMDiffAt k (t, y) ht).mdifferentiableAt (by simp)).neg

/-- The energy with the time reversed. -/
theorem energyDensity_reverseForm (hB : IsConnectionOver J q O B) (ht : t ∈ O) (y : N) :
    energyDensity (isLocalFrameOn_cylinderFrame hf) (PropertyP.reverseForm c B) (c - t, y) =
      energyDensity (isLocalFrameOn_cylinderFrame hf') B (t, y) := by
  simp only [energyDensity, hB.curvature_reverseForm hf hf' ht]

/-- The charge with the time reversed. -/
theorem chargeDensity_reverseForm (hB : IsConnectionOver J q O B) (ht : t ∈ O) (y : N) :
    chargeDensity (isLocalFrameOn_cylinderFrame hf) (PropertyP.reverseForm c B) (c - t, y) =
      chargeDensity (isLocalFrameOn_cylinderFrame hf') B (t, y) := by
  simp only [chargeDensity, hB.curvature_reverseForm hf hf' ht]

end IsConnectionOver

/-- **Slices close to a constant path** with the time reversed. -/
theorem IsQuietSlice.of_reverseForm {w : ℝ → N → ℍ[ℝ]} {x : Fin 3 → N → ℍ[ℝ]} {r : ℝ}
    (h : IsQuietSlice hf (reverseForm c B) w x (c - t) r) (hB : IsConnectionOver J q O B)
    (ht : t ∈ O) : IsQuietSlice hf' B (fun s => w (c - s)) (-x) t r where
  hasDerivAt y := by
    have h1 : reverseForm c B 0 (c - t, y) = -B 0 (t, y) :=
      congrArg (fun s => -B 0 (s, y)) (sub_sub_cancel c t)
    have h2 := (h.hasDerivAt y).comp_const_sub
    rwa [h1, neg_neg, ← neg_mul] at h2
  norm_sub_le i y := by
    have h1 := h.norm_sub_le i y
    rw [timeSlice_reverseForm] at h1
    have h2 := congrFun (congrFun (gaugeTransform_neg_frame (e := f) (w (c - t))
      (-timeSlice B t)) i) y
    rw [neg_neg] at h2
    rwa [h2, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  sqrt_energyDensity_le y := by
    rw [← hB.energyDensity_reverseForm hf hf' ht]
    exact h.sqrt_energyDensity_le y

/-- **Slices near a connection** with the time reversed. -/
theorem IsNearSlice.reverseForm {x : Fin 3 → N → ℍ[ℝ]} {ε : ℝ} (h : IsNearSlice q hf' B (-x) t ε)
    (hB : IsConnectionOver J q O B) (ht : t ∈ O) (c : ℝ) :
    IsNearSlice q hf (reverseForm c B) x (c - t) ε where
  exists_gauge := by
    obtain ⟨w, hw, hwx⟩ := h.exists_gauge
    refine ⟨w, hw, fun i y => ?_⟩
    have h1 := congrFun (congrFun (gaugeTransform_neg_frame (e := f) w (-timeSlice B t)) i) y
    have h2 : ‖gaugeTransform (fun i y => -f i y) w (timeSlice B t) i y - (-x) i y‖ ≤ ε := hwx i y
    rw [neg_neg] at h1
    rw [h1, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev,
      ← timeSlice_reverseForm c] at h2
    exact h2
  energyDensity_le y := by
    rw [hB.energyDensity_reverseForm hf hf' ht]
    exact h.energyDensity_le y

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- **Solutions with little energy** with the time reversed. -/
theorem SliceTerm.IsSlowSolution.reverseForm {S : SliceTerm hf q} {S' : SliceTerm hf' q}
    (hS : ∀ A, S'.toFun (-A) = S.toFun A) {T : Set ℝ} {ε : ℝ} (h : S'.IsSlowSolution T B ε)
    (c : ℝ) : S.IsSlowSolution ((c - ·) ⁻¹' T) (reverseForm c B) ε := by
  obtain ⟨O, hO, hTO, hB⟩ := h.exists_isConnectionOver
  refine ⟨⟨(c - ·) ⁻¹' O, hO.preimage (continuous_const.sub continuous_id), preimage_mono hTO,
    hB.reverseForm c⟩, fun t i y ht => ?_, fun a b hab habT => ?_⟩
  · have h1 := h.eq_zero (c - t) i y ht
    have h2 := timeSlice_reverseForm c (c - t) B
    have h3 := fun i k => hB.curvature_reverseForm (c := c) hf hf' (hTO ht) i k y
    rw [sub_sub_cancel] at h2 h3
    rw [h2, ← hS, neg_neg, selfDualCurvature, selfDual, h3, h3]
    exact h1
  · have h1 := h.integral_le (c - b) (c - a) (by linarith) fun s hs => by
      simpa using habT (show c - s ∈ Icc a b from ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    rw [frameVolume_neg_frame hf, ← intervalIntegral.integral_comp_sub_left] at h1
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans_le h1
    have h2 := fun i k y => hB.curvature_reverseForm (c := c) hf hf'
      (hTO (habT (uIcc_of_le hab ▸ ht))) i k y
    simp only [sub_sub_cancel] at h2
    simp only [h2]

variable {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {S : SliceTerm hf q} {S' : SliceTerm hf' q}

/-- If solutions for the frame with little energy at the times in `T a` are close to constant paths
at the times in `T' a`, then the same holds for the opposite frame with the time reversed. -/
private theorem exists_near_of_reverse (hS : ∀ A, S'.toFun (-A) = S.toFun A) {α : Type*}
    {T T' : α → Set ℝ} {d : α → ℝ → ℝ} (hT : ∀ a, T' a ⊆ T a)
    (h : ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, ∀ B a, S.IsSlowSolution (T a) B ε → ∃ k, ∃ w : ℝ → N → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × N => w p.1 p.2) ∧
      (∀ t, w t ∈ gaugeGroup J q) ∧
      ∀ t ∈ T' a, IsQuietSlice hf B w (x k) t (K * Real.exp (-δ * d a t))) :
    ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, ∀ B a, S'.IsSlowSolution (Neg.neg ⁻¹' T a) B ε →
      ∃ k, ∃ w : ℝ → N → ℍ[ℝ],
        ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × N => w p.1 p.2) ∧
        (∀ t, w t ∈ gaugeGroup J q) ∧
        ∀ t, -t ∈ T' a → IsQuietSlice hf' B w (-x k) t (K * Real.exp (-δ * d a (-t))) := by
  obtain ⟨ε, hε, δ, hδ, K, H⟩ := h
  refine ⟨ε, hε, δ, hδ, K, fun B a hB => ?_⟩
  obtain ⟨O, hO, hTO, hBO⟩ := hB.exists_isConnectionOver
  have h1 := hB.reverseForm hS 0
  simp only [zero_sub, ← preimage_comp, Function.comp_def, neg_neg, preimage_id'] at h1
  obtain ⟨k, w, hw, hwg, hq⟩ := H _ a h1
  refine ⟨k, fun t => w (0 - t), hw.comp (contMDiff_reverseNeck 0), fun t => hwg _, fun t ht => ?_⟩
  refine IsQuietSlice.of_reverseForm (hf := hf) ?_ hBO (hTO (hT a ht))
  rw [zero_sub]
  exact hq _ ht

/-- **Quiet systems for the opposite frame.** -/
theorem SliceTerm.IsQuietSystem.neg (hx : S.IsQuietSystem x)
    (hS : ∀ A, S'.toFun (-A) = S.toFun A) : S'.IsQuietSystem fun k => -x k where
  isCritical k := (hx.isCritical k).neg hS
  toFun_eq_zero k := (hS _).trans (hx.toFun_eq_zero k)
  eq_zero k φ hφ h := hx.eq_zero k φ hφ fun i y => by
    have h1 := h i y
    rwa [covDeriv_neg_frame, neg_eq_zero] at h1
  exists_near_Icc := by
    obtain ⟨ε, hε, δ, hδ, K, H⟩ := exists_near_of_reverse hS (x := x)
      (α := {p : ℝ × ℝ // p.1 + 2 ≤ p.2}) (T := fun p => Icc p.1.1 p.1.2)
      (T' := fun p => Icc (p.1.1 + 1) (p.1.2 - 1)) (d := fun p t => min (t - p.1.1) (p.1.2 - t))
      (fun p => Icc_subset_Icc (by linarith) (by linarith)) (by
        obtain ⟨ε, hε, δ, hδ, K, H⟩ := hx.exists_near_Icc
        exact ⟨ε, hε, δ, hδ, K, fun B p => H B _ _ p.2⟩)
    refine ⟨ε, hε, δ, hδ, K, fun B a b hab hB => ?_⟩
    obtain ⟨k, w, hw, hwg, hq⟩ := H B ⟨(-b, -a), by linarith⟩ (by simpa using hB)
    refine ⟨k, w, hw, hwg, fun t ht => ?_⟩
    have h1 := hq t ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [neg_sub_neg, neg_sub_neg, min_comm] at h1
  exists_near_Ici := by
    obtain ⟨ε, hε, δ, hδ, K, H⟩ := exists_near_of_reverse hS (x := x) (T := Iic)
      (T' := fun b => Iic (b - 1)) (d := fun b t => b - t)
      (fun b => Iic_subset_Iic.2 (by linarith)) hx.exists_near_Iic
    refine ⟨ε, hε, δ, hδ, K, fun B a hB => ?_⟩
    obtain ⟨k, w, hw, hwg, hq⟩ := H B (-a) (by simpa using hB)
    refine ⟨k, w, hw, hwg, fun t ht => ?_⟩
    have h1 := hq t (by simp only [mem_Iic]; linarith)
    rwa [neg_sub_neg] at h1
  exists_near_Iic := by
    obtain ⟨ε, hε, δ, hδ, K, H⟩ := exists_near_of_reverse hS (x := x) (T := Ici)
      (T' := fun a => Ici (a + 1)) (d := fun a t => t - a)
      (fun a => Ici_subset_Ici.2 (by linarith)) hx.exists_near_Ici
    refine ⟨ε, hε, δ, hδ, K, fun B b hB => ?_⟩
    obtain ⟨k, w, hw, hwg, hq⟩ := H B (-b) (by simpa using hB)
    refine ⟨k, w, hw, hwg, fun t ht => ?_⟩
    have h1 := hq t (by simp only [mem_Ici]; linarith)
    rwa [neg_sub_neg] at h1

/-- **Levels for the opposite frame.** -/
theorem SliceTerm.IsSteep.neg {m : κ → ℝ} (h : S.IsSteep x m)
    (hS : ∀ A, S'.toFun (-A) = S.toFun A) : S'.IsSteep (fun k => -x k) fun k => -m k := by
  intro δ hδ
  obtain ⟨ε, hε, H⟩ := h δ hδ
  refine ⟨ε, hε, fun O B a b k l hO hab habO hB h0 hk hl => ?_⟩
  have h1 := H ((a + b - ·) ⁻¹' O) (reverseForm (a + b) B) a b l k
    (hO.preimage (continuous_const.sub continuous_id)) hab
    (fun t ht => habO ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hB.reverseForm _)
    (fun t ht i y => ?_) ?_ ?_
  · have hc : MeasurePreserving (fun t => a + b - t) volume volume :=
      Measure.measurePreserving_sub_left volume (a + b)
    have he : MeasurableEmbedding (fun t : ℝ => a + b - t) :=
      (MeasurableEquiv.subLeft (a + b)).measurableEmbedding
    have hI : (fun t => a + b - t) ⁻¹' Ico a b = Ioc a b := by simp
    have habO' := Ioc_subset_Icc_self.trans habO
    rw [← setLIntegral_congr Ico_ae_eq_Ioc, ← hc.setLIntegral_comp_preimage_emb he, hI,
      ← setIntegral_congr_set Ico_ae_eq_Ioc, ← hc.setIntegral_preimage_emb he, hI,
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => lintegral_congr fun y =>
        congrArg ENNReal.ofReal (hB.energyDensity_reverseForm hf hf' (habO' ht) y),
      setIntegral_congr_fun measurableSet_Ioc fun t ht => integral_congr_ae (.of_forall
        (hB.chargeDensity_reverseForm hf hf' (habO' ht)))] at h1
    rw [frameVolume_neg_frame hf]
    refine h1.imp (fun h2 => ⟨h2.1.symm, h2.2⟩) fun h2 => h2.trans_eq ?_
    ring
  · have ht' : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 := hB.curvature_reverseForm (c := a + b) hf hf' (habO ht')
    have h3 := congrArg (fun A => S.toFun A i y) (timeSlice_reverseForm (a + b) (a + b - t) B)
    rw [sub_sub_cancel] at h2 h3
    rw [← hS (-timeSlice B (a + b - t)), neg_neg] at h3
    rw [h2, h2]
    exact (congrArg₂ (· + ·) rfl h3).trans (h0 _ ht' i y)
  · have h1 := hl.reverseForm hB (habO (right_mem_Icc.2 hab)) (a + b) (hf := hf)
    rwa [add_sub_cancel_right] at h1
  · have h1 := hk.reverseForm hB (habO (left_mem_Icc.2 hab)) (a + b) (hf := hf)
    rwa [add_sub_cancel_left] at h1

end FurtherProofs.PropertyP
