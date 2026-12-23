/-
Shadows of arcs in any parametrisation.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced

/-!
# Shadows of arcs in any parametrisation

The shadow of an arc of a knot is a homotopy to the arc in its linear parametrisation.  Any other
increasing parametrisation does as well.

## Main results

* `FurtherNotions.KnotFloer.exists_rightInverse_Icc`: the inverse of an increasing parameter.
* `FurtherNotions.KnotFloer.hasShadow_of_path`: shadows by homotopies to any parametrisation.
-/

open Set Function
open scoped Manifold

noncomputable section

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis

/-- An increasing parameter of an interval has a continuous inverse. -/
theorem exists_rightInverse_Icc {κ : ℝ → ℝ} (hκ : ContinuousOn κ (Icc 0 1))
    (hm : StrictMonoOn κ (Icc 0 1)) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ x, r x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (κ 0) (κ 1), κ (r x) = x) ∧ r (κ 0) = 0 ∧ r (κ 1) = 1 := by
  have h01 : κ 0 ≤ κ 1 := hm.monotoneOn (by simp) (by simp) zero_le_one
  have himg : κ '' Icc 0 1 = Icc (κ 0) (κ 1) := hκ.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn
  let e : Icc (0 : ℝ) 1 ≃o Icc (κ 0) (κ 1) :=
    (hm.orderIso κ (Icc 0 1)).trans (OrderIso.setCongr _ _ himg)
  have he : ∀ x, (e x : ℝ) = κ x := fun x => rfl
  refine ⟨fun x => e.symm (projIcc _ _ h01 x),
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc),
    fun x => (e.symm _).2, fun x hx => ?_, ?_, ?_⟩
  · rw [← he, e.apply_symm_apply, projIcc_of_mem _ hx]
  · show (e.symm (projIcc _ _ h01 (κ 0)) : ℝ) = 0
    rw [projIcc_left]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨0, by simp⟩)
  · show (e.symm (projIcc _ _ h01 (κ 1)) : ℝ) = 1
    rw [projIcc_right]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨1, by simp⟩)

variable {M : Canon.ClosedOrientedManifold 3}

/-- **Shadows by homotopies to any parametrisation** of the arc. -/
theorem hasShadow_of_path {S : Type*} [TopologicalSpace S] {K : Circle → M.carrier}
    {A : Set M.carrier} {e : S → M.carrier} {avoid : Set S} {κ : ℝ → ℝ} {σ : ℝ → S}
    {G : ℝ × ℝ → M.carrier} (hκ : ContinuousOn κ (Icc 0 1)) (hm : StrictMonoOn κ (Icc 0 1))
    (hσ : ContinuousOn σ (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1))
    (hav : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ avoid)
    (hedge : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = e (σ s) ∧ G (s, 1) = K (Circle.exp (κ s)))
    (hends : ∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = K (Circle.exp (κ 0)) ∧
      G (1, t) = K (Circle.exp (κ 1)))
    (hA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ∈ A)
    (hK : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, G (s, t) ∉ range K) :
    BP.HasShadow K A e avoid (κ 0) (κ 1) := by
  obtain ⟨r, hr, hr01, hκr, hr0, hr1⟩ := exists_rightInverse_Icc hκ hm
  have h01 : κ 0 < κ 1 := hm (by simp) (by simp) one_pos
  set q : ℝ → ℝ := fun s => r ((1 - s) * κ 0 + s * κ 1) with hq
  have hqc : Continuous q := by fun_prop
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * κ 0 + s * κ 1 ∈ Icc (κ 0) (κ 1) := fun s hs => by
    constructor <;> nlinarith [hs.1, hs.2]
  have hκq : ∀ s ∈ Icc (0 : ℝ) 1, κ (q s) = (1 - s) * κ 0 + s * κ 1 := fun s hs =>
    hκr _ (hmem s hs)
  have hq0 : q 0 = 0 := by simp [hq, hr0]
  have hq1 : q 1 = 1 := by simp [hq, hr1]
  have hqI : ∀ s ∈ Ioo (0 : ℝ) 1, q s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    have h := hκq s (Ioo_subset_Icc_self hs)
    obtain ⟨h0, h1⟩ := hr01 ((1 - s) * κ 0 + s * κ 1)
    refine ⟨lt_of_le_of_ne h0 fun h' => ?_, lt_of_le_of_ne h1 fun h' => ?_⟩
    · rw [show q s = 0 from h'.symm] at h
      nlinarith [hs.1]
    · rw [show q s = 1 from h'] at h
      nlinarith [hs.2]
  refine ⟨σ ∘ q, fun p => G (q p.1, p.2), hσ.comp hqc.continuousOn fun s _ => hr01 _,
    hG.comp (by fun_prop) fun p hp => ⟨hr01 _, hp.2⟩, fun s _ => hav _ (hr01 _),
    fun s hs => ⟨(hedge _ (hr01 _)).1, ?_⟩, fun t ht => ⟨?_, ?_⟩, fun p hp => hA _ ⟨hr01 _, hp.2⟩,
    fun s hs t ht => hK _ (hqI s hs) t ht⟩
  · exact (hedge _ (hr01 _)).2.trans (congrArg (fun x => K (Circle.exp x)) (hκq s hs))
  · show G (q 0, t) = _
    rw [hq0, (hends t ht).1]
  · show G (q 1, t) = _
    rw [hq1, (hends t ht).2]

end FurtherNotions.KnotFloer
