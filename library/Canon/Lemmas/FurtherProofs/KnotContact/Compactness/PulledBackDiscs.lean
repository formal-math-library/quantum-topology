/-
Discs for targets pulled back by diffeomorphisms of space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackCurves

/-!
# Pulled back discs

A diffeomorphism of space carries the discs for a pulled back target to those for the target.

## Main result

* `KnotContact.Compactness.isEndDisc_pullBack_iff`.
-/

open Set Filter Topology Bornology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact.Compactness

variable {ι α : Type*} {L : Set Phase} {R κ : ℝ} {V : Cylinders ι} {T : Target} {w : ℂ → Phase}
  (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

/-- Cotangent lifts keep the convergence relative to the covectors. -/
theorem tendsto_relDist_cotangentLift {l : Filter α} {f g : α → Phase}
    (hf : ∀ᶠ a in l, ‖(f a).1‖ ≤ R) (h : Tendsto (fun a => relDist (f a) (g a)) l (𝓝 0)) :
    Tendsto (fun a => relDist (cotangentLift φ (f a)) (cotangentLift φ (g a))) l (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_relDist_cotangentLift_le φ (R + 1)
  have h1 := h.const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun a => by unfold relDist; positivity) ?_ h1
  filter_upwards [hf, h.eventually_le_const one_pos] with a ha ha'
  refine hC _ _ (by linarith) ?_
  have h2 : ‖(f a).1 - (g a).1‖ ≤ relDist (f a) (g a) := le_add_of_nonneg_right (by positivity)
  linarith [norm_sub_norm_le (g a).1 (f a).1, norm_sub_rev (f a).1 (g a).1]

/-- The actions of half circles that avoid the punctures. -/
theorem IsCurve.eventually_halfAction_pullBack {J : Phase → Phase →L[ℝ] Phase} {Z : Finset ℝ}
    (hw : IsCurve J L upperHalf {z | ∀ a ∈ Z, z ≠ (a : ℂ)} w) {x : ℝ} {l : Filter ℝ}
    (hl : ∀ᶠ r in l, 0 < r ∧ ∀ a ∈ Z, |a - x| ≠ r) :
    (T.pullBack φ κ).halfAction w x =ᶠ[l] fun r => κ * T.halfAction (cotangentLift φ ∘ w) x r := by
  filter_upwards [hl] with r ⟨hr, hrZ⟩
  refine Target.halfAction_pullBack φ (fun t ht => hw.differentiableWithinAt
    ⟨fun a ha h => hrZ a ha ?_, halfCircle_mem hr.le ht x⟩) fun t ht => halfCircle_mem hr.le ht x
  have h1 : ‖(x + r * Complex.exp (t * Complex.I) - x : ℂ)‖ = ‖(a - x : ℂ)‖ := by rw [h]
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le, ← Complex.ofReal_sub, Complex.norm_real] at h1
  exact h1.symm

/-- The discs for the pulled back target, with cylinders at their ends. -/
theorem hasCylinderEnds_pullBack_iff (hκ : κ ≠ 0) (hR : ∀ q, ‖φ q‖ ≤ R ↔ ‖q‖ ≤ R) {Z : Finset ℝ}
    {c : ι} {e : ℝ → ι} :
    HasCylinderEnds (T.pullBack φ κ) (cotangentLift φ ⁻¹' L) R (V.pullBack φ.symm κ) Z c e w ↔
      HasCylinderEnds T L R V Z c e (cotangentLift φ ∘ w) := by
  have hcurve : IsBoundedCurve (T.pullBack φ κ) (cotangentLift φ ⁻¹' L) R upperHalf
      {z | ∀ a ∈ Z, z ≠ (a : ℂ)} w ↔ IsBoundedCurve T L R upperHalf {z | ∀ a ∈ Z, z ≠ (a : ℂ)}
        (cotangentLift φ ∘ w) :=
    ⟨isBoundedCurve_comp φ (fun q => (hR q).2) uniqueDiffOn_upperHalf, fun h =>
      ⟨(isCurve_pullBack_iff φ uniqueDiffOn_upperHalf).2 h.toIsCurve,
        fun z hz => (hR _).1 (h.norm_le z hz)⟩⟩
  -- limits at the ends
  have hdist {l : Filter ℂ} (hl : ∀ᶠ z in l, z ∈ upperHalf ∧ ∀ a ∈ Z, z ≠ (a : ℂ)) (i : ι) (x s : ℝ)
      (hw : IsBoundedCurve T L R upperHalf {z | ∀ a ∈ Z, z ≠ (a : ℂ)} (cotangentLift φ ∘ w)) :
      Tendsto (fun z => relDist (w z) (scaleFibre s ((V.pullBack φ.symm κ).map i (z - x)))) l
        (𝓝 0) ↔
      Tendsto (fun z => relDist ((cotangentLift φ ∘ w) z) (scaleFibre s (V.map i (z - x)))) l
        (𝓝 0) := by
    constructor
    · intro h
      refine (tendsto_relDist_cotangentLift φ (R := R) (hl.mono fun z hz =>
        (hR _).1 (hw.norm_le z ⟨hz.2, hz.1⟩)) h).congr fun z => ?_
      rw [cotangentLift_scaleFibre, Cylinders.pullBack, cotangentLift_apply_symm]
      rfl
    · intro h
      refine (tendsto_relDist_cotangentLift φ.symm (R := R) (hl.mono fun z hz =>
        hw.norm_le z ⟨hz.2, hz.1⟩) h).congr fun z => ?_
      rw [cotangentLift_scaleFibre, Function.comp_apply, cotangentLift_symm_apply]
      rfl
  have haction {l : Filter ℝ} {x : ℝ} (hl : ∀ᶠ r in l, 0 < r ∧ ∀ a ∈ Z, |a - x| ≠ r) (i : ι)
      (hw : IsBoundedCurve (T.pullBack φ κ) (cotangentLift φ ⁻¹' L) R upperHalf
        {z | ∀ a ∈ Z, z ≠ (a : ℂ)} w) :
      Tendsto ((T.pullBack φ κ).halfAction w x) l (𝓝 ((V.pullBack φ.symm κ).action i)) ↔
        Tendsto (T.halfAction (cotangentLift φ ∘ w) x) l (𝓝 (V.action i)) := by
    rw [tendsto_congr' (hw.toIsCurve.eventually_halfAction_pullBack φ hl)]
    exact ⟨fun h => by simpa [Cylinders.pullBack, hκ] using h.const_mul κ⁻¹, fun h => h.const_mul κ⟩
  have htop : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ upperHalf ∧ ∀ a ∈ Z, z ≠ (a : ℂ) := by
    filter_upwards [mem_inf_of_right (mem_principal_self _), ((Filter.eventually_all_finset Z).2
      fun a _ => eventually_ne_cobounded (a : ℂ)).filter_mono inf_le_left] with z h1 h2
      using ⟨h1, h2⟩
  have hend (a : ℝ) : ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] a, z ∈ upperHalf ∧ ∀ b ∈ Z, z ≠ (b : ℂ) := by
    have h1 : ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] a, ∀ b ∈ Z, z ≠ (b : ℂ) := by
      refine (Filter.eventually_all_finset Z).2 fun b _ => ?_
      obtain rfl | hab := eq_or_ne a b
      · filter_upwards [self_mem_nhdsWithin] with z hz using hz.2
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds fun h => hab (Complex.ofReal_injective h))
    filter_upwards [self_mem_nhdsWithin, h1] with z h1 h2 using ⟨h1.1, h2⟩
  have htop' : ∀ᶠ r : ℝ in atTop, 0 < r ∧ ∀ a ∈ Z, |a - 0| ≠ r := by
    filter_upwards [eventually_gt_atTop 0, (Filter.eventually_all_finset Z).2 fun a _ =>
      eventually_gt_atTop |a - 0|] with r h1 h2 using ⟨h1, fun a ha => (h2 a ha).ne⟩
  have hend' (a : ℝ) : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ ∀ b ∈ Z, |b - a| ≠ r := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ b ∈ Z, |b - a| ≠ r := by
      refine (Filter.eventually_all_finset Z).2 fun b _ => ?_
      obtain rfl | hab := eq_or_ne b a
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simpa using hr.ne
      · have := abs_pos.2 (sub_ne_zero.2 hab)
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds this)] with r hr using hr.ne'
    filter_upwards [self_mem_nhdsWithin, h1] with r h1 h2 using ⟨h1, h2⟩
  constructor
  · intro h
    have hw := hcurve.1 h.toIsBoundedCurve
    exact {
      hw with
      top := h.top.imp fun s hs => ⟨hs.1, by
        simpa using (hdist htop c 0 s hw).1 (by simpa using hs.2)⟩
      top_action := (haction htop' c h.toIsBoundedCurve).1 h.top_action
      ends := fun a ha => (h.ends a ha).imp fun s hs => ⟨hs.1, (hdist (hend a) _ a s hw).1 hs.2⟩
      ends_action := fun a ha =>
        (haction (hend' a) _ h.toIsBoundedCurve).1 (h.ends_action a ha) }
  · intro h
    have hw := hcurve.2 h.toIsBoundedCurve
    exact {
      hw with
      top := h.top.imp fun s hs => ⟨hs.1, by
        simpa using (hdist htop c 0 s h.toIsBoundedCurve).2 (by simpa using hs.2)⟩
      top_action := (haction htop' c hw).2 h.top_action
      ends := fun a ha => (h.ends a ha).imp fun s hs =>
        ⟨hs.1, (hdist (hend a) _ a s h.toIsBoundedCurve).2 hs.2⟩
      ends_action := fun a ha => (haction (hend' a) _ hw).2 (h.ends_action a ha) }

/-- **Pulled back discs.**  A map is a disc for the pulled back target when the diffeomorphism
carries it to a disc for the target. -/
theorem isEndDisc_pullBack_iff (hκ : κ ≠ 0) (hR : ∀ q, ‖φ q‖ ≤ R ↔ ‖q‖ ≤ R) {b : α → ℝ} {c : ι}
    {e : α → ι} :
    IsEndDisc (T.pullBack φ κ) (cotangentLift φ ⁻¹' L) R (V.pullBack φ.symm κ) b c e w ↔
      IsEndDisc T L R V b c e (cotangentLift φ ∘ w) :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => hasCylinderEnds_pullBack_iff φ hκ hR

end KnotContact.Compactness
