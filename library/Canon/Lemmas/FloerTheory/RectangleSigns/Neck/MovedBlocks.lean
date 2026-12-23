/-
Blocks of a strip moving between the two triangles of a long rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueNested
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceGluing
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.CutPatching
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.MovedStrip
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.MovingBlocks

/-!
# Blocks of a strip moving along the neck

With a window of the neck kept just below the upper puncture, borders that are small beyond a time
clear of the window are blocks, the moved borders of the strip depend continuously on its time, and
at both ends of the way they are read as the borders pushed at the middle of the neck.

## Main results

* `FloerTheory.RectangleSigns.isBlock_cut_first`, `FloerTheory.RectangleSigns.isBlock_second_window`:
  the blocks.
* `FloerTheory.RectangleSigns.comp_res_top_end`, `FloerTheory.RectangleSigns.norm_top_end_sub_le`: the
  far end of the way.

The definitions are the moved vectors and forms, used in the proofs alone.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripTargets stripForms StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential
  IsTriangleStaticPotential IsTriangleFraming IsSideSmall incomingField outgoingField
  triangleModelMap triangleSpaces stripSpaces triangleTargetSubmodule triangleEval movedTarget
  movedTarget_mem sideBorder sideShift sideCut)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Shifts by one translation differ on a vector as on any vector equal to it where their cut-offs
differ. -/
theorem shiftValue_sub_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C C' : Finset ℝ} {χ χ' : ℝ → ℝ}
    {τ : ℝ} (h : IsShiftCut C C' χ τ) (h' : IsShiftCut C C' χ' τ)
    {e v : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hv : ∀ᵐ y ∂puncturedMeasure C, χ (y.2 + τ) ≠ χ' (y.2 + τ) → v y = e y) :
    shiftValue h e - shiftValue h' e = shiftValue h v - shiftValue h' v := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (shiftValue h e) (shiftValue h' e),
    Lp.coeFn_sub (shiftValue h v) (shiftValue h' v), coeFn_shiftValue_smul h e,
    coeFn_shiftValue_smul h' e, coeFn_shiftValue_smul h v, coeFn_shiftValue_smul h' v,
    ae_moveTime hv C' τ] with x s₁ s₂ a a' b b' hx
  rw [s₁, s₂, Pi.sub_apply, Pi.sub_apply, a, a', b, b', ← sub_smul, ← sub_smul]
  simp only [show (moveTime τ x).2 + τ = x.2 by simp [moveTime]] at hx
  by_cases hh : χ x.2 = χ' x.2
  · rw [hh, sub_self, zero_smul, zero_smul]
  · rw [hx hh]

variable {d : ℕ} {T : NeckLength} {u W u' W' R δ : ℝ}

/-- The time up to which a small border of the first piece reaches is clear of the window. -/
theorem mem_clearSide_first (hR : R < 2 * u - 3 * W / 2) {t : ℝ} (ht : t ≤ R) :
    t + glueShift (T : ℝ) false ∈ clearSide u W false := by
  simp [glueShift, clearSide]
  linarith

/-- The time up to which a small border of the second piece reaches is clear of the window. -/
theorem mem_clearSide_second (hR : R + (2 * u - W / 2) < 2 * (T : ℝ)) {t : ℝ} (ht : -t ≤ R) :
    t + glueShift (T : ℝ) true ∈ clearSide u W true := by
  simp [glueShift, clearSide]
  linarith

/-- An evaluation on the triangle that is clear of the window is the same evaluation of the
inserted and restricted section. -/
theorem apply_cutPatching (h : IsNeckCut T u W) {k : Bool} {x : ℝ × ℝ}
    (hx : x ∈ FarFloer.ContactIndependence.triangleStrip)
    (hxk : x.2 + glueShift (T : ℝ) k ∈ clearSide u W k) {l : (Fin d → ℂ) →L[ℝ] ℝ}
    {q : TriangleW d →L[ℝ] ℝ} (hq : ∀ w, q w = l (rep w x)) :
    (∀ j (ξ : TriangleW d), q (shiftSections (hC' := isSpaced_zero) (isShiftCut_cutRes h k)
      (shiftSections (hC' := isSpaced_pair (neckHeight_le T)) (isShiftCut_cutIns h j) ξ)) =
        if j = k then q ξ else 0) ∧
      ∀ w : RectangleW d (neckHeight_le T),
        q (shiftSections (hC' := isSpaced_zero) (isShiftCut_cutRes h k) w) =
          l (rep w (x.1, x.2 + glueShift (T : ℝ) k)) := by
  have hx' : x ∈ puncturedStrip ({0} : Finset ℝ) := by
    rw [puncturedStrip_zero]; exact hx
  obtain ⟨h₁, h₂⟩ := rep_cutPatching (d := d) h hx' hxk
  refine ⟨fun j ξ => ?_, fun w => by rw [hq, h₂]⟩
  rw [hq, h₁]
  split_ifs <;> simp [hq]

/-- **A border of the first piece that is small beyond a time below the window is a block.** -/
theorem isBlock_cut_first (h : IsNeckCut T u W) {b : StripBorder d}
    (hψ : ∀ j, b.ψ j ∈ triangleTargetSubmodule d) {ℓ : Fin b.n → TriangleW d →L[ℝ] ℝ}
    (hℓ : ∀ i w, ℓ i w = b.Q (rep w) i) (hb : IsSideSmall 1 R δ b)
    (hR : R < 2 * u - 3 * W / 2) :
    (cutPatching d h).IsBlock (fun j => (triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩) ℓ
      (fun j => (cutPatching d h).cutE ((triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩))
      (fun i => (ℓ i).comp (cutPatching d h).resW) (10001 * δ) := by
  choose hv v hvδ hve using hb.1
  choose x hx l hxR hQ using hb.2
  have hvec : ∀ j, _ := fun j => norm_cutPatching_sub_le h false
    (e := (triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩) (v := v j) ((hve j).mono fun y hy hyn => hy (by
      rw [Units.val_one, Int.cast_one, one_mul]
      by_contra hlt
      exact hyn (mem_clearSide_first hR (not_le.1 hlt).le)))
  have hform : ∀ i, _ := fun i => apply_cutPatching h (hx i)
    (mem_clearSide_first (T := T) hR (by simpa using hxR i)) (q := ℓ i) (l := l i)
    fun w => (hℓ i w).trans (hQ i (rep w))
  have hδ' : ∀ j, 10000 * ‖v j‖ ≤ 10001 * δ := fun j => by
    linarith [hvδ j, norm_nonneg (v j)]
  exact ⟨fun j => (le_of_eq (by rw [sub_self, norm_zero])).trans
      ((by positivity : (0 : ℝ) ≤ 10000 * ‖v j‖).trans (hδ' j)),
    fun j => (hvec j).1.trans (by linarith [hvδ j]), fun j => (hvec j).2.trans (hδ' j),
    fun i ξ => ((hform i).1 false ξ).trans (if_pos rfl),
    fun i ξ => ((hform i).1 true ξ).trans (if_neg Bool.noConfusion), fun _ _ => rfl⟩

/-- **A border of the second piece that is small before a time above the window is a block.** -/
theorem isBlock_cut_second (h : IsNeckCut T u W) {b : StripBorder d}
    (hψ : ∀ j, b.ψ j ∈ triangleTargetSubmodule d) {ℓ : Fin b.n → TriangleW d →L[ℝ] ℝ}
    (hℓ : ∀ i w, ℓ i w = b.Q (rep w) i) (hb : IsSideSmall (-1) R δ b)
    (hR : R + (2 * u - W / 2) < 2 * (T : ℝ)) :
    (cutPatching d h).swap.IsBlock (fun j => (triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩) ℓ
      (fun j => (cutPatching d h).cutE' ((triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩))
      (fun i => (ℓ i).comp (cutPatching d h).resW') (10001 * δ) := by
  choose hv v hvδ hve using hb.1
  choose x hx l hxR hQ using hb.2
  have hvec : ∀ j, _ := fun j => norm_cutPatching_sub_le h true
    (e := (triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩) (v := v j) ((hve j).mono fun y hy hyn => hy (by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      by_contra hlt
      exact hyn (mem_clearSide_second hR (not_le.1 hlt).le)))
  have hform : ∀ i, _ := fun i => apply_cutPatching h (hx i)
    (mem_clearSide_second (T := T) hR (by simpa using hxR i)) (q := ℓ i) (l := l i)
    fun w => (hℓ i w).trans (hQ i (rep w))
  have hδ' : ∀ j, 10000 * ‖v j‖ ≤ 10001 * δ := fun j => by
    linarith [hvδ j, norm_nonneg (v j)]
  exact ⟨fun j => (le_of_eq (by simp [Patching.swap])).trans
      ((by positivity : (0 : ℝ) ≤ 10000 * ‖v j‖).trans (hδ' j)),
    fun j => (hvec j).1.trans (by linarith [hvδ j]), fun j => (hvec j).2.trans (hδ' j),
    fun i ξ => ((hform i).1 true ξ).trans (if_pos rfl),
    fun i ξ => ((hform i).1 false ξ).trans (if_neg Bool.noConfusion), fun _ _ => rfl⟩

/-- **Two windows insert a small border of a piece nearly alike**, and read it alike. -/
theorem cutPatching_sub_le (h : IsNeckCut T u W) (h' : IsNeckCut T u' W') {σ : ℤˣ} {k : Bool}
    {b : StripBorder d} (hψ : ∀ j, b.ψ j ∈ triangleTargetSubmodule d)
    {ℓ : Fin b.n → TriangleW d →L[ℝ] ℝ} (hℓ : ∀ i w, ℓ i w = b.Q (rep w) i)
    (hb : IsSideSmall σ R δ b)
    (hclear : ∀ t : ℝ, ((σ : ℤ) : ℝ) * t ≤ R →
      t + glueShift (T : ℝ) k ∈ clearSide u W k ∧ t + glueShift (T : ℝ) k ∈ clearSide u' W' k) :
    (∀ j, ‖shiftValue (isShiftCut_cutIns h k) ((triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩) -
      shiftValue (isShiftCut_cutIns h' k) ((triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩)‖ ≤ 200 * δ) ∧
    ∀ i, (ℓ i).comp (shiftSections (hC := isSpaced_pair (neckHeight_le T))
          (hC' := isSpaced_zero) (isShiftCut_cutRes h k)) =
        (ℓ i).comp (shiftSections (hC := isSpaced_pair (neckHeight_le T))
          (hC' := isSpaced_zero) (isShiftCut_cutRes h' k)) := by
  constructor
  · intro j
    obtain ⟨_, v, hvδ, hve⟩ := hb.1 j
    have c2 : ({0, 2 * (T : ℝ)} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    rw [shiftValue_sub_eq (isShiftCut_cutIns h k) (isShiftCut_cutIns h' k) (v := v)
      (hve.mono fun y hy hne => hy (by
        by_contra hlt
        obtain ⟨m₁, m₂⟩ := hclear y.2 (not_le.1 hlt).le
        exact hne (((h.of_mem m₁ k).1).trans (h'.of_mem m₂ k).1.symm)))]
    refine (norm_sub_le _ _).trans ?_
    have := norm_shiftValue_le_hundred (isShiftCut_cutIns h k) (by simp) c2 v
    have := norm_shiftValue_le_hundred (isShiftCut_cutIns h' k) (by simp) c2 v
    linarith
  · intro i
    obtain ⟨x, hx, l, hxR, hQ⟩ := hb.2 i
    obtain ⟨m₁, m₂⟩ := hclear x.2 hxR
    refine ContinuousLinearMap.ext fun w => ?_
    have hq : ∀ w, ℓ i w = l (rep w x) := fun w => (hℓ i w).trans (hQ (rep w))
    exact ((apply_cutPatching h hx m₁ hq).2 w).trans ((apply_cutPatching h' hx m₂ hq).2 w).symm

/-- **The strip read at the last corner of the first triangle and at the first corner of the second
is inserted nearly alike.** -/
theorem exists_norm_middle_sub_le {ψ : ℝ × ℝ → Fin d → ℂ} (hψ : ψ ∈ stripTargets d) (hδ : 0 < δ) :
    ∃ L, ∀ U ≥ L, ∀ (T : NeckLength) (u W : ℝ) (h : IsNeckCut T u W), 5 * U ≤ (T : ℝ) →
      2 * (T : ℝ) - 3 * U / 2 ≤ 2 * u - 3 * W / 2 →
      ‖shiftValue (isShiftCut_cutIns (isNeckCut_self T) true)
          ((triangleSpaces d).tgt ⟨movedTarget (-1) U ψ, movedTarget_mem hψ (-1) U⟩) -
        shiftValue (isShiftCut_cutIns h false)
          ((triangleSpaces d).tgt ⟨movedTarget 1 ((T : ℝ) - U) ψ,
            movedTarget_mem hψ 1 ((T : ℝ) - U)⟩)‖ ≤ δ := by
  obtain ⟨L, hL⟩ := FarFloer.Signs.exists_norm_movedTarget_sub_le (p := 4) two_lt_four four_ne_top
    (⟨ψ, hψ⟩ : targetSubmodule d) (show 0 < δ / 1000 by positivity)
  set e : FarFloer.Signs.StripE d := (stripSpaces d).tgt ⟨ψ, hψ⟩
  obtain ⟨r, hr0, hr⟩ := FarFloer.Signs.exists_norm_stripTail_le four_ne_top e
    (show 0 < δ / 100000 by positivity)
  obtain ⟨v, hv, hve⟩ := hr r le_rfl
  refine ⟨max L (max 4 (4 * r + 4)), fun U hU T u W h hT hw => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hU
  obtain ⟨hUL, hU4, hUr⟩ := hU
  have hUV : U ≤ (T : ℝ) - U := by linarith
  have c2 : ({0, 2 * (T : ℝ)} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have i₀ := FarFloer.Signs.isShiftCut_sideCut_strip (σ := -1) (le_refl U) hU4
  have i₁ := FarFloer.Signs.isShiftCut_sideCut_strip (σ := 1) hUV hU4
  set a₀ : TriangleE d :=
    (triangleSpaces d).tgt ⟨movedTarget (-1) U ψ, movedTarget_mem hψ (-1) U⟩
  set a₁ : TriangleE d :=
    (triangleSpaces d).tgt ⟨movedTarget 1 ((T : ℝ) - U) ψ, movedTarget_mem hψ 1 ((T : ℝ) - U)⟩
  have d₀ : ‖a₀ - shiftValue i₀ e‖ ≤ δ / 1000 := hL (-1) U U hUL le_rfl hU4
  have d₁ : ‖a₁ - shiftValue i₁ e‖ ≤ δ / 1000 := hL 1 ((T : ℝ) - U) U hUL hUV hU4
  set P₀ := shiftValue (V := Fin d → ℂ) (p := 4) (isShiftCut_cutIns (isNeckCut_self T) true)
  set P₁ := shiftValue (V := Fin d → ℂ) (p := 4) (isShiftCut_cutIns h false)
  have b₀ : ∀ z, ‖P₀ z‖ ≤ 100 * ‖z‖ := fun z =>
    norm_shiftValue_le_hundred _ (by simp) c2 z
  have b₁ : ∀ z, ‖P₁ z‖ ≤ 100 * ‖z‖ := fun z =>
    norm_shiftValue_le_hundred _ (by simp) c2 z
  have key : P₀ (shiftValue i₀ e) - P₁ (shiftValue i₁ e) =
      P₀ (shiftValue i₀ v) - P₁ (shiftValue i₁ v) := by
    refine shiftValue_shiftValue_sub_eq i₀ (isShiftCut_cutIns (isNeckCut_self T) true) i₁
      (isShiftCut_cutIns h false) (by simp [sideShift, glueShift]; ring)
      (hve.mono fun y hy hne => hy (lt_of_not_ge fun hyr => hne ?_))
    obtain ⟨y₁, y₂⟩ := abs_le.1 hyr
    have e₀ : sideShift (-1) U = -(2 * U) := by simp [sideShift]
    have e₁ : sideShift 1 ((T : ℝ) - U) = 2 * ((T : ℝ) - U) := by simp [sideShift]
    rw [e₀, e₁, show glueShift (T : ℝ) true = 2 * (T : ℝ) by simp [glueShift]]
    have s₀ := (FarFloer.Signs.side_of_gt (σ := -1) hU4 (U := U) (t := y.2 + -(2 * U))
      (by simp; linarith)).2.1
    have s₁ := (FarFloer.Signs.side_of_gt (σ := 1) hU4 (U := (T : ℝ) - U)
      (t := y.2 + 2 * ((T : ℝ) - U)) (by simp; linarith)).2.1
    have m₀ := ((isNeckCut_self T).of_mem (k := true) (t := y.2 + (-(2 * U) + 2 * (T : ℝ)))
      (by simp [clearSide]; linarith) true).1
    have m₁ := (h.of_mem (k := false) (t := y.2 + (-(2 * U) + 2 * (T : ℝ)))
      (by simp [clearSide]; linarith) false).1
    rw [s₀, s₁, m₀, m₁, if_pos rfl, if_pos rfl]
  rw [show P₀ a₀ - P₁ a₁ = P₀ (a₀ - shiftValue i₀ e) - P₁ (a₁ - shiftValue i₁ e) +
    (P₀ (shiftValue i₀ v) - P₁ (shiftValue i₁ v)) by
      rw [← key, map_sub, map_sub]; abel]
  have hn : ∀ {χ : ℝ → ℝ} {τ : ℝ} (hc : IsShiftCut (∅ : Finset ℝ) {0} χ τ),
      ‖shiftValue hc v‖ ≤ 100 * ‖v‖ := fun hc =>
    norm_shiftValue_le_hundred hc (by simp) (by simp) v
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (b₀ _) (b₁ _)))
    ((norm_sub_le _ _).trans (add_le_add (b₀ _) (b₁ _)))).trans ?_)
  linarith [hn i₀, hn i₁, norm_nonneg v]

/-- The moved right-hand sides of the strip depend continuously on the time. -/
theorem continuous_movedTarget {ψ : ℝ × ℝ → Fin d → ℂ} (hψ : ψ ∈ stripTargets d) (σ : ℤˣ) :
    Continuous fun V : ℝ => (triangleSpaces d).tgt
      ⟨movedTarget σ V ψ, movedTarget_mem hψ σ V⟩ := by
  refine continuous_iff_continuousAt.2 fun V₀ => (Metric.tendsto_nhds (α := TriangleE d)).2
    fun ε hε => ?_
  filter_upwards [FarFloer.Signs.eventually_norm_movedTarget_sub_le hψ σ V₀ (half_pos hε)] with V h
  exact lt_of_le_of_lt ((dist_eq_norm _ _).trans_le h) (half_lt_self hε)

/-- Evaluations move continuously away from the height of the puncture. -/
theorem continuousOn_triangleEval :
    ContinuousOn (fun x => triangleEval (d := d) two_lt_four four_ne_top x)
      {x | x ∈ strip ∧ 1 ≤ |x.2|} := by
  obtain ⟨K, -, hK⟩ := FarFloer.Signs.exists_norm_triangleEval_sub_le (d := d) (p := 4) two_lt_four
    four_ne_top
  intro x hx
  refine (tendsto_iff_norm_sub_tendsto_zero
    (E := PuncturedSections d isSpaced_zero 4 →L[ℝ] Fin d → ℂ)).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => ContinuousLinearMap.opNorm_nonneg _)
    (eventually_nhdsWithin_of_forall fun y hy => hK x hx.1 y hy.1 hx.2 hy.2) ?_
  have h0 : (0 : ℝ) < 1 - 2 / (4 : ℝ≥0∞).toReal := by norm_num
  have h1 : Tendsto (fun y => ‖y - x‖) (𝓝[{x : ℝ × ℝ | x ∈ strip ∧ 1 ≤ |x.2|}] x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 nhdsWithin_le_nhds
  have h2 := ((Real.continuousAt_rpow_const 0 _ (Or.inr h0.le)).tendsto.comp h1).const_mul K
  rw [Real.zero_rpow h0.ne', mul_zero] at h2
  exact h2

/-- An orientation of the rectangle potentials orients every continuous path of them. -/
theorem isPathSign_rectanglePath {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
    {o : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (ho : IsRectangleModelSign hh φ o) {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential h φ (B τ))
    (hc : ContinuousOn (fun τ => rectangleModelMap hh (B τ)) (Icc 0 1)) :
    IsPathSign (⊤ : Submodule ℝ (RectangleW d hh)) ⊤ (boundedForms (RectangleW d hh))
      (fun τ => ⇑(rectangleModelMap hh (B τ))) (fun τ => o (B τ)) := by
  refine ⟨fun τ hτ f hf => ho.eq_one_or _ f (hB τ hτ) hf,
    fun τ hτ f g hf hg => ho.mul_relSign _ f g (hB τ hτ) hf hg,
    fun s hs t ht f g σ hf hg hσ => ?_⟩
  have key := ho.transport (fun τ => B (s + τ * (t - s))) f g σ
    (fun τ hτ => hB _ (segment_mem hs ht hτ))
    (hc.comp (f := fun τ : ℝ => s + τ * (t - s)) (by fun_prop)
      fun τ hτ => segment_mem hs ht hτ) (by simp only [zero_mul, add_zero]; exact hf)
    (by simp only [one_mul, add_sub_cancel]; exact hg) hσ
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at key
  exact key

/-- An interpolation between two small changes of a block is a block. -/
theorem isBlock_interpolated {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Patching X X' W Y Y' E} {n₀ n₁ : ℕ}
    {e : Fin n₀ → Y} {ℓ : Fin n₁ → X →L[ℝ] ℝ} {eG A B : Fin n₀ → E} {ℓG : Fin n₁ → W →L[ℝ] ℝ}
    {δ δ' c : ℝ} (hc : 1 ≤ c) (hres : ‖P.resE‖ ≤ c ∧ ‖P.resE'‖ ≤ c)
    (h : P.IsBlock e ℓ eG ℓG δ) (hA : ∀ j, ‖A j‖ ≤ δ') (hB : ∀ j, ‖B j‖ ≤ δ') {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    P.IsBlock e ℓ (fun j => eG j + ((1 - τ) • A j + τ • B j)) ℓG (δ + c * δ') :=
  isBlock_of_norm_sub_le hc hres h fun j => by
    rw [add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ.1, Real.norm_of_nonneg (sub_nonneg.2 hτ.2)]
    nlinarith [mul_le_mul_of_nonneg_left (hA j) (sub_nonneg.2 hτ.2),
      mul_le_mul_of_nonneg_left (hB j) hτ.1]

/-- The vectors of a border of the first triangle, followed by those of a border moved with the
strip to the time `2 V`. -/
def stripMovedVectors {n₀ n₀' : ℕ} (e : Fin n₀ → TriangleE d) {ψ : Fin n₀' → ℝ × ℝ → Fin d → ℂ}
    (hψ : ∀ j, ψ j ∈ stripTargets d) (V : ℝ) : Fin (n₀ + n₀') → TriangleE d :=
  Fin.append e fun j => (triangleSpaces d).tgt
    ⟨movedTarget 1 V (ψ j), movedTarget_mem (hψ j) 1 V⟩

/-- The forms of a border of the first triangle, followed by evaluations moved with the strip to
the time `2 V`. -/
def stripMovedForms {n₁ n₁' : ℕ} (q : Fin n₁ → TriangleW d →L[ℝ] ℝ) (x : Fin n₁' → ℝ × ℝ)
    (l : Fin n₁' → (Fin d → ℂ) →L[ℝ] ℝ) (V : ℝ) : Fin (n₁ + n₁') → TriangleW d →L[ℝ] ℝ :=
  Fin.append q fun i => (l i).comp
    (triangleEval two_lt_four four_ne_top ((x i).1, (x i).2 + sideShift 1 V))

/-- The moved vectors are those of the appended border. -/
theorem stripMovedVectors_eq {f f' : StripBorder d} (hf : ∀ j, f.ψ j ∈ triangleTargetSubmodule d)
    (hf' : ∀ j, f'.ψ j ∈ stripTargets d) (V : ℝ) (j : Fin (f.m + f'.m))
    (h : (f.append (sideBorder 1 f' V)).ψ j ∈ triangleTargetSubmodule d) :
    stripMovedVectors (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf j⟩) hf' V j =
      (triangleSpaces d).tgt ⟨(f.append (sideBorder 1 f' V)).ψ j, h⟩ := by
  change Fin.append f.ψ (fun j => movedTarget 1 V (f'.ψ j)) j ∈ _ at h
  show _ = (triangleSpaces d).tgt ⟨Fin.append f.ψ (fun j => movedTarget 1 V (f'.ψ j)) j, h⟩
  induction j using Fin.addCases with
  | left j => simp only [stripMovedVectors, Fin.append_left]
  | right j => simp only [stripMovedVectors, Fin.append_right]

/-- The moved forms are those of the appended border. -/
theorem stripMovedForms_eq {f f' : StripBorder d} {ℓf : Fin f.n → TriangleW d →L[ℝ] ℝ}
    (hℓf : ∀ i w, ℓf i w = f.Q (rep w) i) {x : Fin f'.n → ℝ × ℝ}
    {l : Fin f'.n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hQ : ∀ i, (fun w => f'.Q w i) = fun w => l i (w (x i))) (V : ℝ) (i : Fin (f.n + f'.n))
    (w : TriangleW d) :
    stripMovedForms ℓf x l V i w = (f.append (sideBorder 1 f' V)).Q (rep w) i := by
  show _ = Fin.append (f.Q (rep w))
    (f'.Q (HeegaardFloer.stripShift (-sideShift 1 V) (rep w))) i
  induction i using Fin.addCases with
  | left i => simp only [stripMovedForms, Fin.append_left]; exact hℓf i w
  | right i =>
    simp only [stripMovedForms, Fin.append_right]
    exact (Eq.trans (by simp [HeegaardFloer.stripShift]) (congrFun (hQ i) _).symm)

/-- The moved vectors depend continuously on the time. -/
theorem continuousOn_stripMovedVectors {n₀ n₀' : ℕ} (eF : Fin n₀ → TriangleE d)
    {ψ : Fin n₀' → ℝ × ℝ → Fin d → ℂ} (hψ : ∀ j, ψ j ∈ stripTargets d) {V : ℝ → ℝ} {I : Set ℝ}
    (hV : ContinuousOn V I) (j : Fin (n₀ + n₀')) :
    ContinuousOn (fun τ => stripMovedVectors eF hψ (V τ) j) I := by
  unfold stripMovedVectors
  induction j using Fin.addCases with
  | left j => simpa using continuousOn_const
  | right j =>
    simpa [Function.comp_def] using (continuous_movedTarget (hψ j) 1).comp_continuousOn hV

/-- The moved forms depend continuously on the time. -/
theorem continuousOn_stripMovedForms {n₁ n₁' : ℕ} (qF : Fin n₁ → TriangleW d →L[ℝ] ℝ)
    {x : Fin n₁' → ℝ × ℝ} (hx : ∀ i, x i ∈ strip) (l : Fin n₁' → (Fin d → ℂ) →L[ℝ] ℝ)
    {V : ℝ → ℝ} {I : Set ℝ} (hV : ContinuousOn V I) (hfar : ∀ i, ∀ τ ∈ I, |(x i).2| + 1 ≤ V τ)
    (P : RectangleW d (neckHeight_le T) →L[ℝ] TriangleW d) :
    ContinuousOn (fun τ i => (stripMovedForms qF x l (V τ) i).comp P) I := by
  refine continuousOn_pi.2 fun i => ?_
  refine ContinuousOn.clm_comp ?_ continuousOn_const
  unfold stripMovedForms
  induction i using Fin.addCases with
  | left i => simpa using continuousOn_const
  | right i =>
    simp only [Fin.append_right]
    refine (ContinuousLinearMap.compL ℝ (TriangleW d) (Fin d → ℂ) ℝ (l i)).continuous
      |>.comp_continuousOn ?_
    refine continuousOn_triangleEval.comp
      (f := fun τ => ((x i).1, (x i).2 + sideShift 1 (V τ)))
      (continuousOn_const.prodMk (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_const.mul hV)))) fun τ hτ => ?_
    refine ⟨⟨(hx i).1, mem_univ _⟩, ?_⟩
    have := hfar i τ hτ
    have := neg_abs_le (x i).2
    simp only [sideShift, Units.val_one, Int.cast_one, one_mul]
    rw [abs_of_nonneg (by linarith [abs_nonneg (x i).2])]
    linarith [abs_nonneg (x i).2]

/-- A border given by pushed vectors and forms is the pushed border. -/
theorem mk_eq_pushBorder {X Y W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {cut : Y →L[ℝ] E} {res : W →L[ℝ] X} {n₀ n₁ : ℕ}
    {e : Fin n₀ → Y} {ℓ : Fin n₁ → X →L[ℝ] ℝ} {eG : Fin n₀ → E} {ℓG : Fin n₁ → W →L[ℝ] ℝ}
    (M : Matrix (Fin n₁) (Fin n₀) ℝ) (he : ∀ j, eG j = cut (e j))
    (hℓ : ∀ i, ℓG i = (ℓ i).comp res) :
    (⟨n₀, n₁, eG, fun w i => ℓG i w, M⟩ : Border W E) = pushBorder cut res e ℓ M := by
  obtain rfl : eG = fun j => cut (e j) := funext he
  obtain rfl : ℓG = fun i => (ℓ i).comp res := funext hℓ
  rfl

/-- A border given by the pushed vectors and forms of two borders is the appended border. -/
theorem mk_eq_pushBorder_append {X X' Y Y' W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {cut : Y →L[ℝ] E} {cut' : Y' →L[ℝ] E}
    {res : W →L[ℝ] X} {res' : W →L[ℝ] X'} {n₀ n₁ n₀' n₁' : ℕ} {e : Fin n₀ → Y}
    {ℓ : Fin n₁ → X →L[ℝ] ℝ} {M : Matrix (Fin n₁) (Fin n₀) ℝ} {e' : Fin n₀' → Y'}
    {ℓ' : Fin n₁' → X' →L[ℝ] ℝ} {M' : Matrix (Fin n₁') (Fin n₀') ℝ} {eG : Fin (n₀ + n₀') → E}
    {ℓG : Fin (n₁ + n₁') → W →L[ℝ] ℝ}
    (he : ∀ j, eG j = Fin.append (fun j => cut (e j)) (fun j => cut' (e' j)) j)
    (hℓ : ∀ i, ℓG i = Fin.append (fun i => (ℓ i).comp res) (fun i => (ℓ' i).comp res') i) :
    (⟨n₀ + n₀', n₁ + n₁', eG, fun w i => ℓG i w,
        ((pushBorder cut res e ℓ M).append (pushBorder cut' res' e' ℓ' M')).M⟩ : Border W E) =
      (pushBorder cut res e ℓ M).append (pushBorder cut' res' e' ℓ' M') := by
  obtain rfl : eG = _ := funext he
  obtain rfl : ℓG = _ := funext hℓ
  have h : (fun (w : W) i => Fin.append (fun i => (ℓ i).comp res) (fun i => (ℓ' i).comp res') i w) =
      fun w => Fin.append (fun i => ℓ i (res w)) fun i => ℓ' i (res' w) :=
    funext fun w => funext fun i => by induction i using Fin.addCases <;> simp
  simp only [pushBorder, Border.append, h]
  rfl

/-- The smallness of the constants. -/
theorem two_mul_le_half {c₀ M₀ N N' η θ : ℝ} (hc : 0 ≤ c₀) (hM : 0 ≤ M₀) (hN : 0 ≤ N)
    (hθ : θ = 1 / (4 * (c₀ * M₀ + 1) * (N + 1))) (hη : η ≤ θ) (hN' : N' = N) :
    2 * c₀ * M₀ * (η + N' * θ) ≤ 1 / 2 := by
  subst hN'
  have h : 0 < θ := by rw [hθ]; positivity
  calc 2 * c₀ * M₀ * (η + N' * θ) ≤ 2 * c₀ * M₀ * ((N' + 1) * θ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
    _ ≤ 2 * (c₀ * M₀ + 1) * ((N' + 1) * θ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / 2 := by rw [hθ]; field_simp; ring

/-- The window just below the upper puncture. -/
theorem isNeckCut_upper {U : ℝ} (hU : 8 ≤ U) (hT : 10 * U ≤ (T : ℝ)) :
    IsNeckCut T ((T : ℝ) - U / 4) (U / 2) :=
  ⟨by linarith, by linarith [show (4 : ℝ) < T from T.2], by linarith⟩

/-- **An evaluation of the strip is read alike** at the last corner of the first triangle and at
the first corner of the second. -/
theorem comp_res_middle (h : IsNeckCut T u W) {x : ℝ × ℝ} (hx : x ∈ strip) {U : ℝ}
    (hxU : 4 * |x.2| + 1 ≤ U) (hU : 10 * U ≤ (T : ℝ))
    (hw : 2 * (T : ℝ) - 3 * U / 2 ≤ 2 * u - 3 * W / 2) {l : (Fin d → ℂ) →L[ℝ] ℝ}
    {q : TriangleW d →L[ℝ] ℝ}
    (hq : ∀ w, q w = l (HeegaardFloer.stripShift (-sideShift (-1) U) (rep w) x)) :
    q.comp (shiftSections (hC := isSpaced_pair (neckHeight_le T)) (hC' := isSpaced_zero)
        (isShiftCut_cutRes (isNeckCut_self T) true)) =
      (l.comp (triangleEval two_lt_four four_ne_top (x.1, x.2 + sideShift 1 ((T : ℝ) - U)))).comp
        (shiftSections (hC := isSpaced_pair (neckHeight_le T)) (hC' := isSpaced_zero)
          (isShiftCut_cutRes h false)) := by
  obtain ⟨x₁, x₂⟩ := abs_le.1 (le_refl |x.2|)
  have e₀ : sideShift (-1) U = -(2 * U) := by simp [sideShift]
  have e₁ : sideShift 1 ((T : ℝ) - U) = 2 * ((T : ℝ) - U) := by simp [sideShift]
  have hs : ∀ t : ℝ, t ≠ 0 → (x.1, t) ∈ FarFloer.ContactIndependence.triangleStrip := fun t ht =>
    ⟨⟨hx.1, mem_univ _⟩, fun h => ht (Prod.ext_iff.1 (mem_singleton_iff.1 h)).2⟩
  refine ContinuousLinearMap.ext fun w => ?_
  have k₀ := (apply_cutPatching (isNeckCut_self T) (k := true)
    (hs (x.2 + sideShift (-1) U) (by rw [e₀]; linarith))
    (mem_clearSide_second (R := 3 * U) (by linarith) (by rw [e₀]; linarith)) (l := l) (q := q)
    fun w => by rw [hq]; simp [HeegaardFloer.stripShift]).2 w
  have k₁ := (apply_cutPatching h (k := false)
    (hs (x.2 + sideShift 1 ((T : ℝ) - U)) (by rw [e₁]; linarith))
    (mem_clearSide_first (R := 2 * (T : ℝ) - 7 * U / 4) (by linarith) (by rw [e₁]; linarith))
    (l := l) (q := l.comp (triangleEval two_lt_four four_ne_top
      (x.1, x.2 + sideShift 1 ((T : ℝ) - U))))
    fun w => by rw [ContinuousLinearMap.comp_apply, FarFloer.Signs.triangleEval_apply]).2 w
  rw [ContinuousLinearMap.comp_apply, k₀, ContinuousLinearMap.comp_apply, k₁]
  congr 2
  simp [sideShift, glueShift]
  ring_nf

/-- The first triangle with the strip at its last corner is framed with one bound. -/
theorem exists_hasInverse_moved {a b m m' : Fin d → ℝ}
    {S₁ S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (ha : IsGeneric a) (hb : IsGeneric b)
    (hm : IsGeneric m) (hm' : IsGeneric m') (hS₁ : IsTrianglePotential a b m S₁)
    (h₁ : IsTriangleStaticPotential a b m R S₁) (hS' : IsPotential m m' S')
    (h' : IsStatic m m' R S') {f f' : StripBorder d} (hf : IsTriangleFraming f S₁)
    (hf' : IsModelFraming f' S') :
    ∃ C L, ∀ V ≥ L, IsTrianglePotential a b m' (outgoingField S₁ S' V) ∧
      FarFloer.Signs.HasInverse (W := TriangleW d) rep (triangleSpaces d)
        (triangleModelMap d (outgoingField S₁ S' V)) (f.append (sideBorder 1 f' V)) C := by
  obtain ⟨C, LC, hin⟩ := FarFloer.Signs.exists_hasInverse_sideField (σ := 1) (R := R)
    (V := diagI m) (K := ({()} : Set Unit)) isCompact_singleton ha hb hm hm hm'
    (S := fun _ => S₁) (S' := fun _ => S') (fun _ _ => hS₁)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hS')
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (fun _ _ => FarFloer.Signs.isJunction_outgoing h₁ h') (fun _ _ => hf) (fun _ _ => hf')
  obtain ⟨Lo, hout⟩ := FarFloer.Signs.exists_isTrianglePotential_outgoing a b m m' R
  refine ⟨C, max LC Lo, fun V hV => ?_⟩
  have hX := (hout V ((le_max_right _ _).trans hV) S₁ S' hS₁ h₁ hS' h').1
  rw [← FarFloer.Signs.sideField_one]
  exact ⟨hX, (hin V ((le_max_left _ _).trans hV) () rfl _ _ _ hX).1⟩

variable {a b m m' c e : Fin d → ℝ} {S₁ S' S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {sgn : NeckSignFunction d}

/-- **The orientation along a way of the strip**: a fixed border of the first triangle and one
moved with the strip, corrected by small vectors, and a fixed block of the second triangle. -/
theorem sign_eq_moved_way {φ : Fin 4 → Fin d → ℝ}
    {o : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d (neckHeight_le T) → ℤ}
    (ho : IsRectangleModelSign (neckHeight_le T) φ o)
    {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential (2 * (T : ℝ)) φ (B τ))
    (hBc : ContinuousOn (fun τ => rectangleModelMap (neckHeight_le T) (B τ)) (Icc 0 1))
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1,
      ContinuousLinearMap.IsFredholm (rectangleModelMap (neckHeight_le T) (B τ)))
    (h : IsNeckCut T u W) {f f' : StripBorder d} (hf : ∀ j, f.ψ j ∈ triangleTargetSubmodule d)
    (hf' : ∀ j, f'.ψ j ∈ stripTargets d) {ℓf : Fin f.n → TriangleW d →L[ℝ] ℝ}
    (hℓf : ∀ i w, ℓf i w = f.Q (rep w) i) {x : Fin f'.n → ℝ × ℝ} (hx : ∀ i, x i ∈ strip)
    {l : Fin f'.n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hQ : ∀ i, (fun w => f'.Q w i) = fun w => l i (w (x i))) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 1)) (hfar : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, |(x i).2| + 1 ≤ V τ)
    {L₁ : ℝ → TriangleW d →L[ℝ] TriangleE d} {L₂ : TriangleW d →L[ℝ] TriangleE d} {c₀ η M₀ θ : ℝ}
    (hc₀ : 1 ≤ c₀)
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, (cutPatching d h).IsPatched
      (rectangleModelMap (neckHeight_le T) (B τ)) (L₁ τ) L₂ c₀ η)
    (hinv : ∀ τ ∈ Icc (0 : ℝ) 1, FarFloer.Signs.HasInverse (W := TriangleW d) rep (triangleSpaces d)
      (L₁ τ) (f.append (sideBorder 1 f' (V τ))) M₀)
    (hsmall : ∀ τ ∈ Icc (0 : ℝ) 1, IsSideSmall 1 R δ (f.append (sideBorder 1 f' (V τ))))
    (hR : R < 2 * u - 3 * W / 2) {A A' : Fin (f.m + f'.m) → RectangleE d (2 * (T : ℝ))}
    (hA : ∀ j, ‖A j‖ ≤ 500 * δ) (hA' : ∀ j, ‖A' j‖ ≤ 500 * δ)
    (hθ : 10001 * δ + c₀ * (500 * δ) = θ) (hθ0 : 0 ≤ θ) (hη : 0 ≤ η) {n₀ n₁ : ℕ}
    {et : Fin n₀ → TriangleE d} {ℓt : Fin n₁ → TriangleW d →L[ℝ] ℝ}
    {M'' : Matrix (Fin n₁) (Fin n₀) ℝ} {eG' : Fin n₀ → RectangleE d (2 * (T : ℝ))}
    {ℓG' : Fin n₁ → RectangleW d (neckHeight_le T) →L[ℝ] ℝ}
    (ht : (cutPatching d h).swap.IsBlock et ℓt eG' ℓG' θ)
    (hinv' : ∃ a : (TriangleW d × (Fin n₀ → ℝ)) ≃L[ℝ] TriangleE d × (Fin n₁ → ℝ),
      (∀ x, a x = bordered L₂ et ℓt M'' x) ∧ ‖a.symm.toContinuousLinearMap‖ ≤ M₀)
    (hM : 2 * c₀ * M₀ * (η + (((f.m + f'.m : ℕ) : ℝ) + n₀) * θ) ≤ 1 / 2) :
    let eG : ℝ → Fin (f.m + f'.m) → RectangleE d (2 * (T : ℝ)) := fun τ j =>
      (cutPatching d h).cutE
        (stripMovedVectors (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf j⟩) hf' (V τ) j) +
        ((1 - τ) • A j + τ • A' j)
    let ℓG : ℝ → Fin (f.n + f'.n) → RectangleW d (neckHeight_le T) →L[ℝ] ℝ := fun τ i =>
      (stripMovedForms ℓf x l (V τ) i).comp (cutPatching d h).resW
    o (B 1) (Border.append (⟨f.m + f'.m, f.n + f'.n, eG 1, fun w i => ℓG 1 i w,
        (f.append (sideBorder 1 f' (V 0))).M⟩ : RectangleBorder d (neckHeight_le T))
        ⟨n₀, n₁, eG', fun w i => ℓG' i w, M''⟩) =
      o (B 0) (Border.append (⟨f.m + f'.m, f.n + f'.n, eG 0, fun w i => ℓG 0 i w,
        (f.append (sideBorder 1 f' (V 0))).M⟩ : RectangleBorder d (neckHeight_le T))
        ⟨n₀, n₁, eG', fun w i => ℓG' i w, M''⟩) := by
  intro eG ℓG
  have hψ : ∀ v (j : Fin (f.m + f'.m)),
      (f.append (sideBorder 1 f' v)).ψ j ∈ triangleTargetSubmodule d := fun v j => by
    show Fin.append f.ψ (fun j => movedTarget 1 v (f'.ψ j)) j ∈ _
    induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact hf j
    | right j => simp only [Fin.append_right]; exact movedTarget_mem (hf' j) 1 _
  have he : ∀ v, stripMovedVectors (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf j⟩) hf' v =
      fun j : Fin (f.m + f'.m) =>
        (triangleSpaces d).tgt ⟨(f.append (sideBorder 1 f' v)).ψ j, hψ v j⟩ := fun v =>
    funext fun j => stripMovedVectors_eq hf hf' v j (hψ v j)
  refine sign_eq_of_moving_blocks (P := cutPatching d h)
    (L := fun τ => rectangleModelMap (neckHeight_le T) (B τ)) (o := fun τ => o (B τ))
    (isPathSign_rectanglePath ho hB hBc) hF hBc (L₁ := L₁) hP
    (e := fun τ => stripMovedVectors (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf j⟩) hf' (V τ))
    (ℓ := fun τ => stripMovedForms ℓf x l (V τ))
    (eG := eG) (ℓG := ℓG) (eG' := fun _ => eG') (ℓG' := fun _ => ℓG') (M₀ := M₀)
    (fun τ hτ => ?_) (fun _ _ => ht) (fun τ hτ => ?_) hinv' hη hθ0 hM
    (continuousOn_pi.2 fun j => ((cutPatching d h).cutE.continuous.comp_continuousOn
        (continuousOn_stripMovedVectors _ hf' hV j)).add
      (((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
        (continuousOn_id.smul continuousOn_const)))
    (continuousOn_stripMovedForms ℓf hx l hV hfar _) continuousOn_const continuousOn_const
  · rw [← hθ]
    refine isBlock_interpolated hc₀ ⟨(hP τ hτ).resE_le.1, (hP τ hτ).resE_le.2⟩ ?_ hA hA' hτ
    rw [he (V τ)]
    exact isBlock_cut_first h (hψ _) (stripMovedForms_eq hℓf hQ _) (hsmall τ hτ) hR
  · obtain ⟨-, hψ₀, q₀', hq₀, a, ha, han⟩ := hinv τ hτ
    obtain rfl : q₀' = stripMovedForms ℓf x l (V τ) :=
      funext fun i => ContinuousLinearMap.ext fun w =>
        (hq₀ i w).trans (stripMovedForms_eq hℓf hQ _ i w).symm
    rw [he (V τ)]
    exact ⟨a, ha, han⟩

/-- The vectors pushed at the middle with the strip at the first corner of the second triangle are
near those of the strip at the last corner of the first. -/
theorem norm_top_end_sub_le (h : IsNeckCut T u W) {n₀ n₀' : ℕ} {eF : Fin n₀ → TriangleE d}
    {ψ : Fin n₀' → ℝ × ℝ → Fin d → ℂ} (hψ : ∀ j, ψ j ∈ stripTargets d) {U δ' : ℝ}
    (hF : ∀ j, ‖(cutPatching d (isNeckCut_self T)).cutE (eF j) - (cutPatching d h).cutE (eF j)‖ ≤
      δ')
    (hmid : ∀ j, ‖shiftValue (isShiftCut_cutIns (isNeckCut_self T) true)
        ((triangleSpaces d).tgt ⟨movedTarget (-1) U (ψ j), movedTarget_mem (hψ j) (-1) U⟩) -
      shiftValue (isShiftCut_cutIns h false)
        ((triangleSpaces d).tgt ⟨movedTarget 1 ((T : ℝ) - U) (ψ j),
          movedTarget_mem (hψ j) 1 ((T : ℝ) - U)⟩)‖ ≤ δ') (j : Fin (n₀ + n₀')) :
    ‖Fin.append (fun j => (cutPatching d (isNeckCut_self T)).cutE (eF j))
        (fun j => (cutPatching d (isNeckCut_self T)).cutE'
          ((triangleSpaces d).tgt ⟨movedTarget (-1) U (ψ j), movedTarget_mem (hψ j) (-1) U⟩)) j -
      (cutPatching d h).cutE (stripMovedVectors eF hψ ((T : ℝ) - U) j)‖ ≤ δ' := by
  induction j using Fin.addCases with
  | left j =>
    simp only [stripMovedVectors, Fin.append_left]
    exact hF j
  | right j =>
    simp only [stripMovedVectors, Fin.append_right]
    exact hmid j

/-- A border of the second triangle pushed at the middle is a block at the window. -/
theorem isBlock_second_window (h : IsNeckCut T u W) {b : StripBorder d}
    (hψ : ∀ j, b.ψ j ∈ triangleTargetSubmodule d) {ℓ : Fin b.n → TriangleW d →L[ℝ] ℝ}
    (hℓ : ∀ i w, ℓ i w = b.Q (rep w) i) (hb : IsSideSmall (-1) R δ b)
    (hR : R + (2 * u - W / 2) < 2 * (T : ℝ)) (hR' : R < (T : ℝ) / 2) {c₀ : ℝ} (hc₀ : 1 ≤ c₀)
    (hres : ‖(cutPatching d h).resE'‖ ≤ c₀ ∧ ‖(cutPatching d h).resE‖ ≤ c₀) (hδ : 0 ≤ δ) :
    (cutPatching d h).swap.IsBlock (fun j => (triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩) ℓ
      (fun j => (cutPatching d (isNeckCut_self T)).cutE' ((triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩))
      (fun i => (ℓ i).comp (cutPatching d (isNeckCut_self T)).resW')
      (10001 * δ + c₀ * (500 * δ)) := by
  obtain ⟨dT, qT⟩ := cutPatching_sub_le (isNeckCut_self T) h (k := true) hψ hℓ hb
    fun t ht => ⟨mem_clearSide_second (R := R) (by linarith) (by simpa using ht),
      mem_clearSide_second (R := R) hR (by simpa using ht)⟩
  rw [show (fun i => (ℓ i).comp (cutPatching d (isNeckCut_self T)).resW') =
    fun i => (ℓ i).comp (cutPatching d h).resW' from funext fun i => qT i]
  exact isBlock_of_norm_sub_le hc₀ hres (isBlock_cut_second h hψ hℓ hb hR) fun j =>
    (dT j).trans (by linarith)

/-- The forms pushed at the middle with the strip at the first corner of the second triangle are
those of the strip at the last corner of the first. -/
theorem comp_res_top_end (h : IsNeckCut T u W) {n₁ n₁' : ℕ}
    {ℓf : Fin n₁ → TriangleW d →L[ℝ] ℝ} {x : Fin n₁' → ℝ × ℝ} (hx : ∀ i, x i ∈ strip)
    {l : Fin n₁' → (Fin d → ℂ) →L[ℝ] ℝ} {U : ℝ} (hxU : ∀ i, 4 * |(x i).2| + 1 ≤ U)
    (hU : 10 * U ≤ (T : ℝ)) (hw : 2 * (T : ℝ) - 3 * U / 2 ≤ 2 * u - 3 * W / 2)
    {ℓr : Fin n₁' → TriangleW d →L[ℝ] ℝ}
    (hr : ∀ i w, ℓr i w = l i (HeegaardFloer.stripShift (-sideShift (-1) U) (rep w) (x i)))
    (hF : ∀ i, (ℓf i).comp (cutPatching d (isNeckCut_self T)).resW =
      (ℓf i).comp (cutPatching d h).resW) (i : Fin (n₁ + n₁')) :
    (stripMovedForms ℓf x l ((T : ℝ) - U) i).comp (cutPatching d h).resW =
      Fin.append (fun i => (ℓf i).comp (cutPatching d (isNeckCut_self T)).resW)
        (fun i => (ℓr i).comp (cutPatching d (isNeckCut_self T)).resW') i := by
  unfold stripMovedForms
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (hF i).symm
  | right i =>
    simp only [Fin.append_right]
    exact (comp_res_middle h (hx i) (hxU i) hU hw (hr i)).symm

/-- Times clear of both windows, below them. -/
theorem clear_both_first (hR : R < 2 * u - 3 * W / 2) (hR' : R < 2 * (T : ℝ) - 3 * (T : ℝ) / 2)
    (t : ℝ) (ht : (((1 : ℤˣ) : ℤ) : ℝ) * t ≤ R) :
    t + glueShift (T : ℝ) false ∈ clearSide (T : ℝ) T false ∧
      t + glueShift (T : ℝ) false ∈ clearSide u W false :=
  ⟨mem_clearSide_first hR' (by simpa using ht), mem_clearSide_first hR (by simpa using ht)⟩

/-- The times of the way of the strip. -/
theorem mem_wayTimes {U τ : ℝ} (hU : 2 * U ≤ (T : ℝ)) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    U ≤ U + τ * ((T : ℝ) - 2 * U) ∧ U + τ * ((T : ℝ) - 2 * U) ≤ (T : ℝ) - U := by
  have h₀ := mul_nonneg hτ.1 (sub_nonneg.2 hU)
  have h₁ := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 hU)
  exact ⟨by linarith, by linarith⟩

/-- A bound over the width of a window is small. -/
theorem div_half_le {K θ U : ℝ} (hθ : 0 < θ) (hU : 0 < U) (h : 2 * K / θ ≤ U) :
    K / (U / 2) ≤ θ := by
  rw [div_le_iff₀ hθ] at h
  rw [div_le_iff₀ (half_pos hU)]
  nlinarith

end FloerTheory.RectangleSigns

end
