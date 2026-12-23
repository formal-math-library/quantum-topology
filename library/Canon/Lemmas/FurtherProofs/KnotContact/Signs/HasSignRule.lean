/-
The sign of a framed problem with one end satisfies the rules of signs.
-/
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.DualPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignRule

/-!
# The sign satisfies the rules

The sign of a framed Cauchy-Riemann problem on the half plane against the operator at its end is
constant in families, is not changed by a dual pair of two unknowns and equations, and is reversed
with an equation.

## Main results

* `KnotContact.EndProblem.IsComparable.addPair`: a dual pair added to a framed problem.
* `KnotContact.exists_isSignRule_hasSign`: the sign satisfies the rules.
-/

open FloerAnalysis.Orientation Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The forms of the half plane are linear. -/
theorem isLinearMap_of_mem_discForms {q : (ℂ → Vec) → ℝ}
    (hq : q ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) : IsLinearMap ℝ q := by
  obtain ⟨N, z, l, -, h⟩ := mem_discForms_iff.1 hq
  exact ⟨fun ξ η => by simp [h, Finset.sum_add_distrib], fun c ξ => by simp [h, Finset.mul_sum]⟩

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {top : EndOperator} {r : Vec}
  {P : EndProblem} {σ : ℤˣ}

namespace EndProblem

/-- A comparable problem has exactly one sign. -/
theorem IsComparable.existsUnique_hasSign (R : EndRealisation top r W E) (htop : top.IsFramed r)
    (hP : P.IsComparable top r) : ∃! σ : ℤˣ, P.HasSign top r σ :=
  EndProblem.existsUnique_hasSign R htop hP.isOver hP.isFramed hP.exists_gauge

/-- The added unknowns and equations with an equation reversed, in any frame. -/
theorem gaugedBorder_update (P : EndProblem) (Φ : ℂ → Vec →L[ℂ] Vec) (i : Fin P.equations) :
    gaugedBorder { P with form := Function.update P.form i fun ξ => -P.form i ξ } Φ =
      (P.gaugedBorder Φ).negRow i := by
  refine congrArg₂ (fun Q M => (⟨P.unknowns, P.equations, fun j z => (Φ z).inverse (P.image j z),
    Q, M⟩ : Border (ℂ → Vec) (ℂ → Vec))) (funext₂ fun ξ k => ?_) (Matrix.ext fun k l => ?_)
  · change Function.update P.form i (fun ξ => -P.form i ξ) k (fun z => Φ z (ξ z)) =
      Function.update (fun k => P.form k fun z => Φ z (ξ z)) i (-P.form i fun z => Φ z (ξ z)) k
    by_cases hk : k = i
    · rw [hk]
      simp
    · simp [hk]
  · change (0 : ℝ) = (0 : Matrix (Fin P.equations) (Fin P.unknowns) ℝ).updateRow i
      (-(0 : Matrix (Fin P.equations) (Fin P.unknowns) ℝ) i) k l
    simp [Matrix.updateRow_apply]

/-- The added unknowns and equations of a problem with a further pair. -/
theorem border_addPair (P : EndProblem) (η : Fin 2 → ℂ → Vec) (q : Fin 2 → (ℂ → Vec) → ℝ) :
    (P.addPair η q).border = P.border.append ⟨2, 2,
      fun j => dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential (η j), fun ξ i => q i ξ, 0⟩ := by
  refine congrArg₂ (fun Q M => (⟨P.unknowns + 2, P.equations + 2, Fin.append P.image fun j =>
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential (η j), Q, M⟩ : Border (ℂ → Vec) (ℂ → Vec)))
    (funext₂ fun ξ i => ?_) (Matrix.ext fun i j => ?_)
  · change Fin.append P.form q i ξ = Fin.append (fun i => P.form i ξ) (fun i => q i ξ) i
    induction i using Fin.addCases <;> simp
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp <;> rfl

omit [CompleteSpace W] [CompleteSpace E] in
/-- The sections with the boundary condition of a comparable problem. -/
theorem IsComparable.exists_sections (R : EndRealisation top r W E) (hP : P.IsComparable top r) :
    ∃ U : Submodule ℝ (ℂ → Vec), (U : Set (ℂ → Vec)) = discSections Fin.elim0 P.frame r ∧
      IsLinearMap ℝ (fun u : U => dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential u) ∧
      ∀ u ∈ U, dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential u ∈ R.target := by
  obtain ⟨Φ, hΦ⟩ := hP.exists_gauge
  obtain ⟨U, C, hU, -, -, hC⟩ := R.exists_sectionChange hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2
  have h := hC _ (hΦ.gaugePotential_mem hP.isOver)
  exact ⟨U, hU, h.isLinearMap', fun u hu => h.eq u hu ▸
    C.bijOn_out.mapsTo (h.mapsTo _ (C.bijOn_back.mapsTo hu))⟩

/-- The image of a section that vanishes far out vanishes far out. -/
theorem dbarOperator_eq_zero {B : ℂ → Vec →L[ℝ] Vec} {ξ : ℂ → Vec} {ρ : ℝ}
    (h : ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → ξ z = 0) {z : ℂ} (hz : z ∈ upperHalf) (hρ : ρ + 1 ≤ ‖z‖) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ z = 0 := by
  have h1 : ξ =ᶠ[𝓝[upperHalf] z] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_norm.continuousAt.eventually_const_lt (show ρ < ‖z‖ by linarith))] with w hw hw'
    exact h w hw hw'.le
  rw [dbarOperator, if_pos (puncturedHalf_elim0 ▸ hz),
    h1.fderivWithin_eq (h1.self_of_nhdsWithin hz), fderivWithin_const_apply,
    h1.self_of_nhdsWithin hz]
  simp

variable {η : Fin 2 → ℂ → Vec} {q : Fin 2 → (ℂ → Vec) → ℝ}

omit [CompleteSpace W] [CompleteSpace E] in
/-- A dual pair added to a framed problem gives a framing with the relative sign one. -/
private theorem isFramed_addPair (R : EndRealisation top r W E) (hP : P.IsComparable top r)
    (hη : ∀ j, η j ∈ discSections (Fin.elim0 : Fin 0 → ℝ) P.frame r)
    (hq : ∀ i, q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) (h0 : ∀ i j, P.form i (η j) = 0)
    (h1 : ∀ i j, q i (η j) = if i = j then 1 else 0) : (P.addPair η q).IsFramed r ∧
      relSign (dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential)
        (discSections (Fin.elim0 : Fin 0 → ℝ) P.frame r) (discTargets (Fin.elim0 : Fin 0 → ℝ))
        (discForms (Fin.elim0 : Fin 0 → ℝ)) (P.addPair η q).border P.border = 1 := by
  obtain ⟨U, hU, hD, hDU⟩ := hP.exists_sections R
  have hf := hP.isFramed
  rw [IsFramed, ← hU, ← R.coe_target] at hf
  have hηU : ∀ j, η j ∈ U := fun j => by rw [← SetLike.mem_coe, hU]; exact hη j
  have hql : IsLinearMap ℝ fun (u : U) i => q i u :=
    ⟨fun u v => funext fun i => (isLinearMap_of_mem_discForms (hq i)).map_add _ _,
      fun c u => funext fun i => (isLinearMap_of_mem_discForms (hq i)).map_smul _ _⟩
  have h0' : ∀ j, P.border.Q (η j) = 0 := fun j => funext fun i => h0 i j
  have h1' : ∀ j, (fun i => q i (η j)) = Pi.single j 1 := fun j => funext fun i => by
    rw [h1, Pi.single_apply]
  have hz : (fun _ => (0 : ℝ)) ∈ discForms (Fin.elim0 : Fin 0 → ℝ) :=
    Submodule.zero_mem (Submodule.span ℝ _)
  constructor
  · change (P.addPair η q).border.IsFraming (dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential)
      (discSections (Fin.elim0 : Fin 0 → ℝ) P.frame r) _ _
    rw [← hU, ← R.coe_target, border_addPair]
    exact isFraming_append_dual hD hf hηU (fun j => hDU _ (hηU j)) hq hql h0' h1'
  · rw [← hU, ← R.coe_target, border_addPair,
      relSign_append_dual hD hf hz hηU (fun j => hDU _ (hηU j)) hq hql h0' h1']
    norm_num

omit [CompleteSpace W] [CompleteSpace E] in
/-- **A dual pair added to a comparable problem.** -/
theorem IsComparable.addPair (R : EndRealisation top r W E) (hP : P.IsComparable top r)
    (hη : ∀ j, η j ∈ discSections (Fin.elim0 : Fin 0 → ℝ) P.frame r)
    (hfar : ∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → η j z = 0)
    (hq : ∀ i, q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) (h0 : ∀ i j, P.form i (η j) = 0)
    (h1 : ∀ i j, q i (η j) = if i = j then 1 else 0) : (P.addPair η q).IsComparable top r := by
  refine ⟨⟨hP.isOver.1, hP.isOver.2, hP.isOver.3, hP.isOver.4⟩,
    (isFramed_addPair R hP hη hq h0 h1).1, hP.exists_gauge, ?_⟩
  obtain ⟨ρ, hρ⟩ := hP.image_far
  obtain ⟨ρ', hρ'⟩ := hfar
  refine ⟨max ρ (ρ' + 1), fun j z hz h => ?_⟩
  change Fin (P.unknowns + 2) at j
  change Fin.append P.image (fun j => dbarOperator Fin.elim0 P.potential (η j)) j z = 0
  induction j using Fin.addCases with
  | left j => rw [Fin.append_left, hρ j z hz ((le_max_left _ _).trans h)]
  | right j => rw [Fin.append_right, dbarOperator_eq_zero (hρ' j) hz ((le_max_right _ _).trans h)]

/-- A dual pair added to a comparable problem does not change the sign. -/
theorem HasSign.addPair (R : EndRealisation top r W E) (htop : top.IsFramed r)
    (hP : P.IsComparable top r) (hη : ∀ j, η j ∈ discSections (Fin.elim0 : Fin 0 → ℝ) P.frame r)
    (hq : ∀ i, q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) (h0 : ∀ i j, P.form i (η j) = 0)
    (h1 : ∀ i j, q i (η j) = if i = j then 1 else 0) (h : P.HasSign top r σ) :
    (P.addPair η q).HasSign top r σ := by
  obtain ⟨h2, h3⟩ := isFramed_addPair R hP hη hq h0 h1
  rw [← one_mul σ]
  exact h.of_eq_operator R htop hP.isOver hP.isFramed h2 rfl rfl (by rw [h3]; rfl)

/-- **An equation reversed** in a comparable problem. -/
theorem IsComparable.neg (hP : P.IsComparable top r) (i : Fin P.equations) :
    IsComparable { P with form := Function.update P.form i fun ξ => -P.form i ξ } top r := by
  refine ⟨⟨hP.isOver.1, hP.isOver.2, hP.isOver.3, hP.isOver.4⟩, ?_, hP.exists_gauge, hP.image_far⟩
  have h := hP.isFramed
  rw [IsFramed, ← gaugedBorder_id] at h
  rw [IsFramed, ← gaugedBorder_id, gaugedBorder_update]
  exact h.negRow (fun q hq => Submodule.neg_mem (Submodule.span ℝ _) hq) i

omit [CompleteSpace W] [CompleteSpace E] in
/-- Reversing an equation reverses the sign. -/
theorem HasSign.neg (R : EndRealisation top r W E) (h : P.HasSign top r σ)
    (i : Fin P.equations) :
    HasSign { P with form := Function.update P.form i fun ξ => -P.form i ξ } top r (-σ) := by
  refine ⟨h.1, fun Φ hΦ => ?_⟩
  have h1 : P.HasSignIn top r Φ σ := h.2 Φ hΦ
  rw [HasSignIn, EndOperator.Transports, ← R.coe_target] at h1
  have h2 := h1.negRow_left (fun q hq => Submodule.neg_mem (Submodule.span ℝ _) hq)
    R.target.zero_mem (fun a ha b hb => R.target.sub_mem ha hb) i
  rw [← gaugedBorder_update, R.coe_target, ← Units.val_neg] at h2
  exact h2

end EndProblem

open EndProblem in
/-- **The sign satisfies the rules.** -/
theorem exists_isSignRule_hasSign (R : EndRealisation top r W E) (htop : top.IsFramed r) :
    ∃ s, IsSignRule top r s ∧ ∀ (P : EndProblem) (σ : ℤˣ), P.IsComparable top r →
      P.HasSign top r σ → s P = σ := by
  classical
  have hex (P : EndProblem) (hP : P.IsComparable top r) := hP.existsUnique_hasSign R htop
  let s (P : EndProblem) : ℤˣ := if h : P.IsComparable top r then (hex P h).choose else 1
  have hs {P : EndProblem} (hP : P.IsComparable top r) : P.HasSign top r (s P) := by
    simp only [s, dif_pos hP]
    exact (hex P hP).choose_spec.1
  have hu {P : EndProblem} {σ : ℤˣ} (hP : P.IsComparable top r) (h : P.HasSign top r σ) :
      s P = σ := (hex P hP).unique (hs hP) h
  refine ⟨s, ⟨fun Z hZ => ?_, fun P i hP => hu (hP.neg i) ((hs hP).neg R i),
    fun P η q hP hη hfar hq h0 h1 => hu (hP.addPair R hη hfar hq h0 h1)
      ((hs hP).addPair R htop hP hη hq h0 h1)⟩, fun P σ => hu⟩
  exact (hu (hZ 1 (right_mem_Icc.2 zero_le_one)) (HasSign.of_family R htop Z.contDiff_frame
    Z.contDiffOn_potential Z.continuousOn_image Z.image_far Z.isContinuousForm
    (fun t => ⟨Z.frame_far t, Z.potential_far t⟩) Z.totallyReal (fun t ht => (hZ t ht).isFramed)
    (hs (hZ 0 (left_mem_Icc.2 zero_le_one))))).symm

end KnotContact

end
