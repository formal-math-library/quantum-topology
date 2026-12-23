/-
Operators of index zero of both signs.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SimpleCrossing
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Invariants
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Pieces

/-!
# Operators of both signs

An operator of index zero without solutions has a sign against every other one with the same end and
boundary condition.  Where a path of operators crosses those with a line of solutions the sign
changes, so both signs occur.

## Main results

* `KnotContact.EndOperator.exists_hasSign_transports`: the sign is that of transport.
* `KnotContact.EndOperator.IsCap.exists_hasSign_neg_one`: an operator of the other sign.
-/

open Filter Set SingularInstanton SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {top : EndOperator} {r : Vec}

/-- The operators with a given end have one index. -/
theorem EndRealisation.index_operator {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : EndRealisation top r W E) (htop : top.IsFramed r) {B : ℂ → Vec →L[ℝ] Vec}
    (hB : B ∈ top.potentials) : (R.operator B).toLinearMap.index = top.index := by
  have h0 : top.potential ∈ top.potentials := ⟨htop.2.2.1, 0, fun _ _ _ => rfl⟩
  have hfam := (EndOperator.isFamily_const hB).segment (EndOperator.isFamily_const h0)
    (continuousOn_id' (Icc (0 : ℝ) 1))
  have h1 := R.spaces.index_eq_of_continuousOn (fun t ht => R.realises _ (hfam.mem t ht))
    (fun t ht => R.isFredholm _ (hfam.mem t ht)) (hfam.continuousOn_operator R)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [EndOperator.segment_zero, EndOperator.segment_one] at h1
  have h2 := htop.2.2.2
  rw [← R.coe_source, ← R.coe_target] at h2
  exact h1.trans ((R.spaces.index_eq_of_isFraming (R.realises _ h0) (R.isFredholm _ h0) h2).trans
    (sub_zero _))

/-- An operator without equations has a sign, that of transport to the given one. -/
theorem EndOperator.exists_hasSign_transports {W E : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : EndRealisation top r W E) (htop : top.IsFramed r) {B : ℂ → Vec →L[ℝ] Vec}
    (hB : B ∈ top.potentials) (hf : top.Frames r noBorder B) : ∃ (C : EndOperator) (σ : ℤˣ),
      (C.frame = top.frame ∧ C.potential = B ∧ C.index = 0) ∧ C.IsFramed r ∧
        C.toProblem.HasSign top r σ ∧
          top.Transports r (fun t z => (1 - t) • B z + t • top.potential z) noBorder
            top.toProblem.border σ := by
  let C : EndOperator := (top.frame, B, ⟨0, Fin.elim0⟩)
  have e0 : noBorder = C.toProblem.border :=
    congrArg (fun Q => (⟨0, 0, Fin.elim0, Q, 0⟩ : Border (ℂ → Vec) (ℂ → Vec)))
      (funext₂ fun _ i => i.elim0)
  have hf' : C.toProblem.IsFramed r := by rwa [EndProblem.IsFramed, ← e0]
  have hP := isComparable_problem (n := 0) htop hB (fun j => j.elim0) hf'
  obtain ⟨σ, hσ, -⟩ := hP.existsUnique_hasSign R htop
  have h1 : C.toProblem.HasSignIn top r (fun _ => .id ℂ Vec) σ :=
    hσ.2 _ ⟨contDiffOn_const, fun _ _ => Function.bijective_id, ⟨0, fun _ _ _ => rfl⟩,
      fun _ _ => rfl⟩
  have e : (fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z =>
      (1 - t) • gaugePotential (fun _ => .id ℂ Vec) C.toProblem.potential z +
        t • top.potential z) =
      fun t => dbarOperator Fin.elim0 fun z => (1 - t) • B z + t • top.potential z :=
    funext fun t => dbarOperator_eq_of_forall fun z hz => by
      rw [gaugePotential_of_eventuallyEq hz (Filter.Eventually.of_forall fun _ => rfl)]
      rfl
  rw [EndProblem.HasSignIn, EndOperator.Transports, EndProblem.gaugedBorder_id, e, ← e0] at h1
  exact ⟨C, σ, ⟨rfl, rfl, rfl⟩, ⟨htop.1, htop.2.1, hB.1, hf'⟩, hσ, h1⟩

/-- **Both signs.**  Let an operator with the end and the boundary condition of an operator `top` of
index zero have a line of solutions.  It can be changed to an operator without solutions that has
the sign minus one. -/
theorem EndOperator.IsCap.exists_hasSign_neg_one (htop : top.IsCap r) (h0 : top.index = 0)
    {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ top.potentials) {κ : ℂ → Vec}
    (hκ : κ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r) {l : ℂ → Vec →L[ℝ] ℝ}
    (hl : ContDiffOn ℝ ∞ l upperHalf) (hlκ : ∀ z ∈ upperHalf, l z (κ z) = 1)
    (hκB : ∀ ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r,
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ = 0 ↔ ∃ a : ℝ, ξ = a • κ) :
    ∃ C : EndOperator, C.frame = top.frame ∧ C.potential ∈ top.potentials ∧ C.index = 0 ∧
      C.IsFramed r ∧ C.toProblem.HasSign top r (-1) := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := htop.exists_realisation
  -- a right-hand side that is not in the range
  have hκS : κ ∈ R.source := by rwa [← SetLike.mem_coe, R.coe_source]
  have hκ0 : κ ≠ 0 := fun h => by
    have h1 := hlκ Complex.I (show (0 : ℝ) ≤ Complex.I.im by simp)
    simp [h] at h1
  have hD0 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) B κ = 0 := (hκB κ hκ).2 ⟨1, (one_smul ℝ κ).symm⟩
  have hB0 := R.realises B hB
  have hker : R.operator B (R.spaces.emb ⟨κ, hκS⟩) = 0 :=
    (hB0.comm ⟨κ, hκS⟩).trans ((congrArg R.spaces.tgt (Subtype.ext hD0)).trans (map_zero _))
  obtain ⟨f, ⟨ρ, hρ⟩, hf⟩ : ∃ f : R.target, (∃ ρ : ℝ, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → f.1 z = 0) ∧
      R.spaces.tgt f ∉ (R.operator B).range := by
    have hF := R.isFredholm B hB
    obtain ⟨y, hy⟩ : ∃ y, y ∉ (R.operator B).range := by
      by_contra! h1
      have h2 := LinearMap.index_of_surjective (f := (R.operator B).toLinearMap) h1
      rw [R.index_operator htop.isFramed hB, h0, Nat.cast_inj] at h2
      have := hF.finite_ker
      have h3 : R.spaces.emb ⟨κ, hκS⟩ ∈ (R.operator B).ker := hker
      rw [Submodule.finrank_eq_zero.1 h2.symm, Submodule.mem_bot, ← map_zero R.spaces.emb] at h3
      exact hκ0 (congrArg Subtype.val (R.spaces.emb_injective h3))
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hF.isClosed_range.isOpen_compl y hy
    obtain ⟨f, hf, hfy⟩ := R.dense_tgt y η hη
    exact ⟨f, hf, hball (mem_ball_iff_norm.2 hfy)⟩
  have hfT : f.1 ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := R.coe_target ▸ f.2
  -- the operators on a line through the given one
  let b (z : ℂ) : Vec →L[ℝ] Vec := (l z).smulRight (f.1 z)
  have hb : ContDiffOn ℝ ∞ b upperHalf := hl.smulRight (puncturedHalf_elim0 ▸ hfT.2.1)
  have hfam : top.IsFamily univ fun (t : ℝ) z => B z + t • b z := by
    obtain ⟨ρ', hρ'⟩ := hB.2
    have h1 (t : ℝ) (z : ℂ) (hz : z ∈ upperHalf) (h : max ρ ρ' ≤ ‖z‖) :
        B z + t • b z = top.potential z := by
      have h2 : b z = 0 := by
        simp only [b, hρ z hz ((le_max_left _ _).trans h), ContinuousLinearMap.smulRight_zero]
      rw [h2, hρ' z hz ((le_max_right _ _).trans h)]
      module
    exact ⟨fun t _ => ⟨hB.1.add (hb.const_smul t), _, h1 t⟩,
      (hB.1.continuousOn.comp continuousOn_snd fun _ h => h.2).add
        (continuousOn_fst.smul (hb.continuousOn.comp continuousOn_snd fun _ h => h.2)),
      _, fun t _ => h1 t⟩
  have hD (t : ℝ) : dbarOperator (Fin.elim0 : Fin 0 → ℝ) (fun z => B z + t • b z) κ = t • f.1 := by
    funext z
    by_cases hz : z ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ)
    · have h1 := congrFun hD0 z
      rw [dbarOperator, if_pos hz] at h1 ⊢
      rw [add_apply, ← add_assoc, h1]
      simp [b, hlκ z (puncturedHalf_elim0 ▸ hz)]
    · rw [dbarOperator, if_neg hz, Pi.smul_apply, hfT.1 z hz, smul_zero]
  have hc : Continuous fun t : ℝ => R.operator fun z => B z + t • b z :=
    continuousOn_univ.1 (hfam.continuousOn_operator R)
  have e0 : (fun z => B z + (0 : ℝ) • b z) = B := funext fun z => by module
  have hcross := R.spaces.eventually_transportSign_neg
    (fun t => R.realises _ (hfam.mem t trivial)) (fun t => R.isFredholm _ (hfam.mem t trivial))
    (fun t => (R.index_operator htop.isFramed (hfam.mem t trivial)).trans (by rw [h0]; rfl)) hc
    hκS hκ0 (fun w hw h => (hκB w (R.coe_source ▸ hw)).1 (by rwa [e0] at h)) hD fun w hw h =>
      hf ⟨R.spaces.emb ⟨w, hw⟩, (hB0.comm ⟨w, hw⟩).trans (congrArg R.spaces.tgt
        (Subtype.ext (by rwa [e0] at h)))⟩
  rw [R.coe_source, R.coe_target] at hcross
  obtain ⟨t, h1, h2, h3⟩ : ∃ t : ℝ, top.Frames r noBorder (fun z => B z + t • b z) ∧
      top.Frames r noBorder (fun z => B z + (-t) • b z) ∧
      top.Transports r (fun s z => B z + ((1 - 2 * s) * t) • b z) noBorder noBorder (-1) :=
    hcross.exists
  obtain ⟨C, σ, ⟨hC, hCB, hC0⟩, hCf, hσ, h4⟩ :=
    top.exists_hasSign_transports R htop.isFramed (hfam.mem t trivial) h1
  obtain ⟨D, τ, ⟨hD, hDB, hD0⟩, hDf, hτ, h5⟩ :=
    top.exists_hasSign_transports R htop.isFramed (hfam.mem (-t) trivial) h2
  have e1 : (1 - 2 * (0 : ℝ)) * t = t := by ring
  have e2 : (1 - 2 * (1 : ℝ)) * t = -t := by ring
  have h6 : (σ : ℤ) = -1 * τ := (hfam.comp (L := Icc (0 : ℝ) 1) (g := fun s => (1 - 2 * s) * t)
    (by fun_prop) fun _ _ => trivial).eq_mul R ⟨htop.isFramed.2.2.1, 0, fun _ _ _ => rfl⟩
    (by rwa [e1]) (by rwa [e2]) htop.isFramed.2.2.2 h3 (by simpa only [e2]) (by simpa only [e1])
  rcases Int.units_eq_one_or τ with rfl | rfl
  · exact ⟨C, hC, hCB ▸ hfam.mem t trivial, hC0, hCf,
      (Units.ext (h6.trans (mul_one _)) : σ = -1) ▸ hσ⟩
  · exact ⟨D, hD, hDB ▸ hfam.mem (-t) trivial, hD0, hDf, hτ⟩

end KnotContact

end
