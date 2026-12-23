/-
The signs of discs turned about, for framed targets.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PositiveFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedFields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.DroppedSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TargetSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedLevel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedRigid

/-!
# Signs of discs turned about

The linearised equation of a disc is compared with that of the disc turned about in the coordinate
of a closed disc.  For this the variations at one puncture are dropped, the one that goes to
infinity or comes from it, so that both equations have the same added unknowns.

## Main results

* `KnotContact.FramedTarget.HasSign.turn`: the sign of a disc turned about.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open LinkCoordinates (turnedPoint)

variable {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin (k + 1) → ℝ} {u U U' : ℂ → Phase}
  {ends ends' : Fin (k + 1) → ℂ → Phase} {r : Vec} {s : Fin (k + 1) → Vec}
  {κ : Option (Fin (k + 1)) → ℝ} {top top' C' : EndOperator} {E : Fin (k + 1) → EndOperator}
  {σ σ' τ τ' : ℤˣ} {ρ R₀ : ℝ} {n : ℕ} {i i' : ℤ} {Q Q' : Fin n → (ℂ → Vec) → ℝ}

/-- The linearised equation with the velocities `e` as added unknowns. -/
private def withUnknowns (T : FramedTarget) {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase) (r : Vec)
    {m : ℕ} (e : Fin m → ℂ → Vec) : DiscProblem :=
  { T.problem x u r with
    unknowns := m
    image := fun j => dbarOperator x (T.potential u) (e j) }

private theorem eq_neg_of_turned (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex)
    (h : T.HasEndSpeeds x u r κ) (hκ : 0 < κ (some 0) * κ none)
    (hu' : IsDisc L T.acs (turnedPoint x) (fun z => u (x 0 - z⁻¹)) U' ends')
    (h' : T.HasEndSpeeds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (s 0) (turnedSpeeds κ))
    (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|)
    (hP : (T.problem x u r).HasIndex i)
    (hP' : (T.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (s 0)).HasIndex i')
    (htop : top.IsCap r) (hC' : C'.IsCap r) (hE : ∀ i, (E i).IsCap (s i)) (htop' : top'.IsCap (s 0))
    (hC : top.IsOpposite C' R₀) (hτ : ∀ᶠ R in atTop, top.HasGluedSign C' r R τ)
    (hτ' : ∀ᶠ R in atTop, top'.HasGluedSign (E 0) (s 0) R τ')
    (hE0 : ∀ i, (E 0).forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ))
    (hC0 : ∀ i, C'.forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ)) (hr : r ≠ 0) (hs : s 0 ≠ 0)
    (hQf : ∀ i, Q i (T.motionField x u (outerMotion x ρ)) = 0)
    (hQ' : ∀ i ξ, Q' i ξ = Q i fun z => ξ ((x 0 - z)⁻¹))
    (H : let P := withUnknowns T x u r fun j => T.motionField x u (innerMotion x κ ρ j)
      P.HasEnds top E ∧ P.IsFramedBy Q ∧ P.HasSign top E Q σ)
    (H' : let P := withUnknowns T (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (s 0) fun j =>
        T.motionField (turnedPoint x) (fun z => u (x 0 - z⁻¹)) fun z =>
          z ^ 2 * innerMotion x κ ρ j (x 0 - z⁻¹)
      let E' : Fin (k + 1) → EndOperator := Fin.snoc (fun i => E i.succ) C'
      P.HasEnds top' E' ∧ P.IsFramedBy Q' ∧ P.HasSign top' E' Q' σ') :
    τ' * σ' = -((-1) ^ ((E 0).index * (∑ i : Fin k, (E i.succ).index + C'.index)) * (τ * σ)) := by
  obtain ⟨hf, hf0, hfF, ⟨c, -, hfc⟩, hfx, hf₀, hf₁⟩ := h.outerMotion_mem hu hT h' hρ hx
  obtain ⟨-, -, -, hψ⟩ := h.innerMotion_mem_turned hu hT h' hu' hρ hx
  obtain ⟨j, hP₁⟩ := hP.exists_of_image H.2.1.1
  obtain ⟨j', hP₁'⟩ := hP'.exists_of_image H'.2.1.1
  refine DiscProblem.HasSign.turned hu.strictMono (fun t _ => ?_) (fun z hz => ?_) (fun j z hz =>
    (hψ j z hz).2) hQ' (even_two.mul_left k) hP₁ hP₁' htop hC' hE htop' H.1 H'.1 hC H.2.1
      H'.2.1 H.2.2 H'.2.2 hτ hτ' hE0 hC0 hr hs hf hf0 hfF hfc hfx hf₀ hf₁ hκ hQf
  · change T.boundaryFrame (fun z => u (x 0 - z⁻¹)) t = T.boundaryFrame u (x 0 - t⁻¹)
    simp [FramedTarget.boundaryFrame]
  · refine (hu.potential_comp hT (isHalfPlaneMap_turn x) (fun _ _ => rfl) hz).trans ?_
    rw [deriv_turn, map_inv₀, map_pow]
    rfl

/-- The disc turned about has a sign. -/
private theorem exists_hasSign_turn {m : ℕ} {x : Fin m → ℝ} {ends : Fin m → ℂ → Phase}
    {E : Fin m → EndOperator} {s : Fin m → Vec} {κ : Option (Fin m) → ℝ} {v : Fin n → ℂ → Vec}
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) (he : T.HasInvariantEnds x u U ends r κ)
    (hP : (T.problem x u r).HasIndex n) (hreg : (T.problem x u r).IsRegular)
    (hends : (T.problem x u r).HasEnds top E) (htop : top.IsCap r) (hE : ∀ i, (E i).IsCap (s i))
    (hn : n + ∑ i, (E i).index = m * 2 + top.index) (hv : ∀ i, T.IsSolution x u r (v i))
    (hli : LinearIndependent ℝ v) : ∃ σ, T.HasSign x u r v top E σ := by
  have hx := hu.strictMono.injective
  have hs := hu.contDiffOn_endVariation hT
  exact (FramedTarget.existsUnique_hasSign hs hP htop hE hends hn hv
    (FramedTarget.exists_isPositiveFraming hP hreg hs (setOf_cutoffRadius_lt_im hx)
      (fun z hz => cutoffRadius_lt_norm_sub _ hz) (fun ξ hξ c hc h0 =>
        hu.eq_zero_of_eqOn_of_isInvariantFrame hT
          (fun i => ⟨he.ne_zero _, he.isCylinderMap i, he.exists_frame i⟩)
          (isOpen_lt continuous_const Complex.continuous_im) (nonempty_cutoffRadius_lt_im hx)
          (fun z hz => cutoffRadius_lt_norm_sub _ hz) hξ hc fun z hz => h0 z hz.1) hv hli)).exists

/-- An equation that sees the scaling of covectors alone. -/
private theorem exists_form {m : ℕ} {x : Fin m → ℝ}
    (h : ∃ Q, T.IsPositiveFraming x u r (T.symmetries x u 3) Q) :
    ∃ q ∈ discForms x, q (T.translationField x u) = 0 ∧ q (T.scalingField x u) = 0 ∧
      q (T.radialField x u) = 1 := by
  obtain ⟨Q, -, hQ, hdet⟩ := h
  let A : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => Q i (T.symmetries x u 3 j)
  have hA : IsUnit A.det := hdet.ne'.isUnit
  have hq (j) : (∑ i, A⁻¹ 2 i • Q i) (T.symmetries x u 3 j) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 j := by
    rw [← Matrix.nonsing_inv_mul A hA, Matrix.mul_apply, Finset.sum_apply]
    rfl
  exact ⟨∑ i, A⁻¹ 2 i • Q i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hQ.2.1 i),
    (hq 0).trans (by simp), (hq 1).trans (by simp), (hq 2).trans (by simp)⟩

/-- **The sign of a disc turned about.** -/
theorem FramedTarget.HasSign.turn (hn : n = 2 ∨ n = 3) (hJ : n = 3 → IsCylindrical T.acs)
    (hσ : T.HasSign x u r (T.symmetries x u n) top E σ) (hu : IsDisc L T.acs x u U ends)
    (hT : T.IsComplex) (he : T.HasInvariantEnds x u U ends r κ) (hκ : ∀ e, 0 < κ e)
    (hu' : IsDisc L T.acs (turnedPoint x) (fun z => u (x 0 - z⁻¹)) U' ends')
    (he' : T.HasInvariantEnds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) U' ends' (s 0)
      (turnedSpeeds κ))
    (hP : (T.problem x u r).HasIndex n)
    (hP' : (T.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (s 0)).HasIndex n)
    (hreg' : (T.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (s 0)).IsRegular)
    (hends : (T.problem x u r).HasEnds top E)
    (hends' : (T.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (s 0)).HasEnds top'
      (Fin.snoc (α := fun _ => EndOperator) (fun i => E i.succ) C'))
    (htop : top.IsCap r) (hC' : C'.IsCap r) (hE : ∀ i, (E i).IsCap (s i)) (htop' : top'.IsCap (s 0))
    (hi' : n + (∑ i : Fin k, (E i.succ).index + C'.index) = (k + 1) * 2 + top'.index)
    (hi : (E 0).index + top'.index = 4)
    (hC : top.IsOpposite C' R₀) (hτ : ∀ᶠ R in atTop, top.HasGluedSign C' r R 1)
    (hτ' : ∀ᶠ R in atTop, top'.HasGluedSign (E 0) (s 0) R (-(-1) ^ (E 0).index))
    (hE0 : ∀ i, (E 0).forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ))
    (hC0 : ∀ i, C'.forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ)) (hr : r ≠ 0) (hs : s 0 ≠ 0) :
    T.HasSign (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (s 0)
      (T.symmetries (turnedPoint x) (fun z => u (x 0 - z⁻¹)) n) top'
      (Fin.snoc (α := fun _ => EndOperator) (fun i => E i.succ) C')
      (-((-1) ^ (n * (E 0).index) * σ)) := by
  have hsol := hu.isSolution_symmetries hT he hJ
  have hsol' := hu'.isSolution_symmetries hT he' hJ
  have h := hu.hasEndSpeeds hT he
  have h' := hu'.hasEndSpeeds hT he'
  have hE' : ∀ i, (Fin.snoc (α := fun _ => EndOperator) (fun i => E i.succ) C' i).IsCap
      (Fin.snoc (α := fun _ => Vec) (fun i => s i.succ) r i) :=
    Fin.lastCases (by simpa using hC') fun i => by simpa using hE i.succ
  have hli : LinearIndependent ℝ (T.symmetries x u n) := by
    obtain ⟨⟨Q, -, hQ, hdet⟩, -⟩ := hσ
    refine Fintype.linearIndependent_iff.2 fun g hg => congrFun <|
      Matrix.eq_zero_of_mulVec_eq_zero hdet.ne' (funext fun i => ?_)
    have hl : IsLinearMap ℝ (Q i) := isLinearMap_discForm (hQ.2.1 i)
    have h0 := congrArg (hl.mk' (Q i)) hg
    rw [map_sum, map_zero] at h0
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
  obtain ⟨σ', hσ'⟩ := exists_hasSign_turn hu' hT he' hP' hreg' hends' htop' hE'
    (by simpa [Fin.sum_univ_castSucc] using hi') hsol'
    (h.linearIndependent_symmetries_turn hu hT hr h' hu' hn hli)
  have hpar : (-1 : ℤˣ) ^ ((E 0).index * (∑ i : Fin k, (E i.succ).index + C'.index)) =
      (-1) ^ ((n + 1) * (E 0).index) := by
    refine neg_one_pow_congr ?_
    rw [Nat.even_mul, Nat.even_mul]
    simp only [Nat.even_iff]
    omega
  suffices σ' = -((-1) ^ (n * (E 0).index) * σ) from this ▸ hσ'
  have hc₀ : 0 < κ (some 0) * κ none := mul_pos (hκ _) (hκ _)
  have hx := four_mul_cutoffRadius_lt hu.strictMono.injective
  rcases hn with rfl | rfl
  · have hρ := cutoffRadius_pos hu.strictMono.injective
    obtain ⟨he0, heT, hes⟩ := h.innerMotion_mem hu hT hρ hx
    obtain ⟨he0', heT', ⟨M, hM, hes'⟩, hee⟩ := h.innerMotion_mem_turned hu hT h' hu' hρ hx
    have H := hσ.dropEnd_two hu hT h hsol hP htop hE hends (d := 0) (M := 1) (τ := 1) he0
      (fun j => (heT j).1) (fun j => (heT j).2) (by simp) (by simpa [Matrix.one_apply] using hes)
        (by simpa using hκ _)
    have H' := hσ'.dropEnd_two hu' hT h' hsol' hP' htop' hE' hends' (d := Fin.last k) (τ := -1) he0'
      (fun j => (heT' j).1) (fun j => (heT' j).2) hM hes' (by simpa [turnedSpeeds] using hκ none)
    have key := eq_neg_of_turned (Q := Fin.elim0) (σ' := -1 * σ') hu hT h hc₀ hu' h' hρ hx hP hP'
      htop hC' hE htop' hC hτ hτ' hE0 hC0 hr hs (fun i => i.elim0) (fun i => i.elim0) H H'
    rw [hpar, mul_comm (2 + 1), pow_mul] at key
    rw [mul_comm 2, pow_mul]
    generalize (-1 : ℤˣ) ^ (E 0).index = ε at key ⊢
    obtain rfl | rfl := Int.units_eq_one_or ε
    · simpa [pow_succ] using key
    · simpa [pow_succ, neg_eq_iff_eq_neg] using key
  · obtain ⟨q, hq, hq0, hq1, hq2⟩ := exists_form hσ.1
    obtain ⟨g, hg, hqg⟩ := exists_finsupp_of_mem_discForms hq
    have hl : IsLinearMap ℝ q := isLinearMap_discForm hq
    obtain ⟨ρ, hρ, hx, hgρ⟩ : ∃ ρ > 0, (∀ i j, i ≠ j → 4 * ρ < |x i - x j|) ∧
        ∀ z ∈ g.support, ∀ i, 2 * ρ ≤ ‖z - x i‖ := by
      have h1 (i) (z) (hz : z ∈ g.support) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 2 * ρ < ‖z - x i‖ :=
        nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const
          (norm_pos_iff.2 (sub_ne_zero.2 ((hg z hz).2 i))))
      obtain ⟨ρ, h2, h3⟩ := ((eventually_all.2 fun i => (eventually_all_finset g.support).2
        (h1 i)).and (Ioc_mem_nhdsGT (cutoffRadius_pos hu.strictMono.injective))).exists
      exact ⟨ρ, h3.1, fun i j hij => (mul_le_mul_of_nonneg_left h3.2 (by norm_num)).trans_lt
        (hx i j hij), fun z hz i => (h2 i z hz).le⟩
    obtain ⟨he0, heT, hes⟩ := h.innerMotion_mem hu hT hρ hx
    obtain ⟨he0', heT', ⟨M, hM, hes'⟩, hee⟩ := h.innerMotion_mem_turned hu hT h' hu' hρ hx
    obtain ⟨-, -, -, ⟨c, hfc, -⟩, -⟩ := h.outerMotion_mem hu hT h' hρ hx
    have hqe (j) : ∀ z ∈ g.support, T.motionField x u (innerMotion x κ ρ j) z = 0 := fun z hz => by
      rw [FramedTarget.motionField, FramedTarget.field, innerMotion,
        Gluing.bump_eq_zero hρ (hgρ z hz _), zero_smul, map_zero, map_zero, ite_self]
    have hqc {ξ η : ℂ → Vec} (h : ∀ z ∈ g.support, ξ z = η z) : q ξ = q η := by
      rw [hqg]
      exact Finset.sum_congr rfl fun z hz => congrArg (g z) (h z hz)
    have hqe' (j) : q (T.motionField x u (innerMotion x κ ρ j)) = 0 :=
      (hqc (hqe j)).trans hl.map_zero
    have H := hσ.dropEnd_three hu hT h hsol hP htop hE hends (d := 0) (M := 1) (τ := -1) he0
      (fun j => (heT j).1) (fun j => (heT j).2) (by simp) (by simpa [Matrix.one_apply] using hes)
        hq hqe' (by
          rw [hl.map_sub, hl.map_sub, hl.map_smul, hl.map_smul, hq0, hq1, hq2]
          simpa using hκ _)
    have H' := hσ'.dropEnd_three hu' hT h' hsol' hP' htop' hE' hends' (d := Fin.last k) (τ := 1)
      he0' (fun j => (heT' j).1) (fun j => (heT' j).2) hM hes'
        (q := fun ξ => q fun z => ξ (x 0 - z)⁻¹)
        (EndOperator.comp_mem_discForms (fun z hz => (isHalfPlaneMap_turnInv x).mapsTo (hg z hz))
          (congrFun hqg)) (fun j => (hqc fun z hz => ?_).trans hl.map_zero) ?_
    rotate_left
    · refine ((hee j _ ((isHalfPlaneMap_turnInv x).mapsTo (hg z hz))).1.trans ?_)
      rw [inv_inv, sub_sub_cancel]
      exact hqe j z hz
    · have h1 : q (κ none • T.radialField x u -
          (T.scalingField x u - x 0 • T.translationField x u)) = κ none := by
        simp [hl.map_sub, hl.map_smul, hq0, hq1, hq2]
      rw [Units.val_one, Int.cast_one, one_mul]
      refine (hκ none).trans_eq (h1.symm.trans (hqc fun z hz => ?_))
      have h2 := hu.scalingField_turn (T := T) (hg z hz)
      rw [FramedTarget.motionField, hu.field_fderivWithin hT] at h2
      simp only [Pi.sub_apply, Pi.smul_apply, h2, T.radialField_turn u (hg z hz)]
      rw [FramedTarget.scalingField, hu.field_fderivWithin hT]
      simp only [turnedPoint, turnedSpeeds, Option.elim_some, Fin.snoc_last]
      match_scalars <;> simp
    have key := eq_neg_of_turned (Q := fun _ => q) (σ' := 1 * σ') hu hT h hc₀ hu' h' hρ hx hP hP'
      htop hC' hE htop' hC hτ hτ' hE0 hC0 hr hs (fun _ => by
        rw [hfc, hl.map_add, hl.map_sub, hl.map_smul, hq1, hq0, ← hl.mk'_apply, map_sum]
        simp [hqe']) (fun _ _ => rfl) H H'
    rw [hpar, mul_comm (3 + 1), pow_mul] at key
    rw [mul_comm 3, pow_mul]
    generalize (-1 : ℤˣ) ^ (E 0).index = ε at key ⊢
    obtain rfl | rfl := Int.units_eq_one_or ε
    · simpa [pow_succ, neg_eq_iff_eq_neg] using key
    · simpa [pow_succ, neg_eq_iff_eq_neg] using key

end KnotContact

end
