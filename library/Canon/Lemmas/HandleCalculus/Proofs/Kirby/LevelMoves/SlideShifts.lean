/-
Shifts, times and split models for the cases of a slide.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.MiddleShift
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideModel
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents

/-!
# Tools for the cases of a slide

A shift of the middle loop of height one, cores with their time turned, and models split into the
surgered components and the others.

## Main definitions

* `HandleCalculus.middleShift`: the shift of height one.

## Main results

* `HandleCalculus.isMiddleShift_middleShift`: its small multiples are shifts.
* `HandleCalculus.isCores_retime`, `HandleCalculus.coreBand_retime`: cores with turned time.
* `HandleCalculus.exists_model_split`: split models.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold)

namespace HandleCalculus

/-- The shift of the middle loop of height one. -/
def middleShift (s : ℝ) : ℝ := Cerf.periodize (fun q => Cerf.bump (q.1 * 20)) (s, 0)

/-- It is smooth. -/
theorem contDiff_middleShift : ContDiff ℝ ∞ middleShift :=
  (Cerf.contDiff_periodize ((Cerf.contDiff_bump.comp (contDiff_id.mul contDiff_const)).comp
      contDiff_fst) (show (3 / 40 : ℝ) < π by linarith [pi_gt_three])
    fun t _ ht => Cerf.bump_eq_zero (by rw [abs_mul]; norm_num; linarith)).comp
    (contDiff_id.prodMk contDiff_const)

/-- The period is `2π`. -/
theorem periodic_middleShift : Periodic middleShift (2 * π) := fun _ => Cerf.periodize_add _ _ _

/-- At the middle it is one. -/
theorem middleShift_zero : middleShift 0 = 1 := by
  have h := Cerf.periodize_eq (fun q : ℝ × ℂ => Cerf.bump (q.1 * 20)) 0
    (show (0 : ℝ) ∈ Ioc (-π) π from ⟨by linarith [pi_pos], pi_pos.le⟩) 0
  simpa [middleShift, Cerf.bump_eq_one] using h

/-- Small multiples of the shift of height one are shifts. -/
theorem isMiddleShift_middleShift {r c : ℝ} (h : |c| ≤ r) :
    IsMiddleShift r fun s => c * middleShift s where
  contDiff := contDiff_const.mul contDiff_middleShift
  periodic s := congrArg (c * ·) (periodic_middleShift s)
  abs_le s := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg c)
      (abs_le.2 ⟨by linarith [(Cerf.bump_mem_Icc (toIocMod two_pi_pos (-π) s * 20)).1,
        show middleShift s = Cerf.bump (toIocMod two_pi_pos (-π) s * 20) from rfl],
        (Cerf.bump_mem_Icc _).2⟩)).trans h
  eq_zero t ht ht' := by
    have e := Cerf.periodize_eq (fun q : ℝ × ℂ => Cerf.bump (q.1 * 20)) 0 ht 0
    rw [Int.cast_zero, zero_mul, add_zero, Cerf.bump_eq_zero (by
      rw [abs_mul]; norm_num; linarith)] at e
    simp [middleShift, e]

/-- Cores with the time shifted are cores. -/
theorem isCores_retime {Z : ClosedOrientedManifold 3} {m : ℕ} {Γ : Fin m → ℝ × ℂ → Z.carrier}
    (h : Cerf.IsCores Γ) (δ : Fin m → ℝ) :
    Cerf.IsCores fun l p => Γ l (p.1 - δ l, p.2) where
  contMDiff l := (h.contMDiff l).comp
    (Cerf.contMDiff_prod_of_contDiff ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))
  periodic l t w := by
    show Γ l (t + 2 * π - δ l, w) = Γ l (t - δ l, w)
    rw [add_sub_right_comm, h.periodic]
  mfderiv_bijective l s := by
    refine Cerf.bijective_mfderiv_comp_prod (Ψ := fun p : ℝ × ℂ => (p.1 - δ l, p.2))
      (h.contMDiff l) ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
      (h.mfderiv_bijective l _) ?_
    rw [show (fun p : ℝ × ℂ => (p.1 - δ l, p.2)) = fun p => p - (δ l, 0) from
      funext fun p => Prod.ext rfl (sub_zero _).symm, fderiv_sub_const, fderiv_fun_id]
    exact bijective_id
  injective l j s t e := by
    obtain ⟨rfl, n, hn⟩ := h.injective l j _ _ e
    exact ⟨rfl, n, by linarith⟩

/-- The framed cores after a shift of the time. -/
theorem coreBand_retime {Z : ClosedOrientedManifold 3} {m : ℕ} {Γ : Fin m → ℝ × ℂ → Z.carrier}
    (h : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (Γ l)) (δ : Fin m → ℝ) (l : Fin m)
    (t : ℝ) :
    coreBand (fun l p => Γ l (p.1 - δ l, p.2)) l t =
      ⟨Γ l (2 * π * t - δ l, 0), mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Γ l)
        (2 * π * t - δ l, 0) ((0 : ℝ), (1 : ℂ))⟩ := by
  set Ψ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 - δ l, p.2)
  have hΨ : ContDiff ℝ ∞ Ψ := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv _ (𝓡 3) (Γ l ∘ Ψ) (2 * π * t, 0) _ = _
  have hd : fderiv ℝ Ψ (2 * π * t, 0) = ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
    rw [show Ψ = fun p => p - (δ l, 0) from funext fun p => Prod.ext rfl (sub_zero _).symm,
      fderiv_sub_const, fderiv_fun_id]
  rw [mfderiv_comp _ ((h l).mdifferentiableAt (by simp))
    ((Cerf.contMDiff_prod_of_contDiff hΨ).mdifferentiableAt (by simp)),
    Cerf.mfderiv_prod_eq_fderiv, hd]
  rfl

/-- The turned time of the piece which moves is the time of the link. -/
theorem loopTime_retime {m : ℕ} (i₀ l : Fin m) (t : ℝ) :
    loopTime i₀ l (2 * π * t - if l = i₀ then π / 2 else 0) = t := by
  by_cases h : l = i₀ <;> simp only [loopTime, h, if_true, if_false, middleTime] <;> field_simp <;>
    ring

/-- A model of a link isotopic to one that contains the components of `K` is a model of the join
of `K` and the other components. -/
theorem exists_model_split {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {V A K : SpatialFramedLink} {m : ℕ} {q : Fin n ≃ Fin V.numComponents}
    {F : Fin V.numComponents ≃ Fin A.numComponents}
    (P : Fin (K.numComponents + m) ≃ Fin A.numComponents) (j : Fin m ↪ Fin A.numComponents)
    (hj : ∀ l, j l = P (Fin.natAdd K.numComponents l))
    (hl : ∀ x, A.curve (P (Fin.castAdd m x)) = K.curve x ∧
      A.framing (P (Fin.castAdd m x)) = K.framing x)
    (hm : HasModel L V q) (hi : V.IsIsotopicVia A F) :
    ∃ h : K.IsApart (A.selectComponents j),
      HasModel L (K.join (A.selectComponents j) h) ((q.trans F).trans P.symm) := by
  have hap : K.IsApart (A.selectComponents j) := fun x y s t e => by
    have e' := (A.eq_imp (P (Fin.castAdd m x)) (j y) s t (by rw [(hl x).1]; exact e)).1
    have h' : (x : ℕ) = K.numComponents + (y : ℕ) :=
      congrArg Fin.val (P.injective (e'.trans (hj y)))
    exact absurd x.isLt (by omega)
  have hvia : A.IsIsotopicVia (K.join (A.selectComponents j) hap) P.symm := by
    refine isIsotopicVia_of_curve_eq (U := A) (U' := K.join (A.selectComponents j) hap) P.symm
      (fun y => ?_) fun y => ?_
    all_goals obtain ⟨x, rfl⟩ := P.surjective y
    · refine (congrArg (K.join (A.selectComponents j) hap).curve (P.symm_apply_apply x)).trans ?_
      induction x using Fin.addCases with
      | left x => exact (SpatialFramedLink.join_curve_left hap x).trans (hl x).1.symm
      | right x =>
        exact (SpatialFramedLink.join_curve_right hap x).trans (congrArg A.curve (hj x))
    · refine (congrArg (K.join (A.selectComponents j) hap).framing (P.symm_apply_apply x)).trans ?_
      induction x using Fin.addCases with
      | left x => exact (SpatialFramedLink.join_framing_left hap x).trans (hl x).2.symm
      | right x =>
        exact (SpatialFramedLink.join_framing_right hap x).trans (congrArg A.framing (hj x))
  refine ⟨hap, (Equiv.trans_assoc q F P.symm) ▸
    hm.isotopicVia (V := K.join (A.selectComponents j) hap) (r := fun _ => false)
      (E := F.trans P.symm) ?_⟩
  have h0 : (V.reverseComponents fun _ => false).IsIsotopicVia V (Equiv.refl _) :=
    isIsotopicVia_of_curve_eq (U := V.reverseComponents fun _ => false) (U' := V) (Equiv.refl _)
      (fun _ => rfl) fun _ => rfl
  exact h0.trans (hi.trans hvia)

end HandleCalculus

end
