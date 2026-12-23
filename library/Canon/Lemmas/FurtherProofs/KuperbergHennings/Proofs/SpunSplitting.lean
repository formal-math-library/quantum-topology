/-
The Heegaard splitting of the closed 3-manifold spun from the disc with a cluster of holes.
-/
import Canon.Lemmas.HandleCalculus.Model.Halves
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Planar
import Canon.Lemmas.Manifold.SpunDomain.Congr
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageFun

/-!
# The splitting of the spun manifold

The closed 3-manifold spun from the disc with `n` holes is cut by the hyperplane in which the last
coordinate vanishes into two handlebodies of genus `n`. The holes can be moved and rescaled to those
of the standard handlebody.

## Main results

* `FurtherProofs.KuperbergHennings.isHeegaardSplitting_spun`.
-/

open Set Manifold.SpunDomain HandleCalculus DefectTQFT.SurgeryHQFT.OpenBook
open scoped ContDiff

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- **Equally many round holes** are carried to each other by a diffeomorphism of the plane which
preserves the orientation. -/
theorem exists_diffeo_round {c d : Fin n → Plane} {r s : ℝ} (h : IsRound c r) (h' : IsRound d s) :
    ∃ φ : OpenPartialHomeomorph Plane Plane, φ.source = univ ∧ φ.target = univ ∧ ContDiff ℝ ∞ φ ∧
      ContDiff ℝ ∞ φ.symm ∧ (∀ p, 0 < LinearMap.det (fderiv ℝ φ p : Plane →ₗ[ℝ] Plane)) ∧
      ∀ p, roundFun c r p ≤ 0 ↔ roundFun d s (φ p) ≤ 0 := by
  set e : ℂ ≃ₗᵢ[ℝ] Plane := toPlane
  set a : Fin n → ℂ := fun i => e.symm (c i)
  set b : Fin n → ℂ := fun i => e.symm (d i)
  have hn : ∀ x : Plane, ‖e.symm x‖ = ‖x‖ := e.symm.norm_map
  obtain ⟨G, δ, hG, hδ, hG1, hG0⟩ := PlanarDiscs.exists_diffeo_discs (a := a) (b := b) h.pos h'.pos
    (e.symm.injective.comp h.injective) (e.symm.injective.comp h'.injective)
    (fun i => by simpa [a, hn] using h.norm_add_lt i)
    (fun i => by simpa [b, hn] using h'.norm_add_lt i)
    (fun i j hij => by simpa [a, ← map_sub, hn] using h.two_mul_lt i j hij)
    (fun i j hij => by simpa [b, ← map_sub, hn] using h'.two_mul_lt i j hij)
  have hφ : ContDiff ℝ ∞ fun p => e (G (e.symm p)) :=
    e.contDiff.comp (hG.contDiff.comp e.symm.contDiff)
  have hdisc : ∀ (z : ℂ) (i : Fin n), ‖z - a i‖ < r ↔ ‖G z - b i‖ < s := fun z i => by
    have hr := h.pos
    have hs := h'.pos
    constructor <;> intro hz
    · rw [hG1 i z (by rw [dist_eq_norm]; linarith), add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos hs hr).le, div_mul_eq_mul_div, div_lt_iff₀ hr]
      gcongr
    · set v : ℂ := a i + (r / s) • (G z - b i) with hv
      have hvn : ‖v - a i‖ < r := by
        rw [hv, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hr hs).le,
          div_mul_eq_mul_div, div_lt_iff₀ hs]
        gcongr
      have hGv : G v = G z := by
        rw [hG1 i v (by rw [dist_eq_norm]; linarith), hv, add_sub_cancel_left, smul_smul,
          show s / r * (r / s) = 1 by field_simp, one_smul, add_sub_cancel]
      rwa [G.injective hGv] at hvn
  have hout : ∀ z : ℂ, 1 < ‖z‖ ↔ 1 < ‖G z‖ := fun z => by
    constructor <;> intro hz
    · rwa [hG0 z (by linarith)]
    · have h1 : G (G z) = G z := hG0 _ (by linarith)
      rwa [G.injective h1] at hz
  refine ⟨((e.symm.toHomeomorph.trans G).trans e.toHomeomorph).toOpenPartialHomeomorph, rfl, rfl,
    hφ, e.contDiff.comp (hG.contDiff_symm.comp e.symm.contDiff), fun p => ?_, fun p => ?_⟩
  · have h1 : HasFDerivAt (fun p => e (G (e.symm p))) _ p :=
      e.toContinuousLinearEquiv.hasFDerivAt.comp p
        ((hG.contDiff.differentiable (by simp) _).hasFDerivAt.comp p
          e.symm.toContinuousLinearEquiv.hasFDerivAt)
    refine (hG.det_pos (e.symm p)).trans_eq ?_
    change _ = LinearMap.det (fderiv ℝ (fun p => e (G (e.symm p))) p : Plane →ₗ[ℝ] Plane)
    rw [h1.fderiv]
    exact (LinearMap.det_conj _ e.toLinearEquiv).symm
  · have h1 : ∀ i, ‖e (G (e.symm p)) - d i‖ = ‖G (e.symm p) - b i‖ := fun i => by
      rw [← hn, map_sub, e.symm_apply_apply]
    change _ ↔ roundFun d s (e (G (e.symm p))) ≤ 0
    rw [h.roundFun_nonpos_iff, h'.roundFun_nonpos_iff, e.norm_map, ← hn p]
    refine and_congr ?_ (forall_congr' fun i => ?_)
    · simpa only [not_lt] using not_congr (hout (e.symm p))
    · rw [h1, ← hn (p - c i), map_sub]
      simpa only [not_lt] using not_congr (hdisc (e.symm p) i)

/-- The disc with a cluster of holes is a round configuration. -/
theorem exists_isRound_discFun (n : ℕ) : ∃ (c : Fin n → Plane) (r : ℝ), IsRound c r ∧
    ∀ p, discFun n (toPlane.symm p) ≤ 0 ↔ roundFun c r p ≤ 0 := by
  have h0 : (0 : ℝ) < 20 * (n + 1) := by positivity
  have hs : ∀ k j : Fin n, 20 * (n + 1) * ‖shrink n k.val - shrink n j.val‖ =
      ‖(k.val : ℂ) - j.val‖ := fun k j => by rw [← norm_expand_sub_slot, expand_shrink]
  have hr : IsRound (fun k : Fin n => toPlane (shrink n k.val)) (1 / (400 * (n + 1))) := by
    have hr0 : 1 / (400 * (n + 1 : ℝ)) * (20 * (n + 1)) = 1 / 20 := by field_simp; norm_num
    refine ⟨by positivity, fun k => ?_, fun k j hkj => ?_⟩
    · have h1 := norm_sub_le_of_near (n := n) (p := shrink n k.val) (k := k) (by
        rw [expand_shrink, sub_self, norm_zero]; norm_num)
      have h2 := norm_le_norm_add_norm_sub' (shrink n k.val) (4 / 5)
      have h3 : 1 / (400 * (n + 1 : ℝ)) ≤ 1 / 400 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
      norm_num at h2
      rw [toPlane.norm_map]
      linarith
    · have h1 := one_le_norm_natCast_sub fun e : k.val = j.val => hkj (Fin.ext e)
      rw [← map_sub, toPlane.norm_map, ← mul_lt_mul_iff_of_pos_right h0, mul_assoc, hr0,
        mul_comm (‖_‖), hs]
      linarith
  refine ⟨_, _, hr, fun p => ?_⟩
  rw [discFun_nonpos_iff, hr.roundFun_nonpos_iff, toPlane.symm.norm_map]
  refine and_congr Iff.rfl (forall_congr' fun k => ?_)
  rw [norm_expand_sub_slot, ← toPlane.symm.norm_map (p - _), map_sub, toPlane.symm_apply_apply,
    div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **The splitting of the spun manifold** by the last coordinate. -/
theorem isHeegaardSplitting_spun (n : ℕ) : Manifold3.IsHeegaardSplitting n
    {y : (isDefining_discFun n).Carrier | ((isDefining_discFun n).val y).2 1 ≤ 0}
    {y | 0 ≤ ((isDefining_discFun n).val y).2 1} := by
  obtain ⟨c, r, hc, hcf⟩ := exists_isRound_discFun n
  obtain ⟨d, t, hd, hdq⟩ := exists_round_eq_height n
  obtain ⟨φ, hφs, hφt, hφ, hφ', hdet, hle⟩ := exists_diffeo_round hc hd
  have hne : ∀ {f : Plane → ℝ} (h : IsDefining f), f (toPlane (-1)) = 0 → Nonempty h.Carrier :=
    fun h h0 => ⟨h.point (toPlane (-1), 0) (by rw [spinFun, h0, norm_zero]; norm_num)⟩
  have := hne (isDefining_discFun n) (by
    rw [toPlane.symm_apply_apply, discFun_of_far (by norm_num)]
    norm_num)
  have := hne hd.isDefining (by rw [roundFun, toPlane.norm_map]; norm_num)
  obtain ⟨Ψ, s, hΨs, hΨt, -, hs, hΨ, -⟩ := exists_partialDiffeomorph (isDefining_discFun n)
    hd.isDefining φ hφ.contDiffOn hφ'.contDiffOn (fun p _ => hdet p)
    fun p _ => (hcf p).trans (hle p)
  rw [hφs] at hΨs hs
  rw [hφt] at hΨt
  let e₁ : (isDefining_discFun n).Carrier ≃ₜ hd.isDefining.Carrier :=
    Ψ.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
      (hΨs.trans (by simp)) (hΨt.trans (by simp))
  let e₂ : hd.isDefining.Carrier ≃ₜ frontier (Trisection.model n) :=
    splitEquiv.symm.toHomeomorph.subtype fun q => by
      have h1 := hdq (splitEquiv.symm q)
      rw [splitEquiv.apply_symm_apply] at h1
      rw [Model.frontier_model, mem_ofPred_eq, h1]
      rfl
  have he : ∀ y, ((e₂ (e₁ y) : frontier (Trisection.model n)) : EuclideanSpace ℝ (Fin 4)) 3 =
      s ((isDefining_discFun n).val y).1 * ((isDefining_discFun n).val y).2 1 := fun y =>
    congrArg (fun q : Ambient => q.2 1) (hΨ y (by rw [hΨs]; trivial))
  have h1 := (Model.isHeegaardSplitting_halves n).1.symm.image (e₁.trans e₂).symm
  rw [(e₁.trans e₂).symm.image_eq_preimage_symm, (e₁.trans e₂).symm.image_eq_preimage_symm] at h1
  have h2 : ∀ y, 0 < s ((isDefining_discFun n).val y).1 := fun y => hs _ trivial
  convert h1 using 1
  · ext y
    change _ ↔ 0 ≤ -1 * ((e₂ (e₁ y) : frontier (Trisection.model n)) : EuclideanSpace ℝ (Fin 4)) 3
    rw [he, neg_one_mul, neg_nonneg, ← not_lt, mul_pos_iff_of_pos_left (h2 y), not_lt]
    rfl
  · ext y
    change _ ↔ 0 ≤ 1 * ((e₂ (e₁ y) : frontier (Trisection.model n)) : EuclideanSpace ℝ (Fin 4)) 3
    rw [he, one_mul, mul_nonneg_iff_of_pos_left (h2 y)]
    rfl

end FurtherProofs.KuperbergHennings
