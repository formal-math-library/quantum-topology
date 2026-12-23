/-
Curves near a page consist of points of the page and heights.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.SlabDisc

/-!
# Curves near a page

A smooth curve near the page of angle `π` of an open book with an explicit page consists of a smooth
curve in the page and of smooth heights.  The turn of the pages moves the height only, so a contact
form with a slab chart is positive along the turn.

## Main results

* `ContactClass.IsBookPage.exists_pageCurve`: the curve in the page.
* `ContactClass.IsBookPage.apply_velocity_pos`: the form is positive along the turn.
-/

open Set Filter Function Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {M : Type} [TopologicalSpace M]
  [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] {H : ℝ → M → M} {j : P → M} {φ : P → Y}

/-- Near the page of angle `π` the angle is far from the seam. -/
theorem IsBookPage.neg_one_mul_mem_slitPlane (h : IsBookPage o π T H j B lam φ) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (hπ : |seamAngle (-1) (π x)| < 1 / 4) :
    -1 * π x ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h3 => ?_, fun h3 => ?_⟩
  · have h4 : |Complex.arg (-1 * π x) - Complex.arg (- -1)| < 1 / 4 := hπ
    rw [h3, neg_neg, Complex.arg_one, sub_zero, abs_of_pos Real.pi_pos] at h4
    exact Real.pi_gt_three.not_ge (h4.le.trans (by norm_num))
  · have h4 := (h.isOpenBook.1 x hx).2.1
    rw [(mul_eq_zero.1 h3).resolve_left (by norm_num), norm_zero] at h4
    exact zero_ne_one h4

variable [Nonempty P]

/-- **Curves near a page.** -/
theorem IsBookPage.exists_pageCurve [T2Space M] (h : IsBookPage o π T H j B lam φ) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hγW : ∀ u, γ u ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
      |seamAngle (-1) (π (γ u))| < 1 / 4) :
    ContDiff ℝ ∞ (fun u => seamAngle (-1) (π (γ u))) ∧ ∃ p : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ p ∧
      ∀ u, j (p u) = H (-seamAngle (-1) (π (γ u))) (γ u) ∧
        φ (p u) = pageCoord π H j φ (-1) (γ u) ∧ π (j (p u)) = -1 ∧
        j (p u) ∉ (T.scale (1 / 2) (by norm_num)).closedTube := by
  have hL := fun u => notMem_binding (hγW u).1
  have hs := fun u => h.neg_one_mul_mem_slitPlane (hL u) (hγW u).2
  have hp := fun u => invFun_eq (h.exists_apply_eq (c := -1) (by simp) (hL u))
  refine ⟨contDiff_iff_contDiffAt.2 fun u => ?_, fun u => invFun j (H (-seamAngle (-1) (π (γ u)))
    (γ u)), fun u => ?_, fun u => ⟨hp u, rfl, ?_, ?_⟩⟩
  · exact (((contDiffAt_seamAngle (hs u)).contMDiffAt.comp u
      ((h.isOpenBook.1 _ (hL u)).1.comp u (hγ u)))).contDiffAt
  · exact (h.contMDiffAt_invFun (by simp) (hL u) (hs u)).comp u (hγ u)
  · rw [hp, h.angle_turn _ _ (hL u)]
    nth_rw 2 [← neg_exp_seamAngle (c := -1) (by simp) (h.isOpenBook.1 _ (hL u)).2.1]
    rw [mul_neg, ← Complex.exp_add]
    simp
  · rw [hp]
    exact h.turn_notMem_closedTube (hγW u).1 _

/-- **The form is positive along the turn** in a slab chart about the page of angle `π`. -/
theorem IsBookPage.apply_velocity_pos [T2Space M] (h : IsBookPage o π T H j B lam φ)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ}
    (hW : B.IsSlabChart lam α C
      {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ |seamAngle (-1) (π x)| < 1 / 4}
      (fun x => seamAngle (-1) (π x)) (pageCoord π H j φ (-1))) {x : M}
    (hx : x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ |seamAngle (-1) (π x)| < 1 / 4) :
    0 < α x ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s x) 0 (1 : ℝ)] := by
  have hπ := Real.pi_gt_three
  have h1 := abs_lt.1 hx.2
  have hL := notMem_binding hx.1
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, seamAngle (-1) (π (H s x)) = seamAngle (-1) (π x) + s ∧
      pageCoord π H j φ (-1) (H s x) = pageCoord π H j φ (-1) x := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with s hs
    have h3 : seamAngle (-1) (π (H s x)) = seamAngle (-1) (π x) + s := by
      refine seamAngle_neg_one_eq ?_ ⟨by linarith [h1.1, hs.1], by linarith [h1.2, hs.2]⟩
      rw [h.angle_turn s x hL]
      nth_rw 2 [← neg_exp_seamAngle (c := -1) (by simp) (h.isOpenBook.1 x hL).2.1]
      rw [mul_neg, ← Complex.exp_add]
      push_cast
      ring_nf
    refine ⟨h3, ?_⟩
    rw [pageCoord, pageCoord, h3, ← h.turn_add]
    ring_nf
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s x) 0 :=
    (h.contMDiff_turn.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hn := hW.isOpen.mem_nhds hx
  have h3 := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((hW.contMDiffOn_fst.contMDiffAt hn).mdifferentiableAt (by simp)) hc (h.turn_zero x) (1 : ℝ)
  have h4 := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((hW.contMDiffOn_snd.contMDiffAt hn).mdifferentiableAt (by simp)) hc (h.turn_zero x) (1 : ℝ)
  have h5 : (fun x => seamAngle (-1) (π x)) ∘ (fun s => H s x) =ᶠ[𝓝 0]
      fun s => seamAngle (-1) (π x) + s := h2.mono fun s hs => hs.1
  have h6 : pageCoord π H j φ (-1) ∘ (fun s => H s x) =ᶠ[𝓝 0]
      fun _ => pageCoord π H j φ (-1) x := h2.mono fun s hs => hs.2
  rw [h5.mfderiv_eq, mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id] at h3
  rw [h6.mfderiv_eq, mfderiv_const] at h4
  have h7 : lam (pageCoord π H j φ (-1) x) ![(0 : EuclideanSpace ℝ (Fin 2))] = 0 :=
    ContinuousAlternatingMap.map_coord_zero _ 0 rfl
  refine lt_of_lt_of_eq ?_ ((hW.apply_eq x hx _).trans (congrArg₂ (fun (a : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) => C * a + lam (pageCoord π H j φ (-1) x) ![b])
      h3.symm h4.symm)).symm
  refine lt_of_lt_of_eq hW.pos (Eq.symm ?_)
  exact (congrArg (C * 1 + ·) h7).trans (by ring)

end ContactClass
