/-
The box round a crossing of a family with the axis of a tube.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.EventData
import Canon.Lemmas.LatticeConjectures.Skein.Removal.UnitSquash
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# The box round a crossing

The coordinates at a crossing, scaled to the size of the data and composed with the squash of
each coordinate, give a box on the whole of space in whose cube the axis is the horizontal line
through the middle and the plane across it is swept by the moving strand.

## Main results

* `LatticeConjectures.Removal.EventData.exists_box`: the box.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {M : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {A : Set M} {F : LooseFamily C} {t₀ : ℝ}

/-- The squash, centred and scaled. -/
theorem exists_scaledSquash {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧ (∀ x, |g x| ≤ 2 * η) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, g x = η * (x - 1 / 2)) ∧ deriv g (1 / 2) = η := by
  obtain ⟨f, hf, hpos, hrange, hid⟩ := exists_unitSquash
  refine ⟨fun x => η * (f x - 1 / 2), contDiff_const.mul (hf.sub contDiff_const), fun x => ?_,
    fun x => ?_, fun x hx => by simp only [hid x hx], ?_⟩
  · rw [((((hf.differentiable (by simp)) x).hasDerivAt.sub_const _).const_mul η).deriv]
    exact mul_pos hη (hpos x)
  · rw [abs_mul, abs_of_pos hη, mul_comm 2 η]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    exact abs_le.2 ⟨by linarith [(hrange x).1], by linarith [(hrange x).2]⟩
  · have hev : (fun x => η * (f x - 1 / 2)) =ᶠ[𝓝 (1 / 2)] fun x => η * (x - 1 / 2) := by
      filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (1 : ℝ) / 2 < 1 by norm_num)] with x hx
      rw [hid x hx]
    rw [hev.deriv_eq, (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul η).deriv, mul_one]

/-- **The box round a crossing.** -/
theorem EventData.exists_box (D : EventData ψ N A F t₀) (i : Fin D.count) :
    ∃ β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ β ∧
      (∀ y, 0 < det3 (fderiv ℝ β y (1, 0, 0)) (fderiv ℝ β y (0, 1, 0))
        (fderiv ℝ β y (0, 0, 1))) ∧
      InjOn β (Icc 0 1) ∧ (∀ y, β y ∈ N) ∧
      (∀ y, ∃ x : ℝ × ℝ × ℝ, ‖x‖ ≤ 2 * D.size ∧ β y = D.coord i x) ∧
      (∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (β y) ∈ A ↔ y.2 = (1 / 2, 1 / 2)) ∧
      (∀ V ∈ Icc (0 : ℝ) 1, ∀ H ∈ Icc (0 : ℝ) 1, β (1 / 2, V, H) = F.strand (D.rib i)
        (t₀ + D.side i * (D.size * (V - 1 / 2)), D.pos i + D.size * (H - 1 / 2))) ∧
      (∀ V ∈ Icc (0 : ℝ) 1, ∀ H ∈ Icc (0 : ℝ) 1,
        fderiv ℝ β (1 / 2, V, H) (D.size⁻¹, 0, 0) = D.dir i) ∧
      ∀ h, |h| ≤ D.radius → D.size / 2 < |h| → D.coord i (0, 0, h) ∉ β '' Icc 0 1 := by
  obtain ⟨g, hg, hgpos, hgle, hgid, hghalf⟩ := exists_scaledSquash D.size_pos
  set Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (g y.1, g y.2.1, g y.2.2) with hQ
  have hQd : ContDiff ℝ ∞ Q := (hg.comp contDiff_fst).prodMk
    ((hg.comp contDiff_snd.fst).prodMk (hg.comp contDiff_snd.snd))
  have hQn : ∀ y, ‖Q y‖ ≤ 2 * D.size := fun y => by
    simp only [hQ, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨hgle _, hgle _, hgle _⟩
  have hQball : ∀ y, Q y ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) D.radius := fun y => by
    rw [mem_closedBall_zero_iff]
    exact (hQn y).trans D.size_le
  have hQf : ∀ y v, fderiv ℝ Q y v =
      (deriv g y.1 * v.1, deriv g y.2.1 * v.2.1, deriv g y.2.2 * v.2.2) := fun y v => by
    have hd : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
      (hg.differentiable (by simp) x).hasDerivAt
    have h1 : HasFDerivAt (fun z : ℝ × ℝ × ℝ => g z.1) _ y :=
      (hd y.1).hasFDerivAt.comp y hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ × ℝ => g z.2.1) _ y :=
      (hd y.2.1).hasFDerivAt.comp y (hasFDerivAt_fst.comp y hasFDerivAt_snd)
    have h3 : HasFDerivAt (fun z : ℝ × ℝ × ℝ => g z.2.2) _ y :=
      (hd y.2.2).hasFDerivAt.comp y (hasFDerivAt_snd.comp y hasFDerivAt_snd)
    rw [show fderiv ℝ Q y = _ from (h1.prodMk (h2.prodMk h3)).fderiv]
    simp [mul_comm]
  have hβd : ∀ y v, fderiv ℝ (fun y => D.coord i (Q y)) y v =
      fderiv ℝ (D.coord i) (Q y) (fderiv ℝ Q y v) := fun y v => by
    rw [fderiv_fun_comp y ((D.coord_contDiff i).differentiable (by simp) _)
      (hQd.differentiable (by simp) y)]
    rfl
  have hginj : Function.Injective g := (strictMono_of_deriv_pos hgpos).injective
  have hQinj : InjOn Q (Icc 0 1) := fun y _ y' _ h => by
    simp only [hQ, Prod.mk.injEq] at h
    exact Prod.ext (hginj h.1) (Prod.ext (hginj h.2.1) (hginj h.2.2))
  have hhalf : g (1 / 2) = 0 := by rw [hgid _ ⟨by norm_num, by norm_num⟩, sub_self, mul_zero]
  refine ⟨fun y => D.coord i (Q y), (D.coord_contDiff i).comp hQd, fun y => ?_,
    fun y hy y' hy' h => hQinj hy hy' (D.coord_injOn i (hQball y) (hQball y') h),
    fun y => D.coord_mapsTo i (hQball y), fun y => ⟨Q y, hQn y, rfl⟩, fun y hy => ?_,
    fun V hV H hH => ?_, fun V hV H hH => ?_, fun h hh hh' => ?_⟩
  · rw [hβd, hβd, hβd, det3_map]
    refine mul_pos (D.coord_det i _ (hQball y)) ?_
    simp only [hQf, det3, mul_zero, mul_one]
    simp [hgpos]
  · rw [D.coord_axis i _ (hQball y)]
    obtain ⟨-, h2, h3⟩ := mem_Icc_space_iff.1 hy
    simp only [hQ, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    rw [← hhalf, hginj.eq_iff, hginj.eq_iff]
  · simp only [hQ, hhalf, hgid V hV, hgid H hH]
    exact D.coord_plane i _ _
  · rw [hβd, hQf]
    simp only [hQ, hhalf, hghalf, mul_inv_cancel₀ D.size_pos.ne', mul_zero]
    exact D.coord_dir i _ _
  · rintro ⟨y, hy, he⟩
    have hmem : ((0 : ℝ), (0 : ℝ), h) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) D.radius := by
      rw [mem_closedBall_zero_iff]
      simpa [Prod.norm_def, D.radius_pos.le] using hh
    have e := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (D.coord_injOn i (hQball y) hmem he)
    simp only [hQ, hgid _ (mem_Icc_space_iff.1 hy).2.2] at e
    have hb : |D.size * (y.2.2 - 1 / 2)| ≤ D.size / 2 := by
      rw [abs_mul, abs_of_pos D.size_pos, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(mem_Icc_space_iff.1 hy).2.2.1],
        by linarith [(mem_Icc_space_iff.1 hy).2.2.2]⟩) D.size_pos.le
    rw [e] at hb
    exact absurd hb (not_le.2 hh')

end LatticeConjectures.Removal
