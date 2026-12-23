/-
The complement of a link is pushed smoothly off the solid tori of a tube.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# Pushing the complement of a link off a tube

A tube of a link carries a map of the complement of the link into the open exterior which moves the
points of the solid tori along the rays of the discs and keeps all points outside of larger solid
tori.

## Main results

* `InstantonKnot.exists_pushOff`: the map of the plane, an injective local diffeomorphism off the
  centre.
* `InstantonKnot.isLocalDiffeomorphAt_push`, `InstantonKnot.injOn_push`: the map of the manifold.
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open Knot

/-- The profile of the push: the positive numbers go into the numbers above `1`, and the numbers
from `R` on stay. -/
theorem exists_pushProfile {R : ℝ} (hR : 1 < R) :
    ∃ s s' : ℝ → ℝ,
      (∀ r > 0, ContDiffAt ℝ ∞ s r ∧ ContDiffAt ℝ ∞ s' (s r) ∧ s' (s r) = r ∧ 1 < s r) ∧
      (∀ r, R ≤ r → s r = r) ∧ ∀ r < R, s r < R := by
  obtain ⟨ψ, σ, hψ, hσ, hb, hσψ, -, hid, hray⟩ := Manifold.exists_radialSqueeze (E := ℝ)
    (b := 2 * (R - 1)) (c := R - 1) (by linarith) (by linarith)
  set b := 2 * R - 1 with hbdef
  have hRb : R < b := by linarith
  have hψpos : ∀ x > 0, 0 < ψ x := fun x hx => by
    obtain ⟨r, hr, e⟩ := hray x
    rw [e]
    exact mul_pos hr hx
  have hψid : ∀ r, R ≤ r → r ≤ b → ψ (b - r) = b - r := fun r h h' =>
    hid _ (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
  have hσid : ∀ r, R ≤ r → r ≤ b → σ (b - r) = b - r := fun r h h' => by
    conv_lhs => rw [← hψid r h h']
    exact hσψ _
  let s : ℝ → ℝ := fun r => if r ≤ b then b - ψ (b - r) else r
  let s' : ℝ → ℝ := fun r => if r ≤ b then b - σ (b - r) else r
  have hs : ∀ r, R ≤ r → s r = r := fun r h => by
    by_cases h' : r ≤ b
    · simp only [s, if_pos h', hψid r h h', sub_sub_cancel]
    · simp only [s, if_neg h']
  have hs' : ∀ r, R ≤ r → s' r = r := fun r h => by
    by_cases h' : r ≤ b
    · simp only [s', if_pos h', hσid r h h', sub_sub_cancel]
    · simp only [s', if_neg h']
  refine ⟨s, s', fun r hr => ?_, hs, fun r hr => ?_⟩
  · rcases lt_or_ge r b with h | h
    · have hsr : s r = b - ψ (b - r) := if_pos h.le
      have hψr : 0 < ψ (b - r) := hψpos _ (by linarith)
      have hψb : ψ (b - r) < 2 * (R - 1) := (le_abs_self _).trans_lt (hb _)
      have hbs : b - s r = ψ (b - r) := by rw [hsr]; ring
      refine ⟨?_, ?_, ?_, by linarith⟩
      · have h1 : ContDiffAt ℝ ∞ (fun x => b - ψ (b - x)) r :=
          (contDiff_const.sub (hψ.comp (contDiff_const.sub contDiff_id))).contDiffAt
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h] with x hx
        exact if_pos (le_of_lt hx)
      · have h1 : ContDiffAt ℝ ∞ σ (b - s r) := by
          rw [hbs]
          exact hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hb _)))
        have h2 : ContDiffAt ℝ ∞ (fun x => b - σ (b - x)) (s r) :=
          contDiffAt_const.sub (h1.comp (s r) (contDiffAt_const.sub contDiffAt_id))
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds (show s r < b by linarith)] with x hx
        exact if_pos (le_of_lt hx)
      · simp only [s', if_pos (show s r ≤ b by linarith), hbs, hσψ, sub_sub_cancel]
    · have hR' : R < r := hRb.trans_le h
      have h1 : s r = r := hs r hR'.le
      have h2 : ∀ f : ℝ → ℝ, (∀ r, R ≤ r → f r = r) → ContDiffAt ℝ ∞ f r := fun f hf =>
        contDiffAt_id.congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hR'] with x hx
          exact hf x (le_of_lt hx))
      rw [h1]
      exact ⟨h2 s hs, h2 s' hs', hs' r hR'.le, hR.trans hR'⟩
  · have h1 : s r = b - ψ (b - r) := if_pos (hr.trans hRb).le
    have h2 : R - 1 < ψ (b - r) := by
      by_contra h
      have h3 := hψpos (b - r) (by linarith)
      have h4 := hσψ (b - r)
      rw [show ψ (b - r) = b - (b - ψ (b - r)) by ring,
        hσid _ (by linarith) (by linarith)] at h4
      linarith
    linarith

/-- A map of the plane that pushes the points other than the centre along their rays off the unit
disc, and keeps the points of norm at least `R`. -/
theorem exists_pushOff {R : ℝ} (hR : 1 < R) :
    ∃ ρ : ℂ → ℂ, (∀ w ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ρ w) ∧ InjOn ρ {0}ᶜ ∧
      (∀ w ≠ 0, 1 < ‖ρ w‖ ∧ ∃ r : ℝ, 0 < r ∧ ρ w = r * w) ∧
      (∀ (c : Circle) w, ρ (c * w) = c * ρ w) ∧
      (∀ w, R ≤ ‖w‖ → ρ w = w) ∧ ∀ w ≠ 0, ‖w‖ < R → ‖ρ w‖ < R := by
  obtain ⟨s, s', hs, hid, hlt⟩ := exists_pushProfile hR
  have hn : ∀ w : ℂ, w ≠ 0 → 0 < ‖w‖ := fun w => norm_pos_iff.2
  have hpos : ∀ w : ℂ, w ≠ 0 → 0 < s ‖w‖ := fun w hw => one_pos.trans (hs _ (hn w hw)).2.2.2
  have hnorm : ∀ w : ℂ, w ≠ 0 → ‖Tube.radial s w‖ = s ‖w‖ := fun w hw =>
    Tube.norm_radial hw (hpos w hw).le
  have hinv : ∀ w : ℂ, w ≠ 0 → Tube.radial s' (Tube.radial s w) = w := fun w hw => by
    rw [Tube.radial_radial hw (hpos w hw), (hs _ (hn w hw)).2.2.1, div_self (hn w hw).ne', one_smul]
  have hsm : ∀ f : ℝ → ℝ, ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ f ‖w‖ →
      ContDiffAt ℝ ∞ (Tube.radial f) w := fun f w hw hf =>
    ((hf.comp w (contDiffAt_norm ℝ hw)).div (contDiffAt_norm ℝ hw) (hn w hw).ne').smul contDiffAt_id
  refine ⟨Tube.radial s, fun w hw => ?_, fun w hw v hv h => ?_, fun w hw => ⟨?_, ?_⟩, fun c w => ?_,
    fun w hw => Tube.radial_of_eq (hid _ hw), fun w hw h => by rw [hnorm w hw]; exact hlt _ h⟩
  · have h1 : ∀ v : ℂ, v ≠ 0 → ContDiffAt ℝ ∞ (Tube.radial s) v := fun v hv =>
      hsm s v hv (hs _ (hn v hv)).1
    have h2 : ContDiffAt ℝ ∞ (Tube.radial s') (Tube.radial s w) :=
      hsm s' _ (norm_pos_iff.1 (by rw [hnorm w hw]; exact hpos w hw))
        (by rw [hnorm w hw]; exact (hs _ (hn w hw)).2.1)
    have hev : ∀ᶠ v in 𝓝 w, v ≠ 0 := isOpen_compl_singleton.mem_nhds hw
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (hev.mono fun v hv => (h1 v hv).contMDiffAt) ?_
    have hinj : Function.Injective (fderiv ℝ (Tube.radial s) w) := by
      have h3 : fderiv ℝ (Tube.radial s' ∘ Tube.radial s) w = ContinuousLinearMap.id ℝ ℂ := by
        rw [(show Tube.radial s' ∘ Tube.radial s =ᶠ[𝓝 w] id from hev.mono hinv).fderiv_eq,
          fderiv_id]
      rw [fderiv_comp w (h2.differentiableAt (by simp))
        ((h1 w hw).differentiableAt (by simp))] at h3
      exact Function.LeftInverse.injective (g := fderiv ℝ (Tube.radial s') (Tube.radial s w))
        fun v => DFunLike.congr_fun h3 v
    rw [mfderiv_eq_fderiv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (Tube.radial s) w).toLinearMap)).1 hinj⟩
  · rw [← hinv w hw, ← hinv v hv, h]
  · rw [hnorm w hw]
    exact (hs _ (hn w hw)).2.2.2
  · exact ⟨s ‖w‖ / ‖w‖, div_pos (hpos w hw) (hn w hw), by rw [Tube.radial, Complex.real_smul]⟩
  · rw [Tube.radial, Tube.radial, norm_mul, Circle.norm_coe, one_mul, mul_smul_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)

/-- The push of a tube is a local diffeomorphism where the map of the plane is one. -/
theorem isLocalDiffeomorphAt_push_apply {φ : ℂ → ℂ} (i : Fin n) (t : ℝ) {w : ℂ}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ w) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (T.push φ) (T i (t, w)) := by
  obtain ⟨Φ, hw, hΦ⟩ := hφ
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun p : ℝ × ℂ => (p.1, φ p.2)) (t, w) :=
    ⟨{ toPartialEquiv := (PartialEquiv.refl ℝ).prod Φ.toPartialEquiv
       open_source := isOpen_univ.prod Φ.open_source
       open_target := isOpen_univ.prod Φ.open_target
       contMDiffOn_toFun := (contDiffOn_fst.prodMk
         (Φ.contMDiffOn_toFun.contDiffOn.comp contDiffOn_snd fun _ hp => hp.2)).contMDiffOn
       contMDiffOn_invFun := (contDiffOn_fst.prodMk
         (Φ.contMDiffOn_invFun.contDiffOn.comp contDiffOn_snd fun _ hp => hp.2)).contMDiffOn },
      ⟨trivial, hw⟩, fun p hp => Prod.ext rfl (hΦ hp.2)⟩
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (T.isLocalDiffeomorphAt_self i (t, w)) ?_
  rw [show T.push φ ∘ T i = T i ∘ fun p : ℝ × ℂ => (p.1, φ p.2) from
    funext fun p => T.push_apply φ i p.1 p.2]
  exact h.comp _ _ (T.isLocalDiffeomorphAt_self i (t, φ w))

/-- A push that keeps the points outside of larger solid tori is a local diffeomorphism off the
link. -/
theorem isLocalDiffeomorphAt_push [T2Space M] {φ : ℂ → ℂ} {R : ℝ}
    (hφ : ∀ w ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ w) (hR : ∀ w, R ≤ ‖w‖ → φ w = w)
    {x : M} (hx : x ∉ L.carrier) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (T.push φ) x := by
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    refine isLocalDiffeomorphAt_push_apply T i t (hφ w fun hw => hx ?_)
    rw [hw, T.core]
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  · have hC : IsClosed (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R)) :=
      (isCompact_iUnion fun i => T.isCompact_image_closedBall i R).isClosed
    have hxC : x ∉ ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R) := fun hx => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hx
      exact h ⟨i, p, hp⟩
    refine ⟨{ toPartialEquiv := PartialEquiv.ofSet (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R))ᶜ
              open_source := hC.isOpen_compl
              open_target := hC.isOpen_compl
              contMDiffOn_toFun := contMDiffOn_id
              contMDiffOn_invFun := contMDiffOn_id }, hxC, fun y hy => ?_⟩
    by_cases h' : ∃ i, ∃ p : ℝ × ℂ, T i p = y
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h'
      rw [T.push_apply, hR w (le_of_not_ge fun hw => hy ?_)]
      · rfl
      · exact mem_iUnion.2 ⟨i, (t, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
    · exact T.push_of_forall_ne φ fun i p hp => h' ⟨i, p, hp⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The push of a tube is injective off the link if the map of the plane is injective off the
centre. -/
theorem injOn_push {φ : ℂ → ℂ} (hφ : InjOn φ {0}ᶜ) : InjOn (T.push φ) L.carrierᶜ := by
  have hne : ∀ {i t w}, T i (t, w) ∉ L.carrier → w ≠ 0 := fun {i t w} h hw => h (by
    rw [hw, T.core]
    exact mem_iUnion.2 ⟨i, t, rfl⟩)
  intro x hx y hy hxy
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x <;> by_cases h' : ∃ i, ∃ p : ℝ × ℂ, T i p = y
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    obtain ⟨j, ⟨s, v⟩, rfl⟩ := h'
    rw [T.push_apply, T.push_apply, T.apply_eq_iff] at hxy
    exact T.apply_eq_iff.2 ⟨hxy.1, hφ (hne hx) (hne hy) hxy.2.1, hxy.2.2⟩
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    rw [T.push_apply, T.push_of_forall_ne φ fun i p hp => h' ⟨i, p, hp⟩] at hxy
    exact absurd ⟨i, _, hxy⟩ h'
  · obtain ⟨j, ⟨s, v⟩, rfl⟩ := h'
    rw [T.push_apply, T.push_of_forall_ne φ fun i p hp => h ⟨i, p, hp⟩] at hxy
    exact absurd ⟨j, _, hxy.symm⟩ h
  · rwa [T.push_of_forall_ne φ fun i p hp => h ⟨i, p, hp⟩,
      T.push_of_forall_ne φ fun i p hp => h' ⟨i, p, hp⟩] at hxy

end FurtherProofs.InstantonKnot
