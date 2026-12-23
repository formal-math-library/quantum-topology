/-
Lemmas only: parallel sheets of pushed twins carried to the rounding.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.PushedTwin

/-!
# The parallel sheet of a pushed twin on the rounding

The parallel sheet of a sign `a` of a pushed twin has, carried to the rounding, an imaginary part
of the sign `a` on the level where a face of that sign has some weight, and of the other sign where
none has any.  Its rim lies where the balance is beyond any given one towards the other sign, so
it comes near no suture, and there that part grows with the balance.

## Main results

* `FloerLinks.Lattice.IsModel.exists_rimSheet`
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open FloerLinks.Detection.Collar (part collarSheet ledge lift exists_isNarrow)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- The sign `a` times the imaginary part of a parallel sheet on the edge. -/
theorem im_collarSheet_of_height_eq_zero {a η : ℝ} (ha : a ^ 2 = 1) {x : SphereThree}
    (hx : P.height x = 0) :
    a * (collarSheet P a η x).im = lift (ledge (part P a x)) := by
  rw [collarSheet, Detection.Collar.turn_im, Detection.Collar.dist, hx, zero_div, zero_sub,
    show lift (-ledge (part P a x)) = -lift (ledge (part P a x)) by
      simp only [lift]; ring]
  linear_combination lift (ledge (part P a x)) * ha

/-- Near the top of the ledge the lift is above three quarters. -/
theorem exists_pos_lift_ledge_gt : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
    ∀ s, -ε ≤ s → 3 / 4 < lift (ledge s) := by
  have h0 : ledge 0 = 1 / 2 := Detection.Collar.ledge_of_nonneg le_rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (Detection.Collar.contDiff_ledge.continuous.continuousAt.eventually
      (lt_mem_nhds (show (1 / 3 : ℝ) < ledge 0 by rw [h0]; norm_num)))
  refine ⟨min (δ / 2) (1 / 4), by positivity, by
    linarith [min_le_right (δ / 2) (1 / 4 : ℝ)], fun s hs => ?_⟩
  have h₁ : 1 / 3 < ledge s := by
    refine (hball (y := -min (δ / 2) (1 / 4)) ?_).trans_le (Detection.Collar.monotone_ledge hs)
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
    linarith [min_le_left (δ / 2) (1 / 4 : ℝ)]
  have h₂ : ledge s ≤ 1 / 2 := (abs_le.1 (Detection.Collar.abs_ledge_le s)).2
  rw [lift, lt_div_iff₀ (by positivity)]
  nlinarith

/-- Between minus a half and a half the lift rises strictly, and the ledge between minus one and
zero. -/
theorem deriv_lift_mul_deriv_ledge_pos {s : ℝ} (h₁ : -1 < s) (h₂ : s < 0) :
    0 < deriv lift (-ledge s) * deriv ledge s := by
  have hlo := Detection.Collar.strictMonoOn_ledge ⟨le_rfl, by norm_num⟩ ⟨h₁.le, h₂.le⟩ h₁
  have hhi := Detection.Collar.strictMonoOn_ledge ⟨h₁.le, h₂.le⟩ ⟨by norm_num, le_rfl⟩ h₂
  rw [Detection.Collar.ledge_of_le le_rfl] at hlo
  rw [Detection.Collar.ledge_of_nonneg le_rfl] at hhi
  refine mul_pos ?_ ?_
  · rw [(Detection.Collar.hasDerivAt_lift _).deriv]
    exact div_pos (by nlinarith [mul_pos (sub_pos.2 hlo) (sub_pos.2 hhi)]) (by positivity)
  · have e : deriv ledge s = deriv (fun s => Real.smoothTransition (s + 1)) s := deriv_sub_const _
    rw [e, deriv_comp_add_const]
    exact Port.deriv_smoothTransition_pos (by linarith) (by linarith)

/-- **The parallel sheet of a pushed twin.**  Some parallel sheet, as low as wanted, of a twin of a
modelled piece is carried with the signs of its imaginary part on the level and with its rim
beyond the balance `c` towards the other sign, though not up to the extreme.  Near the rim the
sign `a` times that part grows along tangents bounded by any given multiple of the growth of the
balance. -/
theorem IsModel.exists_rimSheet (hN : 0 < N) (hreg : L.IsRegular) (h : IsModel N κ L c₀ P e)
    (hfill : P.filled = ∅) {a : ℝ} (ha : a = 1 ∨ a = -1) {m c : ℝ} (hm : 0 < m) (hc : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Λ : ℝ) (b : Piece SphereThree → ℝ), (∀ Q, 0 < b Q) →
    ∃ P₂ η e₂ g, IsTwin P P₂ ∧ η ∈ Ioo 0 (b P₂) ∧
      IsCarriedSheet N κ L c₀ P₂ (collarSheet P₂ a η) e₂ g ∧ EqOn e₂ e P.edge ∧
      ∀ y ∈ frontier (roundedPart N κ L.sheets c₀),
        (|(g y).im| ≤ 3 / 4 → -1 + δ ≤ a * signBalance N κ L y ∧
          a * signBalance N κ L y < -c ∧
          ∀ w, fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 →
            0 < a * fderiv ℝ (signBalance N κ L) y w →
            ‖w‖ ≤ Λ * (a * fderiv ℝ (signBalance N κ L) y w) →
            0 < a * fderiv ℝ (fun z => (g z).im) y w) ∧
        ∀ v o, IsNear v (latticeCoords N y) → octantCube v o ∈ cubesAt (latticeCoords N y) →
          (∀ f ∈ sectorFaces L.sheets v o, faceUnit L.sheets L.neg v f.1 f.2 = a →
            m ≤ faceWeight v f.1 f.2 (magnify κ v (latticeCoords N y)) →
              3 / 4 * ‖g y‖ < a * (g y).im) ∧
          ((∀ f ∈ sectorFaces L.sheets v o, faceUnit L.sheets L.neg v f.1 f.2 = a →
              faceWeight v f.1 f.2 (magnify κ v (latticeCoords N y)) = 0) →
            a * (g y).im < -(3 / 4 * ‖g y‖)) := by
  obtain ⟨ε, hε, hε', hlift⟩ := exists_pos_lift_ledge_gt
  obtain ⟨δ₀, hδ₀, htwin⟩ := h.exists_pushedTwin hN hreg.acute hfill ha hm
    (show (-1 : ℝ) < -c by linarith) hε
  refine ⟨δ₀, hδ₀, fun Λ b hb => ?_⟩
  obtain ⟨P₂, htw, hm₂, hsigns⟩ := htwin Λ
  have ha2 : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> norm_num
  obtain ⟨δ, hδ⟩ := exists_isNarrow (P := P₂)
  obtain ⟨η, hη, hηb, hηδ⟩ : ∃ η, 0 < η ∧ η < b P₂ ∧ η ≤ δ :=
    ⟨min (b P₂) δ / 2, by have := hb P₂; have := hδ.pos; positivity,
      by linarith [min_le_left (b P₂) δ, hb P₂], by linarith [min_le_right (b P₂) δ, hδ.pos]⟩
  have hsheet := hδ.isSheet ha2 hη hηδ (htw.2.1.trans hfill)
  obtain ⟨e₂, g, hg, U, hUo, hsub, heq⟩ := exists_isCarriedSheet hN hreg hsheet hm₂
  refine ⟨P₂, η, e₂, g, htw, ⟨hη, hηb⟩, hg, fun x hx => heq (hsub (htw.edge_eq.symm ▸ hx)),
    fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ : Canon.toSphereThree y ∈ e₂ '' P₂.edge := hg.model.edge ▸
    (toSphereThree_mem_frontier_roundedSide_iff hreg.acute h.pos h.le_one).2 hy
  have hgy : g y = collarSheet P₂ a η x := hg.eq_sheet x y hxy.symm
  have him : a * (g y).im = lift (ledge (part P₂ a x)) := by
    rw [hgy, im_collarSheet_of_height_eq_zero ha2 hx]
  have hnorm : ‖g y‖ = 1 := by
    rw [hgy, collarSheet, Detection.Collar.norm_turn ha2]
  have hey : Canon.toSphereThree y = e x := hxy.symm.trans (heq (hsub hx))
  obtain ⟨hbal, hgrow, hnear⟩ := hsigns x (htw.edge_eq ▸ hx) y hey
  refine ⟨fun hg1 => ?_, fun v o hv ho => ⟨fun f hf hu hw => ?_, fun hall => ?_⟩⟩
  · have habs : |lift (ledge (part P₂ a x))| ≤ 3 / 4 := by
      rw [← him, abs_mul, (abs_eq zero_le_one).2 ha, one_mul]
      exact hg1
    have hp₂ : part P₂ a x < -ε := by
      by_contra! hp
      linarith [hlift _ hp, (abs_le.1 habs).2]
    have hp₁ : -1 < part P₂ a x := by
      by_contra! hp
      rw [Detection.Collar.ledge_of_le hp, lift] at habs
      norm_num at habs
    obtain ⟨hlo, hd⟩ := hgrow hp₁ hp₂
    refine ⟨hlo, ?_, fun w hw hpos hwΛ => ?_⟩
    · by_contra! hge
      linarith [hbal hge]
    set H₀ := fun z => P₂.height (e.symm (Canon.toSphereThree z))
    set Q := fun z => part P₂ a (e.symm (Canon.toSphereThree z)) with hQdef
    have hH₀ : ContDiff ℝ ∞ H₀ := (Detection.comp_toSphereThree
      (P₂.isCompactSide.contMDiff.comp e.symm.contMDiff)).1
    have hQ : ContDiff ℝ ∞ Q := (Detection.comp_toSphereThree
      (Detection.Collar.contMDiff_part.comp e.symm.contMDiff)).1
    have hev : (fun z => (g z).im) =ᶠ[𝓝 y] fun z => -(a * lift (H₀ z / η - ledge (Q z))) := by
      have hc : ContinuousAt (fun z => e.symm (Canon.toSphereThree z)) y :=
        (e.symm.continuous.comp Canon.continuous_toSphereThree).continuousAt
      filter_upwards [hc.eventually (hUo.mem_nhds (show e.symm (Canon.toSphereThree y) ∈ U by
        rw [hey, e.symm_apply_apply]; exact hsub hx))] with z hz
      rw [hg.eq_sheet _ z ((e.apply_symm_apply _).symm.trans (heq hz).symm), collarSheet,
        Detection.Collar.turn_im, Detection.Collar.dist]
    obtain ⟨r, hr⟩ := hm₂.exists_fderiv_height_eq_smul hN hreg.acute hx hey
    have hQy : Q y = part P₂ a x := by rw [hQdef]; simp [hey]
    have hHy : H₀ y = 0 := by simpa [H₀, hey] using show P₂.height x = 0 from hx
    have hHd : HasFDerivAt (fun z => H₀ z / η - ledge (Q z)) _ y :=
      ((hH₀.differentiable (by simp) y).hasFDerivAt.mul_const η⁻¹).fun_sub
        (((Detection.Collar.contDiff_ledge.differentiable (by simp)) (Q y)).hasDerivAt
          |>.comp_hasFDerivAt y (hQ.differentiable (by simp) y).hasFDerivAt)
    have hd' := (((Detection.Collar.contDiff_lift.differentiable (by simp))
      (H₀ y / η - ledge (Q y))).hasDerivAt.comp_hasFDerivAt y hHd).const_mul a |>.fun_neg
    rw [hev.fderiv_eq,
      show fderiv ℝ (fun z => -(a * lift (H₀ z / η - ledge (Q z)))) y = _ from hd'.fderiv]
    simp only [neg_apply, smul_apply, sub_apply, smul_eq_mul]
    rw [show fderiv ℝ H₀ y w = 0 by rw [hr, smul_apply, hw, smul_zero], hHy, hQy, zero_div,
      zero_sub]
    calc (0 : ℝ) < a ^ 2 * (deriv lift (-ledge (part P₂ a x)) * deriv ledge (part P₂ a x) *
          fderiv ℝ Q y w) := by
          rw [ha2, one_mul]
          exact mul_pos (deriv_lift_mul_deriv_ledge_pos hp₁ (by linarith)) (hd w hpos hwΛ)
      _ = _ := by ring
  · rw [hnorm, mul_one, him]
    exact hlift _ ((hnear v o hv ho).1 f hf hu hw)
  · rw [hnorm, mul_one, him, Detection.Collar.ledge_of_le ((hnear v o hv ho).2 hall), lift]
    norm_num

end FloerLinks.Lattice

end
