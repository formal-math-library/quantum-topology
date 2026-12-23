/-
A string link whose invariant of length three depends on the order of the indices.
-/
import Canon.Lemmas.LinkHomotopy.Milnor.Classify
import Canon.Lemmas.LinkHomotopy.Plane.Straight
import Canon.Lemmas.LinkHomotopy.Braid
import Canon.Lemmas.Knot.DiscStringLink.RowPoints
import Canon.Lemmas.Knot.DiscStringLink.Smooth

/-!
# The order of the indices of Milnor's invariants

With the first two of three strings vertical and the last running once around the first and then
once around the second, the longitude of the last is the product of the first two meridians, so
the coefficient of `X₀ X₁` is `1` and that of `X₁ X₀` is `0`.

## Main results

* `DiscStringLink.exists_lastString_milnor`: the values for the last string over three points.
-/

open Set unitInterval LinkHomotopy
open scoped Topology

noncomputable section

namespace DiscStringLink

/-- A path, a loop written through it and the path back is homotopic to the inner loop. -/
theorem homotopicIn_conj {S : Set ℂ} {b q : ℂ} (γ : Path b q) (δ : Path b b) {h : Path q q}
    (hγ : ∀ t, γ t ∈ S) (hδ : ∀ t, δ t ∈ S)
    (hh : h.HomotopicIn S (γ.symm.trans (δ.trans γ))) :
    ((γ.trans h).trans (γ.symm.trans (Path.refl b))).HomotopicIn S δ := by
  have hb : ∀ t, Path.refl b t ∈ S := fun t => γ.source ▸ hγ 0
  have h1 : ((γ.trans (γ.symm.trans (δ.trans γ))).trans (γ.symm.trans (Path.refl b))).HomotopicIn S
      δ := by
    have hm₁ := Path.symm_mem hγ
    have hm₂ := Path.trans_mem hδ hγ
    have hm₃ := Path.trans_mem hm₁ hm₂
    have hm₄ := Path.trans_mem hγ hm₃
    have hm₅ := Path.trans_mem hm₁ hb
    refine ⟨Path.trans_mem hm₄ hm₅, hδ, ?_⟩
    rw [Path.subtypeMk_trans _ _ hm₄ hm₅, Path.subtypeMk_trans _ _ hγ hm₃,
      Path.subtypeMk_trans _ _ hm₁ hm₂, Path.subtypeMk_trans _ _ hδ hγ,
      Path.subtypeMk_trans _ _ hm₁ hb, Path.subtypeMk_symm γ hγ, ← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [show ((Path.refl b).subtypeMk hb) = Path.refl _ from rfl,
      Path.Homotopic.Quotient.mk_refl]
    simp [← Path.Homotopic.Quotient.trans_assoc]
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  exact ((Path.HomotopicIn.refl hγ).hcomp hh).hcomp
    (Path.HomotopicIn.refl (Path.trans_mem (Path.symm_mem hγ) hb)) |>.trans h1

/-- Over a row of three points there is a string link with the first two strings vertical whose
last string, closed along its arc, runs as the product of the first two meridians; its invariants
of length three are `1` and, in the other order, `0`. -/
theorem exists_lastString_milnor {b : puncturedDisc (centres rowPts)} (hb : (b : ℂ) = Complex.I)
    {e : FreeGroup (Fin 3) →* (FundamentalGroup (puncturedDisc (centres rowPts)) b)ᵐᵒᵖ}
    (he : IsMeridianHom (fun j => Plane.straightArc Complex.I (centres rowPts j)) e) :
    ∃ (γ : DiscStringLink rowPts) (h : Path (rowPts 2 : ℂ) (rowPts 2)) (δ : Path (b : ℂ) b)
      (hδ : ∀ t, δ t ∈ puncturedDisc (centres rowPts)) (arc : Path (b : ℂ) (rowPts 2)),
      γ.IsStraight 0 ∧ γ.IsStraight 1 ∧ (∀ t : I, (γ.curve 2 t) = (h t, (t : ℝ))) ∧
      (∀ t, arc t = Plane.straightArc Complex.I (centres rowPts 2) t) ∧
      e (FreeGroup.of 0 * FreeGroup.of 1) = Plane.loopClass δ hδ ∧
      h.HomotopicIn (Metric.closedBall 0 1 \ (fun j => (rowPts j : ℂ)) '' {(2 : Fin 3)}ᶜ)
        (arc.symm.trans (δ.trans arc)) ∧
      IsMilnorInvariant (centres rowPts) b
        (fun j => Plane.straightArc Complex.I (centres rowPts j)) γ.curve [0, 1] 2 1 ∧
      ∀ μ, IsMilnorInvariant (centres rowPts) b
        (fun j => Plane.straightArc Complex.I (centres rowPts j)) γ.curve [1, 0] 2 μ → μ = 0 := by
  obtain ⟨b, hbm⟩ := b
  obtain rfl : b = Complex.I := hb
  let bs : puncturedDisc (centres rowPts) := ⟨Complex.I, hbm⟩
  have hb1 : ‖(bs : ℂ)‖ = 1 := Complex.norm_I
  have ha := isArcSystem_row
  let v : FreeGroup (Fin 3) := FreeGroup.of 0 * FreeGroup.of 1
  obtain ⟨δ₀, hδ₀, hv⟩ := exists_loopClass_eq (e v)
  let arc := Plane.arcPath ha (2 : Fin 3)
  let S : Set ℂ := Metric.closedBall 0 1 \ (fun j => (rowPts j : ℂ)) '' {(2 : Fin 3)}ᶜ
  have harc : ∀ t, arc t ∈ S := fun t => by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      rcases eq_or_ne t 0 with rfl | h
      · rw [Path.source]; exact hb1.le
      · exact (ha.2.2.2.1 2 t h).le
    · rintro ⟨j, hj, e⟩
      exact Plane.arcPath_ne ha hj t e.symm
  have hδS : ∀ t, δ₀ t ∈ S := fun t => ⟨(hδ₀ t).1, fun ⟨j, _, h⟩ => (hδ₀ t).2 ⟨j, h⟩⟩
  obtain ⟨γ, hstr, hht, h, hh, hhom⟩ := exists_discStringLink_of_loop (p := rowPts) (2 : Fin 3)
    (arc.symm.trans (δ₀.trans arc))
    (Path.trans_mem (Path.symm_mem harc) (Path.trans_mem hδS harc))
  have hp : ∀ i, ‖centres rowPts i‖ < 1 := fun i => mem_ball_zero_iff.1 (rowPts i).2
  have hL := isSmoothStringLink_curve γ
  let c := Config.ofSmooth hL hp
  have hcurve : ∀ i (t : I), c.path i t = ((γ.strand i t : ℂ), (t : ℝ)) := fun i t =>
    Prod.ext rfl (hht i t)
  let T : Set (ℂ × ℝ) := S ×ˢ Icc (0 : ℝ) 1
  have hT : T ⊆ cylinder \ c.others 2 := fun z hz => ⟨⟨hz.1.1, hz.2⟩, fun hz' => by
    obtain ⟨j, hj, s, rfl⟩ := Config.mem_others.1 hz'
    exact hz.1.2 ⟨j, hj, by rw [hcurve]; exact (hstr j hj _).symm⟩⟩
  let P := (arc.trans h).trans (arc.symm.trans (Path.refl Complex.I))
  have hP : P.HomotopicIn S δ₀ := homotopicIn_conj arc δ₀ harc hδS hhom
  have hfst : ∀ t, (c.longitudeLoop 2 arc t).1 = P t := fun t => by
    simp only [Config.longitudeLoop, P, Path.trans_apply]
    split_ifs <;> simp [hcurve, hh]
  have hlong_mem : ∀ t, c.longitudeLoop 2 arc t ∈ T := fun t => by
    refine ⟨hfst t ▸ hP.mem_left t, ?_⟩
    simp only [Config.longitudeLoop, Path.trans_apply]
    split_ifs with h1 h2 h2
    · simp
    · rw [hcurve]
      exact Set.mem_Icc.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    · simp
    · rw [Path.segment_apply]
      simp [AffineMap.lineMap_apply_module]
      constructor <;> linarith [t.2.1, t.2.2]
  have hflat : (c.longitudeLoop 2 arc).HomotopicIn T (levelPath 0 P) := by
    refine Path.HomotopicIn.of_segment fun t => ?_
    rintro z ⟨r, s, hr, hs, hrs, rfl⟩
    obtain ⟨h1, h2⟩ := hlong_mem t
    refine ⟨?_, ?_⟩
    · have : (r • c.longitudeLoop 2 arc t + s • levelPath 0 P t).1 = P t := by
        simp [hfst, ← add_mul, ← Complex.ofReal_add, hrs]
      exact this ▸ hfst t ▸ h1
    · simp only [Prod.snd_add, Prod.smul_snd, levelPath_apply, smul_eq_mul, mul_zero, add_zero]
      exact ⟨mul_nonneg hr h2.1, mul_le_one₀ (by linarith) h2.1 h2.2⟩
  have hlevel : (levelPath 0 P).HomotopicIn T (levelPath 0 δ₀) := by
    obtain ⟨F, hF⟩ := hP.exists_homotopy
    exact Path.HomotopicIn.of_homotopy (F.map ⟨fun z : ℂ => ((z, 0) : ℂ × ℝ), by fun_prop⟩)
      fun x => ⟨hF x, le_rfl, zero_le_one⟩
  obtain ⟨hm, hm', hhomot⟩ := hflat.trans hlevel
  have hword : c.IsLongitudeWord 2 arc δ₀ 2 := by
    refine ⟨T, ⟨(Complex.I, 0), ⟨arc.source ▸ harc 0, le_rfl, zero_le_one⟩⟩,
      (c.longitudeLoop 2 arc).subtypeMk hm, (levelPath 0 δ₀).subtypeMk hm', hT, fun t => rfl,
      fun t => rfl, ?_⟩
    rw [Path.Homotopic.Quotient.eq.2 hhomot, inv_mul_cancel]
    exact one_mem _
  have hval : ∀ (J : List (Fin 3)) μ, J.Nodup → (2 : Fin 3) ∉ J →
      IsMilnorInvariant (centres rowPts) bs
        (fun j => Plane.straightArc Complex.I (centres rowPts j)) γ.curve J 2 μ →
      μ = FreeGroup.magnusSubwordCoeff J v := fun J μ hJ hJ2 hμ => by
    obtain ⟨w, δ, hδ, hw, hlong, rfl⟩ := exists_word_of_isMilnorInvariant hb1 ha he hL hp hμ
    have hlen : J.length ≤ 2 := by
      have := (List.nodup_cons.2 ⟨hJ2, hJ⟩).length_le_card
      simp only [List.length_cons, Fintype.card_fin] at this
      omega
    exact magnusSubwordCoeff_eq_of_homotopic hp hb1 ha he (Config.norm_ofSmooth_lt hL hp)
      (Config.norm_ofSmooth_lt hL hp) (Config.Homotopic.refl c)
      (List.nodup_append.2 ⟨hJ, List.nodup_singleton 2, fun x hx y hy e => hJ2 (by
        rw [List.mem_singleton] at hy; exact hy ▸ e ▸ hx)⟩) le_rfl hδ hδ₀ hw hv.symm
      (hlong.anti (by omega)) (hword.anti hlen)
  obtain ⟨μ, hμ⟩ := exists_isMilnorInvariant bs hb1 ha hL (J := [0, 1]) (by simp) 2
  have h1 := hval [0, 1] μ (by simp) (by decide) hμ
  have hv1 : FreeGroup.magnusSubwordCoeff [0, 1] v = 1 := by
    simp [v, FreeGroup.magnusCoeff_of_mul, FreeGroup.magnusCoeff_of]
  refine ⟨γ, h, δ₀, hδ₀, arc, hstr 0 (by decide), hstr 1 (by decide),
    fun t => Prod.ext (hh t).symm (hht 2 t), fun t => rfl, hv.symm, hhom, (h1.trans hv1) ▸ hμ, fun μ hμ => (hval [1, 0] μ (by simp) (by decide) hμ).trans ?_⟩
  simp [v, FreeGroup.magnusCoeff_of_mul, FreeGroup.magnusCoeff_of]

end DiscStringLink

end
