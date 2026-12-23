/-
A disk that is turned upside down together with the strands through it.
-/
import Canon.Lemmas.Kirby.DiskValue.CubeMotion
import Canon.Lemmas.Kirby.DiskValue.FoldedRing
import Canon.Lemmas.Kirby.DiskValue.Insert
import Canon.Lemmas.RibbonGraph.EvalLaws.MotionDeformable

/-!
# Disks turned upside down

A row of vertical strands passes through a flat disk.  A motion of the cube folds the row in two,
and so turns the disk upside down.  With a ring in place of the disk the value stays the same, since
the ring slides to the other end of the fold, where it is upright.

## Main results

* `Kirby.DiskValue.exists_turned_disk`: the motion and the value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace Kirby.DiskValue

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {A B : Boundary C}

/-- A diagram without coupons is moved by a motion of the open cube. -/
theorem exists_moved {D : Diagram A B} (h0 : D.graph.coupons = 0) {X : C} (hX : IsColoured X D)
    {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsSupportedFamily openCube G) : ∃ D' : Diagram A B,
      D'.graph.coupons = 0 ∧ IsColoured X D' ∧ D'.figure = D.figure.map (G 1) := by
  obtain ⟨K, hK, hKo, hid⟩ := hG.2.2.2
  obtain ⟨D', -, hD'⟩ := D.exists_isDeformableTo_of_motion hG.1 hK hKo hG.2.1 hid
    (fun t => (hG.bijective t).1) (fun t p => by
      rw [det3_eq_det]
      exact hG.det_fderiv_pos t p) fun c => (Fin.cast h0 c).elim0
  refine ⟨D', ?_, ?_, hD'⟩
  · rw [Diagram.coupons_eq_zero_iff_figure] at h0 ⊢
    rw [hD', Figure.map, h0, image_empty]
  · rw [IsColoured, hD']
    rintro _ ⟨z, hz, rfl⟩
    exact hX z hz

/-- Coupons stay upright under maps that keep the levels. -/
theorem upright_of_level (F : Diagram A B) {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : Differentiable ℝ φ)
    (hlev : ∃ h r : ℝ, 0 < r ∧ ∀ x, (φ x).2.2 = h + r * x.2.2) (c) :
    ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => φ (F.plaque c q)) q (0, 1)).2.2 := fun q hq => by
  obtain ⟨l, r, hr, hlr⟩ := hlev
  have h := (F.plaque_contDiff c).differentiable (by simp)
  rw [fderiv_height (f := fun q => φ (F.plaque c q)) (g := F.plaque c) ((hφ.comp h) q) (h q)
    (Eventually.of_forall fun p => hlr _)]
  exact mul_pos hr (F.plaque_upward c q hq)

/-- The contents of a cube only depend on the embedding near the cube. -/
theorem _root_.FurtherNotions.CubeReplace.MeetsIn.congr {T : Figure C} {D : Diagram A B}
    {Φ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : MeetsIn T Φ D.figure)
    (hΨ : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), Φ x = Ψ x) : MeetsIn T Ψ D.figure := by
  have h1 := eventually_nhdsSet_iff_forall.1 hΨ
  have h2 : Ψ '' Icc 0 1 = Φ '' Icc 0 1 :=
    image_congr fun x hx => ((h1 x hx).self_of_nhds).symm
  rw [MeetsIn, h2, ← Figure.map_congr (fun z hz => h1 _ (D.mem_Icc_of_mem_figure.1 z hz))
    fun w hw q => (h1 _ (D.mem_Icc_of_mem_figure.2 w hw q)).self_of_nhds]
  exact h

end

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B Y : Boundary E.Obj}

/-- **A disk is turned upside down** together with the row of strands through it, and the value of
the ring in place of the disk stays the same. -/
theorem exists_turned_disk (hY : Y.IsCentred) (hc : ∀ p ∈ Y.pts, p.2.2.1 = (⟨strand⟩ : E.Obj))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) (hYr : ∀ p ∈ Y.pts, |p.1.2 - 1 / 2| < r) :
    ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S R : Diagram Y Y), IsSupportedFamily openCube M ∧
      S.figure = Y.cylinder.map (M 1) ∧ IsRinged S R {M 1 '' flatDisk (1 / 2) r} ∧
      R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hY hY = E.rings.ring Y.evalObj ∧
      ∀ p ∈ flatDisk (1 / 2) r, (fderiv ℝ (M 1) p (0, 0, 1)).2.2 < 0 := by
  obtain ⟨q, hrq, hq⟩ := exists_between hr.2
  have hq0 : 0 < q := hr.1.trans hrq
  have hrq' : 2 * q * (r / (2 * q)) = r := mul_div_cancel₀ _ (by positivity)
  obtain ⟨Z, hZ, hZp, hbox⟩ := exists_row_midBox hY hq0 fun p hp => (hYr p hp).trans hrq
  obtain ⟨hin, -⟩ := hbox q hq0 q ⟨hq0, hq⟩
  obtain ⟨Λ, P, hP, D, L, R, Δ, Δ', hΛ, hΛi, hΛm, hΛd, hD, hL, hR, hLR, hΔ, hΔ', hup, hdown⟩ :=
    exists_folded_rings hZ (E := E) (by
      rw [hZp]
      rintro _ ⟨p, hp, rfl⟩
      exact hc p hp) (r := r / (2 * q))
      ⟨div_pos hr.1 (by positivity), by rw [div_lt_iff₀ (by positivity)]; linarith⟩ (by
      rw [hZp]
      rintro _ ⟨p, hp, rfl⟩
      rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : 0 < 2 * q)]
      exact div_lt_div_of_pos_right (hYr p hp) (by positivity))
  -- the motion
  have hqI : q ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hq0, hq⟩
  have hBs := contDiff_midBox q q q
  have hBd := hBs.differentiable (by simp)
  have hΛ' := hΛ.differentiable (by simp)
  have hΦ : ContDiff ℝ ∞ (midBox q q q ∘ Λ) := hBs.comp hΛ
  have hΦd := hΦ.differentiable (by simp)
  obtain ⟨M, hM, hMβ⟩ := exists_motion_to_cube hΦ ((injective_midBox hqI hqI hqI).comp_injOn hΛi)
    (fun x hx => midBox_mem hqI hqI hqI (hΛm x hx))
    fun x hx => det3_comp_pos (hΛ' x) (hBd _) (hΛd x hx) (det3_midBox_pos hqI hqI hqI _)
  have hMd : Differentiable ℝ (M 1) := (hM.contDiff 1).differentiable (by simp)
  have h0 := isRinged_cylinderDiagram hc
  obtain ⟨S, hS0, hSc, hS⟩ := exists_moved h0.1 h0.2.1 hM
  rw [Boundary.figure_cylinderDiagram] at hS
  -- the folded row in the moved one
  have hin' : MeetsIn S.figure (midBox (1 / 8) (1 / 8) (1 / 8)) D.figure := by
    have h1 : MeetsIn Z.cylinder Λ D.figure := by
      rw [← hD]
      refine ⟨Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, (map_subset D Λ).1 z hz⟩⟩,
        Set.ext fun w => ⟨fun hw => hw.1, fun hw => ⟨hw, ?_⟩⟩⟩
      have : (0, 0) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact ⟨w.1 ⟨_, this⟩, ⟨_, rfl⟩, (map_subset D Λ).2 w hw ⟨_, rfl⟩⟩
    have h2 := hin.comp h1 hBd hΛ' (injective_midBox hqI hqI hqI).injOn
      (image_subset_iff.2 hΛm) (by
        rw [← Boundary.figure_cylinderDiagram]
        exact Z.cylinderDiagram.mem_Icc_of_mem_figure)
    rw [hS]
    exact (h2.map hΦd hMd (hM.bijective 1).1).congr hMβ
  have h8 : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  have hβ := contDiff_midBox (1 / 8) (1 / 8) (1 / 8)
  have hβd := hβ.differentiable (by simp)
  have hβi := (injective_midBox h8 h8 h8).injOn (s := Icc (0 : ℝ × ℝ × ℝ) 1)
  have hβm := fun x => midBox_mem h8 h8 h8 (x := x)
  have hβdet := fun x (_ : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) => det3_midBox_pos h8 h8 h8 x
  have hlev : ∃ h r : ℝ, 0 < r ∧ ∀ x, (midBox (1 / 8) (1 / 8) (1 / 8) x).2.2 = h + r * x.2.2 :=
    ⟨3 / 8, 1 / 4, by norm_num, fun x => by
      simp only [midBox]
      ring⟩
  obtain ⟨RL, hRL⟩ := exists_replaced hβ hβi hβm hβdet S D L hin' (upright_of_level L hβd hlev)
  replace hRL : RL.figure = outside (midBox (1 / 8) (1 / 8) (1 / 8) '' Icc 0 1) S.figure ⊔
    L.figure.map (midBox (1 / 8) (1 / 8) (1 / 8)) := hRL
  have hRLβ : MeetsIn RL.figure (midBox (1 / 8) (1 / 8) (1 / 8)) L.figure :=
    hRL ▸ meetsIn_outside_sup _ _ _
  obtain ⟨RR, hRR, hv⟩ := exists_replaced_presentedVal_eq (E.isRibbon_twistIso isRibbon_twist) hβ
    hβi
    hβm hβdet hY hY Boundary.isCentred_empty hP RL L R hRLβ (upright_of_level R hβd hlev) hLR
  replace hRR : RR.figure = outside (midBox (1 / 8) (1 / 8) (1 / 8) '' Icc 0 1) RL.figure ⊔
    R.figure.map (midBox (1 / 8) (1 / 8) (1 / 8)) := hRR
  -- the disks
  have hMβ' := fun x hx => (eventually_nhdsSet_iff_forall.1 hMβ x hx)
  have hβΔ : ∀ {Δ : Set (ℝ × ℝ × ℝ)}, Δ ⊆ openCube → midBox (1 / 8) (1 / 8) (1 / 8) '' Δ =
      M 1 '' (midBox q q q '' (Λ '' Δ)) := fun {Δ} h => by
    rw [image_image, image_image]
    exact image_congr fun x hx => (hMβ' x (openCube_subset_Icc (h hx))).self_of_nhds.symm
  have hsign : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ k : ℝ, fderiv ℝ Λ x (0, 0, 1) = (0, 0, k) →
      2 * q * k * (fderiv ℝ (M 1) (midBox q q q (Λ x)) (0, 0, 1)).2.2 = 1 / 4 := fun x hx k hk => by
    have h1 : fderiv ℝ (fun x => M 1 ((midBox q q q ∘ Λ) x)) x =
        fderiv ℝ (midBox (1 / 8) (1 / 8) (1 / 8)) x := EventuallyEq.fderiv_eq (hMβ' x hx)
    have h2 : fderiv ℝ (fun x => M 1 ((midBox q q q ∘ Λ) x)) x (0, 0, 1) = _ :=
      DFunLike.congr_fun (fderiv_comp x (hMd _) (hΦd x)) _
    rw [h1, ContinuousLinearMap.comp_apply, fderiv_comp x (hBd _) (hΛ' x),
      ContinuousLinearMap.comp_apply, hk, fderiv_midBox, fderiv_midBox] at h2
    have e : ((2 * q * ((0 : ℝ), (0 : ℝ), k).1, 2 * q * ((0 : ℝ), (0 : ℝ), k).2.1,
        2 * q * ((0 : ℝ), (0 : ℝ), k).2.2) : ℝ × ℝ × ℝ) = (2 * q * k) • (0, 0, 1) := by simp
    rw [e, map_smul] at h2
    have h3 := congrArg (fun x => x.2.2) h2
    simp only [Prod.smul_snd, smul_eq_mul] at h3
    rw [Function.comp_apply] at h3
    linarith
  have hinsert : ∀ {Δ : Set (ℝ × ℝ × ℝ)} {L : Diagram Boundary.empty P} {T : Diagram Y Y},
      IsRinged D L {Δ} → MeetsIn T.figure (midBox (1 / 8) (1 / 8) (1 / 8)) L.figure →
        outside (midBox (1 / 8) (1 / 8) (1 / 8) '' Icc 0 1) T.figure =
          outside (midBox (1 / 8) (1 / 8) (1 / 8) '' Icc 0 1) S.figure →
          IsRinged S T {M 1 '' (midBox q q q '' (Λ '' Δ))} := fun {Δ L T} hL hT hT' => by
    have h1 := isRinged_of_cubes (ι := Unit) (fun _ => hL) hS0 hSc (fun _ => hβ) (fun _ => hβi)
      (fun _ => hβm) (fun _ => hβdet) (fun _ => hlev) (fun _ _ h => (h rfl).elim) (fun _ => hin')
      (fun _ => hT) (by simpa only [iUnion_const] using hT')
    rwa [iUnion_const, image_singleton, hβΔ (hL.subset_openCube (mem_singleton Δ))] at h1
  have hout : outside (midBox (1 / 8) (1 / 8) (1 / 8) '' Icc 0 1) RL.figure =
      outside (midBox (1 / 8) (1 / 8) (1 / 8) '' Icc 0 1) S.figure := by
    rw [hRL, outside_outside_sup]
  have h1 : midBox q q q '' (Λ '' Δ) = flatDisk (1 / 2 + 2 * q * (13 / 16 - 1 / 2)) r := by
    rw [hΔ, image_midBox_flatDisk hq0, hrq']
  have h2 : midBox q q q '' (Λ '' Δ') = flatDisk (1 / 2) r := by
    rw [hΔ', image_midBox_flatDisk hq0, hrq', sub_self, mul_zero, add_zero]
  have hRL' := hinsert hL hRLβ hout
  have hRR' := hinsert hR (T := RR) (by
    rw [hRR]
    exact meetsIn_outside_sup _ _ _) (by rw [hRR, outside_outside_sup, hout])
  rw [h2] at hRR'
  obtain ⟨R₀, hR₀, hR₀v⟩ := exists_ringed_row_above hY hc hr hYr
    (h := 1 / 2 + 2 * q * (13 / 16 - 1 / 2)) ⟨by linarith, by linarith⟩
  rw [← h1] at hR₀
  refine ⟨M, S, RR, hM, hS, hRR', hv.trans ((hR₀.presentedVal_eq hY hY (D' := S) ?_ hM ?_ ?_).trans
    hR₀v), ?_⟩
  · rwa [image_singleton]
  · rwa [Boundary.figure_cylinderDiagram]
  · rintro _ rfl _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨k, hk, hk'⟩ := hup x hx
    have h3 := hsign x (openCube_subset_Icc (hL.subset_openCube (mem_singleton Δ) hx)) k hk'
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * q * k)).1 (by rw [h3]; norm_num)
  · rw [← h2]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨k, hk, hk'⟩ := hdown x hx
    have h3 := hsign x (openCube_subset_Icc (hR.subset_openCube (mem_singleton Δ') hx)) _ hk'
    have h4 : 0 < 2 * q * k := by positivity
    by_contra hcon
    nlinarith [not_lt.1 hcon]

end Kirby.DiskValue

end
