/-
The segment of a radius between neighbouring strands of a surgery curve.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.LabelStrands
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFamilies

/-!
# The segment between neighbouring strands

The crossings of the strands `j` and `j + 1` with a level of a lower circle on the meridian bound
a segment of that circle, in the band of the meridian, which no other circle of the first family
meets and in whose interior the curve of the surgery has no point.

## Main results

* `FarFloer.Cosmetic.injOn_turnLevel`: one crossing of a strand with a level in the zone.
* `FarFloer.Cosmetic.segment_spec`: the segment.
* `FarFloer.Cosmetic.exists_segment_arc`: the segment as an arc of the lower circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer KnotFloer
  KnotFloer.SurgeryFormula FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

/-- A strand takes a level at most once in the zone of the turns. -/
theorem injOn_turnLevel {q : ℕ} {n : ℤ} {ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) (hn : n ≠ 0) (j : ℤ) :
    InjOn (turnLevel q n ε j) (Ioo (5 / 8) (3 / 4)) := by
  have hc : ContinuousOn (turnLevel q n ε j) (Ioo (5 / 8) (3 / 4)) :=
    contDiff_turnLevel.continuous.continuousOn
  rcases lt_or_gt_of_ne hn with h | h
  · refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc fun θ hθ => ?_).injOn
    rw [interior_Ioo] at hθ
    exact deriv_turnLevel_pos hq hε hεq h j hθ
  · refine (strictAntiOn_of_deriv_neg (convex_Ioo _ _) hc fun θ hθ => ?_).injOn
    rw [interior_Ioo] at hθ
    exact deriv_turnLevel_neg hq hε hεq h j hθ

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {ε b η : ℝ} {γ : Circle → S}

omit [RiemannSurface S] in
/-- **The segment between neighbouring strands** is on the lower circle and meets the first family
only in its ends, on the curve of the surgery. -/
theorem segment_spec
    (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η (fun j θ => b + turnLevel q n ε j θ) γ)
    (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hn : n ≠ 0) (φ : ℝ) {i : Fin (t + 1)} {x : ℝ}
    (hx : x ∈ F.level F.μ i) {j : ℤ} {θ θ' : ℝ} (hθ : θ ∈ Ioo (5 / 8 : ℝ) (3 / 4))
    (hθ' : θ' ∈ Ioo (5 / 8 : ℝ) (3 / 4)) (he : b + turnLevel q n ε j θ = x)
    (he' : b + turnLevel q n ε (j + 1) θ' = x) {y : ℝ} (hy : y ∈ uIcc θ θ') :
    F.band F.μ (x, y) ∈ range (F.lower i) ∧
      ∀ k, F.band F.μ (x, y) ∈ range (shiftedFamily F φ γ k) → k = F.μ ∧ (y = θ ∨ y = θ') := by
  have hI : y ∈ Ioo (5 / 8 : ℝ) (3 / 4) := ordConnected_Ioo.uIcc_subset hθ hθ' hy
  have hy1 : |y| < 3 / 4 := abs_lt.2 ⟨by linarith [hI.1], hI.2⟩
  refine ⟨((F.isRadial F.μ).mem_iff i (x, y) (hy1.trans (by norm_num))).2 hx, fun k hk => ?_⟩
  obtain rfl : k = F.μ := by
    by_contra hne
    obtain ⟨u, hu⟩ := hk
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [shiftedFamily_exp φ γ hne] at hu
    exact hne (F.band_disjoint k F.μ _ _ (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num))
      (hy1.trans (by norm_num)) hu)
  rw [shiftedFamily_self] at hk
  obtain ⟨l, hl⟩ := (D.curve.band_mem_middle_iff D.strands D.frame D.injective hy1.le).1 hk
  have hq := D.strands.pos
  rcases eq_or_eq_succ_of_mem_uIcc (x := x - b) hq hε hεq
    (show turnLevel q n ε j θ = x - b by linarith)
    (show turnLevel q n ε (j + 1) θ' = x - b by linarith)
    (show turnLevel q n ε l y = x - b by linarith) hy with rfl | rfl
  · exact ⟨rfl, Or.inl (injOn_turnLevel hq hε hεq hn l hI hθ (by linarith))⟩
  · exact ⟨rfl, Or.inr (injOn_turnLevel hq hε hεq hn (j + 1) hI hθ' (by linarith))⟩

omit [RiemannSurface S] in
/-- **The segment as an arc of the lower circle**: shorter than a turn, from the crossing of the
strand `j` to that of the strand `j + 1`, and off the first family between them. -/
theorem exists_segment_arc
    (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η (fun j θ => b + turnLevel q n ε j θ) γ)
    (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hn : n ≠ 0) (φ : ℝ) {i : Fin (t + 1)} {x : ℝ}
    (hx : x ∈ F.level F.μ i) {j : ℤ} {θ θ' : ℝ} (hθ : θ ∈ Ioo (5 / 8 : ℝ) (3 / 4))
    (hθ' : θ' ∈ Ioo (5 / 8 : ℝ) (3 / 4)) (he : b + turnLevel q n ε j θ = x)
    (he' : b + turnLevel q n ε (j + 1) θ' = x) {w : Circle}
    (hw : F.lower i w = F.band F.μ (x, θ)) :
    ∀ s : ℝ, Circle.exp s = w → ∃ s' : ℝ, s' ≠ s ∧ |s' - s| < 2 * π ∧
      F.lower i (Circle.exp s') = F.band F.μ (x, θ') ∧
      ∀ r ∈ uIoo s s', ∀ k, F.lower i (Circle.exp r) ∉ range (shiftedFamily F φ γ k) := by
  intro s hs
  have hspec := fun {y : ℝ} (hy : y ∈ uIcc θ θ') =>
    segment_spec D hε hεq hn φ hx hθ hθ' he he' hy
  have hlt : ∀ {y : ℝ}, y ∈ uIcc θ θ' → |y| < 1 := fun {y} hy => by
    have h := ordConnected_Ioo.uIcc_subset hθ hθ' hy
    exact abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have hne : θ ≠ θ' := by
    rintro rfl
    have := turnLevel_add_le (n := n) (θ := θ) D.strands.pos hε hεq (lt_add_one j)
    linarith
  -- the parameter along the segment
  have hE := (F.lower_isSmoothEmbedding i).isEmbedding
  let y : ℝ → ℝ := fun u => θ + u * (θ' - θ)
  have hy : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ uIcc θ θ' := fun u hu => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨u, hu, by simp [y, smul_eq_mul]⟩
  let g : C(Icc (0 : ℝ) 1, Circle) :=
    ⟨fun u => hE.toHomeomorph.symm ⟨F.band F.μ (x, y u), (hspec (hy u u.2)).1⟩,
      hE.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk
        ((F.isBand F.μ).contMDiff.continuous.comp (continuous_const.prodMk
          (by fun_prop : Continuous fun u : Icc (0 : ℝ) 1 => y u))) _)⟩
  have hg : ∀ u, F.lower i (g u) = F.band F.μ (x, y u) := fun u =>
    congrArg Subtype.val (hE.toHomeomorph.apply_symm_apply
      ⟨F.band F.μ (x, y u), (hspec (hy u u.2)).1⟩)
  obtain ⟨G, hG, hG0⟩ : ∃ G : C(Icc (0 : ℝ) 1, ℝ), (∀ u, Circle.exp (G u) = g u) ∧
      G ⟨0, by norm_num⟩ = s := by
    let p : C(unitInterval, Circle) := g
    have hp : p 0 = Circle.exp s := hE.injective <| by
      rw [hs, hw]
      refine (hg ⟨0, by norm_num⟩).trans ?_
      simp [y]
    exact ⟨Circle.isCoveringMap_exp.liftPath p s hp,
      fun u => congrFun (Circle.isCoveringMap_exp.liftPath_lifts p s hp) u,
      Circle.isCoveringMap_exp.liftPath_zero p s hp⟩
  have hinj : ∀ u v, Circle.exp (G u) = Circle.exp (G v) → u = v := fun u v h => by
    rw [hG, hG] at h
    obtain ⟨h2, -⟩ := (F.isBand F.μ).injective (x, y u) (x, y v) (hlt (hy u u.2))
      (hlt (hy v v.2)) (by rw [← hg, ← hg, h])
    have h3 : θ + (u : ℝ) * (θ' - θ) = θ + (v : ℝ) * (θ' - θ) := h2
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (add_left_cancel h3))
  set e : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  set o : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hconn : IsPreconnected (range G) := isPreconnected_range G.continuous
  refine ⟨G e, fun h => ?_, ?_, ?_, fun r hr k hk => ?_⟩
  · have h' := hinj e o (by rw [hG0, h])
    exact one_ne_zero (congrArg Subtype.val h')
  · by_contra hbig
    rw [not_lt] at hbig
    obtain ⟨v, hv, hvne, hvk⟩ : ∃ v, v ∈ uIcc (G o) (G e) ∧ v ≠ G o ∧
        Circle.exp v = Circle.exp (G o) := by
      rw [hG0]
      rcases le_abs.1 hbig with h | h
      · exact ⟨s + 2 * π, mem_uIcc.2 (Or.inl ⟨by linarith [Real.pi_pos], by linarith⟩),
          by linarith [Real.pi_pos], Circle.periodic_exp s⟩
      · exact ⟨s - 2 * π, mem_uIcc.2 (Or.inr ⟨by linarith, by linarith [Real.pi_pos]⟩),
          by linarith [Real.pi_pos], Circle.periodic_exp.sub_eq s⟩
    obtain ⟨u, rfl⟩ := hconn.ordConnected.uIcc_subset (mem_range_self o) (mem_range_self e) hv
    exact hvne (congrArg G (hinj _ _ hvk))
  · rw [hG, hg]
    simp [y, e]
  · obtain ⟨u, rfl⟩ := hconn.ordConnected.uIcc_subset (mem_range_self o) (mem_range_self e)
      (uIoo_subset_uIcc_self (hG0.symm ▸ hr))
    rw [hG, hg] at hk
    obtain ⟨-, h | h⟩ := (hspec (hy u u.2)).2 k hk
    · have h1 : (u : ℝ) * (θ' - θ) = 0 := by simpa [y] using h
      have hu : u = o := Subtype.ext ((mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hne.symm))
      rw [hu, hG0] at hr
      exact left_notMem_uIoo hr
    · have h1 : ((u : ℝ) - 1) * (θ' - θ) = 0 := by
        simp only [y] at h
        linarith
      have hu : u = e :=
        Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hne.symm)))
      rw [hu] at hr
      exact right_notMem_uIoo hr

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
