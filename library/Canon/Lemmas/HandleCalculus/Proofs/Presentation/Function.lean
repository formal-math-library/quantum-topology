/-
The Morse function of a presentation.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Coordinates
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Steps
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Middle
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.NodeField
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.GluedFlow

/-!
# The Morse function of a presentation

The functions below the lower cut and above the upper one and the quadratic functions at the
centres of the handles, raised by steps across the two cuts, give a Morse function with the field
of the presentation as a pseudo-gradient; the field is fit for a node.

## Main definitions

* `HandleCalculus.Presentation.handleCoords`: real 4-space as the plane of a handle.

## Main results

* `HandleCalculus.Presentation.Data.exists_nodeField`.
-/

noncomputable section

open Set Metric Filter Function Canon
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Kirby (secondCoord firstCoord hollowBall)
open HandleCalculus.HollowModel (hollowFun mem_hollowBall_iff openHollow)
open HandleCalculus.HollowCut (cutFun)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The two complex coordinates of 4-space. -/
def handleCoords : E4 ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (firstCoord p, secondCoord p)
      map_add' := fun p q => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [firstCoord, secondCoord]
      map_smul' := fun a p => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [firstCoord, secondCoord]
      invFun := fun q => Kirby.Straightening.join q.1 q.2
      left_inv := fun p => Kirby.Straightening.join_coords p
      right_inv := fun q => by simp }

theorem handleCoords_linField (p : E4) :
    handleCoords (linField 2 p) = (-(handleCoords p).1, (handleCoords p).2) := by
  show (firstCoord (linField 2 p), secondCoord (linField 2 p)) = (-firstCoord p, secondCoord p)
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [firstCoord, secondCoord, linField_apply, morseSign]

/-- The field `linField 2` has a linear zero of index two at the origin. -/
theorem isLinearZero_linField : IsLinearZero (linField 2 : E4 → E4) 0 2 := by
  refine ⟨by norm_num, OpenPartialHomeomorph.refl E4, ?_, mem_univ _, rfl, fun x _ l => ?_⟩
  · have h := IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) (0 : E4)
    rwa [chartAt_self_eq] at h
  · show differential (𝓡 4) (𝓡 4) (id : E4 → E4) x (linField 2 x) l = _
    rw [show differential (𝓡 4) (𝓡 4) (id : E4 → E4) x = ContinuousLinearMap.id ℝ E4 from
      mfderiv_id]
    rfl

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}
  (D : Data M o t c ε)

namespace Data

omit [T2Space M] in
/-- A field linear near the centre of a handle has a linear zero of index two there. -/
theorem isLinearZero_centre {X : M → E4} (j : Fin m)
    (hpure : ∀ q ∈ pureBox, X (D.η j q) = differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q (-q.1, q.2)) :
    IsLinearZero X (D.η j 0) 2 := by
  set U : Set E4 := handleCoords ⁻¹' (ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (1 / 2))
  have hU : IsOpen U := (isOpen_ball.prod isOpen_ball).preimage handleCoords.continuous
  have h0 : (0 : E4) ∈ U := by simp [U]
  have hdiff : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (D.η j ∘ handleCoords) 0 := by
    have h1 : IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ handleCoords 0 :=
      handleCoords.toDiffeomorph.isLocalDiffeomorph 0
    exact h1.comp (K := 𝓡 4) (P := M) (g := D.η j)
      (hg := by rw [map_zero]; exact D.isLocalDiffeomorphAt_handle (by simp))
  have h := isLinearZero_linField.map (Y := X) hU h0 hdiff fun x hx => by
    have hbox : handleCoords x ∈ pureBox :=
      Set.prod_mono ball_subset_closedBall ball_subset_closedBall hx
    have hcomp : differential (𝓡 4) (𝓡 4) (D.η j ∘ handleCoords) x =
        (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) (handleCoords x)).comp
          (handleCoords : E4 →L[ℝ] ℂ × ℂ) := by
      show mfderiv (𝓡 4) (𝓡 4) (D.η j ∘ handleCoords) x = _
      rw [mfderiv_comp x ((D.ηinv_spec j).mdifferentiableAt
        ((D.ηinv_spec j).subset (pureBox_subset hbox)))
        handleCoords.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        handleCoords.fderiv]
      rfl
    rw [hcomp]
    simp only [comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      handleCoords_linField]
    exact hpure _ hbox
  simpa using h

/-- The quadratic function at the centre of a handle. -/
def quadFun (j : Fin m) (x : M) : ℝ := D.sideFun j x - D.coreFun j x

omit [T2Space M] in
theorem isNondegenerateCriticalPoint_quadFun (j : Fin m) :
    IsNondegenerateCriticalPoint (𝓡 4) (D.quadFun j) (D.η j 0) := by
  set Q : ℂ × ℂ → ℝ := fun p => ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2
  set x := D.η j 0
  have hq : (0 : ℂ × ℂ) ∈ bidisc := by simp
  have hqU := (D.ηinv_spec j).subset hq
  have h0 : D.ηinv j x = 0 := (D.ηinv_spec j).leftInvOn hqU
  let B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
    (2 : ℝ) • (ContinuousLinearMap.bilinearComp (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
        (ContinuousLinearMap.snd ℝ ℂ ℂ) (ContinuousLinearMap.snd ℝ ℂ ℂ) -
      ContinuousLinearMap.bilinearComp (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
        (ContinuousLinearMap.fst ℝ ℂ ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ))
  have hQ : ∀ p, HasFDerivAt Q (B p) p := fun p => by
    refine ((((hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd).sub
      ((hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst))).congr_fderiv ?_
    ext v <;> simp [B] <;> ring
  have hQ' : fderiv ℝ Q = B := funext fun p => (hQ p).fderiv
  have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) 2 (D.ηinv j) x :=
    ((D.ηinv_spec j).contMDiffAt_inv 0 hq).of_le (WithTop.coe_le_coe.2 le_top)
  have hb : Bijective (differential (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (D.ηinv j) x) := by
    have hinv : ∀ w, differential (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (D.ηinv j) x
        (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) 0 w) = w := fun w =>
      (D.ηinv_spec j).mfderiv_inv_apply hqU w
    refine ⟨fun v v' hv => ?_, fun w => ⟨_, hinv w⟩⟩
    obtain ⟨w, rfl⟩ := ((D.ηinv_spec j).bijective_mfderiv 0 hqU).2 v
    obtain ⟨w', rfl⟩ := ((D.ηinv_spec j).bijective_mfderiv 0 hqU).2 v'
    have : w = w' := (hinv w).symm.trans (hv.trans (hinv w'))
    rw [this]
  have h := isNondegenerateCriticalPoint_comp (g := Q) BoundarylessManifold.isInteriorPoint hf hb
    (by rw [h0]; exact (((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ))).contDiffAt)
    (by rw [h0, hQ', map_zero]) fun u hu => by
      rw [h0, hQ', B.fderiv] at hu
      have h := hu (-u.1, u.2)
      simp only [B, smul_apply, sub_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coe_fst', innerSL_apply_apply, inner_neg_right,
        real_inner_self_eq_norm_sq, smul_eq_mul] at h
      have h1 : ‖u.1‖ = 0 := by nlinarith [norm_nonneg u.1, norm_nonneg u.2]
      have h2 : ‖u.2‖ = 0 := by nlinarith [norm_nonneg u.1, norm_nonneg u.2]
      exact Prod.ext (norm_eq_zero.1 h1) (norm_eq_zero.1 h2)
  have e : D.quadFun j = Q ∘ D.ηinv j := funext fun y => by
    simp [quadFun, sideFun, coreFun, Q]
  rw [e]
  exact h

/-- A presentation has a Morse function and a field fit for its node. -/
theorem exists_nodeField [CompactSpace M] : ∃ (f : M → ℝ) (X : M → E4) (φ : ℝ → M → M)
    (h : M → ℝ) (μ ν ρ : ℝ), D.IsNodeField f X φ h μ ν ρ := by
  classical
  obtain ⟨Φ⟩ := D.exists_model
  have hcentre : ∀ j, IsLinearZero Φ.X (D.η j 0) 2 := fun j =>
    D.isLinearZero_centre j fun q hq => Φ.eq_pure j q hq
  -- where the handles are
  have hball_handle : ∀ q ∈ openHollow c ε, ∀ j, D.g q ∉ D.η j '' bidisc := by
    rintro q hq j ⟨p, hp, hpe⟩
    have hqH : q ∈ hollowBall (range c) ε :=
      (mem_hollowBall_iff D.config.2.1).2 fun a => (hq a).le
    obtain ⟨hn, hqt⟩ := (D.copy.ball_eq_handle hqH hp).1 hpe.symm
    exact (hq none).ne (hqt ▸ (D.attach_hollowFun j _).1)
  have hlow_high : ∀ x ∈ D.g '' openHollow c ε, x ∉ D.k '' openHollow D.c' D.ε' := by
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, hpe⟩
    have hqH : q ∈ hollowBall (range c) ε :=
      (mem_hollowBall_iff D.config.2.1).2 fun a => (hq a).le
    exact D.ball_notMem_interior hqH (hpe ▸ D.top_subset (mem_image_of_mem _
      ((mem_hollowBall_iff D.config'.2.1).2 fun a => (hp a).le)))
  have htop_handle : ∀ j, ∀ q ∈ bidisc, D.η j q ∉ D.k '' openHollow D.c' D.ε' := by
    rintro j q hq ⟨p, hp, hpe⟩
    exact D.handle_notMem_interior hq (hpe ▸ D.top_subset (mem_image_of_mem _
      ((mem_hollowBall_iff D.config'.2.1).2 fun a => (hp a).le)))
  have hzero_bidisc : (0 : ℂ × ℂ) ∈ bidisc := by simp
  have hlc : ∀ j, 0 < Φ.low (D.η j 0) ∧ Φ.high (D.η j 0) < 0 := fun j =>
    ⟨not_le.1 fun h => by
      obtain ⟨q, hq, hqe⟩ := Φ.low_le_subset h
      exact hball_handle q hq j ⟨0, hzero_bidisc, hqe.symm⟩,
    not_le.1 fun h => htop_handle j 0 hzero_bidisc (Φ.high_ge_subset h)⟩
  have hdisj : ∀ x, 0 ≤ Φ.high x → 0 < Φ.low x := fun x hx => not_le.1 fun h =>
    hlow_high x (Φ.low_le_subset h) (Φ.high_ge_subset hx)
  -- the zeros
  have hclass : ∀ p, Φ.X p = 0 → (Φ.low p < 0 ∧ IsCriticalPoint (𝓡 4) Φ.lowFun p) ∨
      (0 < Φ.high p ∧ IsCriticalPoint (𝓡 4) Φ.highFun p) ∨ ∃ j, p = D.η j 0 := by
    intro p hp
    rcases Φ.cases p with h | h | h | ⟨s, hs⟩
    · exact Or.inl ⟨h, by_contra fun hc => (Φ.low_pos p h.le hc).ne' (by rw [hp, map_zero])⟩
    · exact Or.inr (Or.inl ⟨h,
        by_contra fun hc => (Φ.high_pos p h.le hc).ne' (by rw [hp, map_zero])⟩)
    · exact Or.inr (Or.inr h)
    · rw [Φ.isFlow.eq_self_of_field_eq_zero Φ.contMDiff_X hp] at hs
      rcases hs with h | h
      · exact absurd (Φ.isFlowCut_low.pos p h) (by rw [hp, map_zero]; exact lt_irrefl 0)
      · exact absurd (Φ.isFlowCut_high.pos p h) (by rw [hp, map_zero]; exact lt_irrefl 0)
  have hindex : ∀ p i, IsLinearZero Φ.X p i → (i ≤ 1 ∧ Φ.low p < 0) ∨
      (3 ≤ i ∧ 0 < Φ.high p) ∨ (i = 2 ∧ ∃ j, p = D.η j 0) := by
    intro p i hi
    rcases hclass p hi.field_eq_zero with ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨j, rfl⟩
    · obtain ⟨-, -, -, ⟨i', hi', hl⟩, -⟩ := Φ.low_crit p h.le hc
      exact Or.inl ⟨hl.unique hi ▸ hi', h⟩
    · obtain ⟨-, -, -, ⟨i', hi', hl⟩, -⟩ := Φ.high_crit p h.le hc
      exact Or.inr (Or.inl ⟨hl.unique hi ▸ hi', h⟩)
    · exact Or.inr (Or.inr ⟨hi.unique (hcentre j), j, rfl⟩)
  -- the cut-offs at the centres
  set B₀ : Set (ℂ × ℂ) := ball (0 : ℂ) (5 / 8) ×ˢ ball (0 : ℂ) (3 / 8)
  set B₁ : Set (ℂ × ℂ) := closedBall (0 : ℂ) (5 / 8) ×ˢ closedBall (0 : ℂ) (3 / 8)
  set B₂ : Set (ℂ × ℂ) := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
  have hB₂ : B₂ ⊆ bidisc := Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hB₁₂ : B₁ ⊆ B₂ := Set.prod_mono (closedBall_subset_ball (by norm_num))
    (closedBall_subset_ball (by norm_num))
  have hB₀₁ : B₀ ⊆ B₁ := Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hopen : ∀ j, IsOpen (D.η j '' B₀) := fun j =>
    D.isOpen_handle_image (isOpen_ball.prod isOpen_ball) (hB₀₁.trans (hB₁₂.trans hB₂))
  have hclosed : ∀ j, IsClosed (D.η j '' B₁) := fun j =>
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((D.copy.continuousOn_handle j).mono (hB₁₂.trans hB₂))).isClosed
  set B₃ : Set (ℂ × ℂ) := closedBall (0 : ℂ) (1 / 4) ×ˢ closedBall (0 : ℂ) (1 / 4)
  have hB₃₀ : B₃ ⊆ B₀ := Set.prod_mono (closedBall_subset_ball (by norm_num))
    (closedBall_subset_ball (by norm_num))
  have hbump : ∀ j, ∃ β : C^(⊤ : ℕ∞)⟮𝓡 4, M; 𝓘(ℝ, ℝ), ℝ⟯,
      EqOn β 0 (D.η j '' B₀)ᶜ ∧ EqOn β 1 (D.η j '' B₃) := fun j => by
    obtain ⟨β, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) (n := (⊤ : ℕ∞))
      (s := (D.η j '' B₀)ᶜ) (t := D.η j '' B₃) (hopen j).isClosed_compl
      (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
        ((D.copy.continuousOn_handle j).mono (hB₃₀.trans (hB₀₁.trans (hB₁₂.trans hB₂))))).isClosed
      (disjoint_compl_left_iff_subset.2 (image_mono hB₃₀))
    exact ⟨β, h0, h1⟩
  choose β hβ0 hβ1 using hbump
  set G : M → ℝ := fun x => ∑ j, β j x * D.quadFun j x
  have hβn : ∀ j x, x ∉ D.η j '' B₁ → ∀ᶠ y in 𝓝 x, β j y = 0 := fun j x hx =>
    ((hclosed j).isOpen_compl.eventually_mem hx).mono fun y hy =>
      hβ0 j fun h => hy (image_mono hB₀₁ h)
  have hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G := contMDiff_finsetSum fun j _ x => by
    by_cases hx : x ∈ D.η j '' B₁
    · obtain ⟨q, hq, rfl⟩ := hx
      have hq' : q ∈ bidisc := hB₂ (hB₁₂ hq)
      refine (β j).contMDiff.contMDiffAt.mul (ContMDiffAt.sub ?_ ?_)
      · exact (((contDiff_snd.norm_sq ℝ).sub contDiff_const).contMDiff.contMDiffAt).comp _
          ((D.ηinv_spec j).contMDiffAt_inv q hq')
      · exact (((contDiff_fst.norm_sq ℝ).sub contDiff_const).contMDiff.contMDiffAt).comp _
          ((D.ηinv_spec j).contMDiffAt_inv q hq')
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hβn j x hx).mono fun y hy => by simp [hy])
  set f₀ : M → ℝ := fun x => Φ.lowFun x + Φ.highFun x + G x
  have hf₀ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f₀ :=
    (Φ.contMDiff_lowFun.add Φ.contMDiff_highFun).add hG
  have hGzero : ∀ x, (∀ j, x ∉ D.η j '' bidisc) → ∀ᶠ y in 𝓝 x, G y = 0 := fun x hx =>
    (eventually_all.2 fun j => hβn j x fun h => hx j (image_mono (hB₁₂.trans hB₂) h)).mono
      fun y hy => Finset.sum_eq_zero fun j _ => by simp [hy j]
  have hloLow : ∀ x, Φ.low x ≤ 0 → f₀ =ᶠ[𝓝 x] Φ.lowFun := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := Φ.low_le_subset hx
    have hqU := D.ginv_spec.subset ((mem_hollowBall_iff D.config.2.1).2 fun a => (hq a).le)
    have hev : ∀ᶠ y in 𝓝 (D.g q), y ∈ D.g '' openHollow c ε :=
      (D.eventually_ginv hqU (HollowModel.isOpen_openHollow.eventually_mem hq)).mono fun y hy =>
        ⟨D.ginv y, hy.1, hy.2⟩
    filter_upwards [hev, hGzero _ (hball_handle q hq)] with y hy hy'
    simp [f₀, hy', Φ.highFun_zero y (hlow_high y hy)]
  have hhiHigh : ∀ x, 0 ≤ Φ.high x → f₀ =ᶠ[𝓝 x] Φ.highFun := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := Φ.high_ge_subset hx
    have hqU := D.kinv_spec.subset ((mem_hollowBall_iff D.config'.2.1).2 fun a => (hq a).le)
    have hc : ContinuousAt D.kinv (D.k q) :=
      (D.kinv_spec.contMDiffOn_inv.continuousOn _ (mem_image_of_mem _ hqU)).continuousAt
        (D.kinv_spec.isOpen_image.mem_nhds (mem_image_of_mem _ hqU))
    filter_upwards [D.kinv_spec.isOpen_image.mem_nhds (mem_image_of_mem _ hqU),
      hc.eventually_mem (HollowModel.isOpen_openHollow.mem_nhds
        (by rwa [D.kinv_spec.leftInvOn hqU])),
      hGzero _ fun j => fun ⟨p, hp, hpe⟩ => htop_handle j p hp (hpe ▸ mem_image_of_mem _ hq)]
      with y ⟨p, hp, hpe⟩ hy hy'
    rw [← hpe, D.kinv_spec.leftInvOn hp] at hy
    simp [f₀, hy', Φ.lowFun_zero y fun h => hlow_high y h ⟨p, hy, hpe⟩]
  have hcent : ∀ j, f₀ =ᶠ[𝓝 (D.η j 0)] D.quadFun j := fun j => by
    have hnhds : D.η j '' (ball (0 : ℂ) (1 / 4) ×ˢ ball (0 : ℂ) (1 / 4)) ∈ 𝓝 (D.η j 0) :=
      (D.isOpen_handle_image (isOpen_ball.prod isOpen_ball)
        (Set.prod_mono ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
          ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall))).mem_nhds
        (mem_image_of_mem _ (by simp))
    filter_upwards [hnhds] with y ⟨q, hq, hqy⟩
    have hq3 : q ∈ B₃ := Set.prod_mono ball_subset_closedBall ball_subset_closedBall hq
    have hqb : q ∈ bidisc := hB₂ (hB₁₂ (hB₀₁ (hB₃₀ hq3)))
    subst hqy
    have h1 : Φ.lowFun (D.η j q) = 0 := Φ.lowFun_zero _ fun ⟨p, hp, hpe⟩ =>
      hball_handle p hp j ⟨q, hqb, hpe.symm⟩
    have h2 : Φ.highFun (D.η j q) = 0 := Φ.highFun_zero _ (htop_handle j q hqb)
    have h3 : ∀ i, i ≠ j → β i (D.η j q) = 0 := fun i hij => hβ0 i fun ⟨p, hp, hpe⟩ =>
      hij (D.copy.handle_eq (hB₂ (hB₁₂ (hB₀₁ hp))) hqb hpe).1
    simp only [f₀, G, h1, h2, zero_add]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [h3 i hi])
      (fun hj => absurd (Finset.mem_univ j) hj), hβ1 j (mem_image_of_mem _ hq3)]
    simp
  have hd : ∀ (F : M → ℝ) x, f₀ =ᶠ[𝓝 x] F →
      differential (𝓡 4) 𝓘(ℝ, ℝ) f₀ x = differential (𝓡 4) 𝓘(ℝ, ℝ) F x :=
    fun F x h => h.mfderiv_eq
  have hevpos : ∀ (F : M → ℝ) x, f₀ =ᶠ[𝓝 x] F →
      (∀ᶠ y in 𝓝[≠] x, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) F y (Φ.X y)) →
      ∀ᶠ y in 𝓝[≠] x, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f₀ y (Φ.X y) := fun F x h hpos => by
    filter_upwards [hpos, h.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds] with y hy hy'
    rwa [hd F y hy']
  obtain ⟨f, hfM, hfX⟩ := exists_isPseudoGradient_of_cuts Φ.contMDiff_X Φ.isFlow
    (h := fun b : Bool => if b then Φ.low else Φ.high)
    (fun b => by cases b <;> simp [Φ.isFlowCut_low, Φ.isFlowCut_high]) hf₀
    (fun p hp => by
      rcases hclass p hp with ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨j, rfl⟩
      · obtain ⟨-, -, hnd, -, hev⟩ := Φ.low_crit p h.le hc
        exact ⟨hnd.congr_of_eventuallyEq (hloLow p h.le), hevpos _ p (hloLow p h.le) hev⟩
      · obtain ⟨-, -, hnd, -, hev⟩ := Φ.high_crit p h.le hc
        exact ⟨hnd.congr_of_eventuallyEq (hhiHigh p h.le), hevpos _ p (hhiHigh p h.le) hev⟩
      · refine ⟨(D.isNondegenerateCriticalPoint_quadFun j).congr_of_eventuallyEq (hcent j),
          hevpos _ _ (hcent j) ?_⟩
        have hnhds : D.η j '' (ball (0 : ℂ) (1 / 4) ×ˢ ball (0 : ℂ) (1 / 4)) ∈ 𝓝 (D.η j 0) :=
          (D.isOpen_handle_image (isOpen_ball.prod isOpen_ball)
            (Set.prod_mono ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
              ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall))).mem_nhds
            (mem_image_of_mem _ (by simp))
        filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with y ⟨q, hq, hqy⟩
          (hy : y ≠ D.η j 0)
        subst hqy
        have hqb : q ∈ pureBox := Set.prod_mono
          ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
          ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall) hq
        have hqd := pureBox_subset hqb
        have hmd : ∀ (F : M → ℝ), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 F (D.η j '' D.handleNhds j) →
            MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) F (D.η j q) := fun F hF =>
          ((hF _ (mem_image_of_mem _ ((D.ηinv_spec j).subset hqd))).contMDiffAt
            ((D.ηinv_spec j).isOpen_image.mem_nhds (mem_image_of_mem _
              ((D.ηinv_spec j).subset hqd)))).mdifferentiableAt one_ne_zero
        have hsub : differential (𝓡 4) 𝓘(ℝ, ℝ) (D.quadFun j) (D.η j q) =
            differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q) -
              differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) (D.η j q) :=
          mfderiv_sub (hmd _ (D.contMDiffOn_sideFun j)) (hmd _ (D.contMDiffOn_coreFun j))
        obtain ⟨hc1, hc2⟩ := D.differential_linPush hqd
        rw [hsub, Φ.eq_pure j q hqb, sub_apply, hc1, hc2]
        have hne : q ≠ 0 := fun h => hy (by rw [h])
        rcases q with ⟨a, b⟩
        by_cases ha : a = 0
        · have hb : 0 < ‖b‖ := norm_pos_iff.2 fun hb => hne (by simp [ha, hb])
          nlinarith [norm_nonneg a]
        · nlinarith [norm_pos_iff.2 ha, norm_nonneg b])
    (fun x hx hle => by
      have noLow : Φ.low x < 0 → False := fun h => hle.not_gt (by
        rw [hd _ _ (hloLow x h.le)]
        exact Φ.low_pos x h.le fun hc => hx (Φ.low_crit x h.le hc).2.1)
      have noHigh : 0 < Φ.high x → False := fun h => hle.not_gt (by
        rw [hd _ _ (hhiHigh x h.le)]
        exact Φ.high_pos x h.le fun hc => hx (Φ.high_crit x h.le hc).2.1)
      rcases Φ.cases x with h | h | ⟨j, rfl⟩ | ⟨s, hs | hs⟩
      · exact (noLow h).elim
      · exact (noHigh h).elim
      · exact absurd (hcentre j).field_eq_zero hx
      · exact ⟨true, s, by simpa using hs⟩
      · exact ⟨false, s, by simpa using hs⟩)
  refine ⟨f, Φ.X, Φ.φ, Φ.low, Φ.μ, Φ.ν, Φ.ρ, {
    isMorse := hfM
    isPseudoGradient := hfX
    isFlow := Φ.isFlow
    isLinearZero := fun p hp => ?_
    isFlowCut := Φ.isFlowCut_low
    neg_iff := fun p i hi => ?_
    noConnection := fun x p q i hp hi hq hbot htop => ?_
    index_two_iff := fun p => ⟨fun hp => ?_, ?_⟩
    isCutData := Φ.isCutData
    near := Φ.near
    level := Φ.low_level
    low_set := Φ.low_set
    cut_eventuallyEq := fun q hq => Φ.low_eventuallyEq q hq.le
    eq_pure := fun j q hq => ?_
    core_neg := Φ.core_neg
    side_pos := Φ.side_pos
    shell_pos := Φ.shell_pos
    exists_clearance := Φ.exists_clearance }⟩
  · rcases hclass p hp with ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨j, rfl⟩
    · obtain ⟨-, -, -, ⟨i, -, hl⟩, -⟩ := Φ.low_crit p h.le hc
      exact ⟨i, hl⟩
    · obtain ⟨-, -, -, ⟨i, -, hl⟩, -⟩ := Φ.high_crit p h.le hc
      exact ⟨i, hl⟩
    · exact ⟨2, hcentre j⟩
  · rcases hindex p i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, j, rfl⟩
    · exact iff_of_true h2 h1
    · exact iff_of_false (hdisj p h2.le).le.not_gt (by omega)
    · exact iff_of_false (hlc j).1.le.not_gt (by omega)
  · have hp' : 0 < Φ.low p := by
      rcases hindex p i hp with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, j, rfl⟩
      exacts [absurd h1 (by omega), hdisj p h2.le, (hlc j).1]
    obtain ⟨j, rfl⟩ : ∃ j, q = D.η j 0 := by
      rcases hindex q 2 hq with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, hj⟩
      exacts [absurd h1 (by omega), absurd h1 (by omega), hj]
    have hlow : ∀ᶠ s in atBot, 0 < Φ.low (Φ.φ s x) :=
      (Φ.isFlowCut_low.contMDiff.continuous.continuousAt.tendsto.comp hbot).eventually
        (eventually_gt_nhds hp')
    have hhigh : ∀ᶠ s in atTop, Φ.high (Φ.φ s x) < 0 :=
      (Φ.isFlowCut_high.contMDiff.continuous.continuousAt.tendsto.comp htop).eventually
        (eventually_lt_nhds (hlc j).2)
    have keyLow : ∀ s, Φ.low (Φ.φ s x) ≤ 0 → False := fun s hs => by
      obtain ⟨r, hr, hrs⟩ := (hlow.and (eventually_lt_atBot s)).exists
      exact hs.not_gt (Φ.isFlowCut_low.pos_of_lt Φ.isFlow hr.le hrs)
    have keyHigh : ∀ s, 0 ≤ Φ.high (Φ.φ s x) → False := fun s hs => by
      obtain ⟨r, hr, hrs⟩ := (hhigh.and (eventually_gt_atTop s)).exists
      exact hr.not_gt (Φ.isFlowCut_high.pos_of_lt Φ.isFlow hs hrs)
    rcases Φ.cases x with h | h | ⟨i', rfl⟩ | ⟨s, hs | hs⟩
    · exact (keyLow 0 (by rw [Φ.isFlow.map_zero]; exact h.le)).elim
    · exact (keyHigh 0 (by rw [Φ.isFlow.map_zero]; exact h.le)).elim
    · refine tendsto_nhds_unique ?_ htop
      simp only [Φ.isFlow.eq_self_of_field_eq_zero Φ.contMDiff_X (hcentre i').field_eq_zero]
      exact tendsto_const_nhds
    · exact (keyLow s hs.le).elim
    · exact (keyHigh s hs.ge).elim
  · rcases hindex p 2 hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, j, rfl⟩
    exacts [absurd h (by omega), absurd h (by omega), ⟨j, rfl⟩]
  · rintro ⟨j, rfl⟩
    exact hcentre j
  · rw [Φ.eq_pure j q hq]
    exact (D.ηinv_spec j).mfderiv_inv_apply ((D.ηinv_spec j).subset (pureBox_subset hq)) _

end Data

end HandleCalculus.Presentation

end
