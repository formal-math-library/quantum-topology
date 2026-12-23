/-
The crossings with the left walls are slid over the ovals.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SlideWindow
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Circle
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.SlideBox

/-!
# Clearing the left walls by slides

Each crossing of tubes in normal form with the left wall of a row is slid over the oval of the
row; afterwards the strand crosses the right wall.

## Main results

* `HandleCalculus.Calculus.IsWindowed.areStepRelated_slide`: one slide.
* `HandleCalculus.Calculus.IsWindowed.exists_cleared`: all crossings cleared.
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (firstCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d n : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
  {ε θ : ℝ} {D : WindowData k d n} {T : Fin d → ℝ × ℂ → Y.carrier}

/-- The graph from the top at the ends to the bottom over the middle. -/
def turnGraph (x : ℝ) : ℝ := 3 - 6 * smoothTransition ((196 - x ^ 2) / 75)

/-- The graph from the top at the ends which has the detour of a slide over the middle. -/
def detourGraph (x : ℝ) : ℝ := turnGraph x + Cerf.slideGraph x + 3

/-- The turning graph stays in the strip. -/
theorem abs_turnGraph_le (x : ℝ) : |turnGraph x| ≤ 3 := by
  have h1 := smoothTransition.nonneg ((196 - x ^ 2) / 75)
  have h2 := smoothTransition.le_one ((196 - x ^ 2) / 75)
  exact abs_le.2 ⟨by simp only [turnGraph]; linarith, by simp only [turnGraph]; linarith⟩

/-- The turning graph over the middle. -/
theorem turnGraph_of_le {x : ℝ} (hx : |x| ≤ 11) : turnGraph x = -3 := by
  rw [turnGraph, smoothTransition.one_of_one_le]
  · norm_num
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs x, abs_nonneg x]

/-- The turning graph at the ends. -/
theorem turnGraph_of_ge {x : ℝ} (hx : 14 ≤ |x|) : turnGraph x = 3 := by
  rw [turnGraph, smoothTransition.zero_of_nonpos]
  · norm_num
  · rw [div_nonpos_iff]
    exact Or.inr ⟨by nlinarith [sq_abs x], by norm_num⟩

/-- The detour of a slide over the middle. -/
theorem slideGraph_of_lt {x : ℝ} (hx : |x| < 2) : Cerf.slideGraph x = 3 := by
  rw [Cerf.slideGraph, smoothTransition.one_of_one_le]
  · norm_num
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs x, abs_nonneg x]

/-- The graph with the detour stays in the strip. -/
theorem abs_detourGraph_le (x : ℝ) : |detourGraph x| ≤ 3 := by
  rcases lt_or_ge |x| 3 with hx | hx
  · rw [detourGraph, turnGraph_of_le (by linarith), show -3 + Cerf.slideGraph x + 3 =
      Cerf.slideGraph x by ring]
    exact abs_slideGraph_le x
  · rw [detourGraph, slideGraph_of_three_le hx, show turnGraph x + -3 + 3 = turnGraph x by ring]
    exact abs_turnGraph_le x

/-- The point of the chart of a row lies in its left wall or right of it. -/
theorem re_eq_zero_of_mem_leftWall (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hε : ε ∈ Ioc (0 : ℝ) 1) {l l' : Fin k} {p : ℝ × ℂ} (hp : p ∈ boxDomain)
    (hm : boxPoint k A ψ ε l p ∈ leftWall k j l') : p.2.re = 0 ∧ p.2.im < 0 := by
  obtain ⟨him, hre⟩ := (h.mem_leftWall_planePoint_iff (p := (p.1, ovalPoint k ε l p.2))
    (ovalPoint_mem_planeDomain hε l hp.2) l').1 hm
  refine ⟨((im_ovalPoint_eq_iff hε).1 him).2, not_le.1 fun hnn => ?_⟩
  have h1 : 0 ≤ squashReal p.2.im := div_nonneg hnn (Real.sqrt_nonneg _)
  simp only [ovalPoint] at hre
  linarith

/-- A change of the parameter of one tube is an isotopy. -/
theorem areStepRelated_param (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m) {n : ℕ}
    {S : Fin n → ℝ × ℂ → Y.carrier} (hS : Cerf.IsTubes S) (a : Fin n) {P : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hPa : ∀ s, P (s + 2 * π) = P s + 2 * π) (hPd : ∀ s, 0 < deriv P s) :
    Cerf.IsTubes (fun i p => S i (if i = a then P p.1 else p.1, p.2)) ∧
      AreStepRelated (tubeNode k (pairCentre k) j S)
        (tubeNode k (pairCentre k) j fun i p => S i (if i = a then P p.1 else p.1, p.2)) := by
  set R : Fin n → ℝ → ℝ → ℝ := fun i u s =>
    s + (if i = a then smoothTransition u else 0) * (P s - s)
  have hR : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => R i q.1 q.2 := fun i => by
    refine contDiff_snd.add (ContDiff.mul ?_ ((hP.comp contDiff_snd).sub contDiff_snd))
    split
    · exact smoothTransition.contDiff.comp contDiff_fst
    · exact contDiff_const
  have hmono : ∀ i u, ∀ s, 0 < deriv (R i u) s := fun i u s => by
    set c : ℝ := if i = a then smoothTransition u else 0 with hc
    have hc1 : c ∈ Icc (0 : ℝ) 1 := by
      rw [hc]
      split
      · exact ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
      · norm_num
    have hd : HasDerivAt (R i u) (1 + c * (deriv P s - 1)) s :=
      (hasDerivAt_id s).add
        (((hP.differentiable (by simp) s).hasDerivAt.sub (hasDerivAt_id s)).const_mul c)
    rw [hd.deriv]
    rcases eq_or_lt_of_le hc1.2 with e | e
    · simpa [e] using hPd s
    · nlinarith [mul_nonneg hc1.1 (hPd s).le]
  have hT : ∀ u, Cerf.IsTubes fun i => S i ∘ fun p : ℝ × ℂ => (R i u p.1, p.2) := fun u => by
    have hΨ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => (R i u p.1, p.2) := fun i =>
      ((hR i).comp (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd
    refine Cerf.isTubes_comp (S := univ) hS.contMDiff hS.periodic
      (fun i s w _ => hS.mfderiv_bijective i (s, w))
      (fun i l s t w _ w' _ => hS.injective i l s t w w') hΨ (fun i t w => ?_)
      (fun i p q e => ?_) (fun i p => ?_) fun _ _ => mem_univ _
    · simp [R, hPa]
      ring
    · simp only [Prod.mk.injEq] at e
      exact Prod.ext ((strictMono_of_deriv_pos (hmono i u)).injective e.1) e.2
    · have hd : HasFDerivAt (fun p : ℝ × ℂ => (R i u p.1, p.2))
          ((deriv (R i u) p.1 • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
        ((differentiableAt_of_deriv_ne_zero (hmono i u p.1).ne').hasDerivAt.comp_hasFDerivAt
          (f := Prod.fst) p hasFDerivAt_fst).prodMk hasFDerivAt_snd
      rw [hd.fderiv]
      refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v =>
        ⟨(v.1 / deriv (R i u) p.1, v.2), ?_⟩⟩
      · simpa [Prod.ext_iff, (hmono i u p.1).ne'] using hv
      · exact Prod.ext (mul_div_cancel₀ _ (hmono i u p.1).ne') rfl
  have e1 : ∀ i (p : ℝ × ℂ), R i 1 p.1 = if i = a then P p.1 else p.1 := fun i p => by
    simp only [R, smoothTransition.one]
    split <;> ring
  have h1 : (fun i => S i ∘ fun p : ℝ × ℂ => (R i 1 p.1, p.2)) =
      fun i p => S i (if i = a then P p.1 else p.1, p.2) := by
    funext i p
    simp only [comp_apply, e1]
  have hreg : ∀ {S' : Fin n → ℝ × ℂ → Y.carrier}, Cerf.IsTubes S' →
      (tubeNode k (pairCentre k) j S').IsRegular := fun hS' =>
    ⟨(isRegular_cut h.cutData).contMDiff_cut, (isRegular_cut h.cutData).mfderiv_ne_zero,
      h.isLevelCopy.isTubeSystem hS'⟩
  have hend := h1 ▸ hT 1
  refine ⟨hend, Relation.EqvGen.rel _ _ ⟨hreg hS, hreg hend, Or.inl ⟨rfl, rfl, Equiv.refl _,
    fun u i => j ∘ (S i ∘ fun p : ℝ × ℂ => (R i u p.1, p.2)), fun i => ?_,
    fun u => h.isLevelCopy.isTubeSystem (hT u), ?_, fun i => ?_⟩⟩⟩
  · exact h.isLevelCopy.1.comp ((hS.contMDiff i).comp (((hR i).contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)))
  · funext i p
    simp [R, tubeNode, smoothTransition.zero]
  · funext p
    exact congrArg j (congrArg (fun r => S i (r, p.2)) (e1 i p))

/-- The parameter of the slide of a crossing. -/
theorem WindowData.exists_slideParam (D : WindowData k d n) (c : Fin n) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ s, P (s + 2 * π) = P s + 2 * π) ∧ (∀ s, 0 < deriv P s) ∧
      (∀ (z : ℤ) (x : ℝ), |x| ≤ 16 →
        P (x / 16 + z * (2 * π)) = D.mid c + D.scale c * squashReal x + z * (2 * π)) ∧
      ∀ (z : ℤ) (x : ℝ) (s : ℝ), |x| ≤ 16 →
        P s = D.mid c + D.scale c * squashReal x + z * (2 * π) → s = x / 16 + z * (2 * π) := by
  obtain ⟨P, hP, hPa, hPd, hPeq⟩ := exists_windowParam (D.scale_mem c) (D.mid c)
  have hPz : ∀ (z : ℤ) (x : ℝ), |x| ≤ 16 →
      P (x / 16 + z * (2 * π)) = D.mid c + D.scale c * squashReal x + z * (2 * π) :=
    fun z x hx => by
    have hper : Periodic (fun t => P t - t) (2 * π) := fun t => by
      simp only [hPa]
      ring
    have h1 : P (x / 16 + z * (2 * π)) - (x / 16 + z * (2 * π)) = P (x / 16) - x / 16 :=
      hper.int_mul z (x / 16)
    rw [hPeq (x / 16) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith),
      show 16 * (x / 16) = x by ring] at h1
    linarith
  exact ⟨P, hP, hPa, hPd, hPz, fun z x s hx e =>
    (strictMono_of_deriv_pos hPd).injective (e.trans (hPz z x hx).symm)⟩

namespace IsWindowed

variable (hW : IsWindowed k A j ψ ε θ D T) (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include hW

omit hW in
/-- Tubes patched with equal maps in the windows of a component are equal there. -/
theorem patch_congr {i : Fin d} {G G' : Fin n → ℝ × ℂ → Y.carrier}
    (he : ∀ c, D.comp c = i → G c = G' c) :
    D.windows.patch T G i = D.windows.patch T G' i := by
  funext p
  simp only [Windows.patch]
  split_ifs with hq
  · rw [he _ hq.choose_spec.1]
  · rfl

/-- The straight position is that of the tubes. -/
theorem patch_line : D.windows.patch T (D.piece A ψ ε D.line) = T := by
  funext i p
  obtain ⟨s, w⟩ := p
  rcases D.windows.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | hs
  · rw [D.windows.patch_eq c z (ht.trans (D.windows.inner_lt c)),
      Cerf.apply_add_int (hW.isTubes.periodic _)]
    exact (hW.eq_window c t w (ht.trans (D.windows.inner_lt c))).symm
  · exact D.windows.patch_eq_of_isOutside
      (fun c t w h1 h2 => hW.piece_eq_tube D.isGraphs_line c t w h1 h2) hW.isTubes.periodic hs w

include h

omit hW h in
/-- The strand of a crossing in the chart of its slide, in the parameter of the slide. -/
theorem patch_param_eq {F : Fin n → ℝ → ℝ} (hF : IsGraphs D F) (c : Fin n) {P : ℝ → ℝ} {x : ℝ}
    (hP : P (x / 16) = D.mid c + D.scale c * squashReal x) {w : ℂ} (hx : |x| < 8) (hw : ‖w‖ ≤ 1) :
    D.windows.patch T (D.piece A ψ ε F) (D.comp c) (P (x / 16), w) =
      boxPoint k A ψ ε (D.row c) (D.slideBox ε c (⟨x, F c x + w.re / 8⟩, w.im / 8)) := by
  have hs := (D.scale_mem c).1
  have ht : |D.scale c * squashReal x| < D.windows.outer c := by
    rw [abs_mul, abs_of_pos hs, abs_squashReal]
    exact mul_lt_mul_of_pos_left (strictMono_squashReal (by linarith)) hs
  have h0 : P (x / 16) =
      D.windows.mid c + D.scale c * squashReal x + ((0 : ℤ) : ℝ) * (2 * π) := by
    rw [Int.cast_zero, zero_mul, add_zero]
    exact hP
  rw [h0, show D.comp c = D.windows.comp c from rfl, D.windows.patch_eq c 0 ht,
    WindowData.piece_eq_boxPoint, mul_div_cancel_left₀ _ hs.ne', unsquashReal_squashReal,
    Cerf.squeeze_of_norm_le hw]
  have hwr : |w.re / 8| < 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [(Complex.abs_re_le_norm w).trans hw]
  have hn := hF.le_norm c x hwr
  rw [norm_smul, Real.norm_eq_abs,
    show |D.sign c| = 1 by rcases D.sign_eq c with e | e <;> simp [e], one_mul] at hn
  rw [D.slideBox_of_ge ε c (v := ⟨x, F c x + w.re / 8⟩) (by linarith) (w.im / 8)]

/-- The chart of a slide is one of the level. -/
theorem isChart_slideBox (c : Fin n) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞
        (fun p => j (boxPoint k A ψ ε (D.row c) (D.slideBox ε c p))) Cerf.slideDomain ∧
      InjOn (fun p => j (boxPoint k A ψ ε (D.row c) (D.slideBox ε c p))) Cerf.slideDomain ∧
      ∀ p ∈ Cerf.slideDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4)
        (fun p => j (boxPoint k A ψ ε (D.row c) (D.slideBox ε c p))) p) := by
  have hfst : ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p => (D.slideBox ε c p).1 :=
    (D.contDiff_slideBox ε c).fst.contMDiff
  have hsnd : ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞ fun p => (D.slideBox ε c p).2 :=
    (D.contDiff_slideBox ε c).snd.contMDiff
  have hG : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (D.slideBox ε c) :=
    hfst.prodMk hsnd
  have hmem : ∀ p ∈ Cerf.slideDomain, D.slideBox ε c p ∈ boxDomain := fun p hp =>
    (D.slideBox_mem ε c hp).1
  refine ⟨h.isLevelCopy.1.comp_contMDiffOn
    ((h.contMDiffOn_boxPoint hW.eps_mem (D.row c)).comp hG.contMDiffOn hmem), ?_, fun p hp => ?_⟩
  · intro p hp q hq e
    exact (D.injective_slideBox hW.eps_mem.1.ne' c).1 (h.boxPoint_injective hW.eps_mem
      (hmem p hp) (hmem q hq) ((hW.abs_slideBox_le c hp.2.2.2.le).trans hW.theta_le)
      ((hW.abs_slideBox_le c hq.2.2.2.le).trans hW.theta_le)
      (h.isLevelCopy.2.1.injective e)).2
  · have hb1 := ((h.contMDiffOn_boxPoint hW.eps_mem (D.row c)).contMDiffAt
      (isOpen_boxDomain.mem_nhds (hmem p hp))).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hG1 := hG.mdifferentiable (by simp) p
    rw [show (fun p => j (boxPoint k A ψ ε (D.row c) (D.slideBox ε c p))) =
        j ∘ (boxPoint k A ψ ε (D.row c) ∘ D.slideBox ε c) from rfl,
      mfderiv_comp p (h.isLevelCopy.1.mdifferentiable (by simp) _) (hb1.comp p hG1),
      mfderiv_comp p hb1 hG1]
    refine (h.isLevelCopy.2.2.2.1 _).comp
      ((h.bijective_mfderiv_boxPoint hW.eps_mem (D.row c) (hmem p hp)).1.comp ?_)
    have h1 := (D.injective_slideBox hW.eps_mem.1.ne' c).2 p
    rw [← mfderiv_eq_fderiv] at h1
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h1

/-- The chart of a slide meets no tube but those of the slide. -/
theorem apply_ne_slideBox {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (c : Fin n) {l : Fin (d + k)}
    (hla : l ≠ Fin.castAdd k (D.comp c)) (hlb : l ≠ Fin.natAdd d (D.row c)) {p : ℂ × ℝ}
    (hp : p ∈ Cerf.slideDomain) (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Fin.append (D.windows.patch T (D.piece A ψ ε f)) (ovalTube k A ψ ε) l (s, w) ≠
      boxPoint k A ψ ε (D.row c) (D.slideBox ε c p) := fun e => by
  induction l using Fin.addCases with
  | left i =>
    rw [Fin.append_left] at e
    obtain ⟨x, z, hi, -⟩ := hW.eq_of_mem_slideBox h hf c hp hw e
    exact hla (congrArg _ hi.symm)
  | right i =>
    rw [Fin.append_right, ovalTube_eq_boxPoint] at e
    obtain ⟨hl, -⟩ := h.boxPoint_injective hW.eps_mem (hW.oval_mem (s, w)).1
      (D.slideBox_mem ε c hp).1 ((hW.oval_mem (s, w)).2.trans hW.theta_le)
      ((hW.abs_slideBox_le c hp.2.2.2.le).trans hW.theta_le) e
    exact hlb (congrArg _ hl)

omit h in
/-- Away from the middle of the window a slide changes nothing. -/
theorem patch_param_eq_of_far {f g : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (hg : IsGraphs D g)
    (c : Fin n) (hoth : ∀ c', c' ≠ c → g c' = f c') (hfar : ∀ x, 4 ≤ |x| → g c x = f c x)
    {P : ℝ → ℝ} (hPx : ∀ (z : ℤ) (x : ℝ) (s : ℝ), |x| ≤ 16 →
      P s = D.mid c + D.scale c * squashReal x + z * (2 * π) → s = x / 16 + z * (2 * π))
    {s : ℝ} (hs : ∀ z : ℤ, 4 / 16 ≤ |s - z * (2 * π)|) (w : ℂ) :
    D.windows.patch T (D.piece A ψ ε g) (D.comp c) (P s, w) =
      D.windows.patch T (D.piece A ψ ε f) (D.comp c) (P s, w) := by
  rcases D.windows.exists_or_isOutside (D.comp c) (P s) with ⟨c', t, z, hc', ht, hPs⟩ | ho
  · rw [hPs, ← hc', D.windows.patch_eq c' z (ht.trans (D.windows.inner_lt c')),
      D.windows.patch_eq c' z (ht.trans (D.windows.inner_lt c'))]
    by_cases hcc : c' = c
    · subst hcc
      obtain ⟨hv, hx⟩ := lt_fifteen c' ht
      have ht' : t = D.scale c' * squashReal (unsquashReal (t / D.scale c')) := by
        rw [squashReal_unsquashReal hv, mul_div_cancel₀ _ (D.scale_mem c').1.ne']
      have hs' := hPx z _ s (by linarith) (by rw [← ht']; exact hPs)
      have h4 := hs z
      rw [hs', add_sub_cancel_right, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h4
      rw [WindowData.piece_eq_boxPoint, WindowData.piece_eq_boxPoint, hfar _ (by linarith)]
    · simp [WindowData.piece, hoth c' hcc]
  · rw [D.windows.patch_eq_of_isOutside (fun c t w h1 h2 => hW.piece_eq_tube hf c t w h1 h2)
        hW.isTubes.periodic ho,
      D.windows.patch_eq_of_isOutside (fun c t w h1 h2 => hW.piece_eq_tube hg c t w h1 h2)
        hW.isTubes.periodic ho]

/-- **One slide.** -/
theorem areStepRelated_slide {f g : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (hg : IsGraphs D g)
    (c : Fin n) (hoth : ∀ c', c' ≠ c → g c' = f c') (hfar : ∀ x, 4 ≤ |x| → g c x = f c x)
    (hfc : ∀ x, |x| < 8 → f c x = -3) (hgc : ∀ x, |x| < 8 → g c x = Cerf.slideGraph x) :
    AreStepRelated
      (tubeNode k (pairCentre k) j
        (Fin.append (D.windows.patch T (D.piece A ψ ε f)) (ovalTube k A ψ ε)))
      (tubeNode k (pairCentre k) j
        (Fin.append (D.windows.patch T (D.piece A ψ ε g)) (ovalTube k A ψ ε))) := by
  obtain ⟨P, hP, hPa, hPd, hPz, hPx⟩ := D.exists_slideParam c
  set a : Fin (d + k) := Fin.castAdd k (D.comp c) with ha
  obtain ⟨hTf, hrf⟩ := areStepRelated_param h (hW.isTubes_state h hf) a hP hPa hPd
  obtain ⟨hTg, hrg⟩ := areStepRelated_param h (hW.isTubes_state h hg) a hP hPa hPd
  refine Relation.EqvGen.trans _ _ _ hrf (Relation.EqvGen.trans _ _ _ ?_
    (Relation.EqvGen.symm _ _ hrg))
  have hreg : ∀ {S : Fin (d + k) → ℝ × ℂ → Y.carrier}, Cerf.IsTubes S →
      (tubeNode k (pairCentre k) j S).IsRegular := fun hS =>
    ⟨(isRegular_cut h.cutData).contMDiff_cut, (isRegular_cut h.cutData).mfderiv_ne_zero,
      h.isLevelCopy.isTubeSystem hS⟩
  have hba : (Fin.natAdd d (D.row c) : Fin (d + k)) ≠ a := fun e => by
    have h1 := congrArg Fin.val e
    simp only [ha, Fin.val_natAdd, Fin.val_castAdd] at h1
    omega
  obtain ⟨hΦ, hinj, hder⟩ := hW.isChart_slideBox h c
  let S : (Fin n → ℝ → ℝ) → Fin (d + k) → ℝ × ℂ → Y.carrier := fun F =>
    Fin.append (D.windows.patch T (D.piece A ψ ε F)) (ovalTube k A ψ ε)
  refine Relation.EqvGen.rel _ _ ⟨hreg hTf, hreg hTg, Or.inr ⟨tubeNode_low_eq .., tubeNode_level_eq ..,
    Equiv.refl (Fin (d + k)), a,
    Fin.natAdd d (D.row c), fun p => j (boxPoint k A ψ ε (D.row c) (D.slideBox ε c p)),
    hba.symm, hΦ, hinj, hder, fun p _ => h.isLevelCopy.2.2.1 ▸ mem_range_self _,
    fun (l : Fin (d + k)) hla hlb => ?_, fun (l : Fin (d + k)) hla => ?_, fun s w hw => ?_,
    fun s w hw hs => ?_,
    fun x w hx hw => ?_, fun s w hw hs => ?_⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨⟨s, w⟩, ⟨-, hw⟩, e⟩
    have e' := h.isLevelCopy.2.1.injective e
    have e'' : Fin.append (D.windows.patch T (D.piece A ψ ε f)) (ovalTube k A ψ ε) l
        (if l = a then P s else s, w) =
          boxPoint k A ψ ε (D.row c) (D.slideBox ε c p) := e'
    rw [if_neg (show ¬l = a from hla)] at e''
    exact hW.apply_ne_slideBox h hf c hla hlb hp s (mem_closedBall_zero_iff.1 hw) e''
  · show j ∘ _ = j ∘ _
    funext p
    refine congrArg j ?_
    show S g l (if l = a then P p.1 else p.1, p.2) = S f l (if l = a then P p.1 else p.1, p.2)
    induction l using Fin.addCases with
    | left i =>
      simp only [S, Fin.append_left]
      rw [patch_congr (G' := D.piece A ψ ε f) fun c' hc' => ?_]
      have hne : c' ≠ c := fun e => hla (by rw [ha, ← e, hc'])
      funext q
      simp [WindowData.piece, hoth c' hne]
    | right i => simp only [S, Fin.append_right]
  · show j (S f _ (if Fin.natAdd d (D.row c) = a then P s else s, w)) = _
    simp only [S]
    rw [if_neg hba, Fin.append_right, ovalTube_eq_boxPoint, Cerf.squeeze_of_norm_le hw]
    have hn : ‖(Cerf.planarTube s w).1‖ ≤ 5 / 4 := by
      have h1 := norm_planarTube_squeeze_mem (s, w)
      rw [Cerf.squeeze_of_norm_le hw] at h1
      exact h1.2.le
    show _ = j (boxPoint k A ψ ε (D.row c)
      (D.slideBox ε c ((Cerf.planarTube s w).1, (Cerf.planarTube s w).2)))
    rw [D.slideBox_of_le ε c hn]
  · obtain ⟨p, hp, e⟩ := hs
    have e' : _ = S f a (if a = a then P s else s, w) := h.isLevelCopy.2.1.injective e
    simp only [S, if_true] at e'
    rw [ha, Fin.append_left] at e'
    obtain ⟨x, z, -, hx, hs⟩ := hW.eq_of_mem_slideBox h hf c hp hw e'.symm
    exact ⟨x, z, hx, hPx z x s (by linarith) hs⟩
  · have hP0 : P (x / 16) = D.mid c + D.scale c * squashReal x := by
      simpa using hPz 0 x (by linarith)
    refine ⟨?_, ?_⟩
    · show j (S f a (if a = a then P (x / 16) else x / 16, w)) = _
      simp only [S, if_true]
      rw [ha, Fin.append_left, patch_param_eq hf c hP0 hx hw, hfc x hx]
    · show j (S g a (if a = a then P (x / 16) else x / 16, w)) = _
      simp only [S, if_true]
      rw [ha, Fin.append_left, patch_param_eq hg c hP0 hx hw, hgc x hx]
  · show j (S g a (if a = a then P s else s, w)) = j (S f a (if a = a then P s else s, w))
    simp only [S, if_true]
    rw [ha, Fin.append_left, Fin.append_left,
      hW.patch_param_eq_of_far hf hg c hoth hfar hPx hs w]

/-- **The left walls are cleared**: tubes in normal form become, with the ovals beside them, by
isotopies and slides, tubes off the left walls and in the image of the exterior of the circles. -/
theorem exists_cleared : IsOvalSystem k A ψ (ovalTube k A ψ ε) ∧
    Cerf.IsTubes (Fin.append T (ovalTube k A ψ ε)) ∧
    ∃ T' : Fin d → ℝ × ℂ → Y.carrier, Cerf.IsTubes (Fin.append T' (ovalTube k A ψ ε)) ∧
      AreStepRelated (tubeNode k (pairCentre k) j (Fin.append T (ovalTube k A ψ ε)))
        (tubeNode k (pairCentre k) j (Fin.append T' (ovalTube k A ψ ε))) ∧
      ∀ i s, (∀ l, T' i (s, 0) ∉ leftWall k j l) ∧
        T' i (s, 0) ∈ ψ '' (roundFramedLink h.circles).toLink.sphereImageᶜ := by
  classical
  have hlineTubes := hW.isTubes_state h D.isGraphs_line
  rw [hW.patch_line] at hlineTubes
  set goal : Fin n → ℝ → ℝ := fun c => if D.sign c = 1 then Cerf.slideGraph else turnGraph
  set G : Finset (Fin n) → Fin n → ℝ → ℝ := fun S c => if c ∈ S then goal c else D.line c
  have hslide : ContDiff ℝ ∞ Cerf.slideGraph := contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)))
  have hturn : ContDiff ℝ ∞ turnGraph := contDiff_const.sub (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)))
  have hG : ∀ S, IsGraphs D (G S) := fun S => by
    refine ⟨fun c => ?_, fun c x hx => ?_, fun c x => ?_, fun c x hx => ?_⟩ <;>
      by_cases hc : c ∈ S <;> simp only [G, hc, if_true, if_false]
    · simp only [goal]
      split <;> assumption
    · exact D.isGraphs_line.contDiff c
    · rcases D.sign_eq c with e | e <;>
        simp [goal, WindowData.line, e, slideGraph_of_three_le (show 3 ≤ |x| by linarith),
          turnGraph_of_ge (show 14 ≤ |x| by linarith), show (-1 : ℝ) ≠ 1 by norm_num]
    · simp only [goal]
      split
      exacts [abs_slideGraph_le x, abs_turnGraph_le x]
    · exact D.isGraphs_line.abs_le c x
    · simp only [goal]
      split
      · simp [slideGraph_of_lt hx]
      · simp [turnGraph_of_le (show |x| ≤ 11 by linarith)]
    · exact D.isGraphs_line.abs_eq c x hx
  have hstep : ∀ c S, c ∉ S → AreStepRelated
      (tubeNode k (pairCentre k) j
        (Fin.append (D.windows.patch T (D.piece A ψ ε (G S))) (ovalTube k A ψ ε)))
      (tubeNode k (pairCentre k) j
        (Fin.append (D.windows.patch T (D.piece A ψ ε (G (insert c S)))) (ovalTube k A ψ ε))) := by
    intro c S hc
    have hnew : G (insert c S) c = goal c := by simp [G]
    have hold : G S c = D.line c := by simp [G, hc]
    have hoth : ∀ c', c' ≠ c → G (insert c S) c' = G S c' := fun c' hc' => by simp [G, hc']
    rcases D.sign_eq c with e | e
    · refine hW.areStepRelated_slide h (hG S) (hG _) c hoth (fun x hx => ?_) (fun x _ => ?_)
        fun x _ => ?_
      · simp [hnew, hold, goal, e, WindowData.line, slideGraph_of_three_le (show 3 ≤ |x| by linarith)]
      · simp [hold, e, WindowData.line]
      · simp [hnew, goal, e]
    · have hne : ¬D.sign c = 1 := by rw [e]; norm_num
      set M : Fin n → ℝ → ℝ := Function.update (G S) c detourGraph
      have hM : IsGraphs D M := by
        refine ⟨fun c' => ?_, fun c' x hx => ?_, fun c' x => ?_, fun c' x hx => ?_⟩ <;>
          rcases eq_or_ne c' c with rfl | hc' <;> simp only [M, Function.update_self,
            Function.update_of_ne, ne_eq, *, not_false_eq_true]
        · exact (hturn.add hslide).add contDiff_const
        · exact (hG S).contDiff c'
        · simp [detourGraph, WindowData.line, e, turnGraph_of_ge (show 14 ≤ |x| by linarith),
            slideGraph_of_three_le (show 3 ≤ |x| by linarith)]
        · exact (hG S).eq_line c' x hx
        · exact abs_detourGraph_le x
        · exact (hG S).abs_le c' x
        · simp [detourGraph, slideGraph_of_lt hx, turnGraph_of_le (show |x| ≤ 11 by linarith)]
        · exact (hG S).abs_eq c' x hx
      refine Relation.EqvGen.trans _ _ _ (hW.areStepRelated_state h (hG S) hM fun c' x hx => ?_)
        (Relation.EqvGen.symm _ _ (hW.areStepRelated_slide h (hG _) hM c (fun c' hc' => ?_)
          (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_))
      · rcases eq_or_ne c' c with rfl | hc'
        · simp [M, hold, e, WindowData.line, detourGraph, slideGraph_of_lt hx,
            turnGraph_of_le (show |x| ≤ 11 by linarith)]
        · simp [M, hc']
      · simp [M, hc', hoth c' hc']
      · simp [M, hnew, goal, hne, detourGraph, slideGraph_of_three_le (show 3 ≤ |x| by linarith)]
      · simp [hnew, goal, hne, turnGraph_of_le (show |x| ≤ 11 by linarith)]
      · simp [M, detourGraph, turnGraph_of_le (show |x| ≤ 11 by linarith)]
  have hall : ∀ S, AreStepRelated (tubeNode k (pairCentre k) j (Fin.append T (ovalTube k A ψ ε)))
      (tubeNode k (pairCentre k) j
        (Fin.append (D.windows.patch T (D.piece A ψ ε (G S))) (ovalTube k A ψ ε))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [show G ∅ = D.line by funext c; simp [G], hW.patch_line]
      exact Relation.EqvGen.refl _
    | insert c S hc ih => exact Relation.EqvGen.trans _ _ _ ih (hstep c S hc)
  refine ⟨⟨ε, hW.eps_mem, fun l s w q hw hq => ?_⟩, hlineTubes,
    D.windows.patch T (D.piece A ψ ε (G Finset.univ)), hW.isTubes_state h (hG _),
    hall Finset.univ, fun i s => ?_⟩
  · rw [ovalTube, Cerf.squeeze_of_norm_le hw]
    refine congrArg ψ (eq_planePoint ?_ hq).symm
    have h2 := norm_planarTube_squeeze_mem (s, w)
    rw [Cerf.squeeze_of_norm_le hw] at h2
    exact (norm_two_smul_lt (ovalPoint_mem_planeDomain hW.eps_mem l
      (show 1 / 2 < ‖_‖ by linarith [h2.1]))).le
  rcases D.windows.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | hs
  · rw [D.windows.patch_eq c z (ht.trans (D.windows.inner_lt c)), WindowData.piece_eq_boxPoint]
    set x := unsquashReal (t / D.scale c)
    obtain ⟨hm, -⟩ := hW.piece_mem (hG Finset.univ) c x 0
    refine ⟨fun l hl => ?_, mem_image_of_mem ψ
      (h.planePoint_notMem (ovalPoint_mem_planeDomain hW.eps_mem (D.row c) hm.2))⟩
    obtain ⟨hre, him⟩ := re_eq_zero_of_mem_leftWall h hW.eps_mem hm hl
    have hx : x = 0 := by
      rcases D.sign_eq c with e | e <;> simpa [e] using hre
    rw [hx] at him
    rcases D.sign_eq c with e | e <;>
      simp [G, goal, e, show (-1 : ℝ) ≠ 1 by norm_num,
        slideGraph_of_lt (show |(0 : ℝ)| < 2 by simp),
        turnGraph_of_le (show |(0 : ℝ)| ≤ 11 by simp), Cerf.squeeze_of_norm_le] at him <;>
      linarith
  · rw [D.windows.patch_eq_of_isOutside (fun c t w h1 h2 => hW.piece_eq_tube (hG _) c t w h1 h2)
      hW.isTubes.periodic hs]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨c, z, hc, hlt⟩ := hW.notMem_leftWall i s l hl
      exact not_lt.2 (hs c z hc) hlt
    · obtain ⟨p, hp, e⟩ := h.exists_planePoint_eq (hW.firstCoord_ne_zero i s)
      exact ⟨_, h.planePoint_notMem hp, e⟩

end IsWindowed

end HandleCalculus.Calculus

end
