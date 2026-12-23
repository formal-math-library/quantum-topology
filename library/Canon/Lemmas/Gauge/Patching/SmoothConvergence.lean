/-
Convergence of maps with all derivatives near a point, and its stability under composition with
smooth maps.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convergence with all derivatives near a point

A family of maps `f i` tends to `g` with all derivatives near `x` when on some open neighbourhood
of `x` the maps are eventually smooth and every iterated derivative of `f i - g` tends to zero
uniformly.  This convergence is stable under pairing and under composition with a smooth map
defined near `g x`, hence under all algebraic operations.

## Main definitions

* `SmoothConvergence.TendstoNear`: convergence with all derivatives near a point.

## Main results

* `SmoothConvergence.TendstoNear.prodMk`: pairs.
* `SmoothConvergence.TendstoNear.comp`: composition with a smooth map.
* `SmoothConvergence.TendstoNear.congr`: maps that agree near the point.
* `SmoothConvergence.TendstoNear.tendstoUniformlyOn_iteratedFDeriv`: the derivatives converge
  uniformly near the point.
-/

open Filter Set Metric
open scoped Topology ContDiff

namespace SmoothConvergence

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : Set E} {f f' : ι → E → F} {g g' : E → F}

/-- The derivatives up to order `k` of `f i - g` tend to zero uniformly on `V`. -/
def DerivsTendsto (l : Filter ι) (k : ℕ) (f : ι → E → F) (g : E → F) (V : Set E) : Prop :=
  ∀ j ≤ k, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ V, ‖iteratedFDeriv ℝ j (f i - g) x‖ < ε

/-- A bound by fewer derivatives follows from a bound by more. -/
theorem DerivsTendsto.of_le {j k : ℕ} (h : DerivsTendsto l k f g V) (hjk : j ≤ k) :
    DerivsTendsto l j f g V :=
  fun m hm => h m (hm.trans hjk)

/-- Convergence of the derivatives passes to subsets. -/
theorem DerivsTendsto.mono {k : ℕ} (h : DerivsTendsto l k f g V) {W : Set E} (hW : W ⊆ V) :
    DerivsTendsto l k f g W :=
  fun j hj ε hε => (h j hj ε hε).mono fun _ hi x hx => hi x (hW hx)

/-- Convergence of no derivatives is uniform convergence. -/
theorem derivsTendsto_zero_iff :
    DerivsTendsto l 0 f g V ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ V, ‖f i x - g x‖ < ε := by
  simp only [DerivsTendsto, Nat.le_zero, forall_eq, norm_iteratedFDeriv_zero, Pi.sub_apply]

/-- Uniform closeness of the values. -/
theorem DerivsTendsto.eventually_norm_sub_lt {k : ℕ} (h : DerivsTendsto l k f g V) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in l, ∀ x ∈ V, ‖f i x - g x‖ < ε :=
  derivsTendsto_zero_iff.1 (h.of_le k.zero_le) ε hε

/-- Convergence of `k + 1` derivatives is uniform convergence together with convergence of `k`
derivatives of the differential. -/
theorem derivsTendsto_succ_iff (hV : IsOpen V) (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) V)
    (hg : ContDiffOn ℝ ∞ g V) {k : ℕ} :
    DerivsTendsto l (k + 1) f g V ↔ DerivsTendsto l 0 f g V ∧
      DerivsTendsto l k (fun i => fderiv ℝ (f i)) (fderiv ℝ g) V := by
  have key : ∀ᶠ i in l, ∀ x ∈ V, ∀ j, ‖iteratedFDeriv ℝ j (fderiv ℝ (f i) - fderiv ℝ g) x‖ =
      ‖iteratedFDeriv ℝ (j + 1) (f i - g) x‖ := by
    filter_upwards [hf] with i hi x hx j
    rw [← norm_iteratedFDeriv_fderiv]
    refine congrArg (‖·‖) ((Filter.EventuallyEq.iteratedFDeriv ℝ ?_ j).eq_of_nhds)
    filter_upwards [hV.mem_nhds hx] with y hy
    rw [Pi.sub_apply, fderiv_sub (((hi.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)))
      (((hg.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)))]
  constructor
  · refine fun h => ⟨h.of_le (Nat.zero_le _), fun j hj ε hε => ?_⟩
    filter_upwards [h (j + 1) (by omega) ε hε, key] with i hi hk x hx
    rw [hk x hx j]
    exact hi x hx
  · rintro ⟨h0, h1⟩ j hj ε hε
    cases j with
    | zero => exact h0 0 le_rfl ε hε
    | succ j =>
      filter_upwards [h1 j (by omega) ε hε, key] with i hi hk x hx
      rw [← hk x hx j]
      exact hi x hx

/-- Maps that agree on an open set have the same convergence there. -/
theorem DerivsTendsto.congr {k : ℕ} (h : DerivsTendsto l k f g V) (hV : IsOpen V)
    (hf : ∀ᶠ i in l, EqOn (f' i) (f i) V) (hg : EqOn g' g V) : DerivsTendsto l k f' g' V := by
  intro j hj ε hε
  filter_upwards [h j hj ε hε, hf] with i hi hfi x hx
  have : f' i - g' =ᶠ[𝓝 x] f i - g := by
    filter_upwards [hV.mem_nhds hx] with y hy
    rw [Pi.sub_apply, Pi.sub_apply, hfi hy, hg hy]
  rw [(this.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hi x hx

/-- Pairs converge when both entries do. -/
theorem DerivsTendsto.prodMk {k : ℕ} {a : ι → E → G} {b : E → G}
    (h : DerivsTendsto l k f g V) (h' : DerivsTendsto l k a b V) (hV : IsOpen V)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) V) (hg : ContDiffOn ℝ ∞ g V)
    (ha : ∀ᶠ i in l, ContDiffOn ℝ ∞ (a i) V) (hb : ContDiffOn ℝ ∞ b V) :
    DerivsTendsto l k (fun i x => (f i x, a i x)) (fun x => (g x, b x)) V := by
  intro j hj ε hε
  filter_upwards [h j hj ε hε, h' j hj ε hε, hf, ha] with i hi hi' hfi hai x hx
  rw [show (fun y => (f i y, a i y)) - (fun y => (g y, b y)) =
    fun y => ((f i - g) y, (a i - b) y) from rfl]
  rw [iteratedFDeriv_prodMk (n := ∞) (f := f i - g) (g := a i - b) ((hfi.sub hg).contDiffAt (hV.mem_nhds hx))
    ((hai.sub hb).contDiffAt (hV.mem_nhds hx)) (by exact_mod_cast le_top)]
  rw [ContinuousMultilinearMap.opNorm_prod]
  exact max_lt (hi x hx) (hi' x hx)

variable [FiniteDimensional ℝ E]

/-- Composition with a smooth map preserves convergence of the derivatives. -/
theorem DerivsTendsto.comp (k : ℕ) : ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {V U K : Set E} {W : Set F}
    {f : ι → E → F} {g : E → F} {Φ : F → G},
    IsOpen V → IsCompact K → V ⊆ K → IsOpen U → K ⊆ U → ContDiffOn ℝ ∞ g U → IsOpen W →
    ContDiffOn ℝ ∞ Φ W → MapsTo g K W → (∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) V) →
    DerivsTendsto l k f g V →
    (∀ᶠ i in l, ContDiffOn ℝ ∞ (Φ ∘ f i) V) ∧
      DerivsTendsto l k (fun i => Φ ∘ f i) (Φ ∘ g) V := by
  induction k with
  | zero =>
    intro F G _ _ _ _ _ V U K W f g Φ hV hK hVK hU hKU hg hW hΦ hgW hf h
    have : ProperSpace F := FiniteDimensional.proper_real F
    obtain ⟨δ, hδ, hsub⟩ := (hK.image_of_continuousOn
      (hg.continuousOn.mono hKU)).exists_cthickening_subset_open hW (image_subset_iff.2 hgW)
    have hB : IsCompact (cthickening δ (g '' K)) :=
      (hK.image_of_continuousOn (hg.continuousOn.mono hKU)).cthickening
    have hmem : ∀ᶠ i in l, ∀ x ∈ V, f i x ∈ cthickening δ (g '' K) := by
      filter_upwards [h.eventually_norm_sub_lt hδ] with i hi x hx
      exact mem_cthickening_of_dist_le _ (g x) δ _ (mem_image_of_mem g (hVK hx))
        (by rw [dist_eq_norm]; exact (hi x hx).le)
    refine ⟨?_, derivsTendsto_zero_iff.2 fun ε hε => ?_⟩
    · filter_upwards [hmem, hf] with i hi hfi
      exact hΦ.comp hfi fun x hx => hsub (hi x hx)
    · obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
        (hB.uniformContinuousOn_of_continuous (hΦ.continuousOn.mono hsub)) ε hε
      filter_upwards [hmem, h.eventually_norm_sub_lt hη] with i hi hi' x hx
      rw [← dist_eq_norm]
      exact hu _ (hi x hx) _ (self_subset_cthickening _ (mem_image_of_mem g (hVK hx)))
        (by rw [dist_eq_norm]; exact hi' x hx)
  | succ k ih =>
    intro F G _ _ _ _ _ V U K W f g Φ hV hK hVK hU hKU hg hW hΦ hgW hf h
    obtain ⟨hcomp, hk⟩ := ih hV hK hVK hU hKU hg hW hΦ hgW hf (h.of_le k.le_succ)
    have hU' : IsOpen (U ∩ g ⁻¹' W) := hg.continuousOn.isOpen_inter_preimage hU hW
    have hKU' : K ⊆ U ∩ g ⁻¹' W := fun x hx => ⟨hKU hx, hgW hx⟩
    have hgc : ContDiffOn ℝ ∞ (Φ ∘ g) V :=
      hΦ.comp (hg.mono (hVK.trans hKU)) fun x hx => hgW (hVK hx)
    refine ⟨hcomp, (derivsTendsto_succ_iff hV hcomp hgc).2 ⟨hk.of_le k.zero_le, ?_⟩⟩
    obtain ⟨-, hd⟩ := (derivsTendsto_succ_iff hV hf (hg.mono (hVK.trans hKU))).1 h
    have hfd : ∀ᶠ i in l, ContDiffOn ℝ ∞ (fderiv ℝ (f i)) V :=
      hf.mono fun i hi => hi.fderiv_of_isOpen hV (by simp)
    have hgd : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
    let Ψ : F × (E →L[ℝ] F) → (E →L[ℝ] G) := fun p => (fderiv ℝ Φ p.1).comp p.2
    have hΨ : ContDiffOn ℝ ∞ Ψ (W ×ˢ univ) :=
      ((hΦ.fderiv_of_isOpen hW (by simp)).comp contDiffOn_fst fun p hp => hp.1).clm_comp
        contDiffOn_snd
    have hpair := (h.of_le k.le_succ).prodMk hd hV hf (hg.mono (hVK.trans hKU)) hfd
      (hgd.mono (hVK.trans hKU))
    obtain ⟨-, hres⟩ := ih (F := F × (E →L[ℝ] F)) (G := E →L[ℝ] G) hV hK hVK hU' hKU'
      ((hg.prodMk hgd).mono inter_subset_left) (hW.prod isOpen_univ) hΨ
      (fun x hx => ⟨hgW hx, mem_univ _⟩)
      (by filter_upwards [hf, hfd] with i hi hi'; exact hi.prodMk hi') hpair
    refine hres.congr hV ?_ ?_
    · -- eventually the values lie in `W`
      obtain ⟨δ, hδ, hsub⟩ := (hK.image_of_continuousOn
        (hg.continuousOn.mono hKU)).exists_cthickening_subset_open hW (image_subset_iff.2 hgW)
      filter_upwards [hf, h.eventually_norm_sub_lt hδ] with i hi hi' x hx
      have hfx : f i x ∈ W := hsub (mem_cthickening_of_dist_le _ (g x) δ _
        (mem_image_of_mem g (hVK hx)) (by rw [dist_eq_norm]; exact (hi' x hx).le))
      exact fderiv_comp x ((hΦ.contDiffAt (hW.mem_nhds hfx)).differentiableAt (by simp))
        ((hi.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp))
    · intro x hx
      exact fderiv_comp x
        ((hΦ.contDiffAt (hW.mem_nhds (hgW (hVK hx)))).differentiableAt (by simp))
        ((hg.contDiffAt (hU.mem_nhds (hKU (hVK hx)))).differentiableAt (by simp))

/-- The maps `f i` tend to `g` with all derivatives near `x`: on an open neighbourhood of `x`
they are eventually smooth, and all derivatives of the difference tend to zero uniformly. -/
def TendstoNear (l : Filter ι) (f : ι → E → F) (g : E → F) (x : E) : Prop :=
  ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ (∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) V) ∧ ContDiffOn ℝ ∞ g V ∧
    ∀ k, DerivsTendsto l k f g V

variable {x : E}

omit [FiniteDimensional ℝ E] in
/-- A constant family tends to its smooth value. -/
theorem tendstoNear_const (hV : IsOpen V) (hx : x ∈ V) (hg : ContDiffOn ℝ ∞ g V) :
    TendstoNear l (fun _ => g) g x :=
  ⟨V, hV, hx, Eventually.of_forall fun _ => hg, hg, fun k j _ ε hε =>
    Eventually.of_forall fun _ y _ => by
      rw [sub_self, show (0 : E → F) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]
      simpa using hε⟩

omit [FiniteDimensional ℝ E] in
/-- Convergence near a point depends only on the maps near the point. -/
theorem TendstoNear.congr (h : TendstoNear l f g x) {W : Set E} (hW : W ∈ 𝓝 x)
    (hf : ∀ᶠ i in l, EqOn (f' i) (f i) W) (hg : EqOn g' g W) : TendstoNear l f' g' x := by
  obtain ⟨V, hV, hx, hfV, hgV, hd⟩ := h
  obtain ⟨O, hOW, hO, hxO⟩ := _root_.mem_nhds_iff.1 hW
  refine ⟨V ∩ O, hV.inter hO, ⟨hx, hxO⟩, ?_, (hgV.mono inter_subset_left).congr fun y hy =>
    hg (hOW hy.2), fun k => ((hd k).mono inter_subset_left).congr (hV.inter hO)
      (hf.mono fun i hi y hy => hi (hOW hy.2)) fun y hy => hg (hOW hy.2)⟩
  filter_upwards [hfV, hf] with i hi hi'
  exact (hi.mono inter_subset_left).congr fun y hy => hi' (hOW hy.2)

omit [FiniteDimensional ℝ E] in
/-- Pairs converge near a point when both entries do. -/
theorem TendstoNear.prodMk {a : ι → E → G} {b : E → G} (h : TendstoNear l f g x)
    (h' : TendstoNear l a b x) :
    TendstoNear l (fun i y => (f i y, a i y)) (fun y => (g y, b y)) x := by
  obtain ⟨V, hV, hx, hfV, hgV, hd⟩ := h
  obtain ⟨W, hW, hx', haW, hbW, hd'⟩ := h'
  have h1 : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) (V ∩ W) :=
    hfV.mono fun i hi => hi.mono inter_subset_left
  have h2 : ∀ᶠ i in l, ContDiffOn ℝ ∞ (a i) (V ∩ W) :=
    haW.mono fun i hi => hi.mono inter_subset_right
  have h3 := hgV.mono (inter_subset_left : V ∩ W ⊆ V)
  have h4 := hbW.mono (inter_subset_right : V ∩ W ⊆ W)
  have h5 : ∀ᶠ i in l, ContDiffOn ℝ ∞ (fun y => (f i y, a i y)) (V ∩ W) := by
    filter_upwards [h1, h2] with i hi hi'
    exact hi.prodMk hi'
  exact ⟨V ∩ W, hV.inter hW, ⟨hx, hx'⟩, h5,
    h3.prodMk h4, fun k => ((hd k).mono inter_subset_left).prodMk
      ((hd' k).mono inter_subset_right) (hV.inter hW) h1 h3 h2 h4⟩

/-- Composition with a map that is smooth near `g x` preserves convergence near `x`. -/
theorem TendstoNear.comp [FiniteDimensional ℝ F] (h : TendstoNear l f g x) {W : Set F}
    (hW : IsOpen W) {Φ : F → G} (hΦ : ContDiffOn ℝ ∞ Φ W) (hx : g x ∈ W) :
    TendstoNear l (fun i => Φ ∘ f i) (Φ ∘ g) x := by
  obtain ⟨V, hV, hxV, hfV, hgV, hd⟩ := h
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hgV.continuousOn.isOpen_inter_preimage hV hW).mem_nhds ⟨hxV, hx⟩)
  have hBV : ball x r ⊆ V := fun y hy => (hsub (ball_subset_closedBall hy)).1
  have hf' : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) (ball x r) := hfV.mono fun i hi => hi.mono hBV
  have key := fun k => DerivsTendsto.comp (l := l) k isOpen_ball (isCompact_closedBall x r)
    ball_subset_closedBall hV (fun y hy => (hsub hy).1) hgV hW hΦ (fun y hy => (hsub hy).2) hf'
    ((hd k).mono hBV)
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, (key 0).1,
    hΦ.comp (hgV.mono hBV) fun y hy => (hsub (ball_subset_closedBall hy)).2,
    fun k => (key k).2⟩

omit [FiniteDimensional ℝ E] in
/-- The derivatives converge uniformly near the point. -/
theorem TendstoNear.tendstoUniformlyOn_iteratedFDeriv (h : TendstoNear l f g x) :
    ∃ V ∈ 𝓝 x, ∀ k, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i))
      (iteratedFDeriv ℝ k g) l V := by
  obtain ⟨V, hV, hx, hfV, hgV, hd⟩ := h
  refine ⟨V, hV.mem_nhds hx, fun k => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  filter_upwards [hd k k le_rfl ε hε, hfV] with i hi hfi y hy
  rw [dist_eq_norm, ← norm_neg, neg_sub, ← iteratedFDeriv_sub_apply
    ((hfi.contDiffAt (hV.mem_nhds hy)).of_le (by exact_mod_cast le_top))
    ((hgV.contDiffAt (hV.mem_nhds hy)).of_le (by exact_mod_cast le_top))]
  exact hi y hy

omit [FiniteDimensional ℝ E] in
/-- Convergence near a point passes to a reindexed family. -/
theorem TendstoNear.comp_tendsto {ι' : Type*} {l' : Filter ι'} {σ : ι' → ι}
    (h : TendstoNear l f g x) (hσ : Tendsto σ l' l) {f' : ι' → E → F}
    (he : ∀ᶠ k in l', f' k = f (σ k)) : TendstoNear l' f' g x := by
  obtain ⟨V, hV, hxV, hfV, hgV, hd⟩ := h
  refine ⟨V, hV, hxV, ?_, hgV, fun k j hj ε hε => ?_⟩
  · filter_upwards [he, hσ.eventually hfV] with k hk hk'
    rw [hk]; exact hk'
  · filter_upwards [he, hσ.eventually (hd k j hj ε hε)] with m hm hm'
    rw [hm]; exact hm'

end SmoothConvergence
