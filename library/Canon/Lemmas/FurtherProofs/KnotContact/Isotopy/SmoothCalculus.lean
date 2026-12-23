/-
Calculus for maps that converge with all derivatives.
-/
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Lift
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothLimits
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Calculus of smooth limits

Compositions, pairs and derivatives of maps that converge with all derivatives do so, too.  So do
the inverses of diffeomorphisms that converge to the identity, and their cotangent lifts.

## Main definitions

* `KnotContact.IsSmoothLimit A f f₀`: smooth maps that converge with all derivatives.

## Main results

* `KnotContact.IsSmoothLimit.comp`: compositions.
* `KnotContact.tendstoSmoothlyOn_symm`, `KnotContact.tendstoSmoothlyOn_cotangentLift`: inverses and
  cotangent lifts of diffeomorphisms.
* `KnotContact.tendstoSmoothlyOn_pullBack`: structures that they pull back.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness (TendstoSmoothlyOn punctured)

section Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {A : Set E} {B : Set F}
  {f : ℕ → E → F} {f₀ : E → F}

/-- The maps `f n` and `f₀` are smooth on the open set `A`, and all derivatives converge there. -/
structure IsSmoothLimit (A : Set E) (f : ℕ → E → F) (f₀ : E → F) : Prop where
  isOpen : IsOpen A
  contDiffOn : ∀ n, ContDiffOn ℝ ∞ (f n) A
  contDiffOn_lim : ContDiffOn ℝ ∞ f₀ A
  tendsto : TendstoSmoothlyOn univ A f f₀

/-- Smooth convergence on an open set, read at points that converge. -/
theorem tendstoSmoothlyOn_iff (hA : IsOpen A) (hf₀ : ContDiffOn ℝ ∞ f₀ A) :
    TendstoSmoothlyOn univ A f f₀ ↔ ∀ x ∈ A, ∀ k : ℕ,
      Tendsto (fun y : ℕ × E => iteratedFDerivWithin ℝ k (f y.1) A y.2) (atTop ×ˢ 𝓝[A] x)
        (𝓝 (iteratedFDerivWithin ℝ k f₀ A x)) := by
  have h1 (k : ℕ) (g : E → F) (x : E) (hx : x ∈ A) :
      iteratedFDerivWithin ℝ k g univ x = iteratedFDerivWithin ℝ k g A x := by
    rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen k hA hx]
  have h2 (k : ℕ) : ContinuousOn (iteratedFDerivWithin ℝ k f₀ A) A :=
    hf₀.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hA.uniqueDiffOn
  simp only [TendstoSmoothlyOn, inter_univ]
  constructor
  · intro h x hx k
    exact Compactness.tendsto_prod_nhdsWithin
      (((h k).congr fun n x hx => h1 k (f n) x hx).congr_right (h1 k f₀)) (h2 k) hx
  · intro h k
    refine TendstoLocallyUniformlyOn.congr_right (TendstoLocallyUniformlyOn.congr ?_
      fun n x hx => (h1 k (f n) x hx).symm) fun x hx => (h1 k f₀ x hx).symm
    exact tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx =>
      (((h2 k x hx).tendsto.comp tendsto_snd).prodMk_nhds (h x hx k)).mono_right
        (nhds_le_uniformity _)

namespace IsSmoothLimit

/-- One smooth map. -/
theorem const (hA : IsOpen A) (hf₀ : ContDiffOn ℝ ∞ f₀ A) : IsSmoothLimit A (fun _ => f₀) f₀ :=
  ⟨hA, fun _ => hf₀, hf₀, Compactness.tendstoSmoothlyOn_const _ _ _⟩

/-- A smaller open set. -/
theorem mono (h : IsSmoothLimit A f f₀) {A' : Set E} (hA' : IsOpen A') (hAA' : A' ⊆ A) :
    IsSmoothLimit A' f f₀ :=
  ⟨hA', fun n => (h.contDiffOn n).mono hAA', h.contDiffOn_lim.mono hAA', h.tendsto.mono hAA'⟩

/-- Compositions. -/
theorem comp {g : ℕ → F → G} {g₀ : F → G} (hg : IsSmoothLimit B g g₀) (hf : IsSmoothLimit A f f₀)
    (hm : ∀ n, MapsTo (f n) A B) (hm₀ : MapsTo f₀ A B) :
    IsSmoothLimit A (fun n x => g n (f n x)) fun x => g₀ (f₀ x) :=
  ⟨hf.isOpen, fun n => (hg.contDiffOn n).comp (hf.contDiffOn n) (hm n),
    hg.contDiffOn_lim.comp hf.contDiffOn_lim hm₀,
    (tendstoSmoothlyOn_iff hf.isOpen (hg.contDiffOn_lim.comp hf.contDiffOn_lim hm₀)).2 fun x hx =>
      FloerAnalysis.tendsto_iteratedFDerivWithin_comp hf.isOpen.uniqueDiffOn hg.isOpen.uniqueDiffOn
        hf.contDiffOn hf.contDiffOn_lim hg.contDiffOn hg.contDiffOn_lim hm hm₀ hx
          ((tendstoSmoothlyOn_iff hf.isOpen hf.contDiffOn_lim).1 hf.tendsto x hx)
            ((tendstoSmoothlyOn_iff hg.isOpen hg.contDiffOn_lim).1 hg.tendsto _ (hm₀ hx))⟩

/-- Compositions with one smooth map. -/
theorem comp_left {g : F → G} (hg : ContDiff ℝ ∞ g) (hf : IsSmoothLimit A f f₀) :
    IsSmoothLimit A (fun n x => g (f n x)) fun x => g (f₀ x) :=
  (const isOpen_univ hg.contDiffOn).comp hf (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)

/-- Pairs. -/
theorem prodMk {g : ℕ → E → G} {g₀ : E → G} (hf : IsSmoothLimit A f f₀)
    (hg : IsSmoothLimit A g g₀) :
    IsSmoothLimit A (fun n x => (f n x, g n x)) fun x => (f₀ x, g₀ x) :=
  ⟨hf.isOpen, fun n => (hf.contDiffOn n).prodMk (hg.contDiffOn n),
    hf.contDiffOn_lim.prodMk hg.contDiffOn_lim,
    (tendstoSmoothlyOn_iff hf.isOpen (hf.contDiffOn_lim.prodMk hg.contDiffOn_lim)).2 fun x hx k =>
      FloerAnalysis.tendsto_iteratedFDerivWithin_prodMk hf.isOpen.uniqueDiffOn hf.contDiffOn
        hf.contDiffOn_lim hg.contDiffOn hg.contDiffOn_lim hx
          ((tendstoSmoothlyOn_iff hf.isOpen hf.contDiffOn_lim).1 hf.tendsto x hx k)
            ((tendstoSmoothlyOn_iff hf.isOpen hg.contDiffOn_lim).1 hg.tendsto x hx k)⟩

/-- Derivatives. -/
theorem fderiv (h : IsSmoothLimit A f f₀) :
    IsSmoothLimit A (fun n => fderiv ℝ (f n)) (fderiv ℝ f₀) :=
  ⟨h.isOpen, fun n => (h.contDiffOn n).fderiv_of_isOpen h.isOpen (by simp),
    h.contDiffOn_lim.fderiv_of_isOpen h.isOpen (by simp), fun k => by
  have h1 (g : E → F) (x : E) : continuousMultilinearCurryRightEquiv' ℝ k E F
      (iteratedFDerivWithin ℝ (k + 1) g univ x) =
        iteratedFDerivWithin ℝ k (_root_.fderiv ℝ g) univ x := by
    rw [iteratedFDerivWithin_succ_eq_comp_right uniqueDiffOn_univ (mem_univ x), Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
    simp only [fderivWithin_univ]
  exact (((continuousMultilinearCurryRightEquiv' ℝ k E F).isometry.uniformContinuous
    |>.comp_tendstoLocallyUniformlyOn (h.tendsto (k + 1))).congr fun n x _ =>
      h1 (f n) x).congr_right fun x _ => h1 f₀ x⟩

/-- Compositions of linear maps. -/
theorem clm_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {L : ℕ → E → G →L[ℝ] H}
    {L₀ : E → G →L[ℝ] H} {M : ℕ → E → F →L[ℝ] G} {M₀ : E → F →L[ℝ] G} (hL : IsSmoothLimit A L L₀)
    (hM : IsSmoothLimit A M M₀) :
    IsSmoothLimit A (fun n x => (L n x).comp (M n x)) fun x => (L₀ x).comp (M₀ x) :=
  (hL.prodMk hM).comp_left (contDiff_fst.clm_comp contDiff_snd)

/-- Values of linear maps. -/
theorem clm_apply {L : ℕ → E → F →L[ℝ] G} {L₀ : E → F →L[ℝ] G} (hL : IsSmoothLimit A L L₀)
    (hf : IsSmoothLimit A f f₀) : IsSmoothLimit A (fun n x => L n x (f n x)) fun x => L₀ x (f₀ x) :=
  (hL.prodMk hf).comp_left (contDiff_fst.clm_apply contDiff_snd)

/-- Inverses of linear maps. -/
theorem inverse [CompleteSpace F] {L : ℕ → E → F →L[ℝ] G} {L₀ : E → F →L[ℝ] G}
    (hL : IsSmoothLimit A L L₀) (hi : ∀ n, ∀ x ∈ A, (L n x).IsInvertible)
    (hi₀ : ∀ x ∈ A, (L₀ x).IsInvertible) :
    IsSmoothLimit A (fun n x => (L n x).inverse) fun x => (L₀ x).inverse := by
  refine (const (A := range fun e : F ≃L[ℝ] G => (e : F →L[ℝ] G)) ContinuousLinearEquiv.isOpen
    ?_).comp hL hi hi₀
  rintro _ ⟨e, rfl⟩
  exact (contDiffAt_map_inverse e).contDiffWithinAt

end IsSmoothLimit

/-- Compositions of smoothly convergent maps converge smoothly. -/
theorem tendstoSmoothlyOn_comp {g : ℕ → F → G} {g₀ : F → G}
    (hA : IsOpen A) (hB : IsOpen B) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) A) (hf₀ : ContDiffOn ℝ ∞ f₀ A)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) B) (hg₀ : ContDiffOn ℝ ∞ g₀ B) (hm : ∀ n, MapsTo (f n) A B)
    (hm₀ : MapsTo f₀ A B) (h : TendstoSmoothlyOn univ A f f₀) (h' : TendstoSmoothlyOn univ B g g₀) :
    TendstoSmoothlyOn univ A (fun n => g n ∘ f n) (g₀ ∘ f₀) :=
  (IsSmoothLimit.comp ⟨hB, hg, hg₀, h'⟩ ⟨hA, hf, hf₀, h⟩ hm hm₀).tendsto

end Calculus

variable {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}

/-- Points that a diffeomorphism near the identity carries to near points are near them. -/
theorem tendsto_diffeomorph_symm (h : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id)
    (y₀ : Space) : Tendsto (fun y : ℕ × Space => (φ y.1).symm y.2) (atTop ×ˢ 𝓝 y₀) (𝓝 y₀) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := h.tendstoLocallyUniformlyOn
  rw [inter_univ, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at h1
  have h2 := Metric.tendstoUniformlyOn_iff.1 (h1 _ (subset_univ _) (isCompact_closedBall y₀ ε)) _
    (half_pos hε)
  filter_upwards [h2.prod_mk (ball_mem_nhds y₀ (half_pos hε))] with p ⟨hp, hp'⟩
  have h3 : IsPreconnected ((φ p.1).symm '' ball y₀ (ε / 2)) :=
    (convex_ball _ _).isPreconnected.image _ (φ p.1).symm.continuous.continuousOn
  refine h3.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
    (disjoint_compl_right.mono_left ball_subset_closedBall) ?_ ⟨y₀, ?_, mem_ball_self hε⟩
      (mem_image_of_mem _ hp')
  · rintro _ ⟨y, hy, rfl⟩
    by_contra h4
    rw [mem_union, not_or, mem_compl_iff, not_not, mem_ball, not_lt] at h4
    have h5 := hp _ h4.2
    rw [id, (φ p.1).apply_symm_apply] at h5
    linarith [h4.1, mem_ball.1 hy, dist_triangle ((φ p.1).symm y) y y₀]
  · have h4 := hp y₀ (mem_closedBall_self hε.le)
    exact ⟨_, mem_ball'.2 h4, (φ p.1).symm_apply_apply y₀⟩

/-- Diffeomorphisms that converge with all derivatives. -/
theorem isSmoothLimit_diffeomorph (h : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id) :
    IsSmoothLimit univ (fun n => ⇑(φ n)) id :=
  ⟨isOpen_univ, fun n => (contDiff_diffeomorph (φ n)).contDiffOn, contDiff_id.contDiffOn, h⟩

/-- The inverses of diffeomorphisms that converge to the identity do so, too. -/
theorem tendstoSmoothlyOn_symm (h : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id) :
    TendstoSmoothlyOn univ univ (fun n => ⇑(φ n).symm) id := by
  have hψ (n : ℕ) := contDiff_diffeomorph (φ n).symm
  have hid : fderiv ℝ (id : Space → Space) = fun _ => .id ℝ Space := funext fun _ => fderiv_id
  -- the derivatives of the inverses, less the identity
  let B (n : ℕ) (x : Space) : Space →L[ℝ] Space := (fderiv ℝ (φ n) x).inverse - .id ℝ Space
  have hB : IsSmoothLimit univ B fun _ => 0 := by
    have h1 := (isSmoothLimit_diffeomorph h).fderiv
    rw [hid] at h1
    have h2 := (h1.inverse (fun n x _ => isInvertible_fderiv (φ n) x)
      fun x _ => ⟨.refl ℝ Space, rfl⟩).comp_left (g := fun L => L - .id ℝ Space) (by fun_prop)
    simpa using h2
  have hd (n : ℕ) : fderiv ℝ (φ n).symm = (B n ∘ (φ n).symm) + fun _ => .id ℝ Space :=
    funext fun y => by
      have h1 := fderiv_symm_comp_fderiv (φ n) ((φ n).symm y)
      rw [(φ n).apply_symm_apply] at h1
      have h2 := ContinuousLinearMap.inverse_eq (fderiv_symm_comp_fderiv (φ n).symm y) h1
      rw [Pi.add_apply, Function.comp_apply, sub_add_cancel]
      exact h2.symm
  rw [tendstoSmoothlyOn_iff isOpen_univ contDiff_id.contDiffOn]
  simp only [iteratedFDerivWithin_univ, nhdsWithin_univ, mem_univ, true_implies]
  intro x k
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  have hx := tendsto_diffeomorph_symm h x
  rcases k with - | k
  · simp only [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ Space Space).symm.continuous.tendsto _).comp hx
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  refine ((continuousMultilinearCurryRightEquiv' ℝ k Space Space).symm.continuous.tendsto _).comp ?_
  have h1 : Tendsto (fun y : ℕ × Space => iteratedFDeriv ℝ k (B y.1 ∘ (φ y.1).symm) y.2)
      (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    let M : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i (id : Space → Space) x‖
    let C (y : ℕ × Space) : ℝ :=
      ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i (B y.1) ((φ y.1).symm y.2)‖
    have hC : Tendsto C (atTop ×ˢ 𝓝 x) (𝓝 0) := by
      have h2 := tendsto_finsetSum (Finset.range (k + 1)) fun i _ =>
        (((tendstoSmoothlyOn_iff isOpen_univ hB.contDiffOn_lim).1 hB.tendsto x (mem_univ x) i).comp
          (tendsto_fst.prodMk (by rwa [nhdsWithin_univ]))).norm
      simpa [iteratedFDerivWithin_univ] using h2
    have hM : ∀ᶠ y in atTop ×ˢ 𝓝 x, ∀ i ∈ Finset.range (k + 1), 1 ≤ i →
        ‖iteratedFDeriv ℝ i (φ y.1).symm y.2‖ ≤ M ^ i := by
      refine (Filter.eventually_all_finset _).2 fun i hi => ?_
      have h2 : ‖iteratedFDeriv ℝ i (id : Space → Space) x‖ < M := (lt_one_add _).trans_le
        (add_le_add_right (Finset.single_le_sum (f := fun i =>
          ‖iteratedFDeriv ℝ i (id : Space → Space) x‖) (fun _ _ => norm_nonneg _) hi) 1)
      filter_upwards [(ih i (Finset.mem_range.1 hi)).norm.eventually_le_const h2] with y hy hi1
      exact hy.trans (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by omega))
    refine squeeze_zero_norm' (a := fun y => k.factorial * C y * M ^ k) ?_ ?_
    · filter_upwards [hM] with y hy
      exact norm_iteratedFDeriv_comp_le (contDiffOn_univ.1 (hB.contDiffOn _)) (hψ _)
        (by exact_mod_cast le_top) _ (fun i hi => Finset.single_le_sum (f := fun i =>
          ‖iteratedFDeriv ℝ i (B y.1) ((φ y.1).symm y.2)‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_range_succ_iff.2 hi)) fun i hi hik =>
              hy i (Finset.mem_range_succ_iff.2 hik) hi
    · simpa using (hC.const_mul (k.factorial : ℝ)).mul_const (M ^ k)
  have h2 : Continuous (iteratedFDeriv ℝ k fun _ : Space => ContinuousLinearMap.id ℝ Space) :=
    (contDiff_const (n := ∞)).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have h3 := h1.add ((h2.tendsto x).comp (tendsto_snd (f := atTop (α := ℕ))))
  rw [zero_add] at h3
  rw [hid]
  refine h3.congr fun y => (((congrArg (iteratedFDeriv ℝ k · y.2) (hd y.1)).trans
    (iteratedFDeriv_add_apply ?_ contDiffAt_const)).symm)
  exact ((contDiffOn_univ.1 (hB.contDiffOn _)).comp (hψ _)).contDiffAt.of_le
    (by exact_mod_cast le_top)

/-- Their cotangent lifts converge to the identity. -/
theorem tendstoSmoothlyOn_cotangentLift (h : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id) :
    TendstoSmoothlyOn univ univ (fun n => cotangentLift (φ n)) id := by
  have h1 := isSmoothLimit_diffeomorph h
  have h2 : IsSmoothLimit univ (fun _ : ℕ => (Prod.fst : Phase → Space)) Prod.fst :=
    .const isOpen_univ contDiff_fst.contDiffOn
  have h3 := ((h1.fderiv.comp h2 (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)).comp_left
    adjointMap.contDiff).inverse (fun n x _ => isInvertible_adjoint_fderiv (φ n) x.1)
      fun x _ => isInvertible_adjoint_fderiv (.refl _ _ _) x.1
  have h4 := (h1.comp h2 (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)).prodMk
    (h3.clm_apply (.const isOpen_univ contDiff_snd.contDiffOn))
  exact cotangentLift_id ▸ h4.tendsto

/-- Their cotangent lifts off the zero section. -/
theorem isSmoothLimit_cotangentLift (h : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id) :
    IsSmoothLimit punctured (fun n => cotangentLift (φ n))
      (cotangentLift (Diffeomorph.refl 𝓘(ℝ, Space) Space ∞)) := by
  change IsSmoothLimit _ _ (cotangentLift id)
  rw [cotangentLift_id]
  exact ⟨Compactness.isOpen_punctured, fun n => (contDiff_cotangentLift (φ n)).contDiffOn,
    contDiff_id.contDiffOn, (tendstoSmoothlyOn_cotangentLift h).mono (subset_univ _)⟩

/-- Structures pulled back by diffeomorphisms whose lifts converge. -/
theorem IsSmoothLimit.pullBack {φ₀ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
    (h : IsSmoothLimit punctured (fun n => cotangentLift (φ n)) (cotangentLift φ₀))
    {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
    (hJ : IsSmoothLimit punctured J J₀) :
    IsSmoothLimit punctured (fun n => pullBack (cotangentLift (φ n)) (J n))
      (pullBack (cotangentLift φ₀) J₀) :=
  (h.fderiv.inverse (fun n x _ => isInvertible_fderiv_cotangentLift (φ n) x)
    fun x _ => isInvertible_fderiv_cotangentLift φ₀ x).clm_comp
      ((hJ.comp h (fun n _ => cotangentLift_snd_ne_zero (φ n))
        fun _ => cotangentLift_snd_ne_zero φ₀).clm_comp h.fderiv)

/-- Structures pulled back by diffeomorphisms that converge to the identity have the same limit. -/
theorem tendstoSmoothlyOn_pullBack (h : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id)
    {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
    (hJ : ∀ n, ContDiffOn ℝ ∞ (J n) punctured) (hJ₀ : ContDiffOn ℝ ∞ J₀ punctured)
    (hlim : TendstoSmoothlyOn univ punctured J J₀) :
    TendstoSmoothlyOn univ punctured (fun n => pullBack (cotangentLift (φ n)) (J n)) J₀ := by
  have h1 := ((isSmoothLimit_cotangentLift h).pullBack
    ⟨Compactness.isOpen_punctured, hJ, hJ₀, hlim⟩).tendsto
  change TendstoSmoothlyOn _ _ _ (pullBack (cotangentLift id) J₀) at h1
  rwa [cotangentLift_id, pullBack_id] at h1

end KnotContact

end
