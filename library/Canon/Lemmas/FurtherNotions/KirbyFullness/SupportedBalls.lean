/-
The disc theorem for finitely many balls, as an isotopy with compact support.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyUnion
import Canon.Lemmas.Manifold.SupportedMovePoints

/-!
# Isotopies that carry balls to balls

In a connected open set `U` of a vector space of dimension at least two, finitely many disjoint
embedded balls are carried to as many others, point by point, by an isotopy of the space with
compact support in `U`, if each ball and its target have the same orientation.

## Main results

* `FurtherNotions.IsBallFamily.exists_isSupportedFamily`: the disc theorem for finitely many balls.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {U : Set E} {f g : ι → E → E}

/-- The maps `f i` embed the whole space disjointly in the set `U`. -/
structure IsEmbeddedFamily (U : Set E) (f : ι → E → E) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (f i)
  bijective_fderiv : ∀ i x, Bijective (fderiv ℝ (f i) x)
  eq_of_eq : ∀ {i j x y}, f i x = f j y → i = j ∧ x = y
  mem : ∀ i x, f i x ∈ U

namespace IsEmbeddedFamily

/-- Isotopies of the space with compact support, one for each map of an embedded family, are carried
by the maps to one isotopy. -/
theorem exists_implant [Finite ι] (hf : IsEmbeddedFamily U f) {Γ : ι → ℝ → E → E}
    (hΓ : ∀ i, IsSupportedFamily univ (Γ i)) :
    ∃ A, IsSupportedFamily U A ∧ ∀ i t v, A t (f i v) = f i (Γ i t v) := by
  choose R hR hRe using fun i => (hΓ i).exists_conj isOpen_univ (hf.contDiff i).contDiffOn
    (fun x _ y _ h => (hf.eq_of_eq h).2) fun x _ => hf.bijective_fderiv i x
  have hdisj : Pairwise (Disjoint on fun i => f i '' univ) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    exact hij (hf.eq_of_eq h).1.symm
  obtain ⟨A, hA, hAe⟩ := exists_supportedFamily_iUnion hdisj hR
  refine ⟨A, hA.mono (iUnion_subset fun i => image_subset_iff.2 fun v _ => hf.mem i v),
    fun i t v => ?_⟩
  rw [hAe i t _ (mem_image_of_mem _ (mem_univ v)), hRe i t v (mem_univ v)]

/-- The homothety with a small ratio agrees on the closed unit ball with the end of an isotopy with
compact support. -/
theorem exists_isSupportedFamily_smul {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : ℝ → E → E, IsSupportedFamily univ S ∧ ∀ v ∈ closedBall (0 : E) 1, S 1 v = δ • v := by
  have hd : ∀ x : E, fderiv ℝ (fun v : E => δ • v) x = δ • ContinuousLinearMap.id ℝ E := fun x =>
    ((hasFDerivAt_id x).const_smul δ).fderiv
  obtain ⟨S, hS, hSe⟩ := exists_supportedFamily_eqOn_ball (ψ := fun v : E => δ • v) isOpen_univ
    (subset_univ _) (contDiff_id.const_smul δ).contDiffOn (smul_right_injective _ hδ.ne').injOn
    (fun x _ => by
      rw [hd]
      exact ⟨smul_right_injective _ hδ.ne', fun y => ⟨δ⁻¹ • y, smul_inv_smul₀ hδ.ne' y⟩⟩)
    (by
      rw [hd]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hδ _)
  exact ⟨S, hS, fun v hv => hSe.self_of_nhdsSet v hv⟩

/-- An embedding `k` with `g ∘ k = M ∘ f`, on the closed unit ball and near it, is the end of an
isotopy there, if `f` and `g` have the same orientation and `M` preserves it. -/
theorem exists_isSupportedFamily_of_comp_eq {f g k M : E → E} {W : Set E} (hW : IsOpen W)
    (hBW : closedBall (0 : E) 1 ⊆ W) (hk : ContDiffOn ℝ ∞ k W) (hk0 : k 0 = 0)
    (hf : ContDiff ℝ ∞ f) (hfi : Injective f) (hfb : ∀ x, Bijective (fderiv ℝ f x))
    (hg : ContDiff ℝ ∞ g) (hM : ContDiff ℝ ∞ M) (hMi : Injective M)
    (hMd : ∀ x, 0 < (fderiv ℝ M x).det) (hdet : 0 < (fderiv ℝ f 0).det * (fderiv ℝ g 0).det)
    (h : ∀ x ∈ W, g (k x) = M (f x)) :
    ∃ Γ : ℝ → E → E, IsSupportedFamily univ Γ ∧ ∀ v ∈ closedBall (0 : E) 1, Γ 1 v = k v := by
  have hcomp : ∀ x ∈ W, (fderiv ℝ g (k x)).comp (fderiv ℝ k x) =
      (fderiv ℝ M (f x)).comp (fderiv ℝ f x) := fun x hx => by
    have h1 : HasFDerivAt (g ∘ k) ((fderiv ℝ g (k x)).comp (fderiv ℝ k x)) x :=
      (hg.differentiable (by simp) _).hasFDerivAt.comp x
        ((hk.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (M ∘ f) ((fderiv ℝ M (f x)).comp (fderiv ℝ f x)) x :=
      (hM.differentiable (by simp) _).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    exact h1.unique (h2.congr_of_eventuallyEq (eventually_of_mem (hW.mem_nhds hx) h))
  have hMb : ∀ x, Bijective (fderiv ℝ M x) := fun x =>
    ((fderiv ℝ M x).toContinuousLinearEquivOfDetNeZero (hMd x).ne').bijective
  obtain ⟨Γ, hΓ, hΓe⟩ := exists_supportedFamily_eqOn_ball hW hBW hk (fun x hx y hy hxy =>
      hfi (hMi (by rw [← h x hx, ← h y hy, hxy])))
    (fun x hx => by
      have hinj : Injective (fderiv ℝ k x) := fun u v huv => by
        refine (hfb x).1 ((hMb (f x)).1 ?_)
        have e := fun w => DFunLike.congr_fun (hcomp x hx) w
        exact (e u).symm.trans ((congrArg (fderiv ℝ g (k x)) huv).trans (e v))
      exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ k x).toLinearMap) hinj⟩)
    (by
      have e := congrArg ContinuousLinearMap.det (hcomp 0 (hBW (mem_closedBall_self zero_le_one)))
      rw [hk0] at e
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp] at e hdet hMd ⊢
      have h3 := mul_pos (hMd (f 0)) hdet
      have h4 : 0 < LinearMap.det (fderiv ℝ g 0).toLinearMap ^ 2 *
          LinearMap.det (fderiv ℝ k 0).toLinearMap := by
        calc (0 : ℝ) < _ := h3
          _ = _ := by rw [← mul_assoc, ← e]; ring
      exact lt_of_not_ge fun hle => h4.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle))
  exact ⟨Γ, hΓ, fun v hv => hΓe.self_of_nhdsSet v hv⟩

/-- The maps of two embedded families of the same orientations agree on the closed unit ball up to
an isotopy with compact support. -/
theorem exists_isSupportedFamily [Finite ι] (hE : 1 < Module.finrank ℝ E) (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : IsEmbeddedFamily U f) (hg : IsEmbeddedFamily U g)
    (hdet : ∀ i, 0 < (fderiv ℝ (f i) 0).det * (fderiv ℝ (g i) 0).det) :
    ∃ Θ, IsSupportedFamily U Θ ∧ ∀ i, ∀ v ∈ closedBall (0 : E) 1, Θ 1 (f i v) = g i v := by
  obtain ⟨M, hM, hMc⟩ := exists_isSupportedFamily_forall_apply_eq hE hU hc
    (x := fun i => f i 0) (y := fun i => g i 0) (fun i j h => (hf.eq_of_eq h).1)
    (fun i j h => (hg.eq_of_eq h).1) (fun i => hf.mem i 0) fun i => hg.mem i 0
  have hinj : ∀ i, Injective (g i) := fun i x y h => (hg.eq_of_eq h).2
  have hinv := fun i => contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
    (hg.contDiff i).contDiffOn (hinj i).injOn fun x _ => hg.bijective_fderiv i x
  have hleft : ∀ i x, invFunOn (g i) univ (g i x) = x := fun i x =>
    hinj i (invFunOn_eq ⟨x, mem_univ x, rfl⟩)
  have hright : ∀ i, ∀ y ∈ g i '' univ, g i (invFunOn (g i) univ y) = y := fun i y hy =>
    invFunOn_eq (by simpa using hy)
  have hMf : ∀ i, Continuous fun v => M 1 (f i v) := fun i =>
    (hM.contDiff 1).continuous.comp (hf.contDiff i).continuous
  obtain ⟨ε, hε, hεW⟩ : ∃ ε > 0, ball (0 : E) ε ⊆ ⋂ i, (fun v => M 1 (f i v)) ⁻¹' (g i '' univ) :=
    Metric.isOpen_iff.1 (isOpen_iInter_of_finite fun i => (hinv i).1.preimage (hMf i)) 0
      (mem_iInter.2 fun i => ⟨0, mem_univ _, (hMc i).symm⟩)
  have hδ : 0 < ε / 2 := half_pos hε
  -- a ball of radius two is carried into the images by the homothety with ratio `ε / 2`
  have hmem : ∀ i, ∀ v ∈ ball (0 : E) 2, M 1 (f i ((ε / 2) • v)) ∈ g i '' univ := fun i v hv =>
    mem_iInter.1 (hεW (by
      rw [mem_ball_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      nlinarith)) i
  obtain ⟨S, hS, hS1⟩ := exists_isSupportedFamily_smul (E := E) hδ
  obtain ⟨A, hA, hAe⟩ := hf.exists_implant fun _ => hS
  have hΓ : ∀ i, ∃ Γ : ℝ → E → E, IsSupportedFamily univ Γ ∧ ∀ v ∈ closedBall (0 : E) 1,
      Γ 1 (invFunOn (g i) univ (M 1 (f i ((ε / 2) • v)))) = v := fun i => by
    have hd : ∀ x, fderiv ℝ (fun v => f i ((ε / 2) • v)) x =
        (ε / 2) • fderiv ℝ (f i) ((ε / 2) • x) := fun x => fderiv_comp_smul _
    obtain ⟨Γ, hΓ, hΓe⟩ := exists_isSupportedFamily_of_comp_eq
      (f := fun v => f i ((ε / 2) • v)) (g := g i) (M := M 1)
      (k := fun v => invFunOn (g i) univ (M 1 (f i ((ε / 2) • v)))) isOpen_ball
      (closedBall_subset_ball one_lt_two)
      ((hinv i).2.comp (((hM.contDiff 1).comp ((hf.contDiff i).comp
        (contDiff_id.const_smul (ε / 2)))).contDiffOn) (hmem i))
      (by simp only [smul_zero, hMc, hleft]) ((hf.contDiff i).comp (contDiff_id.const_smul _))
      (fun x y h => smul_right_injective _ hδ.ne' (hf.eq_of_eq h).2)
      (fun x => by
        rw [hd]
        refine ⟨(smul_right_injective _ hδ.ne').comp (hf.bijective_fderiv i _).1, fun y => ?_⟩
        obtain ⟨z, hz⟩ := (hf.bijective_fderiv i ((ε / 2) • x)).2 ((ε / 2)⁻¹ • y)
        exact ⟨z, (congrArg ((ε / 2) • ·) hz).trans (smul_inv_smul₀ hδ.ne' y)⟩)
      (hg.contDiff i) (hM.contDiff 1) (hM.bijective 1).1 (hM.det_fderiv_pos 1)
      (by
        rw [hd, smul_zero]
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          LinearMap.det_smul, mul_assoc] at hdet ⊢
        exact mul_pos (pow_pos hδ _) (hdet i))
      fun v hv => hright i _ (hmem i v hv)
    obtain ⟨Γ', hΓ', hinv'⟩ := hΓ.exists_inverse
    exact ⟨Γ', hΓ', fun v hv => by rw [← hΓe v hv, (hinv' 1 v).1]⟩
  choose Γ hΓ hΓ1 using hΓ
  obtain ⟨B, hB, hBe⟩ := hg.exists_implant hΓ
  refine ⟨fun t x => B t (M t (A t x)), hB.comp (hM.comp hA), fun i v hv => ?_⟩
  simp only [hAe, hS1 v hv]
  rw [← hright i _ (hmem i v (closedBall_subset_ball one_lt_two hv)), hBe, hΓ1 i v hv]

end IsEmbeddedFamily

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {U : Set E} {f g : ι → E → E}

/-- The maps `f i` embed the closed ball of radius `r` disjointly in the set `U`. -/
structure IsBallFamily (r : ℝ) (U : Set E) (f : ι → E → E) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (f i)
  bijective_fderiv : ∀ i, ∀ x ∈ closedBall (0 : E) r, Bijective (fderiv ℝ (f i) x)
  eq_of_eq : ∀ {i j}, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r, f i x = f j y →
    i = j ∧ x = y
  mem : ∀ i, ∀ x ∈ closedBall (0 : E) r, f i x ∈ U

namespace IsBallFamily

/-- Disjoint embeddings of the closed unit ball agree there with disjoint embeddings of the
space. -/
theorem exists_isEmbeddedFamily [Finite ι] (hU : IsOpen U) (hf : IsBallFamily 1 U f) :
    ∃ F : ι → E → E, IsEmbeddedFamily U F ∧ ∀ i, ∀ v ∈ closedBall (0 : E) 1, F i v = f i v := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hK : IsCompact ((univ : Set ι) ×ˢ closedBall (0 : E) 1) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  have hcont : Continuous fun p : ι × E => f p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun i => (hf.contDiff i).continuous
  obtain ⟨t, ht, hinj⟩ := InjOn.exists_mem_nhdsSet (f := fun p : ι × E => f p.1 p.2)
    (s := univ ×ˢ closedBall (0 : E) 1) (fun p hp q hq h => by
      obtain ⟨h1, h2⟩ := hf.eq_of_eq p.2 hp.2 q.2 hq.2 h
      exact Prod.ext h1 h2) hK (fun p _ => hcont.continuousAt) fun p hp => by
    let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ (f p.1) p.2 : E →ₗ[ℝ] E)
      (hf.bijective_fderiv p.1 p.2 hp.2)).toContinuousLinearEquiv
    have he : HasFDerivAt (f p.1) (e : E →L[ℝ] E) p.2 :=
      ((hf.contDiff p.1).differentiable (by simp) p.2).hasFDerivAt
    have hc : ContDiffAt ℝ ∞ (f p.1) p.2 := (hf.contDiff p.1).contDiffAt
    refine ⟨{p.1} ×ˢ (hc.toOpenPartialHomeomorph (f p.1) he (by simp)).source,
      prod_mem_nhds (mem_nhds_discrete.2 rfl) ((OpenPartialHomeomorph.open_source _).mem_nhds
        (hc.mem_toOpenPartialHomeomorph_source he (by simp))), ?_⟩
    rintro ⟨i, x⟩ ⟨hi, hx⟩ ⟨j, y⟩ ⟨hj, hy⟩ h
    obtain rfl : i = p.1 := hi
    obtain rfl : j = p.1 := hj
    exact Prod.ext rfl ((hc.toOpenPartialHomeomorph (f p.1) he (by simp)).injOn hx hy h)
  have hev : ∀ x ∈ closedBall (0 : E) 1, ∀ᶠ y in 𝓝 x, ∀ i, Bijective (fderiv ℝ (f i) y) ∧
      f i y ∈ U ∧ (i, y) ∈ t := fun x hx => eventually_all.2 fun i => by
    have hdet : (fderiv ℝ (f i) x).det ≠ 0 :=
      (LinearEquiv.ofBijective (fderiv ℝ (f i) x : E →ₗ[ℝ] E)
        (hf.bijective_fderiv i x hx)).isUnit_det'.ne_zero
    have hcd : Continuous fun y => (fderiv ℝ (f i) y).det :=
      ContinuousLinearMap.continuous_det.comp ((hf.contDiff i).continuous_fderiv (by simp))
    filter_upwards [hcd.continuousAt.eventually_ne hdet,
      (hf.contDiff i).continuous.continuousAt.eventually (hU.mem_nhds (hf.mem i x hx)),
      (Continuous.prodMk_right i).continuousAt.eventually
        (mem_nhdsSet_iff_forall.1 ht (i, x) ⟨mem_univ i, hx⟩)] with y h1 h2 h3
    exact ⟨((fderiv ℝ (f i) y).toContinuousLinearEquivOfDetNeZero h1).bijective, h2, h3⟩
  obtain ⟨V, hV, hKV, hVe⟩ := mem_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 hev)
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : E) 1).exists_cthickening_subset_open hV hKV
  rw [cthickening_closedBall hδ.le zero_le_one] at hδV
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hfix, -⟩ :=
    exists_radialSqueeze (E := E) (b := δ + 1) (c := 1) zero_le_one (by linarith)
  have hψV : ∀ w i, Bijective (fderiv ℝ (f i) (ψ w)) ∧ f i (ψ w) ∈ U ∧ (i, ψ w) ∈ t := fun w =>
    hVe (hδV (mem_closedBall_zero_iff.2 (hψb w).le))
  have hψinj : ∀ w, Injective (fderiv ℝ ψ w) := fun w => by
    have hd : HasFDerivAt (σ ∘ ψ) ((fderiv ℝ σ (ψ w)).comp (fderiv ℝ ψ w)) w :=
      ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))).differentiableAt
        (by simp)).hasFDerivAt.comp w (hψ.differentiable (by simp) w).hasFDerivAt
    rw [show σ ∘ ψ = id from funext hσψ] at hd
    exact LeftInverse.injective (g := fderiv ℝ σ (ψ w)) fun u =>
      DFunLike.congr_fun (hd.unique (hasFDerivAt_id w)) u
  refine ⟨fun i w => f i (ψ w), ⟨fun i => (hf.contDiff i).comp hψ, fun i w => ?_,
    fun {i j x y} h => ?_, fun i w => (hψV w i).2.1⟩,
    fun i v hv => congrArg (f i) (hfix v (mem_closedBall_zero_iff.1 hv))⟩
  · rw [show (fun w => f i (ψ w)) = f i ∘ ψ from rfl,
      fderiv_comp w ((hf.contDiff i).differentiable (by simp) _) (hψ.differentiable (by simp) w)]
    exact (hψV w i).1.comp ⟨hψinj w,
      LinearMap.surjective_of_injective (f := (fderiv ℝ ψ w).toLinearMap) (hψinj w)⟩
  · have h' := hinj (hψV x i).2.2 (hψV y j).2.2 h
    exact ⟨congrArg Prod.fst h',
      (hσψ x).symm.trans ((congrArg (fun q => σ q.2) h').trans (hσψ y))⟩

omit [FiniteDimensional ℝ E] in
/-- Balls of radius `r` are balls of radius `1` after a homothety. -/
theorem comp_smul {r : ℝ} (hr : 0 < r) (hf : IsBallFamily r U f) :
    IsBallFamily 1 U fun i v => f i (r • v) := by
  have hmem : ∀ v ∈ closedBall (0 : E) 1, r • v ∈ closedBall (0 : E) r := fun v hv => by
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hv
  refine ⟨fun i => (hf.contDiff i).comp (contDiff_id.const_smul r), fun i x hx => ?_,
    fun {i j} x hx y hy h => ?_, fun i x hx => hf.mem i _ (hmem x hx)⟩
  · rw [fderiv_comp_smul]
    have hb := hf.bijective_fderiv i _ (hmem x hx)
    refine ⟨(smul_right_injective _ hr.ne').comp hb.1, fun y => ?_⟩
    obtain ⟨z, hz⟩ := hb.2 (r⁻¹ • y)
    exact ⟨z, (congrArg (r • ·) hz).trans (smul_inv_smul₀ hr.ne' y)⟩
  · obtain ⟨h1, h2⟩ := hf.eq_of_eq _ (hmem x hx) _ (hmem y hy) h
    exact ⟨h1, smul_right_injective _ hr.ne' h2⟩

/-- **The disc theorem for finitely many balls.**  Disjoint balls in a connected open set are
carried to as many others of the same orientations by an isotopy with compact support in the
set. -/
theorem exists_isSupportedFamily [Finite ι] {r : ℝ} (hr : 0 < r) (hE : 1 < Module.finrank ℝ E)
    (hU : IsOpen U) (hc : IsPreconnected U) (hf : IsBallFamily r U f) (hg : IsBallFamily r U g)
    (hdet : ∀ i, 0 < (fderiv ℝ (f i) 0).det * (fderiv ℝ (g i) 0).det) :
    ∃ Θ, IsSupportedFamily U Θ ∧ ∀ i, ∀ v ∈ closedBall (0 : E) r, Θ 1 (f i v) = g i v := by
  obtain ⟨F, hF, hFf⟩ := (hf.comp_smul hr).exists_isEmbeddedFamily hU
  obtain ⟨G, hG, hGg⟩ := (hg.comp_smul hr).exists_isEmbeddedFamily hU
  have hd : ∀ {F f : E → E}, (∀ v ∈ closedBall (0 : E) 1, F v = f (r • v)) →
      (fderiv ℝ F 0).det = r ^ Module.finrank ℝ E * (fderiv ℝ f 0).det := fun {F f} h => by
    have e : F =ᶠ[𝓝 0] fun v => f (r • v) := eventually_of_mem (closedBall_mem_nhds _ one_pos) h
    rw [e.fderiv_eq, fderiv_comp_smul, smul_zero]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  obtain ⟨Θ, hΘ, h⟩ := hF.exists_isSupportedFamily hE hU hc hG fun i => by
    rw [hd (hFf i), hd (hGg i), mul_mul_mul_comm]
    exact mul_pos (mul_pos (pow_pos hr _) (pow_pos hr _)) (hdet i)
  refine ⟨Θ, hΘ, fun i v hv => ?_⟩
  have hv' : r⁻¹ • v ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    exact (inv_mul_le_one₀ hr).2 hv
  simpa [hFf i _ hv', hGg i _ hv', smul_inv_smul₀ hr.ne'] using h i _ hv'

end IsBallFamily

end Ball

end FurtherNotions

end
