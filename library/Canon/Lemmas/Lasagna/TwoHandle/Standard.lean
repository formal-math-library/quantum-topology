/-
Fillings that consist of the flat discs outside a shrunk 0-handle.
-/
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.HandleBall
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall

/-!
# Recognising standard fillings

A filling whose balls lie in the open ball `g (r B)` and whose surface outside it consists of the
flat discs of a handle chart is standard: its sphere is crossed along the cable, so inside it the
filling is the image of a diagram.

## Main results

* `Lasagna.HandleChart.apply_polar`: the chart in polar coordinates.
* `Lasagna.HandleChart.exists_isStandard_of_outside`: recognising standard fillings.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Complex

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable (H : HandleChart o g η T)

/-- The chart in polar coordinates of the first factor. -/
theorem apply_polar (i : Fin m) {ρ : ℝ} (θ : ℝ) {z : ℂ} (h1 : 1 ≤ ρ) (h2 : ρ < 2)
    (hz : ‖z‖ < 1) :
    H i ((ρ : ℂ) * exp (θ * I), z) =
      g ((2 - ρ) • (T i (θ, z) : EuclideanSpace ℝ (Fin 4))) := by
  have hn : ‖(ρ : ℂ) * exp (θ * I)‖ = ρ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [H.eq_radial' i _ z (by rw [hn]; exact h1) (by rw [hn]; exact h2) hz, hn,
    arg_real_mul _ (by linarith), arg_exp_mul_I]
  congr 3
  have h : Periodic (fun u => T i (u, z)) (2 * Real.pi) := fun u => T.periodic i u z
  rw [← self_sub_toIocDiv_zsmul]
  exact h.sub_zsmul_eq _

/-- The chart carries the velocity of a curve to that of its image, read through any other
map. -/
theorem push_eq_of_curve {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] {f : M → W} {γ : ℝ → M} {c : ℝ → ℂ × ℂ} {c' : ℂ × ℂ} {s : ℝ} (i : Fin m)
    (hc : HasDerivAt c c' s) {D : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace J (γ s)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) J γ s D)
    (hf : MDifferentiableAt J (𝓡∂ 4) f (γ s)) (hcs : c s ∈ handleDomain)
    (he : (fun u => H i (c u)) =ᶠ[𝓝 s] f ∘ γ) :
    H.push i (c s) c' = tangentMap J (𝓡∂ 4) f ⟨γ s, D (1 : ℝ)⟩ := by
  rw [← hγ.mfderiv]
  have hH := (H.isLocalDiffeomorphAt' i _ hcs).contMDiffAt.mdifferentiableAt (by simp)
  have h1 : tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun u => H i (c u)) ⟨s, (1 : ℝ)⟩ = H.push i (c s) c' := by
    rw [show (fun u => H i (c u)) = H i ∘ c from rfl,
      tangentMap_comp_at (I' := 𝓘(ℝ, ℂ × ℂ)) (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) hH
        hc.differentiableAt.mdifferentiableAt]
    show tangentMap _ _ (H i) (⟨c s, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) c s (1 : ℝ)⟩ :
      TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) = _
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun w => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) ⟨c s, w⟩) (by
      rw [hc.hasFDerivAt.fderiv]; exact one_smul ℝ c')
  rw [← h1]
  refine Eq.trans ?_ (tangentMap_comp_at (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) hf hγ.mdifferentiableAt)
  show (⟨H i (c s), _⟩ : TangentBundle (𝓡∂ 4) W) = ⟨(f ∘ γ) s, _⟩
  rw [he.mfderiv_eq, he.eq_of_nhds]
  rfl

variable [T2Space W]

/-- **Recognising standard fillings.**  A filling with balls in the interior of `g (r B)` which
outside consists of the flat discs through the strands of a cable is standard. -/
theorem exists_isStandard_of_outside (hm : IsHandleMaps o T g η) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {ι : Type} [Finite ι] {Ls : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    (hin : ∀ j, (F.ball j).image ⊆ (fun x => g (r • x)) '' Metric.ball 0 1)
    (hcar : ∀ x ∉ (fun x => g (r • x)) '' Metric.ball 0 1,
      x ∈ F.surface.carrier ↔ x ∈ H.coreCarrier k r)
    (hfr : ∀ q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W,
      q.1.proj ∉ (fun x => g (r • x)) '' Metric.ball 0 1 →
        (q ∈ F.surface.frames ↔ q ∈ H.coreFrames k r))
    (hn : ∀ v : TangentBundle (𝓡∂ 4) W, v.proj ∉ (fun x => g (r • x)) '' Metric.ball 0 1 →
      (v ∈ F.surface.normal ↔ v ∈ H.coreNormal k r)) :
    ∃ D : Diagram Ls (cable T k), H.IsStandard r D F := by
  obtain ⟨b, hb⟩ := exists_ball_smul hm hr.1 hr.2
  have hbf : b.toFun = fun x => g (r • x) := funext hb
  rw [← hbf] at hin hcar hfr hn
  obtain ⟨φ, hg, -, -, -, -⟩ := hm
  have hginj : InjOn g (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun p hp q hq e => by
    have e' := φ.injective ((hg ⟨p, ball_subset_closedBall hp⟩).symm.trans
      (e.trans (hg ⟨q, ball_subset_closedBall hq⟩)))
    exact congrArg Subtype.val (Kirby.Trace.ball_injective (Kirby.attachingMap T) e')
  have hsmall : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ∀ {p : EuclideanSpace ℝ (Fin 4)}, ‖p‖ ≤ 1 →
      ρ • p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun {ρ} h0 h1 {p} hp => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 hp).trans_lt h1
  -- the flat discs stay outside
  have hout : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r →
      H a.1 (w, a.point) ∉ b.toFun '' Metric.ball 0 1 := by
    rintro a w hw ⟨p, hp, hpe⟩
    rw [hb] at hpe
    have hp' := mem_ball_zero_iff.1 hp
    rcases le_or_gt ‖w‖ 1 with h | h
    · exact H.notMem_ball' a.1 w _ h a.norm_point_lt
        ⟨_, hsmall hr.1.le hr.2 hp'.le, hpe⟩
    · rw [H.eq_radial' a.1 w _ h.le (by linarith [hr.1]) a.norm_point_lt] at hpe
      have e := congrArg norm (hginj (hsmall hr.1.le hr.2 hp'.le)
        (hsmall (by linarith [hr.1]) (by linarith) (norm_eq_of_mem_sphere _).le) hpe)
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.1.le,
        Real.norm_of_nonneg (by linarith [hr.1])] at e
      nlinarith [hr.1]
  -- the curves through the strands on the sphere
  have hw : ∀ θ : ℝ, ‖((2 - r : ℝ) : ℂ) * exp (θ * I)‖ = 2 - r := fun θ => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by linarith [hr.2])]
  have hpt : ∀ (i : Fin m) (θ : ℝ) {z : ℂ}, ‖z‖ < 1 →
      H i (((2 - r : ℝ) : ℂ) * exp (θ * I), z) = b.sphereMap (T i (θ, z)) := fun i θ z hz => by
    rw [H.apply_polar i θ (by linarith [hr.2]) (by linarith [hr.1]) hz, sub_sub_cancel]
    exact (hb _).symm
  have hcross : F.surface.Crosses b (cable T k) := by
    refine ⟨Subset.antisymm ?_ ?_, ?_, ?_⟩
    · rintro _ ⟨hx, p, rfl⟩
      obtain ⟨a, w, hw', he⟩ := (hcar _ (b.sphereMap_notMem_image_ball p)).1 hx
      have hp1 : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere p
      rcases le_or_gt ‖w‖ 1 with h | h
      · exact absurd ⟨_, hsmall hr.1.le hr.2 hp1.le, (hb _).symm.trans he⟩
          (H.notMem_ball' a.1 w _ h a.norm_point_lt)
      rw [H.eq_radial' a.1 w _ h.le (by linarith [hr.1]) a.norm_point_lt] at he
      have e := hginj (hsmall hr.1.le hr.2 hp1.le)
        (hsmall (by linarith [hr.1]) (by linarith) (norm_eq_of_mem_sphere _).le)
        ((hb _).symm.trans he)
      have e' := congrArg norm e
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
        Real.norm_of_nonneg hr.1.le, Real.norm_of_nonneg (by linarith [hr.1])] at e'
      rw [← e'] at e
      refine ⟨p, ⟨_, ⟨a, a.direction * arg w, 1, one_pos, rfl⟩, ?_⟩, rfl⟩
      refine Subtype.ext ((smul_right_injective _ hr.1.ne' e).trans ?_).symm
      show _ = ((T a.1 (a.direction * (a.direction * arg w), a.point)) : EuclideanSpace ℝ (Fin 4))
      rcases a.direction_eq with hd | hd <;> simp [hd]
    · rintro _ ⟨_, ⟨v, ⟨a, t, c, -, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(hcar _ (b.sphereMap_notMem_image_ball _)).2 ⟨a,
        ((2 - r : ℝ) : ℂ) * exp ((a.direction * t : ℝ) * I), (hw _).le, ?_⟩, mem_range_self _⟩
      exact (hpt a.1 _ a.norm_point_lt).symm
    · rintro v ⟨a, t, c, hc, rfl⟩
      set p := strandCurve T a t
      set θ : ℝ := a.direction * t
      refine ⟨p, by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num, ?_⟩
      have hb' : MDifferentiableAt (𝓡 4) (𝓡∂ 4) b.toFun (p : EuclideanSpace ℝ (Fin 4)) :=
        b.mdifferentiableAt_toFun (sphere_subset_closedBall p.2)
      have hdom : (((2 - r : ℝ) : ℂ) * exp (θ * I), a.point) ∈ handleDomain :=
        ⟨mem_ball_zero_iff.2 (by rw [hw]; linarith [hr.1]),
          mem_ball_zero_iff.2 a.norm_point_lt⟩
      have h1 : H.push a.1 (((2 - r : ℝ) : ℂ) * exp (θ * I), a.point)
          (-(r : ℂ) * exp (θ * I), 0) =
            ⟨b.toFun p, mfderiv (𝓡 4) (𝓡∂ 4) b.toFun p (p : EuclideanSpace ℝ (Fin 4))⟩ := by
        have hc' : HasDerivAt (fun u : ℝ => (((2 - r * u : ℝ) : ℂ) * exp (θ * I), a.point))
            (-(r : ℂ) * exp (θ * I), 0) 1 := by
          refine ((((hasDerivAt_id (1 : ℝ)).const_mul r).const_sub 2).ofReal_comp.mul_const
            _).prodMk (hasDerivAt_const _ _) |>.congr_deriv ?_
          simp
        have hγ : HasDerivAt (fun u : ℝ => u • (p : EuclideanSpace ℝ (Fin 4)))
            (p : EuclideanSpace ℝ (Fin 4)) 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const (p : EuclideanSpace ℝ (Fin 4))
        have h := H.push_eq_of_curve (J := 𝓡 4) (f := b.toFun) a.1 hc'
          hγ.hasFDerivAt.hasMFDerivAt (by rwa [one_smul])
          (by rwa [mul_one]) (by
            filter_upwards [Ioo_mem_nhds one_pos ((one_lt_inv₀ hr.1).2 hr.2)] with u hu
            have h2 : r * u < 1 := by
              have := mul_lt_mul_of_pos_left hu.2 hr.1
              rwa [mul_inv_cancel₀ hr.1.ne'] at this
            rw [H.apply_polar a.1 θ (by linarith) (by nlinarith [hr.1, hu.1])
              a.norm_point_lt, sub_sub_cancel, comp_apply, hb, smul_smul]
            rfl)
        rw [mul_one, one_smul] at h
        refine h.trans (congrArg (fun w => (⟨b.toFun p, mfderiv (𝓡 4) (𝓡∂ 4) b.toFun p w⟩ :
          TangentBundle (𝓡∂ 4) W)) ?_)
        exact one_smul ℝ (p : EuclideanSpace ℝ (Fin 4))
      have h2 : H.push a.1 (((2 - r : ℝ) : ℂ) * exp (θ * I), a.point)
          (((2 - r : ℝ) : ℂ) * (exp (θ * I) * ((a.direction : ℂ) * I)), 0) =
            tangentMap (𝓡 3) (𝓡∂ 4) b.sphereMap
              ⟨p, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t (1 : ℝ)⟩ := by
        have hc' : HasDerivAt
            (fun u : ℝ => (((2 - r : ℝ) : ℂ) * exp ((a.direction * u : ℝ) * I), a.point))
            (((2 - r : ℝ) : ℂ) * (exp (θ * I) * ((a.direction : ℂ) * I)), 0) t := by
          refine (((((hasDerivAt_id t).const_mul a.direction).ofReal_comp.mul_const I).cexp
            |>.const_mul _).prodMk (hasDerivAt_const _ _)).congr_deriv ?_
          simp [θ]
        exact H.push_eq_of_curve (f := b.sphereMap) a.1 hc'
          ((((cableLink T k).contMDiff' (Fintype.equivFin (Strand k) a)).mdifferentiable
            (by simp) t).congr_of_eventuallyEq
              (.of_eq (by funext u; simp [cableLink]))).hasMFDerivAt
          (b.mdifferentiableAt_sphereMap _) hdom
          (.of_eq (funext fun u => hpt a.1 _ a.norm_point_lt))
      refine (hfr _ (b.sphereMap_notMem_image_ball p)).2
        ⟨a, ((2 - r : ℝ) : ℂ) * exp (θ * I), -(r : ℂ) * exp (θ * I),
          c • (((2 - r : ℝ) : ℂ) * (exp (θ * I) * ((a.direction : ℂ) * I))), (hw θ).le, ?_,
          Prod.ext h1.symm ?_⟩
      · simp only [mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, real_smul,
          exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        have h3 := mul_pos (mul_pos hc hr.1) (by linarith [hr.2] : (0 : ℝ) < 2 - r)
        have h4 := Real.sin_sq_add_cos_sq θ
        rcases a.direction_eq with hd | hd <;> rw [hd] <;> nlinarith
      · refine Eq.trans (congrArg (fun w => (⟨b.sphereMap p, w⟩ : TangentBundle (𝓡∂ 4) W))
          (map_smul (mfderiv (𝓡 3) (𝓡∂ 4) b.sphereMap p) c _)) ?_
        refine Eq.trans (congrArg (fun x : TangentBundle (𝓡∂ 4) W =>
          (⟨x.proj, c • x.snd⟩ : TangentBundle (𝓡∂ 4) W)) h2.symm) ?_
        refine (congrArg (fun w => (⟨_, w⟩ : TangentBundle (𝓡∂ 4) W))
          (map_smul (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H a.1) _) c _).symm).trans ?_
        exact congrArg (H.push a.1 _) (Prod.smul_mk c _ (0 : ℂ) |>.trans (by rw [smul_zero]))
    · rintro _ ⟨_, ⟨a, t, rfl⟩, rfl⟩
      refine (hn _ (b.sphereMap_notMem_image_ball _)).2
        ⟨a, ((2 - r : ℝ) : ℂ) * exp (t * I), (hw t).le, ?_⟩
      suffices key : ∀ q : ℂ, q = a.point + (0 : ℝ) • I →
          tangentMap (𝓡 3) (𝓡∂ 4) b.sphereMap (T.parallelField q I a.1 t) =
            H.push a.1 (((2 - r : ℝ) : ℂ) * exp (t * I), q) (0, I) from key _ (by simp)
      rintro q rfl
      have hdom : (((2 - r : ℝ) : ℂ) * exp (t * I), a.point + (0 : ℝ) • I) ∈ handleDomain :=
        ⟨mem_ball_zero_iff.2 (by rw [hw]; linarith [hr.1]),
          mem_ball_zero_iff.2 (by simpa using a.norm_point_lt)⟩
      have hl : HasDerivAt (fun u : ℝ => a.point + u • I) I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const I).const_add a.point
      have hcv : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
          (fun u : ℝ => (t, a.point + u • I)) (0 : ℝ) _ :=
        (hasMFDerivAt_const t (0 : ℝ)).prodMk hl.hasFDerivAt.hasMFDerivAt
      have hT := ((T.contMDiff a.1).mdifferentiable (by simp) (t, a.point + (0 : ℝ) • I))
      refine ((H.push_eq_of_curve (f := b.sphereMap)
        (γ := fun u : ℝ => T a.1 (t, a.point + u • I)) a.1
        ((hasDerivAt_const (0 : ℝ) (((2 - r : ℝ) : ℂ) * exp (t * I))).prodMk hl)
        (HasMFDerivAt.comp (g := T a.1) (0 : ℝ) hT.hasMFDerivAt hcv)
        (b.mdifferentiableAt_sphereMap _) hdom (by
          filter_upwards [(continuous_const.add (continuous_id.smul continuous_const)
            ).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hdom.2)] with u hu
          exact hpt a.1 t (mem_ball_zero_iff.1 hu))).trans ?_).symm
      refine congrArg (fun w : TangentSpace (𝓡 3) (T a.1 (t, a.point + (0 : ℝ) • I)) =>
        tangentMap (𝓡 3) (𝓡∂ 4) b.sphereMap (⟨_, w⟩ : TangentBundle (𝓡 3) _)) ?_
      exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T a.1) _)
        (Prod.ext rfl (one_smul ℝ I))
  obtain ⟨D, hDb, hDc, hDf, hDn⟩ :=
    F.exists_diagram_of_crosses b _ (fun x hx => by
      rw [OrientedFramedLink.carrier_empty] at hx
      exact hx.elim) hin hcross
  have hBb : b.toFun '' Metric.ball 0 1 ⊆ b.image := image_mono ball_subset_closedBall
  refine ⟨D, hr, fun j p hp => (hDb j p hp).trans (hb _), ?_, ?_, ?_⟩
  · rw [← hbf, hDc]
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ b.toFun '' Metric.ball 0 1
      · exact Or.inr ⟨hx, hBb h⟩
      · exact Or.inl ((hcar x h).1 hx)
    · rintro (⟨a, w, hw', rfl⟩ | h)
      · exact (hcar _ (hout a w hw')).2 ⟨a, w, hw', rfl⟩
      · exact h.1
  · rw [← hbf, hDf]
    ext q
    constructor
    · intro hq
      by_cases h : q.1.proj ∈ b.toFun '' Metric.ball 0 1
      · exact Or.inr ⟨hq, hBb h⟩
      · exact Or.inl ((hfr q h).1 hq)
    · rintro (⟨a, w, u, v, hw', hd, rfl⟩ | h)
      · exact (hfr _ (hout a w hw')).2 ⟨a, w, u, v, hw', hd, rfl⟩
      · exact h.1
  · rw [← hbf, hDn]
    ext v
    constructor
    · intro hv
      by_cases h : v.proj ∈ b.toFun '' Metric.ball 0 1
      · exact Or.inr ⟨hv, hBb h⟩
      · exact Or.inl ((hn v h).1 hv)
    · rintro (⟨a, w, hw', rfl⟩ | h)
      · exact (hn _ (hout a w hw')).2 ⟨a, w, hw', rfl⟩
      · exact h.1

end HandleChart

end Lasagna

end
