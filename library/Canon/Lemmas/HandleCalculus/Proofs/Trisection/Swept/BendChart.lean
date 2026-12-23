/-
Charts for a bend at a point of the frontier of the side of a sweep.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Charts for a bend

At a point of the boundary of the model at which a function vanishes and is regular along the
boundary, four-space has coordinates made of the function, two linear forms and the height.
Shrunk by a small factor and composed with the coordinates in which the model without critical
points is linear, they give a chart over a whole slab in which the function is that small multiple
of the model and the height that multiple of the depth; its top is a chart of the boundary.

## Main definitions

* `HandleCalculus.Trisect.bendSlab`: the slab.

## Main results

* `HandleCalculus.Trisect.exists_bendChart`: the charts.
-/

noncomputable section

open Set Filter Function Metric Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open PieceSplitting Canon.BirthModel

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The slab over the ball of radius `130`, of the depths between `-1` and `3`. -/
def bendSlab : Set (Space × ℝ) := ball 0 130 ×ˢ Ioo (-1) 3

/-- The slab is open. -/
theorem isOpen_bendSlab : IsOpen bendSlab := isOpen_ball.prod isOpen_Ioo

/-- Two independent forms on four-space are completed to coordinates. -/
theorem exists_bijective_prod {a b : E4 →L[ℝ] ℝ} {v : E4} (hv : b v = 0) (hav : a v ≠ 0)
    {w : E4} (hw : b w ≠ 0) :
    ∃ L : E4 →L[ℝ] ℝ × ℝ, Injective fun u => (a u, b u, L u) := by
  set A : E4 →L[ℝ] ℝ × ℝ := a.prod b
  set v' : E4 := (a v)⁻¹ • v
  set w' : E4 := (b w)⁻¹ • w - ((b w)⁻¹ * a w) • v'
  set R : ℝ × ℝ →L[ℝ] E4 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v' + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w'
  have hAR : RightInverse R A := fun y => by
    simp [A, R, v', w', hv, hav, hw]
  set e := ContinuousLinearEquiv.equivOfRightInverse A R hAR
  have hker : Module.finrank ℝ A.ker = 2 := by
    have h := e.toLinearEquiv.finrank_eq
    simp [Module.finrank_prod] at h
    omega
  have he : Module.finrank ℝ A.ker = Module.finrank ℝ (ℝ × ℝ) := by simp [hker]
  refine ⟨(LinearMap.toContinuousLinearMap (LinearEquiv.ofFinrankEq _ _ he).toLinearMap).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) A.ker).comp e.toContinuousLinearMap),
    fun x y h => e.injective ?_⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext (Prod.ext h1 h2) ?_
  exact (LinearEquiv.ofFinrankEq _ _ he).injective h3

/-- The shrunk straightening of the slab and of its top. -/
theorem exists_bendScale {ε : ℝ} (hε : ε ≠ 0) :
    ∃ (σ : Space × ℝ ≃ₜ Space × ℝ) (σ₃ : Space ≃ₜ Space),
      (∀ r, σ r = (σ₃ r.1, ε * r.2)) ∧ (∀ x, σ₃ x = ε • flatCoord 1 (-1) x) ∧
      ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ.symm ∧ ContDiff ℝ ∞ σ₃ ∧ ContDiff ℝ ∞ σ₃.symm := by
  obtain ⟨F, hF⟩ : ∃ F : Space ≃ₜ Space, F = flatCoord 1 (-1) := ⟨_, rfl⟩
  have hc : ContDiff ℝ ∞ F := hF ▸ contDiff_flatCoord 1 (-1)
  have hc' : ContDiff ℝ ∞ F.symm := hF ▸ contDiff_flatCoord_symm 1 (-1)
  exact ⟨(F.trans (Homeomorph.smulOfNeZero ε hε)).prodCongr (Homeomorph.mulLeft₀ ε hε),
    F.trans (Homeomorph.smulOfNeZero ε hε), fun _ => rfl, fun _ => hF ▸ rfl,
    ((hc.comp contDiff_fst).const_smul ε).prodMk (contDiff_const.mul contDiff_snd),
    (hc'.comp (contDiff_fst.const_smul ε⁻¹)).prodMk (contDiff_const.mul contDiff_snd),
    hc.const_smul ε, hc'.comp (contDiff_id.const_smul ε⁻¹)⟩

variable {k : ℕ}

/-- Coordinates of four-space at a regular zero on the boundary: the function, two linear forms
and the negative height. -/
theorem exists_bendCoords {h : E4 → ℝ} (hh : ContDiff ℝ ∞ h) {p : (boundary k).carrier}
    (hp : h (incl p) = 0)
    (hreg : ∃ v, fderiv ℝ (Model.height k) (incl p) v = 0 ∧ fderiv ℝ h (incl p) v ≠ 0) :
    ∃ G : E4 → Space × ℝ, ContDiff ℝ ∞ G ∧ G (incl p) = 0 ∧
      Bijective (fderiv ℝ G (incl p)) ∧
      ∀ q, (G q).1 0 = h q ∧ (G q).2 = -Model.height k q := by
  obtain ⟨v, hv0, hv⟩ := hreg
  have hH := Model.contDiff_height k
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (Model.height k) (incl p) w ≠ 0 := by
    by_contra! hc
    exact Model.fderiv_height_ne_zero (height_incl p) (ContinuousLinearMap.ext hc)
  obtain ⟨L, hL⟩ := exists_bijective_prod hv0 hv hw
  -- the coordinates
  set G : E4 → Space × ℝ := fun q =>
    (!₂[h q, (L (q - incl p)).1, (L (q - incl p)).2], -Model.height k q)
  have hG : ContDiff ℝ ∞ G := by
    refine (contDiff_piLp' 2 fun i => ?_).prodMk hH.neg
    fin_cases i
    exacts [hh, contDiff_fst.comp (L.contDiff.comp (contDiff_id.sub contDiff_const)),
      contDiff_snd.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))]
  have hG0 : G (incl p) = 0 := by
    refine Prod.ext ?_ (by simp [G, height_incl])
    ext i
    fin_cases i <;> simp [G, hp]
  have hdG : Bijective (fderiv ℝ G (incl p)) := by
    have hd := (hG.differentiable (by simp) (incl p)).hasFDerivAt
    have hLd : HasFDerivAt (fun q => L (q - incl p)) L (incl p) := by
      exact L.hasFDerivAt.comp (incl p) ((hasFDerivAt_id (incl p)).sub_const (incl p))
    have e0 := ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ Space ℝ)).hasFDerivAt.comp (incl p) hd
    have e1 := ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ Space ℝ)).hasFDerivAt.comp (incl p) hd
    have e2 := ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ Space ℝ)).hasFDerivAt.comp (incl p) hd
    have e3 := (ContinuousLinearMap.snd ℝ Space ℝ).hasFDerivAt.comp (incl p) hd
    have hinj : Injective (fderiv ℝ G (incl p)) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have u0 := DFunLike.congr_fun (e0.unique (((hh.differentiable (by simp) _).hasFDerivAt
        ).congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [G]))) u
      have u1 := DFunLike.congr_fun (e1.unique (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp
        (incl p) hLd).congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [G]))) u
      have u2 := DFunLike.congr_fun (e2.unique (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp
        (incl p) hLd).congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [G]))) u
      have u3 := DFunLike.congr_fun (e3.unique (((hH.differentiable (by simp) _).hasFDerivAt.neg
        ).congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [G]))) u
      simp [hu] at u0 u1 u2 u3
      apply hL
      simp [← u0, u3, Prod.ext_iff, ← u1, ← u2]
    have hfr : Module.finrank ℝ E4 = Module.finrank ℝ (Space × ℝ) := by simp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := (fderiv ℝ G (incl p)).toLinearMap)).1 hinj⟩
  exact ⟨G, hG, hG0, hdG, fun q => ⟨rfl, rfl⟩⟩

/-- The first three coordinates are coordinates of the boundary. -/
theorem isLocalDiffeomorphAt_bendTop {G : E4 → Space × ℝ} (hG : ContDiff ℝ ∞ G)
    {p : (boundary k).carrier} (hdG : Bijective (fderiv ℝ G (incl p)))
    (hsnd : ∀ y : (boundary k).carrier, (G (incl y)).2 = 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y => (G (incl y)).1) p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => ((contDiff_fst.comp hG).contMDiff.comp contMDiff_incl) y) ?_
  have hi := (contMDiff_incl (k := k)).mdifferentiableAt (x := p) (by simp)
  have hGi := (hG.differentiable (by simp) (incl p)).hasFDerivAt.hasMFDerivAt.comp p hi.hasMFDerivAt
  have h1 := (ContinuousLinearMap.fst ℝ Space ℝ).hasFDerivAt.hasMFDerivAt.comp p hGi
  have h2 := (ContinuousLinearMap.snd ℝ Space ℝ).hasFDerivAt.hasMFDerivAt.comp p hGi
  have h2' := hasMFDerivAt_unique h2 ((hasMFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
    (Eventually.of_forall fun y => hsnd y))
  obtain ⟨D, hD⟩ : ∃ D : Space →L[ℝ] E4, D = mfderiv (𝓡 3) (𝓡 4) incl p := ⟨_, rfl⟩
  have hDi : Injective D := hD ▸ injective_mfderiv_incl p
  set A : Space →L[ℝ] Space :=
    (ContinuousLinearMap.fst ℝ Space ℝ).comp ((fderiv ℝ G (incl p)).comp D)
  have hinj : Injective A := (injective_iff_map_eq_zero _).2 fun u hu =>
    (injective_iff_map_eq_zero _).1 hDi u ((injective_iff_map_eq_zero _).1 hdG.1 _ (Prod.ext hu
      (hD ▸ DFunLike.congr_fun h2' u : ((fderiv ℝ G (incl p)) (D u)).2 = 0)))
  have hA : Bijective A := ⟨hinj, LinearMap.injective_iff_surjective (f := A.toLinearMap) |>.1 hinj⟩
  rw [show mfderiv (𝓡 3) (𝓡 3) (fun y => (G (incl y)).1) p = _ from h1.mfderiv, ← hD]
  exact hA

/-- **The charts of a bend.** -/
theorem exists_bendChart {h : E4 → ℝ} (hh : ContDiff ℝ ∞ h) {p : (boundary k).carrier}
    (hp : h (incl p) = 0)
    (hreg : ∃ v, fderiv ℝ (Model.height k) (incl p) v = 0 ∧ fderiv ℝ h (incl p) v ≠ 0)
    {O : Set E4} (hO : O ∈ 𝓝 (incl p)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ (Λ : OpenPartialHomeomorph (Space × ℝ) E4)
      (ψ : OpenPartialHomeomorph (boundary k).carrier Space),
      Λ.source = bendSlab ∧ ContDiffOn ℝ ∞ Λ Λ.source ∧ ContDiffOn ℝ ∞ Λ.symm Λ.target ∧
      Λ.target ⊆ O ∧
      (∀ r ∈ bendSlab,
        h (Λ r) = ε * flat 1 (-1) r.1 ∧ Model.height k (Λ r) = -(ε * r.2)) ∧
      ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (boundary k).carrier ∧ ψ.target = ball 0 130 ∧
      (∀ x ∈ ball (0 : Space) 130, incl (ψ.symm x) = Λ (x, 0)) ∧
      ∀ y, incl y ∈ Λ.target → y ∈ ψ.source := by
  obtain ⟨G, hG, hG0, hdG, hval₀⟩ := exists_bendCoords hh hp hreg
  obtain ⟨Φ, hpΦ, hΦ⟩ : IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, Space × ℝ) ∞ G (incl p) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hG.contMDiff y)
      (by rw [mfderiv_eq_fderiv]; exact hdG)
  -- the coordinates of the boundary
  have hsnd : ∀ y : (boundary k).carrier, (G (incl y)).2 = 0 := fun y => by
    rw [(hval₀ _).2, height_incl, neg_zero]
  set P : (boundary k).carrier → Space := fun y => (G (incl y)).1
  obtain ⟨Φ₃, hpΦ₃, hΦ₃⟩ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P p :=
    isLocalDiffeomorphAt_bendTop hG hdG hsnd
  have hP0 : P p = 0 := by simp [P, hG0]
  -- a ball in which both are defined
  have e0 : Φ (incl p) = 0 := (hΦ hpΦ).symm.trans hG0
  have e3 : Φ₃ p = 0 := (hΦ₃ hpΦ₃).symm.trans hP0
  have hN : ∀ᶠ r in 𝓝 (0 : Space × ℝ),
      r ∈ Φ.target ∧ Φ.toOpenPartialHomeomorph.symm r ∈ O := by
    refine Eventually.and (Φ.open_target.mem_nhds (e0 ▸ Φ.map_source hpΦ)) ?_
    have hc := Φ.toOpenPartialHomeomorph.continuousAt_symm
      (e0 ▸ Φ.map_source hpΦ : (0 : Space × ℝ) ∈ Φ.target)
    refine hc.eventually_mem ?_
    rwa [show Φ.toOpenPartialHomeomorph.symm 0 = incl p from
      e0 ▸ Φ.toOpenPartialHomeomorph.left_inv hpΦ]
  have hN₃ : ∀ᶠ x in 𝓝 (0 : Space),
      x ∈ Φ₃.target ∧ incl (Φ₃.toOpenPartialHomeomorph.symm x) ∈ Φ.source := by
    refine Eventually.and (Φ₃.open_target.mem_nhds (e3 ▸ Φ₃.map_source hpΦ₃)) ?_
    have hc := Φ₃.toOpenPartialHomeomorph.continuousAt_symm
      (e3 ▸ Φ₃.map_source hpΦ₃ : (0 : Space) ∈ Φ₃.target)
    refine (continuous_incl.continuousAt.comp hc).eventually_mem (Φ.open_source.mem_nhds ?_)
    rwa [comp_apply, show Φ₃.toOpenPartialHomeomorph.symm 0 = p from
      e3 ▸ Φ₃.toOpenPartialHomeomorph.left_inv hpΦ₃]
  obtain ⟨s, hs, hsN⟩ := Metric.eventually_nhds_iff_ball.1 hN
  obtain ⟨s', hs', hsN'⟩ := Metric.eventually_nhds_iff_ball.1 hN₃
  set F := flatCoord 1 (-1)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : Space) 130).image F.continuous
    |>.isBounded.subset_closedBall 0
  have hF : ∀ x ∈ ball (0 : Space) 130, ‖F x‖ ≤ R := fun x hx =>
    mem_closedBall_zero_iff.1 (hR ⟨x, ball_subset_closedBall hx, rfl⟩)
  refine ⟨min s s' / (|R| + 4), by positivity, fun ε hε => ?_⟩
  have hε0 := hε.1
  have hεR : ε * (|R| + 4) < min s s' := (lt_div_iff₀ (by positivity)).1 hε.2
  obtain ⟨σ, σ₃, hσ', hσ₃, hσc, hσc', hσ₃c, hσ₃c'⟩ := exists_bendScale hε0.ne'
  have hσ : ∀ r, σ r = (ε • F r.1, ε * r.2) := fun r => by rw [hσ', hσ₃]
  have hball : ∀ x ∈ ball (0 : Space) 130, ‖σ₃ x‖ < min s s' := fun x hx => by
    rw [hσ₃]
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    nlinarith [hF x hx, le_abs_self R, norm_nonneg (F x)]
  have hslab : ∀ r ∈ bendSlab, σ r ∈ ball 0 s := fun r hr => by
    rw [mem_ball_zero_iff, hσ, Prod.norm_def, max_lt_iff]
    refine ⟨hσ₃ r.1 ▸ (hball r.1 hr.1).trans_le (min_le_left _ _), ?_⟩
    rw [norm_mul, Real.norm_of_nonneg hε0.le, Real.norm_eq_abs]
    have : |r.2| ≤ 3 := abs_le.2 ⟨by linarith [hr.2.1], hr.2.2.le⟩
    nlinarith [abs_nonneg R, min_le_left s s']
  set Λ : OpenPartialHomeomorph (Space × ℝ) E4 :=
    (σ.toOpenPartialHomeomorph.trans Φ.toOpenPartialHomeomorph.symm).restrOpen bendSlab
      isOpen_bendSlab with hΛdef
  have hΛs : Λ.source = bendSlab := by
    refine Subset.antisymm (fun r hr => hr.2) fun r hr => ⟨⟨trivial, ?_⟩, hr⟩
    exact (hsN _ (hslab r hr)).1
  have hΛ : ∀ r, Λ r = Φ.toOpenPartialHomeomorph.symm (σ r) := fun r => rfl
  set ψ : OpenPartialHomeomorph (boundary k).carrier Space :=
    (Φ₃.toOpenPartialHomeomorph.transHomeomorph σ₃.symm).restr
      ((Φ₃.toOpenPartialHomeomorph.transHomeomorph σ₃.symm).source ∩
        (Φ₃.toOpenPartialHomeomorph.transHomeomorph σ₃.symm) ⁻¹' ball 0 130) with hψdef
  have hso : IsOpen ((Φ₃.toOpenPartialHomeomorph.transHomeomorph σ₃.symm).source ∩
      (Φ₃.toOpenPartialHomeomorph.transHomeomorph σ₃.symm) ⁻¹' ball 0 130) :=
    (Φ₃.toOpenPartialHomeomorph.transHomeomorph σ₃.symm).isOpen_inter_preimage isOpen_ball
  have hψt : ψ.target = ball 0 130 := by
    ext x
    simp only [hψdef, OpenPartialHomeomorph.restr_target, hso.interior_eq]
    constructor
    · rintro ⟨hx, -, hx'⟩
      rw [mem_preimage, OpenPartialHomeomorph.right_inv _ hx] at hx'
      exact hx'
    · intro hx
      have hxt : x ∈ (Φ₃.toOpenPartialHomeomorph.transHomeomorph σ₃.symm).target :=
        (hsN' _ (mem_ball_zero_iff.2 ((hball x hx).trans_le (min_le_right _ _)))).1
      refine ⟨hxt, OpenPartialHomeomorph.map_target _ hxt, ?_⟩
      rw [mem_preimage, OpenPartialHomeomorph.right_inv _ hxt]
      exact hx
  have htop : ∀ x ∈ ball (0 : Space) 130, incl (ψ.symm x) = Λ (x, 0) := fun x hx => by
    show incl (Φ₃.toOpenPartialHomeomorph.symm (σ₃ x)) = _
    have hm := hsN' _ (mem_ball_zero_iff.2 ((hball x hx).trans_le (min_le_right _ _)))
    set y := Φ₃.toOpenPartialHomeomorph.symm (σ₃ x)
    have hy : Φ₃ y = σ₃ x := Φ₃.toOpenPartialHomeomorph.right_inv hm.1
    have e : Φ (incl y) = (σ₃ x, 0) := by
      rw [← hΦ hm.2]
      refine Prod.ext ?_ (hsnd y)
      exact (hΦ₃ (Φ₃.toOpenPartialHomeomorph.map_target hm.1)).trans hy
    rw [hΛ, hσ', mul_zero]
    refine (Φ.toOpenPartialHomeomorph.left_inv hm.2).symm.trans (congrArg _ ?_)
    exact e
  have hval : ∀ r ∈ bendSlab, G (Λ r) = σ r := fun r hr => by
    have hm := (hsN _ (hslab r hr)).1
    rw [hΛ, hΦ (Φ.toOpenPartialHomeomorph.map_target hm)]
    exact Φ.toOpenPartialHomeomorph.right_inv hm
  have hfacts : ∀ r ∈ bendSlab,
      h (Λ r) = ε * flat 1 (-1) r.1 ∧ Model.height k (Λ r) = -(ε * r.2) := fun r hr => by
    have e := hval r hr
    rw [hσ] at e
    constructor
    · have := congrArg (fun q : Space × ℝ => q.1 0) e
      simpa [(hval₀ _).1, F] using this
    · have := congrArg Prod.snd e
      rw [(hval₀ _).2] at this
      linarith
  have hΦc : ContDiffOn ℝ ∞ Φ Φ.source :=
    contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_toFun
  have hΦc' : ContDiffOn ℝ ∞ Φ.toOpenPartialHomeomorph.symm Φ.target :=
    contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_invFun
  refine ⟨Λ, ψ, hΛs, hΦc'.comp hσc.contDiffOn fun r hr => hr.1.2,
    hσc'.comp_contDiffOn (hΦc.mono fun q hq => hq.1.1), fun q hq => ?_, hfacts, ?_, hψt, htop,
    fun y hy => ?_⟩
  · obtain ⟨r, hr, rfl⟩ : ∃ r ∈ bendSlab, Λ r = q :=
      ⟨Λ.symm q, hΛs ▸ Λ.map_target hq, Λ.right_inv hq⟩
    exact (hsN _ (hslab r hr)).2
  · refine restr_mem_maximalAtlas _ (transHomeomorph_mem_maximalAtlas_of_contDiff
      (Φ₃.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn Φ₃.contMDiffOn_toFun
        Φ₃.contMDiffOn_invFun) _ ?_ ?_) hso
    · exact hσ₃c'
    · exact hσ₃c
  · obtain ⟨r, hr, hry⟩ : ∃ r ∈ bendSlab, Λ r = incl y :=
      ⟨Λ.symm _, hΛs ▸ Λ.map_target hy, Λ.right_inv hy⟩
    have h2 := (hfacts r hr).2
    rw [hry, height_incl, eq_comm, neg_eq_zero, mul_eq_zero] at h2
    have e : incl (ψ.symm r.1) = incl y := by
      rw [htop r.1 hr.1, ← hry, ← h2.resolve_left hε0.ne']
    exact incl_injective e ▸ ψ.map_target (hψt.symm ▸ hr.1)

end HandleCalculus.Trisect

end
