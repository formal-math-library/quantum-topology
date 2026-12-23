/-
Coordinates of linked balls: isotopies and collars read in four-space.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Lemmas.FloerLinks.Ball.SphereGerm
import Canon.Lemmas.FloerLinks.Ball.ToUnitBall
import Canon.Lemmas.Manifold.BallIsotopyExtension
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Coordinates of linked balls

A linked ball has coordinates in the closed unit ball of `ℝ⁴`.  In them the isotopies fixed near
the boundary are the supported families of the open ball, those fixed on the boundary extend to
supported families of a neighbourhood of the closed ball, an embedding of one ball in the interior
of another extends to a diffeomorphism of the space, and a collared surface meets the sphere it is
collared at in its curves, transversely.

## Main results

* `FloerLinks.LinkedBall.exists_isCoordinate`: coordinates exist.
* `FloerLinks.LinkedBall.IsCoordinate.exists_supportedFamily`,
  `FloerLinks.LinkedBall.IsCoordinate.exists_isotopy`: the two readings of an isotopy.
* `FloerLinks.LinkedBall.IsCoordinate.exists_extension`: isotopies fixed on the boundary.
* `FloerLinks.LinkedBall.exists_diffeomorph_extending`: embeddings of balls extend.
* `FloerLinks.LinkedBall.carrier_inter_of_collared`,
  `FloerLinks.LinkedBall.exists_frame_transverse`: collared surfaces at their sphere.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Filter Manifold Module FoamCat

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- The map `c` is a coordinate of the 4-manifold `W` in the closed unit ball, with inverse
`r`. -/
structure IsCoordinate (c : W → E4) (r : E4 → W) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ c
  /-- Its differentials are bijective. -/
  bijective_mfderiv : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) c x)
  /-- The inverse is smooth on the closed ball. -/
  contMDiffOn : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ r (closedBall 0 1)
  /-- It is a left inverse. -/
  left_inv : ∀ x, r (c x) = x
  /-- It takes values in the closed ball. -/
  norm_le : ∀ x, ‖c x‖ ≤ 1
  /-- It covers the closed ball. -/
  right_inv : ∀ y ∈ closedBall (0 : E4) 1, c (r y) = y
  /-- The boundary is the sphere. -/
  norm_eq_one_iff : ∀ x, ‖c x‖ = 1 ↔ x ∈ (𝓡∂ 4).boundary W

/-- A parametrisation of a ball is the inverse of a coordinate. -/
theorem exists_isCoordinate_of_parametrization [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
    {φ : E4 → W} (h : IsBallParametrization o φ) : ∃ c : W → E4, IsCoordinate c φ := by
  obtain ⟨T, hTφ, hT⟩ := exists_diffeomorph_unitBall h
  refine ⟨UnitBall.val ∘ T.symm, UnitBall.contMDiff_val.comp T.symm.contMDiff, fun x => ?_, h.1,
    fun x => ?_, fun x => UnitBall.norm_val_le _, fun y hy => ?_, fun x => ?_⟩
  · rw [mfderiv_comp x ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
      ((T.symm.contMDiff x).mdifferentiableAt (by simp))]
    exact (UnitBall.bijective_mfderiv_val _).comp
      (T.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  · rw [comp_apply, ← hTφ, T.apply_symm_apply]
  · have e : T (UnitBall.retract y) = φ y :=
      (hTφ _).trans (congrArg φ (UnitBall.coe_retract (mem_closedBall_zero_iff.1 hy)))
    rw [comp_apply, ← e, T.symm_apply_apply]
    exact UnitBall.coe_retract (mem_closedBall_zero_iff.1 hy)
  · rw [comp_apply, ← hT, T.apply_symm_apply]

/-- A parametrised ball has a coordinate. -/
theorem exists_isCoordinate [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
    (h : ∃ φ, IsBallParametrization o φ) : ∃ (c : W → E4) (r : E4 → W), IsCoordinate c r := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨c, hc⟩ := exists_isCoordinate_of_parametrization hφ
  exact ⟨c, φ, hc⟩

namespace IsCoordinate

variable {c : W → E4} {r : E4 → W} (hc : IsCoordinate c r)
include hc

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A coordinate is injective. -/
theorem injective : Injective c :=
  LeftInverse.injective hc.left_inv

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Its range is the closed ball. -/
theorem range_eq : range c = closedBall 0 1 :=
  (range_subset_iff.2 fun x => mem_closedBall_zero_iff.2 (hc.norm_le x)).antisymm fun y hy =>
    ⟨r y, hc.right_inv y hy⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A coordinate is injective on tangent vectors. -/
theorem injective_tangentMap : Injective (tangentMap (𝓡∂ 4) (𝓡 4) c) := fun p q h => by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, w⟩ := q
  obtain rfl : x = y := hc.injective (congrArg Bundle.TotalSpace.proj h)
  obtain rfl : v = w := (hc.bijective_mfderiv x).1 (congrArg (fun z => (z.2 : E4)) h)
  rfl

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A ball is compact. -/
theorem compactSpace : CompactSpace W :=
  ⟨by
    have h : IsCompact (r '' closedBall 0 1) :=
      (isCompact_closedBall (0 : E4) 1).image_of_continuousOn hc.contMDiffOn.continuousOn
    rwa [eq_univ_of_forall fun x => show x ∈ r '' closedBall 0 1 from
      ⟨c x, mem_closedBall_zero_iff.2 (hc.norm_le x), hc.left_inv x⟩] at h⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- An interior point of the open ball comes from an interior point. -/
theorem isInteriorPoint {y : E4} (hy : ‖y‖ < 1) : (𝓡∂ 4).IsInteriorPoint (r y) := by
  refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint (r y)).resolve_right fun h => ?_
  have := (hc.norm_eq_one_iff (r y)).2 h
  rw [hc.right_inv y (mem_closedBall_zero_iff.2 hy.le)] at this
  exact hy.ne this

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A map of the space which agrees on the closed ball with an immersion of the 4-manifold read
through the coordinate has bijective differentials there. -/
theorem bijective_fderiv_of_eqOn {f : E4 → E4} {F : W → E4}
    (hF : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ F) (hFd : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) F x))
    {y : E4} (hy : y ∈ closedBall (0 : E4) 1) (hf : DifferentiableAt ℝ f y)
    (h : ∀ z ∈ closedBall (0 : E4) 1, f z = F (r z)) : Bijective (fderiv ℝ f y) := by
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : E4) 1) y := uniqueDiffOn_convex
    (convex_closedBall 0 1) ⟨0, mem_interior.2 ⟨ball 0 1, ball_subset_closedBall, isOpen_ball,
      mem_ball_self one_pos⟩⟩ y hy
  have h1 := ((hc.contMDiffOn y hy).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  let dc : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡 4) c (r y)
  let dF : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡 4) F (r y)
  let dr : E4 →L[ℝ] E4 := mfderivWithin (𝓡 4) (𝓡∂ 4) r (closedBall 0 1) y
  have hid : ∀ v : E4, dc (dr v) = v := fun v => by
    have h3 := ((((hc.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
      (x := r y)).comp_hasMFDerivWithinAt y h1).congr_of_eventuallyEq
      (f₁ := id) (eventually_of_mem self_mem_nhdsWithin fun z hz => (hc.right_inv z hz).symm)
      (hc.right_inv y hy).symm
    have h6 : HasFDerivWithinAt id (dc.comp dr) (closedBall (0 : E4) 1) y :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h3
    exact DFunLike.congr_fun (hu.eq h6 (hasFDerivWithinAt_id y _)) v
  have h4 := ((((hF _).mdifferentiableAt (by simp)).hasMFDerivAt
      (x := r y)).comp_hasMFDerivWithinAt y h1).congr_of_eventuallyEq
      (f₁ := f) (eventually_of_mem self_mem_nhdsWithin fun z hz => h z hz) (h y hy)
  have e : fderiv ℝ f y = dF.comp dr := hu.eq hf.hasFDerivAt.hasFDerivWithinAt
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h4)
  have hinj : Injective (fderiv ℝ f y) := fun v w hvw => by
    rw [e] at hvw
    have e' : dr v = dr w := (hFd (r y)).1 hvw
    rw [← hid v, ← hid w, e']
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f y).toLinearMap)).1 hinj⟩

/-- An isotopy fixed near the boundary is a family supported in the open ball. -/
theorem exists_supportedFamily [T2Space W] {U : Set W} (hU : IsOpen U)
    (hbU : (𝓡∂ 4).boundary W ⊆ U) {ψ : ℝ → W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hψ : IsIsotopyFixing U ψ) :
    ∃ Θ : ℝ → E4 → E4, IsSupportedFamily (ball 0 1) Θ ∧ ∀ t x, Θ t (c x) = c (ψ t x) := by
  classical
  obtain ⟨hs, h0, hfix⟩ := hψ
  have := hc.compactSpace
  set C : Set E4 := c '' Uᶜ with hC
  have hCc : IsCompact C := hU.isClosed_compl.isCompact.image hc.contMDiff.continuous
  have hCb : C ⊆ ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 ((hc.norm_le x).lt_of_ne fun h =>
      hx (hbU ((hc.norm_eq_one_iff x).1 h)))
  have hint : ∀ θ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, (∀ x ∈ U, θ x = x) → ∀ x, ‖c x‖ < 1 → ‖c (θ x)‖ < 1 :=
    fun θ hθ x hx => (hc.norm_le _).lt_of_ne fun h => by
      have hb := hbU ((hc.norm_eq_one_iff _).1 h)
      have e : θ x = x := θ.injective (hθ (θ x) hb)
      rw [e] at h
      exact hx.ne h
  let conj : (ℝ → W → W) → ℝ → E4 → E4 := fun F t y => if ‖y‖ < 1 then c (F t (r y)) else y
  have hsmooth : ∀ F : ℝ → W → W, (∀ t, ∀ x ∈ U, F t x = x) →
      (∀ t y, ‖y‖ < 1 →
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × W => F q.1 q.2) (t, r y)) →
      (∀ t, ∀ y ∉ C, conj F t y = y) ∧ ContDiff ℝ ∞ (uncurry (conj F)) := fun F hF hFs => by
    have hout : ∀ t, ∀ y ∉ C, conj F t y = y := fun t y hy => by
      by_cases h : ‖y‖ < 1
      · have hb : y ∈ closedBall (0 : E4) 1 := mem_closedBall_zero_iff.2 h.le
        have hU' : r y ∈ U := by_contra fun hn => hy ⟨r y, hn, hc.right_inv y hb⟩
        simp only [conj, if_pos h, hF t _ hU', hc.right_inv y hb]
      · simp only [conj, if_neg h]
    refine ⟨hout, contDiff_iff_contDiffAt.2 fun q => ?_⟩
    by_cases h : ‖q.2‖ < 1
    · have hr : ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ r q.2 :=
        hc.contMDiffOn.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds
          (mem_ball_zero_iff.2 h)) ball_subset_closedBall)
      have hm : ContMDiffAt 𝓘(ℝ, ℝ × E4) (𝓡 4) ∞ (fun p : ℝ × E4 => c (F p.1 (r p.2))) q :=
        (hc.contMDiff _).comp q ((hFs q.1 q.2 h).comp q
          ((contDiffAt_fst.contMDiffAt).prodMk (hr.comp q contDiffAt_snd.contMDiffAt)))
      refine hm.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h))] with p hp
      exact if_pos (mem_ball_zero_iff.1 hp)
    · have hq : q.2 ∉ C := fun hn => h (mem_ball_zero_iff.1 (hCb hn))
      refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hCc.isClosed.isOpen_compl.mem_nhds hq)] with p hp
      exact hout p.1 p.2 hp
  have hfix' : ∀ t, ∀ x ∈ U, (ψ t).symm x = x := fun t x hx => by
    conv_lhs => rw [← hfix t x hx]
    exact (ψ t).symm_apply_apply x
  obtain ⟨hout, hcd⟩ := hsmooth (fun t => ψ t) hfix fun t y _ => hs _
  obtain ⟨-, hcd'⟩ := hsmooth (fun t => (ψ t).symm) hfix' fun t y hy =>
    contMDiffAt_symm_family hs ((hc.norm_eq_one_iff _).not.1
      (hint (ψ t).symm (hfix' t) (r y)
        (by rwa [hc.right_inv y (mem_closedBall_zero_iff.2 hy.le)])).ne |>
        ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint _).resolve_right)
  refine ⟨conj fun t => ψ t, ⟨hcd, fun y => ?_, ⟨conj fun t => (ψ t).symm, hcd', fun t y => ?_⟩,
    C, hCc, hCb, hout⟩, fun t x => ?_⟩
  · simp only [conj]
    split_ifs with h
    · rw [h0, hc.right_inv y (mem_closedBall_zero_iff.2 h.le)]
    · rfl
  · by_cases h : ‖y‖ < 1
    · have hb := hc.right_inv y (mem_closedBall_zero_iff.2 h.le)
      have h1 := hint (ψ t) (hfix t) (r y) (by rwa [hb])
      have h2 := hint (ψ t).symm (hfix' t) (r y) (by rwa [hb])
      simp only [conj, if_pos h, if_pos h1, if_pos h2, hc.left_inv, (ψ t).symm_apply_apply,
        (ψ t).apply_symm_apply, hb, and_self]
    · simp only [conj, if_neg h, and_self]
  · by_cases h : ‖c x‖ < 1
    · simp only [conj, if_pos h, hc.left_inv]
    · simp only [conj, if_neg h]
      rw [hfix t x (hbU ((hc.norm_eq_one_iff x).1 ((hc.norm_le x).antisymm (not_lt.1 h))))]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A family supported in the open ball is an isotopy fixed near the boundary. -/
theorem exists_isotopy [T2Space W] {Θ : ℝ → E4 → E4} (h : IsSupportedFamily (ball 0 1) Θ) :
    ∃ (U : Set W) (ψ : ℝ → W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W), IsOpen U ∧ (𝓡∂ 4).boundary W ⊆ U ∧
      IsIsotopyFixing U ψ ∧ ∀ t x, c (ψ t x) = Θ t (c x) := by
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  have hball : ∀ {F : ℝ → E4 → E4}, IsSupportedFamily (ball 0 1) F →
      ∀ t, ∀ y ∈ closedBall (0 : E4) 1, F t y ∈ closedBall (0 : E4) 1 := fun hF t y hy => by
    by_cases hb : y ∈ ball (0 : E4) 1
    · exact ball_subset_closedBall (hF.mapsTo t hb)
    · rwa [hF.eq_of_notMem t hb]
  have hm : ∀ x, c x ∈ closedBall (0 : E4) 1 := fun x => mem_closedBall_zero_iff.2 (hc.norm_le x)
  have hjoint : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => r (Θ q.1 (c q.2)) :=
    hc.contMDiffOn.comp_contMDiff (h.1.contMDiff.comp (contMDiff_fst.prodMk_space
      (hc.contMDiff.comp contMDiff_snd))) fun q => hball h q.1 _ (hm q.2)
  have hone : ∀ {F : ℝ → E4 → E4}, IsSupportedFamily (ball 0 1) F → ∀ t,
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun x => r (F t (c x)) := fun hF t =>
    hc.contMDiffOn.comp_contMDiff ((hF.contDiff t).contMDiff.comp hc.contMDiff)
      fun x => hball hF t _ (hm x)
  let ψ : ℝ → W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun t =>
    { toFun := fun x => r (Θ t (c x))
      invFun := fun x => r (Θ' t (c x))
      left_inv := fun x => by
        simp only [hc.right_inv _ (hball h t _ (hm x)), (hinv t (c x)).1, hc.left_inv]
      right_inv := fun x => by
        simp only [hc.right_inv _ (hball hΘ' t _ (hm x)), (hinv t (c x)).2, hc.left_inv]
      contMDiff_toFun := hone h t
      contMDiff_invFun := hone hΘ' t }
  obtain ⟨-, h0, -, C, hC, hCb, hid⟩ := id h
  refine ⟨c ⁻¹' Cᶜ, ψ, hC.isClosed.isOpen_compl.preimage hc.contMDiff.continuous,
    fun x hx hxC => ?_, ⟨hjoint, fun x => ?_, fun t x hx => ?_⟩, fun t x => ?_⟩
  · exact (mem_ball_zero_iff.1 (hCb hxC)).ne ((hc.norm_eq_one_iff x).2 hx)
  · show r (Θ 0 (c x)) = x
    rw [h0, hc.left_inv]
  · show r (Θ t (c x)) = x
    rw [hid t (c x) hx, hc.left_inv]
  · refine hc.right_inv _ ?_
    by_cases hx : c x ∈ C
    · exact ball_subset_closedBall ((h.mem_iff t _).2 (hCb hx))
    · rw [hid t (c x) hx]
      exact hm x

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- An isotopy fixed on the boundary and near a set extends to a family supported near the closed
ball. -/
theorem exists_extension [T2Space W] {S U : Set W} (hSU : S ⊆ U)
    {φ : ℝ → W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hφ : IsIsotopyFixing (U ∪ (𝓡∂ 4).boundary W) φ)
    {O : Set E4} (hO : IsOpen O) (hBO : closedBall (0 : E4) 1 ⊆ O) :
    ∃ B : ℝ → E4 → E4, IsSupportedFamily O B ∧ (∀ t, ∀ u ∈ sphere (0 : E4) 1, B t u = u) ∧
      (∀ t, ∀ x ∈ c '' S, B t x = x) ∧ ∀ x, B 1 (c x) = c (φ 1 x) := by
  obtain ⟨hs, h0, hfix⟩ := hφ
  obtain ⟨g, hg, hge⟩ := exists_contDiff_eqOn_univ_prod_closedBall
    (f := fun q : ℝ × E4 => c (φ q.1 (r q.2))) (contMDiffOn_iff_contDiffOn.1
      (hc.contMDiff.comp_contMDiffOn (hs.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hc.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)))))
  set f : ℝ → E4 → E4 := fun t y => g (t, y) - g (0, y) + y with hf
  have hfc : ContDiff ℝ ∞ (uncurry f) :=
    (hg.sub (hg.comp (contDiff_const.prodMk contDiff_snd))).add contDiff_snd
  have hfe : ∀ t, ∀ y ∈ closedBall (0 : E4) 1, f t y = c (φ t (r y)) := fun t y hy => by
    simp only [hf, hge (mk_mem_prod (mem_univ t) hy), hge (mk_mem_prod (mem_univ 0) hy), h0,
      hc.right_inv y hy, sub_add_cancel]
  have hb : ∀ x, c x ∈ closedBall (0 : E4) 1 := fun x => mem_closedBall_zero_iff.2 (hc.norm_le x)
  obtain ⟨B, τ, hB, -, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending
    (isCompact_closedBall (0 : E4) 1) isOpen_univ (subset_univ _) hfc.contDiffOn
    (fun y _ => by simp [hf]) hO isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ y hy z hz e => by
      rw [hfe s y hy, hfe s z hz] at e
      rw [← hc.right_inv y hy, (φ s).injective (hc.injective e), hc.right_inv z hz])
    (fun s _ y hy => hc.bijective_fderiv_of_eqOn (F := c ∘ φ s)
      (hc.contMDiff.comp (φ s).contMDiff) (fun x => by
        rw [mfderiv_comp x ((hc.contMDiff _).mdifferentiableAt (by simp))
          ((φ s).contMDiff.mdifferentiableAt (by simp))]
        exact (hc.bijective_mfderiv _).comp
          ((φ s).mfderivToContinuousLinearEquiv (by simp) x).bijective)
      hy ((hfc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y) (hfe s))
    (fun s _ y hy => Or.inl (hBO (hfe s y hy ▸ hb _)))
  refine ⟨B, hB, fun t u hu => ?_, ?_, fun x => ?_⟩
  · rw [(hev.self_of_nhdsSet u (sphere_subset_closedBall hu)) t,
      hfe _ u (sphere_subset_closedBall hu), hfix _ _ (Or.inr ((hc.norm_eq_one_iff _).1 ?_)),
      hc.right_inv u (sphere_subset_closedBall hu)]
    rw [hc.right_inv u (sphere_subset_closedBall hu)]
    exact mem_sphere_zero_iff_norm.1 hu
  · rintro t _ ⟨x, hx, rfl⟩
    rw [(hev.self_of_nhdsSet _ (hb x)) t, hfe _ _ (hb x), hc.left_inv,
      hfix _ x (Or.inl (hSU hx))]
  · rw [(hev.self_of_nhdsSet _ (hb x)) 1, hτ1, hfe _ _ (hb x), hc.left_inv]

end IsCoordinate

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- An embedding of a ball in the interior of another extends to a diffeomorphism of the space. -/
theorem exists_diffeomorph_extending {V : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace 4) V] [IsManifold (𝓡∂ 4) ∞ V] {c : W → E4} {r : E4 → W}
    (hc : IsCoordinate c r) {c' : V → E4} {r' : E4 → V} (hc' : IsCoordinate c' r') {g : W → V}
    (hg : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g) (hinj : Injective g)
    (hd : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) g x)) :
    ∃ J J' : E4 → E4, ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ J' ∧ (∀ x, J' (J x) = x) ∧
      (∀ x, J (J' x) = x) ∧ ∀ x, J (c x) = c' (g x) := by
  have := hc.compactSpace
  have hmd : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (c' ∘ g) x) := fun x => by
    rw [mfderiv_comp x ((hc'.contMDiff _).mdifferentiableAt (by simp))
      ((hg x).mdifferentiableAt (by simp))]
    exact (hc'.bijective_mfderiv _).comp (hd x)
  obtain ⟨j, hj, hje⟩ := exists_contDiff_eqOn_closedBall (f := fun y => c' (g (r y)))
    (contMDiffOn_iff_contDiffOn.1 ((hc'.contMDiff.comp hg).comp_contMDiffOn hc.contMDiffOn))
  have hjd : ∀ y ∈ closedBall (0 : E4) 1, Bijective (fderiv ℝ j y) := fun y hy =>
    hc.bijective_fderiv_of_eqOn (hc'.contMDiff.comp hg) hmd hy (hj.differentiable (by simp) y) hje
  have hjinj : InjOn j (closedBall 0 1) := fun y hy z hz e => by
    rw [hje hy, hje hz] at e
    rw [← hc.right_inv y hy, hinj (hc'.injective e), hc.right_inv z hz]
  obtain ⟨e, hKe, -, hej, -, -, heb⟩ := exists_openPartialHomeomorph_of_compact
    (isCompact_closedBall (0 : E4) 1) isOpen_univ (subset_univ _) hj.contDiffOn hjinj hjd
  -- a linear isometry making the Jacobian at the centre positive
  obtain ⟨R, hR⟩ : ∃ R : E4 ≃ₗᵢ[ℝ] E4,
      0 < ((fderiv ℝ j 0).comp (R : E4 →L[ℝ] E4)).det := by
    have hne : (fderiv ℝ j 0).det ≠ 0 := fun h0 => (LinearEquiv.isUnit_det'
      (LinearEquiv.ofBijective (fderiv ℝ j 0 : E4 →ₗ[ℝ] E4)
        (hjd 0 (mem_closedBall_self zero_le_one)))).ne_zero h0
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(ℝ ∙ EuclideanSpace.single (0 : Fin 4) (1 : ℝ))ᗮ.reflection, ?_⟩
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      refine mul_pos_of_neg_of_neg h ?_
      have hdet := Submodule.det_reflection (ℝ ∙ EuclideanSpace.single (0 : Fin 4) (1 : ℝ))ᗮ
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at hdet
      exact hdet.trans_lt (by norm_num)
    · exact ⟨LinearIsometryEquiv.refl ℝ E4, by simpa using h⟩
  have hRb : ∀ y, R y ∈ closedBall (0 : E4) 1 ↔ y ∈ closedBall (0 : E4) 1 := fun y => by simp
  have hRd : ∀ y, fderiv ℝ (j ∘ R) y = (fderiv ℝ j (R y)).comp (R : E4 →L[ℝ] E4) := fun y =>
    ((hj.differentiable (by simp) (R y)).hasFDerivAt.comp y
      (R : E4 →L[ℝ] E4).hasFDerivAt).fderiv
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_supportedFamily_eqOn_ball (ψ := j ∘ R)
    (e.open_source.preimage R.continuous) (fun y hy => hKe ((hRb y).2 hy))
    (hj.comp R.contDiff).contDiffOn
    (fun y hy z hz h => R.injective (e.injOn hy hz (by rw [hej]; exact h)))
    (fun y hy => by
      rw [hRd]
      exact (heb _ hy).comp R.bijective) (by rw [hRd, map_zero]; exact hR)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨fun y => Θ 1 (R.symm y), fun y => R (Θ' 1 y), (hΘ.contDiff 1).comp R.symm.contDiff,
    R.contDiff.comp (hΘ'.contDiff 1), fun y => ?_, fun y => ?_, fun x => ?_⟩
  · simp only [(hinv 1 _).1, R.apply_symm_apply]
  · simp only [R.symm_apply_apply, (hinv 1 _).2]
  · have hx : c x ∈ closedBall (0 : E4) 1 := mem_closedBall_zero_iff.2 (hc.norm_le x)
    have hx' : R.symm (c x) ∈ closedBall (0 : E4) 1 :=
      (hRb _).1 (by rwa [R.apply_symm_apply])
    show Θ 1 (R.symm (c x)) = c' (g x)
    rw [hΘe.self_of_nhdsSet _ hx', comp_apply, R.apply_symm_apply, hje hx]
    simp only [hc.left_inv]

/-- A surface collared along a sphere meets it in the curves. -/
theorem carrier_inter_of_collared {A bd : Set W} {n : ℕ} {γ : Fin n → ℝ → W} {s : ℝ}
    {S : OrientedSurface (𝓡∂ 4) W} (h : IsCollaredAlong A bd γ s S) (hγ : ∀ i t, γ i t ∈ bd) :
    S.carrier ∩ bd = ⋃ i, range (γ i) := by
  obtain ⟨ε, c, hε, -, hinj, -, hbd, -, -, hcar, -⟩ := h
  set D : Set (sphere (0 : E4) 1 × ℝ) := univ ×ˢ Ico 0 ε with hD
  have h0 : ∀ p, (p, (0 : ℝ)) ∈ D := fun p => ⟨mem_univ _, le_rfl, hε⟩
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    obtain ⟨⟨p, r⟩, ⟨-, hr⟩, rfl⟩ := hbd.ge hxb
    obtain rfl : r = 0 := hr
    obtain ⟨q, ⟨hq, i, t, ht⟩, hqe⟩ := hcar.subset ⟨hx, mem_image_of_mem c (h0 p)⟩
    obtain rfl := hinj hq (h0 p) hqe
    exact mem_iUnion.2 ⟨i, t, ht.symm⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine ⟨?_, hγ i t⟩
    obtain ⟨⟨p, r⟩, ⟨-, hr⟩, hp⟩ := hbd.ge (hγ i t)
    obtain rfl : r = 0 := hr
    exact (hcar.ge ⟨(p, 0), ⟨h0 p, i, t, hp⟩, hp⟩).1

/-- Along a sphere where a surface is collared it has frames transverse to that sphere. -/
theorem exists_frame_transverse {A bd : Set W} {n : ℕ} {γ : Fin n → ℝ → W}
    {S : OrientedSurface (𝓡∂ 4) W} (h : IsCollaredAlong A bd γ 1 S) (hγ : ∀ i t, γ i t ∈ bd)
    {K : W → E4} (hK : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ K)
    (hKd : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) K x)) (hKb : ∀ x ∈ bd, ‖K x‖ = 1) (i : Fin n)
    (t : ℝ) : ∃ q ∈ S.frames, q.1.proj = γ i t ∧
      ⟪K (γ i t), (tangentMap (𝓡∂ 4) (𝓡 4) K q.1).2⟫ ≠ 0 := by
  obtain ⟨ε, c, hε, hcs, -, hcd, hbd, -, -, -, hfr⟩ := h
  set D : Set (sphere (0 : E4) 1 × ℝ) := univ ×ˢ Ico 0 ε with hD
  obtain ⟨⟨p, r⟩, ⟨-, hr⟩, hp⟩ := hbd.ge (hγ i t)
  obtain rfl : r = 0 := hr
  have h0 : ∀ p, (p, (0 : ℝ)) ∈ D := fun p => ⟨mem_univ _, le_rfl, hε⟩
  let dc : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] E4 :=
    mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c D (p, 0)
  let dK : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡 4) K (c (p, 0))
  refine ⟨_, hfr p i t hp, rfl, ?_⟩
  simp only [tangentMap, one_smul]
  rw [← hp]
  show ⟪K (c (p, 0)), dK (dc (0, 1))⟫ ≠ 0
  intro hzero
  have hm : HasMFDerivWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (K ∘ c) D (p, 0) (dK.comp dc) :=
    ((hK _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt _
      ((hcs _ (h0 p)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hbdp : ∀ q : sphere (0 : E4) 1, ‖K (c (q, 0))‖ = 1 := fun q =>
    hKb _ (hbd.subset (mem_image_of_mem c ⟨mem_univ _, mem_singleton 0⟩))
  have h2 := hm.comp p ((hasMFDerivAt_id (I := 𝓡 3) p).prodMk
    (hasMFDerivAt_const (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) p)).hasMFDerivWithinAt (s := univ) fun q _ => h0 q
  have h3 := ((hasStrictFDerivAt_norm_sq (K (c (p, 0)))).hasFDerivAt.hasMFDerivAt).comp p
    (hasMFDerivWithinAt_univ.1 h2)
  have h4 := (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) p).congr_of_eventuallyEq
    (f₁ := fun q : sphere (0 : E4) 1 => ‖K (c (q, 0))‖ ^ 2)
    (Eventually.of_forall fun q => by simp only [hbdp q, one_pow])
  have htan : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪K (c (p, 0)), dK (dc (w, 0))⟫ = 0 := fun w => by
    have h5 : (2 • innerSL ℝ (K (c (p, 0)))) (dK (dc (w, 0))) = 0 :=
      DFunLike.congr_fun (h3.mfderiv.symm.trans h4.mfderiv) w
    simpa using h5
  obtain ⟨v, hv⟩ := ((hKd (c (p, 0))).comp (hcd _ (h0 p))).2 (K (c (p, 0)))
  obtain ⟨w, s⟩ := v
  have hv' : dK (dc (w, s)) = K (c (p, 0)) := hv
  have hone : ‖K (c (p, 0))‖ = 1 := hKb _ (hp ▸ hγ i t)
  have e : ⟪K (c (p, 0)), dK (dc (w, s))⟫ = 0 := by
    rw [show ((w, s) : EuclideanSpace ℝ (Fin 3) × ℝ) = (w, 0) + s • (0, 1) by simp,
      map_add, map_smul, map_add, map_smul, inner_add_right, inner_smul_right, htan, hzero,
      mul_zero, add_zero]
  rw [hv', real_inner_self_eq_norm_sq, hone] at e
  norm_num at e

/-- A supported family read through a diffeomorphism of the space. -/
theorem isSupportedFamily_pullback {G : Set E4} {Θ : ℝ → E4 → E4} (h : IsSupportedFamily G Θ)
    {J J' : E4 → E4} (hJ : ContDiff ℝ ∞ J) (hJ' : ContDiff ℝ ∞ J') (h1 : ∀ x, J' (J x) = x)
    (h2 : ∀ x, J (J' x) = x) :
    IsSupportedFamily (J ⁻¹' G) fun t y => J' (Θ t (J y)) := by
  obtain ⟨a, b, ⟨Θ', c, d⟩, C, hC, hCG, e⟩ := h
  refine ⟨hJ'.comp (a.comp (contDiff_fst.prodMk (hJ.comp contDiff_snd))),
    fun x => by simp only [b, h1],
    ⟨fun t y => J' (Θ' t (J y)), hJ'.comp (c.comp (contDiff_fst.prodMk (hJ.comp contDiff_snd))),
      fun t y => by simp only [h2, (d t (J y)).1, (d t (J y)).2, h1, and_self]⟩,
    J' '' C, hC.image hJ'.continuous, image_subset_iff.2 fun x hx => ?_, fun t x hx => ?_⟩
  · show J (J' x) ∈ G
    rw [h2]
    exact hCG hx
  · simp only [e t (J x) fun hC' => hx ⟨J x, hC', h1 x⟩, h1]

/-- A diffeomorphism of the space has bijective differentials. -/
theorem bijective_mfderiv_of_inverse {J J' : E4 → E4} (hJ : ContDiff ℝ ∞ J)
    (hJ' : ContDiff ℝ ∞ J') (h1 : ∀ x, J' (J x) = x) (x : E4) :
    Bijective (mfderiv (𝓡 4) (𝓡 4) J x) := by
  rw [mfderiv_eq_fderiv]
  have hinj : Injective (fderiv ℝ J x) := fun v w h => by
    have e : (fderiv ℝ J' (J x)).comp (fderiv ℝ J x) = ContinuousLinearMap.id ℝ E4 := by
      rw [← fderiv_comp x (hJ'.differentiable (by simp) _) (hJ.differentiable (by simp) x),
        show J' ∘ J = id from funext h1, fderiv_id]
    exact (DFunLike.congr_fun e v).symm.trans ((congrArg (fderiv ℝ J' (J x)) h).trans
      (DFunLike.congr_fun e w))
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ J x).toLinearMap)).1 hinj⟩

end FloerLinks.LinkedBall

end
