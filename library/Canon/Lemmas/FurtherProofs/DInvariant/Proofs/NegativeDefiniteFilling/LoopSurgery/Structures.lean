import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Positivity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.Tubes
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.ModelIsotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.TubeFrame

/-!
# Almost complex pairs across a surgery on a loop

A pair on `X` without punctures on the tube about the loop is deformed, on the tube less the loop,
to one which the exchange carries to a structure that extends over the sphere less one point.
Nothing changes away from the tube, in particular at the boundary.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.loopMatrix`: a pair read on the tube about a
  loop.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.exists_pair`: the pair on the
  result. -/

open Set Function Filter Metric Module FurtherProofs.DInvariant.Manifold.CircleSurgery

open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) ∞ X'] {oX' : Manifold.Orientation (𝓡∂ 4) X'}

/-- A map preserving orientation carries an inducing structure to one inducing the orientation. -/
theorem InducesOrientationAt.push {h : X → X'} {x : X} (hh : oX.PreservesAt oX' h x)
    {J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {J' : TangentSpace (𝓡∂ 4) (h x) →L[ℝ] TangentSpace (𝓡∂ 4) (h x)}
    (hJ : ∀ v, J (J v) = -v) (hJ' : ∀ v, J' (J' v) = -v)
    (hc : ∀ v, J' (mfderiv (𝓡∂ 4) (𝓡∂ 4) h x v) = mfderiv (𝓡∂ 4) (𝓡∂ 4) h x (J v))
    (ho : InducesOrientationAt oX x J) : InducesOrientationAt oX' (h x) J' := by
  obtain ⟨A, hA, hAo⟩ := hh
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  obtain ⟨b, h₁, h₃⟩ := exists_quadruple_basis
    (J := (J : TangentSpace (𝓡∂ 4) x →ₗ[ℝ] _)) finrank_euclideanSpace_fin hJ
  have hb : ∀ i, J' (A (b i)) = A (J (b i)) := fun i => by rw [hA, hA, hc]
  rw [inducesOrientationAt_iff hJ' (b.map A)
      (by rw [Basis.map_apply, Basis.map_apply, hb]; exact congrArg A h₁)
      (by rw [Basis.map_apply, Basis.map_apply, hb]; exact congrArg A h₃)]
  have hA' : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) A
      (oX.toFun x) = oX'.toFun (h x) :=
    (congrArg (fun f => f (_root_.Orientation.map _ A (oX.toFun x)))
      (show _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 4) (h x))
          (finCongr rfl : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) ≃ _) = Equiv.refl _ by
        rw [finCongr_refl, _root_.Orientation.reindex_refl])).symm.trans hAo
  rw [← hA', ← ho b h₁ h₃, ← Basis.orientation_map]
  congr 1

/-- The structure of a pair is continuous off its punctures. -/
theorem AlmostComplexPair.continuousAt_J_bundle [T2Space X] (S : AlmostComplexPair oX)
    {p : TangentBundle (𝓡∂ 4) X} (hp : p.1 ∉ S.punctures) :
    ContinuousAt (fun q : TangentBundle (𝓡∂ 4) X =>
      (⟨q.1, S.J q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X)) p := by
  have hO : IsOpen (Bundle.TotalSpace.proj ⁻¹' (S.punctures : Set X)ᶜ :
      Set (TangentBundle (𝓡∂ 4) X)) :=
    S.punctures.finite_toSet.isClosed.isOpen_compl.preimage (FiberBundle.continuous_proj _ _)
  have h := (S.isAlmostComplex.1 (0, p) ⟨left_mem_Icc.2 zero_le_one, hp⟩).comp
    (f := fun q : TangentBundle (𝓡∂ 4) X => ((0 : ℝ), q))
    (Continuous.prodMk_right 0).continuousWithinAt
    (show MapsTo _ (Bundle.TotalSpace.proj ⁻¹' (S.punctures : Set X)ᶜ) _ from
      fun q hq => ⟨left_mem_Icc.2 zero_le_one, hq⟩)
  exact h.continuousAt (hO.mem_nhds hp)

namespace LoopSurgery

open _root_.FloerAnalysis.LoopSurgery

/-- The structure of a pair read on a tube about a loop. -/
def loopMatrix (T : LoopModel → X) (S : AlmostComplexPair oX) (p : LoopModel) :
    TubeVector →L[ℝ] TubeVector :=
  (loopRead T (T p)).comp ((S.J (T p)).comp (loopLift T (T p)))

variable {T : LoopModel → X} {F : BeltModel → X'} {h : X → X'}

/-- The structure read on the tube is continuous. -/
theorem IsLoopTube.continuous_loopMatrix [T2Space X] (hT : IsLoopTube oX T)
    (S : AlmostComplexPair oX) (hP : ∀ p ∈ S.punctures, p ∉ range T) :
    Continuous (loopMatrix T S) := by
  refine continuous_clm_apply.2 fun w => continuous_iff_continuousAt.2 fun p => ?_
  have hS : T p ∉ S.punctures := fun hc => hP _ hc (mem_range_self p)
  exact ContinuousAt.comp_of_eq (g := fun q : TangentBundle (𝓡∂ 4) X => loopRead T q.1 q.2)
    (hT.continuousAt_loopRead
      (p := (⟨T p, S.J (T p) (loopLift T (T p) w)⟩ : TangentBundle (𝓡∂ 4) X)) (mem_range_self p))
    (ContinuousAt.comp_of_eq
      (S.continuousAt_J_bundle
        (p := (⟨T p, loopLift T (T p) w⟩ : TangentBundle (𝓡∂ 4) X)) hS)
      (hT.continuousAt_loopLift hT.isOpenEmbedding.continuous.continuousAt continuousAt_const
        (mem_range_self p)) rfl) rfl

/-- The structure read on the tube squares to `-1`. -/
theorem IsLoopTube.loopMatrix_sq (hT : IsLoopTube oX T)
    (S : AlmostComplexPair oX) (hP : ∀ p ∈ S.punctures, p ∉ range T) (p : LoopModel)
    (w : TubeVector) : loopMatrix T S p (loopMatrix T S p w) = -w := by
  have hS : T p ∉ S.punctures := fun hc => hP _ hc (mem_range_self p)
  simp only [loopMatrix, ContinuousLinearMap.comp_apply,
    hT.loopLift_loopRead (mem_range_self p)]
  rw [(S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ hS).1, map_neg,
    hT.loopRead_loopLift (mem_range_self p)]

/-- The structure read on the tube is positive. -/
theorem IsLoopTube.isPositiveTubeMap_loopMatrix (hT : IsLoopTube oX T)
    (S : AlmostComplexPair oX) (hP : ∀ p ∈ S.punctures, p ∉ range T) (p : LoopModel) :
    IsPositiveTubeMap (loopMatrix T S p) := by
  intro v w
  have hy := mem_range_self (f := T) p
  obtain ⟨hsq, hor⟩ := S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (T p)
    (show T p ∉ S.punctures from fun hc => hP _ hc hy)
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) (T p)) :=
    inferInstanceAs (FiniteDimensional ℝ Vec4)
  obtain ⟨q, hq1, hq3⟩ := exists_quadruple_basis
    (J := (S.J (T p) : TangentSpace (𝓡∂ 4) (T p) →ₗ[ℝ] _)) finrank_euclideanSpace_fin hsq
  obtain ⟨b, hb, hbo⟩ := hT.loopLift_orientation p
  let L : TubeVector ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) (T p) := LinearEquiv.ofLinearMap
    (loopLift T (T p)).toLinearMap (loopRead T (T p)).toLinearMap
    (LinearMap.ext fun u => hT.loopLift_loopRead hy u)
    (LinearMap.ext fun u => hT.loopRead_loopLift hy u)
  have hbL : b = tubeBasis.map L := Basis.eq_of_apply_eq fun i => (hb i).trans rfl
  have hdet : tubeBasis.det ![v, loopMatrix T S p v, w, loopMatrix T S p w] =
      b.det ![L v, S.J (T p) (L v), L w, S.J (T p) (L w)] := by
    rw [hbL, Basis.det_map]
    congr 1
    funext i
    fin_cases i
    exacts [(L.symm_apply_apply v).symm, rfl, (L.symm_apply_apply w).symm, rfl]
  have hbq : 0 < b.det q := by
    have := (Basis.orientation_eq_iff_det_pos _ _).1 (hbo.trans (hor q hq1 hq3).symm)
    rw [Basis.det_reindex] at this
    refine this.trans_eq ?_
    congr 1
    funext i
    simp
  have hq0 := det_quadruple_nonneg (J := (S.J (T p) : TangentSpace (𝓡∂ 4) (T p) →ₗ[ℝ] _))
    hsq q hq1 hq3 (L v) (L w)
  rw [hdet, show (b.det : (Fin 4 → _) → ℝ) = fun u => b.det q * q.det u from funext fun u => ?_]
  · exact mul_nonneg hbq.le hq0
  · exact (DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det q b.det) u).trans (by simp)

/-- The coordinates of the exchanged point. -/
theorem IsLoopExchange.beltCoords_map (e : IsLoopExchange oX oX' T F h) {p : LoopModel}
    (hp : p.1 ≠ 0) :
    beltCoords F (h (T p)) = (‖p.1‖⁻¹ • p.1, ‖p.1‖ • circleVector p.2) := by
  rw [e.map_tube p hp, e.beltTube.beltCoords_apply]
  exact Prod.ext (Schoenflies.coe_sphereRetraction hp) rfl

/-- The inverse of an exchange off the sphere. -/
def exchangeBack [Nonempty X] (T : LoopModel → X) (h : X → X') : X' → X :=
  invFunOn h (loopCore T)ᶜ

/-- The inverse goes off the loop. -/
theorem IsLoopExchange.exchangeBack_spec [Nonempty X] (e : IsLoopExchange oX oX' T F h) {y : X'}
    (hy : y ∉ beltCore F) :
    exchangeBack T h y ∉ loopCore T ∧ h (exchangeBack T h y) = y :=
  invFunOn_pos (e.image_eq.symm.subset hy)

/-- The inverse is smooth off the sphere, and its differential inverts that of the exchange. -/
theorem IsLoopExchange.exchangeBack_smooth [T2Space X] [Nonempty X]
    (e : IsLoopExchange oX oX' T F h) {y : X'} (hy : y ∉ beltCore F) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (exchangeBack T h) y ∧
      ∀ v : Vec4, (mfderiv (𝓡∂ 4) (𝓡∂ 4) (exchangeBack T h) y
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) h (exchangeBack T h y) v) : Vec4) = v := by
  obtain ⟨hx, hxy⟩ := e.exchangeBack_spec hy
  set x := exchangeBack T h y with hxdef
  have hL := e.isLocalDiffeomorphAt x hx
  have hA : IsOpen (loopCore T)ᶜ := e.loopTube.isClosed_core.isOpen_compl
  have hLx : hL.localInverse (h x) = x := hL.localInverse_left_inv hL.localInverse_mem_target
  have hev : exchangeBack T h =ᶠ[𝓝 (h x)] hL.localInverse := by
    filter_upwards [hL.localInverse.open_source.mem_nhds hL.localInverse_mem_source,
      hL.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
        (hA.mem_nhds (show hL.localInverse (h x) ∈ (loopCore T)ᶜ from hLx.symm ▸ hx))]
      with z hz hzc
    have hr : h (hL.localInverse z) = z := hL.localInverse_right_inv hz
    exact e.injOn (invFunOn_mem (f := h) ⟨_, hzc, hr⟩) hzc
      ((invFunOn_eq (f := h) ⟨_, hzc, hr⟩).trans hr.symm)
  have hs : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (exchangeBack T h) (h x) :=
    hL.localInverse_contMDiffAt.congr_of_eventuallyEq hev
  refine ⟨hxy ▸ hs, fun v => ?_⟩
  have hd : mfderiv (𝓡∂ 4) (𝓡∂ 4) (exchangeBack T h ∘ h) x v = v := by
    have h1 : exchangeBack T h ∘ h =ᶠ[𝓝 x] id :=
      eventually_of_mem (hA.mem_nhds hx) fun z hz => e.injOn.leftInvOn_invFunOn hz
    rw [h1.mfderiv_eq, mfderiv_id]
    rfl
  rw [mfderiv_comp x (hs.mdifferentiableAt (by simp))
    (hL.contMDiffAt.mdifferentiableAt (by simp))] at hd
  exact (congrArg (fun z : X' => (mfderiv (𝓡∂ 4) (𝓡∂ 4) (exchangeBack T h) z
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) h x v) : Vec4)) hxy).symm.trans hd

/-- **The structure of a pair goes across the surgery.**  There are a pair on the result and an
isotopy, over the complement of the loop and the punctures, from the given structure to the
pull-back of the new one, which is stationary off the tube. -/
theorem IsLoopExchange.exists_pair [T2Space X] [CompactSpace X] [T2Space X']
    (e : IsLoopExchange oX oX' T F h) (S : AlmostComplexPair oX)
    (hP : ∀ p ∈ S.punctures, p ∉ range T) :
    ∃ (S' : AlmostComplexPair oX')
      (H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x),
      IsAlmostComplexFamilyOn oX (loopCore T ∪ ↑S.punctures)ᶜ H ∧
      (∀ x ∈ (loopCore T ∪ ↑S.punctures)ᶜ, h x ∉ S'.punctures ∧ H 0 x = S.J x ∧
        ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) h x (H 1 x v) =
          S'.J (h x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h x v)) ∧
      ∀ x ∉ range T, ∀ t, H t x = S.J x := by
  classical
  have hT := e.loopTube
  have hF := e.beltTube
  have : Nonempty X := ⟨T (0, 1)⟩
  have : Nonempty LoopModel := ⟨(0, 1)⟩
  obtain ⟨e₀, he, K, hK, hKsq, hK0, hK2, hK1⟩ := exists_collapsedIsotopy
    (hT.continuous_loopMatrix S hP) (hT.loopMatrix_sq S hP)
    (hT.isPositiveTubeMap_loopMatrix S hP)
  -- the time is cut off to the unit interval
  let τ : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  let H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun t x =>
    if x ∈ range T then (loopLift T x).comp ((K (τ t) (invFun T x)).comp (loopRead T x))
    else S.J x
  have hH_tube : ∀ t p v, H t (T p) v = loopLift T (T p) (K (τ t) p (loopRead T (T p) v)) :=
    fun t p v => by
    simp only [H, if_pos (mem_range_self p), ContinuousLinearMap.comp_apply,
      leftInverse_invFun hT.injective p]
  have hH_off : ∀ x ∉ range T, ∀ t, H t x = S.J x := fun x hx t => if_neg hx
  let C : Set X := T '' {p | ‖p.1‖ ≤ 2}
  have hC : IsClosed C := by
    refine (IsCompact.image ?_ hT.isOpenEmbedding.continuous).isClosed
    rw [show {p : LoopModel | ‖p.1‖ ≤ 2} = closedBall (0 : Vec3) 2 ×ˢ univ from by ext p; simp]
    exact (isCompact_closedBall _ _).prod isCompact_univ
  have hH_far : ∀ x ∉ C, ∀ t, H t x = S.J x := fun x hx t => by
    by_cases hxT : x ∈ range T
    · obtain ⟨p, rfl⟩ := hxT
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hH_tube, hK2 _ _ (le_of_lt (not_le.1 fun hp => hx ⟨p, hp, rfl⟩)), loopMatrix,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hT.loopLift_loopRead (mem_range_self p), hT.loopLift_loopRead (mem_range_self p)]
    · exact hH_off x hxT t
  set U : Set X := (loopCore T ∪ ↑S.punctures)ᶜ with hU
  have hUmem : ∀ {x}, x ∈ U → x ∉ loopCore T ∧ x ∉ S.punctures := fun hx =>
    ⟨fun hc => hx (Or.inl hc), fun hc => hx (Or.inr hc)⟩
  have hne : ∀ {p}, T p ∈ U → p.1 ≠ 0 := fun hx hp => (hUmem hx).1 (hT.mem_core_iff.2 hp)
  have hH_sq : ∀ t, ∀ x ∈ U, ∀ v, H t x (H t x v) = -v := fun t x hx v => by
    by_cases hxT : x ∈ range T
    · obtain ⟨p, rfl⟩ := hxT
      rw [hH_tube, hH_tube, hT.loopRead_loopLift (mem_range_self p),
        hKsq _ (hτ t) p (hne hx), map_neg, hT.loopLift_loopRead (mem_range_self p)]
    · rw [hH_off x hxT]
      exact (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x (hUmem hx).2).1 v
  have hH_zero : ∀ x ∈ U, H 0 x = S.J x := fun x hx => by
    by_cases hxT : x ∈ range T
    · obtain ⟨p, rfl⟩ := hxT
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hH_tube, show τ 0 = 0 by simp [τ], hK0 p (hne hx), loopMatrix,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hT.loopLift_loopRead (mem_range_self p), hT.loopLift_loopRead (mem_range_self p)]
    · exact hH_off x hxT 0
  let Φ : ℝ × TangentBundle (𝓡∂ 4) X → TangentBundle (𝓡∂ 4) X := fun q =>
    ⟨q.2.1, H q.1 q.2.1 q.2.2⟩
  have hΦ : ∀ q : ℝ × TangentBundle (𝓡∂ 4) X, q.2.1 ∈ U → ContinuousAt Φ q := by
    rintro ⟨t₀, ⟨x₀, v₀⟩⟩ hx
    have hb : ContinuousAt (fun q : ℝ × TangentBundle (𝓡∂ 4) X => q.2.1)
        (t₀, ⟨x₀, v₀⟩) :=
      ((FiberBundle.continuous_proj _ _).comp continuous_snd).continuousAt
    by_cases hxT : x₀ ∈ range T
    · obtain ⟨p, rfl⟩ := hxT
      have hinv : ContinuousAt (invFun T) (T p) :=
        (contMDiffAt_invFun hT.isLocalDiffeomorph hT.injective p).continuousAt
      have hKc : ContinuousAt (fun q : ℝ × LoopModel => K (τ q.1) q.2) (t₀, p) := by
        have hτc : Continuous τ := continuous_subtype_val.comp continuous_projIcc
        have h1 : ContinuousOn (fun q : ℝ × LoopModel => K (τ q.1) q.2)
            (univ ×ˢ {p | p.1 ≠ 0}) :=
          hK.comp ((hτc.comp continuous_fst).prodMk continuous_snd).continuousOn
            fun q hq => ⟨hτ q.1, hq.2⟩
        exact h1.continuousAt ((isOpen_univ.prod
          (isOpen_ne_fun continuous_fst continuous_const)).mem_nhds ⟨trivial, hne hx⟩)
      have hw : ContinuousAt (fun q : ℝ × TangentBundle (𝓡∂ 4) X =>
          K (τ q.1) (invFun T q.2.1) (loopRead T q.2.1 q.2.2)) (t₀, ⟨T p, v₀⟩) :=
        (ContinuousAt.comp_of_eq hKc (continuousAt_fst.prodMk (hinv.comp_of_eq hb rfl))
          (Prod.ext rfl (leftInverse_invFun hT.injective p))).clm_apply
          (ContinuousAt.comp_of_eq (g := fun q : TangentBundle (𝓡∂ 4) X => loopRead T q.1 q.2)
            (hT.continuousAt_loopRead (p := (⟨T p, v₀⟩ : TangentBundle (𝓡∂ 4) X))
              (mem_range_self p)) continuousAt_snd rfl)
      refine (hT.continuousAt_loopLift hb hw (mem_range_self p)).congr ?_
      filter_upwards [hb.preimage_mem_nhds
        (hT.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p))] with q hq
      simp only [Φ, H, if_pos (show q.2.1 ∈ range T from hq), ContinuousLinearMap.comp_apply]
    · refine (ContinuousAt.comp_of_eq (S.continuousAt_J_bundle
        (p := (⟨x₀, v₀⟩ : TangentBundle (𝓡∂ 4) X)) (hUmem hx).2) continuousAt_snd rfl).congr ?_
      filter_upwards [hb.preimage_mem_nhds (hC.isOpen_compl.mem_nhds
        fun hc => hxT (image_subset_range _ _ hc))] with q hq
      exact congrArg (fun L => (⟨q.2.1, L q.2.2⟩ : TangentBundle (𝓡∂ 4) X))
        (hH_far q.2.1 hq q.1).symm
  have hH_or : ∀ t, ∀ x ∈ U, InducesOrientationAt oX x (H t x) := fun t x hx =>
    inducesOrientationAt_of_preconnected (b := fun _ : ℝ => x) (J := fun s => H s x) (z₀ := 0)
      continuous_const (fun s => hH_sq s x hx)
      (fun f s hf => ContinuousAt.comp_of_eq (g := Φ) (hΦ (s, ⟨x, f s⟩) hx)
        (continuousAt_id.prodMk hf) rfl)
      (by
        rw [hH_zero x hx]
        exact (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x (hUmem hx).2).2) t
  have hfam : IsAlmostComplexFamilyOn oX U H :=
    ⟨fun q hq => (hΦ q hq.2).continuousWithinAt,
      fun t _ x hx => ⟨hH_sq t x hx, hH_or t x hx⟩⟩
  -- the side of the sphere
  let g := exchangeBack T h
  let s₀ : sphere (0 : Vec3) 1 := ⟨e₀, mem_sphere_zero_iff_norm.2 he⟩
  let P' : Finset X' := insert (F (s₀, 0)) (S.punctures.image h)
  let W : Set X' := F '' {q | ‖q.2‖ < 1}
  let dh : X → (Vec4 →L[ℝ] Vec4) := fun x => mfderiv (𝓡∂ 4) (𝓡∂ 4) h x
  let dg : X' → (Vec4 →L[ℝ] Vec4) := fun y => mfderiv (𝓡∂ 4) (𝓡∂ 4) g y
  let H₁ : X → (Vec4 →L[ℝ] Vec4) := fun x => H 1 x
  let pushed : ∀ y : X', TangentSpace (𝓡∂ 4) y →L[ℝ] TangentSpace (𝓡∂ 4) y := fun y =>
    (dh (g y)).comp ((H₁ (g y)).comp (dg y))
  let belt : ∀ y : X', TangentSpace (𝓡∂ 4) y →L[ℝ] TangentSpace (𝓡∂ 4) y := fun y =>
    (beltLift F y).comp ((beltStructure e₀ (beltCoords F y)).comp (beltRead F y))
  let J' : ∀ y : X', TangentSpace (𝓡∂ 4) y →L[ℝ] TangentSpace (𝓡∂ 4) y := fun y =>
    if y ∈ P' then 0 else if y ∈ W then belt y else pushed y
  have hcore : ∀ {y}, y ∈ beltCore F → y ∈ W := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, by simp [show q.2 = 0 from hq], rfl⟩
  have hmemP' : ∀ x ∈ U, h x ∉ P' := fun x hx hc => by
    rcases Finset.mem_insert.1 hc with hc | hc
    · exact (e.image_eq.subset (mem_image_of_mem h (hUmem hx).1))
        (hc ▸ ⟨(s₀, 0), rfl, rfl⟩)
    · obtain ⟨p, hp, hpx⟩ := Finset.mem_image.1 hc
      have hpc : p ∉ loopCore T := fun hc' => hP p hp (image_subset_range _ _ hc')
      exact (hUmem hx).2 (e.injOn hpc (hUmem hx).1 hpx ▸ hp)
  have hg : ∀ x ∈ U, g (h x) = x := fun x hx => e.injOn.leftInvOn_invFunOn (hUmem hx).1
  have hdg : ∀ x ∈ U, ∀ v : Vec4, dg (h x) (dh x v) = v := fun x hx v => by
    have h2 := (e.exchangeBack_smooth (e.image_eq.subset (mem_image_of_mem h (hUmem hx).1))).2 v
    change dg (h x) (dh (g (h x)) v) = v at h2
    rwa [hg x hx] at h2
  have hpush : ∀ x ∈ U, ∀ v : Vec4, pushed (h x) (dh x v) = dh x (H₁ x v) := fun x hx v => by
    show dh (g (h x)) (H₁ (g (h x)) (dg (h x) (dh x v))) = _
    rw [hdg x hx, hg x hx]
  have hsurj : ∀ x ∈ U, Surjective (dh x) := fun x hx =>
    ((e.isLocalDiffeomorphAt x (hUmem hx).1).mfderivToContinuousLinearEquiv (by simp)).surjective
  -- where the exchanged point is close to the sphere the two formulas agree
  have hagree : ∀ x ∈ U, h x ∈ W → belt (h x) = pushed (h x) := by
    intro x hx hxW
    obtain ⟨q, hq, hqx⟩ := hxW
    have hq0 : q.2 ≠ 0 := fun h0 =>
      e.image_eq.subset (mem_image_of_mem h (hUmem hx).1) ⟨q, h0, hqx⟩
    set p := BordismB.SphereDiscModel.exchangeInv q
    have hp : p.1 ≠ 0 := BordismB.SphereDiscModel.exchangeInv_fst_ne hq0
    obtain rfl : T p = x := by
      refine e.injOn (fun hc => hp (hT.mem_core_iff.1 hc)) (hUmem hx).1 ?_
      rw [e.map_tube p hp, BordismB.SphereDiscModel.exchange_exchangeInv hq0, hqx]
    have hr : ‖p.1‖ < 1 := by
      rw [BordismB.SphereDiscModel.norm_exchangeInv_fst]
      exact hq
    refine ContinuousLinearMap.ext fun u => ?_
    obtain ⟨v, rfl⟩ := hsurj _ hx u
    have hy : h (T p) ∈ range F := ⟨q, hqx⟩
    refine Eq.trans ?_ (hpush _ hx v).symm
    rw [show dh (T p) (H₁ (T p) v) = mfderiv (𝓡∂ 4) (𝓡∂ 4) h (T p) (H 1 (T p) v) from rfl,
      ← hF.beltLift_beltRead hy (mfderiv (𝓡∂ 4) (𝓡∂ 4) h (T p) (H 1 (T p) v)),
      e.beltRead_mfderiv hp,
      show (H 1 (T p) v : Vec4) = loopLift T (T p) (K (τ 1) p (loopRead T (T p) v)) from
        hH_tube 1 p v,
      hT.loopRead_loopLift (mem_range_self p),
      show τ 1 = 1 by simp [τ], hK1 p hp hr,
      ← beltStructure_polarDiff (u := ‖p.1‖⁻¹ • p.1) (norm_smul_inv_norm (𝕜 := ℝ) hp)
        (norm_circleVector p.2)
        (norm_pos_iff.2 hp), ← e.beltCoords_map hp]
    exact congrArg (fun w => beltLift F (h (T p)) (beltStructure e₀ (beltCoords F (h (T p))) w))
      (e.beltRead_mfderiv hp v)
  have hJ'_push : ∀ x ∈ U, J' (h x) = pushed (h x) := fun x hx => by
    by_cases hxW : h x ∈ W
    · simp only [J', if_neg (hmemP' x hx), if_pos hxW, hagree x hx hxW]
    · simp only [J', if_neg (hmemP' x hx), if_neg hxW]
  have hback : ∀ y, y ∉ P' → y ∉ beltCore F → g y ∈ U ∧ h (g y) = y := fun y hy hyc => by
    obtain ⟨h1, h2⟩ := e.exchangeBack_spec hyc
    refine ⟨fun hc => hc.elim h1 fun hc => hy ?_, h2⟩
    rw [← h2]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hc)
  have hden : ∀ y ∈ W, y ∉ P' → tiltDen e₀ (‖(beltCoords F y).2‖ ^ 2) (beltCoords F y).1 ≠ 0 := by
    rintro _ ⟨q, -, rfl⟩ hy
    refine (tiltDen_pos he (hF.norm_beltCoords_fst (mem_range_self q)) (sq_nonneg _) ?_).ne'
    rw [hF.beltCoords_apply]
    by_contra! hcon
    exact hy (Finset.mem_insert.2 (Or.inl (congrArg F (Prod.ext (Subtype.ext hcon.2)
      (by simpa using hcon.1)))))
  let Φ' : TangentBundle (𝓡∂ 4) X' → TangentBundle (𝓡∂ 4) X' := fun p => ⟨p.1, J' p.1 p.2⟩
  let J'E : X' → (Vec4 →L[ℝ] Vec4) := J'
  have hP'c : IsOpen ((P' : Set X')ᶜ) := P'.finite_toSet.isClosed.isOpen_compl
  have hproj : Continuous fun p : TangentBundle (𝓡∂ 4) X' => p.1 := FiberBundle.continuous_proj _ _
  have hΦ' : ∀ p : TangentBundle (𝓡∂ 4) X', p.1 ∉ P' → ContinuousAt Φ' p := by
    rintro ⟨y, v⟩ hy
    by_cases hyW : y ∈ W
    · have hWo : IsOpen W :=
        hF.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
      have hyF : y ∈ range F := image_subset_range _ _ hyW
      have hK' : ContinuousAt (fun q : (Vec3 × Vec2) × (Vec3 × Vec2) => beltStructure e₀ q.1 q.2)
          (beltCoords F y, beltRead F y v) := by
        refine (continuousOn_beltStructure e₀).continuousAt (IsOpen.mem_nhds ?_ (hden y hyW hy))
        exact isOpen_ne_fun (by unfold tiltDen; fun_prop) continuous_const
      refine (hF.continuousAt_beltLift (y := fun p : TangentBundle (𝓡∂ 4) X' => p.1)
        (z₀ := ⟨y, v⟩) hproj.continuousAt
        (ContinuousAt.comp_of_eq hK' (hF.continuousAt_beltRead
          (p := (⟨y, v⟩ : TangentBundle (𝓡∂ 4) X')) hyF) rfl) hyF).congr ?_
      filter_upwards [hproj.continuousAt.preimage_mem_nhds
        ((hWo.inter hP'c).mem_nhds ⟨hyW, hy⟩)] with p hp
      show _ = (⟨p.1, J' p.1 p.2⟩ : TangentBundle (𝓡∂ 4) X')
      simp only [J', if_neg (show p.1 ∉ P' from hp.2), if_pos hp.1]
      rfl
    · have hyc : y ∉ beltCore F := fun hc => hyW (hcore hc)
      obtain ⟨hgU, hgy⟩ := hback y hy hyc
      have h1 := continuousAt_tangentMap hF.isOpen_compl_core
        (fun z hz => (e.exchangeBack_smooth hz).1.of_le (by simp))
        (p := (⟨y, v⟩ : TangentBundle (𝓡∂ 4) X')) hyc
      have h2 : ContinuousAt (fun p : TangentBundle (𝓡∂ 4) X' =>
          Φ (1, tangentMap (𝓡∂ 4) (𝓡∂ 4) g p)) ⟨y, v⟩ :=
        ContinuousAt.comp_of_eq (hΦ (1, ⟨g y, dg y v⟩) hgU) (continuousAt_const.prodMk h1) rfl
      have h3 := ContinuousAt.comp_of_eq (g := tangentMap (𝓡∂ 4) (𝓡∂ 4) h)
        (continuousAt_tangentMap hT.isClosed_core.isOpen_compl
          (fun z hz => (e.isLocalDiffeomorphAt z hz).contMDiffAt.of_le (by simp))
          (p := Φ (1, ⟨g y, dg y v⟩)) (hUmem hgU).1) h2 rfl
      refine h3.congr ?_
      filter_upwards [hproj.continuousAt.preimage_mem_nhds
        ((hF.isOpen_compl_core.inter hP'c).mem_nhds ⟨hyc, hy⟩)] with p hp
      obtain ⟨hU', hgy'⟩ := hback p.1 hp.2 hp.1
      refine tangentBundle_mk_eq hgy' ?_
      show dh (g p.1) (H₁ (g p.1) (dg p.1 p.2)) = J'E p.1 p.2
      rw [← congrArg J'E hgy', show J'E (h (g p.1)) = pushed (h (g p.1)) from hJ'_push _ hU']
      show _ = dh (g (h (g p.1))) (H₁ (g (h (g p.1))) (dg (h (g p.1)) p.2))
      rw [hgy']
  have hJ'_sq : ∀ y, y ∉ P' → ∀ v, J' y (J' y v) = -v := by
    intro y hy v
    by_cases hyW : y ∈ W
    · have hyF : y ∈ range F := image_subset_range _ _ hyW
      have hu := hF.norm_beltCoords_fst hyF
      have hz : (beltCoords F y).2 ≠ 0 ∨ (beltCoords F y).1 ≠ e₀ := by
        by_contra! hcon
        refine hden y hyW hy ?_
        simp [tiltDen, hcon.1, hcon.2, he]
      simp only [J', if_neg hy, if_pos hyW, belt, ContinuousLinearMap.comp_apply]
      rw [hF.beltRead_beltLift hyF (inner_beltStructure hu _ _),
        show beltCoords F y = ((beltCoords F y).1, (beltCoords F y).2) from rfl,
        beltStructure_sq he hu hz (hF.inner_beltRead hyF v), map_neg, hF.beltLift_beltRead hyF]
    · obtain ⟨hU', hgy⟩ := hback y hy fun hc => hyW (hcore hc)
      have key : ∀ u : Vec4, J' y (dh (g y) u) = dh (g y) (H₁ (g y) u) := fun u => by
        have hp := hpush _ hU' u
        rw [← hJ'_push _ hU'] at hp
        change J'E (h (g y)) (dh (g y) u) = _ at hp
        rwa [congrArg J'E hgy] at hp
      obtain ⟨u, hu⟩ := hsurj _ hU' v
      rw [← hu]
      refine (congrArg (J' y) (key u)).trans ((key _).trans ?_)
      rw [show H₁ (g y) (H₁ (g y) u) = -u from hH_sq 1 _ hU' u, map_neg]
      rfl
  have hor_push : ∀ x ∈ U, InducesOrientationAt oX' (h x) (J' (h x)) := fun x hx => by
    refine (hH_or 1 x hx).push (e.preservesAt x (hUmem hx).1) (hH_sq 1 x hx)
      (hJ'_sq _ (hmemP' x hx)) fun v => ?_
    rw [hJ'_push x hx]
    exact hpush x hx v
  have hor_out : ∀ y, y ∉ P' → y ∉ beltCore F → InducesOrientationAt oX' y (J' y) :=
    fun y hy hyc => by
    obtain ⟨hU', hgy⟩ := hback y hy hyc
    have := hor_push _ hU'
    rwa [hgy] at this
  have hor : ∀ y, y ∉ P' → InducesOrientationAt oX' y (J' y) := by
    intro y hy
    by_cases hyc : y ∈ beltCore F
    · obtain ⟨⟨u, z⟩, hz, rfl⟩ := hyc
      obtain rfl : z = 0 := hz
      let z₀ : Vec2 := EuclideanSpace.single 0 (1 / 2)
      have hb : Continuous fun s : ℝ => F (u, τ s • z₀) :=
        hF.isOpenEmbedding.continuous.comp (continuous_const.prodMk
          ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const))
      have hPs : ∀ s, F (u, τ s • z₀) ∉ P' := fun s hc => by
        rcases Finset.mem_insert.1 hc with hc | hc
        · obtain ⟨rfl, hs⟩ := Prod.mk.injEq _ _ _ _ ▸ hF.injective hc
          exact hy (Finset.mem_insert_self _ _)
        · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 hc
          have hpc : p ∉ loopCore T := fun hc' => hP p hp (image_subset_range _ _ hc')
          by_cases hs : τ s • z₀ = 0
          · exact e.image_eq.subset (mem_image_of_mem h hpc) ⟨_, hs, hpe.symm⟩
          · refine hP p hp ⟨BordismB.SphereDiscModel.exchangeInv (u, τ s • z₀), ?_⟩
            have hne' := BordismB.SphereDiscModel.exchangeInv_fst_ne (q := (u, τ s • z₀)) hs
            exact e.injOn (fun hc' => hne' (hT.mem_core_iff.1 hc')) hpc
              (by rw [e.map_tube _ hne', BordismB.SphereDiscModel.exchange_exchangeInv hs, hpe])
      have hfin := inducesOrientationAt_of_preconnected (oX := oX')
        (b := fun s : ℝ => F (u, τ s • z₀)) (J := fun s => J' (F (u, τ s • z₀))) (z₀ := 1) hb
        (fun s => hJ'_sq _ (hPs s))
        (fun f s hf => ContinuousAt.comp_of_eq (g := Φ') (hΦ' ⟨_, f s⟩ (hPs s)) hf rfl)
        (hor_out _ (hPs 1) fun ⟨q, hq, hqe⟩ => by
          have h1 := congrArg Prod.snd (hF.injective hqe)
          rw [show q.2 = 0 from hq] at h1
          simpa [z₀, τ] using congrArg norm h1) 0
      rw [show τ 0 = 0 by simp [τ], zero_smul] at hfin
      exact hfin
    · exact hor_out y hy hyc
  refine ⟨⟨P', fun p hp => ?_, J', fun p hp => if_pos hp,
    fun q hq => ((hΦ' q.2 hq.2).comp continuousAt_snd).continuousWithinAt,
    fun t _ y hy => ⟨hJ'_sq y hy, hor y hy⟩⟩, H, hfam, fun x hx => ⟨hmemP' x hx, hH_zero x hx,
      fun v => ?_⟩, hH_off⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hF.isInteriorPoint _
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      exact (e.isInteriorPoint_iff fun hc => hP x hx (image_subset_range _ _ hc)).1
        (S.isInterior x hx)
  · show dh x (H₁ x v) = J' (h x) (dh x v)
    rw [hJ'_push x hx]
    exact (hpush x hx v).symm

end LoopSurgery

end FurtherProofs.DInvariant.FloerAnalysis
