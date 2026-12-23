/-
Frames of a hyperbolic manifold seen through the developing map.
-/
import Canon.Hyperbolic.DevelopedFrame
import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.SpinTorsor
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Developed frames

For a developing pair whose developing map is an immersion, the differential of the developing
map at a point `q` of the universal covering identifies the tangent space of the manifold at the
projection of `q` with `ℂ × ℝ`.

* `Hyperbolic.DevelopingPair.developedFrame_smul`: it intertwines a covering transformation with
  the differential of its holonomy.
* `Hyperbolic.DevelopingPair.pullVector`: the inverse identification, continuous in the point
  and the vector.
* `Hyperbolic.DevelopingPair.continuous_developedFrame`: the developed vectors of a frame depend
  continuously on the point and the frame.
* `Hyperbolic.DevelopingPair.exists_developedFrame_eq`: the tuples of vectors of the orientation
  of developed positive frames are developed positive frames.
-/

open Filter Topology
open scoped Manifold MatrixGroups
open Module Manifold

noncomputable section

namespace Hyperbolic

namespace DevelopingPair

open UpperHalfSpace OrientedFrameBundle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {o : Manifold.Orientation I X}
  {P : DevelopingPair e}

omit [IsManifold I 1 X] [ChartedSpace H X] in
/-- At the projection of `q` the developed map is the developing map at `q`. -/
theorem developedMap_proj (P : DevelopingPair e) (q : E) :
    P.developedMap q (e.symm (Quotient.mk _ q)) = coords (P.dev q) := by
  unfold developedMap
  exact congrArg (fun q' => coords (P.dev q'))
    (P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self
      (x := q))

omit [IsManifold I 1 X] [ChartedSpace H X] in
/-- The developed maps of two nearby points agree near the projection of the second. -/
theorem eventually_developedMap_eventuallyEq (P : DevelopingPair e) (q : E) :
    ∀ᶠ q' in 𝓝 q,
      P.developedMap q' =ᶠ[𝓝 (e.symm (Quotient.mk _ q'))] P.developedMap q := by
  set hl := P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph with hl_def
  filter_upwards [(hl.localInverseAt q).open_target.mem_nhds hl.self_mem_localInverseAt_target]
    with q' hq'
  have hsrc : e.symm (Quotient.mk _ q') ∈ (hl.localInverseAt q).source := by
    have h := (hl.localInverseAt q).map_target hq'
    rwa [hl.localInverseAt_symm] at h
  have hval : hl.localInverseAt q (e.symm (Quotient.mk _ q')) = q' := by
    have h := (hl.localInverseAt q).right_inv hq'
    rwa [hl.localInverseAt_symm] at h
  have hev : ∀ᶠ x in 𝓝 (e.symm (Quotient.mk _ q')),
      x ∈ (hl.localInverseAt q).source ∧ x ∈ (hl.localInverseAt q').source ∧
        hl.localInverseAt q x ∈ (hl.localInverseAt q').target := by
    refine Filter.Eventually.and ((hl.localInverseAt q).open_source.mem_nhds hsrc)
      (Filter.Eventually.and ((hl.localInverseAt q').open_source.mem_nhds
        hl.apply_self_mem_localInverseAt_source) ?_)
    exact ((hl.localInverseAt q).continuousAt hsrc).eventually
      ((hl.localInverseAt q').open_target.mem_nhds
        (by rw [hval]; exact hl.self_mem_localInverseAt_target))
  filter_upwards [hev] with x ⟨hx, hx', hxt⟩
  change coords (P.dev (hl.localInverseAt q' x)) = coords (P.dev (hl.localInverseAt q x))
  congr 2
  refine hl.injOn_localInverseAt_target ((hl.localInverseAt q').map_source hx') hxt ?_
  exact (hl.apply_localInverseAt_of_mem hx').trans (hl.apply_localInverseAt_of_mem hx).symm

omit [IsManifold I 1 X] [ChartedSpace H X] in
/-- The projections of a point and of its image by a covering transformation agree. -/
theorem proj_smul_eq (_P : DevelopingPair e) (γ : Γ) (q : E) :
    e.symm (Quotient.mk _ (γ • q)) = e.symm (Quotient.mk _ q) :=
  congrArg e.symm (Quotient.sound ⟨γ, rfl⟩)

omit [IsManifold I 1 X] [ChartedSpace H X] in
/-- Near the projection of `q` the developed map of `γ • q` is that of `q` followed by the
holonomy of `γ`. -/
theorem developedMap_smul_eventuallyEq (P : DevelopingPair e) (γ : Γ) (q : E) :
    P.developedMap (γ • q) =ᶠ[𝓝 (e.symm (Quotient.mk _ q))]
      coordinateMap (P.hol γ) ∘ P.developedMap q := by
  set hl := P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph with hl_def
  have hact : Continuous fun q' : E => γ • q' :=
    P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul γ
  have hsrc : e.symm (Quotient.mk _ q) ∈ (hl.localInverseAt q).source :=
    hl.apply_self_mem_localInverseAt_source
  have hval : hl.localInverseAt q (e.symm (Quotient.mk _ q)) = q := hl.localInverseAt_apply_self
  have hev : ∀ᶠ x in 𝓝 (e.symm (Quotient.mk _ q)),
      x ∈ (hl.localInverseAt q).source ∧ x ∈ (hl.localInverseAt (γ • q)).source ∧
        γ • hl.localInverseAt q x ∈ (hl.localInverseAt (γ • q)).target := by
    refine Filter.Eventually.and ((hl.localInverseAt q).open_source.mem_nhds hsrc)
      (Filter.Eventually.and ((hl.localInverseAt (γ • q)).open_source.mem_nhds ?_) ?_)
    · rw [← P.proj_smul_eq γ q]
      exact hl.apply_self_mem_localInverseAt_source
    · exact ((hact.continuousAt.comp ((hl.localInverseAt q).continuousAt hsrc))).eventually
        ((hl.localInverseAt (γ • q)).open_target.mem_nhds
          (by rw [Function.comp_apply, hval]; exact hl.self_mem_localInverseAt_target))
  filter_upwards [hev] with x ⟨hx, hx', hxt⟩
  change coords (P.dev (hl.localInverseAt (γ • q) x)) =
    coordinateMap (P.hol γ) (coords (P.dev (hl.localInverseAt q x)))
  rw [coordinateMap_coords, ← P.dev_apply]
  congr 2
  refine hl.injOn_localInverseAt_target ((hl.localInverseAt (γ • q)).map_source hx') hxt ?_
  exact (hl.apply_localInverseAt_of_mem hx').trans
    ((P.proj_smul_eq γ _).trans (hl.apply_localInverseAt_of_mem hx)).symm

/-- A developed vector is the differential of the developed map at the base point of the
frame. -/
theorem developedFrame_eq (P : DevelopingPair e) (q : E) (p : OrientedFrameBundle o)
    (i : Fin (finrank ℝ V)) :
    P.developedFrame q p i =
      mfderiv I 𝓘(ℝ, ℂ × ℝ) (P.developedMap q) p.1.1 (vec p i) := by
  unfold developedFrame
  rw [← totalSpaceMk_vec p i]
  rfl

omit [IsManifold I 1 X] in
/-- The manifold of an immersion into `ℂ × ℝ` has dimension three. -/
theorem IsImmersion.finrank_eq (hP : P.IsImmersion I) (q : E) : finrank ℝ V = 3 := by
  have h := ((hP q).mfderivToContinuousLinearEquiv one_ne_zero).toLinearEquiv.finrank_eq
  refine h.trans ?_
  show finrank ℝ (ℂ × ℝ) = 3
  simp [Complex.finrank_real_complex]

/-- The vector at the projection of `q` whose developed image is `w`. -/
def pullVector (hP : P.IsImmersion I) (x : E × (ℂ × ℝ)) : TangentBundle I X :=
  ⟨e.symm (Quotient.mk _ x.1),
    ((hP x.1).mfderivToContinuousLinearEquiv one_ne_zero).symm x.2⟩

omit [IsManifold I 1 X] in
/-- The differential of the developed map sends a pulled back vector to the given vector. -/
theorem tangentMap_pullVector (hP : P.IsImmersion I) (x : E × (ℂ × ℝ)) :
    tangentMap I 𝓘(ℝ, ℂ × ℝ) (P.developedMap x.1) (pullVector hP x) =
      ⟨P.developedMap x.1 (e.symm (Quotient.mk _ x.1)), x.2⟩ := by
  have h : mfderiv I 𝓘(ℝ, ℂ × ℝ) (P.developedMap x.1) (e.symm (Quotient.mk _ x.1))
      (((hP x.1).mfderivToContinuousLinearEquiv one_ne_zero).symm x.2) = x.2 :=
    ((hP x.1).mfderivToContinuousLinearEquiv one_ne_zero).apply_symm_apply x.2
  exact congrArg (Bundle.TotalSpace.mk _) h

/-- The pulled back vector depends continuously on the point and the vector. -/
theorem continuous_pullVector (hP : P.IsImmersion I) : Continuous (pullVector hP) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨Φ, hΦx, hΦ⟩ := hP x₀.1
  have hnear : ∀ᶠ x : E × (ℂ × ℝ) in 𝓝 x₀,
      e.symm (Quotient.mk _ x.1) ∈ Φ.source ∧
        P.developedMap x.1 =ᶠ[𝓝 (e.symm (Quotient.mk _ x.1))] P.developedMap x₀.1 :=
    continuous_fst.continuousAt.eventually
      ((P.isQuotientCoveringMap_proj.continuous.continuousAt.eventually
        (Φ.open_source.mem_nhds hΦx)).and (P.eventually_developedMap_eventuallyEq x₀.1))
  have hsymm : ContinuousOn (tangentMap 𝓘(ℝ, ℂ × ℝ) I Φ.symm)
      (Bundle.TotalSpace.proj ⁻¹' Φ.target) := by
    refine (Φ.contMDiffOn_invFun.continuousOn_tangentMapWithin le_rfl
      Φ.open_target.uniqueMDiffOn).congr fun y hy => ?_
    exact (tangentMapWithin_eq_tangentMap (Φ.open_target.uniqueMDiffOn y.1 hy)
      ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)).mdifferentiableAt
        one_ne_zero)).symm
  have hmk : Continuous fun x : E × (ℂ × ℝ) =>
      (⟨coords (P.dev x.1), x.2⟩ : TangentBundle 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℝ)).symm.continuous.comp
      ((continuous_coords.comp (P.continuous_dev.comp continuous_fst)).prodMk continuous_snd))
  have htgt : coords (P.dev x₀.1) ∈ Φ.target := by
    rw [← P.developedMap_proj, hΦ hΦx]
    exact Φ.map_source hΦx
  have hval : ∀ᶠ x : E × (ℂ × ℝ) in 𝓝 x₀, pullVector hP x =
      tangentMap 𝓘(ℝ, ℂ × ℝ) I Φ.symm ⟨coords (P.dev x.1), x.2⟩ := by
    filter_upwards [hnear] with x ⟨hs, heq⟩
    have hev : P.developedMap x₀.1 =ᶠ[𝓝 (e.symm (Quotient.mk _ x.1))] Φ :=
      hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hs)
    have h1 : tangentMap I 𝓘(ℝ, ℂ × ℝ) Φ (pullVector hP x) =
        ⟨coords (P.dev x.1), x.2⟩ := by
      rw [← P.developedMap_proj, ← tangentMap_pullVector hP x]
      unfold tangentMap
      have h2 := (heq.trans hev).mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℂ × ℝ))
      have h3 := (heq.trans hev).eq_of_nhds
      exact Bundle.TotalSpace.ext h3.symm
        (heq_of_eq (DFunLike.congr_fun h2 (pullVector hP x).2).symm)
    have hΦd : MDifferentiableAt I 𝓘(ℝ, ℂ × ℝ) Φ (pullVector hP x).1 :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hs)).mdifferentiableAt one_ne_zero
    have hΦd' : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) I Φ.symm (Φ (pullVector hP x).1) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hs))
        ).mdifferentiableAt one_ne_zero
    rw [← h1, ← tangentMap_comp_at _ hΦd' hΦd]
    have hid : Φ.symm ∘ Φ =ᶠ[𝓝 (pullVector hP x).1] id :=
      Filter.mem_of_superset (Φ.open_source.mem_nhds hs) fun y hy => Φ.left_inv hy
    conv_lhs => rw [← id_eq (pullVector hP x), ← tangentMap_id (I := I) (M := X)]
    unfold tangentMap
    exact Bundle.TotalSpace.ext hid.eq_of_nhds.symm
      (heq_of_eq (DFunLike.congr_fun hid.mfderiv_eq (pullVector hP x).2).symm)
  refine ContinuousAt.congr ?_ (hval.mono fun x hx => hx.symm)
  exact (hsymm.continuousAt ((Φ.open_target.preimage
    (FiberBundle.continuous_proj (ℂ × ℝ) (TangentSpace 𝓘(ℝ, ℂ × ℝ)))).mem_nhds
      htgt)).comp' hmk.continuousAt

/-- The developed vectors of a frame depend continuously on the point and the frame. -/
theorem continuous_developedFrame (hP : P.IsImmersion I) (i : Fin (finrank ℝ V)) :
    Continuous fun y : {y : E × OrientedFrameBundle o //
        y.2.1.1 = e.symm (Quotient.mk _ y.1)} => P.developedFrame y.1.1 y.1.2 i := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨Φ, hΦx, hΦ⟩ := hP y₀.1.1
  have hfst : Continuous fun y : {y : E × OrientedFrameBundle o //
      y.2.1.1 = e.symm (Quotient.mk _ y.1)} => y.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hvec : Continuous fun y : {y : E × OrientedFrameBundle o //
      y.2.1.1 = e.symm (Quotient.mk _ y.1)} => y.1.2.1.2 i :=
    (continuous_apply i).comp (continuous_snd.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hnear := (hfst.continuousAt (x := y₀)).eventually
    ((P.isQuotientCoveringMap_proj.continuous.continuousAt.eventually
      (Φ.open_source.mem_nhds hΦx)).and (P.eventually_developedMap_eventuallyEq y₀.1.1))
  have hT : ContinuousOn (tangentMap I 𝓘(ℝ, ℂ × ℝ) Φ)
      (Bundle.TotalSpace.proj ⁻¹' Φ.source) := by
    refine (Φ.contMDiffOn_toFun.continuousOn_tangentMapWithin le_rfl
      Φ.open_source.uniqueMDiffOn).congr fun y hy => ?_
    exact (tangentMapWithin_eq_tangentMap (Φ.open_source.uniqueMDiffOn y.1 hy)
      ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hy)).mdifferentiableAt
        one_ne_zero)).symm
  have hbase : ∀ y : {y : E × OrientedFrameBundle o //
      y.2.1.1 = e.symm (Quotient.mk _ y.1)}, (y.1.2.1.2 i).1 = e.symm (Quotient.mk _ y.1.1) :=
    fun y => by rw [← totalSpaceMk_vec y.1.2 i]; exact y.2
  have hmem : y₀.1.2.1.2 i ∈ Bundle.TotalSpace.proj ⁻¹' Φ.source := by
    show (y₀.1.2.1.2 i).1 ∈ Φ.source
    rw [hbase]
    exact hΦx
  refine ContinuousAt.congr
    (f := fun y => (tangentMap I 𝓘(ℝ, ℂ × ℝ) Φ (y.1.2.1.2 i)).2) ?_
    (hnear.mono fun y hy => ?_)
  · have hTy : ContinuousAt (tangentMap I 𝓘(ℝ, ℂ × ℝ) Φ) (y₀.1.2.1.2 i) :=
      hT.continuousAt ((Φ.open_source.preimage
        (FiberBundle.continuous_proj V (TangentSpace I))).mem_nhds hmem)
    exact ((continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℝ)).continuous).continuousAt).comp
        (ContinuousAt.comp (f := fun y => y.1.2.1.2 i) (x := y₀) hTy hvec.continuousAt)
  · obtain ⟨hs, heq⟩ := hy
    show (tangentMap I 𝓘(ℝ, ℂ × ℝ) Φ (y.1.2.1.2 i)).2 = P.developedFrame y.1.1 y.1.2 i
    have hev : P.developedMap y.1.1 =ᶠ[𝓝 (y.1.2.1.2 i).1] Φ := by
      rw [hbase]
      exact heq.trans (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hs))
    exact (DFunLike.congr_fun hev.mfderiv_eq (y.1.2.1.2 i).2).symm

/-- The developed vectors of a continuous family of frames at a continuous family of points. -/
theorem continuous_developedFrame_comp (hP : P.IsImmersion I) {Z : Type*} [TopologicalSpace Z]
    {q : Z → E} {p : Z → OrientedFrameBundle o} (hq : Continuous q) (hp : Continuous p)
    (h : ∀ z, (p z).1.1 = e.symm (Quotient.mk _ (q z))) (i : Fin (finrank ℝ V)) :
    Continuous fun z => P.developedFrame (q z) (p z) i := by
  have hsub : Continuous fun z => (⟨(q z, p z), h z⟩ :
      {y : E × OrientedFrameBundle o // y.2.1.1 = e.symm (Quotient.mk _ y.1)}) :=
    (hq.prodMk hp).subtype_mk _
  have h1 := Continuous.comp (continuous_developedFrame (o := o) hP i) hsub
  simpa only [Function.comp_def] using h1

/-- A covering transformation acts on developed frames by the differential of its holonomy. -/
theorem developedFrame_smul (hP : P.IsImmersion I) (γ : Γ) (q : E) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q)) (i : Fin (finrank ℝ V)) :
    P.developedFrame (γ • q) p i =
      fderiv ℝ (coordinateMap (P.hol γ)) (coords (P.dev q)) (P.developedFrame q p i) := by
  rw [developedFrame_eq, developedFrame_eq, hp,
    (P.developedMap_smul_eventuallyEq γ q).mfderiv_eq]
  have h := ((hP q).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hg : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (coordinateMap (P.hol γ))
      (P.developedMap q (e.symm (Quotient.mk _ q)))
      (fderiv ℝ (coordinateMap (P.hol γ)) (coords (P.dev q))) := by
    rw [P.developedMap_proj]
    exact (differentiableAt_coordinateMap (P.hol γ) (P.dev q)).hasFDerivAt.hasMFDerivAt
  rw [(hg.comp _ h).mfderiv]
  rfl

/-- The developed vectors of a frame at the projection of `q` form a basis of `ℂ × ℝ`, the image
of the frame under a linear equivalence from the tangent space. -/
theorem exists_equiv_developedFrame (hP : P.IsImmersion I) (q : E) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q)) :
    ∃ (b : Basis (Fin (finrank ℝ V)) ℝ (TangentSpace I p.1.1))
      (L : TangentSpace I p.1.1 ≃ₗ[ℝ] ℂ × ℝ), b.orientation = o.toFun p.1.1 ∧
        (∀ v, L v = mfderiv I 𝓘(ℝ, ℂ × ℝ) (P.developedMap q) p.1.1 v) ∧
        (∀ i, b i = vec p i) ∧ ⇑(b.map L) = P.developedFrame q p := by
  have hPq : IsLocalDiffeomorphAt I 𝓘(ℝ, ℂ × ℝ) 1 (P.developedMap q) p.1.1 := hp ▸ hP q
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : ∀ i, b i = vec p i := fun i => by
    change b i = (p.1.2 i).2
    rw [hv i]
  refine ⟨b, (hPq.mfderivToContinuousLinearEquiv one_ne_zero).toLinearEquiv, hb, fun _ => rfl,
    hvec, funext fun i => ?_⟩
  refine Eq.trans ?_ (developedFrame_eq P q p i).symm
  exact congrArg (mfderiv I 𝓘(ℝ, ℂ × ℝ) (P.developedMap q) p.1.1) (hvec i)

/-- Two frames at the projection of `q` with the same developed frame are equal. -/
theorem eq_of_developedFrame_eq (hP : P.IsImmersion I) (q : E) {p p' : OrientedFrameBundle o}
    (hp : p.1.1 = e.symm (Quotient.mk _ q)) (hp' : p'.1.1 = e.symm (Quotient.mk _ q))
    (h : P.developedFrame q p = P.developedFrame q p') : p = p' := by
  refine eq_of_forall_vec_eq p p' (hp.trans hp'.symm) fun i => ?_
  have h1 := congrFun h i
  rw [developedFrame_eq, developedFrame_eq, hp'.trans hp.symm] at h1
  have hPq : IsLocalDiffeomorphAt I 𝓘(ℝ, ℂ × ℝ) 1 (P.developedMap q) p.1.1 := hp ▸ hP q
  exact (hPq.mfderivToContinuousLinearEquiv one_ne_zero).injective h1

/-- The developed frames of two positive frames at the projection of `q` have determinants of
the same sign in every basis. -/
theorem det_developedFrame_mul_pos (hP : P.IsImmersion I) (q : E) {p p' : OrientedFrameBundle o}
    (hp : p.1.1 = e.symm (Quotient.mk _ q)) (hp' : p'.1.1 = e.symm (Quotient.mk _ q))
    (B : Basis (Fin (finrank ℝ V)) ℝ (ℂ × ℝ)) :
    0 < B.det (P.developedFrame q p) * B.det (P.developedFrame q p') := by
  obtain ⟨b, L, hb, hL, hvec, hLb⟩ := exists_equiv_developedFrame hP q p hp
  obtain ⟨c, c', hcc, hc, hc'⟩ := exists_bases_of_proj_eq p p' (hp.trans hp'.symm)
  have hcb : c = b := Basis.eq_of_apply_eq fun i => (hc i).trans (hvec i).symm
  have hdev' : P.developedFrame q p' = ⇑(c'.map L) := funext fun i => by
    rw [Basis.map_apply, hL, developedFrame_eq, ← hp'.trans hp.symm]
    exact congrArg _ (hc' i).symm
  have hpos : 0 < b.det c' := (Basis.orientation_eq_iff_det_pos b c').1 (hcb ▸ hcc)
  have hb0 : B.det (b.map L) ≠ 0 := (B.isUnit_det (b.map L)).ne_zero
  have h1 : B.det (c'.map L) = B.det (b.map L) * b.det c' := by
    rw [← B.det_mul_det (b.map L) (c'.map L), Basis.det_map]
    congr 2
    funext i
    simp
  rw [← hLb, hdev', h1, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hb0) hpos

/-- A tuple of vectors with the orientation of a developed positive frame is the developed frame
of a positive frame, made of the pulled back vectors. -/
theorem exists_developedFrame_eq (hP : P.IsImmersion I) (q : E) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q)) (B : Basis (Fin (finrank ℝ V)) ℝ (ℂ × ℝ))
    {w : Fin (finrank ℝ V) → ℂ × ℝ} (hw : 0 < B.det (P.developedFrame q p) * B.det w) :
    ∃ p' : OrientedFrameBundle o, p'.1.1 = e.symm (Quotient.mk _ q) ∧
      (∀ i, p'.1.2 i = pullVector hP (q, w i)) ∧ P.developedFrame q p' = w := by
  obtain ⟨b, L, hb, hL, -, hLb⟩ := exists_equiv_developedFrame hP q p hp
  have hwne : IsUnit (B.det w) :=
    isUnit_iff_ne_zero.2 fun h0 => by rw [h0, mul_zero] at hw; exact lt_irrefl _ hw
  obtain ⟨hli, hsp⟩ := B.is_basis_iff_det.2 hwne
  let W : Basis (Fin (finrank ℝ V)) ℝ (ℂ × ℝ) := Basis.mk hli hsp.ge
  have hW : ⇑W = w := Basis.coe_mk hli hsp.ge
  let c := W.map L.symm
  have hc : c.orientation = o.toFun p.1.1 := by
    refine Eq.trans ?_ hb
    refine ((Basis.orientation_eq_iff_det_pos b c).2 ?_).symm
    have h1 : (b.map L).det W = b.det c := by
      rw [Basis.det_map]
      rfl
    have h2 := B.det_mul_det (b.map L) W
    rw [hLb, hW] at h2
    rw [← h2, ← mul_assoc] at hw
    rw [← h1, hW]
    exact (mul_pos_iff_of_pos_left (lt_of_le_of_ne (mul_self_nonneg _)
      (fun h0 => by rw [← h0, zero_mul] at hw; exact lt_irrefl _ hw))).1 hw
  have hLc : ∀ i, mfderiv I 𝓘(ℝ, ℂ × ℝ) (P.developedMap q) p.1.1 (c i) = w i := fun i => by
    rw [← hL, Basis.map_apply, LinearEquiv.apply_symm_apply, hW]
  let p' : OrientedFrameBundle o := ⟨(p.1.1, fun i => ⟨p.1.1, c i⟩), c, hc, fun _ => rfl⟩
  refine ⟨p', hp, fun i => ?_, funext fun i => ?_⟩
  · show (⟨p.1.1, c i⟩ : TangentBundle I X) = _
    have h1 : ∀ (x : X) (_ : x = e.symm (Quotient.mk _ q)) (v : TangentSpace I x),
        mfderiv I 𝓘(ℝ, ℂ × ℝ) (P.developedMap q) x v = w i →
          (⟨x, v⟩ : TangentBundle I X) = pullVector hP (q, w i) := by
      rintro x rfl v hv
      refine congrArg (Bundle.TotalSpace.mk _) ?_
      rw [← hv]
      exact (((hP q).mfderivToContinuousLinearEquiv one_ne_zero).symm_apply_apply v).symm
    exact h1 _ hp (c i) (hLc i)
  · rw [developedFrame_eq]
    exact hLc i

end DevelopingPair

end Hyperbolic
