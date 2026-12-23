import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.MorseNormalise
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Lines
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.Proofs.Pieces.Interior

/-!
# The trace of a knot and its field

The band of the handle of a surgery on one tube carries the height plus one half, with a single
critical point, of index two at the centre of the handle, and the field of the handle.  Off the
ascending disc of the critical point it is filled by lines over the points of the manifold, along
which the field runs, and the handle near the centre lies on the lines over the tube.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsTraceFlow`: these properties.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.exists_isTraceFlow`: the trace has
  them. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Manifold BordismPresentation.Signature
  BordismPresentation.Signature.HandleCobordism
  FurtherProofs.DInvariant.BordismPresentation.Signature.HandleCobordism

open Canon (IsFramedSurgeryGluing coreCircle differential)

open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

variable {N N' : BordismB.ClosedOrientedManifold 3}

/-- A function which is the saddle form of two negative squares in a chart has index two at the
centre of the chart. -/
theorem morseIndexB_eq_two_of_form {V : Type*} [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace 4) V] [IsManifold (𝓡∂ 4) ∞ V] {f : V → ℝ} {w : V}
    (hw : (𝓡∂ 4).IsInteriorPoint w) (φ : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 4)))
    (hs : w ∈ φ.source) (h0 : φ w = 0) (h1 : ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ φ φ.source)
    (h2 : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ φ.symm φ.target)
    (hf : ∀ y ∈ φ.source, f y = f w + Canon.morseForm 2 (φ y)) :
    Manifold.morseIndexB (𝓡∂ 4) f w = 2 := by
  let g := fun v : EuclideanSpace ℝ (Fin 4) => f w + Canon.morseForm 2 v
  have hg : ContDiff ℝ ∞ g := by unfold g Canon.morseForm; fun_prop
  have hc : Manifold.IsCriticalPoint (𝓡 4) g 0 := by
    refine ⟨(hg.differentiable (by simp) 0).mdifferentiableAt, ?_⟩
    rw [mfderiv_eq_fderiv, (Canon.hasFDerivAt_morseForm 2 (f w) 0).fderiv]
    ext v
    simp
    rfl
  rw [Manifold.morseIndex_congr_of_eventuallyEq
      (show f =ᶠ[𝓝 w] g ∘ φ from mem_of_superset (φ.open_source.mem_nhds hs) hf),
    Manifold.morseIndex_comp_of_isLocalDiffeomorphAt
      (Manifold.isLocalDiffeomorphAt_of_contMDiffOn h1 h2 hs) hg.contMDiff.contMDiffAt (h0 ▸ hc) hw
      BoundarylessManifold.isInteriorPoint, h0]
  refine Manifold.morseIndexB_eq_of_chartHessian (by norm_num) (ContinuousLinearEquiv.refl ℝ _)
    fun v => ?_
  have hv : v = ∑ l, v l • EuclideanSpace.single l (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v).symm
  rw [show Canon.chartHessian (𝓡 4) g 0 v v = fderiv ℝ (fderiv ℝ g) 0 v v by
      simp [Canon.chartHessian, chartAt_self_eq],
    ContinuousLinearEquiv.refl_apply, Canon.morseForm, Finset.mul_sum]
  conv_lhs => arg 2; rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  erw [Canon.fderiv_fderiv_morseForm 2 (f w) 0 v l]
  ring

/-- The parameters of the lines: heights in the unit interval, below one half over the core. -/
def lineDomain (τ : Circle × ℂ → N.carrier) : Set (ℝ × N.carrier) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ (q.1 < 1 / 2 ∨ q.2 ∉ coreCircle τ)}

/-- The bordism `V` with the height `F`, the field `Z`, the lines `L` and the coordinates `e` at
the critical point is the trace of the tube `τ`, the surgered manifold being read by `ψ`. -/
structure IsTraceFlow (τ : Circle × ℂ → N.carrier) (ψ : N.carrier → N'.carrier)
    (V : BordismB N N') (F : BordismB.AdaptedMorseFunction V) (δ : ℝ)
    (Z : V.carrier → EuclideanSpace ℝ (Fin 4)) (L : ℝ × N.carrier → V.carrier)
    (e : ℂ × ℂ → V.carrier) (r : ℝ) : Prop where
  /-- The height is the collar coordinate near the ends. -/
  height : BordismB.IsCollaredHeight V F.toFun δ
  /-- The centre of the coordinates is the one critical point. -/
  isCriticalPoint_iff : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ↔ x = e 0
  /-- Its index is two. -/
  morseIndexB_center : Manifold.morseIndexB (𝓡∂ 4) F.toFun (e 0) = 2
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡∂ 4) (𝓡∂ 4).tangent ∞
    fun x => (⟨x, Z x⟩ : TangentBundle (𝓡∂ 4) V.carrier)
  /-- The height rises along the field off the critical point. -/
  rate_pos : ∀ x, x ≠ e 0 → 0 < differential (𝓡∂ 4) 𝓘(ℝ, ℝ) F.toFun x (Z x)
  /-- Near the incoming end the field is the collar direction. -/
  field_inCollar : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < δ →
    Z (V.inCollar p) = differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) V.inCollar p
      (EuclideanSpace.single 0 1, 0)
  /-- Near the outgoing end it is the opposite of the collar direction. -/
  field_outCollar : ∀ p : EuclideanHalfSpace 1 × N'.carrier, p.1.1 0 < δ →
    Z (V.outCollar p) = -differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) V.outCollar p
      (EuclideanSpace.single 0 1, 0)
  /-- The radius of the coordinates is positive. -/
  radius_pos : 0 < r
  /-- The coordinates are a chart. -/
  isLocalDiffeomorphAt_coord : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) r,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e p
  /-- The coordinates are injective. -/
  injOn_coord : InjOn e (Metric.ball 0 r)
  /-- The height in the coordinates. -/
  height_coord : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) r,
    F.toFun (e p) = 1 / 2 - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  /-- The field in the coordinates. -/
  field_coord : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) r,
    Z (e p) = differential 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) e p (-p.1, p.2)
  /-- The lines start as those of the incoming collar. -/
  line_inCollar : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < δ →
    L (p.1.1 0, p.2) = V.inCollar p
  /-- Off the core the lines end as those of the outgoing collar. -/
  line_outCollar : ∀ (p : EuclideanHalfSpace 1 × N'.carrier) (x : N.carrier),
    p.1.1 0 < δ → x ∉ coreCircle τ → ψ x = p.2 → L (1 - p.1.1 0, x) = V.outCollar p
  /-- The parameter of a line is the height. -/
  height_line : ∀ q ∈ lineDomain τ, F.toFun (L q) = q.1
  /-- Different lines do not meet. -/
  injOn_line : InjOn L (lineDomain τ)
  /-- Inside, the lines are a product. -/
  isLocalDiffeomorphAt_line : ∀ q ∈ lineDomain τ, q.1 ∈ Ioo (0 : ℝ) 1 →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ L q
  /-- The field runs along the lines. -/
  field_line : ∀ q ∈ lineDomain τ, q.1 ∈ Ioo (0 : ℝ) 1 → ∃ s : ℝ, 0 < s ∧
    Z (L q) = s • differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) L q ((1 : ℝ), 0)
  /-- Off the ascending disc the coordinates lie on the lines over the tube. -/
  coord_eq_line : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) r, p.1 ≠ 0 →
    e p = L (1 / 2 - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2, τ (handleTube p).1)
  /-- What is on no line is at least as high as the critical point. -/
  half_le : ∀ x, x ∉ L '' lineDomain τ → 1 / 2 ≤ F.toFun x

/-- A point of the coordinates is small. -/
theorem handleSize_le {p : ℂ × ℂ} (hp : p ∈ Metric.ball (0 : ℂ × ℂ) (1 / 8)) :
    handleSize p ≤ 1 / 32 := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
  show ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 / 32
  nlinarith [norm_nonneg p.1, norm_nonneg p.2, hp.1, hp.2]

/-- The standard form of index two in the planes. -/
theorem morseForm_toR4 (p : ℂ × ℂ) :
    Canon.morseForm 2 (Kirby.toR4 p) = ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 := by
  rw [show Kirby.toR4 p = !₂[p.1.re, p.1.im, p.2.re, p.2.im] from rfl]
  simp [Canon.morseForm, Fin.sum_univ_four, Canon.morseSign, Complex.sq_norm,
    Complex.normSq_apply]
  ring

variable {τ₁ : Circle × ℂ → N.carrier} {σ : Fin 1 → Circle × ℂ → N'.carrier}
  {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation
    (fun _ : Fin 1 => τ₁) σ ψ)

omit g in
/-- With one tube the cores are the core. -/
theorem iUnion_coreCircle_one : (⋃ _ : Fin 1, coreCircle τ₁) = coreCircle τ₁ :=
  iUnion_const _

/-- **The band of a tube has such a flow**, so the trace of the tube has one. -/
theorem exists_isTraceFlow [Nonempty N.carrier] (g : IsFramedSurgeryGluing
    N.toOther.orientation N'.toOther.orientation (fun _ : Fin 1 => τ₁) σ ψ) :
    ∃ (V : BordismB N N') (ι : V.carrier → Carrier g) (δ : ℝ)
      (F : BordismB.AdaptedMorseFunction V) (Z : V.carrier → EuclideanSpace ℝ (Fin 4))
      (L : ℝ × N.carrier → V.carrier) (e : ℂ × ℂ → V.carrier) (r : ℝ),
      IsBand g V ι δ ∧ IsTraceFlow τ₁ ψ V F δ Z L e r := by
  obtain ⟨V, ι, δ, hV⟩ := exists_isBand g
  have hιs := hV.contMDiff
  have : Nonempty V.carrier := ⟨V.inCollar (halfLineMk 0, Classical.arbitrary _)⟩
  have hInv : ∀ {x : Carrier g}, height g x ∈ Icc (-(1 / 2)) (1 / 2) →
      ι (invFun ι x) = x := fun hx => invFun_eq (hV.range_eq.ge hx)
  have hIcc : ∀ w, height g (ι w) ∈ Icc (-(1 / 2)) (1 / 2) := fun w =>
    hV.range_eq.le (mem_range_self w)
  let f : V.carrier → ℝ := fun w => height g (ι w) + 1 / 2
  let Z : V.carrier → EuclideanSpace ℝ (Fin 4) := fun w =>
    VectorField.mpullback (𝓡∂ 4) (𝓡 4) ι (traceField g) w
  let L : ℝ × N.carrier → V.carrier := fun q => invFun ι (level g (q.1 - 1 / 2, q.2))
  let e : ℂ × ℂ → V.carrier := fun p => invFun ι (handle g 0 p)
  have hfs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ f :=
    ((contMDiff_height g).comp hιs).add contMDiff_const
  have hinv : ∀ w, (mfderiv (𝓡∂ 4) (𝓡 4) ι w).IsInvertible := fun w => by
    have h : ∃ M : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
        (M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) =
          differential (𝓡∂ 4) (𝓡 4) ι w :=
      ⟨ContinuousLinearEquiv.ofBijective (differential (𝓡∂ 4) (𝓡 4) ι w)
        (LinearMap.ker_eq_bot.2 (hV.bijective w).1) (LinearMap.range_eq_top.2 (hV.bijective w).2),
        ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    exact h
  have hZι : ∀ w, differential (𝓡∂ 4) (𝓡 4) ι w (Z w) = traceField g (ι w) := fun w =>
    (hinv w).self_apply_inverse _
  have hZeq : ∀ w v, differential (𝓡∂ 4) (𝓡 4) ι w v = traceField g (ι w) → Z w = v :=
    fun w v h => (hV.bijective w).1 ((hZι w).trans h.symm)
  have hZs : ContMDiff (𝓡∂ 4) (𝓡∂ 4).tangent ∞
      fun w => (⟨w, Z w⟩ : TangentBundle (𝓡∂ 4) V.carrier) := fun w => by
    have h := ContMDiffWithinAt.mpullback_vectorField_preimage
      ((contMDiff_traceField g (ι w)).contMDiffWithinAt (s := univ)) (hιs w) (hinv w) (by simp)
    rw [preimage_univ] at h
    exact h
  have hrate : ∀ w, differential (𝓡∂ 4) 𝓘(ℝ, ℝ) f w (Z w) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) (height g) (ι w) (traceField g (ι w)) := fun w => by
    have h1 := (((contMDiff_height g).mdifferentiableAt (x := ι w) (by simp)).hasMFDerivAt.comp w
      (hιs.mdifferentiableAt (by simp)).hasMFDerivAt).add
        (hasMFDerivAt_const (I := 𝓡∂ 4) (1 / 2 : ℝ) w)
    rw [← hZι w]
    exact (DFunLike.congr_fun h1.mfderiv (Z w)).trans (add_zero _)
  have hint : ∀ w, height g (ι w) ∈ Ioo (-(1 / 2)) (1 / 2) →
      (𝓡∂ 4).IsInteriorPoint w := fun w hw =>
    ((hV.isLocalDiffeomorphAt w hw).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint
  have hball : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) (1 / 8),
      height g (handle g 0 p) ∈ Ioo (-(1 / 2)) (1 / 2) := fun p hp => by
    have h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 / 32 := handleSize_le hp
    rw [height_handle]
    exact ⟨by linarith [sq_nonneg ‖p.2‖], by linarith [sq_nonneg ‖p.1‖]⟩
  have hιe : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) (1 / 8), ι (e p) = handle g 0 p := fun p hp =>
    hInv (Ioo_subset_Icc_self (hball p hp))
  have hlift : ∀ {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} {A : Type} [TopologicalSpace A] [ChartedSpace H A]
      {a : A → Carrier g} {z : A}, height g (a z) ∈ Ioo (-(1 / 2)) (1 / 2) →
      IsLocalDiffeomorphAt I (𝓡 4) ∞ a z →
      IsLocalDiffeomorphAt I (𝓡∂ 4) ∞ (invFun ι ∘ a) z := by
    intro E H _ _ _ I A _ _ a z hz ha
    have hw := hV.isLocalDiffeomorphAt _ ((hInv (Ioo_subset_Icc_self hz)).symm ▸ hz :
      height g (ι (invFun ι (a z))) ∈ Ioo (-(1 / 2)) (1 / 2))
    have hwz : ι (invFun ι (a z)) = a z := hInv (Ioo_subset_Icc_self hz)
    have hli := hw.localInverse_isLocalDiffeomorphAt
    have hsrc := hw.localInverse_mem_source
    rw [hwz] at hli hsrc
    refine (ha.comp (g := hw.localInverse) _ _ hli).congr_of_eventuallyEq ?_
    filter_upwards [ha.contMDiffAt.continuousAt.eventually
      (hw.localInverse.open_source.mem_nhds hsrc)] with y hy
    show invFun ι (a y) = hw.localInverse (a y)
    conv_lhs => rw [← hw.localInverse_right_inv hy]
    exact leftInverse_invFun hV.injective _
  have hed : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) (1 / 8),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e p := fun p hp =>
    hlift (hball p hp) (isLocalDiffeomorph_handle g 0 p)
  have h0 : (0 : ℂ × ℂ) ∈ Metric.ball (0 : ℂ × ℂ) (1 / 8) := Metric.mem_ball_self (by norm_num)
  have he : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) (1 / 8), f (e p) = 1 / 2 - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
    fun p hp => by
      show height g (ι (e p)) + 1 / 2 = _
      rw [hιe p hp, height_handle]
      ring
  -- the domain of the lines
  have hdom : ∀ q ∈ lineDomain τ₁, (q.1 - 1 / 2, q.2) ∈ levelDomain g := fun q hq =>
    hq.2.imp (fun h => show q.1 - 1 / 2 < 0 by linarith)
      fun h => by rwa [iUnion_coreCircle_one]
  have hιL : ∀ q ∈ lineDomain τ₁, ι (L q) = level g (q.1 - 1 / 2, q.2) := fun q hq =>
    hInv (by
      rw [height_level g (hdom q hq)]
      exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
  have hshift : ∀ q : ℝ × N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Prod.map (fun t : ℝ => t - 1 / 2) (id : N.carrier → N.carrier)) q :=
    fun q => (Manifold.isLocalDiffeomorph_sub_const (1 / 2) q.1).prodMap
      ((Diffeomorph.refl (𝓡 3) N.carrier ∞).isLocalDiffeomorph q.2)
  have hLd : ∀ q ∈ lineDomain τ₁, q.1 ∈ Ioo (0 : ℝ) 1 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ L q := fun q hq hq' =>
    hlift (a := level g ∘ Prod.map (fun t : ℝ => t - 1 / 2) id) (by
      show height g (level g (q.1 - 1 / 2, q.2)) ∈ _
      rw [height_level g (hdom q hq)]
      exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩)
      ((hshift q).comp (g := level g) _ _ (isLocalDiffeomorphAt_level g (hdom q hq)))
  -- the collars
  have hin : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < δ →
      f (V.inCollar p) = p.1.1 0 := fun p hp => by
    show height g (ι (V.inCollar p)) + 1 / 2 = _
    rw [hV.inCollar p hp, height_level g (.inl (show p.1.1 0 - 1 / 2 < 0 by linarith [hV.width_le]))]
    ring
  have hout : ∀ p : EuclideanHalfSpace 1 × N'.carrier, p.1.1 0 < δ →
      f (V.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    show height g (ι (V.outCollar p)) + 1 / 2 = _
    rw [hV.outCollar p hp, height_topPoint g (q := (1 / 2 - p.1.1 0, p.2))
      (show (0 : ℝ) < 1 / 2 - p.1.1 0 by linarith [hV.width_le])]
    ring
  have hlow : ∀ w, f w < δ → ∃ p : EuclideanHalfSpace 1 × N.carrier,
      p.1.1 0 = f w ∧ V.inCollar p = w := fun w hw => by
    have hneg : height g (ι w) < 0 := by
      linarith [hV.width_le, show height g (ι w) + 1 / 2 < δ from hw]
    obtain ⟨y, hy⟩ := exists_level_of_height_neg g hneg
    have h0' : (halfLineMk (f w)).1 0 = f w :=
      halfLineCoord_mk_of_nonneg (show 0 ≤ height g (ι w) + 1 / 2 by linarith [(hIcc w).1])
    refine ⟨(halfLineMk (f w), y), h0', hV.injective ?_⟩
    rw [hV.inCollar _ (h0'.trans_lt hw), h0', show f w - 1 / 2 = height g (ι w) by simp [f], hy]
  have hhigh : ∀ w, 1 - δ < f w → ∃ p : EuclideanHalfSpace 1 × N'.carrier,
      p.1.1 0 = 1 - f w ∧ V.outCollar p = w := fun w hw => by
    have hw' : 1 - δ < height g (ι w) + 1 / 2 := hw
    obtain ⟨y, hy⟩ := exists_topPoint g (x := ι w) (by linarith [hV.width_le])
    have h0' : (halfLineMk (1 - f w)).1 0 = 1 - f w :=
      halfLineCoord_mk_of_nonneg (show 0 ≤ 1 - (height g (ι w) + 1 / 2) by linarith [(hIcc w).2])
    refine ⟨(halfLineMk (1 - f w), y), h0', hV.injective ?_⟩
    rw [hV.outCollar _ (h0'.trans_lt (by linarith)), h0',
      show 1 / 2 - (1 - f w) = height g (ι w) by simp [f]; ring, hy]
  have hcol : BordismB.IsCollaredHeight V f δ := by
    refine ⟨hV.width_pos, hV.width_le, hin, hout, fun w hw => ⟨le_of_not_gt fun h => hw ?_,
      le_of_not_gt fun h => hw ?_⟩⟩
    · obtain ⟨p, hp, rfl⟩ := hlow w h
      exact .inl ⟨p, hp.trans_lt h, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := hhigh w h
      exact .inr ⟨p, show p.1.1 0 < δ by rw [hp]; linarith, rfl⟩
  -- the critical point
  have hrate0 : ∀ w, w ≠ e 0 → 0 < differential (𝓡∂ 4) 𝓘(ℝ, ℝ) f w (Z w) := fun w hw => by
    rw [hrate]
    refine rate_traceField_pos g fun i hi => hw (hV.injective ?_)
    rw [hιe 0 h0, hi, Subsingleton.elim i 0]
  have hei : (𝓡∂ 4).IsInteriorPoint (e 0) := hint _ (by rw [hιe 0 h0]; exact hball 0 h0)
  let c₀ : EuclideanSpace ℝ (Fin 4) → V.carrier := e ∘ Kirby.toR4.symm
  have hc₀ : IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ c₀ 0 :=
    (Kirby.toR4.symm.toDiffeomorph.isLocalDiffeomorph 0).comp (g := e) _ _
      (by simpa using hed 0 h0)
  obtain ⟨Θ, hΘ0, hΘ⟩ := hc₀
  let U : Set (EuclideanSpace ℝ (Fin 4)) := Kirby.toR4.symm ⁻¹' Metric.ball 0 (1 / 8)
  have hU : IsOpen U := Metric.isOpen_ball.preimage Kirby.toR4.symm.continuous
  let φ := ((Θ.toOpenPartialHomeomorph).restrOpen U hU).symm
  have hφs : e 0 ∈ φ.source := by
    have h' : Θ 0 = e 0 := (hΘ hΘ0).symm.trans (by simp [c₀])
    exact h' ▸ ((Θ.toOpenPartialHomeomorph).restrOpen U hU).map_source
      ⟨hΘ0, show Kirby.toR4.symm 0 ∈ Metric.ball 0 (1 / 8) by rw [map_zero]; exact h0⟩
  have hφ : ∀ y ∈ φ.source, φ y ∈ U ∧ e (Kirby.toR4.symm (φ y)) = y := fun y hy => by
    have h := φ.map_source hy
    exact ⟨h.2, (hΘ h.1).trans (φ.left_inv hy)⟩
  have hφ0 : φ (e 0) = 0 := by
    have hinj : InjOn e (Metric.ball 0 (1 / 8)) := fun p hp q hq h =>
      ((handle_eq_iff g).1 ((hιe p hp).symm.trans ((congrArg ι h).trans (hιe q hq)))).2
    obtain ⟨hu, he0⟩ := hφ _ hφs
    exact Kirby.toR4.symm.injective ((hinj hu h0 he0).trans (map_zero _).symm)
  have hform : ∀ y ∈ φ.source, f y = f (e 0) + Canon.morseForm 2 (φ y) := fun y hy => by
    obtain ⟨hu, hy'⟩ := hφ y hy
    have hm := morseForm_toR4 (Kirby.toR4.symm (φ y))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hm
    conv_lhs => rw [← hy']
    rw [he _ hu, he 0 h0, hm]
    simp
    ring
  have h1 : ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ φ φ.source :=
    Θ.contMDiffOn_invFun.mono fun y hy => hy.1
  have h2 : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ φ.symm φ.target :=
    Θ.contMDiffOn_toFun.mono fun y hy => hy.1
  have hidx : Manifold.morseIndexB (𝓡∂ 4) f (e 0) = 2 :=
    morseIndexB_eq_two_of_form hei φ hφs hφ0 h1 h2 hform
  have hnd : Manifold.IsNondegenerateCriticalPointB (𝓡∂ 4) f (e 0) := by
    have hd := Manifold.isLocalDiffeomorphAt_of_contMDiffOn h1 h2 hφs
    refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp
      (g := fun v => f (e 0) + Canon.morseForm 2 v) hei (hd.contMDiffAt.of_le (by norm_cast))
      (hd.mfderivToContinuousLinearEquiv (by simp)).bijective ?_ ?_ (fun u hu => ?_)
      (mem_of_superset (φ.open_source.mem_nhds hφs) hform)
    · unfold Canon.morseForm
      fun_prop
    · rw [hφ0, (Canon.hasFDerivAt_morseForm 2 (f (e 0)) 0).fderiv]
      ext v
      simp
    · obtain ⟨l, hl⟩ : ∃ l, u l ≠ 0 := not_forall.1 fun h => hu (PiLp.ext h)
      refine ⟨EuclideanSpace.single l 1, ?_⟩
      rw [Canon.fderiv_fderiv_morseForm]
      rcases Canon.morseSign_eq_or 2 l with h | h <;> simp [h, hl]
  have hcrit : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) f w ↔ w = e 0 := fun w => by
    refine ⟨fun hw => by_contra fun hne => ?_, fun hw => hw ▸ hnd.2.1⟩
    have h := hrate0 w hne
    rw [show differential (𝓡∂ 4) 𝓘(ℝ, ℝ) f w = 0 from hw.2] at h
    simp at h
  let F : BordismB.AdaptedMorseFunction V :=
    { toFun := f
      contMDiff_toFun := hfs
      preimage_zero := by
        ext w
        constructor
        · intro hw
          have hw' : f w = 0 := hw
          obtain ⟨p, hp, rfl⟩ := hlow w (hw'.trans_lt hV.width_pos)
          exact ⟨p, hp.trans hw', rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact (hin p ((hp : p.1.1 0 = 0).trans_lt hV.width_pos)).trans hp
      preimage_one := by
        ext w
        constructor
        · intro hw
          have hw' : f w = 1 := hw
          obtain ⟨p, hp, rfl⟩ := hhigh w (by linarith [hV.width_pos])
          exact ⟨p, show p.1.1 0 = 0 by rw [hp, hw', sub_self], rfl⟩
        · rintro ⟨p, hp, rfl⟩
          show f (V.outCollar p) = 1
          rw [hout p ((hp : p.1.1 0 = 0).trans_lt hV.width_pos), show p.1.1 0 = 0 from hp,
            sub_zero]
      mem_Icc := fun w => hcol.mem_unitInterval w
      nondegenerate := fun w hw => (hcrit w).1 hw ▸ hnd
      isInteriorPoint := fun w hw => (hcrit w).1 hw ▸ hei
      injOn := fun a ha b hb _ => ((hcrit a).1 ha).trans ((hcrit b).1 hb).symm }
  refine ⟨V, ι, δ, F, Z, L, e, 1 / 8, hV,
    { height := hcol
      isCriticalPoint_iff := hcrit
      morseIndexB_center := hidx
      contMDiff_field := hZs
      rate_pos := hrate0
      field_inCollar := fun p hp => ?_
      field_outCollar := fun p hp => ?_
      radius_pos := by norm_num
      isLocalDiffeomorphAt_coord := hed
      injOn_coord := fun p hp q hq h => ((handle_eq_iff g).1
        ((hιe p hp).symm.trans ((congrArg ι h).trans (hιe q hq)))).2
      height_coord := he
      field_coord := fun p hp => ?_
      line_inCollar := fun p hp => ?_
      line_outCollar := fun p x hp hx hpx => ?_
      height_line := fun q hq => ?_
      injOn_line := fun q hq q' hq' h => ?_
      isLocalDiffeomorphAt_line := hLd
      field_line := fun q hq hq' => ?_
      coord_eq_line := fun p hp hp0 => ?_
      half_le := fun w hw => ?_ }⟩
  · apply hZeq
    have hm : (p.1.1 0 - 1 / 2, p.2) ∈ levelDomain g :=
      .inl (show p.1.1 0 - 1 / 2 < 0 by linarith [hV.width_le])
    have h := hV.differential_collar V.isLocalDiffeomorph_inCollar (β := level g)
      (k := fun t => t - 1 / 2) hp ((hasDerivAt_id _).sub_const _)
      ((isLocalDiffeomorphAt_level g hm).mdifferentiableAt (by simp)) hV.inCollar
    rw [h, one_smul, hV.inCollar p hp, traceField_level g hm]
    refine notMem_thinBalls g ?_
    rw [height_level g hm]
    have := hV.width_le
    rw [abs_of_neg (show p.1.1 0 - 1 / 2 < 0 by linarith)]
    linarith
  · apply hZeq
    have hm : (0 : ℝ) < 1 / 2 - p.1.1 0 := by linarith [hV.width_le]
    have h := hV.differential_collar V.isLocalDiffeomorph_outCollar (β := topPoint g)
      (k := fun t => 1 / 2 - t) hp ((hasDerivAt_id _).const_sub _)
      ((isLocalDiffeomorphAt_topPoint g (q := (1 / 2 - p.1.1 0, p.2)) hm).mdifferentiableAt
        (by simp)) hV.outCollar
    rw [map_neg, h, hV.outCollar p hp, neg_one_smul, neg_neg,
      traceField_topPoint g (q := (1 / 2 - p.1.1 0, p.2))
        (show 1 / 16 < 1 / 2 - p.1.1 0 by linarith [hV.width_le])]
  · apply hZeq
    have hc := ((hιs.mdifferentiableAt (x := e p) (by simp)).hasMFDerivAt.comp p
      ((hed p hp).mdifferentiableAt (by simp)).hasMFDerivAt)
    have hev : handle g 0 =ᶠ[𝓝 p] ι ∘ e :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hp) fun q hq => (hιe q hq).symm
    have hv : handleVel p = (-p.1, p.2) := by
      rw [handleVel, handleSpeed_eq_one (handleSize_le hp), one_smul]
    rw [hιe p hp, traceField_handle, hv]
    exact (DFunLike.congr_fun (hc.congr_of_eventuallyEq hev).mfderiv _).symm
  · exact (congrArg (invFun ι) (hV.inCollar p hp).symm).trans (leftInverse_invFun hV.injective _)
  · show invFun ι (level g (1 - p.1.1 0 - 1 / 2, x)) = _
    rw [show 1 - p.1.1 0 - 1 / 2 = 1 / 2 - p.1.1 0 by ring,
      ← topPoint_image g _ (show x ∉ ⋃ i : Fin 1, coreCircle τ₁ by rwa [iUnion_coreCircle_one]),
      hpx, ← hV.outCollar p hp]
    exact leftInverse_invFun hV.injective _
  · show height g (ι (L q)) + 1 / 2 = _
    rw [hιL q hq, height_level g (hdom q hq)]
    ring
  · have h' := injOn_level g (hdom q hq) (hdom q' hq')
      ((hιL q hq).symm.trans ((congrArg ι h).trans (hιL q' hq')))
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    exact Prod.ext (by linarith [show q.1 - 1 / 2 = q'.1 - 1 / 2 from h₁]) h₂
  · obtain ⟨s, hs, hse⟩ := exists_traceField_level_smul g (hdom q hq)
    refine ⟨s, hs, hZeq _ _ ?_⟩
    rw [map_smul, hιL q hq, hse]
    congr 1
    have hev : level g ∘ Prod.map (fun t : ℝ => t - 1 / 2) id =ᶠ[𝓝 q] ι ∘ L := by
      have hq2 := ((contMDiff_height g).continuous.continuousAt.comp
        (((hshift q).comp (g := level g) _ _
          (isLocalDiffeomorphAt_level g (hdom q hq))).contMDiffAt.continuousAt)).eventually
        (isOpen_Ioo.mem_nhds (show height g (level g (q.1 - 1 / 2, q.2)) ∈
          Ioo (-(1 / 2 : ℝ)) (1 / 2) by
            rw [height_level g (hdom q hq)]
            exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩))
      filter_upwards [hq2] with r hr using (hInv (Ioo_subset_Icc_self hr)).symm
    have hc := ((hιs.mdifferentiableAt (x := L q) (by simp)).hasMFDerivAt.comp q
      ((hLd q hq hq').mdifferentiableAt (by simp)).hasMFDerivAt)
    have hpm : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun r : ℝ × N.carrier => (r.1 - 1 / 2, r.2)) q
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) := by
      refine (((hasFDerivAt_id q.1).sub_const (1 / 2)).hasMFDerivAt.comp q
        (hasMFDerivAt_fst q)).prodMk (hasMFDerivAt_snd q) |>.congr_mfderiv ?_
      exact ContinuousLinearMap.ext fun v => rfl
    have hr := ((isLocalDiffeomorphAt_level g (hdom q hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp q hpm
    exact DFunLike.congr_fun (hasMFDerivAt_unique (hc.congr_of_eventuallyEq hev) hr)
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
  · show invFun ι (handle g 0 p) = invFun ι (level g (_, _))
    rw [handle_eq_level g 0 hp0]
    congr 3
    show ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 = _
    ring
  · by_contra h
    have h' : height g (ι w) + 1 / 2 < 1 / 2 := not_le.1 h
    obtain ⟨y, hy⟩ := exists_level_of_height_neg g (x := ι w) (by linarith)
    refine hw ⟨(f w, y), ⟨hcol.mem_unitInterval w, .inl (not_le.1 h)⟩, ?_⟩
    show invFun ι (level g (f w - 1 / 2, y)) = w
    rw [show f w - 1 / 2 = height g (ι w) by simp [f], hy]
    exact leftInverse_invFun hV.injective _

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
