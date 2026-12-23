/-
The normals of two ends at their common surface.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceReading
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.LevelFrame
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Placement

/-!
# The normals of two ends at their common surface

Two three-manifolds with a common handlebody are placed in a four-manifold.  The product of the
handlebody with the interval, at the time `1`, and the second manifold meet in the common surface.
The gradient-like fields of the two manifolds cross the surface out of the handlebody, so they are
positive normals on one side of it.

## Main results

* `FloerAnalysis.TriangleSpinClass.isMatched_of_det`: a change of frames.
* `FloerAnalysis.TriangleSpinClass.isMatched_self`: a tangent vector of the surface on one sheet.
* `FloerAnalysis.TriangleSpinClass.IsPlacement.isMatched_end`: the two normals.
-/

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold Set Filter Topology Function
open FloerAnalysis.SpinClass FloerAnalysis.SpinPairing FloerTheory.NegativeDefinite

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

/-- A function that is not positive where another one is negative is a positive multiple of it. -/
theorem pos_of_neg_imp {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : E →ₗ[ℝ] ℝ}
    (h : ∀ u, A u < 0 → B u ≤ 0) (hB : B ≠ 0) {v : E} (hv : 0 < A v) : 0 < B v := by
  have h0 : ∀ u, A u = 0 → B u = 0 := fun u hu => by
    have key : ∀ t : ℝ, t * B u ≤ B v := fun t => by
      have := h (t • u - v) (by simp [hu, hv])
      simpa using this
    by_contra hne
    have := key ((B v + 1) / B u)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  have h1 : 0 ≤ B v := by simpa using h (-v) (by simpa using hv)
  refine lt_of_le_of_ne h1 fun h2 => hB (LinearMap.ext fun u => ?_)
  have := h0 (u - (A u / A v) • v) (by simp [hv.ne'])
  simpa [← h2] using this

/-- Functions of two manifolds with a common side. -/
theorem mfderiv_pos_of_side {Y' : Type*} [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    {G G' : Y' → ℝ} {y : Y'} (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G y)
    (hG' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G' y) (h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y ≠ 0)
    (h : ∀ᶠ x in 𝓝 y, G' x < G' y → G x ≤ G y) {v : TangentSpace (𝓡 3) y}
    (hv : 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G' y v)) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v) := by
  have key : ∀ {f : Y' → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y → ∀ u : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun t : ℝ => f ((chartAt (EuclideanSpace ℝ (Fin 3)) y).symm
        (chartAt (EuclideanSpace ℝ (Fin 3)) y y + t • u)))
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y u) 0 := fun {f} hf u => by
    have h1 : HasFDerivWithinAt (f ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm)
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y) (range id)
          (chartAt (EuclideanSpace ℝ (Fin 3)) y y + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact hf.hasMFDerivAt.2
    rw [range_id, hasFDerivWithinAt_univ] at h1
    have h2 : HasDerivAt (fun t : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) y y + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add
        (chartAt (EuclideanSpace ℝ (Fin 3)) y y)
    exact h1.comp_hasDerivAt (0 : ℝ) h2
  have hle : ∀ u : EuclideanSpace ℝ (Fin 3), (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G' y u) < 0 →
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y u) ≤ 0 := fun u hu => by
    set γ : ℝ → Y' := fun t => (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm
      (chartAt (EuclideanSpace ℝ (Fin 3)) y y + t • u) with hγ
    have h0 : γ 0 = y := by simp [hγ]
    have hc : Tendsto γ (𝓝 0) (𝓝 y) := by
      refine ((chartAt (EuclideanSpace ℝ (Fin 3)) y).tendsto_symm
        (mem_chart_source _ y)).comp ?_
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h1 := (key hG' u).tendsto_slope_zero_right
    have h2 := (key hG u).tendsto_slope_zero_right
    refine le_of_tendsto h2 ?_
    filter_upwards [h1.eventually_lt_const hu, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hc.eventually h)] with t ht ht0 hs
    have ht0' : (0 : ℝ) < t⁻¹ := inv_pos.2 ht0
    rw [zero_add, smul_eq_mul] at ht ⊢
    have h3 : (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm
        (chartAt (EuclideanSpace ℝ (Fin 3)) y y + (0 : ℝ) • u) = y := h0
    rw [h3] at ht ⊢
    refine mul_nonpos_of_nonneg_of_nonpos ht0'.le (sub_nonpos.2 (hs ?_))
    exact not_le.1 fun hn => ht.not_ge (mul_nonneg ht0'.le (sub_nonneg.2 hn))
  exact pos_of_neg_imp (A := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G' y).toLinearMap)
    (B := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y).toLinearMap) hle
    (fun h1 => h0 (ContinuousLinearMap.ext fun u => LinearMap.congr_fun h1 u)) hv

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Two frames whose change `B` has positive determinant, with a function that is positive on the
normals. -/
theorem isMatched_of_det (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    {x x' : X} {ℓ : ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) x} {ℓ' : ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) x'}
    {B : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ} (hB : 0 < LinearMap.det B)
    (h : ∀ y, (⟨x, ℓ (B y)⟩ : TangentBundle (𝓡∂ 4) X) = ⟨x', ℓ' y⟩) {n n' y' : ℝ × ℂ}
    (hn : IsNormal (J x') ℓ' n') {F : ℝ × ℂ →ₗ[ℝ] ℝ} (hy : F (B y') = 0) (hF : 0 < F n)
    (hF' : 0 < F (B n')) : IsMatched (J x) ℓ n (B y') ℓ' n' y' := by
  obtain rfl : x = x' := congrArg (fun v : TangentBundle (𝓡∂ 4) X => v.1) (h 0)
  have h1 : ∀ y, ℓ (B y) = ℓ' y := fun y => eq_of_heq (Bundle.TotalSpace.mk.inj (h y)).2
  have hs : Surjective B := (LinearMap.equivOfDetNeZero B hB.ne').surjective
  refine ⟨B n', F, h y', h n', ⟨fun y => ?_, fun y y₁ e h0 => ?_⟩, hy, hF, hF'⟩
  · obtain ⟨y, rfl⟩ := hs y
    rw [h1, h1]
    exact hn.1 y
  · obtain ⟨y, rfl⟩ := hs y
    obtain ⟨y₁, rfl⟩ := hs y₁
    rw [h1, h1] at e
    rw [triple_map]
    exact mul_pos hB (hn.2 y y₁ e fun h2 => h0 (by rw [h2, map_zero]))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- A positive frame is a positive basis. -/
theorem IsRightHanded.orientation_toBasisAt
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (ho : IsRightHanded o he)
    (q : M) : ((he.toBasisAt (mem_univ q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun q := by
  refine (ho q _).2 ?_
  have h : ∀ y : ℝ × ℂ, SpinClass.frameMap he q (SpinClass.frameVector e q y) = y := fun y => by
    rw [SpinClass.frameMap_apply, frameCoord_frameVector]
  have h0 := h (1, 0)
  have h1 := h (0, 1)
  have h2 := h (0, Complex.I)
  simp only [SpinClass.frameVector, Fin.sum_univ_three] at h0 h1 h2
  simp at h0 h1 h2
  simp only [IsLocalFrameOn.toBasisAt_coe]
  rw [h0, h1, h2]
  simp [triple]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tangent vector of the surface is matched with itself. -/
theorem isMatched_self {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {ι : S → M} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target, 0 < surfaceTriple ι L w (chartAt ℂ p₀) u)
    {x : X} {J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {ℓ : ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) x} {p : S} (hn : IsNormal J ℓ (L (ι p) (w (ι p))))
    (v : ℂ) : IsMatched J ℓ (L (ι p) (w (ι p))) (surfaceVel ι L p v) ℓ (L (ι p) (w (ι p)))
      (surfaceVel ι L p v) := by
  let F : ℝ × ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun y => triple y (surfaceVel ι L p 1) (surfaceVel ι L p Complex.I)
      map_add' := fun y y' => by simp [triple]; ring
      map_smul' := fun a y => by simp [triple]; ring }
  have hF : 0 < F (L (ι p) (w (ι p))) := by
    have := surfaceTriple_sign (τ := 1) hι (fun p₀ u hu => by simpa using hsign p₀ u hu) p
    rwa [Int.cast_one, one_mul] at this
  refine ⟨_, F, rfl, rfl, hn, ?_, hF, hF⟩
  have hv : surfaceVel ι L p v =
      v.re • surfaceVel ι L p 1 + v.im • surfaceVel ι L p Complex.I := by
    rw [← surfaceVel_smul, ← surfaceVel_smul, ← surfaceVel_add]
    simp
  show triple _ _ _ = 0
  rw [hv]
  simp [triple]
  ring

variable {M N X : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {G G' : ℕ} {oM : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {U V : Set M} {U' V' : Set N} {ι : S → M} {ι' : S → N}
  {c : M × unitInterval → X} {j : N → X} (H : IsPlacement oM oN U U' ι ι' c j)
  {d d' : ℕ} {α β : Fin d → Circle → M} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {α' β' : Fin d' → Circle → N} {w' : ∀ q : N, TangentSpace (𝓡 3) q}

namespace IsPlacement

include H

/-- **The two fields at the far end** of the common handlebody cross the surface to one side. -/
theorem exists_map_side (h : IsSurfaceComplexStructure oM G U V ι)
    (h' : IsSurfaceComplexStructure oN G' U' V' ι') (hw : IsCompatibleField U V α β w)
    (hw' : IsCompatibleField U' V' α' β' w') :
    ∃ (i : N → M) (O : Set N), IsOpen O ∧ U' ⊆ O ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ i O ∧
      (∀ y ∈ O, oN.PreservesAt oM i y ∧ j y = c (i y, 1)) ∧ (∀ p, i (ι' p) = ι p) ∧
      ∃ (F : M → ℝ) (b : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ p, F (ι p) = b) ∧
        (∀ p, 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (ι p) (w (ι p)))) ∧
        ∀ p, 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F ∘ i) (ι' p) (w' (ι' p))) := by
  obtain ⟨i, O, hO, hUO, hi, hio, hiU, hie⟩ := H.exists_map
  obtain ⟨-, a₀, b₀, a, b, F, k, ha, hb, -, -, -, -, hz, -, hF, hFw, ⟨hFk, hFlt, -⟩, -⟩ := hw
  obtain ⟨-, a₀', b₀', a', b', F', k', ha', hb', -, -, -, -, hz', -, hF', hFw', ⟨hFk', -, hFgt'⟩,
    -⟩ := hw'
  have hsurf := fun p => h.range_eq.le (mem_range_self p)
  have hsurf' := fun p => h'.range_eq.le (mem_range_self p)
  have hwp : ∀ p, w (ι p) ≠ 0 := fun p h0 => by
    rcases (hz _).1 h0 with h1 | h1
    · exact (ha h1).2 (hsurf p).2
    · exact (hb h1).2 (hsurf p).1
  have hwp' : ∀ p, w' (ι' p) ≠ 0 := fun p h0 => by
    rcases (hz' _).1 h0 with h1 | h1
    · exact (ha' h1).2 (hsurf' p).2
    · exact (hb' h1).2 (hsurf' p).1
  refine ⟨i, O, hO, hUO, hi, hio, hie, F, k, hF, fun p => hFk _ (hsurf p),
    fun p => hFw _ (hwp p), fun p => ?_⟩
  have hpO := hUO (hsurf' p).1
  have hpi := hie p
  have hid : MDifferentiableAt (𝓡 3) (𝓡 3) i (ι' p) :=
    (hi.contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (i (ι' p)) := hF.mdifferentiableAt (by simp)
  refine mfderiv_pos_of_side (G' := F') (hFd.comp _ hid)
    (hF'.mdifferentiableAt (by simp)) (fun h0 => ?_) ?_ (hFw' _ (hwp' _))
  · have hF0 : ∀ x, x = ι p → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0 := by
      rintro _ rfl h1
      have h2 := hFw _ (hwp p)
      rw [h1] at h2
      exact lt_irrefl _ h2
    refine hF0 _ hpi (ContinuousLinearMap.ext fun u => ?_)
    obtain ⟨u, rfl⟩ := (hio _ hpO).1.bijective_mfderiv.2 u
    rw [mfderiv_comp _ hFd hid] at h0
    exact DFunLike.congr_fun h0 u
  · filter_upwards [hO.mem_nhds hpO] with x hx hlt
    have hxl : x ∈ U' := by
      by_contra hn
      have h2 : x ∈ V' := (h'.isHeegaardSplitting.union_eq_univ.ge (mem_univ x)).resolve_left hn
      exact (hFgt' x ⟨h2, hn⟩).not_gt (hFk' _ (hsurf' p) ▸ hlt)
    show F (i x) ≤ F (i (ι' p))
    rw [hpi, hFk _ (hsurf p)]
    by_cases h2 : i x ∈ V
    · exact (hFk _ ⟨hiU hxl, h2⟩).le
    · exact (hFlt _ ⟨hiU hxl, h2⟩).le

variable {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
  {f' : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  {hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ}

/-- **The normals at the second end.**  At a point of the surface the fields `w` and `w'` of the two
ends, the second a positive normal, are on one side of the surface. -/
theorem isMatched_end (h : IsSurfaceComplexStructure oM G U V ι)
    (h' : IsSurfaceComplexStructure oN G' U' V' ι') (ho : IsRightHanded oM hf)
    (ho' : IsRightHanded oN hf') (hw : IsCompatibleField U V α β w)
    (hw' : IsCompatibleField U' V' α' β' w')
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} (p : S) (v : ℂ)
    (hn : IsNormal (J (j (ι' p))) (sheetFrame f' j (ι' p)) (SpinClass.frameMap hf' _ (w' (ι' p)))) :
    IsMatched (J (c (ι p, 1))) (sheetFrame f (fun q => c (q, 1)) (ι p))
      (SpinClass.frameMap hf _ (w (ι p))) (surfaceVel ι (SpinClass.frameMap hf) p v)
      (sheetFrame f' j (ι' p)) (SpinClass.frameMap hf' _ (w' (ι' p)))
      (surfaceVel ι' (SpinClass.frameMap hf') p v) := by
  obtain ⟨i, O, hO, hlow, hi, hio, hie, F, b, hF, hFb, hFw, hFw'⟩ := H.exists_map_side h h' hw hw'
  set q' := ι' p with hq'
  have hqO : q' ∈ O := hlow (h'.range_eq.le (mem_range_self p)).1
  have hid : MDifferentiableAt (𝓡 3) (𝓡 3) i q' :=
    (hi.contMDiffAt (hO.mem_nhds hqO)).mdifferentiableAt (by simp)
  have hB := det_frameChange_pos hf hf' (ho'.orientation_toBasisAt q')
    (ho.orientation_toBasisAt (i q')) (hio q' hqO).1
  -- the frames
  have hVf : ∀ q u, frameVectorLinear f q (SpinClass.frameMap hf q u) = u := fun q u => by
    rw [frameVectorLinear_apply, SpinClass.frameMap_apply, SpinClass.frameVector_frameCoord]
  have hch : ∀ u : TangentSpace (𝓡 3) q', frameChange hf f' i q' (SpinClass.frameMap hf' q' u) =
      SpinClass.frameMap hf (i q') (mfderiv (𝓡 3) (𝓡 3) i q' u) := fun u => by
    rw [SpinClass.frameMap_apply, frameChange_frameCoord, SpinClass.frameMap_apply]
  have hc : MDifferentiableAt (𝓡 3) (𝓡∂ 4) (fun x => c (x, 1)) (i q') :=
    MDifferentiableAt.comp (g := c) (i q') ((H.regular (i q') (by
      rw [hie p]
      exact (h.range_eq.le (mem_range_self p)).1) 1).1.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hout : mfderiv (𝓡 3) (𝓡∂ 4) j q' = mfderiv (𝓡 3) (𝓡∂ 4) ((fun x => c (x, 1)) ∘ i) q' :=
    Filter.EventuallyEq.mfderiv_eq (by
      filter_upwards [hO.mem_nhds hqO] with x hx using (hio x hx).2)
  have hfr : ∀ q, i q' = q → ∀ y, (⟨c (q, 1), sheetFrame f (fun x => c (x, 1)) q
      (frameChange hf f' i q' y)⟩ : TangentBundle (𝓡∂ 4) X) = ⟨j q', sheetFrame f' j q' y⟩ := by
    rintro _ rfl y
    obtain ⟨u, rfl⟩ : ∃ u, y = SpinClass.frameMap hf' q' u :=
      ⟨SpinClass.frameVector f' q' y, by
        rw [SpinClass.frameMap_apply, SpinClass.frameCoord_frameVector]⟩
    rw [hch, sheetFrame_frameMap, sheetFrame_frameMap]
    refine Bundle.TotalSpace.ext (hio q' hqO).2.symm (heq_of_eq ?_)
    rw [hout, mfderiv_comp _ hc hid]
    rfl
  -- the vector
  have hvel : frameChange hf f' i q' (surfaceVel ι' (SpinClass.frameMap hf') p v) =
      surfaceVel ι (SpinClass.frameMap hf) p v := by
    have h1 : i ∘ ι' = ι := funext hie
    rw [← h1]
    refine (hch _).trans (congrArg (SpinClass.frameMap hf (i q')) ?_)
    rw [mfderiv_comp p (by exact hid) (h'.contMDiff.mdifferentiableAt (by simp))]
    rfl
  -- the side
  let Fl : M → ℝ × ℂ →ₗ[ℝ] ℝ := fun q => (show TangentSpace (𝓡 3) q →L[ℝ] ℝ from
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F q).toLinearMap.comp (frameVectorLinear f q)
  have hFl : ∀ q u, Fl q (SpinClass.frameMap hf q u) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F q u) := fun q u =>
    congrArg (fun u => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F q u)) (hVf q u)
  have hFd : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F q := hF.mdifferentiable (by simp)
  have h0 : Fl (ι p) (surfaceVel ι (SpinClass.frameMap hf) p v) = 0 := by
    refine (hFl _ _).trans ?_
    have h1 := mfderiv_comp p (hFd _) (h.contMDiff.mdifferentiableAt (by simp))
    rw [show F ∘ ι = fun _ => b from funext hFb, mfderiv_const] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have h1 : ∀ q, i q' = q →
      0 < Fl q (frameChange hf f' i q' (SpinClass.frameMap hf' q' (w' q'))) := by
    rintro _ rfl
    rw [hch, hFl]
    have h2 := hFw' p
    rwa [mfderiv_comp _ (hFd _) hid] at h2
  rw [← hvel] at h0 ⊢
  exact isMatched_of_det J hB (hfr _ (hie p)) hn h0 ((hFl _ _).symm ▸ hFw p) (h1 _ (hie p))

end IsPlacement

end FloerAnalysis.TriangleSpinClass

end
