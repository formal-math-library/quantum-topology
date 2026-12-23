import Canon.Lemmas.Analysis.Calculus.OpenGluing
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FrameMatrix
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.StratumProduct

/-!
# Sliding along the product structure over a stratum

A family of manifolds that is a product over the stratum slides over it towards the vertex `u = 1`.
The derivatives of these maps between the fibres are continuous.

## Main definitions

* `HigherFusion.FramedFamily.slide`: the point after a slide.

## Main results

* `HigherFusion.FramedFamily.IsProduct.exists_slideFrame`: the frames of the map `τ` to the fibre
  over the vertex have a homotopy to the identity.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

/-- A smooth function on a set of points with parameters extends to an open set. -/
theorem ParameterSpace.IsSmoothOn.exists_contDiffOn {Q : ParameterSpace} [FiniteDimensional ℝ Q.Vec]
    {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Q.Points N → F}
    {S : Set (Q.Points N)} (h : Q.IsSmoothOn f S) :
    ∃ O, IsOpen O ∧ ∃ g : (Fin N → ℝ) × Q.Vec → F, ContDiffOn ℝ ∞ g O ∧
      ∀ x ∈ S, Q.toVec x ∈ O ∧ g (Q.toVec x) = f x := by
  obtain ⟨O, hO, hSO, g, hg, hgf⟩ := exists_contDiffOn_eqOn (W := Q.toVec '' S)
    (f := fun v => f (Q.ofVec v)) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨g, hg, hgf⟩ := h x hx
      refine ⟨_, inter_mem hg (eventually_nhds_toVec (eventually_nhdsWithin_iff.1 hgf)), g,
        fun v hv => (show ContDiffAt ℝ ∞ g v from hv.1).contDiffWithinAt, ?_⟩
      rintro _ ⟨hv, y, hy, rfl⟩
      have h1 : Q.ofVec (Q.toVec y) ∈ S → f (Q.ofVec (Q.toVec y)) =
        g (Q.toVec (Q.ofVec (Q.toVec y))) := hv.2
      rw [Q.ofVec_toVec] at h1
      exact (h1 hy).symm.trans (congrArg f (Q.ofVec_toVec y).symm))
  exact ⟨O, hO, g, hg, fun x hx => ⟨hSO (mem_image_of_mem _ hx),
    (hgf (mem_image_of_mem _ hx)).trans (congrArg f (Q.ofVec_toVec x))⟩⟩

namespace FramedFamily

variable {P : ParameterSpace} {j : ℕ} {W : FramedFamily (P.prod (cube j))}
  {τ σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ}

/-- **The derivatives along a product structure are continuous.** -/
theorem IsProduct.exists_hasFDerivWithinAt [FiniteDimensional ℝ P.Vec] (h : W.IsProduct τ σ) :
    ∃ L : (P.prod (cube j)).Points W.dim × (P.prod (cube j)).Point →
      (Fin W.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ), ContinuousOn L {z | z.1 ∈ W.space ∧
        z.1.2 ∈ overStratum P j ∧ z.2 ∈ overStratum P j ∧ z.2.1 = z.1.2.1} ∧
          ∀ w ∈ W.space, w.2 ∈ overStratum P j → ∀ b ∈ overStratum P j, b.1 = w.2.1 →
            HasFDerivWithinAt (fun y => σ (τ (y, w.2), b)) (L (w, b)) {y | (y, w.2) ∈ W.space}
              w.1 := by
  let Q := P.prod (cube j)
  have : FiniteDimensional ℝ Q.Vec := inferInstanceAs (FiniteDimensional ℝ (P.Vec × (Fin j → ℝ)))
  obtain ⟨O, hO, f, hf, hfτ⟩ := h.smooth_fst.exists_contDiffOn
  obtain ⟨O', hO', g, hg, hgσ⟩ := h.smooth_snd.exists_contDiffOn
  have ht : Continuous (Q.toVec (N := W.dim)) := ParameterSpace.continuous_toVec
  have hστ : ∀ w ∈ W.space, w.2 ∈ overStratum P j → ∀ b ∈ overStratum P j, b.1 = w.2.1 →
      Q.toVec (τ w, b) ∈ O' ∧ g (Q.toVec (τ w, b)) = σ (τ w, b) := fun w hw hwP b hb hbw =>
    hgσ (τ w, b) ⟨by
      change (τ w, b.1, 1) ∈ W.space
      exact hbw ▸ (h.fst w hw hwP).1, hb⟩
  refine ⟨fun z => ((fderiv ℝ g (Q.toVec (τ z.1, z.2))).comp (.inl ℝ _ _)).comp
    ((fderiv ℝ f (Q.toVec z.1)).comp (.inl ℝ _ _)), ?_, fun w hw hwP b hb hbw => ?_⟩
  · refine ContinuousOn.clm_comp (ContinuousOn.clm_comp ?_ continuousOn_const)
      (ContinuousOn.clm_comp ?_ continuousOn_const)
    · refine (hg.continuousOn_fderiv_of_isOpen hO' (by simp)).comp (ht.comp_continuousOn
        ((h.smooth_fst.continuousOn.comp continuousOn_fst fun z hz => ⟨hz.1, hz.2.1⟩).prodMk
          continuousOn_snd)) fun z hz => (hστ z.1 hz.1 hz.2.1 z.2 hz.2.2.1 hz.2.2.2).1
    · exact (hf.continuousOn_fderiv_of_isOpen hO (by simp)).comp (ht.comp_continuousOn
        continuousOn_fst) fun z hz => (hfτ z.1 ⟨hz.1, hz.2.1⟩).1
  · have h1 : HasFDerivAt f _ (Q.toVec w) := ((hf.contDiffAt (hO.mem_nhds
      (hfτ w ⟨hw, hwP⟩).1)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun y => f (y, Q.vec w.2)) _ w.1 :=
      h1.comp (f := fun y => (y, Q.vec w.2)) w.1 (hasFDerivAt_prodMk_left _ _)
    have h3 : HasFDerivAt g _ (Q.toVec (τ w, b)) := ((hg.contDiffAt (hO'.mem_nhds
      (hστ w hw hwP b hb hbw).1)).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (fun y => g (y, Q.vec b)) _ (τ w) :=
      h3.comp (f := fun y => (y, Q.vec b)) (τ w) (hasFDerivAt_prodMk_left _ _)
    rw [← (hfτ w ⟨hw, hwP⟩).2] at h4
    have h5 : ∀ y, (y, w.2) ∈ W.space → σ (τ (y, w.2), b) = g (f (y, Q.vec w.2), Q.vec b) :=
      fun y hy => ((congrArg (fun a => g (a, Q.vec b)) (hfτ (y, w.2) ⟨hy, hwP⟩).2).trans
        (hστ (y, w.2) hy hwP b hb hbw).2).symm
    have h6 := (HasFDerivAt.comp w.1 (g := fun y => g (y, Q.vec b)) h4 h2).hasFDerivWithinAt
      (s := {y | (y, w.2) ∈ W.space})
    exact (h6.congr h5 (h5 w.1 hw)).congr_fderiv (congrArg (fun a => ((fderiv ℝ g
      (Q.toVec (a, b))).comp (.inl ℝ _ _)).comp _) (hfτ w ⟨hw, hwP⟩).2)

/-- The point on the way from a parameter over the stratum to the vertex `u = 1`. -/
def ray (b : (P.prod (cube j)).Point) (t : ℝ) : (P.prod (cube j)).Point :=
  (b.1, b.2 + t • (1 - b.2))

/-- The way to the vertex lies over the stratum. -/
theorem ray_mem {b : (P.prod (cube j)).Point} (hb : b ∈ overStratum P j) (t : unitInterval) :
    ray b t ∈ overStratum P j := fun k => by
  have h := hb k
  have h0 := t.2.1
  have h1 := t.2.2
  constructor
  · change 0 < b.2 k + t * (1 - b.2 k)
    nlinarith [h.1, h.2]
  · change b.2 k + t * (1 - b.2 k) ≤ 1
    nlinarith [h.1, h.2]

/-- The point that the product structure gives over the way to the vertex. -/
def slide (τ σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ)
    (w : (P.prod (cube j)).Points W.dim) (t : ℝ) : (P.prod (cube j)).Points W.dim :=
  (σ (τ w, ray w.2 t), ray w.2 t)

/-- A slide stays in the family, over the stratum. -/
theorem IsProduct.slide_mem (h : W.IsProduct τ σ) {w : (P.prod (cube j)).Points W.dim}
    (hw : w ∈ W.space) (hwP : w.2 ∈ overStratum P j) (t : unitInterval) :
    slide τ σ w t ∈ W.space :=
  (h.snd (τ w, ray w.2 t) (h.fst w hw hwP).1 (ray_mem hwP t)).1

/-- A slide begins at the point. -/
theorem IsProduct.slide_zero (h : W.IsProduct τ σ) {w : (P.prod (cube j)).Points W.dim}
    (hw : w ∈ W.space) (hwP : w.2 ∈ overStratum P j) : slide τ σ w 0 = w := by
  have h1 : ray w.2 0 = w.2 := by simp [ray]
  simp [slide, h1, (h.fst w hw hwP).2.1]

/-- A slide ends over the vertex. -/
theorem IsProduct.slide_one (h : W.IsProduct τ σ) {w : (P.prod (cube j)).Points W.dim}
    (hw : w ∈ W.space) (hwP : w.2 ∈ overStratum P j) : slide τ σ w 1 = (τ w, w.2.1, 1) := by
  have h1 : ray w.2 1 = (w.2.1, 1) := by simp [ray]
  have h2 := h.snd (τ w, w.2.1, 1) (h.fst w hw hwP).1 fun k => ⟨one_pos, le_rfl⟩
  have h3 : σ (τ w, w.2.1, 1) = τ w := (h.one _ h2.1 rfl).symm.trans h2.2
  simp [slide, h1, h3]

/-- Slides are continuous. -/
theorem IsProduct.continuousOn_slide (h : W.IsProduct τ σ) :
    ContinuousOn (fun z : (P.prod (cube j)).Points W.dim × unitInterval => slide τ σ z.1 z.2)
      ({w ∈ W.space | w.2 ∈ overStratum P j} ×ˢ univ) := by
  have hr : Continuous fun z : (P.prod (cube j)).Points W.dim × unitInterval =>
      ray z.1.2 (z.2 : ℝ) := by
    unfold ray
    fun_prop
  refine ContinuousOn.prodMk (h.smooth_snd.continuousOn.comp ((h.smooth_fst.continuousOn.comp
    continuousOn_fst fun z hz => hz.1).prodMk hr.continuousOn) fun z hz => ?_) hr.continuousOn
  exact ⟨(h.fst z.1 hz.1.1 hz.1.2).1, ray_mem hz.1.2 z.2⟩

/-- **The derivatives of the slides** are continuous, and isomorphisms of the tangent spaces. -/
theorem IsProduct.exists_slideDeriv [FiniteDimensional ℝ P.Vec] (h : W.IsProduct τ σ) :
    ∃ L : (P.prod (cube j)).Points W.dim × unitInterval → (Fin W.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ),
      ContinuousOn L ({w ∈ W.space | w.2 ∈ overStratum P j} ×ˢ univ) ∧
        ∀ w ∈ W.space, w.2 ∈ overStratum P j → (∀ v ∈ W.tangent w, L (w, 0) v = v) ∧
          ∀ t : unitInterval, HasFDerivWithinAt (fun y => (slide τ σ (y, w.2) t).1) (L (w, t))
            {y | (y, w.2) ∈ W.space} w.1 ∧
              MapsTo (L (w, t)) (W.tangent w) (W.tangent (slide τ σ w t)) ∧
                InjOn (L (w, t)) (W.tangent w) := by
  obtain ⟨L, hL, hLd⟩ := h.exists_hasFDerivWithinAt
  have hr : Continuous fun z : (P.prod (cube j)).Points W.dim × unitInterval =>
      ray z.1.2 (z.2 : ℝ) := by
    unfold ray
    fun_prop
  refine ⟨fun z => L (z.1, ray z.1.2 z.2), hL.comp (continuous_fst.prodMk hr).continuousOn
    fun z hz => ⟨hz.1.1, hz.1.2, ray_mem hz.1.2 z.2, rfl⟩, fun w hw hwP => ⟨?_, fun t => ?_⟩⟩
  · have h1 : ray w.2 ((0 : unitInterval) : ℝ) = w.2 := by simp [ray]
    have h2 := (hLd w hw hwP w.2 hwP rfl).unique_on ((hasFDerivWithinAt_id w.1 _).congr
      (fun y hy => (h.fst (y, w.2) hy hwP).2.1) (h.fst w hw hwP).2.1)
    exact fun v hv => (congrArg (fun b => L (w, b) v) h1).trans (h2 hv)
  · have h1 := hLd w hw hwP (ray w.2 t) (ray_mem hwP t) rfl
    have h2 : (fun y => σ (τ (y, w.2), ray w.2 t)) '' {y | (y, w.2) ∈ W.space} ⊆
        {y | (y, ray w.2 t) ∈ W.space} := by
      rintro _ ⟨y, hy, rfl⟩
      exact h.slide_mem (w := (y, w.2)) hy hwP t
    refine ⟨h1, fun v hv => tangentConeAt_mono h2 (h1.mapsTo_tangent_cone hv), ?_⟩
    have h3 := hLd (slide τ σ w t) (h.slide_mem hw hwP t) (ray_mem hwP t) w.2 hwP rfl
    have h4 : ∀ y, (y, w.2) ∈ W.space → σ (τ (slide τ σ (y, w.2) t), w.2) = y := fun y hy => by
      have h5 := h.fst (y, w.2) hy hwP
      exact (congrArg (fun a => σ (a, w.2)) (h.snd (τ (y, w.2), ray w.2 t) h5.1
        (ray_mem hwP t)).2).trans h5.2.1
    have h5 := (HasFDerivWithinAt.comp w.1 (g := fun y => σ (τ (y, ray w.2 t), w.2))
      (f := fun y => σ (τ (y, w.2), ray w.2 t)) h3 h1 (mapsTo_iff_image_subset.2 h2)).unique_on
        ((hasFDerivWithinAt_id w.1 _).congr (fun y hy => h4 y hy) (h4 w.1 hw))
    exact fun v hv v' hv' e => (h5 hv).symm.trans ((congrArg _ e).trans (h5 hv'))

/-- **The frames along a product structure.**  The derivatives of the map to the fibre over the
vertex are matrices in terms of the solid framing, and a slide leads from them to the identity. -/
theorem IsProduct.exists_slideFrame [FiniteDimensional ℝ P.Vec] (h : W.IsProduct τ σ)
    (hW : W.IsManifold (overCube P j)) :
    ∃ M : (P.prod (cube j)).Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ,
      ContinuousOn (fun z : (P.prod (cube j)).Points W.dim × unitInterval => M z.1 z.2)
        ({w ∈ W.space | w.2 ∈ overStratum P j} ×ˢ univ) ∧
          ∀ w ∈ W.space, w.2 ∈ overStratum P j → (∀ t, 0 < (M w t).det) ∧ M w 1 = 1 ∧
            ∃ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ),
              HasFDerivWithinAt (fun y => τ (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1 ∧
                ∀ v ∈ W.tangent w, W.frame (τ w, w.2.1, 1) *ᵥ L v = M w 0 *ᵥ (W.frame w *ᵥ v) := by
  obtain ⟨L, hL, hLd⟩ := h.exists_slideDeriv
  obtain ⟨M, hM, -, hM'⟩ := hW.exists_pathMatrix (S := {w ∈ W.space | w.2 ∈ overStratum P j})
    (fun w hw => hw.1) (y := fun z => slide τ σ z.1 z.2) (L := L) h.continuousOn_slide
    (fun z hz => h.slide_mem hz.1.1 hz.1.2 z.2)
    ((hL.comp continuousOn_fst fun z hz => hz.1).clm_apply continuousOn_snd)
    (fun w hw t => ((hLd w hw.1 hw.2).2 t).2.1) (fun w hw t => ((hLd w hw.1 hw.2).2 t).2.2)
    fun w hw => ⟨h.slide_zero hw.1 hw.2, (hLd w hw.1 hw.2).1⟩
  have hs : Continuous fun z : (P.prod (cube j)).Points W.dim × unitInterval =>
      (z.1, unitInterval.symm z.2) := by fun_prop
  refine ⟨fun w t => M w (unitInterval.symm t), hM.comp hs.continuousOn fun z hz => ⟨hz.1, trivial⟩,
    fun w hw hwP => ⟨fun t => ((hM' w ⟨hw, hwP⟩).2 _).1, ?_, L (w, 1), ?_, fun v hv => ?_⟩⟩
  · simpa using (hM' w ⟨hw, hwP⟩).1
  · refine ((hLd w hw hwP).2 1).1.congr (fun y hy => ?_) ?_
    · exact (congrArg Prod.fst (h.slide_one (w := (y, w.2)) hy hwP)).symm
    · exact (congrArg Prod.fst (h.slide_one hw hwP)).symm
  · rw [← h.slide_one hw hwP]
    simpa using (((hM' w ⟨hw, hwP⟩).2 1).2 v hv).1.symm

end FramedFamily

end HigherFusion

end
