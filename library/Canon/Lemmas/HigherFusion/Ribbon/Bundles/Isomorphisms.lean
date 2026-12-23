import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Vectors

/-!
# Isomorphisms of families of framed manifolds

A diffeomorphism over the parameters that maps walls onto walls is an isomorphism of families of
framed manifolds if its derivative is joined to the identity through invertible matrices.

## Main definitions

* `HigherFusion.FramedFamily.IsSmoothMap`: the smooth maps over the parameters, walls to walls.
* `HigherFusion.FramedFamily.IsIsoFrame`: paths of matrices from the derivative to the identity.

## Main results

* `HigherFusion.FramedFamily.IsIsoFrame.exists_iso`: the isomorphism.
-/

open Set Filter Topology
open scoped ContDiff Matrix unitInterval

noncomputable section

namespace HigherFusion

namespace FramedFamily

variable {Q : ParameterSpace} {W W' : FramedFamily Q} {C : Set Q.Point}
  {f : Q.Points W.dim → Fin W'.dim → ℝ} {g : Q.Points W'.dim → Fin W.dim → ℝ}
  {F : Q.Points W.dim → I → Matrix (Fin 3) (Fin 3) ℝ}

/-- The part of a family over a set of parameters. -/
def over (W : FramedFamily Q) (C : Set Q.Point) : Set (Q.Points W.dim) := {w ∈ W.space | w.2 ∈ C}

/-- Vectors tangent to a wall are tangent to the manifold. -/
theorem tangentConeAt_wall_subset (hs : W.wall ⊆ W.space) (w : Q.Points W.dim) :
    tangentConeAt ℝ {y | (y, w.2) ∈ W.wall} w.1 ⊆ W.tangent w :=
  tangentConeAt_mono fun _ hy => hs hy

/-- The map `f` is a smooth map of the parts over `C` of two families and maps walls to walls. -/
structure IsSmoothMap (W W' : FramedFamily Q) (C : Set Q.Point)
    (f : Q.Points W.dim → Fin W'.dim → ℝ) : Prop where
  mapsTo : ∀ w ∈ W.over C, (f w, w.2) ∈ W'.space
  mapsTo_wall : ∀ w ∈ W.wall, w.2 ∈ C → (f w, w.2) ∈ W'.wall
  contDiffOn : ContDiffOn ℝ ∞ (fun v => f (Q.ofVec v)) (Q.ofVec ⁻¹' W.over C)

namespace IsSmoothMap

/-- Smooth maps are continuous. -/
theorem continuousOn (hf : W.IsSmoothMap W' C f) : ContinuousOn f (W.over C) := by
  have hv : Continuous (Q.toVec : Q.Points W.dim → _) :=
    continuous_fst.prodMk (Q.continuous_vec.comp' continuous_snd)
  refine (hf.contDiffOn.continuousOn.comp hv.continuousOn fun w hw => ?_).congr fun w _ =>
    congrArg f (Q.ofVec_toVec w).symm
  exact (congrArg (· ∈ W.over C) (Q.ofVec_toVec w)).mpr hw

/-- Smooth maps are differentiable on the members of a family. -/
theorem exists_hasFDerivWithinAt (hf : W.IsSmoothMap W' C f) {w : Q.Points W.dim}
    (hw : w ∈ W.over C) : ∃ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ),
      HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1 := by
  have e (y : Fin W.dim → ℝ) : Q.ofVec (y, Q.vec w.2) = (y, w.2) := Q.ofVec_toVec (y, w.2)
  have hw' : (w.1, Q.vec w.2) ∈ Q.ofVec ⁻¹' W.over C := (congrArg (· ∈ W.over C) (e w.1)).mpr hw
  have h := ((hf.contDiffOn _ hw').differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hs : MapsTo (fun y => (y, Q.vec w.2)) {y | (y, w.2) ∈ W.space} (Q.ofVec ⁻¹' W.over C) :=
    fun y hy => (congrArg (· ∈ W.over C) (e y)).mpr ⟨hy, hw.2⟩
  have h' := h.comp (f := fun y => (y, Q.vec w.2)) w.1
    (hasFDerivAt_prodMk_left w.1 (Q.vec w.2)).hasFDerivWithinAt hs
  exact ⟨_, h'.congr_of_eventuallyEq (.of_forall fun y => congrArg f (e y).symm)
    (congrArg f (e w.1).symm)⟩

/-- The derivative of a smooth map with a smooth left inverse is injective on tangent vectors. -/
theorem apply_mem_tangent (hf : W.IsSmoothMap W' C f) (hgf : ∀ w ∈ W.over C, g (f w, w.2) = w.1)
    {w : Q.Points W.dim} (hw : w ∈ W.over C) {L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ)}
    (hL : HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1)
    {L' : (Fin W'.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ)}
    (hL' : HasFDerivWithinAt (fun y => g (y, w.2)) L' {y | (y, w.2) ∈ W'.space} (f w))
    {v : Fin W.dim → ℝ} (hv : v ∈ W.tangent w) : L v ∈ W'.tangent (f w, w.2) ∧ L' (L v) = v := by
  have hm : MapsTo (fun y => f (y, w.2)) {y | (y, w.2) ∈ W.space} {y | (y, w.2) ∈ W'.space} :=
    fun y hy => hf.mapsTo (y, w.2) ⟨hy, hw.2⟩
  refine ⟨tangentConeAt_mono hm.image_subset (hL.mapsTo_tangent_cone hv), ?_⟩
  have h := HasFDerivWithinAt.comp (f := fun y => f (y, w.2)) w.1 hL' hL hm
  have h' := (hasFDerivWithinAt_id (𝕜 := ℝ) w.1 {y | (y, w.2) ∈ W.space}).congr
    (fun y hy => hgf (y, w.2) ⟨hy, hw.2⟩) (hgf w hw)
  exact h.unique_on h' hv

/-- The derivative of a smooth map takes vectors tangent to a wall to such vectors. -/
theorem apply_mem_tangentConeAt_wall (hf : W.IsSmoothMap W' C f) (hs : W.wall ⊆ W.space)
    {w : Q.Points W.dim} (hC : w.2 ∈ C) {L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ)}
    (hL : HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1)
    {v : Fin W.dim → ℝ} (hv : v ∈ tangentConeAt ℝ {y | (y, w.2) ∈ W.wall} w.1) :
    L v ∈ tangentConeAt ℝ {y | (y, w.2) ∈ W'.wall} (f w) := by
  have hm : MapsTo (fun y => f (y, w.2)) {y | (y, w.2) ∈ W.wall} {y | (y, w.2) ∈ W'.wall} :=
    fun y hy => hf.mapsTo_wall (y, w.2) hy hC
  exact tangentConeAt_mono hm.image_subset ((hL.mono fun y hy => hs hy).mapsTo_tangent_cone hv)

end IsSmoothMap

/-- The matrices `F` are a continuous family of paths to `1` of matrices of positive determinant.
At time zero they are, in terms of the frames, the derivative of the map `f`. -/
structure IsIsoFrame (W W' : FramedFamily Q) (C : Set Q.Point)
    (f : Q.Points W.dim → Fin W'.dim → ℝ) (F : Q.Points W.dim → I → Matrix (Fin 3) (Fin 3) ℝ) :
    Prop where
  continuousOn : ContinuousOn (fun z : Q.Points W.dim × I => F z.1 z.2) (W.over C ×ˢ univ)
  det_pos : ∀ w ∈ W.over C, ∀ t, 0 < (F w t).det
  frame_one : ∀ w ∈ W.over C, F w 1 = 1
  hasFDerivWithinAt : ∀ w ∈ W.over C, ∃ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ),
    HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1 ∧
      ∀ v ∈ W.tangent w, W'.frame (f w, w.2) *ᵥ L v = F w 0 *ᵥ (W.frame w *ᵥ v)

namespace IsIsoFrame

variable (hf : W.IsSmoothMap W' C f) (hg : W'.IsSmoothMap W C g)
  (hgf : ∀ w ∈ W.over C, g (f w, w.2) = w.1) (hfg : ∀ z ∈ W'.over C, f (g z, z.2) = z.1)
  (hF : W.IsIsoFrame W' C f F)

include hg hfg hF

/-- The inverse matrices belong to the inverse map. -/
theorem inv : W'.IsIsoFrame W C g fun z t => (F (g z, z.2) t)⁻¹ := by
  have hm : ∀ z ∈ W'.over C, (g z, z.2) ∈ W.over C := fun z hz => ⟨hg.mapsTo z hz, hz.2⟩
  have hu : ∀ z ∈ W'.over C, ∀ t, IsUnit (F (g z, z.2) t).det := fun z hz t =>
    (hF.det_pos _ (hm z hz) t).ne'.isUnit
  refine ⟨?_, fun z hz t => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h : ContinuousOn (fun z : Q.Points W'.dim × I => F (g z.1, z.1.2) z.2)
        (W'.over C ×ˢ univ) := by
      refine hF.continuousOn.comp (f := fun z : Q.Points W'.dim × I => ((g z.1, z.1.2), z.2)) ?_
        fun z hz => ⟨hm z.1 hz.1, trivial⟩
      exact ((hg.continuousOn.comp continuousOn_fst fun z hz => hz.1).prodMk (by fun_prop)).prodMk
        continuousOn_snd
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ((continuous_id.matrix_det.comp_continuousOn h).inv₀ fun z hz => ?_).smul
      (continuous_id.matrix_adjugate.comp_continuousOn h)
    exact (hF.det_pos _ (hm z.1 hz.1) z.2).ne'
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (hF.det_pos _ (hm z hz) t)
  · rw [hF.frame_one _ (hm z hz), inv_one]
  · obtain ⟨L, hL, hLF⟩ := hF.hasFDerivWithinAt _ (hm z hz)
    obtain ⟨L', hL'⟩ := hg.exists_hasFDerivWithinAt hz
    refine ⟨L', hL', fun v hv => ?_⟩
    have e : f (g z, z.2) = z.1 := hfg z hz
    have h := hg.apply_mem_tangent hfg hz hL' hL hv
    have h1 := hLF _ h.1
    rw [h.2, e] at h1
    rw [← Prod.mk.eta (p := z), h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hu z hz 0),
      Matrix.one_mulVec]

include hf hgf

/-- A smooth map with a smooth inverse and with such matrices is a framed map. -/
theorem isFramedMap (hs : W.wall ⊆ W.space) (hs' : W'.wall ⊆ W'.space) :
    W.IsFramedMap W' id C ((W.over C).indicator f) ((W.over C).indicator F) := by
  have hfi : ∀ w ∈ W.over C, (W.over C).indicator f w = f w := fun w hw => indicator_of_mem hw f
  have hFi : ∀ w ∈ W.over C, (W.over C).indicator F w = F w := fun w hw => indicator_of_mem hw F
  have hn : ∀ w, ¬(w ∈ W.space ∧ w.2 ∈ C) → w ∉ W.over C := fun w hw => hw
  refine ⟨fun w hw => ⟨indicator_of_notMem (hn w hw) f, indicator_of_notMem (hn w hw) F⟩,
    fun w hw hC => ?_, ?_, ?_, fun w hw hC => ?_, fun w hw hC t _ => ?_, fun w hw hC => ?_,
    fun w hw hC h => ?_, fun w hw hC => ?_, fun K hK hKc => ?_⟩
  · rw [hfi w ⟨hw, hC⟩]
    exact hf.mapsTo w ⟨hw, hC⟩
  · exact hf.contDiffOn.congr fun v hv => hfi _ hv
  · exact hF.continuousOn.congr fun z hz => congrFun (hFi _ hz.1) z.2
  · obtain ⟨L, hL, hLF⟩ := hF.hasFDerivWithinAt w ⟨hw, hC⟩
    refine ⟨L, hL.congr (fun y hy => hfi (y, w.2) ⟨hy, hC⟩) (hfi w ⟨hw, hC⟩), fun v hv => ?_⟩
    rw [hfi w ⟨hw, hC⟩, hFi w ⟨hw, hC⟩]
    exact hLF v hv
  · rw [hFi w ⟨hw, hC⟩]
    exact hF.det_pos w ⟨hw, hC⟩ t
  · rw [hFi w ⟨hw, hC⟩]
    exact hF.frame_one w ⟨hw, hC⟩
  · rw [hFi w ⟨hw, hC⟩] at h
    exact absurd h (hF.det_pos w ⟨hw, hC⟩ 0).ne'
  · have hw' : w ∈ W.over C := ⟨hs hw, hC⟩
    rw [hfi w hw', hFi w hw']
    refine ⟨hf.mapsTo_wall w hw hC, ?_⟩
    obtain ⟨L, hL, hLF⟩ := hF.hasFDerivWithinAt w hw'
    have hz : (f w, w.2) ∈ W'.over C := ⟨hf.mapsTo w hw', hC⟩
    obtain ⟨L', hL'⟩ := hg.exists_hasFDerivWithinAt hz
    rw [wallPlane, wallPlane, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨L v, hf.apply_mem_tangentConeAt_wall hs hC hL hv,
        hLF v (tangentConeAt_wall_subset hs w hv)⟩
    · rintro _ ⟨v, hv, rfl⟩
      have e : g (f w, w.2) = w.1 := hgf w hw'
      have hv' := hg.apply_mem_tangentConeAt_wall hs' hC hL' hv
      rw [e] at hv'
      refine ⟨L' v, hv', (hLF _ (tangentConeAt_wall_subset hs w hv')).symm.trans ?_⟩
      exact congrArg _ (hg.apply_mem_tangent hfg hz hL' (e.symm ▸ hL)
        (tangentConeAt_wall_subset hs' (f w, w.2) hv)).2
  · have h : {w ∈ W.space | w.2 ∈ C ∧ ((W.over C).indicator f w, w.2) ∈ K} =
        (fun z => (g z, z.2)) '' K := by
      refine Subset.antisymm (fun w hw => ?_) ?_
      · rw [mem_ofPred, hfi w ⟨hw.1, hw.2.1⟩] at hw
        exact ⟨_, hw.2.2, Prod.ext (hgf w ⟨hw.1, hw.2.1⟩) rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : z ∈ W'.over C := hK hz
        refine ⟨hg.mapsTo z hz', hz'.2, ?_⟩
        rw [hfi _ ⟨hg.mapsTo z hz', hz'.2⟩]
        exact (congrArg (fun y => (y, z.2) ∈ K) (hfg z hz')).mpr hz
    rw [h]
    exact hKc.image_of_continuousOn ((hg.continuousOn.mono hK).prodMk continuous_snd.continuousOn)

/-- **A diffeomorphism whose derivative is joined to the identity is an isomorphism** of families
of framed manifolds. -/
theorem exists_iso (hs : W.wall ⊆ W.space) (hs' : W'.wall ⊆ W'.space) :
    ∃ e : W.Iso W' C, (∀ w ∈ W.over C, e.hom w = f w ∧ e.homFrame w = F w) ∧
      ∀ z ∈ W'.over C, e.inv z = g z := by
  have hF' := hF.inv hg hfg
  have hm : ∀ w ∈ W.over C, (f w, w.2) ∈ W'.over C := fun w hw => ⟨hf.mapsTo w hw, hw.2⟩
  have hm' : ∀ z ∈ W'.over C, (g z, z.2) ∈ W.over C := fun z hz => ⟨hg.mapsTo z hz, hz.2⟩
  have hfi : ∀ w ∈ W.over C, (W.over C).indicator f w = f w := fun w hw => indicator_of_mem hw f
  have hFi : ∀ w ∈ W.over C, (W.over C).indicator F w = F w := fun w hw => indicator_of_mem hw F
  have hgi : ∀ z ∈ W'.over C, (W'.over C).indicator g z = g z := fun z hz => indicator_of_mem hz g
  refine ⟨⟨_, _, _, _, hF.isFramedMap hf hg hgf hfg hs hs', hF'.isFramedMap hg hf hfg hgf hs' hs,
    fun w hw hC => ?_, fun z hz hC => ?_⟩, fun w hw => ⟨hfi w hw, hFi w hw⟩, hgi⟩
  · have hw' : w ∈ W.over C := ⟨hw, hC⟩
    have e : (g (f w, w.2), w.2) = w := Prod.ext (hgf w hw') rfl
    rw [hfi w hw', hFi w hw', hgi _ (hm w hw'), indicator_of_mem (hm w hw')]
    refine ⟨hgf w hw', fun t => ?_⟩
    change (F (g (f w, w.2), w.2) t)⁻¹ * F w t = 1
    rw [e]
    exact Matrix.nonsing_inv_mul _ (hF.det_pos w hw' t).ne'.isUnit
  · have hz' : z ∈ W'.over C := ⟨hz, hC⟩
    rw [hgi z hz', hfi _ (hm' z hz'), hFi _ (hm' z hz'), indicator_of_mem hz']
    exact ⟨hfg z hz', fun t => Matrix.mul_nonsing_inv _ (hF.det_pos _ (hm' z hz') t).ne'.isUnit⟩

end IsIsoFrame

end FramedFamily

end HigherFusion

end
