/-
Fillings carried inside a ball of the 0-handle.
-/
import Canon.Lemmas.Lasagna.BallConjugate
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.SurfaceFrames
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.Lasagna.TwoHandle.Inverse
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Defs
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Raise

/-!
# Fillings carried inside the 0-handle

A filling carried from a standard filling of radius `ρ` within a compact subset of the open ball
`g (ρ B)` is standard of radius `ρ`, with the same value: in the coordinates of the ball it is the
image of the diagram under an isotopy rel boundary, with a homotopic framing.

## Main results

* `Lasagna.HandleChart.IsStandard.exists_of_isCarriedWithin`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- A field whose vectors at the points of a surface all belong to its framing is the framing. -/
theorem Surface.normal_eq_image (S : Surface I M) {Z : M → TangentBundle I M}
    (h : ∀ x ∈ S.carrier, (Z x).proj = x ∧ Z x ∈ S.normal) : S.normal = Z '' S.carrier := by
  refine Subset.antisymm (fun v hv => ?_) (image_subset_iff.2 fun x hx => (h x hx).2)
  have hx := S.proj_mem_carrier_of_mem_normal hv
  exact ⟨v.proj, hx, (S.eq_of_mem_normal hv (h _ hx).2 (h _ hx).1.symm).symm⟩

end Surface

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable {H : HandleChart o g η T} {k : (Fin m → ℕ) × (Fin m → ℕ)} {ρ : ℝ} {ι : Type}
  [Fintype ι] {Ls : ι → SphereLink}

/-- A map which commutes with `θ` through the ball carries the positive bases of a part in the
ball to those of the part of the image. -/
theorem frames_eq_of_conjugate {F G : Surface (𝓡∂ 4) W} {D D' E : Diagram Ls (cable T k)}
    {b : Ball o} {θ : W → W} {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hfr : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ) '' F.frames =
      G.frames)
    (hDf : {q | q ∈ F.frames ∧ q.1.proj ∈ b.image} =
      Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) ''
        D.surface.frames)
    (hDf' : {q | q ∈ G.frames ∧ q.1.proj ∈ b.image} =
      Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) ''
        D'.surface.frames)
    (hiff : ∀ x, θ x ∈ b.image ↔ x ∈ b.image)
    (hcomm : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        tangentMap (𝓡 4) (𝓡∂ 4) b.toFun (tangentMap (𝓡 4) (𝓡 4) f v) =
          tangentMap (𝓡∂ 4) (𝓡∂ 4) θ (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun v))
    (hEf : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' D.surface.frames =
      E.surface.frames) :
    E.surface.frames = D'.surface.frames := by
  have hinj : InjOn (Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)
      (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun))
      {q | q.1.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
        q.2.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} := fun q hq q' hq' e' =>
    Prod.ext (b.injOn_tangentMap hq.1 hq'.1 (congrArg Prod.fst e'))
      (b.injOn_tangentMap hq.2 hq'.2 (congrArg Prod.snd e'))
  refine (hinj.image_eq_image_iff (fun q hq =>
    ⟨E.carrier_subset' (E.surface.proj_mem_carrier_of_mem_frames hq).1,
      E.carrier_subset' (E.surface.proj_mem_carrier_of_mem_frames hq).2⟩) fun q hq =>
    ⟨D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_frames hq).1,
      D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_frames hq).2⟩).1 ?_
  rw [← hDf', ← hEf, image_image]
  have hmap : ∀ p ∈ D.surface.frames,
      Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)
          (Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) p) =
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ)
          (Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) p) :=
    fun p hp => Prod.ext
      (hcomm _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hp).1))
      (hcomm _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hp).2))
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hq, hqb⟩ := hDf.symm.subset (mem_image_of_mem _ hp)
    simp only [hmap p hp]
    exact ⟨hfr ▸ mem_image_of_mem _ hq, (hiff _).2 hqb⟩
  · rintro ⟨hq, hqb⟩
    obtain ⟨p', hp', rfl⟩ := hfr.symm.subset hq
    obtain ⟨p, hp, rfl⟩ := hDf.subset ⟨hp', (hiff _).1 hqb⟩
    exact ⟨p, hp, hmap p hp⟩

omit [T2Space W] in
/-- The inverse of the ball reads the differential of `θ` as that of `f`. -/
theorem tangentMap_inverse_conjugate {b : Ball o} {U : Set (EuclideanSpace ℝ (Fin 4))}
    {Fi : W → EuclideanSpace ℝ (Fin 4)} {θ : W → W}
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hcU : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ U)
    (hFit : ∀ u : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)), u.proj ∈ U →
      tangentMap (𝓡∂ 4) (𝓡 4) Fi (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun u) = u)
    (hfc : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hcomm : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        tangentMap (𝓡 4) (𝓡∂ 4) b.toFun (tangentMap (𝓡 4) (𝓡 4) f v) =
          tangentMap (𝓡∂ 4) (𝓡∂ 4) θ (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun v))
    (v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (hv : v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    tangentMap (𝓡∂ 4) (𝓡 4) Fi
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun v)) =
      tangentMap (𝓡 4) (𝓡 4) f v := by
  rw [← hcomm v hv]
  exact hFit _ (hcU (hfc _ hv))

omit [T2Space W] in
/-- The inverse of the ball and `θ` keep a vector out of the span of two others. -/
theorem notMem_span_conjugate {V : Set W} {Fi : W → EuclideanSpace ℝ (Fin 4)}
    (hFio : ∀ x ∈ V, o.PreservesAt (Manifold.Orientation.euclidean 4) Fi x)
    (θ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) {v a c : TangentBundle (𝓡∂ 4) W} (ha : a.proj = v.proj)
    (hc : c.proj = v.proj) (hv : θ v.proj ∈ V)
    (h : (v.snd : EuclideanSpace ℝ (Fin 4)) ∉
      Submodule.span ℝ ({a.snd, c.snd} : Set (EuclideanSpace ℝ (Fin 4)))) :
    ((tangentMap (𝓡∂ 4) (𝓡 4) Fi (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ v)).snd :
        EuclideanSpace ℝ (Fin 4)) ∉
      Submodule.span ℝ ({(tangentMap (𝓡∂ 4) (𝓡 4) Fi (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ a)).snd,
        (tangentMap (𝓡∂ 4) (𝓡 4) Fi (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ c)).snd} :
          Set (EuclideanSpace ℝ (Fin 4))) := by
  have h1 := tangentMap_notMem_span_of_injective (I := 𝓡∂ 4) (I' := 𝓡∂ 4) θ ha hc
    ((θ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective h
  refine tangentMap_notMem_span_of_injective (I := 𝓡∂ 4) (I' := 𝓡 4) Fi (congrArg θ ha)
    (congrArg θ hc) ?_ h1
  obtain ⟨A', hA', -⟩ := hFio _ hv
  exact fun x y e => A'.injective ((hA' x).trans (e.trans (hA' y).symm))

/-- In the coordinates of the ball the image of the old diagram and the new one differ by the
homotopy of the framings only, so they are isotopic rel boundary. -/
theorem isIsotopicRel_of_conjugate (hm : IsHandleMaps o T g η)
    {F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    {D D' E : Diagram Ls (cable T k)} (hF : H.IsStandard ρ D F) (hG : H.IsStandard ρ D' G)
    {b : Ball o} (hbf : b.toFun = fun p => g (ρ • p)) {C : Set W}
    (hCρ : C ⊆ b.toFun '' Metric.ball 0 1) {θ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hθC : ∀ x ∉ C, θ x = x)
    {M : ℝ → W → TangentBundle (𝓡∂ 4) W}
    (hball : ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      θ ((F.ball j).toFun p) = (G.ball j).toFun p)
    (hcar : θ '' F.surface.carrier = G.surface.carrier)
    (hfr : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ) ''
      F.surface.frames = G.surface.frames)
    (hMc : ContinuousOn (uncurry M) (Icc (0 : ℝ) 1 ×ˢ F.surface.carrier))
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ F.surface.carrier,
      (M u x).proj = x ∧ (x ∉ C ∨ x ∈ F.surface.boundary → M u x = M 0 x))
    (hMt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ F.surface.frames,
      ((M u p.1.proj).snd : EuclideanSpace ℝ (Fin 4)) ∉
        Submodule.span ℝ ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4))))
    (hFn : F.surface.normal = M 0 '' F.surface.carrier)
    (hGn : G.surface.normal = tangentMap (𝓡∂ 4) (𝓡∂ 4) θ '' (M 1 '' F.surface.carrier))
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hfs : ContDiff ℝ ∞ f)
    (hfb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧ b.toFun (f p) = θ (b.toFun p))
    (hE : IsImageUnder f D.ball D.surface E.ball E.surface) :
    E.IsIsotopicRel D' := by
  obtain ⟨hEb, hEc, hEf, hEn⟩ := hE
  obtain ⟨hDc, hDf, hDn⟩ := hF.inter_image hm hbf
  obtain ⟨hDc', hDf', hDn'⟩ := hG.inter_image hm hbf
  have hBb : b.toFun '' Metric.ball 0 1 ⊆ b.image := image_mono ball_subset_closedBall
  have hiff : ∀ x, θ x ∈ b.image ↔ x ∈ b.image :=
    mem_iff_of_forall_eq θ.injective (hCρ.trans hBb) hθC
  obtain ⟨U, V, Fi, -, hcU, hV, hVU, hFi, -, hFib, -, -, hFio, hFit, -⟩ := b.exists_inverse
  have hbV : b.image ⊆ V := hVU ▸ image_mono hcU
  have hfd : ∀ p, MDifferentiableAt (𝓡 4) (𝓡 4) f p := hfs.contMDiff.mdifferentiable (by simp)
  -- the differentials commute
  have hcomm : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        tangentMap (𝓡 4) (𝓡∂ 4) b.toFun (tangentMap (𝓡 4) (𝓡 4) f v) =
          tangentMap (𝓡∂ 4) (𝓡∂ 4) θ (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun v) := fun v hv => by
    rw [← tangentMap_comp_at v (b.mdifferentiableAt_toFun (hfb _ hv).1) (hfd _),
      ← tangentMap_comp_at v (θ.mdifferentiable (by simp) _) (b.mdifferentiableAt_toFun hv)]
    exact tangentMap_eq_of_eqOn_closedBall (fun p hp => (hfb p hp).2) hv
      ((b.mdifferentiableAt_toFun (hfb _ hv).1).comp _ (hfd _))
      ((θ.mdifferentiable (by simp) _).comp _ (b.mdifferentiableAt_toFun hv))
  have hEball : E.surface.carrier ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := E.carrier_subset'
  have hEc' : b.toFun '' E.surface.carrier = θ '' (b.toFun '' D.surface.carrier) := by
    rw [← hEc, image_image, image_image]
    exact image_congr fun p hp => (hfb p (D.carrier_subset' hp)).2
  have hc : E.surface.carrier = D'.surface.carrier := by
    refine (b.injOn_closedBall.image_eq_image_iff hEball D'.carrier_subset').1 ?_
    rw [hEc', ← hDc, ← hDc', image_inter (f := ⇑θ) θ.injective, hcar]
    refine congrArg _
      (Subset.antisymm (image_subset_iff.2 fun x hx => (hiff x).2 hx) fun x hx => ?_)
    exact ⟨θ.symm x, (hiff _).1 (by rwa [Diffeomorph.apply_symm_apply]), θ.apply_symm_apply x⟩
  have hf : E.surface.frames = D'.surface.frames :=
    frames_eq_of_conjugate hfr hDf hDf' hiff hcomm hEf
  -- the fields
  let Z : ℝ → EuclideanSpace ℝ (Fin 4) → TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
    fun u y => tangentMap (𝓡∂ 4) (𝓡 4) Fi
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ (M u (θ.symm (b.toFun y))))
  have hpre : ∀ y ∈ E.surface.carrier, θ.symm (b.toFun y) ∈ F.surface.carrier ∧
      b.toFun y ∈ b.image := fun y hy => by
    refine ⟨?_, mem_image_of_mem _ (hEball hy)⟩
    obtain ⟨x, hx, e⟩ := hEc'.subset (mem_image_of_mem _ hy)
    rw [← e, Diffeomorph.symm_apply_apply]
    exact (hDc.symm.subset hx).1
  have hθM : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ E.surface.carrier,
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ (M u (θ.symm (b.toFun y)))).proj = b.toFun y :=
    fun u hu y hy => by
      rw [tangentMap_proj, (hM u hu _ (hpre y hy).1).1, Diffeomorph.apply_symm_apply]
  have hZp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ E.surface.carrier, (Z u y).proj = y := fun u hu y hy => by
    show Fi _ = y
    rw [hθM u hu y hy, hFib y (hcU (hEball hy))]
  have hZs : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ E.surface.carrier,
      (⟨y, (Z u y).snd⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = Z u y :=
    fun u hu y hy => Bundle.TotalSpace.ext (hZp u hu y hy).symm HEq.rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine Diagram.isIsotopicRel_of_fields E D' (fun j p hp => ?_) hc hf
    (fun u y => (Z u y).snd) ?_ ?_ ?_ (fun u hu q hq => ?_) fun u hu y hy => ?_
  · refine b.injOn_closedBall (ball_subset_closedBall (E.image_subset' j (mem_image_of_mem _ hp)))
      (ball_subset_closedBall (D'.image_subset' j (mem_image_of_mem _ hp))) ?_
    rw [hEb j p hp,
      (hfb _ (ball_subset_closedBall (D.image_subset' j (mem_image_of_mem _ hp)))).2, hbf]
    exact ((congrArg θ (hF.2.1 j p hp)).symm.trans (hball j p hp)).trans (hG.2.1 j p hp)
  · have hin : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
        tangentMap (𝓡∂ 4) (𝓡∂ 4) θ (M q.1 (θ.symm (b.toFun q.2))))
        (Icc 0 1 ×ˢ E.surface.carrier) := by
      refine (θ.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn (hMc.comp
        (continuousOn_fst.prodMk (θ.symm.continuous.comp_continuousOn ?_))
        fun q hq => ⟨hq.1, (hpre _ hq.2).1⟩)
      obtain ⟨U', hU', hcU', hbs, -⟩ := b.exists_open'
      exact hbs.continuousOn.comp continuousOn_snd fun q hq => hcU' (hEball hq.2)
    have hZc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => Z q.1 q.2)
        (Icc 0 1 ×ˢ E.surface.carrier) := by
      refine ((hFi.continuousOn_tangentMapWithin (by simp) hV.uniqueMDiffOn).comp hin
        fun q hq => ?_).congr fun q hq => ?_
      · rw [mem_preimage, hθM _ hq.1 _ hq.2]
        exact hbV (hpre _ hq.2).2
      · have hq' : (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ (M q.1 (θ.symm (b.toFun q.2)))).proj ∈ V := by
          rw [hθM _ hq.1 _ hq.2]
          exact hbV (hpre _ hq.2).2
        exact (tangentMapWithin_eq_tangentMap (hV.uniqueMDiffWithinAt hq')
          ((hFi.contMDiffAt (hV.mem_nhds hq')).mdifferentiableAt (by simp))).symm
    exact (((tangentBundleModelSpaceHomeomorph (𝓡 4)).continuous.comp_continuousOn hZc).snd)
  · refine (E.surface.normal_eq_image fun y hy => ⟨hZp 0 h0 y hy, ?_⟩).trans
      (image_congr fun y hy => (hZs 0 h0 y hy).symm)
    obtain ⟨p, hp, rfl⟩ := hEc.symm.subset hy
    have hp' := D.carrier_subset' hp
    obtain ⟨hbp, -⟩ := hDc.symm.subset (mem_image_of_mem _ hp)
    have hn : M 0 (b.toFun p) ∈ F.surface.normal := hFn ▸ mem_image_of_mem _ hbp
    obtain ⟨v, hv, he⟩ := hDn.subset
      ⟨hn, by rw [(hM 0 h0 _ hbp).1]; exact mem_image_of_mem _ hp'⟩
    have hvp := D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv)
    rw [← hEn]
    refine ⟨v, hv, ?_⟩
    simp only [Z, (hfb p hp').2, Diffeomorph.symm_apply_apply, ← he]
    exact (tangentMap_inverse_conjugate hcU hFit (fun q hq => (hfb q hq).1) hcomm v hvp).symm
  · refine (D'.surface.normal_eq_image (Z := fun y => Z 1 y) fun y hy => ⟨hZp 1 h1 y (hc ▸ hy),
      ?_⟩).trans (image_congr fun y hy => (hZs 1 h1 y (hc ▸ hy)).symm)
    have hy' : y ∈ E.surface.carrier := hc ▸ hy
    have hn : tangentMap (𝓡∂ 4) (𝓡∂ 4) θ (M 1 (θ.symm (b.toFun y))) ∈ G.surface.normal :=
      hGn ▸ mem_image_of_mem _ (mem_image_of_mem _ (hpre y hy').1)
    obtain ⟨v, hv, he⟩ := hDn'.subset ⟨hn, by rw [hθM 1 h1 y hy']; exact (hpre y hy').2⟩
    show tangentMap (𝓡∂ 4) (𝓡 4) Fi _ ∈ _
    rw [← he, hFit v (hcU (D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_normal hv)))]
    exact hv
  · rw [← hEf] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨hp1, hp2⟩ := D.surface.proj_mem_carrier_of_mem_frames hp
    have hp21 := D.surface.proj_snd_eq_of_mem_frames hp
    have hc1 := D.carrier_subset' hp1
    obtain ⟨hbp, -⟩ := hDc.symm.subset (mem_image_of_mem _ hp1)
    obtain ⟨hP, -⟩ := hDf.symm.subset (mem_image_of_mem _ hp)
    have hMt' := hMt u hu _ hP
    simp only [Prod.map_fst, Prod.map_snd, tangentMap_proj] at hMt'
    have hproj : (M u (b.toFun p.1.proj)).proj = b.toFun p.1.proj := (hM u hu _ hbp).1
    have key := notMem_span_conjugate hFio θ (v := M u (b.toFun p.1.proj))
      (a := tangentMap (𝓡 4) (𝓡∂ 4) b.toFun p.1) (c := tangentMap (𝓡 4) (𝓡∂ 4) b.toFun p.2)
      (by rw [hproj, tangentMap_proj]) (by rw [hproj, tangentMap_proj, hp21])
      (by rw [hproj, ← (hfb _ hc1).2]; exact hbV (mem_image_of_mem _ (hfb _ hc1).1))
      hMt'
    rw [tangentMap_inverse_conjugate hcU hFit (fun q hq => (hfb q hq).1) hcomm p.1 hc1,
      tangentMap_inverse_conjugate hcU hFit (fun q hq => (hfb q hq).1) hcomm p.2
        (D.carrier_subset' hp2)] at key
    have e : θ.symm (b.toFun (f p.1.proj)) = b.toFun p.1.proj := by
      rw [(hfb _ hc1).2]
      exact θ.symm_apply_apply _
    simp only [Z, Prod.map_fst, Prod.map_snd, tangentMap_proj]
    rw [show M u (θ.symm (b.toFun (f p.1.proj))) = M u (b.toFun p.1.proj) from congrArg (M u) e]
    exact key
  · suffices h : M u (θ.symm (b.toFun y)) = M 0 (θ.symm (b.toFun y)) by
      show (Z u y).snd = (Z 0 y).snd
      rw [show Z u y = Z 0 y from congrArg
        (fun z => tangentMap (𝓡∂ 4) (𝓡 4) Fi (tangentMap (𝓡∂ 4) (𝓡∂ 4) θ z)) h]
    have hyc : y ∈ E.surface.carrier := by
      obtain ⟨X, _, _, _, _, _, oX, i, ν, -, -, -, -, -, -, hci, hbi, -, -⟩ :=
        E.surface.exists_parametrization'
      exact hci ▸ image_subset_range _ _ (hbi ▸ hy)
    refine (hM u hu _ (hpre y hyc).1).2 ?_
    rw [E.boundary_eq'] at hy
    rcases hy with ⟨p, -, rfl⟩ | hy
    · left
      have hnb : b.toFun p ∉ C := fun h => by
        obtain ⟨q, hq, e⟩ := hCρ h
        rw [b.injOn_closedBall (ball_subset_closedBall hq) (sphere_subset_closedBall p.2) e] at hq
        exact (mem_ball_zero_iff.1 hq).ne (norm_eq_of_mem_sphere p)
      show θ.symm (b.toFun p) ∉ C
      rwa [show θ.symm (b.toFun p) = b.toFun p from
        θ.toEquiv.symm_apply_eq.2 (hθC _ hnb).symm]
    · right
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
      have hq' := sphere_subset_closedBall q.2
      have e : θ.symm (b.toFun ((E.ball j).sphereMap q)) = (F.ball j).toFun q := by
        show θ.symm (b.toFun ((E.ball j).toFun q)) = _
        rw [hEb j q hq', (hfb _ (ball_subset_closedBall
          (D.image_subset' j (mem_image_of_mem _ hq')))).2, Diffeomorph.symm_apply_apply, hbf]
        exact (hF.2.1 j q hq').symm
      rw [e, F.boundary_eq']
      exact Or.inr (mem_iUnion.2 ⟨j, q, hq, rfl⟩)

/-- **Carried inside the 0-handle**: a filling carried from a standard one of radius `ρ` within a
compact subset of the open ball `g (ρ B)` is standard, with the same value. -/
theorem IsStandard.exists_of_isCarriedWithin {R : Type w} [CommRing R] {N : ℕ}
    (A : Theory.{v} R N) [LinearOrder ι]
    {F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {D : Diagram Ls (cable T k)}
    (hF : H.IsStandard ρ D F) (hm : IsHandleMaps o T g η) {C : Set W} (hC : IsCompact C)
    (hCρ : C ⊆ (fun x => g (ρ • x)) '' Metric.ball 0 1) (h : F.IsCarriedWithin C G) :
    ∃ D' : Diagram Ls (cable T k), H.IsStandard ρ D' G ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)),
        cabledValue A D' d v = cabledValue A D d v := by
  obtain ⟨θ, M, ⟨hθs, hθ0, -⟩, hθC, hball, hcar, hfr, hMc, hM, hMt, hFn, hGn⟩ := h
  obtain ⟨b, hbf⟩ := hm.exists_innerBall hF.1
  rw [← hbf] at hCρ
  have hBb : b.toFun '' Metric.ball 0 1 ⊆ b.image := image_mono ball_subset_closedBall
  have hiffB : ∀ x, θ 1 x ∈ b.toFun '' Metric.ball 0 1 ↔ x ∈ b.toFun '' Metric.ball 0 1 :=
    mem_iff_of_forall_eq (θ 1).injective hCρ (hθC 1)
  have hiffb : ∀ x, θ 1 x ∈ b.image ↔ x ∈ b.image :=
    mem_iff_of_forall_eq (θ 1).injective (hCρ.trans hBb) (hθC 1)
  have hfixd : ∀ v : TangentBundle (𝓡∂ 4) W, v.proj ∉ b.toFun '' Metric.ball 0 1 →
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1) v = v := fun v hv => by
    refine tangentMap_eq_self_of_eventuallyEq ?_
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hv (hCρ h)] with y hy
    exact hθC 1 y hy
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the new filling is standard
  obtain ⟨D', hD'⟩ := hF.exists_of_agree (F' := G) hm hbf
    (by
      rintro j _ ⟨p, hp, rfl⟩
      rw [← hball j p hp, hiffB]
      exact hF.image_ball_subset hbf j (mem_image_of_mem _ hp))
    (by
      ext x
      constructor
      · rintro ⟨hx, hxB⟩
        obtain ⟨y, hy, rfl⟩ := hcar.symm.subset hx
        have e : θ 1 y = y := hθC 1 y fun h => hxB ((hiffB y).2 (hCρ h))
        rw [e] at hxB ⊢
        exact ⟨hy, hxB⟩
      · rintro ⟨hx, hxB⟩
        refine ⟨hcar ▸ ⟨x, hx, hθC 1 x fun h => hxB (hCρ h)⟩, hxB⟩)
    (fun q hq => by
      rw [← hfr]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hq' : p.1.proj ∉ b.toFun '' Metric.ball 0 1 := fun h => hq ((hiffB _).2 h)
        rwa [Prod.map_apply, hfixd _ hq',
          hfixd _ ((F.surface.proj_snd_eq_of_mem_frames hp).symm ▸ hq')]
      · intro hp
        exact ⟨q, hp, Prod.ext (hfixd _ hq)
          (hfixd _ ((F.surface.proj_snd_eq_of_mem_frames hp).symm ▸ hq))⟩)
    (fun v hv => by
      rw [hGn, hFn]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hxB : x ∉ b.toFun '' Metric.ball 0 1 := fun h => hv <| by
          rw [tangentMap_proj, (hM 1 hone x hx).1]
          exact (hiffB x).2 h
        rw [hfixd _ (by rwa [(hM 1 hone x hx).1]), (hM 1 hone x hx).2 (Or.inl fun h => hxB (hCρ h))]
        exact mem_image_of_mem _ hx
      · rintro ⟨x, hx, rfl⟩
        rw [(hM 0 ⟨le_rfl, zero_le_one⟩ x hx).1] at hv
        refine ⟨M 1 x, mem_image_of_mem _ hx, ?_⟩
        rw [hfixd _ (by rwa [(hM 1 hone x hx).1]), (hM 1 hone x hx).2 (Or.inl fun h => hv (hCρ h))])
  refine ⟨D', hD', fun d v => ?_⟩
  -- the image of the diagram in the ball
  obtain ⟨f, hf, ⟨Φ, hΦ, hΦo⟩, hfb⟩ := b.exists_conjugate hθs hθ0 hCρ hθC
  obtain ⟨E, ⟨hEb, hEc, hEf, hEn⟩, -⟩ := hf.exists_image_diagram 1 D
  have hrfl : ∀ K : SphereLink,
      K.IsMappedTo (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K :=
    fun K => by simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  have hval : cabledValue A E d v = cabledValue A D d v := by
    refine (cabledValue_natural D E Φ (Equiv.refl ι)
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      ⟨by rw [hΦ]; exact hEc, by rw [hΦ]; exact hEf, by rw [hΦ]; exact hEn,
        fun i => by
          rw [hΦ, Ball.image, image_image]
          exact image_congr fun p hp => (hEb i p hp).symm,
        fun i p => by rw [hΦ]; exact (hEb i p (sphere_subset_closedBall p.2)).symm,
        fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => hrfl _⟩
      hΦo (by rw [hΦ]; exact (hf.bijOn 1).image_eq)
      (fun p => by rw [hΦ]; exact hf.fix_sphere 1 _ p.2) d d v v
      fun i => A.of_transport_refl _ _ _ _).trans ?_
    simp [koszulSign_refl]
  refine Eq.trans ?_ hval
  rw [cabledValue_eq, cabledValue_eq]
  refine congrArg (cableClass A T k) (A.evaluate_isotopic' E D' ?_ d v)
  exact isIsotopicRel_of_conjugate hm hF hD' hbf hCρ (hθC 1) hball hcar hfr hMc hM hMt hFn hGn
    (hf.contDiff_apply 1) (hfb 1) ⟨hEb, hEc, hEf, hEn⟩

end HandleChart

end Lasagna

end
