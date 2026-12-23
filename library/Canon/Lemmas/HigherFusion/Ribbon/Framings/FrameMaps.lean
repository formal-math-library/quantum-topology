import Canon.Lemmas.HigherFusion.Ribbon.Framings.Lifts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Operators
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Unfolded
import Canon.Lemmas.Topology.FrameMaps

/-!
# Maps of the frames of constructible bundles

The tangent functor of a constructible bundle is defined on exit paths that carry frames of the
tangent spaces of the strata. These frames are natural in the parameters of a family, in the simplex
and in isomorphisms of bundles.

## Main definitions

* `HigherFusion.WalledBundle.pullFrames`: the frames of a family over other parameters.
* `HigherFusion.WalledBundle.reindexFrames`: those of a restriction along an operator.
* `HigherFusion.WalledBundle.Chain.isoFrames`: the isomorphisms of a chain as maps of frames.
-/

open Set Topology
open VectInj (FrameSpace)

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (face lower unzipMap unzipMap_mem_Ioc unzipMap_mem_face lower_unzipMap)
open ConstructibleBundle (unzipPoint unzipPoint_lower isSmooth_unzipParam)

variable {P Q : ParameterSpace} {k l m n q : ℕ}

namespace WalledBundle

namespace TangentFrame

/-- Maps of the frames of the unzips that are compatible with the images give a continuous map of
the frames of the bundles. -/
theorem continuous_of_isImage {B : WalledBundle P n} {B' : WalledBundle Q k}
    {f : B.TangentFrame m → B'.TangentFrame m} {σ : Fin (n + 1) → Fin (k + 1)}
    {g : ∀ j, (B.unzip j).TangentFrame m → (B'.unzip (σ j)).TangentFrame m}
    (hg : ∀ j, Continuous (g j))
    (h : ∀ j (x : (B.unzip j).TangentFrame m) (y : B.TangentFrame m), B.IsImage x y →
      B'.IsImage (g j x) (f y)) : Continuous f := by
  refine isQuotientMap_image.continuous_iff.2 (continuous_sigma fun j => ?_)
  let G (x : {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y}) : B'.UnzipFrame m :=
    ⟨σ j, g j x.1, f (image ⟨j, x⟩), h _ _ _ (isImage_image ⟨j, x⟩)⟩
  have hG : Continuous G := continuous_sigmaMk.comp
    (((hg j).comp continuous_subtype_val).subtype_mk _)
  exact (isQuotientMap_image.continuous.comp hG).congr fun x =>
    (isImage_image (G x)).unique (h _ _ _ (isImage_image ⟨j, x⟩))

end TangentFrame

/-- The frames of the family over the parameters `P` given by one over `Q`. -/
def pullFrames (B : WalledBundle Q n) {g : P.Point → Q.Point} (hg : IsSmooth g) :
    FrameSpace.Hom (B.pull g hg).frames B.frames where
  map m :=
    { toFun := fun y => ⟨y.stratum, ⟨((y.frame.1.1.1, g y.frame.1.1.2.1, y.frame.1.1.2.2),
        y.frame.1.2), y.frame.2⟩, y.mem_overStratum⟩
      continuous_toFun := by
        refine TangentFrame.continuous_of_isImage (σ := id)
          (g := fun j x => ⟨((x.1.1.1, g x.1.1.2.1, x.1.1.2.2), x.1.2), x.2⟩) (fun j => ?_) ?_
        · refine Continuous.subtype_mk ?_ _
          have := hg.continuous
          fun_prop
        · rintro j x y ⟨h, hf, hp, H⟩
          exact ⟨h, hf, congrArg (fun w => (w.1, g w.2.1, w.2.2)) hp, H⟩ }
  map_restrict _ _ := rfl
  stratum_mono h := h

/-- The frame of an unzip under a frame of its restriction along an operator of the simplex. -/
def unzipFrame {B : WalledBundle P n} (θ : Fin (k + 1) →o Fin (n + 1)) (j : Fin (k + 1))
    (x : ((B.reindex θ).unzip j).TangentFrame m) : (B.unzip (θ j)).TangentFrame m :=
  ⟨(unzipPoint θ j x.1.1, x.1.2), x.2.1.1, x.2.2.1, fun v =>
    (congrArg (x.1.2 v ∈ ·) (WalledFamily.tangent_over (W := B.reindexFamily θ j) x.2.1.2)).mp
      (x.2.2.2 v)⟩

/-- The frames of the restriction of a bundle along an operator of the simplex. -/
def reindexFrames (B : WalledBundle P n) (θ : Fin (k + 1) →o Fin (n + 1)) :
    FrameSpace.Hom (B.reindex θ).frames B.frames where
  map m :=
    { toFun := fun y => ⟨θ y.stratum, unzipFrame θ y.stratum y.frame,
        unzipMap_mem_Ioc θ y.stratum y.mem_overStratum⟩
      continuous_toFun := by
        refine TangentFrame.continuous_of_isImage (σ := θ) (g := unzipFrame θ) (fun j => ?_) ?_
        · refine Continuous.subtype_mk ?_ _
          have := (isSmooth_unzipParam (P := P) θ j).continuous
          have h : Continuous (unzipPoint (P := P) (N := (B.unzip (θ j)).dim) θ j) :=
            continuous_fst.prodMk (this.comp continuous_snd)
          exact (h.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_snd.comp continuous_subtype_val)
        · rintro j x y ⟨h, hf, hp, L, hL, hA⟩
          have hl (v) (hv : (v, x.1.1.2) ∈ ((B.reindex θ).unzip j).space) :=
            B.reindex_of_mem θ h (w := (v, x.1.1.2)) ⟨hv.1, hf⟩
          refine ⟨θ.monotone h, unzipMap_mem_face θ h hf, ?_, L, ?_, hA⟩
          · exact (congrArg (unzipPoint θ y.stratum) hp).trans ((unzipPoint_lower θ h _ _).trans
              (congrArg (fun v => (v, _)) (hl x.1.1.1 x.2.1)))
          · exact ((hL.congr (fun v hv => (hl v hv).symm) (hl x.1.1.1 x.2.1).symm).mono
              fun v hv => ⟨hv, x.2.1.2⟩) }
  map_restrict _ _ := rfl
  stratum_mono {_ x y} h :=
    ⟨θ.monotone h.1, fun hx hy => h.2 (fun hw => hx hw.1) ⟨hy, y.frame.2.1.2⟩⟩

end WalledBundle

namespace WalledFamily

variable {W W' : WalledFamily Q} {C : Set Q.Point} {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {g : Q.Points W'.dim → Fin W.dim → ℝ}

/-- The derivative of a smooth map with a smooth left inverse takes the tangent spaces of the strata
injectively to those of the strata. -/
theorem IsSmoothMap.derivative_mem_tangent (hf : W.IsSmoothMap W' id C f)
    (hg : W'.IsSmoothMap W id C g) (hgf : ∀ w ∈ W.space, w.2 ∈ C → g (f w, w.2) = w.1)
    {w : Q.Points W.dim} (hw : w ∈ W.space) (hC : w.2 ∈ C)
    {L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ)}
    (hL : HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1) :
    MapsTo L (W.tangent w) (W'.tangent (f w, w.2)) ∧ InjOn L (W.tangent w) := by
  have hm : MapsTo (fun y => f (y, w.2)) {y | (y, w.2) ∈ W.space} {y | (y, w.2) ∈ W'.space} :=
    fun y hy => hf.mapsTo (y, w.2) hy hC
  have hwall (z : Q.Points W.dim) (hz : z ∈ W.space) (hC : z.2 ∈ C) :
      (f z, z.2) ∈ W'.wall ↔ z ∈ W.wall :=
    ⟨fun h => (congrArg (fun y => (y, z.2) ∈ W.wall) (hgf z hz hC)).mp (hg.mapsTo_wall _ h hC),
      fun h => hf.mapsTo_wall z h hC⟩
  have hs : MapsTo (fun y => f (y, w.2)) (W.stratum w) (W'.stratum (f w, w.2)) := fun y hy =>
    ⟨hm hy.1, (hwall (y, w.2) hy.1 hC).trans (hy.2.trans (hwall w hw hC).symm)⟩
  refine ⟨fun v hv => tangentConeAt_mono hs.image_subset
    ((hL.mono fun y hy => hy.1).mapsTo_tangent_cone hv), ?_⟩
  obtain ⟨O, hO, L', -, hL'⟩ := hg.exists_hasFDerivWithinAt (hf.mapsTo w hw hC) hC
  refine LeftInvOn.injOn (f₁' := L' (f w, w.2)) fun v hv => ?_
  have h := HasFDerivWithinAt.comp (f := fun y => f (y, w.2)) w.1
    (hL' (f w, w.2) ⟨⟨hf.mapsTo w hw hC, hC⟩, mem_of_mem_nhds hO⟩) hL hm
  exact h.unique_on ((hasFDerivWithinAt_id w.1 _).congr (fun y hy => hgf (y, w.2) hy hC)
    (hgf w hw hC)) (tangentConeAt_mono (fun y hy => hy.1) hv)

/-- A smooth map is differentiable along the members of the family. -/
theorem IsSmoothMap.hasFDerivWithinAt {Q' : ParameterSpace} {W' : WalledFamily Q'}
    {ρ : Q.Point → Q'.Point} {f : Q.Points W.dim → Fin W'.dim → ℝ} (hf : W.IsSmoothMap W' ρ C f)
    {w : Q.Points W.dim} (hw : w ∈ W.space) (hC : w.2 ∈ C) :
    HasFDerivWithinAt (fun y => f (y, w.2))
      (fderivWithin ℝ (fun y => f (y, w.2)) {y | (y, w.2) ∈ W.space} w.1)
      {y | (y, w.2) ∈ W.space} w.1 := by
  obtain ⟨O, hO, L, -, hL⟩ := hf.exists_hasFDerivWithinAt hw hC
  exact (hL w ⟨⟨hw, hC⟩, mem_of_mem_nhds hO⟩).differentiableWithinAt.hasFDerivWithinAt

end WalledFamily

namespace WalledBundle.Chain

variable (c : Chain P q n) (a b : Fin (q + 1))

/-- The image of a frame of an unzip under an isomorphism of a chain and its derivative. -/
def isoFrame (j : Fin (n + 1)) (x : ((c.bundle a).unzip j).TangentFrame m) :
    ((c.bundle b).unzip j).TangentFrame m :=
  have h := (c.isSmoothMap a b j).derivative_mem_tangent (c.isSmoothMap b a j)
    (fun w hw _ => (c.trans a b a j w hw).trans (c.refl a j w hw)) x.2.1 (mem_overCube x.2.1)
      ((c.isSmoothMap a b j).hasFDerivWithinAt x.2.1 (mem_overCube x.2.1))
  ⟨((c.iso a b j x.1.1, x.1.1.2), (fderivWithin ℝ (fun y => c.iso a b j (y, x.1.1.2))
      {y | (y, x.1.1.2) ∈ ((c.bundle a).unzip j).space} x.1.1.1).comp x.1.2),
    (c.isSmoothMap a b j).mapsTo _ x.2.1 (mem_overCube x.2.1),
      fun _ _ h' => x.2.2.1 (h.2 (x.2.2.2 _) (x.2.2.2 _) h'), fun v => h.1 (x.2.2.2 v)⟩

/-- The images of frames under an isomorphism depend continuously on the frames. -/
theorem continuous_isoFrame (j : Fin (n + 1)) : Continuous (c.isoFrame a b (m := m) j) := by
  have hf := c.isSmoothMap a b j
  have hx (x : ((c.bundle a).unzip j).TangentFrame m) :
      x.1.1 ∈ {z ∈ ((c.bundle a).unzip j).space | z.2 ∈ overCube P j} := ⟨x.2.1, mem_overCube x.2.1⟩
  have h₁ : Continuous fun x : ((c.bundle a).unzip j).TangentFrame m => x.1.1 :=
    continuous_fst.comp continuous_subtype_val
  refine (((hf.continuousOn_map.comp_continuous h₁ hx).prodMk (continuous_snd.comp h₁)).prodMk
    (continuous_clm_apply.2 fun v => continuous_iff_continuousAt.2 fun x₀ => ?_)).subtype_mk _
  obtain ⟨O, hO, L, hLc, hL⟩ := hf.exists_hasFDerivWithinAt x₀.2.1 (mem_overCube x₀.2.1)
  have hO' : ∀ᶠ x : ((c.bundle a).unzip j).TangentFrame m in 𝓝 x₀, x.1.1 ∈ O :=
    h₁.continuousAt.eventually hO
  have h₂ : ContinuousAt (fun x : ((c.bundle a).unzip j).TangentFrame m => L x.1.1) x₀ :=
    (hLc x₀.1.1 ⟨hx x₀, mem_of_mem_nhds hO⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨h₁.continuousAt, hO'.mono fun x h => ⟨hx x, h⟩⟩)
  have h₃ : Continuous fun x : ((c.bundle a).unzip j).TangentFrame m => x.1.2 v :=
    (continuous_snd.comp continuous_subtype_val).clm_apply continuous_const
  refine (h₂.clm_apply h₃.continuousAt).congr (hO'.mono fun x h => ?_)
  exact (hL x.1.1 ⟨hx x, h⟩).unique_on (hf.hasFDerivWithinAt x.2.1 (mem_overCube x.2.1))
    (x.mem_tangents v).2

/-- The isomorphisms of a chain are compatible with the images of frames. -/
theorem isImage_isoFrame {j : Fin (n + 1)} {x : ((c.bundle a).unzip j).TangentFrame m}
    {y : (c.bundle a).TangentFrame m} (h : (c.bundle a).IsImage x y) :
    (c.bundle b).IsImage (c.isoFrame a b j x)
      ⟨y.stratum, c.isoFrame a b y.stratum y.frame, y.mem_overStratum⟩ := by
  obtain ⟨i, ⟨⟨w', A'⟩, hy⟩, hi⟩ := y
  obtain ⟨⟨w, A⟩, hx⟩ := x
  dsimp only [IsImage] at h
  obtain ⟨h, hf, rfl, L, hL, hA⟩ := h
  have hw := hx.1
  have hC := mem_overCube hw
  have hc (y) (hy : (y, w.2) ∈ ((c.bundle a).unzip j).space) := c.link a b i j h (y, w.2) hy hf
  obtain ⟨L', hL', -⟩ := ((c.bundle b).isLinkMap i j h).submersion
    (c.iso a b j w, w.2) ((c.isSmoothMap a b j).mapsTo w hw hC) hf
  have h₁ := (c.isSmoothMap a b j).hasFDerivWithinAt hw hC
  have h₂ := (c.isSmoothMap a b i).hasFDerivWithinAt hy.1 (mem_overCube hy.1)
  have h₃ := HasFDerivWithinAt.comp (f := fun v => c.iso a b j (v, w.2)) w.1 hL' h₁
    fun v hv => (c.isSmoothMap a b j).mapsTo (v, w.2) hv hC
  have h₄ := HasFDerivWithinAt.comp (f := fun v => (c.bundle a).link i j h (v, w.2)) w.1 h₂ hL
    fun v hv => ((c.bundle a).isLinkMap i j h).mapsTo (v, w.2) hv hf
  refine ⟨h, hf, congrArg (fun v => (v, _)) (hc w.1 hw).symm, L', hL',
    ContinuousLinearMap.ext fun v => ?_⟩
  have hA' : A' v = L (A v) := congrArg (fun A => A v) hA
  have h₅ := h₄.unique_on (h₃.congr (fun y hy => (hc y hy).symm) (hc w.1 hw).symm)
    (tangentConeAt_mono (fun y hy => hy.1) (hx.2.2 v))
  rw [ContinuousLinearMap.comp_apply] at h₅
  exact (congrArg _ hA').trans h₅

/-- The isomorphisms of a chain as maps of the frames of its bundles. -/
def isoFrames : FrameSpace.Hom (c.bundle a).frames (c.bundle b).frames where
  map m :=
    { toFun := fun y => ⟨y.stratum, c.isoFrame a b y.stratum y.frame, y.mem_overStratum⟩
      continuous_toFun := TangentFrame.continuous_of_isImage (σ := id) (c.continuous_isoFrame a b)
        fun _ _ _ => c.isImage_isoFrame a b }
  map_restrict _ _ := rfl
  stratum_mono {_ x y} h := by
    have hC := mem_overCube y.frame.2.1
    refine ⟨h.1, fun hx hy => h.2 (fun hw => hx ?_) ?_⟩
    · exact (c.isSmoothMap a b _).mapsTo_wall _ hw (mem_overCube x.frame.2.1)
    · have H := (c.isSmoothMap b a y.stratum).mapsTo_wall _ hy hC
      exact (congrArg (fun v => (v, y.frame.1.1.2) ∈ ((c.bundle a).unzip y.stratum).wall)
        ((c.trans a b a _ _ y.frame.2.1).trans (c.refl a _ _ y.frame.2.1))).mp H

end WalledBundle.Chain

end HigherFusion
