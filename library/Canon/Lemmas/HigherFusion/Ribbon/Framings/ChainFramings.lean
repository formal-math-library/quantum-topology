import Canon.Lemmas.HigherFusion.Ribbon.Framings.InjectiveFrames
import Canon.Lemmas.HigherFusion.Ribbon.Framings.LiftedBundles
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightFrames

/-!
# Solid framings and lifts of chains of isomorphisms

A solid framing of a constructible bundle is determined by the lift of the tangent functor that it
gives.  A solid framing or a lift of the first bundle of a chain of isomorphisms gives one of the
chain, compatibly with each other.

## Main definitions

* `HigherFusion.WalledFamily.tangentMap`: the derivatives of a map on the tangent vectors.
* `HigherFusion.WalledBundle.Chain.Framing.ofZero`: the lift along a chain given by one of the first
  bundle.
* `HigherFusion.WalledBundle.Chain.SolidFraming.ofZero`: the same for solid framings.

## Main results

* `HigherFusion.WalledBundle.SolidFraming.toFraming_injective`
* `HigherFusion.WalledBundle.Chain.SolidFraming.toFraming_ofZero`
-/

open Set Filter Topology
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

namespace WalledFamily

variable {Q : ParameterSpace} {W W' : WalledFamily Q} {C : Set Q.Point}
  {f : Q.Points W.dim → Fin W'.dim → ℝ}

/-- The derivatives of a map, as a map of the tangent vectors. -/
def tangentMap (W : WalledFamily Q) {d : ℕ} (f : Q.Points W.dim → Fin d → ℝ)
    (x : Q.Points W.dim × (Fin W.dim → ℝ)) : Q.Points d × (Fin d → ℝ) :=
  ((f x.1, x.1.2), fderivWithin ℝ (fun y => f (y, x.1.2)) {y | (y, x.1.2) ∈ W.space} x.1.1 x.2)

/-- The map of the tangent vectors in terms of another derivative. -/
theorem tangentMap_eq {d : ℕ} {f : Q.Points W.dim → Fin d → ℝ}
    {x : Q.Points W.dim × (Fin W.dim → ℝ)} (hx : x ∈ W.tangents)
    {L : (Fin W.dim → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hL : HasFDerivWithinAt (fun y => f (y, x.1.2)) L {y | (y, x.1.2) ∈ W.space} x.1.1) :
    W.tangentMap f x = ((f x.1, x.1.2), L x.2) :=
  congrArg _ (hL.differentiableWithinAt.hasFDerivWithinAt.unique_on hL hx.2)

/-- The derivatives take tangent vectors to tangent vectors. -/
theorem IsSmoothMap.mapsTo_tangentMap (hf : W.IsSmoothMap W' id C f)
    (hC : ∀ w ∈ W.space, w.2 ∈ C) : MapsTo (W.tangentMap f) W.tangents W'.tangents := by
  intro x hx
  have hm : MapsTo (fun y => f (y, x.1.2)) {y | (y, x.1.2) ∈ W.space} {y | (y, x.1.2) ∈ W'.space} :=
    fun y hy => hf.mapsTo (y, x.1.2) hy (hC (y, x.1.2) hy)
  exact ⟨hf.mapsTo x.1 hx.1 (hC _ hx.1), tangentConeAt_mono hm.image_subset
    ((hf.hasFDerivWithinAt hx.1 (hC _ hx.1)).mapsTo_tangent_cone hx.2)⟩

/-- The derivatives of a smooth map are continuous on the tangent vectors. -/
theorem IsSmoothMap.continuousOn_tangentMap (hf : W.IsSmoothMap W' id C f)
    (hC : ∀ w ∈ W.space, w.2 ∈ C) : ContinuousOn (W.tangentMap f) W.tangents := by
  intro x₀ hx₀
  have hx (x) (hx : x ∈ W.tangents) : x.1 ∈ {z ∈ W.space | z.2 ∈ C} := ⟨hx.1, hC _ hx.1⟩
  obtain ⟨O, hO, L, hLc, hL⟩ := hf.exists_hasFDerivWithinAt hx₀.1 (hC _ hx₀.1)
  have hO' : ∀ᶠ x in 𝓝[W.tangents] x₀, x.1 ∈ O :=
    nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually hO)
  have h₁ : ContinuousWithinAt (fun x : Q.Points W.dim × (Fin W.dim → ℝ) => L x.1)
      W.tangents x₀ :=
    (hLc x₀.1 ⟨hx x₀ hx₀, mem_of_mem_nhds hO⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨continuous_fst.continuousWithinAt, by
        filter_upwards [hO', self_mem_nhdsWithin] with x h h' using ⟨hx x h', h⟩⟩)
  have h₂ : ContinuousWithinAt (fun x : Q.Points W.dim × (Fin W.dim → ℝ) => f x.1)
      W.tangents x₀ :=
    (hf.continuousOn_map.comp continuousOn_fst hx) x₀ hx₀
  refine ((h₂.prodMk (continuous_snd.comp continuous_fst).continuousWithinAt).prodMk
    (h₁.clm_apply continuous_snd.continuousWithinAt)).congr_of_eventuallyEq ?_
    (tangentMap_eq hx₀ (hL x₀.1 ⟨hx x₀ hx₀, mem_of_mem_nhds hO⟩))
  filter_upwards [hO', self_mem_nhdsWithin] with x h h' using tangentMap_eq h' (hL x.1 ⟨hx x h', h⟩)

/-- Continuous linear maps of the tangent spaces pull back along a smooth map. -/
theorem IsTangentMap.comap {φ : Q.Points W'.dim × (Fin W'.dim → ℝ) → Fin 3 → ℝ}
    (hφ : W'.IsTangentMap φ) (hf : W.IsSmoothMap W' id C f) (hC : ∀ w ∈ W.space, w.2 ∈ C) :
    W.IsTangentMap (W.tangents.indicator (φ ∘ W.tangentMap f)) where
  eq_zero _ hx := indicator_of_notMem hx _
  continuousOn := (hφ.continuousOn.comp (hf.continuousOn_tangentMap hC)
    (hf.mapsTo_tangentMap hC)).congr fun _ hx => indicator_of_mem hx _
  exists_matrix w := by
    by_cases hw : w ∈ W.space
    · obtain ⟨A, hA⟩ := hφ.exists_matrix (f w, w.2)
      let L := fderivWithin ℝ (fun y => f (y, w.2)) {y | (y, w.2) ∈ W.space} w.1
      refine ⟨A * L.toLinearMap.toMatrix', fun v hv => ?_⟩
      rw [indicator_of_mem hv, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      exact hA _ (hf.mapsTo_tangentMap hC hv)
    · exact ⟨0, fun v hv => absurd hv.1 hw⟩

end WalledFamily

namespace WalledBundle.SolidFraming

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n}

/-- **A solid framing is determined by its lift** of the tangent functor: on the tangent spaces at
the walls by continuity. -/
theorem toFraming_injective : Function.Injective (toFraming (B := B)) := by
  intro F F' h
  refine SolidFraming.ext (funext fun j => funext fun ⟨w, v⟩ => ?_)
  by_cases hx : (w, v) ∈ (B.unzip j).tangents
  swap
  · rw [(F.isTangentMap j).eq_zero _ hx, (F'.isTangentMap j).eq_zero _ hx]
  choose A hA using (F.isTangentMap j).exists_matrix
  choose A' hA' using (F'.isTangentMap j).exists_matrix
  obtain ⟨d, -, D, hD, hT⟩ := (B.isManifold j).exists_tangentMatrix hx.1
  have hT' : ∀ᶠ z in 𝓝[(B.unzip j).space] w, range (D z *ᵥ ·) =
      tangentConeAt ℝ {y | (y, z.2) ∈ (B.unzip j).space} z.1 := hT.mono fun _ h => h.2
  have hc := (F.isTangentMap j).continuousWithinAt_mul hx.1 hA hD hT'
  have hc' := (F'.isTangentMap j).continuousWithinAt_mul hx.1 hA' hD hT'
  have key : A w * D w = A' w * D w := by
    have := mem_closure_iff_nhdsWithin_neBot.1 ((B.isManifold j).mem_closure hx.1)
    have hs : 𝓝[{z ∈ (B.unzip j).space | z.2.1 = w.2.1 ∧ z.2 ∈ overStratum P j ∧
        (B.unzip j).tangent z = tangentConeAt ℝ {y | (y, z.2) ∈ (B.unzip j).space} z.1}] w ≤
          𝓝[(B.unzip j).space] w := nhdsWithin_mono _ fun z hz => hz.1
    refine tendsto_nhds_unique (hc.tendsto.mono_left hs) ((hc'.tendsto.mono_left hs).congr' ?_)
    filter_upwards [hs hT, self_mem_nhdsWithin] with z ⟨hi, hz⟩ ⟨hzS, _, ho, ht⟩
    let y : B.TangentFrame d := ⟨j, ⟨(z, (Matrix.toLin' (D z)).toContinuousLinearMap ∘L
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap), hzS,
        hi.comp (EuclideanSpace.equiv (Fin d) ℝ).injective, fun u => ht ▸ hz.le ⟨_, rfl⟩⟩, ho⟩
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have hm : (z, D z *ᵥ Pi.single i 1) ∈ (B.unzip j).tangents := ⟨hzS, hz.le ⟨_, rfl⟩⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hA _ _ hm, ← hA' _ _ hm]
    have h₁ := F.toFraming_apply y (EuclideanSpace.single i 1)
    rw [h, F'.toFraming_apply] at h₁
    exact WithLp.toLp_injective 2 h₁
  obtain ⟨u, rfl⟩ := (hT'.self_of_nhdsWithin hx.1).ge hx.2
  dsimp only at hx ⊢
  rw [hA _ _ hx, hA' _ _ hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key]

end WalledBundle.SolidFraming

namespace WalledBundle.Chain

variable {P : ParameterSpace} {m n q : ℕ} (c : Chain P q n)

/-- The derivatives of the isomorphisms of a chain compose as the isomorphisms do. -/
theorem tangentMap_trans (a b d : Fin (q + 1)) (j : Fin (n + 1))
    {x : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim ×
      (Fin ((c.bundle a).unzip j).dim → ℝ)} (hx : x ∈ ((c.bundle a).unzip j).tangents) :
    ((c.bundle b).unzip j).tangentMap (c.iso b d j)
      (((c.bundle a).unzip j).tangentMap (c.iso a b j) x) =
        ((c.bundle a).unzip j).tangentMap (c.iso a d j) x := by
  have hC := mem_overCube hx.1
  have hm := (c.isSmoothMap a b j).mapsTo x.1 hx.1 hC
  have h₁ := (c.isSmoothMap a b j).hasFDerivWithinAt hx.1 hC
  have h₂ := (c.isSmoothMap b d j).hasFDerivWithinAt hm hC
  have h₃ := HasFDerivWithinAt.comp (f := fun v => c.iso a b j (v, x.1.2)) x.1.1 h₂ h₁
    fun v hv => (c.isSmoothMap a b j).mapsTo (v, x.1.2) hv hC
  have h₄ := h₃.congr (fun v hv => (c.trans a b d j (v, x.1.2) hv).symm)
    (c.trans a b d j x.1 hx.1).symm
  rw [WalledFamily.tangentMap_eq hx h₄]
  exact Prod.ext (Prod.ext (c.trans a b d j x.1 hx.1) rfl) rfl

/-- The isomorphisms of a chain take frames to frames in the same way in one and in two steps. -/
theorem isoFrame_trans (a b d : Fin (q + 1)) (j : Fin (n + 1))
    (x : ((c.bundle a).unzip j).TangentFrame m) :
    c.isoFrame b d j (c.isoFrame a b j x) = c.isoFrame a d j x := by
  have h (v) := c.tangentMap_trans a b d j (x.mem_tangents v)
  have h₀ := congrArg Prod.fst (h 0)
  exact Subtype.ext (Prod.ext h₀ (ContinuousLinearMap.ext fun v => congrArg Prod.snd (h v)))

/-- The framing of a chain given by one of the first bundle. -/
def Framing.ofZero (φ : (c.bundle 0).frames.Framing 3) : c.Framing where
  framing a := φ.comap (c.isoFrames a 0)
  comap_isoFrames a b := VectInj.FrameSpace.Framing.ext fun m y => congrArg (φ.map m)
    (TangentFrame.ext rfl (heq_of_eq (c.isoFrame_trans a b 0 y.stratum y.frame)))

/-- The solid framing of a chain given by one of the first bundle. -/
def SolidFraming.ofZero (F : (c.bundle 0).SolidFraming) : c.SolidFraming where
  framing a :=
    { map := fun j => ((c.bundle a).unzip j).tangents.indicator
        (F.map j ∘ ((c.bundle a).unzip j).tangentMap (c.iso a 0 j))
      isTangentMap := fun j => (F.isTangentMap j).comap (c.isSmoothMap a 0 j) fun _ => mem_overCube
      injOn := fun j w hw ho => by
        have hC := mem_overCube hw
        have h := (c.isSmoothMap a 0 j).derivative_mem_tangent (c.isSmoothMap 0 a j)
          (fun w hw _ => (c.trans a 0 a j w hw).trans (c.refl a j w hw)) hw hC
            ((c.isSmoothMap a 0 j).hasFDerivWithinAt hw hC)
        exact ((F.injOn j _ ((c.isSmoothMap a 0 j).mapsTo w hw hC) ho).comp h.2 h.1).congr
          fun v hv => (indicator_of_mem (s := ((c.bundle a).unzip j).tangents) (a := (w, v))
            ⟨hw, WalledFamily.tangent_subset w hv⟩
              (F.map j ∘ ((c.bundle a).unzip j).tangentMap (c.iso a 0 j))).symm
      link := fun i j h x hx hi L hL => by
        rw [indicator_of_mem hx, indicator_of_mem ((c.bundle a).link_mem_tangents h hx hi hL)]
        have hC := mem_overCube hx.1
        have hf := c.isSmoothMap a 0 j
        have hz := ((c.bundle a).isLinkMap i j h).mapsTo x.1 hx.1 hi
        obtain ⟨L', hL', -⟩ :=
          ((c.bundle 0).isLinkMap i j h).submersion _ (hf.mapsTo x.1 hx.1 hC) hi
        have h₁ := hf.hasFDerivWithinAt hx.1 hC
        have h₂ := (c.isSmoothMap a 0 i).hasFDerivWithinAt hz (mem_overCube hz)
        have h₃ := HasFDerivWithinAt.comp (f := fun v => c.iso a 0 j (v, x.1.2)) x.1.1 hL' h₁
          fun v hv => hf.mapsTo (v, x.1.2) hv hC
        have h₄ := HasFDerivWithinAt.comp (f := fun v => (c.bundle a).link i j h (v, x.1.2)) x.1.1
          h₂ hL fun v hv => ((c.bundle a).isLinkMap i j h).mapsTo (v, x.1.2) hv hi
        have hc (y) (hy : (y, x.1.2) ∈ ((c.bundle a).unzip j).space) :=
          c.link a 0 i j h (y, x.1.2) hy hi
        have h₅ := h₄.unique_on (h₃.congr (fun y hy => (hc y hy).symm) (hc x.1.1 hx.1).symm) hx.2
        refine (F.link i j h _ (hf.mapsTo_tangentMap (fun _ => mem_overCube) hx) hi L' hL').trans
          (congrArg (F.map i) (Prod.ext (Prod.ext (hc x.1.1 hx.1) rfl) h₅.symm)) }
  iso a b j x hx L hL := by
    have h := WalledFamily.tangentMap_eq hx hL
    have hm := (c.isSmoothMap a b j).mapsTo_tangentMap (fun _ => mem_overCube) hx
    rw [h] at hm
    refine (indicator_of_mem hx _).trans (.trans ?_ (indicator_of_mem hm _).symm)
    exact congrArg (F.map j) ((c.tangentMap_trans a b 0 j hx).symm.trans (congrArg _ h))

/-- The solid framing of a chain given by one of the first bundle gives the same lift. -/
theorem SolidFraming.toFraming_ofZero (F : (c.bundle 0).SolidFraming) (a : Fin (q + 1)) :
    ((SolidFraming.ofZero c F).framing a).toFraming = F.toFraming.comap (c.isoFrames a 0) := by
  refine VectInj.FrameSpace.Framing.ext fun m y => Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  refine (((SolidFraming.ofZero c F).framing a).toFraming_apply y v).trans
    (.trans ?_ (F.toFraming_apply ((c.isoFrames a 0).map m y) v).symm)
  exact congrArg _ (indicator_of_mem (y.frame.mem_tangents v) _)

end WalledBundle.Chain

end HigherFusion
