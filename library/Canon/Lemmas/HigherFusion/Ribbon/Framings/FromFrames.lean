import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentLifts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Basic

/-!
# Solid framings from frames

A constructible bundle of solidly framed manifolds has frames and homotopies of frames.  Matrices
that take the homotopies away give a solid framing, for which the link maps are strictly compatible
with the frames.

## Main definitions

* `HigherFusion.FramedFamily.tangentMap W a`: the images in `ℝ³` of the tangent vectors, changed by
  the matrices `a`.
-/

open Set
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P Q Q' : ParameterSpace} {n q : ℕ}

namespace FramedFamily

variable {W : FramedFamily Q} {W' : FramedFamily Q'} {ρ : Q.Point → Q'.Point} {B C : Set Q.Point}
  {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
  {a : Q.Points W.dim → Matrix (Fin 3) (Fin 3) ℝ} {a' : Q'.Points W'.dim → Matrix (Fin 3) (Fin 3) ℝ}

variable (W a) in
/-- The images in `ℝ³` of the tangent vectors under the frames, changed by the matrices `a`. -/
def tangentMap : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ :=
  W.shape.tangents.indicator fun x => a x.1 *ᵥ (W.frame x.1 *ᵥ x.2)

/-- The image of a tangent vector. -/
theorem tangentMap_of_mem {x : Q.Points W.dim × (Fin W.dim → ℝ)} (hx : x ∈ W.shape.tangents) :
    W.tangentMap a x = a x.1 *ᵥ (W.frame x.1 *ᵥ x.2) :=
  indicator_of_mem hx _

/-- They depend continuously on the tangent vector. -/
theorem IsManifold.isTangentMap (hW : W.IsManifold B) (ha : ContinuousOn a W.space) :
    W.shape.IsTangentMap (W.tangentMap a) where
  eq_zero _ hx := indicator_of_notMem hx _
  continuousOn := by
    refine ContinuousOn.congr ?_ fun x hx => tangentMap_of_mem hx
    have hm : MapsTo Prod.fst W.shape.tangents W.space := fun x hx => hx.1
    have hc {m n : ℕ} : Continuous fun z : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) => z.1 *ᵥ z.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hc.comp_continuousOn ((ha.comp continuousOn_fst hm).prodMk (hc.comp_continuousOn
      ((hW.continuousOn.comp continuousOn_fst hm).prodMk continuousOn_snd)))
  exists_matrix w := ⟨a w * W.frame w, fun v hv =>
    (tangentMap_of_mem hv).trans (Matrix.mulVec_mulVec ..)⟩

/-- Framed maps are strictly compatible with them if the matrices take away their homotopies of
frames. -/
theorem IsFramedMap.tangentMap_eq (hf : W.IsFramedMap W' ρ C f F)
    {x : Q.Points W.dim × (Fin W.dim → ℝ)} (hx : x ∈ W.shape.tangents) (hC : x.1.2 ∈ C)
    {L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ)}
    (hL : HasFDerivWithinAt (fun y => f (y, x.1.2)) L {y | (y, x.1.2) ∈ W.space} x.1.1)
    (ha : a x.1 = a' (f x.1, ρ x.1.2) * F x.1 0) :
    W.tangentMap a x = W'.tangentMap a' ((f x.1, ρ x.1.2), L x.2) := by
  obtain ⟨M, hM, hMF⟩ := hf.hasFDerivWithinAt x.1 hx.1 hC
  have hm : MapsTo (fun y => f (y, x.1.2)) {y | (y, x.1.2) ∈ W.space}
      {y | (y, ρ x.1.2) ∈ W'.space} := fun y hy => hf.mapsTo (y, x.1.2) hy hC
  have hx' : ((f x.1, ρ x.1.2), L x.2) ∈ W'.shape.tangents :=
    ⟨hf.mapsTo x.1 hx.1 hC, tangentConeAt_mono hm.image_subset (hL.mapsTo_tangent_cone hx.2)⟩
  rw [tangentMap_of_mem hx, tangentMap_of_mem hx', ha, ← Matrix.mulVec_mulVec, ← hMF _ hx.2,
    hM.unique_on hL hx.2]

end FramedFamily

namespace ConstructibleBundle

/-- The solid framing given by frames and by matrices that take away the homotopies of frames of the
link maps. -/
def solidFraming (X : ConstructibleBundle P n)
    (a : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (X.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ)
    (hc : ∀ j, ContinuousOn (a j) (X.unzip j).space)
    (hi : ∀ j, ∀ w ∈ (X.unzip j).space, w.2 ∈ overStratum P j →
      InjOn (a j w *ᵥ ·) (((X.unzip j).frame w *ᵥ ·) '' (X.unzip j).shape.tangent w))
    (hl : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (X.unzip j).space, w.2.2 ∈ face i j →
      a j w = a i (X.link i j h w, w.2.1, lower h w.2.2) * X.frame i j h w 0) :
    X.shape.SolidFraming where
  map j := (X.unzip j).tangentMap (a j)
  isTangentMap j := (X.isManifold j).isTangentMap (hc j)
  injOn j w hw hwP := by
    have hT : (X.unzip j).shape.tangent w ⊆ (X.unzip j).tangent w :=
      tangentConeAt_mono fun y hy => hy.1
    exact ((hi j w hw hwP).comp (((X.isManifold j).injOn w hw).mono hT)
      (mapsTo_image _ _)).congr fun v hv =>
        (FramedFamily.tangentMap_of_mem (W := X.unzip j) (x := (w, v)) ⟨hw, hT hv⟩).symm
  link i j h x hx hi L hL := (X.isFramedMap i j h).tangentMap_eq hx hi hL (hl i j h x.1 hx.1 hi)

/-- The isomorphisms of a chain preserve the solid framings if the matrices take away their
homotopies of frames too. -/
def Chain.solidFraming (c : Chain P q n) (φ : ∀ d, (c.bundle d).shape.SolidFraming)
    (a : ∀ (d : Fin (q + 1)) (j : Fin (n + 1)),
      (P.prod (cube j)).Points ((c.bundle d).unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ)
    (hφ : ∀ d j, (φ d).map j = ((c.bundle d).unzip j).tangentMap (a d j))
    (ha : ∀ d e j, ∀ w ∈ ((c.bundle d).unzip j).space,
      a d j w = a e j (c.iso d e j w, w.2) * c.isoFrame d e j w 0) : c.shape.SolidFraming where
  framing := φ
  iso d e j x hx L hL := by
    rw [hφ, hφ]
    exact (c.isFramedMap d e j).tangentMap_eq hx (mem_overCube hx.1) hL (ha d e j x.1 hx.1)

end ConstructibleBundle

end HigherFusion

end
