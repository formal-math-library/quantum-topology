import Canon.Lemmas.HigherFusion.Ribbon.Bundles.StratumTangents

/-!
# Lifts of the tangent functor of a constructible bundle

The tangent functor of a constructible bundle takes a point to the tangent space of its fibre, and
the link maps to their derivatives.  A lift to the vector spaces with an injection to `ℝ³` takes the
tangent spaces injectively to `ℝ³`, compatibly with the link maps up to homotopies of linear maps,
which are injective after time zero.  The constructible bundles of solidly framed manifolds with
walls are the constructible bundles of manifolds with walls together with such a lift.

## Main definitions

* `HigherFusion.WalledBundle.TangentLift B`: the lifts of the tangent functor of `B`.

## Main results

* `HigherFusion.ConstructibleBundle.equivTangentLift`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P Q Q' : ParameterSpace} {n : ℕ}

namespace FramedFamily

/-- The conditions on the homotopy of frames `F` of a map `f`.  It leads from the derivative of `f`,
in terms of the frames, to the identity, with positive determinant after time zero. -/
structure IsFrameHomotopy (W : FramedFamily Q) (W' : FramedFamily Q') (ρ : Q.Point → Q'.Point)
    (C : Set Q.Point) (f : Q.Points W.dim → Fin W'.dim → ℝ)
    (F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  eq_zero : ∀ w, ¬(w ∈ W.space ∧ w.2 ∈ C) → F w = 0
  continuousOn : ContinuousOn (fun z : Q.Points W.dim × unitInterval => F z.1 z.2)
    ({w ∈ W.space | w.2 ∈ C} ×ˢ univ)
  hasFDerivWithinAt : ∀ w ∈ W.space, w.2 ∈ C → ∃ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ),
    HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1 ∧
      ∀ v ∈ W.tangent w, W'.frame (f w, ρ w.2) *ᵥ L v = F w 0 *ᵥ (W.frame w *ᵥ v)
  det_pos : ∀ w ∈ W.space, w.2 ∈ C → ∀ t, 0 < t → 0 < (F w t).det
  frame_one : ∀ w ∈ W.space, w.2 ∈ C → F w 1 = 1

variable {W : FramedFamily Q} {W' : FramedFamily Q'} {ρ : Q.Point → Q'.Point} {B C : Set Q.Point}
  {B' : Set Q'.Point} {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- The underlying map of a framed map is a link map. -/
theorem IsFramedMap.isLinkMap (hf : W.IsFramedMap W' ρ C f F) (hW : W.IsManifold B)
    (hW' : W'.IsManifold B') : W.shape.IsLinkMap W'.shape ρ C f := by
  refine ⟨⟨fun w hw => (hf.eq_zero w hw).1, hf.mapsTo, fun w hw hC => (hf.wall w hw hC).1,
    hf.contDiffOn⟩, fun w hw hC => ?_, hf.proper⟩
  obtain ⟨L, hL, hLF⟩ := hf.hasFDerivWithinAt w hw hC
  have hm := hf.mapsTo w hw hC
  have hfw : MapsTo (fun y => f (y, w.2)) {y | (y, w.2) ∈ W.space} {y | (y, ρ w.2) ∈ W'.space} :=
    fun y hy => hf.mapsTo (y, w.2) hy hC
  have hLt : ∀ v ∈ W.tangent w, L v ∈ W'.tangent (f w, ρ w.2) := fun v hv =>
    tangentConeAt_mono hfw.image_subset (hL.mapsTo_tangent_cone hv)
  have hT' : W'.shape.tangent (f w, ρ w.2) ⊆ W'.tangent (f w, ρ w.2) :=
    tangentConeAt_mono fun y hy => hy.1
  have hT : W.shape.tangent w ⊆ W.tangent w := tangentConeAt_mono fun y hy => hy.1
  -- it is enough to compare the images in `ℝ³`
  suffices h : ∀ v ∈ W'.shape.tangent (f w, ρ w.2), ∃ u ∈ W.shape.tangent w,
      F w 0 *ᵥ (W.frame w *ᵥ u) = W'.frame (f w, ρ w.2) *ᵥ v by
    refine ⟨L, hL, fun v hv => ?_⟩
    obtain ⟨u, hu, huv⟩ := h v hv
    exact ⟨u, hu, hW'.injOn _ hm (hLt u (hT hu)) (hT' hv) ((hLF u (hT hu)).trans huv)⟩
  intro v hv
  by_cases hw' : w ∈ W.wall
  · obtain ⟨h₁, h₂⟩ := hf.wall w hw' hC
    rw [hW'.tangent_shape_wall h₁] at hv
    obtain ⟨_, ⟨u, hu, rfl⟩, huv⟩ := h₂.ge ⟨v, hv, rfl⟩
    exact ⟨u, (hW.tangent_shape_wall hw').ge hu, huv⟩
  · rw [hW.tangent_shape hw hw']
    suffices h : W'.frame (f w, ρ w.2) *ᵥ v ∈ range (F w 0 *ᵥ ·) by
      obtain ⟨a, ha⟩ := h
      obtain ⟨u, hu, rfl⟩ := (hW.image_tangent hw hw').ge (mem_univ a)
      exact ⟨u, hu, ha⟩
    by_cases hd : (F w 0).det = 0
    · obtain ⟨h₁, h₂⟩ := hf.singular w hw hC hd
      rw [hW'.tangent_shape_wall h₁] at hv
      exact h₂.ge ⟨v, hv, rfl⟩
    · exact Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hd)) _

/-- The homotopy of frames of a framed map. -/
theorem IsFramedMap.isFrameHomotopy (hf : W.IsFramedMap W' ρ C f F) :
    W.IsFrameHomotopy W' ρ C f F :=
  ⟨fun w hw => (hf.eq_zero w hw).2, hf.continuousOn, hf.hasFDerivWithinAt, hf.det_pos, hf.frame_one⟩

/-- A link map with a homotopy of frames is a framed map. -/
theorem IsFrameHomotopy.isFramedMap (hF : W.IsFrameHomotopy W' ρ C f F) (hW : W.IsManifold B)
    (hW' : W'.IsManifold B') (hf : W.shape.IsLinkMap W'.shape ρ C f) :
    W.IsFramedMap W' ρ C f F := by
  have hT : ∀ w, W.shape.tangent w ⊆ W.tangent w := fun w => tangentConeAt_mono fun y hy => hy.1
  have hsub : ∀ w ∈ W.space, w.2 ∈ C → ∀ v ∈ W'.shape.tangent (f w, ρ w.2),
      ∃ u ∈ W.shape.tangent w, F w 0 *ᵥ (W.frame w *ᵥ u) = W'.frame (f w, ρ w.2) *ᵥ v := by
    intro w hw hC v hv
    obtain ⟨L, hL, hLF⟩ := hF.hasFDerivWithinAt w hw hC
    obtain ⟨L', hL', hs⟩ := hf.submersion w hw hC
    obtain ⟨u, hu, rfl⟩ := hs hv
    exact ⟨u, hu, (hLF u (hT w hu)).symm.trans (congrArg _ (hL.unique_on hL' (hT w hu)))⟩
  refine ⟨fun w hw => ⟨hf.eq_zero w hw, hF.eq_zero w hw⟩, hf.mapsTo, hf.contDiffOn, hF.continuousOn,
    hF.hasFDerivWithinAt, hF.det_pos, hF.frame_one, fun w hw hC hd => ?_, fun w hw hC =>
      ⟨hf.mapsTo_wall w hw hC, ?_⟩, hf.proper⟩
  · have hr : LinearMap.range (F w 0).mulVecLin ≠ ⊤ := fun h =>
      ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1
        (LinearMap.range_eq_top.1 h))).ne_zero hd
    have hm : (f w, ρ w.2) ∈ W'.wall := by
      by_contra hm
      refine hr (LinearMap.range_eq_top.2 fun a => ?_)
      obtain ⟨v, hv, rfl⟩ := (hW'.image_tangent (hf.mapsTo w hw hC) hm).ge (mem_univ a)
      obtain ⟨u, -, hu⟩ := hsub w hw hC v ((hW'.tangent_shape (hf.mapsTo w hw hC) hm).ge hv)
      exact ⟨_, hu⟩
    obtain ⟨p, hp, hp'⟩ := hW'.exists_wallPlane_eq hm
    have hle : p ≤ LinearMap.range (F w 0).mulVecLin := fun a ha => by
      obtain ⟨v, hv, rfl⟩ := hp'.ge ha
      obtain ⟨u, -, hu⟩ := hsub w hw hC v ((hW'.tangent_shape_wall hm).ge hv)
      exact ⟨_, hu⟩
    have hlt := Submodule.finrank_lt hr
    rw [Module.finrank_fin_fun] at hlt
    have := Submodule.eq_of_le_of_finrank_le hle (hp ▸ Nat.le_of_lt_succ hlt)
    exact ⟨hm, hp' ▸ this ▸ rfl⟩
  · refine Subset.antisymm ?_ fun _ ⟨v, hv, h⟩ => ?_
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨L, hL, hLF⟩ := hF.hasFDerivWithinAt w (hW.subset hw) hC
      have hfw : MapsTo (fun y => f (y, w.2)) {y | (y, w.2) ∈ W.wall}
          {y | (y, ρ w.2) ∈ W'.wall} := fun y hy => hf.mapsTo_wall (y, w.2) hy hC
      exact ⟨L v, tangentConeAt_mono hfw.image_subset ((hL.mono fun y hy =>
        hW.subset hy).mapsTo_tangent_cone hv), hLF v (tangentConeAt_wall_subset hW.subset w hv)⟩
    · obtain ⟨u, hu, huv⟩ := hsub w (hW.subset hw) hC v
        ((hW'.tangent_shape_wall (hf.mapsTo_wall w hw hC)).ge hv)
      exact ⟨_, ⟨u, (hW.tangent_shape_wall hw).le hu, rfl⟩, huv.trans h⟩

end FramedFamily

/-- The conditions on the linear maps `A` of the tangent spaces to `ℝ³`: they are continuous and
injective. -/
structure WalledFamily.IsFraming (W : WalledFamily Q)
    (A : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ) : Prop where
  continuousOn : ContinuousOn A W.space
  injOn : ∀ w ∈ W.space, InjOn (A w *ᵥ ·) ((W.withFrame A).tangent w)
  eq_zero : ∀ w ∉ W.space, A w = 0

/-- A lift of the tangent functor of a family of constructible bundles: injective linear maps of the
tangent spaces of the unzips to `ℝ³`, with homotopies of frames of the link maps. -/
@[ext]
structure WalledBundle.TangentLift (B : WalledBundle P n) where
  /-- The linear maps of the tangent spaces to `ℝ³`. -/
  frame : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim →
    Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ
  /-- The homotopies of frames of the link maps. -/
  homotopy : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (B.unzip j).dim →
    unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isFraming : ∀ j, (B.unzip j).IsFraming (frame j)
  isFrameHomotopy : ∀ (i j : Fin (n + 1)) (h : i ≤ j),
    ((B.unzip j).withFrame (frame j)).IsFrameHomotopy ((B.unzip i).withFrame (frame i))
      (Prod.map id (lower h)) {b | b.2 ∈ face i j} (B.link i j h) (homotopy i j h)
  refl : ∀ j, ∀ w ∈ (B.unzip j).space, ∀ t, homotopy j j le_rfl w t = 1
  trans : ∀ (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k), ∀ w ∈ (B.unzip k).space,
    w.2.2 ∈ face i k → w.2.2 ∈ face j k → ∀ t,
      homotopy i j h (B.link j k h' w, w.2.1, lower h' w.2.2) t * homotopy j k h' w t =
        homotopy i k (h.trans h') w t

namespace FramedFamily

variable {W : FramedFamily Q} {B : Set Q.Point}

/-- The manifolds with walls of a family of framed ones. -/
theorem IsManifold.shape (hW : W.IsManifold B) : W.shape.IsManifold B where
  exists_isChartAt w hw :=
    have ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
    ⟨m, φ, κ, h.mem_wallModels, h.contDiffAt, h.contDiffAt_symm, h.left_inv, h.mem_space,
      h.mem_wall⟩
  subset := hW.subset

end FramedFamily

/-- A family of manifolds with walls with a framing. -/
theorem WalledFamily.IsManifold.withFrame {W : WalledFamily Q} {B : Set Q.Point}
    (hW : W.IsManifold B) {A : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ} (hA : W.IsFraming A) :
    (W.withFrame A).IsManifold B where
  exists_isChartAt w hw :=
    have ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
    ⟨m, φ, κ, h.mem_wallModels, h.contDiffAt, h.contDiffAt_symm, h.left_inv, h.mem_space,
      h.mem_wall⟩
  subset := hW.subset
  continuousOn := hA.continuousOn
  injOn := hA.injOn
  eq_zero := hA.eq_zero

namespace ConstructibleBundle

/-- The constructible bundles without their solid framings. -/
abbrev shape (X : ConstructibleBundle P n) : WalledBundle P n where
  unzip j := (X.unzip j).shape
  link := X.link
  isManifold j := (X.isManifold j).shape
  isFibreBundle := X.isFibreBundle
  isLinkMap i j h := (X.isFramedMap i j h).isLinkMap (X.isManifold j) (X.isManifold i)
  refl j w hw := (X.refl j w hw).1
  trans i j k h h' w hw hi hj := (X.trans i j k h h' w hw hi hj).1

/-- **Constructible bundles of solidly framed manifolds with walls** are constructible bundles of
manifolds with walls together with a lift of the tangent functor. -/
def equivTangentLift : ConstructibleBundle P n ≃ Σ B : WalledBundle P n, B.TangentLift where
  toFun X := ⟨X.shape, {
    frame := fun j => (X.unzip j).frame
    homotopy := X.frame
    isFraming := fun j => ⟨(X.isManifold j).continuousOn, (X.isManifold j).injOn,
      (X.isManifold j).eq_zero⟩
    isFrameHomotopy := fun i j h => (X.isFramedMap i j h).isFrameHomotopy
    refl := fun j w hw => (X.refl j w hw).2
    trans := fun i j k h h' w hw hi hj => (X.trans i j k h h' w hw hi hj).2 }⟩
  invFun Y := {
    unzip := fun j => (Y.1.unzip j).withFrame (Y.2.frame j)
    link := Y.1.link
    frame := Y.2.homotopy
    isManifold := fun j => (Y.1.isManifold j).withFrame (Y.2.isFraming j)
    isFibreBundle := Y.1.isFibreBundle
    isFramedMap := fun i j h => (Y.2.isFrameHomotopy i j h).isFramedMap
      ((Y.1.isManifold j).withFrame (Y.2.isFraming j))
        ((Y.1.isManifold i).withFrame (Y.2.isFraming i)) (Y.1.isLinkMap i j h)
    refl := fun j w hw => ⟨Y.1.refl j w hw, Y.2.refl j w hw⟩
    trans := fun i j k h h' w hw hi hj =>
      ⟨Y.1.trans i j k h h' w hw hi hj, Y.2.trans i j k h h' w hw hi hj⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The chains of isomorphisms without their frames. -/
def Chain.shape {q : ℕ} (c : Chain P q n) : WalledBundle.Chain P q n where
  bundle a := (c.bundle a).shape
  iso := c.iso
  isSmoothMap a b j := ((c.isFramedMap a b j).isLinkMap ((c.bundle a).isManifold j)
    ((c.bundle b).isManifold j)).toIsSmoothMap
  refl a j w hw := (c.refl a j w hw).1
  trans a b d j w hw := (c.trans a b d j w hw).1
  link a b i j h w hw hi := (c.link a b i j h w hw hi).1

end ConstructibleBundle

end HigherFusion

end
