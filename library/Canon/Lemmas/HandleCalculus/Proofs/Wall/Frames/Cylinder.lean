/-
An isotopy which changes the value on the frames over a circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Lift
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Move
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Obstruction
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.LoopIsotopy
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.SpinTQFT.Rigid.Coordinates
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct

/-!
# Isotopies from a bounding turn

When a turn bounds among the frames over an open set, its null homotopy covers a cylinder of
curves in it which begins and ends at a given circle in a simply connected spin subset.  The
isotopy along the cylinder has support in the open set and brings the circle back, and the frames
over it come back with the other value.

## Main definitions

* `HandleCalculus.Wall.TurnBounds`: a turn bounds among the frames over a set.

## Main results

* `HandleCalculus.Wall.turnBounds_of_not_isSpinOn`: turns bound over a simply connected open set
  which is not spin.
* `HandleCalculus.Wall.exists_isotopy_flip`: the isotopy.
-/

open Set Function Module Canon Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

variable {Z : ClosedFour} {B : Set Z.carrier}

/-- The tangent spaces have dimension four. -/
private theorem hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin

/-- A frame with foot in a set, as a tuple of vectors, is over the set. -/
private theorem otherHomeomorph_mem {e : Manifold.OrientedFrameBundle Z.orientation}
    (h : Manifold.OrientedFrameBundle.proj e ∈ B) :
    Manifold.OrientedFrameBundle.otherHomeomorph hE e ∈ framesOn Z.orientation B := by
  show Canon.PositiveFrames.foot Z.orientation.toOther 4 _ ∈ B
  rw [← proj_otherHomeomorph_symm hE, Homeomorph.symm_apply_apply]
  exact h

/-- Frames over a set as tuples of vectors. -/
private def toTuples {Y : Type*} [TopologicalSpace Y]
    (L : C(Y, Manifold.OrientedFrameBundle Z.orientation))
    (h : ∀ y, Manifold.OrientedFrameBundle.proj (L y) ∈ B) :
    C(Y, ↥(framesOn Z.orientation B)) :=
  ⟨fun y => ⟨Manifold.OrientedFrameBundle.otherHomeomorph hE (L y), otherHomeomorph_mem (h y)⟩,
    ((Homeomorph.continuous _).comp L.continuous).subtype_mk _⟩

/-- Curves of frames joined by a family with feet in the set have one value. -/
private theorem apply_toTuples_eq (u : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2)
    (L : C(I × Circle, Manifold.OrientedFrameBundle Z.orientation))
    (h : ∀ x, Manifold.OrientedFrameBundle.proj (L x) ∈ B)
    {a b : C(Circle, Manifold.OrientedFrameBundle Z.orientation)} (ha : ∀ θ, a θ = L (0, θ))
    (hb : ∀ θ, b θ = L (1, θ)) (hmemb : ∀ θ, Manifold.OrientedFrameBundle.proj (b θ) ∈ B)
    (hmema : ∀ θ, Manifold.OrientedFrameBundle.proj (a θ) ∈ B) :
    u (closedCurveClass (toTuples b hmemb)) = u (closedCurveClass (toTuples a hmema)) := by
  refine congrArg u (closedCurveClass_eq_of_homotopic ?_).symm
  exact ⟨⟨toTuples L h,
    fun θ => Subtype.ext (congrArg (Manifold.OrientedFrameBundle.otherHomeomorph hE) (ha θ).symm),
    fun θ => Subtype.ext (congrArg (Manifold.OrientedFrameBundle.otherHomeomorph hE) (hb θ).symm)⟩⟩

/-- The frames at one point given by matrices. -/
private def fibreMap (e : Manifold.OrientedFrameBundle Z.orientation)
    (he : Manifold.OrientedFrameBundle.proj e ∈ B) :
    C(↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))),
      ↥(framesOn Z.orientation B)) :=
  toTuples (Manifold.OrientedFrameBundle.frameOfMatrix e) fun _ => he

/-- A curve of frames at one point given by matrices, as tuples of vectors. -/
private theorem toTuples_eq_fibreMap_comp (e : Manifold.OrientedFrameBundle Z.orientation)
    (he : Manifold.OrientedFrameBundle.proj e ∈ B)
    (X : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))))))
    (L : C(Circle, Manifold.OrientedFrameBundle Z.orientation))
    (h : ∀ θ, Manifold.OrientedFrameBundle.proj (L θ) ∈ B)
    (hLX : ∀ θ, L θ = Manifold.OrientedFrameBundle.frameOfMatrix e (X θ)) :
    toTuples L h = (fibreMap e he).comp X :=
  ContinuousMap.ext fun θ =>
    Subtype.ext (congrArg (Manifold.OrientedFrameBundle.otherHomeomorph hE) (hLX θ))

/-- A turn more changes the value. -/
private theorem apply_fibreMap_mul {u : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2}
    (hu : IsTurnOdd u) (e : Manifold.OrientedFrameBundle Z.orientation)
    (he : Manifold.OrientedFrameBundle.proj e ∈ B)
    (hi : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 4))) (hj : 1 < finrank ℝ (EuclideanSpace ℝ (Fin 4)))
    (hij : (⟨0, hi⟩ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ≠ ⟨1, hj⟩)
    (A : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))))) :
    u (closedCurveClass ((fibreMap e he).comp
        (Matrix.rotationLoop (⟨0, hi⟩ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ⟨1, hj⟩ hij *
          A))) =
      u (closedCurveClass ((fibreMap e he).comp A)) + 1 := by
  have : PathConnectedSpace ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  let R := Matrix.rotationLoop (⟨0, hi⟩ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ⟨1, hj⟩ hij
  let g : C(↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) ×
      ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))),
      ↥(framesOn Z.orientation B)) := (fibreMap e he).comp ⟨fun p => p.1 * p.2, continuous_mul⟩
  have hsplit := congrArg u (closedCurveClass_comp_prodMk g R A)
  rw [map_add] at hsplit
  have hR : u (closedCurveClass (g.comp (R.prodMk (ContinuousMap.const _ (A 1))))) = 1 := by
    obtain ⟨η⟩ := PathConnectedSpace.joined (A 1) 1
    have hhom : (g.comp (R.prodMk (ContinuousMap.const _ (A 1)))).Homotopic
        ((fibreMap e he).comp R) :=
      ⟨⟨⟨fun x => fibreMap e he (R x.2 * η x.1), (fibreMap e he).continuous.comp
        ((R.continuous.comp continuous_snd).mul (η.continuous.comp continuous_fst))⟩,
        fun z => by simp [g], fun z => by simp⟩⟩
    rw [closedCurveClass_eq_of_homotopic hhom]
    refine hu _ ((Manifold.SpinStructureB.isPlaneTurn_iff hE (by norm_num) _).2
      ⟨e, ContinuousMap.ext fun z => ?_⟩)
    exact congrArg (Manifold.OrientedFrameBundle.otherHomeomorph hE)
      (Manifold.OrientedFrameBundle.frameOfMatrix_rotationLoop e _ _ _ z)
  have hA : g.comp ((ContinuousMap.const _ (R 1)).prodMk A) = (fibreMap e he).comp A :=
    ContinuousMap.ext fun z => congrArg (fibreMap e he)
      ((congrArg (· * A z) (Matrix.rotationLoop_one _ _ hij)).trans (one_mul _))
  rw [hR, hA] at hsplit
  exact hsplit.trans (add_comm _ _)

/-- Across a family of curves over the null homotopy of a turn the value changes. -/
private theorem apply_toTuples_across
    {u : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2} (hu : IsTurnOdd u)
    (e : Manifold.OrientedFrameBundle Z.orientation)
    (he : Manifold.OrientedFrameBundle.proj e ∈ B)
    {hi : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 4))} {hj : 1 < finrank ℝ (EuclideanSpace ℝ (Fin 4))}
    {hij : (⟨0, hi⟩ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ≠ ⟨1, hj⟩}
    (K : (Manifold.OrientedFrameBundle.rotationLoop e ⟨0, hi⟩ ⟨1, hj⟩ hij).Homotopy
      (ContinuousMap.const Circle e))
    (L : C(I × Circle, Manifold.OrientedFrameBundle Z.orientation))
    (hKL : ∀ x, Manifold.OrientedFrameBundle.proj (K x) = Manifold.OrientedFrameBundle.proj (L x))
    (hm₀ : ∀ θ, Manifold.OrientedFrameBundle.proj (L.curry 0 θ) ∈ B)
    (hm₁ : ∀ θ, Manifold.OrientedFrameBundle.proj (L.curry 1 θ) ∈ B) :
    u (closedCurveClass (toTuples (L.curry 1) hm₁)) =
      u (closedCurveClass (toTuples (L.curry 0) hm₀)) + 1 := by
  let A : C(I × Circle, ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))))) :=
    ⟨fun x => Manifold.OrientedFrameBundle.coordinates ⟨(K x, L x), hKL x⟩,
      Manifold.OrientedFrameBundle.continuous_coordinates.comp (by fun_prop)⟩
  let A₀ : C(Circle, _) := A.curry 0
  let A₁ : C(Circle, _) := A.curry 1
  have hA : A₀.Homotopic A₁ := ⟨⟨A, fun θ => rfl, fun θ => rfl⟩⟩
  have hcoord : ∀ x, Manifold.OrientedFrameBundle.frameOfMatrix (K x) (A x) = L x :=
    fun x => Manifold.OrientedFrameBundle.frameOfMatrix_coordinates ⟨(K x, L x), hKL x⟩
  have h₀ : toTuples (L.curry 0) hm₀ = (fibreMap e he).comp
      (Matrix.rotationLoop (⟨0, hi⟩ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ⟨1, hj⟩ hij *
        A₀) := by
    refine toTuples_eq_fibreMap_comp e he _ _ hm₀ fun θ => ?_
    rw [ContinuousMap.mul_apply, ContinuousMap.curry_apply, ContinuousMap.curry_apply,
      Manifold.OrientedFrameBundle.frameOfMatrix_mul,
      Manifold.OrientedFrameBundle.frameOfMatrix_rotationLoop, ← K.apply_zero, hcoord]
  have h₁ : toTuples (L.curry 1) hm₁ = (fibreMap e he).comp A₁ := by
    refine toTuples_eq_fibreMap_comp e he _ _ hm₁ fun θ => ?_
    rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply,
      show e = K (1, θ) from (K.apply_one θ).symm, hcoord]
  have hmul := apply_fibreMap_mul hu e he hi hj hij A₀
  have hhom : closedCurveClass ((fibreMap e he).comp A₀) =
      closedCurveClass ((fibreMap e he).comp A₁) :=
    closedCurveClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl (fibreMap e he)).comp hA)
  rw [hhom, ← h₁, ← h₀] at hmul
  have key : ∀ a b : ZMod 2, a = b + 1 → b = a + 1 := by decide
  exact key _ _ hmul

/-- A turn at the point `x` bounds among the frames over the set `O`. -/
def TurnBounds (O : Set Z.carrier) (x : Z.carrier) : Prop :=
  ∃ e : Manifold.OrientedFrameBundle Z.orientation, Manifold.OrientedFrameBundle.proj e = x ∧
    ∃ K : (Manifold.OrientedFrameBundle.rotationLoop e ⟨0, by simp⟩ ⟨1, by simp⟩
        (by simp [Fin.ext_iff])).Homotopy (ContinuousMap.const Circle e),
      ∀ y, Manifold.OrientedFrameBundle.proj (K y) ∈ O

/-- If a simply connected open set is not spin, a turn at any of its points bounds among the
frames over it. -/
theorem turnBounds_of_not_isSpinOn {O : Set Z.carrier} (hO : IsOpen O)
    [SimplyConnectedSpace ↥O] (hns : ¬IsSpinOn Z.orientation O) {x : Z.carrier} (hx : x ∈ O) :
    TurnBounds O x := by
  classical
  let O' : TopologicalSpace.Opens Z.carrier := ⟨O, hO⟩
  have : SimplyConnectedSpace ↥O' := ‹SimplyConnectedSpace ↥O›
  have hval := Z.orientation.restrictOpens_preserves O'
  let g : Z.carrier → O' := fun y => if h : y ∈ O then ⟨y, h⟩ else ⟨x, hx⟩
  have hgv : g ∘ Subtype.val = id := funext fun y => dif_pos y.2
  have hgd : ∀ y ∈ O, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ g y := fun y hy =>
    (contMDiffAt_subtype_iff (U := O') (x := ⟨y, hy⟩)).1
      (show ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (g ∘ Subtype.val) _ from hgv ▸ contMDiffAt_id)
  have hns' : ¬IsSpinOn (Z.orientation.restrictOpens O') univ := fun h => hns <| h.pull hO
    (fun y hy => ((hgd y hy).of_le (by simp)).contMDiffWithinAt)
    (fun y hy => Manifold.Orientation.PreservesAt.of_comp_right (hval ⟨y, hy⟩)
      (hgv ▸ Manifold.Orientation.preservesAt_id _ _)
      ((hgd y hy).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
    (mapsTo_univ _ _)
  obtain ⟨e, he⟩ := Manifold.OrientedFrameBundle.exists_proj_eq (Z.orientation.restrictOpens O')
    (by rw [hE]; norm_num) (⟨x, hx⟩ : O')
  obtain ⟨K⟩ := rotationLoop_homotopic_const_of_not_isSpinOn hE hns' e
  let P : C(_, Manifold.OrientedFrameBundle Z.orientation) :=
    Manifold.OrientedFrameBundle.pushMap hval (contMDiff_subtype_val (n := 1)) rfl
  refine ⟨P e, congrArg Subtype.val he, ⟨⟨fun y => P (K y), P.continuous.comp K.continuous⟩,
    fun z => ?_, fun z => ?_⟩, fun y => (Manifold.OrientedFrameBundle.proj (K y)).2⟩
  · show P (K (0, z)) = _
    rw [K.apply_zero]
    exact DFunLike.congr_fun (Manifold.OrientedFrameBundle.pushMap_comp_rotationLoop e _) z
  · exact congrArg P (K.apply_one z)

/-- A cylinder from an embedded circle back to itself which goes once through a given family of
circles with constant ends and otherwise stays in a simply connected set. -/
private theorem exists_cylinder [SimplyConnectedSpace ↥B] (cB : C(Circle, ↥B)) (x : ↥B)
    {k : C(I × Circle, Z.carrier)} (hk0 : ∀ θ, k (0, θ) = x.1) (hk1 : ∀ θ, k (1, θ) = x.1)
    {O : Set Z.carrier} (hBO : B ⊆ O) (hkO : ∀ y, k y ∈ O) :
    ∃ Fh : C(I × Circle, Z.carrier), (∀ θ, Fh (0, θ) = (cB θ).1) ∧ (∀ θ, Fh (1, θ) = (cB θ).1) ∧
      (∀ y, Fh y ∈ O) ∧
      (∀ (t : I) θ, (t : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (t : ℝ) → Fh (t, θ) ∈ B) ∧
      ∀ (t q : I) θ, (t : ℝ) = 1 / 2 + q / 4 → Fh (t, θ) = k (q, θ) := by
  obtain ⟨HB⟩ : cB.Homotopic (ContinuousMap.const Circle x) := by
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x cB
    obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop x (ContinuousMap.const Circle x)
    exact hg.homotopic (Subsingleton.elim g' g ▸ hg')
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ cB)
      (ContinuousMap.const Circle x.1) :=
    { toFun := fun y => (HB y).1
      continuous_toFun := continuous_subtype_val.comp HB.continuous
      map_zero_left := fun z => congrArg Subtype.val (HB.apply_zero z)
      map_one_left := fun z => congrArg Subtype.val (HB.apply_one z) }
  let Hk : ContinuousMap.Homotopy (ContinuousMap.const Circle x.1)
      (ContinuousMap.const Circle x.1) :=
    { toFun := k
      continuous_toFun := k.continuous
      map_zero_left := hk0
      map_one_left := hk1 }
  let Fh := H₁.trans (Hk.trans H₁.symm)
  refine ⟨Fh.toContinuousMap, fun θ => Fh.apply_zero θ, fun θ => Fh.apply_one θ, fun y => ?_,
    fun t θ ht => ?_, fun t q θ ht => ?_⟩
  · show Fh (y.1, y.2) ∈ O
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hBO (HB _).2
    · rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact hkO _
      · exact hBO (HB _).2
  · show Fh (t, θ) ∈ B
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · exact (HB _).2
    · rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs with h'
      · have h2 : (t : ℝ) = 3 / 4 := by
          rcases ht with ht | ht
          · exact absurd ht h
          · exact le_antisymm (by simp only at h'; linarith) ht
        show k (⟨2 * (2 * (t : ℝ) - 1), _⟩, θ) ∈ B
        simp only [h2]
        norm_num
        exact (hk1 θ).symm ▸ x.2
      · exact (HB _).2
  · show Fh (t, θ) = k (q, θ)
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · obtain rfl : q = 0 := Subtype.ext (show (q : ℝ) = 0 by linarith [q.2.1])
      refine ((congrArg Subtype.val (?_ : HB _ = x))).trans (hk0 θ).symm
      have h2 : (t : ℝ) = 1 / 2 := by simpa using ht
      simp only [h2]
      norm_num
    · rw [ContinuousMap.Homotopy.trans_apply, dif_pos (by show 2 * (t : ℝ) - 1 ≤ 1 / 2
                                                          linarith [q.2.2])]
      refine congrArg (fun r => k (r, θ)) (Subtype.ext ?_)
      show 2 * (2 * (t : ℝ) - 1) = q
      linarith

/-- The isotopy's track lifts to a family over the cylinder whose ends have the values of a curve
of frames and of its image. -/
private theorem exists_lift_track {u : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2}
    {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} (hΦ : IsAmbientIsotopy Z univ Φ) {τ : ℝ → ℝ}
    (hτ : Continuous τ) (hτ0 : ∀ t ≤ -1, τ t = 0) (hτ1 : ∀ t, 2 ≤ t → τ t = 1)
    {c : Circle → Z.carrier} {G₀ G₁ : C(ℝ × Circle, Z.carrier)}
    (hG₁ : ∀ t θ, G₁ (t, θ) = Φ (τ t) (c θ))
    (M : G₀.HomotopyRel G₁ ((Ioo (-1 : ℝ) 2)ᶜ ×ˢ univ))
    (hend : ∀ t ∈ (Ioo (-1 : ℝ) 2)ᶜ, ∀ θ, G₀ (t, θ) ∈ B)
    {γ γ' : C(Circle, ↥(framesOn Z.orientation B))}
    (hγ : ∀ θ, (footOn Z.orientation B (γ θ)).1 = c θ)
    (hγ' : ∀ θ i, (γ' θ).1.1 i = tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1) ((γ θ).1.1 i)) :
    ∃ (L : C(I × Circle, Manifold.OrientedFrameBundle Z.orientation))
      (h₀ : ∀ θ, Manifold.OrientedFrameBundle.proj (L.curry 0 θ) ∈ B)
      (h₁ : ∀ θ, Manifold.OrientedFrameBundle.proj (L.curry 1 θ) ∈ B),
      (∀ (s : I) θ, Manifold.OrientedFrameBundle.proj (L (s, θ)) = G₀ (3 * (s : ℝ) - 1, θ)) ∧
      u (closedCurveClass (toTuples (L.curry 0) h₀)) = u (closedCurveClass γ) ∧
      u (closedCurveClass (toTuples (L.curry 1) h₁)) = u (closedCurveClass γ') := by
  let ext₀ : C(↥(framesOn Z.orientation B), ↥(framesOn Z.orientation univ)) :=
    ContinuousMap.inclusion (preimage_mono (subset_univ B))
  let e' := Manifold.OrientedFrameBundle.otherHomeomorph (o := Z.orientation) hE
  let f₀ : C(I × Circle, Manifold.OrientedFrameBundle Z.orientation) :=
    ⟨fun y => e'.symm (hΦ.moveFrames isOpen_univ Subset.rfl
        (τ (3 * (y.1 : ℝ) - 1), ext₀ (γ y.2))).1,
      e'.symm.continuous.comp (continuous_subtype_val.comp
        ((hΦ.moveFrames isOpen_univ Subset.rfl).continuous.comp (by fun_prop)))⟩
  let h : C((I × Circle) × I, Z.carrier) :=
    ⟨fun x => M (σ x.2, (3 * (x.1.1 : ℝ) - 1, x.1.2)), M.continuous.comp (by fun_prop)⟩
  have hf₀ : ∀ y, Manifold.OrientedFrameBundle.proj (f₀ y) = h (y, 0) := fun y => by
    show Manifold.OrientedFrameBundle.proj (e'.symm _) = M (σ 0, _)
    rw [proj_otherHomeomorph_symm hE, unitInterval.symm_zero, M.apply_one, hG₁]
    exact congrArg (Φ (τ (3 * (y.1 : ℝ) - 1))) (hγ y.2)
  obtain ⟨L, hL0, hL⟩ := HandleCalculus.exists_lift_homotopy_of_compactSpace
    (Manifold.OrientedFrameBundle.exists_isOpen_transport Z.orientation) h f₀ hf₀
  let L₁ : C(I × Circle, Manifold.OrientedFrameBundle Z.orientation) :=
    ⟨fun y => L (y, 1), by fun_prop⟩
  have hLF : ∀ (s : I) θ, Manifold.OrientedFrameBundle.proj (L₁ (s, θ)) =
      G₀ (3 * (s : ℝ) - 1, θ) := fun s θ => by
    show Manifold.OrientedFrameBundle.proj (L ((s, θ), 1)) = _
    rw [hL]
    show M (σ 1, _) = _
    rw [unitInterval.symm_one, M.apply_zero]
  have hendL : ∀ s : I, 3 * (s : ℝ) - 1 ∈ (Ioo (-1 : ℝ) 2)ᶜ → ∀ θ r,
      Manifold.OrientedFrameBundle.proj (L ((s, θ), r)) ∈ B := fun s hs θ r => by
    rw [hL]
    show M (σ r, _) ∈ B
    rw [M.eq_fst _ (mk_mem_prod hs (mem_univ θ))]
    exact hend _ hs θ
  have hn0 : 3 * ((0 : I) : ℝ) - 1 ∈ (Ioo (-1 : ℝ) 2)ᶜ := by simp
  have hn1 : 3 * ((1 : I) : ℝ) - 1 ∈ (Ioo (-1 : ℝ) 2)ᶜ := by norm_num
  have hstart : ∀ (s : I) (hs : 3 * (s : ℝ) - 1 ∈ (Ioo (-1 : ℝ) 2)ᶜ)
      (δ : C(Circle, ↥(framesOn Z.orientation B))), (∀ θ, e' (L ((s, θ), 0)) = (δ θ).1) →
        u (closedCurveClass (toTuples (L₁.curry s) fun θ => hendL s hs θ 1)) =
          u (closedCurveClass δ) := fun s hs δ hδ => by
    let P : C(I × Circle, (I × Circle) × I) := ⟨fun x => ((s, x.2), x.1), by fun_prop⟩
    refine (apply_toTuples_eq u (L.comp P) (fun x => hendL s hs x.2 x.1)
      (a := ⟨fun θ => L ((s, θ), 0), by fun_prop⟩) (b := L₁.curry s) (fun _ => rfl) (fun _ => rfl)
      _ fun θ => hendL s hs θ 0).trans ?_
    exact congrArg (u ∘ closedCurveClass) (ContinuousMap.ext fun θ => Subtype.ext (hδ θ))
  refine ⟨L₁, fun θ => hendL 0 hn0 θ 1, fun θ => hendL 1 hn1 θ 1, hLF,
    hstart 0 hn0 γ fun θ => ?_, hstart 1 hn1 γ' fun θ => ?_⟩
  · rw [hL0]
    show e' (e'.symm _) = _
    rw [e'.apply_symm_apply, hτ0 _ (by norm_num), hΦ.moveFrames_zero]
    rfl
  · rw [hL0]
    show e' (e'.symm _) = _
    rw [e'.apply_symm_apply, hτ1 _ (by norm_num)]
    refine Subtype.ext (funext fun i => ?_)
    rw [hΦ.moveFrames_apply, hγ' θ i]
    rfl

/-- Moving along the parameter with the feet in the set keeps the value. -/
private theorem apply_toTuples_curry_eq
    (u : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2)
    (L : C(I × Circle, Manifold.OrientedFrameBundle Z.orientation)) {a b : I} (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, ∀ θ, Manifold.OrientedFrameBundle.proj (L (s, θ)) ∈ B) :
    u (closedCurveClass (toTuples (L.curry b) (h b (right_mem_Icc.2 hab)))) =
      u (closedCurveClass (toTuples (L.curry a) (h a (left_mem_Icc.2 hab)))) := by
  have hab' : (a : ℝ) ≤ b := hab
  let seg : C(I × Circle, I × Circle) :=
    ⟨fun x => (projIcc 0 1 zero_le_one ((a : ℝ) + (b - a) * x.1), x.2), by fun_prop⟩
  refine apply_toTuples_eq u (L.comp seg) (fun x => h _ ?_ x.2)
    (fun θ => congrArg (fun s => L (s, θ)) ?_) (fun θ => congrArg (fun s => L (s, θ)) ?_) _ _
  · have h1 : (a : ℝ) ≤ a + (b - a) * x.1 := by nlinarith [x.1.2.1]
    have h2 : (a : ℝ) + (b - a) * x.1 ≤ b := by nlinarith [x.1.2.2]
    rw [projIcc_of_mem zero_le_one ⟨a.2.1.trans h1, h2.trans b.2.2⟩]
    exact ⟨h1, h2⟩
  · simp
  · simp

/-- **An isotopy which changes the value.**  If a turn at a point of a simply connected set bounds
among the frames over an open set which contains it, some ambient isotopy supported in the open set
brings back point by point an embedded circle in the first set whose frames have a class which is
one on all turns, and carries every closed curve of frames over it to one with the other value. -/
theorem exists_isotopy_flip {O : Set Z.carrier} (hO : IsOpen O) {x : Z.carrier}
    (hturn : TurnBounds O x) (hx : x ∈ B) (hBO : B ⊆ O) [SimplyConnectedSpace ↥B]
    {u : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2} (hu : IsTurnOdd u)
    {c : Circle → Z.carrier} (hc : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c) (hce : IsEmbeddedLoop (𝓡∂ 4) c)
    (hcB : ∀ θ, c θ ∈ B) :
    ∃ Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier, IsAmbientIsotopy Z O Φ ∧
      (∀ θ, Φ 1 (c θ) = c θ) ∧ ∀ γ γ' : C(Circle, ↥(framesOn Z.orientation B)),
        (∀ θ, (footOn Z.orientation B (γ θ)).1 = c θ) →
        (∀ θ i, (γ' θ).1.1 i = tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1) ((γ θ).1.1 i)) →
        u (closedCurveClass γ') = u (closedCurveClass γ) + 1 := by
  obtain ⟨e₀, he₀, K, hKO⟩ := hturn
  have he₀B : Manifold.OrientedFrameBundle.proj e₀ ∈ B := he₀.symm ▸ hx
  obtain ⟨Fh, hF0, hF1, hFO, hFB, hFk⟩ := exists_cylinder
    ⟨fun θ => ⟨c θ, hcB θ⟩, hc.continuous.subtype_mk _⟩
    ⟨Manifold.OrientedFrameBundle.proj e₀, he₀B⟩
    (k := Manifold.OrientedFrameBundle.proj.comp K.toContinuousMap)
    (fun z => by show Manifold.OrientedFrameBundle.proj (K (0, z)) = _; rw [K.apply_zero]; rfl)
    (fun z => by show Manifold.OrientedFrameBundle.proj (K (1, z)) = _; rw [K.apply_one]; rfl)
    hBO hKO
  let F : ℝ × Circle → Z.carrier := fun p => Fh (projIcc 0 1 zero_le_one p.1, p.2)
  have hout : ∀ t ∉ Ioo (0 : ℝ) 1, ∀ θ, F (t, θ) = c θ := fun t ht θ => by
    rcases not_and_or.1 ht with h | h
    · simp only [F, projIcc_of_le_left zero_le_one (not_lt.1 h)]
      exact hF0 θ
    · simp only [F, projIcc_of_right_le zero_le_one (not_lt.1 h)]
      exact hF1 θ
  have hF : Continuous F := Fh.continuous.comp (by fun_prop)
  obtain ⟨Φ, τ, hΦ, hτ, hτ0, hτ1, hfix, hFc, hGc, ⟨M⟩⟩ :=
    exists_ambientIsotopy_of_cylinder hF hO (fun _ => hFO _) hc hce hout
  refine ⟨Φ, hΦ, hfix, fun γ γ' hγ hγ' => ?_⟩
  obtain ⟨L, h₀, h₁, hLF, hv₀, hv₁⟩ := exists_lift_track (u := u) (hΦ.mono (subset_univ _)) hτ hτ0 hτ1
    (fun _ _ => rfl) M (fun t ht θ => by
      show F (t, θ) ∈ B
      rw [hout t (fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩) θ]
      exact hcB θ) hγ hγ'
  -- the stretches
  let s₁ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let s₂ : I := ⟨7 / 12, by norm_num, by norm_num⟩
  have hside : ∀ s : I, s ≤ s₁ ∨ s₂ ≤ s → ∀ θ,
      Manifold.OrientedFrameBundle.proj (L (s, θ)) ∈ B := fun s hs θ => by
    rw [hLF]
    refine hFB _ θ ?_
    rcases hs with hs | hs
    · exact Or.inl (by
        rw [coe_projIcc]
        exact max_le (by norm_num) ((min_le_right _ _).trans
          (by linarith [show (s : ℝ) ≤ 1 / 2 from hs])))
    · exact Or.inr (by
        rw [coe_projIcc]
        exact le_max_of_le_right (le_min (by norm_num)
          (by linarith [show 7 / 12 ≤ (s : ℝ) from hs])))
  let seg : C(I × Circle, I × Circle) :=
    ⟨fun x => (projIcc 0 1 zero_le_one (1 / 2 + (x.1 : ℝ) / 12), x.2), by fun_prop⟩
  have hmid : ∀ x : I × Circle, Manifold.OrientedFrameBundle.proj (K x) =
      Manifold.OrientedFrameBundle.proj (L.comp seg x) := fun x => by
    have hq := x.1.2
    refine ((hLF _ _).trans (hFk _ x.1 x.2 ?_)).symm
    rw [projIcc_of_mem zero_le_one (show 1 / 2 + (x.1 : ℝ) / 12 ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [hq.1], by linarith [hq.2]⟩),
      projIcc_of_mem zero_le_one ⟨by show (0 : ℝ) ≤ 3 * (1 / 2 + (x.1 : ℝ) / 12) - 1
                                     linarith [hq.1],
        by show 3 * (1 / 2 + (x.1 : ℝ) / 12) - 1 ≤ 1
           linarith [hq.2]⟩]
    show 3 * (1 / 2 + (x.1 : ℝ) / 12) - 1 = 1 / 2 + (x.1 : ℝ) / 4
    ring
  have hs₁ : ∀ θ, (L.comp seg).curry 0 θ = L.curry s₁ θ := fun θ =>
    congrArg (fun s => L (s, θ))
      ((projIcc_of_mem zero_le_one (by norm_num)).trans (Subtype.ext (by simp [s₁])))
  have hs₂ : ∀ θ, (L.comp seg).curry 1 θ = L.curry s₂ θ := fun θ =>
    congrArg (fun s => L (s, θ))
      ((projIcc_of_mem zero_le_one (by norm_num)).trans (Subtype.ext (by norm_num [s₂])))
  have hm₁ : ∀ θ, Manifold.OrientedFrameBundle.proj ((L.comp seg).curry 0 θ) ∈ B := fun θ => by
    rw [hs₁]; exact hside s₁ (Or.inl le_rfl) θ
  have hm₂ : ∀ θ, Manifold.OrientedFrameBundle.proj ((L.comp seg).curry 1 θ) ∈ B := fun θ => by
    rw [hs₂]; exact hside s₂ (Or.inr le_rfl) θ
  have hturn := apply_toTuples_across hu e₀ he₀B K (L.comp seg) hmid hm₁ hm₂
  have hleft := apply_toTuples_curry_eq u L (a := 0) (b := s₁) (by norm_num [s₁, Subtype.mk_le_mk])
    fun s hs => hside s (Or.inl hs.2)
  have hright := apply_toTuples_curry_eq u L (a := s₂) (b := 1) s₂.2.2
    fun s hs => hside s (Or.inr hs.1)
  rw [← hv₁, ← hv₀, hright, ← hleft]
  refine (Eq.trans ?_ hturn).trans (congrArg (fun z => u (closedCurveClass z) + 1) ?_)
  · exact congrArg (u ∘ closedCurveClass) (ContinuousMap.ext fun θ => Subtype.ext
      (congrArg (Manifold.OrientedFrameBundle.otherHomeomorph hE) (hs₂ θ).symm))
  · exact ContinuousMap.ext fun θ => Subtype.ext
      (congrArg (Manifold.OrientedFrameBundle.otherHomeomorph hE) (hs₁ θ))

end HandleCalculus.Wall
