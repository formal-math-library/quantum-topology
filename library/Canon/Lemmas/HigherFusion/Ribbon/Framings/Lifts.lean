import Canon.Lemmas.HigherFusion.Ribbon.Framings.Basic
import Canon.Lemmas.Topology.FrameSpaces

/-!
# Solid framings as lifts of the tangent functor

A solid framing of a constructible bundle of manifolds with walls consists of linear injections of
the tangent spaces of its strata into `ℝ³` that agree along the link maps. In the literature it is
a lift: the tangent spaces of the strata of the fibres form a functor from the exit paths of the
total space to the vector spaces and their injections, and a solid framing lifts this functor to
the vector spaces with an injection to `ℝ³` (D. Ayala and J. Francis, *The cobordism hypothesis*,
Definitions 2.10 and 2.33). We write down the functor and the lift that a solid framing gives.

The exit paths carry frames, so that the functor is strict; over the point this does not change
their homotopy type (`HigherFusion.WalledBundle.isDwyerKanEquivalence_forget`). A frame over the
stratum `i` of the simplex is one of the unzip over this stratum. The frames over different strata
form one space: a frame of the unzip over the stratum `j` that lies over the face of the stratum `i`
is the same as its image under the derivative of the link map.

## Main definitions

* `HigherFusion.WalledBundle.TangentFrame`: the frames of the tangent spaces of the strata
* `HigherFusion.WalledBundle.tangentFunctor`: the tangent functor of a constructible bundle
* `HigherFusion.WalledBundle.SolidFraming.lift`: a solid framing is a lift of the tangent functor
-/

open Set Topology
open VectInj.Framed (Inj)

noncomputable section

namespace HigherFusion

open Region (face lower)

variable {P Q : ParameterSpace} {n l m : ℕ}

/-- The frames of rank `m` of the tangent spaces of the strata of a family: a point of the family
with an injection of `ℝᵐ` into the tangent space of its stratum. -/
abbrev WalledFamily.TangentFrame (W : WalledFamily Q) (m : ℕ) : Type :=
  {x : Q.Points W.dim × (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin W.dim → ℝ)) //
    x.1 ∈ W.space ∧ Function.Injective x.2 ∧ ∀ v, x.2 v ∈ W.tangent x.1}

/-- The tangent vectors of a stratum are tangent to the member of the family. -/
theorem WalledFamily.TangentFrame.mem_tangents {W : WalledFamily Q} (x : W.TangentFrame m)
    (v : EuclideanSpace ℝ (Fin m)) : (x.1.1, x.1.2 v) ∈ W.tangents :=
  ⟨x.2.1, tangentConeAt_mono (fun _ h => h.1) (x.2.2.2 v)⟩

namespace WalledBundle

variable {B : WalledBundle P n} {i j : Fin (n + 1)}

variable (B) in
/-- The frames of rank `m` of the tangent spaces of the strata of the fibres of a constructible
bundle: a stratum of the simplex with a frame of the unzip over it, at a point over the stratum. -/
@[ext]
structure TangentFrame (m : ℕ) where
  /-- The stratum of the simplex. -/
  stratum : Fin (n + 1)
  /-- The frame, as one of the unzip over the stratum. -/
  frame : (B.unzip stratum).TangentFrame m
  mem_overStratum : frame.1.1.2 ∈ overStratum P stratum

/-- The frame `y` is the image of the frame `x` of the unzip over the stratum `j`: the base point of
`x` lies over the face of the stratum of `y`, and `y` is the image of `x` under the link map and its
derivative. -/
def IsImage (x : (B.unzip j).TangentFrame m) (y : B.TangentFrame m) : Prop :=
  ∃ h : y.stratum ≤ j, x.1.1.2.2 ∈ face y.stratum j ∧
    y.frame.1.1 = (B.link y.stratum j h x.1.1, x.1.1.2.1, lower h x.1.1.2.2) ∧
      ∃ L : (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip y.stratum).dim → ℝ),
        HasFDerivWithinAt (fun v => B.link y.stratum j h (v, x.1.1.2)) L
          {v | (v, x.1.1.2) ∈ (B.unzip j).space} x.1.1.1 ∧ y.frame.1.2 = L.comp x.1.2

/-- A frame of an unzip has at most one image. -/
theorem IsImage.unique {x : (B.unzip j).TangentFrame m} {y z : B.TangentFrame m}
    (hy : B.IsImage x y) (hz : B.IsImage x z) : y = z := by
  have key : ∀ {y z : B.TangentFrame m}, B.IsImage x y → B.IsImage x z →
      ¬y.stratum < z.stratum := by
    rintro y z ⟨h, hf, -⟩ ⟨h', -, hp, -⟩ hlt
    have h1 := z.mem_overStratum ⟨y.stratum, hlt⟩
    rw [hp] at h1
    exact h1.1.ne' (hf.2 (hlt.trans_le h'))
  obtain ⟨i, ⟨⟨wy, Ay⟩, hy'⟩, hy''⟩ := y
  obtain ⟨i', ⟨⟨wz, Az⟩, hz'⟩, hz''⟩ := z
  obtain rfl : i = i' := le_antisymm (not_lt.1 (key hz hy)) (not_lt.1 (key hy hz))
  obtain ⟨h, hf, hp, L, hL, hA⟩ := hy
  obtain ⟨h', hf', hp', L', hL', hA'⟩ := hz
  dsimp only at hp hL hA hp' hL' hA'
  obtain rfl := hp.trans hp'.symm
  obtain rfl : Ay = Az := by
    rw [hA, hA']
    exact ContinuousLinearMap.ext fun v => hL.unique_on hL' (x.mem_tangents v).2
  rfl

/-- A frame over the stratum `i` is its own image. -/
theorem isImage_self (y : B.TangentFrame m) : B.IsImage y.frame y := by
  have hcube : ∀ k, y.frame.1.1.2.2 k ∈ Icc 0 1 := fun k =>
    Ioc_subset_Icc_self (y.mem_overStratum k)
  refine ⟨le_rfl, ⟨hcube, fun h => absurd h (lt_irrefl _)⟩,
    Prod.ext (B.refl _ _ y.frame.2.1).symm rfl, .id ℝ _, ?_, ContinuousLinearMap.ext fun _ => rfl⟩
  exact (hasFDerivWithinAt_id _ _).congr (fun v hv => B.refl _ _ hv) (B.refl _ _ y.frame.2.1)

variable (B) in
/-- The frames of the unzips that have an image. -/
abbrev UnzipFrame (m : ℕ) : Type :=
  Σ j : Fin (n + 1), {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y}

/-- The image of a frame of an unzip. -/
def image (x : B.UnzipFrame m) : B.TangentFrame m := x.2.2.choose

theorem isImage_image (x : B.UnzipFrame m) : B.IsImage x.2.1 (image x) := x.2.2.choose_spec

/-- A frame of the bundle as a frame of the unzip over its stratum. -/
def TangentFrame.toUnzip (y : B.TangentFrame m) : B.UnzipFrame m :=
  ⟨y.stratum, y.frame, y, isImage_self y⟩

/-- The frames of the bundle carry the quotient topology of the frames of the unzips. -/
instance : TopologicalSpace (B.TangentFrame m) := .coinduced image inferInstance

theorem isQuotientMap_image : IsQuotientMap (image (B := B) (m := m)) :=
  ⟨⟨rfl⟩, fun y => ⟨y.toUnzip, (isImage_image y.toUnzip).unique (isImage_self y)⟩⟩

/-- The restriction of a frame of the bundle along an injection. -/
def TangentFrame.restrict (f : Inj l m) (y : B.TangentFrame m) : B.TangentFrame l where
  stratum := y.stratum
  frame := ⟨(y.frame.1.1, y.frame.1.2.comp f.1), y.frame.2.1, y.frame.2.2.1.comp f.2,
    fun _ => y.frame.2.2.2 _⟩
  mem_overStratum := y.mem_overStratum

/-- The restriction of a frame of an unzip along an injection. -/
def UnzipFrame.restrict (f : Inj l m) (x : B.UnzipFrame m) : B.UnzipFrame l :=
  ⟨x.1, ⟨(x.2.1.1.1, x.2.1.1.2.comp f.1), x.2.1.2.1, x.2.1.2.2.1.comp f.2, fun _ => x.2.1.2.2.2 _⟩,
    (image x).restrict f, by
      obtain ⟨h, hf, hp, L, hL, hA⟩ := isImage_image x
      exact ⟨h, hf, hp, L, hL, congrArg (fun A => A.comp f.1) hA⟩⟩

theorem image_restrict (f : Inj l m) (x : B.UnzipFrame m) :
    image (x.restrict f) = (image x).restrict f := by
  refine (isImage_image _).unique ?_
  obtain ⟨h, hf, hp, L, hL, hA⟩ := isImage_image x
  exact ⟨h, hf, hp, L, hL, congrArg (fun A => A.comp f.1) hA⟩

theorem continuous_restrict :
    Continuous fun x : Inj l m × B.TangentFrame m => x.2.restrict x.1 := by
  have : LocallyCompactSpace (Inj l m) :=
    ContinuousLinearMap.isOpen_injective.locallyCompactSpace
  refine isQuotientMap_image.continuous_lift_prod_right ?_
  simp only [← image_restrict]
  have h (j : Fin (n + 1)) : Continuous
      fun x : {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y} × Inj l m =>
        UnzipFrame.restrict x.2 ⟨j, x.1⟩ := by
    have h1 : Continuous
        fun x : {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y} × Inj l m => x.1.1.1 :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    refine continuous_sigmaMk.comp (continuous_induced_rng.2 (continuous_induced_rng.2 ?_))
    exact (continuous_fst.comp h1).prodMk
      ((continuous_snd.comp h1).clm_comp (continuous_subtype_val.comp continuous_snd))
  have h' : Continuous fun x : Σ j, {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y} ×
      Inj l m => UnzipFrame.restrict x.2.2 ⟨x.1, x.2.1⟩ := continuous_sigma h
  exact isQuotientMap_image.continuous.comp
    (h'.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap))

variable (B) in
/-- The spaces of frames of the tangent spaces of the strata of a constructible bundle. Its total
space has two strata over each stratum of the simplex, the walls and their complement. An exit
path may leave the walls, and it may move from a stratum of the simplex to one of greater index. -/
def frames : VectInj.FrameSpace where
  Frame := B.TangentFrame
  Stratum := Fin (n + 1) × Prop
  stratum y := (y.stratum, y.frame.1.1 ∉ (B.unzip y.stratum).wall)
  restrict := TangentFrame.restrict
  continuous_restrict _ _ := continuous_restrict
  restrict_id _ := rfl
  restrict_comp _ _ _ := rfl
  stratum_restrict _ _ := rfl

/-- The frame spans the tangent space of the stratum. -/
def TangentFrame.IsFull (y : B.TangentFrame m) : Prop :=
  ∀ v ∈ (B.unzip y.stratum).tangent y.frame.1.1, v ∈ range y.frame.1.2

variable (B) in
/-- The points of the total space with a frame that spans the tangent space of the stratum. -/
abbrev FramedPoint : Type := {x : Σ m, B.frames.Frame m // TangentFrame.IsFull x.2}

variable (B) in
/-- The tangent functor of a constructible bundle: the tangent spaces of the strata of the fibres
and their injections along the exit paths of the total space. The exit paths carry frames. -/
def tangentFunctor : CategoryTheory.EnrichedFunctor TopCat.{0}
    (B.frames.Exit (X := B.FramedPoint) Subtype.val) VectInj :=
  VectInj.FrameSpace.tangent _

namespace SolidFraming

variable (φ : B.SolidFraming)

/-- The composite of a frame of an unzip with the solid framing. -/
def toInj (x : B.UnzipFrame m) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘L
    (Matrix.toLin' ((φ.isTangentMap x.1).exists_matrix x.2.1.1.1).choose).toContinuousLinearMap ∘L
      x.2.1.1.2

theorem toInj_apply (x : B.UnzipFrame m) (v : EuclideanSpace ℝ (Fin m)) :
    φ.toInj x v = WithLp.toLp 2 (φ.map x.1 (x.2.1.1.1, x.2.1.1.2 v)) :=
  congrArg (WithLp.toLp 2) (((φ.isTangentMap x.1).exists_matrix x.2.1.1.1).choose_spec _
    (x.2.1.mem_tangents v)).symm

theorem continuous_toInj : Continuous (φ.toInj (m := m)) := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [toInj_apply]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_sigma fun j => ?_)
  refine (φ.isTangentMap j).continuousOn.comp_continuous ?_ fun x => x.1.mem_tangents v
  have h : Continuous fun x : {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y} => x.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).clm_apply continuous_const)

/-- The solid framing takes the same values on a frame of an unzip and on its image. -/
theorem toInj_image (x : B.UnzipFrame m) : φ.toInj (image x).toUnzip = φ.toInj x := by
  ext1 v
  obtain ⟨h, hf, hp, L, hL, hA⟩ := isImage_image x
  rw [toInj_apply, toInj_apply,
    φ.link _ _ h (x.2.1.1.1, x.2.1.1.2 v) (x.2.1.mem_tangents v) hf L hL]
  change WithLp.toLp 2 (φ.map _ ((image x).frame.1.1, (image x).frame.1.2 v)) = _
  rw [hp, hA]
  rfl

/-- The injection into `ℝ³` of the space spanned by a frame, in the coordinates of the frame. -/
def injection (y : B.TangentFrame m) : Inj m 3 := by
  refine ⟨φ.toInj y.toUnzip, fun v v' h => ?_⟩
  rw [toInj_apply, toInj_apply] at h
  exact y.frame.2.2.1 (φ.injOn _ _ y.frame.2.1 y.mem_overStratum (y.frame.2.2.2 v)
    (y.frame.2.2.2 v') (WithLp.toLp_injective 2 h))

theorem continuous_injection : Continuous (φ.injection (m := m)) := by
  refine continuous_induced_rng.2 (isQuotientMap_image.continuous_iff.2 ?_)
  exact φ.continuous_toInj.congr fun x => (φ.toInj_image x).symm

/-- A solid framing, as a framing of the spaces of frames by `ℝ³`. -/
def toFraming : B.frames.Framing 3 where
  map _ := ⟨φ.injection, φ.continuous_injection⟩
  map_restrict f y := Subtype.ext (ContinuousLinearMap.ext fun v =>
    (φ.toInj_apply (y.restrict f).toUnzip v).trans (φ.toInj_apply y.toUnzip (f.1 v)).symm)

/-- The injection that a solid framing gives for a frame. -/
theorem toFraming_apply (y : B.TangentFrame m) (v : EuclideanSpace ℝ (Fin m)) :
    (φ.toFraming.map m y).1 v = WithLp.toLp 2 (φ.map y.stratum (y.frame.1.1, y.frame.1.2 v)) :=
  φ.toInj_apply y.toUnzip v

/-- **A solid framing is a lift** of the tangent functor of the constructible bundle to the vector
spaces with an injection to `ℝ³`. -/
def lift : (TangentialStructure.solid 3).Lift
    (CategoryTheory.EnrichedFunctor.transport TopCat.toSSet.{0} B.tangentFunctor) :=
  φ.toFraming.lift _

end SolidFraming

end WalledBundle

end HigherFusion
