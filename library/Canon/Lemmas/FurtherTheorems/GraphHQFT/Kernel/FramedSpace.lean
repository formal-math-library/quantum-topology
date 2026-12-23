/-
Vector spaces with coordinates in several frames.
-/
import Canon.Lemmas.HQFT.StateSum.CoordinateProduct

/-!
# Vector spaces given by frames

A state sum on the cylinder over a surface gives a matrix for any two patterns on the surface.  The
products of these matrices are again such matrices.  So they are the changes of coordinates of one
vector space, in which a pattern gives coordinates that may be redundant.

* `FurtherTheorems.GraphHQFT.FramedSpace`: frames, the states of a frame and the matrices of change.
* `FramedSpace.space`, `FramedSpace.coord`, `FramedSpace.ofCoord`: the vector space, the coordinates
  of a vector in a frame and the vector with given coordinates.
* `FramedSpace.Hom`, `FramedSpace.Hom.toLinear`: matrices in all frames and their linear map.
-/

open Matrix

universe w s t s₁ t₁ s₂ t₂

noncomputable section

namespace FurtherTheorems.GraphHQFT

set_option linter.checkUnivs false in
/-- A vector space over `K` given by frames: every frame has finitely many states, and two frames
have a matrix of change. -/
structure FramedSpace (K : Type w) [Field K] where
  /-- The frames. -/
  Frame : Type s
  nonempty : Nonempty Frame
  /-- The states of a frame. -/
  State : Frame → Type t
  fintype : ∀ a, Fintype (State a)
  /-- The matrix of change from one frame to another. -/
  change : ∀ a b, Matrix (State b) (State a) K
  change_mul : ∀ a b c, change b c * change a b = change a c

namespace FramedSpace

variable {K : Type w} [Field K] (A : FramedSpace.{w, s, t} K)

/-- A frame has finitely many states. -/
instance instFintype (a : A.Frame) : Fintype (A.State a) :=
  A.fintype a

/-- Two changes of frame are one. -/
theorem change_mulVec_change (a b c : A.Frame) (v : A.State a → K) :
    A.change b c *ᵥ (A.change a b *ᵥ v) = A.change a c *ᵥ v := by
  rw [mulVec_mulVec, A.change_mul]

/-- A frame that is chosen. -/
def frame : A.Frame :=
  A.nonempty.some

/-- The numbers of the states of the chosen frame. -/
def number : A.State A.frame ≃ Fin (Fintype.card (A.State A.frame)) :=
  Fintype.equivFin _

/-- The vector space: the coordinates in the chosen frame that the change to this frame keeps. -/
def space : Submodule K (Fin (Fintype.card (A.State A.frame)) → K) where
  carrier := {v | A.change A.frame A.frame *ᵥ (v ∘ A.number) = v ∘ A.number}
  add_mem' hv hw := (mulVec_add _ _ _).trans (congrArg₂ (· + ·) hv hw)
  zero_mem' := mulVec_zero _
  smul_mem' c _ hv := (mulVec_smul _ c _).trans (congrArg (c • ·) hv)

/-- The coordinates of a vector in a frame. -/
def coord (a : A.Frame) : A.space →ₗ[K] (A.State a → K) :=
  (A.change A.frame a).mulVecLin.comp ((LinearMap.funLeft K K A.number).comp A.space.subtype)

/-- The vector with given coordinates in a frame, as far as they are coordinates of a vector. -/
def ofCoord (a : A.Frame) : (A.State a → K) →ₗ[K] A.space :=
  ((LinearMap.funLeft K K A.number.symm).comp (A.change a A.frame).mulVecLin).codRestrict _
    fun v => by
      change A.change _ _ *ᵥ (((A.change a A.frame *ᵥ v) ∘ A.number.symm) ∘ A.number) =
        ((A.change a A.frame *ᵥ v) ∘ A.number.symm) ∘ A.number
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, change_mulVec_change]

/-- The coordinates in another frame of the vector with given coordinates. -/
theorem coord_ofCoord (a b : A.Frame) (v : A.State a → K) :
    A.coord b (A.ofCoord a v) = A.change a b *ᵥ v := by
  change A.change A.frame b *ᵥ (((A.change a A.frame *ᵥ v) ∘ A.number.symm) ∘ A.number) = _
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, change_mulVec_change]

/-- A vector is the one with its coordinates. -/
theorem ofCoord_coord (a : A.Frame) (y : A.space) : A.ofCoord a (A.coord a y) = y := by
  refine Subtype.ext ?_
  change (A.change a A.frame *ᵥ (A.change A.frame a *ᵥ (y.1 ∘ A.number))) ∘ A.number.symm = y.1
  rw [change_mulVec_change, show A.change _ _ *ᵥ (y.1 ∘ A.number) = y.1 ∘ A.number from y.2,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- The coordinates in one frame give those in another. -/
theorem change_mulVec_coord (a b : A.Frame) (y : A.space) :
    A.change a b *ᵥ A.coord a y = A.coord b y := by
  rw [← coord_ofCoord, ofCoord_coord]

/-- The coordinates in a frame determine a vector. -/
theorem coord_injective (a : A.Frame) : Function.Injective (A.coord a) :=
  Function.LeftInverse.injective (A.ofCoord_coord a)

/-- The frame `b` is the frame `a` with other names `σ i` of its states `i`. -/
def IsRenamed (a b : A.Frame) (σ : A.State b → A.State a) : Prop :=
  A.change a b = (A.change a a).submatrix σ id

variable {A} in
/-- The coordinates in a frame with other names of the states. -/
theorem IsRenamed.coord {a b : A.Frame} {σ : A.State b → A.State a} (h : A.IsRenamed a b σ)
    (y : A.space) : A.coord b y = A.coord a y ∘ σ := by
  rw [← A.change_mulVec_coord a b, h]
  exact funext fun i => congrFun (A.change_mulVec_coord a a y) (σ i)

/-- A linear map between spaces given by frames, with a matrix in any two frames. -/
structure Hom (A : FramedSpace.{w, s, t} K) (B : FramedSpace.{w, s₁, t₁} K) where
  /-- The matrix in two frames. -/
  mat : ∀ a b, Matrix (B.State b) (A.State a) K
  mat_change : ∀ a a' b, mat a' b * A.change a a' = mat a b
  change_mat : ∀ a b b', B.change b b' * mat a b = mat a b'

variable {A} {B : FramedSpace.{w, s₁, t₁} K} {C : FramedSpace.{w, s₂, t₂} K}

/-- The linear map with given matrices. -/
def Hom.toLinear (f : A.Hom B) : A.space →ₗ[K] B.space :=
  (B.ofCoord B.frame).comp ((f.mat A.frame B.frame).mulVecLin.comp (A.coord A.frame))

/-- The coordinates of the image of a vector. -/
theorem Hom.coord_toLinear (f : A.Hom B) (a : A.Frame) (b : B.Frame) (y : A.space) :
    B.coord b (f.toLinear y) = f.mat a b *ᵥ A.coord a y := by
  refine (B.coord_ofCoord _ b _).trans ?_
  change B.change _ b *ᵥ (f.mat _ _ *ᵥ A.coord _ y) = _
  rw [mulVec_mulVec, f.change_mat, ← A.change_mulVec_coord a, mulVec_mulVec, f.mat_change]

/-- The matrices of a linear map in two frames determine it. -/
theorem Hom.toLinear_eq {f g : A.Hom B} (a : A.Frame) (b : B.Frame) (h : f.mat a b = g.mat a b) :
    f.toLinear = g.toLinear :=
  LinearMap.ext fun y => B.coord_injective b <| by
    rw [f.coord_toLinear a, g.coord_toLinear a, h]

/-- The changes of frame are the matrices of the identity. -/
theorem Hom.toLinear_eq_id {f : A.Hom A} (a b : A.Frame) (h : f.mat a b = A.change a b) :
    f.toLinear = .id :=
  LinearMap.ext fun y => A.coord_injective b <| by
    rw [f.coord_toLinear a, h, change_mulVec_coord, LinearMap.id_apply]

/-- The product of the matrices is the matrix of the composite. -/
theorem Hom.toLinear_eq_comp {f : A.Hom B} {g : B.Hom C} {h : A.Hom C} (a : A.Frame) (b : B.Frame)
    (c : C.Frame) (e : h.mat a c = g.mat b c * f.mat a b) :
    h.toLinear = g.toLinear ∘ₗ f.toLinear :=
  LinearMap.ext fun y => C.coord_injective c <| by
    rw [h.coord_toLinear a, e, LinearMap.comp_apply, g.coord_toLinear b, f.coord_toLinear a,
      mulVec_mulVec]

end FramedSpace

end FurtherTheorems.GraphHQFT

end
