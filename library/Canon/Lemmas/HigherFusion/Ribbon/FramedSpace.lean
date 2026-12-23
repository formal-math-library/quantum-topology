/-
The simplicial sets of framed spread tubes and of framed tangles over the parameters of a cell.
-/
import Canon.Lemmas.HigherFusion.Ribbon.MovedFrame
import Canon.Lemmas.HigherFusion.Ribbon.SpreadSpace

/-!
# Framed spread tubes and framed tangles over a cell

A spread tube is framed by a family of rotations over its parameters with, on its set, paths of
matrices of positive determinant to them whose first two rows at time zero are the derivative of
the normal coordinates; a tangle by the same along its curves, with its trivialisation as rows.
A framed spread tube with an aligned tangle frames the tangle by the moved paths.

## Main definitions

* `HigherFusion.IsFrameOn`: the condition on such paths.
* `HigherFusion.framedSpreadSSet`, `HigherFusion.framedAlignedSSet`,
  `HigherFusion.framedTangleSSet`: the three simplicial sets over the simplex of parameters.
* `HigherFusion.framedAlignedToTangle`: the framed tangle of a framed spread tube with a tangle.
-/

open CategoryTheory Simplicial Opposite HigherBord Set

open scoped unitInterval Matrix

noncomputable section

namespace HigherFusion

variable {J : Cell} {p q r : ℕ}

/-- Paths `G` of matrices on the set `S`, zero elsewhere, of positive determinant, ending at the
rotations `γ`, with the rows `L` at time zero. -/
structure IsFrameOn (S : Set (SpacePoint p)) (γ : C(ExtSimplex p, Matrix.rotationGroup 3))
    (G : SpacePoint p → I → Matrix (Fin 3) (Fin 3) ℝ)
    (L : SpacePoint p → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) : Prop where
  eq_zero : ∀ x ∉ S, ∀ t, G x t = 0
  continuousOn : ContinuousOn (fun z : SpacePoint p × I => G z.1 z.2) (S ×ˢ univ)
  det_pos : ∀ x ∈ S, ∀ t, 0 < (G x t).det
  frame_one : ∀ x ∈ S, G x 1 = rotationMatrix (γ x.2)
  rows : ∀ x ∈ S, planeRows (G x 0) = L x

/-- The rotations read over an operator. -/
def rotOver (α : Fin (q + 1) → Fin (p + 1)) (γ : C(ExtSimplex p, Matrix.rotationGroup 3)) :
    C(ExtSimplex q, Matrix.rotationGroup 3) :=
  γ.comp ⟨ExtSimplex.map α, ExtSimplex.continuous_map α⟩

/-- Rotations read over the identity. -/
theorem rotOver_id (γ : C(ExtSimplex p, Matrix.rotationGroup 3)) : rotOver id γ = γ :=
  ContinuousMap.ext fun s => congrArg γ (ExtSimplex.map_id s)

/-- Rotations read over a composite. -/
theorem rotOver_comp (α : Fin (q + 1) → Fin (p + 1)) (β : Fin (r + 1) → Fin (q + 1))
    (γ : C(ExtSimplex p, Matrix.rotationGroup 3)) :
    rotOver (α ∘ β) γ = rotOver β (rotOver α γ) :=
  ContinuousMap.ext fun s => congrArg γ (ExtSimplex.map_comp β α s)

/-- Frames pull back along operators. -/
theorem IsFrameOn.restrict {S : Set (SpacePoint p)} {γ : C(ExtSimplex p, Matrix.rotationGroup 3)}
    {G : SpacePoint p → I → Matrix (Fin 3) (Fin 3) ℝ}
    {L : SpacePoint p → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ} (h : IsFrameOn S γ G L)
    (α : Fin (q + 1) → Fin (p + 1)) {L' : SpacePoint q → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (hL : ∀ x, overParam α x ∈ S → L' x = L (overParam α x)) :
    IsFrameOn (overParam α ⁻¹' S) (rotOver α γ) (fun x => G (overParam α x)) L' where
  eq_zero _ hx := h.eq_zero _ hx
  continuousOn := h.continuousOn.comp
    ((continuous_overParam α).prodMap continuous_id).continuousOn fun _ hz => ⟨hz.1, trivial⟩
  det_pos _ hx := h.det_pos _ hx
  frame_one _ hx := h.frame_one _ hx
  rows x hx := (h.rows _ hx).trans (hL x hx).symm

/-- A framed spread tube. -/
structure FramedSpreadSimplex (J : Cell) (p : ℕ) extends SpreadSimplex J p where
  /-- The rotations. -/
  rot : C(ExtSimplex p, Matrix.rotationGroup 3)
  /-- The paths of matrices. -/
  frame : SpacePoint p → I → Matrix (Fin 3) (Fin 3) ℝ
  isFrame : IsFrameOn W rot frame (sliceDeriv φ)

/-- A framed spread tube with an aligned tangle on its centre. -/
structure FramedAlignedSimplex (J : Cell) (p : ℕ) extends AlignedSimplex J p where
  /-- The rotations. -/
  rot : C(ExtSimplex p, Matrix.rotationGroup 3)
  /-- The paths of matrices. -/
  frame : SpacePoint p → I → Matrix (Fin 3) (Fin 3) ℝ
  isFrame : IsFrameOn W rot frame (sliceDeriv φ)

/-- The points of space of the curves of a tangle. -/
def TangleSimplex.points (a : TangleSimplex J p) : Set (SpacePoint p) :=
  {x | ((0, x) : Total 0 3 p) ∈ a.tangle.M}

/-- A framed tangle: a tangle with rotations and paths along its curves from its trivialisation. -/
structure FramedTangleSimplex (J : Cell) (p : ℕ) extends TangleSimplex J p where
  /-- The rotations. -/
  rot : C(ExtSimplex p, Matrix.rotationGroup 3)
  /-- The paths of matrices. -/
  frame : SpacePoint p → I → Matrix (Fin 3) (Fin 3) ℝ
  isFrame : IsFrameOn toTangleSimplex.points rot frame fun x => tangle.normal (0, x)

/-- Framed spread tubes with the same data are equal. -/
@[ext]
theorem FramedSpreadSimplex.ext' {a b : FramedSpreadSimplex J p}
    (h₀ : a.toSpreadSimplex = b.toSpreadSimplex) (h₁ : a.rot = b.rot) (h₂ : a.frame = b.frame) :
    a = b := by
  cases a
  cases b
  subst h₀ h₁ h₂
  rfl

/-- Framed spread tubes with tangles with the same data are equal. -/
@[ext]
theorem FramedAlignedSimplex.ext' {a b : FramedAlignedSimplex J p}
    (h₀ : a.toAlignedSimplex = b.toAlignedSimplex) (h₁ : a.rot = b.rot)
    (h₂ : a.frame = b.frame) : a = b := by
  cases a
  cases b
  subst h₀ h₁ h₂
  rfl

/-- Framed tangles with the same data are equal. -/
@[ext]
theorem FramedTangleSimplex.ext' {a b : FramedTangleSimplex J p}
    (h₀ : a.toTangleSimplex = b.toTangleSimplex) (h₁ : a.rot = b.rot)
    (h₂ : a.frame = b.frame) : a = b := by
  cases a
  cases b
  subst h₀ h₁ h₂
  rfl

/-- The framed spread tube under one with a tangle. -/
def FramedAlignedSimplex.toFramedSpread (a : FramedAlignedSimplex J p) :
    FramedSpreadSimplex J p :=
  ⟨a.toSpreadSimplex, a.rot, a.frame, a.isFrame⟩

/-- The points of the tangle of a spread tube lie in its set. -/
theorem AlignedSimplex.mem_of_mem_points (a : AlignedSimplex J p) {x : SpacePoint p}
    (hx : x ∈ a.toTangle.points) : x ∈ a.W :=
  ((a.mem_iff _).1 hx).1

/-- The paths on the tangle of a framed spread tube, moved to the trivialisation. -/
def FramedAlignedSimplex.tangleFrame (a : FramedAlignedSimplex J p) :
    SpacePoint p → I → Matrix (Fin 3) (Fin 3) ℝ :=
  a.toAlignedSimplex.toTangle.points.indicator fun x =>
    movedFrame (a.tangle.normal (0, x)) (a.frame x)

/-- The framed tangle of a framed spread tube with a tangle. -/
def FramedAlignedSimplex.toFramedTangle (a : FramedAlignedSimplex J p) :
    FramedTangleSimplex J p where
  toTangleSimplex := a.toAlignedSimplex.toTangle
  rot := a.rot
  frame := a.tangleFrame
  isFrame := by
    have hW := fun x (hx : x ∈ a.toTangle.points) => a.toAlignedSimplex.mem_of_mem_points hx
    have he : ∀ x ∈ a.toTangle.points, a.tangleFrame x =
        movedFrame (a.tangle.normal (0, x)) (a.frame x) := fun x hx => indicator_of_mem hx _
    refine ⟨fun x hx t => congrFun (indicator_of_notMem hx _) t, ?_, fun x hx t => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · refine (continuousOn_movedFrame (S := a.toTangle.points)
        (L := fun x => a.tangle.normal (0, x)) ?_
        (a.isFrame.continuousOn.mono (prod_mono_left hW))
        fun x hx => (a.isFrame.det_pos x (hW x hx) 0).ne').congr fun z hz => congrFun (he _ hz.1) _
      exact a.tangle.continuousOn_normal.comp
        (continuous_const.prodMk continuous_id).continuousOn fun x hx => hx
    · rw [he x hx]
      refine det_movedFrame_pos (a.isFrame.det_pos x (hW x hx)) ?_ t
      rw [a.isFrame.rows x (hW x hx)]
      exact (a.aligned _ hx).symm
    · rw [he x hx, movedFrame_one, a.isFrame.frame_one x (hW x hx)]
    · rw [he x hx]
      exact planeRows_movedFrame_zero (a.isFrame.det_pos x (hW x hx) 0).ne'

/-- The restriction of a framed spread tube along an operator. -/
def FramedSpreadSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : FramedSpreadSimplex J p) :
    FramedSpreadSimplex J q where
  toSpreadSimplex := a.toSpreadSimplex.restrict α
  rot := rotOver α a.rot
  frame x := a.frame (overParam α x)
  isFrame := a.isFrame.restrict α fun _ _ => rfl

/-- The restriction of a framed spread tube with a tangle along an operator. -/
def FramedAlignedSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : FramedAlignedSimplex J p) : FramedAlignedSimplex J q where
  toAlignedSimplex := a.toAlignedSimplex.restrict α
  rot := rotOver α a.rot
  frame x := a.frame (overParam α x)
  isFrame := a.isFrame.restrict α fun _ _ => rfl

/-- The restriction of a framed tangle along an operator. -/
def FramedTangleSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : FramedTangleSimplex J p) : FramedTangleSimplex J q where
  toTangleSimplex := a.toTangleSimplex.restrict α
  rot := rotOver α a.rot
  frame x := a.frame (overParam α x)
  isFrame := a.isFrame.restrict α fun _ hx => OrientedTangSimplex.spatial_normal _ _ hx

/-- Restriction of framed spread tubes along the identity changes nothing. -/
theorem FramedSpreadSimplex.restrict_id (a : FramedSpreadSimplex J p) :
    a.restrict OrderHom.id = a :=
  FramedSpreadSimplex.ext' a.toSpreadSimplex.restrict_id (rotOver_id a.rot)
    (funext fun x => congrArg a.frame (overParam_id x))

/-- Restriction of framed spread tubes in two steps is restriction along the composite. -/
theorem FramedSpreadSimplex.restrict_comp (α : Fin (q + 1) →o Fin (p + 1))
    (β : Fin (r + 1) →o Fin (q + 1)) (a : FramedSpreadSimplex J p) :
    a.restrict (α.comp β) = (a.restrict α).restrict β :=
  FramedSpreadSimplex.ext' (a.toSpreadSimplex.restrict_comp α β) (rotOver_comp α β a.rot)
    (funext fun x => congrArg a.frame (overParam_comp α β x))

/-- Restriction of framed tangles along the identity changes nothing. -/
theorem FramedTangleSimplex.restrict_id (a : FramedTangleSimplex J p) :
    a.restrict OrderHom.id = a :=
  FramedTangleSimplex.ext' a.toTangleSimplex.restrict_id (rotOver_id a.rot)
    (funext fun x => congrArg a.frame (overParam_id x))

/-- Restriction of framed tangles in two steps is restriction along the composite. -/
theorem FramedTangleSimplex.restrict_comp (α : Fin (q + 1) →o Fin (p + 1))
    (β : Fin (r + 1) →o Fin (q + 1)) (a : FramedTangleSimplex J p) :
    a.restrict (α.comp β) = (a.restrict α).restrict β :=
  FramedTangleSimplex.ext' (a.toTangleSimplex.restrict_comp α β) (rotOver_comp α β a.rot)
    (funext fun x => congrArg a.frame (overParam_comp α β x))

/-- The framed tangle of a restriction is the restriction of the framed tangle. -/
theorem FramedAlignedSimplex.toFramedTangle_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : FramedAlignedSimplex J p) :
    (a.restrict α).toFramedTangle = a.toFramedTangle.restrict α := by
  refine FramedTangleSimplex.ext' rfl rfl (funext fun x => ?_)
  change (a.restrict α).tangleFrame x = a.tangleFrame (overParam α x)
  by_cases hx : overParam α x ∈ a.toTangle.points
  · rw [tangleFrame, tangleFrame, indicator_of_mem hx,
      indicator_of_mem (show x ∈ (a.restrict α).toTangle.points from hx)]
    exact congrArg (fun L => movedFrame L (a.frame (overParam α x)))
      (OrientedTangSimplex.spatial_normal _ _ hx)
  · rw [tangleFrame, tangleFrame, indicator_of_notMem hx,
      indicator_of_notMem (show x ∉ (a.restrict α).toTangle.points from hx)]

variable (J)

/-- The framed spread tubes over the parameters of a cell, as a simplicial set. -/
def framedSpreadSSet : SSet.{0} where
  obj L := FramedSpreadSimplex J L.unop.len
  map f := TypeCat.ofHom (FramedSpreadSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact a.restrict_id
  map_comp f g := by
    ext a : 3
    exact a.restrict_comp f.unop.toOrderHom g.unop.toOrderHom

/-- The framed spread tubes with tangles over the parameters of a cell, as a simplicial set. -/
def framedAlignedSSet : SSet.{0} where
  obj L := FramedAlignedSimplex J L.unop.len
  map f := TypeCat.ofHom (FramedAlignedSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact FramedAlignedSimplex.ext'
      (AlignedSimplex.ext' a.toSpreadSimplex.restrict_id (OrientedTangSimplex.spatial_id a.tangle))
      (rotOver_id a.rot) (funext fun x => congrArg a.frame (overParam_id x))
  map_comp f g := by
    ext a : 3
    exact FramedAlignedSimplex.ext'
      (AlignedSimplex.ext'
        (a.toSpreadSimplex.restrict_comp f.unop.toOrderHom g.unop.toOrderHom)
        (OrientedTangSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom a.tangle))
      (rotOver_comp f.unop.toOrderHom g.unop.toOrderHom a.rot)
      (funext fun x => congrArg a.frame (overParam_comp f.unop.toOrderHom g.unop.toOrderHom x))

/-- The framed tangles over the parameters of a cell, as a simplicial set. -/
def framedTangleSSet : SSet.{0} where
  obj L := FramedTangleSimplex J L.unop.len
  map f := TypeCat.ofHom (FramedTangleSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact a.restrict_id
  map_comp f g := by
    ext a : 3
    exact a.restrict_comp f.unop.toOrderHom g.unop.toOrderHom

/-- The operator of a framed spread tube. -/
def framedSpreadProj : framedSpreadSSet J ⟶ Δ[J.dim] where
  app _ := TypeCat.ofHom fun a => paramSimplex J a.param
  naturality _ _ _ := rfl

/-- The operator of a framed tangle. -/
def framedTangleProj : framedTangleSSet J ⟶ Δ[J.dim] where
  app _ := TypeCat.ofHom fun a => paramSimplex J a.param
  naturality _ _ _ := rfl

/-- Forgetting the tangle of a framed spread tube. -/
def framedAlignedToSpread : framedAlignedSSet J ⟶ framedSpreadSSet J where
  app _ := TypeCat.ofHom FramedAlignedSimplex.toFramedSpread
  naturality _ _ _ := rfl

/-- The framed tangle of a framed spread tube with a tangle. -/
def framedAlignedToTangle : framedAlignedSSet J ⟶ framedTangleSSet J where
  app _ := TypeCat.ofHom FramedAlignedSimplex.toFramedTangle
  naturality _ _ f := by
    ext a : 3
    exact FramedAlignedSimplex.toFramedTangle_restrict f.unop.toOrderHom a

/-- Forgetting the tangle and taking the framed tangle are over the same parameters. -/
theorem framedAlignedToSpread_proj :
    framedAlignedToSpread J ≫ framedSpreadProj J =
      framedAlignedToTangle J ≫ framedTangleProj J :=
  rfl

end HigherFusion

end
