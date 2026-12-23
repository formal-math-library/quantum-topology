/-
Families of turns of the frames of cells, and their pictures.
-/
import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Group

/-!
# Turns of frames

A turn over a simplex of parameters is a family of paths of rotations from the identity.  The
turns over a simplex form a group, contravariant in the simplex, and each acts on every cell over
that simplex by a picture that moves no point and turns the frames along the paths.  Every picture
is such a turn followed by a framed picture, and two factorisations differ by a turn that ends at
the identity.

## Main definitions and results

* `FurtherTheory.RibbonTurns.turns l`: the group of turns over the `l`-simplex.
* `FurtherTheory.RibbonTurns.turnPicture`: the picture of a turn.
* `FurtherTheory.RibbonTurns.exists_turn_factorisation`: the factorisation of pictures.
-/

open CategoryTheory HigherBord HigherFusion

noncomputable section

namespace FurtherTheory.RibbonTurns

/-- The families, over the extended `l`-simplex, of paths of rotations that start at the identity,
under pointwise multiplication. -/
def turns (l : ℕ) : Subgroup C(ExtSimplex l × unitInterval, Matrix.rotationGroup 3) where
  carrier := {p | ∀ s, p (s, 0) = 1}
  mul_mem' {p q} hp hq := fun s => by
    change p (s, 0) * q (s, 0) = 1
    rw [hp s, hq s, mul_one]
  one_mem' := fun _ => rfl
  inv_mem' {p} hp := fun s => by
    change (p (s, 0))⁻¹ = 1
    rw [hp s, inv_one]

/-- The rotations at which the paths of a turn end. -/
def endRotation {l : ℕ} (p : turns l) : C(ExtSimplex l, Matrix.rotationGroup 3) :=
  p.1.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))

/-- The value of the end rotations. -/
theorem endRotation_apply {l : ℕ} (p : turns l) (s : ExtSimplex l) :
    endRotation p s = p.1 (s, 1) :=
  rfl

/-- The end rotations of the trivial turn are the identity. -/
theorem endRotation_one (l : ℕ) : endRotation (1 : turns l) = 1 :=
  rfl

/-- The end rotations multiply. -/
theorem endRotation_mul {l : ℕ} (p q : turns l) :
    endRotation (p * q) = endRotation p * endRotation q :=
  rfl

/-- The end rotations of the inverse turn are the inverse rotations. -/
theorem endRotation_inv {l : ℕ} (p : turns l) : endRotation p⁻¹ = (endRotation p)⁻¹ :=
  rfl

/-- A turn read along an operator of parameters. -/
def reparam {l m : ℕ} (e : Fin (m + 1) →o Fin (l + 1)) (p : turns l) : turns m :=
  ⟨p.1.comp ⟨fun x => (ExtSimplex.map e x.1, x.2),
    ((ExtSimplex.continuous_map e).comp' continuous_fst).prodMk continuous_snd⟩,
    fun s => p.2 (ExtSimplex.map e s)⟩

/-- The value of a turn read along an operator. -/
theorem reparam_apply {l m : ℕ} (e : Fin (m + 1) →o Fin (l + 1)) (p : turns l)
    (s : ExtSimplex m) (t : unitInterval) :
    (reparam e p).1 (s, t) = p.1 (ExtSimplex.map e s, t) :=
  rfl

/-- Reading along an operator keeps products. -/
theorem reparam_mul {l m : ℕ} (e : Fin (m + 1) →o Fin (l + 1)) (p q : turns l) :
    reparam e (p * q) = reparam e p * reparam e q :=
  rfl

/-- Reading along the identity changes nothing. -/
theorem reparam_id {l : ℕ} (p : turns l) : reparam OrderHom.id p = p :=
  Subtype.ext (ContinuousMap.ext fun x => congrArg (fun s => p.1 (s, x.2)) (ExtSimplex.map_id x.1))

/-- A constant family of turns: one path of rotations from the identity. -/
def constantTurn (q : C(unitInterval, Matrix.rotationGroup 3)) (h : q 0 = 1) (l : ℕ) : turns l :=
  ⟨q.comp ⟨Prod.snd, continuous_snd⟩, fun _ => h⟩

/-- A constant turn read along an operator is constant. -/
theorem reparam_constantTurn (q : C(unitInterval, Matrix.rotationGroup 3)) (h : q 0 = 1)
    {l m : ℕ} (e : Fin (m + 1) →o Fin (l + 1)) :
    reparam e (constantTurn q h l) = constantTurn q h m :=
  rfl

/-- The segment from a point of the extended simplex to another. -/
def segmentTo {l : ℕ} (a s : ExtSimplex l) (t : unitInterval) : ExtSimplex l :=
  ⟨(1 - (t : ℝ)) • a.1 + (t : ℝ) • s.1, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, a.2, s.2]⟩

/-- Every family of rotations is the end of a turn: the simplex is convex and the rotations are
path connected. -/
theorem exists_endRotation_eq {l : ℕ} (γ : C(ExtSimplex l, Matrix.rotationGroup 3)) :
    ∃ p : turns l, endRotation p = γ := by
  let a : ExtSimplex l := retractToSimplex 0
  obtain ⟨q⟩ := FusionFieldTheory.joined_one_rotationGroup 3 (γ a)
  have hc : Continuous fun x : ExtSimplex l × unitInterval => segmentTo a x.1 x.2 := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp' continuous_snd)).smul
      continuous_const).add ((continuous_subtype_val.comp' continuous_snd).smul
        (continuous_subtype_val.comp' continuous_fst))
  refine ⟨⟨⟨fun x => q x.2 * ((γ a)⁻¹ * γ (segmentTo a x.1 x.2)),
    (q.continuous.comp' continuous_snd).mul (continuous_const.mul (γ.continuous.comp' hc))⟩,
    fun s => ?_⟩, ContinuousMap.ext fun s => ?_⟩
  · change q 0 * ((γ a)⁻¹ * γ (segmentTo a s 0)) = 1
    rw [q.source, show segmentTo a s 0 = a from Subtype.ext (by simp [segmentTo]),
      inv_mul_cancel, one_mul]
  · change q 1 * ((γ a)⁻¹ * γ (segmentTo a s 1)) = γ s
    rw [q.target, show segmentTo a s 1 = s from Subtype.ext (by simp [segmentTo]),
      mul_inv_cancel_left]

/-- The matrices of rotations vary continuously. -/
theorem continuous_rotationMatrix_val : Continuous rotationMatrix :=
  continuous_subtype_val.comp' continuous_subtype_val

/-- The frames of a turn frame the identity tube for its end rotations. -/
theorem isFraming_turn (J : Cell) (p : turns J.dim) :
    IsFraming (𝟙 J) (endRotation p)
      (J.tubeSpace.indicator fun x t => rotationMatrix (p.1 (x.2, t))) := by
  have hU : (𝟙 J : TubeMap J J).U = J.tubeSpace := TubeMap.id_U J
  refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t _ => ?_, fun x hx => ?_⟩
  · rw [Set.indicator_of_notMem (hU ▸ hx)]
    rfl
  · exact (continuous_rotationMatrix_val.comp' (p.1.continuous.comp'
      ((continuous_snd.comp' continuous_fst).prodMk continuous_snd))).continuousOn.congr fun y hy =>
        congrFun (Set.indicator_of_mem (hU.le hy.1) _) y.2
  · rw [Set.indicator_of_mem (hU.le hx)]
    refine (congrArg rotationMatrix (p.2 x.2)).trans ?_
    exact (TubeMap.spaceJacobian_indicator_fst (TubeMap.id J).isOpen hx).symm
  · rw [Set.indicator_of_mem (hU.le hx)]
    exact lt_of_lt_of_eq one_pos (p.1 (x.2, t)).2.symm
  · rw [Set.indicator_of_mem (hU.le hx)]
    rfl

variable {J K : Cell}

/-- The picture of a turn on a cell: it moves no point and turns the frames along the paths. -/
def turnPicture (J : Cell) (p : turns J.dim) : Picture J J :=
  ⟨(𝟙 J, endRotation p, J.tubeSpace.indicator fun x t => rotationMatrix (p.1 (x.2, t))),
    isFraming_turn J p⟩

/-- The rotations of the picture of a turn. -/
theorem rot_turnPicture (J : Cell) (p : turns J.dim) : (turnPicture J p).rot = endRotation p :=
  rfl

/-- The tube of the picture of a turn is the identity. -/
theorem tube_turnPicture (J : Cell) (p : turns J.dim) : (turnPicture J p).tube = 𝟙 J :=
  rfl

/-- The frames of a turn on the strand region. -/
theorem frame_turnPicture (J : Cell) (p : turns J.dim) {x : SpacePoint J.dim}
    (hx : x ∈ J.tubeSpace) (t : unitInterval) :
    (turnPicture J p).frame x t = rotationMatrix (p.1 (x.2, t)) :=
  congrFun (Set.indicator_of_mem hx fun y u => rotationMatrix (p.1 (y.2, u))) t

/-- Turning by the trivial turn is the identity. -/
theorem turnPicture_one (J : Cell) : turnPicture J 1 = Picture.id J :=
  Picture.ext rfl rfl rfl

/-- Two pictures with the same tube and rotations are equal when their frames agree on the
tube. -/
theorem picture_ext {f g : Picture J K} (ht : f.tube = g.tube) (hr : f.rot = g.rot)
    (hf : ∀ x ∈ f.tube.U, ∀ t, f.frame x t = g.frame x t) : f = g := by
  refine Picture.ext ht hr (funext fun x => funext fun t => ?_)
  by_cases hx : x ∈ f.tube.U
  · exact hf x hx t
  · exact (f.frame_eq_zero x hx t).trans (g.frame_eq_zero x (ht ▸ hx) t).symm

/-- The rotations of a turn before a picture. -/
theorem rot_turn_comp (p : turns J.dim) (f : Picture J K) :
    ((turnPicture J p).comp f).rot = f.rot * endRotation p :=
  ContinuousMap.ext fun s => congrArg (fun u => f.rot u * endRotation p s) (ExtSimplex.map_id s)

/-- The tube of a turn before a picture. -/
theorem tube_turn_comp (p : turns J.dim) (f : Picture J K) :
    ((turnPicture J p).comp f).tube = f.tube :=
  Category.id_comp f.tube

/-- On the tube the frames of a turn before a picture multiply on the right. -/
theorem frame_turn_comp (p : turns J.dim) (f : Picture J K) {x : SpacePoint J.dim}
    (hx : x ∈ f.tube.U) (t : unitInterval) :
    ((turnPicture J p).comp f).frame x t = f.frame x t * rotationMatrix (p.1 (x.2, t)) := by
  have hJ : x ∈ J.tubeSpace := f.tube.subset hx
  have hx' : x ∈ TubeMap.compSet (turnPicture J p).tube f.tube :=
    (congrArg TubeMap.U (tube_turn_comp p f)).ge hx
  refine (Picture.compFrame_of_mem (turnPicture J p) f hx' t).trans ?_
  have e : (turnPicture J p).tube.toTarget x = x :=
    Prod.ext (TubeMap.id_ψ _ hJ) (ExtSimplex.map_id x.2)
  rw [e, frame_turnPicture J p hJ t]

/-- The rotations of a picture before a turn. -/
theorem rot_comp_turn (f : Picture J K) (p : turns K.dim) :
    (f.comp (turnPicture K p)).rot = endRotation (reparam f.tube.param p) * f.rot :=
  rfl

/-- The tube of a picture before a turn. -/
theorem tube_comp_turn (f : Picture J K) (p : turns K.dim) :
    (f.comp (turnPicture K p)).tube = f.tube :=
  Category.comp_id f.tube

/-- On the tube the frames of a turn after a picture multiply on the left. -/
theorem frame_comp_turn (f : Picture J K) (p : turns K.dim) {x : SpacePoint J.dim}
    (hx : x ∈ f.tube.U) (t : unitInterval) :
    (f.comp (turnPicture K p)).frame x t =
      rotationMatrix ((reparam f.tube.param p).1 (x.2, t)) * f.frame x t := by
  have hx' : x ∈ TubeMap.compSet f.tube (turnPicture K p).tube :=
    (congrArg TubeMap.U (tube_comp_turn f p)).ge hx
  refine (Picture.compFrame_of_mem f (turnPicture K p) hx' t).trans ?_
  rw [frame_turnPicture K p (x := f.tube.toTarget x) (f.tube.mapsTo x hx) t]
  rfl

/-- Turns compose to their product, the later one on the left. -/
theorem turnPicture_comp (J : Cell) (p q : turns J.dim) :
    (turnPicture J p).comp (turnPicture J q) = turnPicture J (q * p) := by
  refine picture_ext (tube_turn_comp p _) ?_ fun x hx t => ?_
  · rw [rot_turn_comp, rot_turnPicture, rot_turnPicture, endRotation_mul]
  · rw [tube_turn_comp] at hx
    have hJ : x ∈ J.tubeSpace := (turnPicture J q).tube.subset hx
    rw [frame_turn_comp p _ hx, frame_turnPicture J q hJ, frame_turnPicture J (q * p) hJ]
    rfl

/-- A turn followed by the inverse turn is the identity. -/
theorem turnPicture_comp_inv (J : Cell) (p : turns J.dim) :
    (turnPicture J p).comp (turnPicture J p⁻¹) = Picture.id J := by
  rw [turnPicture_comp, inv_mul_cancel, turnPicture_one]

/-- An inverse turn followed by the turn is the identity. -/
theorem turnPicture_inv_comp (J : Cell) (p : turns J.dim) :
    (turnPicture J p⁻¹).comp (turnPicture J p) = Picture.id J := by
  rw [turnPicture_comp, mul_inv_cancel, turnPicture_one]

/-- A picture turned at both ends by one turn: the turned picture. -/
def conjugatePicture (g : Picture J K) (p : turns K.dim) : Picture J K :=
  (turnPicture J (reparam g.tube.param p)⁻¹).comp (g.comp (turnPicture K p))

/-- A framed picture turned at both ends by one turn is framed. -/
theorem rot_conjugatePicture (g : Picture J K) (hg : g.rot = 1) (p : turns K.dim) :
    (conjugatePicture g p).rot = 1 := by
  rw [conjugatePicture, rot_turn_comp, rot_comp_turn, hg, mul_one, endRotation_inv,
    mul_inv_cancel]

/-- Turning after a picture is turning before it and then the turned picture. -/
theorem comp_turn (g : Picture J K) (p : turns K.dim) :
    g.comp (turnPicture K p) =
      (turnPicture J (reparam g.tube.param p)).comp (conjugatePicture g p) := by
  rw [conjugatePicture, ← Picture.comp_assoc (turnPicture J (reparam g.tube.param p))
    (turnPicture J (reparam g.tube.param p)⁻¹), turnPicture_comp_inv, Picture.id_comp]

/-- Every picture is a turn of its source followed by a framed picture. -/
theorem exists_turn_factorisation (f : Picture J K) :
    ∃ (p : turns J.dim) (g : Picture J K), g.rot = 1 ∧ (turnPicture J p).comp g = f := by
  obtain ⟨p, hp⟩ := exists_endRotation_eq f.rot
  refine ⟨p, (turnPicture J p⁻¹).comp f, ?_, ?_⟩
  · rw [rot_turn_comp, endRotation_inv, hp, mul_inv_cancel]
  · rw [← Picture.comp_assoc, turnPicture_comp_inv, Picture.id_comp]

/-- The rotations of a turn followed by a framed picture are those of the turn. -/
theorem rot_turn_comp_framed (p : turns J.dim) {g : Picture J K} (hg : g.rot = 1) :
    ((turnPicture J p).comp g).rot = endRotation p := by
  rw [rot_turn_comp, hg, one_mul]

/-- Two factorisations of one picture differ by a turn that ends at the identity. -/
theorem factorisation_unique {p p' : turns J.dim} {g g' : Picture J K} (hg : g.rot = 1)
    (hg' : g'.rot = 1) (h : (turnPicture J p).comp g = (turnPicture J p').comp g') :
    endRotation (p' * p⁻¹) = 1 ∧ g = (turnPicture J (p' * p⁻¹)).comp g' := by
  have hr : endRotation p = endRotation p' :=
    (rot_turn_comp_framed p hg).symm.trans
      ((congrArg Picture.rot h).trans (rot_turn_comp_framed p' hg'))
  refine ⟨by rw [endRotation_mul, endRotation_inv, hr, mul_inv_cancel], ?_⟩
  rw [← turnPicture_comp J p⁻¹ p', Picture.comp_assoc, ← h, ← Picture.comp_assoc,
    turnPicture_inv_comp, Picture.id_comp]

end FurtherTheory.RibbonTurns

end
