/-
Pictures of linear maps about the axis of composition.
-/
import Canon.Lemmas.FurtherTheory.RibbonTurns.Basic

/-!
# Pictures of rotations about the axis of composition

A rotation that keeps the axis along which morphisms compose, followed by an operator on
parameters, that carries box into box and intervals into intervals is a picture with constant
frame: a linear tube, framed for that rotation.  These pictures compose to the products, and those
of the rotation `1` are the pictures of operators of cells.

## Main definitions and results

* `FurtherTheory.RibbonTurns.IsAxial`: the rotations that give pictures between two cells.
* `FurtherTheory.RibbonTurns.axialPicture`: the picture.
* `FurtherTheory.RibbonTurns.axialPicture_comp`: these compose to the products.
-/

open scoped ContDiff Matrix

open CategoryTheory HigherBord HigherFusion

noncomputable section

namespace FurtherTheory.RibbonTurns

variable {J K N : Cell}

/-- The point under a rotation and an operator of parameters. -/
def axialTarget {l m : ℕ} (r : Matrix.rotationGroup 3) (p : Fin (l + 1) →o Fin (m + 1))
    (x : SpacePoint l) : SpacePoint m :=
  (rotationMatrix r *ᵥ x.1, ExtSimplex.map p x.2)

/-- The rotation keeps the last coordinate up to a factor and, over the operator of parameters,
carries box into box and intervals into intervals. -/
structure IsAxial (J K : Cell) (r : Matrix.rotationGroup 3)
    (p : Fin (J.dim + 1) →o Fin (K.dim + 1)) : Prop where
  /-- The last coordinate is kept, up to a factor. -/
  axis : ∃ c : ℝ, ∀ v, (rotationMatrix r *ᵥ v) 2 = c * v 2
  /-- The box goes into the box. -/
  box : ∀ x, x ∈ boxFamily J.I → axialTarget r p x ∈ boxFamily K.I
  /-- The intervals go into intervals. -/
  slab : ∀ i x, J.InSlab i x → K.InSlab i (axialTarget r p x)

/-- Rotations act by their products. -/
theorem rotationMatrix_mulVec (r r' : Matrix.rotationGroup 3) (v : Fin 3 → ℝ) :
    rotationMatrix r' *ᵥ (rotationMatrix r *ᵥ v) = rotationMatrix (r' * r) *ᵥ v :=
  Matrix.mulVec_mulVec v _ _

/-- Axial targets compose. -/
theorem axialTarget_comp {l m n : ℕ} (r r' : Matrix.rotationGroup 3)
    (p : Fin (l + 1) →o Fin (m + 1)) (p' : Fin (m + 1) →o Fin (n + 1)) (x : SpacePoint l) :
    axialTarget r' p' (axialTarget r p x) = axialTarget (r' * r) (p'.comp p) x :=
  Prod.ext (rotationMatrix_mulVec r r' x.1)
    (by simp [axialTarget, OrderHom.comp_coe, ExtSimplex.map_comp])

/-- Axial rotations compose. -/
theorem IsAxial.comp {r r' : Matrix.rotationGroup 3} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)}
    {p' : Fin (K.dim + 1) →o Fin (N.dim + 1)} (h : IsAxial J K r p) (h' : IsAxial K N r' p') :
    IsAxial J N (r' * r) (p'.comp p) where
  axis := by
    obtain ⟨c, hc⟩ := h.axis
    obtain ⟨c', hc'⟩ := h'.axis
    exact ⟨c' * c, fun v => by rw [← rotationMatrix_mulVec, hc', hc, mul_assoc]⟩
  box x hx := axialTarget_comp r r' p p' x ▸ h'.box _ (h.box x hx)
  slab i x hx := axialTarget_comp r r' p p' x ▸ h'.slab i _ (h.slab i x hx)

/-- The points over which an axial map has strands. -/
def axialSet (J K : Cell) (r : Matrix.rotationGroup 3)
    (p : Fin (J.dim + 1) →o Fin (K.dim + 1)) : Set (SpacePoint J.dim) :=
  {x | x ∈ boxFamily J.I ∧ axialTarget r p x ∈ K.tubeSpace}

/-- Axial targets depend continuously on the point. -/
theorem continuous_axialTarget {l m : ℕ} (r : Matrix.rotationGroup 3)
    (p : Fin (l + 1) →o Fin (m + 1)) : Continuous (axialTarget r p) :=
  (Continuous.matrix_mulVec continuous_const continuous_fst).prodMk
    ((ExtSimplex.continuous_map p).comp' continuous_snd)

/-- The set of an axial map is open. -/
theorem isOpen_axialSet (J K : Cell) (r : Matrix.rotationGroup 3)
    (p : Fin (J.dim + 1) →o Fin (K.dim + 1)) : IsOpen (axialSet J K r p) :=
  J.isOpen_box.inter (K.isOpen_tubeSpace.preimage (continuous_axialTarget r p))

/-- The linear map to space. -/
def axialMap (J K : Cell) (r : Matrix.rotationGroup 3)
    (p : Fin (J.dim + 1) →o Fin (K.dim + 1)) : SpacePoint J.dim → Fin 3 → ℝ :=
  (axialSet J K r p).indicator fun x => rotationMatrix r *ᵥ x.1

/-- The linear map to space on its set. -/
theorem axialMap_of_mem {r : Matrix.rotationGroup 3} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)}
    {x : SpacePoint J.dim} (hx : x ∈ axialSet J K r p) :
    axialMap J K r p x = rotationMatrix r *ᵥ x.1 :=
  Set.indicator_of_mem (s := axialSet J K r p) hx fun x => rotationMatrix r *ᵥ x.1

/-- The linear map to space is zero off its set. -/
theorem axialMap_of_notMem {r : Matrix.rotationGroup 3} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)}
    {x : SpacePoint J.dim} (hx : x ∉ axialSet J K r p) : axialMap J K r p x = 0 :=
  Set.indicator_of_notMem (s := axialSet J K r p) hx fun x => rotationMatrix r *ᵥ x.1

/-- The constant frame on its set. -/
theorem axialFrame_of_mem {r : Matrix.rotationGroup 3} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)}
    {x : SpacePoint J.dim} (hx : x ∈ axialSet J K r p) (t : unitInterval) :
    (axialSet J K r p).indicator (fun _ (_ : unitInterval) => rotationMatrix r) x t =
      rotationMatrix r :=
  congrFun (Set.indicator_of_mem (s := axialSet J K r p) hx
    fun _ (_ : unitInterval) => rotationMatrix r) t

/-- The derivative of the linear map to space is the rotation. -/
theorem spaceJacobian_axialMap {r : Matrix.rotationGroup 3}
    {p : Fin (J.dim + 1) →o Fin (K.dim + 1)} {x : SpacePoint J.dim}
    (hx : x ∈ axialSet J K r p) :
    spaceJacobian (axialMap J K r p) x = rotationMatrix r := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (Matrix.toLin' (rotationMatrix r)).toContinuousLinearMap
  have he : (fun y => axialMap J K r p (y, x.2)) =ᶠ[nhds x.1] ⇑L :=
    Filter.eventually_of_mem
      (((isOpen_axialSet J K r p).preimage (continuous_id.prodMk continuous_const)).mem_nhds hx)
      fun y hy => axialMap_of_mem hy
  rw [spaceJacobian, he.fderiv_eq, L.fderiv]
  exact LinearMap.toMatrix'_toLin' _

/-- The set of an axial map lies in the strand region. -/
theorem IsAxial.axialSet_subset {r : Matrix.rotationGroup 3}
    {p : Fin (J.dim + 1) →o Fin (K.dim + 1)} (h : IsAxial J K r p) :
    axialSet J K r p ⊆ J.tubeSpace :=
  fun x hx => ⟨hx.1, fun hi => hx.2.2.1 (h.slab 0 x hi), fun hi => hx.2.2.2 (h.slab 1 x hi)⟩

/-- The determinant of a rotation is one. -/
theorem det_rotationMatrix (r : Matrix.rotationGroup 3) : (rotationMatrix r).det = 1 :=
  r.2

/-- A rotation is onto. -/
theorem exists_rotationMatrix_mulVec_eq (r : Matrix.rotationGroup 3) (w : Fin 3 → ℝ) :
    ∃ v, rotationMatrix r *ᵥ v = w :=
  TubeMap.exists_mulVec_eq (by rw [det_rotationMatrix]; exact one_ne_zero) w

/-- An axial rotation carries only horizontal vectors to horizontal ones. -/
theorem IsAxial.eq_zero {r : Matrix.rotationGroup 3} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)}
    (h : IsAxial J K r p) {v : Fin 3 → ℝ} (hv : (rotationMatrix r *ᵥ v) 2 = 0) : v 2 = 0 := by
  obtain ⟨c, hc⟩ := h.axis
  obtain ⟨u, hu⟩ := exists_rotationMatrix_mulVec_eq r 1
  have h1 : c * u 2 = 1 := (hc u).symm.trans (congrFun hu 2)
  exact (mul_eq_zero.1 ((hc v).symm.trans hv)).resolve_left (left_ne_zero_of_mul_eq_one h1)

/-- An axial rotation gives a tube. -/
theorem IsAxial.isTubeMap {r : Matrix.rotationGroup 3}
    {p : Fin (J.dim + 1) →o Fin (K.dim + 1)} (h : IsAxial J K r p) :
    IsTubeMap J K p (axialSet J K r p) (axialMap J K r p) := by
  have hψ : ∀ {x}, x ∈ axialSet J K r p →
      ((axialMap J K r p x, ExtSimplex.map p x.2) : SpacePoint K.dim) = axialTarget r p x :=
    fun hx => Prod.ext (axialMap_of_mem hx) rfl
  dsimp only [IsTubeMap]
  refine ⟨isOpen_axialSet J K r p, h.axialSet_subset, fun x hx => axialMap_of_notMem hx,
    fun x hx => (hψ hx).symm ▸ hx.2, ?_, fun x hx w => ?_, fun x hx => ?_, fun x hx h0 => ?_,
    fun x hx hi => ?_, fun L hL hLc => ?_, fun L hL hLc W hW hWc => ?_⟩
  · exact ((Matrix.toLin' (rotationMatrix r)).toContinuousLinearMap.contDiff.comp
      contDiff_fst).contDiffOn.congr fun v hv => axialMap_of_mem hv
  · rw [spaceJacobian_axialMap hx]
    obtain ⟨v, hv⟩ := exists_rotationMatrix_mulVec_eq r w
    exact ⟨v, by rw [hv], by rw [hv]⟩
  · rw [spaceJacobian_axialMap hx, det_rotationMatrix]
    exact zero_le_one
  · rw [spaceJacobian_axialMap hx, det_rotationMatrix] at h0
    exact absurd h0 one_ne_zero
  · rw [spaceJacobian_axialMap hx, hψ hx]
    obtain ⟨c, hc⟩ := h.axis
    refine ⟨h.slab 2 x hi, fun v hv => (hc v).trans (by rw [hv, mul_zero]), fun w => ?_⟩
    obtain ⟨v, hv⟩ := exists_rotationMatrix_mulVec_eq r ![w 0, w 1, 0]
    exact ⟨v, h.eq_zero (by rw [hv]; rfl), by rw [hv]; rfl, by rw [hv]; rfl⟩
  · exact ⟨axialTarget r p '' L, by rintro _ ⟨x, hx, rfl⟩; exact h.box x (hL hx),
      hLc.image (continuous_axialTarget r p), fun x hx hxL => ⟨x, hxL, (hψ hx).symm⟩⟩
  · convert hLc.inter_right (hWc.isClosed.preimage (continuous_axialTarget r p)) using 1
    ext x
    refine ⟨fun ⟨hx, hxL, hxW⟩ => ⟨hxL, (hψ hx ▸ hxW : axialTarget r p x ∈ W)⟩,
      fun ⟨hxL, hxW⟩ => ?_⟩
    have hx : x ∈ axialSet J K r p := ⟨hL hxL, hW hxW⟩
    exact ⟨hx, hxL, (hψ hx).symm ▸ hxW⟩

/-- The tube of an axial rotation. -/
def axialTube {r : Matrix.rotationGroup 3} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)}
    (h : IsAxial J K r p) : TubeMap J K :=
  ⟨(p, axialSet J K r p, axialMap J K r p), h.isTubeMap⟩

/-- The constant frame of the rotation frames the tube. -/
theorem isFraming_axial {r : Matrix.rotationGroup 3} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)}
    (h : IsAxial J K r p) :
    IsFraming (axialTube h) (ContinuousMap.const _ r)
      ((axialSet J K r p).indicator fun _ _ => rotationMatrix r) := by
  refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t _ => ?_, fun x hx => ?_⟩
  · exact congrFun (Set.indicator_of_notMem (s := axialSet J K r p) hx
      fun _ (_ : unitInterval) => rotationMatrix r) t
  · exact (continuousOn_const (c := rotationMatrix r)).congr fun y hy =>
      axialFrame_of_mem hy.1 y.2
  · exact (axialFrame_of_mem hx 0).trans (spaceJacobian_axialMap hx).symm
  · rw [axialFrame_of_mem hx t, det_rotationMatrix]
    exact one_pos
  · exact axialFrame_of_mem hx 1

/-- The picture of an axial rotation: the linear tube with the constant frame. -/
def axialPicture {r : Matrix.rotationGroup 3} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)}
    (h : IsAxial J K r p) : Picture J K :=
  ⟨(axialTube h, ContinuousMap.const _ r, (axialSet J K r p).indicator fun _ _ => rotationMatrix r),
    isFraming_axial h⟩

/-- Axial pictures of the same rotation and operator are equal. -/
theorem axialPicture_congr {r r' : Matrix.rotationGroup 3}
    {p p' : Fin (J.dim + 1) →o Fin (K.dim + 1)} (hr : r = r') (hp : p = p')
    (h : IsAxial J K r p) (h' : IsAxial J K r' p') : axialPicture h = axialPicture h' := by
  subst hr hp
  rfl

/-- The tube of a composite of axial rotations. -/
theorem axialTube_comp {r r' : Matrix.rotationGroup 3} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)}
    {p' : Fin (K.dim + 1) →o Fin (N.dim + 1)} (h : IsAxial J K r p) (h' : IsAxial K N r' p') :
    (axialTube h).comp (axialTube h') = axialTube (h.comp h') := by
  have hU : TubeMap.compSet (axialTube h) (axialTube h') = axialSet J N (r' * r) (p'.comp p) := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      have e : (axialTube h).toTarget x = axialTarget r p x :=
        Prod.ext (axialMap_of_mem hx) rfl
      rw [e] at hx'
      exact ⟨hx.1, axialTarget_comp r r' p p' x ▸ hx'.2⟩
    · intro hx
      have hy : axialTarget r p x ∈ axialSet K N r' p' :=
        ⟨h.box x hx.1, (axialTarget_comp r r' p p' x).symm ▸ hx.2⟩
      have hx' : x ∈ axialSet J K r p := ⟨hx.1, h'.axialSet_subset hy⟩
      have e : (axialTube h).toTarget x = axialTarget r p x :=
        Prod.ext (axialMap_of_mem hx') rfl
      exact ⟨hx', e.symm ▸ hy⟩
  refine TubeMap.ext rfl hU (funext fun x => ?_)
  by_cases hx : x ∈ TubeMap.compSet (axialTube h) (axialTube h')
  · refine (TubeMap.compMap_of_mem _ _ hx).trans ?_
    refine (axialMap_of_mem hx.2).trans ?_
    refine (congrArg (rotationMatrix r' *ᵥ ·) (axialMap_of_mem hx.1)).trans ?_
    exact (rotationMatrix_mulVec r r' x.1).trans (axialMap_of_mem (hU.le hx)).symm
  · exact (((axialTube h).comp (axialTube h')).eq_zero x hx).trans
      (axialMap_of_notMem fun hn => hx (hU.ge hn)).symm

/-- Axial pictures compose to the picture of the product. -/
theorem axialPicture_comp {r r' : Matrix.rotationGroup 3}
    {p : Fin (J.dim + 1) →o Fin (K.dim + 1)} {p' : Fin (K.dim + 1) →o Fin (N.dim + 1)}
    (h : IsAxial J K r p) (h' : IsAxial K N r' p') :
    (axialPicture h).comp (axialPicture h') = axialPicture (h.comp h') := by
  refine picture_ext (axialTube_comp h h') (ContinuousMap.ext fun _ => rfl) fun x hx t => ?_
  refine (Picture.compFrame_of_mem (axialPicture h) (axialPicture h') hx t).trans ?_
  have hx' : x ∈ axialSet J N (r' * r) (p'.comp p) :=
    (congrArg TubeMap.U (axialTube_comp h h')).le hx
  change (axialSet K N r' p').indicator (fun _ _ => rotationMatrix r') _ t *
      (axialSet J K r p).indicator (fun _ _ => rotationMatrix r) x t =
    (axialSet J N (r' * r) (p'.comp p)).indicator (fun _ _ => rotationMatrix (r' * r)) x t
  rw [axialFrame_of_mem hx.2, axialFrame_of_mem hx.1, axialFrame_of_mem hx']
  rfl

/-- The axial target of the rotation `1`. -/
theorem axialTarget_one {l m : ℕ} (p : Fin (l + 1) →o Fin (m + 1)) (x : SpacePoint l) :
    axialTarget 1 p x = (x.1, ExtSimplex.map p x.2) :=
  Prod.ext (Matrix.one_mulVec x.1) rfl

/-- An operator of cells is axial for the rotation `1`. -/
theorem isAxial_operator (e : CellOperator J K) : IsAxial J K 1 e.1.1 where
  axis := ⟨1, fun v => (congrFun (Matrix.one_mulVec v) 2).trans (one_mul (v 2)).symm⟩
  box x hx := (axialTarget_one e.1.1 x).symm ▸ e.map_box x hx
  slab i x hx := (axialTarget_one e.1.1 x).symm ▸ e.map_inSlab i x hx

/-- The picture of an operator of cells is axial. -/
theorem axialPicture_operator (e : CellOperator J K) :
    axialPicture (isAxial_operator e) = CellOperator.picture e := by
  have hU : axialSet J K 1 e.1.1 = e.tube.U :=
    Set.ext fun x => and_congr Iff.rfl (by rw [axialTarget_one])
  have ht : axialTube (isAxial_operator e) = e.tube := by
    refine TubeMap.ext rfl hU (funext fun x => ?_)
    by_cases hx : x ∈ axialSet J K 1 e.1.1
    · exact (axialMap_of_mem hx).trans ((Matrix.one_mulVec x.1).trans
        (Set.indicator_of_mem (s := e.tube.U) (hU.le hx) Prod.fst).symm)
    · exact (axialMap_of_notMem hx).trans (e.tube.eq_zero x fun hn => hx (hU.ge hn)).symm
  refine picture_ext ht rfl fun x hx t => ?_
  exact (axialFrame_of_mem hx t).trans
    (congrFun (Set.indicator_of_mem (s := e.tube.U) (hU.le hx)
      (1 : SpacePoint J.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t).symm

end FurtherTheory.RibbonTurns

end
