/-
The collar of the boundary torus of the truncated model of a rank two cusp.
-/
import Canon.Lemmas.Hyperbolic.CuspShapeModel
import Canon.Lemmas.Hyperbolic.TruncatedTorus
import Canon.Published3.Topology.Collar

/-!
# The collar of the truncated model of a cusp

The truncated model of a rank two cusp is the product of its boundary torus and the half-open
interval `(0, 1]` of the heights.

* `Hyperbolic.TruncatedCusp.Model w₁ w₂`: the space underlying the model of the cusp.
* `Hyperbolic.TruncatedCusp.collar`: the collar of the boundary with the parameter `1 - t`.
* `Hyperbolic.TruncatedCusp.boundaryTorus`: the boundary is a torus.
* `Hyperbolic.TruncatedCusp.structureOf f`: the complete hyperbolic structure of the interior for a
  homeomorphism `f` of the model of the cusp.
* `Hyperbolic.TruncatedCusp.flip`: the homeomorphism that sends the height `t` to `1 / t`.
* `Hyperbolic.TruncatedCusp.collarLift`, `Hyperbolic.TruncatedCusp.turnedLift`: the lifts of the
  collar to hyperbolic space for the structures without and with this homeomorphism.
-/

open scoped Manifold

open Set Topology

noncomputable section

namespace Hyperbolic.TruncatedCusp

open UpperHalfSpace CompleteStructure

variable {w₁ w₂ : ℂ} {h : LinearIndependent ℝ ![w₁, w₂]}

variable (w₁ w₂) in
/-- The space underlying the model of a rank two cusp. -/
abbrev Model : Type :=
  MulAction.orbitRel.Quotient (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace

/-- The projection to the model of the cusp is a quotient map. -/
private theorem isOpenQuotientMap_proj : IsOpenQuotientMap (cuspModel w₁ w₂ h).proj :=
  ⟨(cuspModel w₁ w₂ h).proj_surj, (cuspModel w₁ w₂ h).proj_continuous,
    (cuspModel w₁ w₂ h).proj_isOpenMap⟩

variable (h) in
/-- The height of a point of the model of the cusp. -/
def height (x : Model w₁ w₂) : ℝ :=
  ((cuspModel w₁ w₂ h).liftPoint x).t

/-- The height of the image of a point of hyperbolic space. -/
theorem height_proj (p : UpperHalfSpace) : height h ((cuspModel w₁ w₂ h).proj p) = p.t := by
  obtain ⟨γ, hγ, hp⟩ := (cuspModel w₁ w₂ h).proj_eq_iff_exists_mem.1
    ((cuspModel w₁ w₂ h).proj_liftPoint ((cuspModel w₁ w₂ h).proj p))
  exact (cuspModel_apply_t hγ _).symm.trans (congrArg UpperHalfSpace.t hp)

/-- Heights are positive. -/
theorem height_pos (x : Model w₁ w₂) : 0 < height h x :=
  ((cuspModel w₁ w₂ h).liftPoint x).t_pos

/-- The height is continuous. -/
theorem continuous_height : Continuous (height h) := by
  rw [(isOpenQuotientMap_proj (h := h)).isQuotientMap.continuous_iff]
  have e : height h ∘ (cuspModel w₁ w₂ h).proj = fun p => p.t := funext height_proj
  rw [e]
  exact continuous_snd.comp continuous_coords

variable (h) in
/-- The point of the model of the cusp that lies above or below a given point at the height `r`. -/
def moveTo (x : Model w₁ w₂) (r : Ioi (0 : ℝ)) : Model w₁ w₂ :=
  (cuspModel w₁ w₂ h).proj (UpperHalfSpace.mk ((cuspModel w₁ w₂ h).liftPoint x).z r r.2)

/-- The point at the height `r` for the image of a point of hyperbolic space. -/
theorem moveTo_proj (p : UpperHalfSpace) (r : Ioi (0 : ℝ)) :
    moveTo h ((cuspModel w₁ w₂ h).proj p) r =
      (cuspModel w₁ w₂ h).proj (UpperHalfSpace.mk p.z r r.2) := by
  obtain ⟨γ, hγ, hp⟩ := (cuspModel w₁ w₂ h).proj_eq_iff_exists_mem.1
    ((cuspModel w₁ w₂ h).proj_liftPoint ((cuspModel w₁ w₂ h).proj p))
  refine (cuspModel w₁ w₂ h).proj_eq_iff_exists_mem.2 ⟨γ, hγ, ?_⟩
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  have hz : ((cuspModel w₁ w₂ h).liftPoint ((cuspModel w₁ w₂ h).proj p)).z + (m * w₁ + n * w₂) =
      p.z := congrArg UpperHalfSpace.z hp
  exact UpperHalfSpace.ext hz rfl

/-- The height of the point at the height `r`. -/
theorem height_moveTo (x : Model w₁ w₂) (r : Ioi (0 : ℝ)) : height h (moveTo h x r) = r :=
  height_proj _

/-- Two changes of the height are the second one. -/
theorem moveTo_moveTo (x : Model w₁ w₂) (r r' : Ioi (0 : ℝ)) :
    moveTo h (moveTo h x r) r' = moveTo h x r' :=
  moveTo_proj _ _

/-- A point is the one at its own height. -/
theorem moveTo_height (x : Model w₁ w₂) (r : Ioi (0 : ℝ)) (hr : (r : ℝ) = height h x) :
    moveTo h x r = x := by
  obtain ⟨p, rfl⟩ := (cuspModel w₁ w₂ h).proj_surj x
  rw [moveTo_proj]
  exact congrArg _ (UpperHalfSpace.ext rfl (hr.trans (height_proj p)))

/-- The change of the height is continuous. -/
theorem continuous_moveTo : Continuous fun q : Model w₁ w₂ × Ioi (0 : ℝ) => moveTo h q.1 q.2 := by
  rw [(isOpenQuotientMap_proj (h := h).prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff]
  have e : (fun q : Model w₁ w₂ × Ioi (0 : ℝ) => moveTo h q.1 q.2) ∘
      Prod.map (cuspModel w₁ w₂ h).proj id =
        fun q => (cuspModel w₁ w₂ h).proj (UpperHalfSpace.mk q.1.z q.2 q.2.2) :=
    funext fun q => moveTo_proj _ _
  rw [e]
  exact (cuspModel w₁ w₂ h).proj_continuous.comp (Continuous.subtype_mk
    ((continuous_fst.comp (continuous_coords.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)) _)

/-- The points of the boundary are those at the height one. -/
theorem mem_boundary_iff (x : TruncatedCusp w₁ w₂ h) :
    x ∈ (𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h) ↔ height h x.val = 1 := by
  obtain ⟨p, hp, hpx⟩ := x.2
  have hx : x.val = (cuspModel w₁ w₂ h).proj p := hpx.symm
  rw [← ModelWithCorners.compl_interior, interior_eq, mem_compl_iff, mem_ofPred_eq, hx, height_proj]
  exact (proj_mem_image_iff (Iio 1) p).not.trans
    ⟨fun h => le_antisymm hp (not_lt.1 h), fun h h' => h'.ne h⟩

/-- The heights in the truncated model are at most one. -/
theorem one_sub_height_mem (x : TruncatedCusp w₁ w₂ h) : 1 - height h x.val ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨p, hp, hpx⟩ := x.2
  have hx : x.val = (cuspModel w₁ w₂ h).proj p := hpx.symm
  rw [hx, height_proj]
  exact ⟨sub_nonneg.2 hp, sub_lt_self 1 p.t_pos⟩

/-- The truncated model is the product of its boundary and the interval of the heights. -/
def collarHomeomorph : (𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h) × Ico (0 : ℝ) 1 ≃ₜ
    TruncatedCusp w₁ w₂ h where
  toFun q := mk (UpperHalfSpace.mk ((cuspModel w₁ w₂ h).liftPoint q.1.1.val).z (1 - q.2)
    (sub_pos.2 q.2.2.2)) (sub_le_self 1 q.2.2.1)
  invFun x := (⟨mk (UpperHalfSpace.mk ((cuspModel w₁ w₂ h).liftPoint x.val).z 1 one_pos) le_rfl,
    (mem_boundary_iff _).2 (height_proj _)⟩, ⟨1 - height h x.val, one_sub_height_mem x⟩)
  left_inv q := by
    refine Prod.ext (Subtype.ext (ext ?_)) (Subtype.ext ?_)
    · exact (moveTo_moveTo _ ⟨1 - q.2, sub_pos.2 q.2.2.2⟩ ⟨1, mem_Ioi.2 one_pos⟩).trans
        (moveTo_height _ _ ((mem_boundary_iff _).1 q.1.2).symm)
    · exact (congrArg (1 - ·) (height_proj _)).trans (sub_sub_cancel 1 _)
  right_inv x := ext ((moveTo_moveTo _ ⟨1, mem_Ioi.2 one_pos⟩ ⟨1 - (1 - height h x.val),
    (height_pos x.val).trans_eq (sub_sub_cancel 1 _).symm⟩).trans
      (moveTo_height _ _ (sub_sub_cancel 1 _)))
  continuous_toFun := continuous_iff.2 (continuous_moveTo.comp
    ((continuous_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (Continuous.subtype_mk (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
        fun q => sub_pos.2 q.2.2.2)))
  continuous_invFun := (Continuous.subtype_mk (continuous_iff.2 (continuous_moveTo.comp
    (continuous_val.prodMk (continuous_const (y := ⟨1, mem_Ioi.2 one_pos⟩))))) _).prodMk
      (Continuous.subtype_mk (continuous_const.sub (continuous_height.comp continuous_val)) _)

/-- The collar of the boundary of the truncated model whose parameter is `1 - t`. -/
def collar : Published3.Collar ((𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h)) 1 where
  toFun := collarHomeomorph
  pos := one_pos
  isOpenEmbedding := collarHomeomorph.isOpenEmbedding
  apply_zero x := ext (moveTo_height x.1.val ⟨1 - 0, mem_Ioi.2 (by norm_num)⟩
    ((sub_zero 1).trans ((mem_boundary_iff _).1 x.2).symm))

/-- The boundary of the truncated model is a torus. -/
def boundaryTorus : Circle × Circle ≃ₜ (𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h) :=
  isEmbedding_torus.toHomeomorph.trans (Homeomorph.setCongr range_torus)

/-- The points of the collar over the point `(e^{2πix}, e^{2πiy})` of the torus. -/
theorem collar_boundaryTorus (x y : ℝ) (s : Ico (0 : ℝ) 1) :
    (collar (h := h)).toFun (boundaryTorus (Circle.exp (2 * Real.pi * x),
      Circle.exp (2 * Real.pi * y)), s) =
      mk (UpperHalfSpace.mk (x * w₁ + y * w₂) (1 - s) (sub_pos.2 s.2.2)) (sub_le_self 1 s.2.1) := by
  refine ext ((congrArg (fun b : TruncatedCusp w₁ w₂ h =>
    moveTo h b.val ⟨1 - s, sub_pos.2 s.2.2⟩) (torus_exp x y)).trans ?_)
  exact moveTo_proj _ _

variable (h) in
/-- The complete hyperbolic structure of the interior of the truncated model that is transported
from the model of the cusp by the embedding `incl`, after a homeomorphism `f` of the model. -/
def structureOf (f : Model w₁ w₂ ≃ₜ Model w₁ w₂) :
    CompleteStructure ((𝓡∂ 3).interior (TruncatedCusp w₁ w₂ h)) where
  Γ := (cuspModel w₁ w₂ h).Γ
  free := (cuspModel w₁ w₂ h).free
  properlyDiscontinuous := (cuspModel w₁ w₂ h).properlyDiscontinuous
  homeomorph :=
    (f.trans (isEmbedding_incl.toHomeomorph.trans (Homeomorph.setCongr range_incl))).symm

/-- The projection of the transported structure. -/
theorem coe_proj_structureOf (f : Model w₁ w₂ ≃ₜ Model w₁ w₂) (p : UpperHalfSpace) :
    ((structureOf h f).proj p : TruncatedCusp w₁ w₂ h) = incl (f ((cuspModel w₁ w₂ h).proj p)) :=
  rfl

/-- The closed horoball of height one about the point at infinity covers a cusp of the transported
structure. -/
theorem isCuspHoroball_structureOf (f : Model w₁ w₂ ≃ₜ Model w₁ w₂) :
    (structureOf h f).IsCuspHoroball 1 :=
  isCuspHoroball_one_cuspModel w₁ w₂ h

variable (h) in
/-- The homeomorphism of the model of the cusp that sends the height `t` to `1 / t`. -/
def flip : Model w₁ w₂ ≃ₜ Model w₁ w₂ where
  toFun x := moveTo h x ⟨(height h x)⁻¹, inv_pos.2 (height_pos x)⟩
  invFun x := moveTo h x ⟨(height h x)⁻¹, inv_pos.2 (height_pos x)⟩
  left_inv _ := (moveTo_moveTo _ _ _).trans
    (moveTo_height _ _ ((congrArg (·⁻¹) (height_moveTo _ _)).trans (inv_inv _)))
  right_inv _ := (moveTo_moveTo _ _ _).trans
    (moveTo_height _ _ ((congrArg (·⁻¹) (height_moveTo _ _)).trans (inv_inv _)))
  continuous_toFun := continuous_moveTo.comp (continuous_id.prodMk
    (Continuous.subtype_mk (continuous_height.inv₀ fun x => (height_pos x).ne') _))
  continuous_invFun := continuous_moveTo.comp (continuous_id.prodMk
    (Continuous.subtype_mk (continuous_height.inv₀ fun x => (height_pos x).ne') _))

/-- The turn of the image of a point of hyperbolic space. -/
theorem flip_proj (p : UpperHalfSpace) : flip h ((cuspModel w₁ w₂ h).proj p) =
    (cuspModel w₁ w₂ h).proj (UpperHalfSpace.mk p.z p.t⁻¹ (inv_pos.2 p.t_pos)) :=
  (moveTo_proj p _).trans (congrArg (cuspModel w₁ w₂ h).proj
    (UpperHalfSpace.ext rfl (congrArg (·⁻¹) (height_proj p))))

/-- The height in the truncated model of the image of a point of hyperbolic space after the turn. -/
theorem height_incl_flip (p : UpperHalfSpace) :
    height h (incl (flip h ((cuspModel w₁ w₂ h).proj p)) : TruncatedCusp w₁ w₂ h).val =
      1 / (p.t + 1) := by
  have ht := p.t_pos
  rw [flip_proj, incl_proj, val_mk, height_proj, compress_t, mk_t, Icc.coe_one]
  field_simp

variable (w₁ w₂) in
/-- The lift of the collar of the truncated model: the torus with the parameter `s` has the height
`1 / s - 1` in hyperbolic space. -/
def collarLift : C(ℝ × ℝ × Ioo (0 : ℝ) 1, UpperHalfSpace) where
  toFun p := UpperHalfSpace.mk (p.1 * w₁ + p.2.1 * w₂) (1 / p.2.2 - 1)
    (sub_pos.2 (one_lt_one_div p.2.2.2.1 p.2.2.2.2))
  continuous_toFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
    ((continuous_const.div (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      fun p => p.2.2.2.1.ne').sub continuous_const)) _

/-- The image of the lift in the truncated model. -/
theorem incl_proj_collarLift (x y : ℝ) (s : Ioo (0 : ℝ) 1) :
    incl ((cuspModel w₁ w₂ h).proj (collarLift w₁ w₂ (x, y, s))) =
      (collar (h := h)).toFun (boundaryTorus (Circle.exp (2 * Real.pi * x),
        Circle.exp (2 * Real.pi * y)), ⟨s, s.2.1.le, s.2.2⟩) := by
  have hs := s.2.1.ne'
  have e : compress 1 (collarLift w₁ w₂ (x, y, s)) =
      UpperHalfSpace.mk (x * w₁ + y * w₂) (1 - s) (sub_pos.2 s.2.2) := by
    refine UpperHalfSpace.ext rfl ?_
    change (1 / s - 1 : ℝ) / (1 + 1 * (1 / s - 1)) = 1 - s
    field_simp
    ring
  rw [collar_boundaryTorus, incl_proj]
  exact ext (congrArg (cuspModel w₁ w₂ h).proj e)

/-- The heights of the lift tend to infinity towards the boundary. -/
theorem exists_forall_lt_collarLift (T : ℝ) : ∃ ε > (0 : ℝ), ∀ (x y : ℝ) (s : Ioo (0 : ℝ) 1),
    s < ε → T < (collarLift w₁ w₂ (x, y, s)).t := by
  refine ⟨1 / (|T| + 1), by positivity, fun x y s hs => ?_⟩
  change T < 1 / s - 1
  have h1 := (lt_one_div s.2.1 (by positivity)).1 hs
  linarith [le_abs_self T]

variable (w₁ w₂) in
/-- The lift of the collar of the truncated model for the turned hyperbolic structure. -/
def turnedLift : C(ℝ × ℝ × Ioo (0 : ℝ) 1, UpperHalfSpace) where
  toFun p := UpperHalfSpace.mk (collarLift w₁ w₂ p).z (collarLift w₁ w₂ p).t⁻¹
    (inv_pos.2 (collarLift w₁ w₂ p).t_pos)
  continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp (continuous_coords.comp
    (collarLift w₁ w₂).continuous)).prodMk ((continuous_snd.comp (continuous_coords.comp
      (collarLift w₁ w₂).continuous)).inv₀ fun p => (collarLift w₁ w₂ p).t_pos.ne')) _

/-- The image of the turned lift in the truncated model, after the turn. -/
theorem incl_flip_turnedLift (x y : ℝ) (s : Ioo (0 : ℝ) 1) :
    incl (flip h ((cuspModel w₁ w₂ h).proj (turnedLift w₁ w₂ (x, y, s)))) =
      (collar (h := h)).toFun (boundaryTorus (Circle.exp (2 * Real.pi * x),
        Circle.exp (2 * Real.pi * y)), ⟨s, s.2.1.le, s.2.2⟩) := by
  rw [flip_proj, ← incl_proj_collarLift]
  exact congrArg (fun p => incl ((cuspModel w₁ w₂ h).proj p)) (UpperHalfSpace.ext rfl (inv_inv _))

end Hyperbolic.TruncatedCusp
