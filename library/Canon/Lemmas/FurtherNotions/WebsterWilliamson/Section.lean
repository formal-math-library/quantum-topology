import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levels
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.NormalForm

/-!
# The contraction of the diagram of a closed braid

Over the space of the closed braid, the space of the diagram is contractible: the first rows of the
matrices and the vectors between the letters can be moved to those that the second rows and the last
vectors determine.

## Main statements

* `FurtherNotions.WebsterWilliamson.DiagramSpace.isIso_unit_toClosedBraid`: the direct image of an
  inverse image along the map to the space of the closed braid is the given complex of sheaves.
-/

universe v

open scoped lp unitInterval MatrixGroups
open CategoryTheory Soergel StatementNotions.WebsterWilliamson TopCat.Sheaf.Microlocal
open WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A path between two nonzero vectors of Hilbert space that avoids the origin. It passes through
copies of the vectors that are orthogonal to each other. -/
def vectorPath (u v : ℓ²(ℕ, ℂ)) (t : ℝ) : ℓ²(ℕ, ℂ) :=
  ((max 0 (1 - 3 * t) : ℝ) : ℂ) • u + ((max 0 (1 - |3 * t - 1|) : ℝ) : ℂ) • copy 0 u +
    (((max 0 (1 - |3 * t - 2|) : ℝ) : ℂ) • copy 1 v + ((max 0 (3 * t - 2) : ℝ) : ℂ) • v)

/-- The path depends continuously on its ends and on the time. -/
theorem continuous_vectorPath {X : Type*} [TopologicalSpace X] {u v : X → ℓ²(ℕ, ℂ)} {t : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) (ht : Continuous t) :
    Continuous fun x ↦ vectorPath (u x) (v x) (t x) := by
  have h₁ := (continuous_copy 0).comp hu
  have h₂ := (continuous_copy 1).comp hv
  unfold vectorPath
  fun_prop

/-- The path begins at the first vector. -/
theorem vectorPath_zero (u v : ℓ²(ℕ, ℂ)) : vectorPath u v 0 = u := by
  simp [vectorPath]

/-- The path ends at the second vector. -/
theorem vectorPath_one (u v : ℓ²(ℕ, ℂ)) : vectorPath u v 1 = v := by
  norm_num [vectorPath]

/-- A common multiple of both ends gives the multiple of the path. -/
theorem vectorPath_smul (c : ℂ) (u v : ℓ²(ℕ, ℂ)) (t : ℝ) :
    vectorPath (c • u) (c • v) t = c • vectorPath u v t := by
  simp only [vectorPath, copy_smul, smul_add, smul_comm c]

/-- Between nonzero vectors the path avoids the origin. -/
theorem vectorPath_ne_zero {u v : ℓ²(ℕ, ℂ)} (hu : u ≠ 0) (hv : v ≠ 0) (t : I) :
    vectorPath u v t ≠ 0 := by
  obtain ⟨t, h₀, h₁⟩ := t
  change vectorPath u v t ≠ 0
  obtain h | h := le_total (3 * t) 1
  · have e : vectorPath u v t = ((1 - 3 * t : ℝ) : ℂ) • u + ((3 * t : ℝ) : ℂ) • copy 0 u := by
      rw [vectorPath, max_eq_right (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith), abs_of_nonpos (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), Complex.ofReal_zero, zero_smul, zero_smul, add_zero, add_zero]
      congr 3
      ring
    exact e ▸ fun h ↦ hu (eq_zero_of_tensor_single 0 _ h)
  obtain h' | h' := le_total (3 * t) 2
  · have e : vectorPath u v t =
        ((2 - 3 * t : ℝ) : ℂ) • copy 0 u + ((3 * t - 1 : ℝ) : ℂ) • copy 1 v := by
      rw [vectorPath, max_eq_left (by linarith), abs_of_nonneg (by linarith),
        max_eq_right (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), Complex.ofReal_zero, zero_smul, zero_smul, zero_add, add_zero]
      congr 3 <;> ring
    refine e ▸ copy_add_ne_zero (fun h ↦ ?_) hu hv
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h
    have h₂ := Complex.ofReal_eq_zero.1 h₂
    have h₃ := Complex.ofReal_eq_zero.1 h₃
    linarith
  · have e : vectorPath u v t =
        ((1 - (3 - 3 * t) : ℝ) : ℂ) • v + ((3 - 3 * t : ℝ) : ℂ) • copy 1 v := by
      rw [vectorPath, max_eq_left (by linarith), abs_of_nonneg (by linarith),
        max_eq_left (by linarith), abs_of_nonneg (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith), Complex.ofReal_zero, zero_smul, zero_smul, zero_add, zero_add,
        add_comm]
      congr 3 <;> ring
    exact e ▸ fun h ↦ hv (eq_zero_of_tensor_single 1 _ h)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

namespace DiagramPoint

/-- The point of the diagram with matrices of determinant one and given second rows. -/
def lift (y : ClosedCoordinates w) : DiagramPoint w :=
  ((fun a ↦ (letterMatrix y.1 a 0 : GL (Fin 2) ℂ), y.2), fun a q ↦ ⟨_, level_ne_zero y.1 a q⟩)

/-- The lift commutes with the torus. -/
theorem lift_smul (t : torus w) (y : ClosedCoordinates w) :
    lift (t • y) = Subgroup.inclusion torus_le_edgeGroup t • lift y := by
  refine Prod.ext (Prod.ext (funext fun a ↦ ?_) rfl) (funext fun a ↦ funext fun q ↦
    Subtype.ext (level_smul t y.1 a q))
  have h := letterMatrix_smul t y.1 a 0
  rwa [mul_zero] at h

/-- The lift is continuous. -/
theorem continuous_lift : Continuous (lift : ClosedCoordinates w → DiagramPoint w) := by
  have h : Continuous fun y : ClosedCoordinates w ↦ y.1 := continuous_fst
  have h' (a : Fin w.length) := (continuous_letterMatrix a).comp
    (h.prodMk (continuous_const (y := (0 : ℂ))))
  exact .prodMk (.prodMk (continuous_pi fun a ↦
    Matrix.SpecialLinearGroup.continuous_toGL.comp (h' a)) continuous_snd)
    (continuous_pi fun a ↦ continuous_pi fun q ↦ .subtype_mk ((continuous_level a q).comp h) _)

/-- The lifted point has the given coordinates in the closed braid. -/
theorem lower_lift (y : ClosedCoordinates w) : lower (lift y) = y :=
  Prod.ext (Prod.ext rfl (funext fun q ↦ Subtype.ext (level_last y.1 q))) rfl

/-- A point whose matrices have determinant one is its own normal form. -/
theorem normalise_of_det {x : DiagramPoint w} (h : det x = 1) : normalise x = x := by
  rw [normalise, h, map_one, inv_one, one_smul]

/-- The matrices of a lifted point have determinant one. -/
theorem det_lift (y : ClosedCoordinates w) : det (lift y) = 1 :=
  funext fun a ↦ Units.ext (letterMatrix y.1 a 0).2

/-- The contraction onto the points that are determined by their second rows. It moves the first
rows along segments, and the vectors between the letters along paths that avoid the origin. -/
def slide (x : DiagramPoint w) (t : I) : DiagramPoint w :=
  ((fun a ↦ (letterMatrix (lower x).1 a (((1 - t : ℝ) : ℂ) *
      coefficient (lower x).1 a (x.1.1 a)) : GL (Fin 2) ℂ), x.1.2), fun a q ↦
    if a = Fin.last _ then x.2 a q else
      ⟨_, vectorPath_ne_zero (x.2 a q).2 (level_ne_zero (lower x).1 a q) t⟩)

/-- The contraction keeps the last vectors. -/
theorem slide_last (x : DiagramPoint w) (t : I) (q : Fin n) :
    (slide x t).2 (Fin.last _) q = x.2 (Fin.last _) q := if_pos rfl

/-- The contraction moves each vector before the last along the path to the determined vector. -/
theorem slide_of_ne (x : DiagramPoint w) (t : I) {a : Fin (w.length + 1)} (h : a ≠ Fin.last _)
    (q : Fin n) : ((slide x t).2 a q).1 = vectorPath (x.2 a q).1 (level (lower x).1 a q) t :=
  congrArg Subtype.val (if_neg h)

/-- The contraction commutes with the torus. -/
theorem slide_smul (s : torus w) (x : DiagramPoint w) (t : I) :
    slide (Subgroup.inclusion torus_le_edgeGroup s • x) t =
      Subgroup.inclusion torus_le_edgeGroup s • slide x t := by
  refine Prod.ext (Prod.ext (funext fun a ↦ ?_) rfl) (funext fun a ↦ funext fun q ↦
    Subtype.ext ?_)
  · change (letterMatrix (lower (_ • x)).1 a (_ * coefficient (lower (_ • x)).1 a
      (block _ (s.1 a.castSucc) * x.1.1 a * (block _ (s.1 a.succ))⁻¹)) : GL (Fin 2) ℂ) = _
    rw [lower_smul]
    change (letterMatrix (s • (lower x).1) a (_ * coefficient (s • (lower x).1) a _) :
      GL (Fin 2) ℂ) = _
    rw [coefficient_smul, mul_left_comm, letterMatrix_smul]
    rfl
  · change _ = (s.1 a q : ℂ) • ((slide x t).2 a q).1
    obtain rfl | h := eq_or_ne a (Fin.last _)
    · rw [slide_last, slide_last]
      rfl
    · rw [slide_of_ne _ _ h, slide_of_ne _ _ h, lower_smul]
      exact (congrArg (vectorPath _ · _) (level_smul s _ a q)).trans (vectorPath_smul ..)

/-- At time zero a point whose matrices have determinant one has not moved. -/
theorem slide_zero {x : DiagramPoint w} (h : det x = 1) : slide x 0 = x := by
  refine Prod.ext (Prod.ext (funext fun a ↦ ?_) rfl) (funext fun a ↦ funext fun q ↦
    Subtype.ext ?_)
  · refine Eq.trans (congrArg (fun u ↦ (letterMatrix _ a u : GL (Fin 2) ℂ)) ?_)
      (letterMatrix_coefficient (congrFun h a) rfl rfl)
    simp
  · obtain rfl | h := eq_or_ne a (Fin.last _)
    · rw [slide_last]
    · exact (slide_of_ne _ _ h _).trans (vectorPath_zero _ _)

/-- At time one the contraction reaches the lift of the coordinates in the closed braid. -/
theorem slide_one (x : DiagramPoint w) : slide x 1 = lift (lower x) := by
  refine Prod.ext (Prod.ext (funext fun a ↦ ?_) rfl) (funext fun a ↦ funext fun q ↦
    Subtype.ext ?_)
  · refine congrArg (fun u ↦ (letterMatrix _ a u : GL (Fin 2) ℂ)) ?_
    simp
  · obtain rfl | h := eq_or_ne a (Fin.last _)
    · rw [slide_last]
      exact (level_last (lower x).1 q).symm
    · exact (slide_of_ne _ _ h _).trans (vectorPath_one _ _)

/-- During the contraction the matrices have determinant one. -/
theorem det_slide (x : DiagramPoint w) (t : I) : det (slide x t) = 1 :=
  funext fun _ ↦ Units.ext (letterMatrix _ _ _).2

/-- The contraction does not change the coordinates in the closed braid. -/
theorem lower_slide (x : DiagramPoint w) (t : I) : lower (slide x t) = lower x :=
  Prod.ext (Prod.ext rfl (funext (slide_last x t))) rfl

/-- The contraction is continuous in the point and the time. -/
theorem continuous_slide : Continuous fun p : DiagramPoint w × I ↦ slide p.1 p.2 := by
  have h : Continuous fun p : DiagramPoint w × I ↦ (lower p.1).1 :=
    continuous_fst.comp (continuous_lower.comp continuous_fst)
  have ht : Continuous fun p : DiagramPoint w × I ↦ (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hc (a : Fin w.length) : Continuous fun p : DiagramPoint w × I ↦
      ((1 - p.2 : ℝ) : ℂ) * coefficient (lower p.1).1 a (p.1.1.1 a) := by
    have hf := (continuous_firstRow a).comp h
    have hx (i j : Fin 2) : Continuous fun p : DiagramPoint w × I ↦ p.1.1.1 a i j :=
      (DiagramPoint.continuous_entry a i j).comp continuous_fst
    exact (Complex.continuous_ofReal.comp (continuous_const.sub ht)).mul
      (((hx 0 1).mul hf.fst).sub ((hx 0 0).mul hf.snd))
  have hm (a : Fin w.length) := Matrix.SpecialLinearGroup.continuous_toGL.comp
    ((continuous_letterMatrix a).comp (h.prodMk (hc a)))
  refine .prodMk (.prodMk (continuous_pi hm) (continuous_snd.comp
    (continuous_fst.comp continuous_fst))) (continuous_pi fun a ↦ continuous_pi fun q ↦ ?_)
  have hx : Continuous fun p : DiagramPoint w × I ↦ p.1.2 a q :=
    (continuous_apply q).comp ((continuous_apply a).comp (continuous_snd.comp continuous_fst))
  by_cases ha : a = Fin.last _
  · exact (continuous_congr fun p ↦ if_pos ha).2 hx
  · exact (continuous_congr fun p ↦ if_neg ha).2 (.subtype_mk (continuous_vectorPath
      (continuous_subtype_val.comp hx) ((continuous_level a q).comp h) ht) _)

end DiagramPoint

namespace DiagramSpace

/-- The point with given coordinates. -/
def mk : C(DiagramPoint w, DiagramSpace w) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The space of the diagram is an open quotient of the space of its coordinates. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk : DiagramPoint w → DiagramSpace w) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- Coordinates in one orbit of the edge group give the same point. -/
theorem mk_smul (t : edgeGroup w) (x : DiagramPoint w) : mk (t • x) = mk x :=
  Quotient.sound ⟨t, rfl⟩

/-- In coordinates of determinant one, the map to the closed braid keeps second rows and last
vectors. -/
theorem toClosedBraid_mk {x : DiagramPoint w} (h : DiagramPoint.det x = 1) :
    toClosedBraid (mk x) = ClosedBraid.mk (DiagramPoint.lower x) :=
  congrArg (fun x ↦ ClosedBraid.mk (DiagramPoint.lower x)) (DiagramPoint.normalise_of_det h)

/-- The section of the map to the space of the closed braid. -/
def lift : C(ClosedBraid w, DiagramSpace w) where
  toFun := Quotient.lift (fun y ↦ mk (DiagramPoint.lift y)) (by
    rintro _ y ⟨t, rfl⟩
    exact (congrArg mk (DiagramPoint.lift_smul t y)).trans (mk_smul _ _))
  continuous_toFun := (mk.continuous.comp DiagramPoint.continuous_lift).quotient_lift _

/-- The lift is a section of the map to the space of the closed braid. -/
theorem toClosedBraid_lift (y : ClosedBraid w) : toClosedBraid (lift y) = y := by
  obtain ⟨y, rfl⟩ := ClosedBraid.isOpenQuotientMap_mk.surjective y
  exact (toClosedBraid_mk (DiagramPoint.det_lift y)).trans
    (congrArg ClosedBraid.mk (DiagramPoint.lower_lift y))

/-- The contraction onto the section. -/
def slide : C(DiagramSpace w × I, DiagramSpace w) where
  toFun p := Quotient.lift (fun x ↦ mk (DiagramPoint.slide (DiagramPoint.normalise x) p.2)) (by
    rintro _ x ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := DiagramPoint.normalise_smul t x
    refine (congrArg (fun x ↦ mk (DiagramPoint.slide x p.2)) hs).trans ?_
    rw [DiagramPoint.slide_smul, mk_smul]) p.1
  continuous_toFun := by
    have h := DiagramPoint.continuous_slide.comp
      ((DiagramPoint.continuous_normalise (w := w)).prodMap (continuous_id (X := I)))
    exact (isOpenQuotientMap_mk.prodMap .id).isQuotientMap.continuous_iff.2 (mk.continuous.comp h)

/-- The contraction begins at the identity. -/
theorem slide_zero (y : DiagramSpace w) : slide (y, 0) = y := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective y
  exact (congrArg mk (DiagramPoint.slide_zero (DiagramPoint.det_normalise x))).trans (mk_smul _ _)

/-- The contraction ends on the section. -/
theorem slide_one (y : DiagramSpace w) : slide (y, 1) = lift (toClosedBraid y) := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective y
  exact congrArg mk (DiagramPoint.slide_one _)

/-- The contraction moves points within the fibres over the space of the closed braid. -/
theorem toClosedBraid_slide (p : DiagramSpace w × I) :
    toClosedBraid (slide p) = toClosedBraid p.1 := by
  obtain ⟨y, t⟩ := p
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective y
  exact (toClosedBraid_mk (DiagramPoint.det_slide _ t)).trans
    (congrArg ClosedBraid.mk (DiagramPoint.lower_slide _ t))

/-- The direct image of an inverse image along the map to the space of the closed braid is the given
complex of sheaves. -/
theorem isIso_unit_toClosedBraid [T2Space (DiagramSpace w)] (R : Type) [Ring R]
    [∀ X : TopCat.{0}, HasDerivedCategory.{v} (TopCat.Sheaf (ModuleCat.{0} R) X)] :
    IsIso (directImageAdjunction R (TopCat.ofHom (toClosedBraid (w := w)))).unit :=
  isIso_unit_of_fibreHomotopy (X := TopCat.of (DiagramSpace w)) (s := TopCat.ofHom lift)
    (TopCat.hom_ext (ContinuousMap.ext toClosedBraid_lift)) (TopCat.ofHom slide)
    (TopCat.hom_ext (ContinuousMap.ext slide_zero)) (TopCat.hom_ext (ContinuousMap.ext slide_one))
    (TopCat.hom_ext (ContinuousMap.ext toClosedBraid_slide))

end DiagramSpace

end FurtherNotions.WebsterWilliamson
