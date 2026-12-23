/-
The collar of the truncation surface of an ideal triangulation.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Triangle
import Canon.Lemmas.SpineCalculus.TruncatedSpace
import Canon.Lemmas.TuraevViro.ComplexStateSum

/-!
# The collar of the truncation surface

In an ideal triangulation a point with a barycentric coordinate above `1 / 2` has exactly one such
coordinate, and glued points have the same coordinates.  Lowering the coordinate `2 / 3` of a
truncation triangle to `2 / 3 - s` and scaling the other three is therefore an open embedding of
the truncation surface times `[0, 1 / 6)` onto these points.

## Main definitions

* `SpineCalculus.Peripheral.level`: the largest barycentric coordinate of a point.
* `SpineCalculus.Peripheral.collar`: the collar.
* `SpineCalculus.Peripheral.retract`: the projection of the collar to the surface.

## Main results

* `SpineCalculus.Peripheral.isOpenEmbedding_collar`, `SpineCalculus.Peripheral.range_collar`.
* `SpineCalculus.Peripheral.collar_zero`, `SpineCalculus.Peripheral.collar_mem_surface_iff`.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open Finset Equiv Set Topology

namespace SpineCalculus.Peripheral

/-- The largest coordinate. -/
def maxCoord (x : Fin 4 → ℝ) : ℝ :=
  univ.sup' univ_nonempty x

/-- A coordinate is at most the largest. -/
theorem le_maxCoord (x : Fin 4 → ℝ) (a : Fin 4) : x a ≤ maxCoord x :=
  le_sup' x (Finset.mem_univ a)

/-- The largest coordinate is a coordinate. -/
theorem exists_maxCoord_eq (x : Fin 4 → ℝ) : ∃ a, maxCoord x = x a :=
  let ⟨a, _, h⟩ := exists_mem_eq_sup' univ_nonempty x
  ⟨a, h⟩

/-- The largest coordinate does not see the order of the coordinates. -/
theorem maxCoord_comp (x : Fin 4 → ℝ) (g : Perm (Fin 4)) : maxCoord (x ∘ g) = maxCoord x := by
  refine le_antisymm (sup'_le _ _ fun a _ => le_maxCoord x (g a)) (sup'_le _ _ fun a _ => ?_)
  simpa using le_maxCoord (x ∘ g) (g.symm a)

/-- Two coordinates of a point of the simplex do not both exceed `1 / 2`. -/
theorem eq_of_half_lt {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {a b : Fin 4}
    (ha : 1 / 2 < x a) (hb : 1 / 2 ≤ x b) : b = a := by
  by_contra h
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, a})
    fun i _ _ => hx.1 i
  rw [Finset.sum_pair h, hx.2] at this
  linarith

/-- A coordinate of at least `1 / 2` is the largest. -/
theorem maxCoord_eq_of_half_le {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4}
    (ha : 1 / 2 ≤ x a) : maxCoord x = x a := by
  refine le_antisymm (sup'_le _ _ fun b _ => ?_) (le_maxCoord x a)
  rcases eq_or_ne b a with rfl | h
  · exact le_rfl
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, a})
    fun i _ _ => hx.1 i
  rw [Finset.sum_pair h, hx.2] at this
  linarith

/-- The coordinate at `a` lowered to `2 / 3 - s`, the others scaled. -/
def collarVec (a : Fin 4) (s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun b => if b = a then 2 / 3 - s else (1 + 3 * s) * x b

/-- The point of the truncation triangle at `a` below a point. -/
def retractVec (a : Fin 4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun b => if b = a then 2 / 3 else x b / (3 * (1 - x a))

/-- Renumbering commutes with lowering. -/
theorem collarVec_comp_symm (a : Fin 4) (s : ℝ) (x : Fin 4 → ℝ) (g : Perm (Fin 4)) :
    collarVec (g a) s (x ∘ g.symm) = collarVec a s x ∘ g.symm := by
  funext b
  simp [collarVec, Equiv.symm_apply_eq]

/-- Renumbering commutes with the projection to the triangle. -/
theorem retractVec_comp_symm (a : Fin 4) (x : Fin 4 → ℝ) (g : Perm (Fin 4)) :
    retractVec (g a) (x ∘ g.symm) = retractVec a x ∘ g.symm := by
  funext b
  simp [retractVec, Equiv.symm_apply_eq]

/-- The coordinates away from the apex sum to the rest. -/
theorem sum_ite_apex (a : Fin 4) (c : ℝ) (y : Fin 4 → ℝ) :
    ∑ b, (if b = a then c else y b) = c + ((∑ b, y b) - y a) := by
  rw [← add_sum_erase _ _ (Finset.mem_univ a), ← add_sum_erase _ y (Finset.mem_univ a), if_pos rfl,
    Finset.sum_congr rfl fun b hb => if_neg (Finset.ne_of_mem_erase hb)]
  ring

/-- Lowered points of a triangle lie in the truncated tetrahedron. -/
theorem collarVec_mem {a : Fin 4} {s : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ trianglePoints a)
    (hs : s ∈ Icc (0 : ℝ) (1 / 6)) (J : Fin 4 → Prop) :
    collarVec a s x ∈ TuraevViro.truncatedTetrahedron J := by
  obtain ⟨h0, h1⟩ := hs
  refine ⟨⟨fun b => ?_, ?_⟩, fun b _ => ?_⟩
  · simp only [collarVec]
    split_ifs
    · linarith
    · exact mul_nonneg (by linarith) (hx.1.1 b)
  · rw [show (∑ b, collarVec a s x b) = _ from sum_ite_apex a _ fun b => (1 + 3 * s) * x b,
      ← Finset.mul_sum, hx.1.2, hx.2]
    ring
  · simp only [collarVec]
    split_ifs with h
    · linarith
    · nlinarith [le_third_of_mem_trianglePoints hx h, hx.1.1 b]

/-- The projection lands in the triangle. -/
theorem retractVec_mem {a : Fin 4} {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (ha : x a < 1) : retractVec a x ∈ trianglePoints a := by
  refine ⟨⟨fun b => ?_, ?_⟩, by simp [retractVec]⟩
  · simp only [retractVec]
    split_ifs
    · norm_num
    · exact div_nonneg (hx.1 b) (by linarith)
  · rw [show (∑ b, retractVec a x b) = _ from sum_ite_apex a _ fun b => x b / (3 * (1 - x a)),
      ← Finset.sum_div, hx.2, ← sub_div]
    have h : (1 : ℝ) - x a ≠ 0 := by linarith
    field_simp
    ring

/-- The projection undoes lowering. -/
theorem retractVec_collarVec {a : Fin 4} {s : ℝ} {x : Fin 4 → ℝ} (hx : x a = 2 / 3)
    (hs : 0 ≤ s) : retractVec a (collarVec a s x) = x := by
  funext b
  by_cases h : b = a
  · subst h
    simp [retractVec, hx]
  · simp only [retractVec, collarVec, if_neg h, if_pos]
    rw [show 3 * (1 - (2 / 3 - s)) = 1 + 3 * s by ring,
      mul_div_cancel_left₀ _ (by linarith : 1 + 3 * s ≠ 0)]

/-- Lowering undoes the projection. -/
theorem collarVec_retractVec {a : Fin 4} {x : Fin 4 → ℝ} (ha : x a < 1) :
    collarVec a (2 / 3 - x a) (retractVec a x) = x := by
  funext b
  by_cases h : b = a
  · subst h
    simp [collarVec]
  · simp only [collarVec, retractVec, if_neg h]
    rw [show 1 + 3 * (2 / 3 - x a) = 3 * (1 - x a) by ring, mul_div_assoc',
      mul_div_cancel_left₀ _ (by linarith : 3 * (1 - x a) ≠ 0)]

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The map of one truncated tetrahedron into the space. -/
def tetMap (t : T.Tet) : C(TuraevViro.truncatedTetrahedron (T.ideal t), M) where
  toFun x := T.homeo (Quot.mk _ ⟨t, x⟩)
  continuous_toFun := T.homeo.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)

/-- The truncated tetrahedra cover the space. -/
theorem exists_tetMap_eq (y : M) : ∃ t x, tetMap T t x = y := by
  obtain ⟨⟨t, x⟩, h⟩ := Quot.exists_rep (T.homeo.symm y)
  exact ⟨t, x, (congrArg T.homeo h).trans (T.homeo.apply_symm_apply y)⟩

/-- Glued points have one image. -/
theorem tetMap_glue (f : T.Face) (x : TuraevViro.truncatedTetrahedron
    (T.ideal (T.side (f, false)).1))
    (y : TuraevViro.truncatedTetrahedron (T.ideal (T.side (f, true)).1))
    (h0 : x.1 (T.side (f, false)).2 = 0) (hy : y.1 = x.1 ∘ (T.perm f).symm) :
    tetMap T _ x = tetMap T _ y :=
  congrArg T.homeo (Quot.sound ⟨f, rfl, h0, rfl, hy⟩)

/-- A function of the truncated tetrahedra that agrees at glued points is constant on the
preimages of a point. -/
theorem eq_of_tetMap_eq {Z : Type*} (F : ∀ t, TuraevViro.truncatedTetrahedron (T.ideal t) → Z)
    (hF : ∀ f x y, x.1 (T.side (f, false)).2 = 0 → y.1 = x.1 ∘ (T.perm f).symm →
      F (T.side (f, false)).1 x = F (T.side (f, true)).1 y)
    {t t' : T.Tet} {x : TuraevViro.truncatedTetrahedron (T.ideal t)}
    {y : TuraevViro.truncatedTetrahedron (T.ideal t')} (h : tetMap T t x = tetMap T t' y) :
    F t x = F t' y := by
  refine congrArg (Quot.lift (fun p => F p.1 p.2) ?_) (T.homeo.injective h)
  rintro ⟨t, x⟩ ⟨t', y⟩ ⟨f, ht, h0, ht', hy⟩
  dsimp only at ht h0 ht' hy ⊢
  subst ht ht'
  exact hF f x y h0 hy

/-- The **level** of a point: its largest barycentric coordinate. -/
def level (y : M) : ℝ :=
  Quot.lift (fun p => maxCoord p.2.1) (fun p q ⟨f, _, _, _, hy⟩ => by
    rw [hy]
    exact (maxCoord_comp _ _).symm) (T.homeo.symm y)

/-- The level on a tetrahedron. -/
@[simp]
theorem level_tetMap (t : T.Tet) (x : TuraevViro.truncatedTetrahedron (T.ideal t)) :
    level T (tetMap T t x) = maxCoord x.1 :=
  congrArg (Quot.lift (fun p : Σ t, TuraevViro.truncatedTetrahedron (T.ideal t) => maxCoord
      p.2.1) _)
    (T.homeo.symm_apply_apply _)

/-- The level is continuous. -/
theorem continuous_level : Continuous (level T) := by
  refine Continuous.comp (continuous_quot_lift _ ?_) T.homeo.symm.continuous
  exact continuous_sigma fun t => Continuous.finset_sup'_apply univ_nonempty fun a _ =>
    (continuous_apply a).comp continuous_subtype_val

variable {T} (hI : ∀ t a, T.ideal t a)

include hI in
/-- The level is at most `2 / 3`. -/
theorem level_le (y : M) : level T y ≤ 2 / 3 := by
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq T y
  rw [level_tetMap]
  exact sup'_le _ _ fun a _ => x.2.2 a (hI t a)

include hI in
/-- The surface is the top level. -/
theorem mem_truncationSurface_iff {y : M} : y ∈ T.truncationSurface ↔ level T y = 2 / 3 := by
  constructor
  · rintro ⟨t, a, x, -, ha, rfl⟩
    rw [show T.homeo (Quot.mk _ ⟨t, x⟩) = tetMap T t x from rfl, level_tetMap,
      maxCoord_eq_of_half_le x.2.1 (by rw [ha]; norm_num), ha]
  · intro h
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq T y
    rw [level_tetMap] at h
    obtain ⟨a, ha⟩ := exists_maxCoord_eq x.1
    exact ⟨t, a, x, hI t a, ha.symm.trans h, rfl⟩

/-- The lowered points over the disjoint union of the triangles. -/
def collarOn (q : SurfacePoint T × Icc (0 : ℝ) (1 / 6)) : M :=
  tetMap T q.1.1.1 ⟨collarVec q.1.1.2 q.2 q.1.2.1, collarVec_mem q.1.2.2 q.2.2 _⟩

/-- The lowered points depend continuously on the triangle point and the height. -/
theorem continuous_collarOn : Continuous (collarOn (T := T)) := by
  have h : Continuous fun q : Σ z : T.Tet × Fin 4, trianglePoints z.2 × Icc (0 : ℝ) (1 / 6) =>
      tetMap T q.1.1 ⟨collarVec q.1.2 q.2.2 q.2.1.1, collarVec_mem q.2.1.2 q.2.2.2 _⟩ := by
    refine continuous_sigma fun z => (map_continuous (tetMap T z.1)).comp
      (Continuous.subtype_mk (f := fun q : trianglePoints z.2 × Icc (0 : ℝ) (1 / 6) =>
        collarVec z.2 q.2 q.1.1) (continuous_pi fun b => ?_)
        (fun q => collarVec_mem q.1.2 q.2.2 (T.ideal z.1)))
    simp only [collarVec]
    have hs : Continuous fun q : trianglePoints z.2 × Icc (0 : ℝ) (1 / 6) => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    split_ifs
    · exact continuous_const.sub hs
    · exact (continuous_const.add (continuous_const.mul hs)).mul
        ((continuous_apply b).comp (continuous_subtype_val.comp continuous_fst))
  exact (h.comp Homeomorph.sigmaProdDistrib.continuous).congr fun q => rfl

/-- The triangles onto the surface, times the heights. -/
def surfaceMapProd (q : SurfacePoint T × Icc (0 : ℝ) (1 / 6)) :
    T.truncationSurface × Icc (0 : ℝ) (1 / 6) :=
  (⟨surfaceMap T q.1, surfaceMap_mem q.1 (hI _ _)⟩, q.2)

/-- The triangles cover the surface at every height. -/
theorem surjective_surfaceMapProd : Function.Surjective (surfaceMapProd hI) := by
  rintro ⟨⟨y, hy⟩, s⟩
  rw [← range_surfaceMap hI] at hy
  obtain ⟨p, rfl⟩ := hy
  exact ⟨(p, s), rfl⟩

/-- Lowered points over one point of the surface agree. -/
theorem collarOn_eq_of_surfaceMap_eq {p q : SurfacePoint T}
    (h : surfaceMap T p = surfaceMap T q) (s : Icc (0 : ℝ) (1 / 6)) :
    collarOn (p, s) = collarOn (q, s) := by
  refine eq_of_surfaceMap_eq (fun p => collarOn (p, s)) (fun f a x y ha h0 hy => ?_) h
  refine tetMap_glue T f _ _ ?_ ?_
  · simp [collarVec, Ne.symm ha, h0]
  · change collarVec (T.perm f a) s y.1 = _
    rw [hy, collarVec_comp_symm]

/-- The lowering, on the surface times the closed interval of heights. -/
def collarClosed (q : T.truncationSurface × Icc (0 : ℝ) (1 / 6)) : M :=
  collarOn (Function.surjInv (surjective_surfaceMapProd hI) q)

/-- The lowering on a triangle. -/
theorem collarClosed_surfaceMapProd (q : SurfacePoint T × Icc (0 : ℝ) (1 / 6)) :
    collarClosed hI (surfaceMapProd hI q) = collarOn q := by
  obtain ⟨p, s⟩ := q
  rw [collarClosed]
  have h := Function.surjInv_eq (surjective_surfaceMapProd hI) (surfaceMapProd hI (p, s))
  generalize Function.surjInv (surjective_surfaceMapProd hI) (surfaceMapProd hI (p, s)) = q at h ⊢
  obtain ⟨q, s'⟩ := q
  obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
  exact collarOn_eq_of_surfaceMap_eq (congrArg Subtype.val h₁) _

/-- The lowering is continuous. -/
theorem continuous_collarClosed : Continuous (collarClosed hI) := by
  have := t2Space T
  have hc : Continuous (surfaceMapProd hI) :=
    (((surfaceMap T).continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  rw [(hc.isClosedMap.isQuotientMap hc (surjective_surfaceMapProd hI)).continuous_iff]
  exact continuous_collarOn.congr fun q => (collarClosed_surfaceMapProd hI q).symm

/-- **The collar** of the truncation surface. -/
def collar : C(T.truncationSurface × Ico (0 : ℝ) (1 / 6), M) where
  toFun q := collarClosed hI (q.1, ⟨q.2.1, q.2.2.1, q.2.2.2.le⟩)
  continuous_toFun := (continuous_collarClosed hI).comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

/-- The collar on a triangle. -/
theorem collar_apply (p : SurfacePoint T) (s : Ico (0 : ℝ) (1 / 6)) :
    collar hI (⟨surfaceMap T p, surfaceMap_mem p (hI _ _)⟩, s) =
      tetMap T p.1.1 ⟨collarVec p.1.2 s p.2.1, collarVec_mem p.2.2 ⟨s.2.1, s.2.2.le⟩ _⟩ :=
  collarClosed_surfaceMapProd hI (p, ⟨s, s.2.1, s.2.2.le⟩)

/-- A point of the surface as an image of a triangle point. -/
theorem exists_surfaceMap_eq (y : T.truncationSurface) :
    ∃ p, y = ⟨surfaceMap T p, surfaceMap_mem p (hI _ _)⟩ := by
  obtain ⟨p, hp⟩ := (range_surfaceMap hI).symm.subset y.2
  exact ⟨p, Subtype.ext hp.symm⟩

/-- The collar begins at the surface. -/
theorem collar_zero (y : T.truncationSurface) : collar hI (y, ⟨0, by norm_num⟩) = y := by
  obtain ⟨p, rfl⟩ := exists_surfaceMap_eq hI y
  rw [collar_apply]
  change tetMap T _ _ = surfaceMap T p
  rw [surfaceMap_apply]
  refine congrArg (tetMap T p.1.1) (Subtype.ext (funext fun b => ?_))
  by_cases h : b = p.1.2
  · simp [collarVec, h, p.2.2.2]
  · simp [collarVec, h]

/-- The level of a point of the collar. -/
theorem level_collar (q : T.truncationSurface × Ico (0 : ℝ) (1 / 6)) :
    level T (collar hI q) = 2 / 3 - q.2 := by
  obtain ⟨y, s⟩ := q
  obtain ⟨p, rfl⟩ := exists_surfaceMap_eq hI y
  have h1 := s.2.2
  rw [collar_apply, level_tetMap, maxCoord_eq_of_half_le
    (collarVec_mem p.2.2 ⟨s.2.1, h1.le⟩ (T.ideal p.1.1)).1 (a := p.1.2)]
  · simp [collarVec]
  · simp [collarVec]
    linarith

/-- Only the bottom of the collar is on the surface. -/
theorem collar_mem_surface_iff {q : T.truncationSurface × Ico (0 : ℝ) (1 / 6)} :
    collar hI q ∈ T.truncationSurface ↔ (q.2 : ℝ) = 0 := by
  rw [mem_truncationSurface_iff hI, level_collar]
  constructor <;> intro h <;> linarith

include hI in
/-- A point of level above `1 / 2` has a coordinate above `1 / 2`, and the projection to its
triangle is defined. -/
theorem retractVec_mem_of_lt {t : T.Tet} (x : TuraevViro.truncatedTetrahedron (T.ideal t))
    (a : Fin 4) :
    retractVec a x.1 ∈ trianglePoints a :=
  retractVec_mem x.2.1 (by linarith [x.2.2 a (hI t a)])

open Classical in
/-- The projection to the surface, on one tetrahedron, and the identity away from the collar. -/
def retractOn (t : T.Tet) (x : TuraevViro.truncatedTetrahedron (T.ideal t)) : M :=
  if h : ∃ a, 1 / 2 < x.1 a then
    surfaceMap T ⟨(t, h.choose), retractVec h.choose x.1, retractVec_mem_of_lt hI x _⟩
  else tetMap T t x

/-- The projection at a coordinate above `1 / 2`. -/
theorem retractOn_eq {t : T.Tet} {x : TuraevViro.truncatedTetrahedron (T.ideal t)} {a : Fin 4}
    (ha : 1 / 2 < x.1 a) :
    retractOn hI t x = surfaceMap T ⟨(t, a), retractVec a x.1, retractVec_mem_of_lt hI x _⟩ := by
  have h : ∃ b, 1 / 2 < x.1 b := ⟨a, ha⟩
  have key : ∀ b, b = a → surfaceMap T ⟨(t, b), retractVec b x.1, retractVec_mem_of_lt hI x b⟩ =
      surfaceMap T ⟨(t, a), retractVec a x.1, retractVec_mem_of_lt hI x a⟩ := by
    rintro b rfl
    rfl
  rw [retractOn, dif_pos h]
  exact key _ (eq_of_half_lt x.2.1 ha h.choose_spec.le)

/-- The **projection of the collar** to the surface. -/
def retract (y : M) : M :=
  retractOn hI (exists_tetMap_eq T y).choose (exists_tetMap_eq T y).choose_spec.choose

/-- The projection on a tetrahedron. -/
theorem retract_tetMap (t : T.Tet) (x : TuraevViro.truncatedTetrahedron (T.ideal t)) :
    retract hI (tetMap T t x) = retractOn hI t x := by
  refine eq_of_tetMap_eq T (retractOn hI) (fun f x y h0 hy => ?_)
    (exists_tetMap_eq T (tetMap T t x)).choose_spec.choose_spec
  by_cases h : ∃ a, 1 / 2 < x.1 a
  · obtain ⟨a, ha⟩ := h
    have hy' : 1 / 2 < y.1 (T.perm f a) := by rw [hy]; simpa using ha
    have hne : a ≠ (T.side (f, false)).2 := fun e => by
      rw [e, h0] at ha
      norm_num at ha
    rw [retractOn_eq hI ha, retractOn_eq hI hy']
    refine surfaceMap_glue f a _ _ ?_ ?_
    · simp [retractVec, Ne.symm hne, h0]
    · change retractVec (T.perm f a) y.1 = _
      rw [hy, retractVec_comp_symm]
  · have h' : ¬ ∃ a, 1 / 2 < y.1 a := fun ⟨a, ha⟩ =>
      h ⟨(T.perm f).symm a, by rw [hy] at ha; exact ha⟩
    rw [retractOn, retractOn, dif_neg h, dif_neg h']
    exact tetMap_glue T f x y h0 hy

/-- The projection undoes the collar. -/
theorem retract_collar (q : T.truncationSurface × Ico (0 : ℝ) (1 / 6)) :
    retract hI (collar hI q) = q.1 := by
  obtain ⟨y, s⟩ := q
  obtain ⟨p, rfl⟩ := exists_surfaceMap_eq hI y
  have h1 := s.2.2
  rw [collar_apply, retract_tetMap, retractOn_eq hI (a := p.1.2)
    (by simp [collarVec]; linarith)]
  exact congrArg (surfaceMap T) (congrArg (Sigma.mk p.1)
    (Subtype.ext (retractVec_collarVec p.2.2.2 s.2.1)))

/-- **The collar is the set of levels above `1 / 2`.** -/
theorem range_collar : Set.range (collar hI) = {y | 1 / 2 < level T y} := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    change 1 / 2 < level T (collar hI q)
    rw [level_collar]
    linarith [q.2.2.2]
  · intro hy
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq T y
    obtain ⟨a, ha⟩ := exists_maxCoord_eq x.1
    have hlt : 1 / 2 < x.1 a := by rw [← ha, ← level_tetMap T]; exact hy
    have h2 := x.2.2 a (hI t a)
    refine ⟨(⟨surfaceMap T ⟨(t, a), retractVec a x.1, retractVec_mem_of_lt hI x a⟩,
      surfaceMap_mem _ (hI _ _)⟩, ⟨2 / 3 - x.1 a, by linarith, by linarith⟩), ?_⟩
    rw [collar_apply]
    exact congrArg (tetMap T t) (Subtype.ext (collarVec_retractVec (by linarith)))

/-- The levels above `1 / 2` form an open set. -/
theorem isOpen_range_collar : IsOpen (Set.range (collar hI)) := by
  rw [range_collar]
  exact isOpen_lt continuous_const (continuous_level T)

/-- The projection is continuous on the collar. -/
theorem continuousOn_retract : ContinuousOn (retract hI) (Set.range (collar hI)) := by
  rw [range_collar, continuousOn_open_iff (isOpen_lt continuous_const (continuous_level T))]
  intro O hO
  rw [← T.homeo.isQuotientMap.isOpen_preimage]
  refine (isQuotientMap_quot_mk (r := GlueStep T.side T.perm T.ideal)).isOpen_preimage.1 ?_
  rw [isOpen_sigma_iff]
  intro t
  change IsOpen {x | 1 / 2 < level T (tetMap T t x) ∧ retract hI (tetMap T t x) ∈ O}
  have heq : {x | 1 / 2 < level T (tetMap T t x) ∧ retract hI (tetMap T t x) ∈ O} =
      ⋃ a, {x : TuraevViro.truncatedTetrahedron (T.ideal t) | 1 / 2 < x.1 a} ∩
        (fun x => surfaceMap T ⟨(t, a), retractVec a x.1, retractVec_mem_of_lt hI x a⟩) ⁻¹' O := by
    ext x
    show 1 / 2 < level T (tetMap T t x) ∧ retract hI (tetMap T t x) ∈ O ↔ _
    rw [level_tetMap, retract_tetMap, Set.mem_iUnion]
    constructor
    · rintro ⟨h, hO'⟩
      obtain ⟨a, ha⟩ := exists_maxCoord_eq x.1
      rw [ha] at h
      exact ⟨a, h, by rwa [retractOn_eq hI h] at hO'⟩
    · rintro ⟨a, h, hO'⟩
      exact ⟨h.trans_le (le_maxCoord _ a), by rwa [retractOn_eq hI h]⟩
  rw [heq]
  refine isOpen_iUnion fun a => ?_
  have hc : Continuous fun x : TuraevViro.truncatedTetrahedron (T.ideal t) =>
      (⟨(t, a), retractVec a x.1, retractVec_mem_of_lt hI x a⟩ : SurfacePoint T) := by
    refine (continuous_sigmaMk (σ := fun z : T.Tet × Fin 4 => trianglePoints z.2)
      (i := (t, a))).comp (Continuous.subtype_mk (continuous_pi fun b => ?_) _)
    simp only [retractVec]
    split_ifs
    · exact continuous_const
    · exact Continuous.div ((continuous_apply b).comp continuous_subtype_val)
        (continuous_const.mul (continuous_const.sub
          ((continuous_apply a).comp continuous_subtype_val))) fun x => by
        linarith [x.2.2 a (hI t a)]
  exact (isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter
    (hO.preimage ((surfaceMap T).continuous.comp hc))

/-- The projection lands on the surface. -/
theorem retract_mem (y : Set.range (collar hI)) : retract hI y ∈ T.truncationSurface := by
  obtain ⟨_, q, rfl⟩ := y
  rw [retract_collar]
  exact q.1.2

/-- The height of a point of the collar. -/
theorem height_mem (y : Set.range (collar hI)) :
    2 / 3 - level T y ∈ Ico (0 : ℝ) (1 / 6) := by
  obtain ⟨q, hq⟩ := y.2
  rw [← hq, level_collar]
  simpa using q.2.2

/-- The collar, as a homeomorphism onto its range. -/
def collarHomeomorph : T.truncationSurface × Ico (0 : ℝ) (1 / 6) ≃ₜ Set.range (collar hI) where
  toFun q := ⟨collar hI q, q, rfl⟩
  invFun y := (⟨retract hI y, retract_mem hI y⟩, ⟨2 / 3 - level T y, height_mem hI y⟩)
  left_inv q := Prod.ext (Subtype.ext (retract_collar hI q))
    (Subtype.ext (by simp [level_collar]))
  right_inv := by
    rintro ⟨_, q, rfl⟩
    refine Subtype.ext (congrArg (collar hI) (Prod.ext (Subtype.ext (retract_collar hI q))
      (Subtype.ext ?_)))
    simp [level_collar]
  continuous_toFun := (map_continuous _).subtype_mk _
  continuous_invFun := (((continuousOn_retract hI).domRestrict).subtype_mk _).prodMk
    ((continuous_const.sub ((continuous_level T).comp continuous_subtype_val)).subtype_mk _)

/-- **The collar is an open embedding.** -/
theorem isOpenEmbedding_collar : IsOpenEmbedding (collar hI) :=
  (isOpen_range_collar hI).isOpenEmbedding_subtypeVal.comp
    (collarHomeomorph hI).isOpenEmbedding

end SpineCalculus.Peripheral

end
