/-
The ball cut into five tetrahedra, as a flat tetrahedron between two square pyramids.
-/
import Canon.Lemmas.ThreeDIndex.DoubledBall
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.SpineCalculus.Moves.CellMaps

/-!
# Five tetrahedra on the ball

The boundary of the 4-simplex, truncated at the vertex `0`, is a ball with five tetrahedra, named by
the vertices that they miss, any two glued along one face.  Its interior is hyperbolic space, to
which each tetrahedron, less its corners, lifts.  Ideal points given to the five make the
tetrahedron `0` flat, on the quadrilateral `0, 1, 2, ∞`, and the others solid, two in each of the
square pyramids with the apexes `i` and `-i`.

## Main definitions

* `FurtherTheory.PillowBall.triangulation`: the triangulation of the ball.
* `FurtherTheory.PillowBall.liftMap`: the lifts of its tetrahedra.
* `FurtherTheory.PillowBall.vertices`: the ideal points given to them.

## Main results

* `FurtherTheory.PillowBall.liftMap_eq`: the lifts agree on the faces.
* `FurtherTheory.PillowBall.isRegular_two`: two simplices on a common face are a regular
  triangulation of their five points.
-/

noncomputable section

open Set Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold OnePoint

namespace FurtherTheory.PillowBall

/-! ### Combinatorics -/

/-- The vertices of the tetrahedron that misses `t`, in a positive order. -/
def name : Fin 5 → Fin 4 → Fin 5 :=
  ![![1, 2, 3, 4], ![0, 2, 4, 3], ![0, 1, 3, 4], ![0, 1, 4, 2], ![0, 1, 2, 3]]

/-- The place of the vertex `u` in the tetrahedron `t`. -/
def place : Fin 5 → Fin 5 → Fin 4 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 1, 3, 2], ![0, 1, 0, 2, 3], ![0, 1, 3, 0, 2], ![0, 1, 2, 3, 0]]

/-- Two tetrahedra meet in the face without their two names. -/
abbrev Face : Type := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- No vertex of a tetrahedron carries its name. -/
theorem name_ne : ∀ (t : Fin 5) (a : Fin 4), name t a ≠ t := by decide +kernel

/-- `place` undoes `name`. -/
theorem place_name : ∀ (t : Fin 5) (a : Fin 4), place t (name t a) = a := by decide +kernel

/-- `name` undoes `place` on the other four vertices. -/
theorem name_place : ∀ t u : Fin 5, u ≠ t → name t (place t u) = u := by decide +kernel

/-- The vertices named `0` are the ideal ones. -/
theorem ideal_iff : ∀ (t : Fin 5) (a : Fin 4), name t a = 0 ↔ t ≠ 0 ∧ a = 0 := by decide +kernel

/-- The sides of the faces. -/
@[reducible] def sideEquiv : Face × Bool ≃ Fin 5 × Fin 4 where
  toFun x := if x.2 then (x.1.1.2, place x.1.1.2 x.1.1.1) else (x.1.1.1, place x.1.1.1 x.1.1.2)
  invFun y := if h : y.1 < name y.1 y.2 then (⟨(y.1, name y.1 y.2), h⟩, false)
    else (⟨(name y.1 y.2, y.1), lt_of_le_of_ne (not_lt.1 h) (name_ne y.1 y.2)⟩, true)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The vertex map from the tetrahedron `t` to `u`: the vertex `u` of the first goes to the
vertex `t` of the second, the others keep their names. -/
def glueMap (t u : Fin 5) (a : Fin 4) : Fin 4 :=
  place u (if name t a = u then t else name t a)

/-- The gluing of a face. -/
@[reducible] def faceMap (f : Face) : Equiv.Perm (Fin 4) where
  toFun := glueMap f.1.1 f.1.2
  invFun := glueMap f.1.2 f.1.1
  left_inv := by revert f; decide +kernel
  right_inv := by revert f; decide +kernel

/-- The ideal vertices: the places of the vertex `0`. -/
@[reducible] def idealAt (t : Fin 5) (a : Fin 4) : Prop :=
  t ≠ 0 ∧ a = 0

/-- A gluing maps apex to apex. -/
theorem perm_apex : ∀ f : Face, faceMap f (sideEquiv (f, false)).2 = (sideEquiv (f, true)).2 := by
  decide +kernel

/-- A gluing keeps ideal vertices on the face. -/
theorem ideal_perm : ∀ (f : Face) (b : Fin 4), b ≠ (sideEquiv (f, false)).2 →
    (idealAt (sideEquiv (f, true)).1 (faceMap f b) ↔ idealAt (sideEquiv (f, false)).1 b) := by
  decide +kernel

/-- The place that a gluing carries to the place of `u`. -/
theorem place_perm : ∀ (f : Face) (u : Fin 5), u ≠ f.1.2 →
    (faceMap f).symm (place f.1.2 u) = place f.1.1 (if u = f.1.1 then f.1.2 else u) := by
  decide +kernel

/-! ### The hemisphere -/

/-- The five weights of a point of a tetrahedron. -/
def weight (s : Σ t : Fin 5, TuraevViro.truncatedTetrahedron (idealAt t)) (u : Fin 5) : ℝ :=
  if u = s.1 then 0 else (s.2 : Fin 4 → ℝ) (place s.1 u)

/-- The weight at a named vertex is the coordinate at it. -/
theorem weight_name (t : Fin 5) (x : TuraevViro.truncatedTetrahedron (idealAt t)) (a : Fin 4) :
    weight ⟨t, x⟩ (name t a) = (x : Fin 4 → ℝ) a := by
  simp only [weight, if_neg (name_ne t a), place_name]

/-- The weights are non-negative. -/
theorem weight_nonneg (s : Σ t : Fin 5, TuraevViro.truncatedTetrahedron (idealAt t)) (u : Fin 5) :
    0 ≤ weight s u := by
  unfold weight
  split_ifs
  exacts [le_rfl, s.2.2.1.1 _]

/-- The weights add up to one. -/
theorem sum_weight (s : Σ t : Fin 5, TuraevViro.truncatedTetrahedron (idealAt t)) :
    ∑ u, weight s u = 1 := by
  obtain ⟨t, x⟩ := s
  have h := x.2.1.2
  simp only [Fin.sum_univ_four] at h
  fin_cases t <;> simp [weight, place, Fin.sum_univ_five] <;> linarith

/-- The weight at the vertex `0` is at most two thirds. -/
theorem weight_zero_le (s : Σ t : Fin 5, TuraevViro.truncatedTetrahedron (idealAt t)) :
    weight s 0 ≤ 2 / 3 := by
  obtain ⟨t, x⟩ := s
  by_cases ht : 0 = t
  · simp only [weight, if_pos ht]
    norm_num
  · simp only [weight, if_neg ht]
    exact x.2.2 _ ((ideal_iff t _).1 (name_place t 0 ht))

/-- A gluing keeps the weights. -/
theorem weight_eq_of_glueStep {p q : Σ t : Fin 5, TuraevViro.truncatedTetrahedron (idealAt t)}
    (h : GlueStep sideEquiv faceMap idealAt p q) : weight p = weight q := by
  obtain ⟨f, hp, h0, hq, he⟩ := h
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain rfl : t = f.1.1 := hp
  obtain rfl : t' = f.1.2 := hq
  funext u
  have h0' : (x : Fin 4 → ℝ) (place f.1.1 f.1.2) = 0 := h0
  have hy : ∀ b, (y : Fin 4 → ℝ) b = (x : Fin 4 → ℝ) ((faceMap f).symm b) := congrFun he
  simp only [weight]
  by_cases hu : u = f.1.2
  · rw [if_pos hu, if_neg (hu ▸ (ne_of_lt f.2).symm), hu, h0']
  · rw [if_neg hu, hy, place_perm f u hu]
    split_ifs with h
    exacts [h0'.symm, rfl]

/-- Points with equal weights are glued. -/
theorem glueStep_of_weight_eq {t t' : Fin 5} (h : t < t')
    {x : TuraevViro.truncatedTetrahedron (idealAt t)}
    {y : TuraevViro.truncatedTetrahedron (idealAt t')} (e : weight ⟨t, x⟩ = weight ⟨t', y⟩) :
    GlueStep sideEquiv faceMap idealAt ⟨t, x⟩ ⟨t', y⟩ := by
  have h0 : (x : Fin 4 → ℝ) (place t t') = 0 := by
    have := congrFun e t'
    simpa [weight, h.ne'] using this
  refine ⟨⟨(t, t'), h⟩, rfl, h0, rfl, funext fun b => ?_⟩
  have hb := congrFun e (name t' b)
  rw [weight_name] at hb
  simp only [Function.comp_apply]
  rw [← hb, weight, ← place_name t' b, place_perm ⟨(t, t'), h⟩ _ (name_ne t' b), place_name]
  split_ifs
  exacts [h0.symm, rfl]

/-- The direction of a point of the boundary of the 4-simplex from the point with weights
`2/3, 1/12, 1/12, 1/12, 1/12`, the first weight reversed. -/
def direction (w : Fin 5 → ℝ) : Fin 4 → ℝ :=
  ![2 / 3 - w 0, w 1 - 1 / 12, w 2 - 1 / 12, w 3 - 1 / 12]

/-- The centre of the directions. -/
def centre : Fin 5 → ℝ :=
  ![2 / 3, 1 / 12, 1 / 12, 1 / 12, 1 / 12]

/-- No point lies at the centre of the directions. -/
theorem sqNorm_direction_pos (s : Σ t : Fin 5, TuraevViro.truncatedTetrahedron (idealAt t)) :
    0 < TruncatedDouble.sqNorm (direction (weight s)) := by
  refine (TruncatedDouble.sqNorm_nonneg _).lt_of_ne fun h => ?_
  simp only [TruncatedDouble.sqNorm, direction, Matrix.cons_val] at h
  have h0 : weight s 0 = 2 / 3 := by
    nlinarith [sq_nonneg (weight s 1 - 1 / 12), sq_nonneg (weight s 2 - 1 / 12),
      sq_nonneg (weight s 3 - 1 / 12), sq_nonneg (2 / 3 - weight s 0)]
  have h1 : weight s 1 = 1 / 12 := by
    nlinarith [sq_nonneg (weight s 1 - 1 / 12), sq_nonneg (weight s 2 - 1 / 12),
      sq_nonneg (weight s 3 - 1 / 12), sq_nonneg (2 / 3 - weight s 0)]
  have h2 : weight s 2 = 1 / 12 := by
    nlinarith [sq_nonneg (weight s 1 - 1 / 12), sq_nonneg (weight s 2 - 1 / 12),
      sq_nonneg (weight s 3 - 1 / 12), sq_nonneg (2 / 3 - weight s 0)]
  have h3 : weight s 3 = 1 / 12 := by
    nlinarith [sq_nonneg (weight s 1 - 1 / 12), sq_nonneg (weight s 2 - 1 / 12),
      sq_nonneg (weight s 3 - 1 / 12), sq_nonneg (2 / 3 - weight s 0)]
  have hsum := sum_weight s
  simp only [Fin.sum_univ_five] at hsum
  obtain ⟨t, x⟩ := s
  have : weight ⟨t, x⟩ t = 0 := if_pos rfl
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> linarith

/-- The point of the hemisphere in a direction. -/
def toHemisphere (s : Σ t : Fin 5, TuraevViro.truncatedTetrahedron (idealAt t)) :
    TruncatedDouble.Hemisphere :=
  ⟨fun i => direction (weight s) i / Real.sqrt (TruncatedDouble.sqNorm (direction (weight s))),
    TruncatedDouble.sqNorm_div_sqrt (sqNorm_direction_pos s),
    div_nonneg (sub_nonneg.2 (weight_zero_le s)) (Real.sqrt_nonneg _)⟩

/-- The map to the hemisphere is continuous. -/
theorem continuous_toHemisphere : Continuous toHemisphere := by
  refine Continuous.subtype_mk (continuous_sigma fun t => ?_) _
  have hw : ∀ u, Continuous fun x : TuraevViro.truncatedTetrahedron (idealAt t) =>
      weight ⟨t, x⟩ u := fun u => by
    simp only [weight]
    split_ifs
    exacts [continuous_const, (continuous_apply _).comp continuous_subtype_val]
  have hd : Continuous fun x : TuraevViro.truncatedTetrahedron (idealAt t) =>
      direction (weight ⟨t, x⟩) :=
    continuous_pi fun i => by fin_cases i <;> simp [direction] <;> fun_prop
  refine continuous_pi fun i => ((continuous_apply i).comp hd).div
    (Real.continuous_sqrt.comp ?_) fun x => (Real.sqrt_pos.2 (sqNorm_direction_pos _)).ne'
  simp only [TruncatedDouble.sqNorm]
  fun_prop

/-- A ray from the centre meets the boundary of the 4-simplex once. -/
theorem weight_eq_of_toHemisphere_eq
    {p q : Σ t : Fin 5, TuraevViro.truncatedTetrahedron (idealAt t)}
    (h : toHemisphere p = toHemisphere q) : weight p = weight q := by
  set a := Real.sqrt (TruncatedDouble.sqNorm (direction (weight p)))
  set b := Real.sqrt (TruncatedDouble.sqNorm (direction (weight q)))
  have ha : 0 < a := Real.sqrt_pos.2 (sqNorm_direction_pos p)
  have hb : 0 < b := Real.sqrt_pos.2 (sqNorm_direction_pos q)
  have he : ∀ i, direction (weight p) i = a / b * direction (weight q) i := fun i => by
    have h' : direction (weight p) i / a = direction (weight q) i / b :=
      congrFun (congrArg Subtype.val h) i
    field_simp at h' ⊢
    linear_combination h'
  set r := a / b
  have hr : 0 < r := div_pos ha hb
  have hd : ∀ u, weight p u - centre u = r * (weight q u - centre u) := by
    have := sum_weight p
    have := sum_weight q
    simp only [Fin.sum_univ_five] at *
    have e0 := he 0
    have e1 := he 1
    have e2 := he 2
    have e3 := he 3
    simp [direction] at e0 e1 e2 e3
    intro u
    fin_cases u <;> simp [centre] <;> nlinarith
  have hc : ∀ u, 0 < centre u := fun u => by fin_cases u <;> simp [centre]
  have hp : weight p p.1 = 0 := if_pos rfl
  have hq : weight q q.1 = 0 := if_pos rfl
  have h1 : 1 ≤ r := by
    by_contra hlt
    have := hd p.1
    nlinarith [weight_nonneg q p.1, hc p.1]
  have h2 : r ≤ 1 := by
    by_contra hlt
    have := hd q.1
    nlinarith [weight_nonneg p q.1, hc q.1]
  have h3 : r = 1 := le_antisymm h2 h1
  exact funext fun u => by
    have := hd u
    rw [h3, one_mul] at this
    linarith

/-- Every ray into the half-space meets the truncated boundary. -/
theorem toHemisphere_surjective : Function.Surjective toHemisphere := by
  rintro ⟨h, hn, h0⟩
  let d : Fin 5 → ℝ := ![-h 0, h 1, h 2, h 3, h 0 - h 1 - h 2 - h 3]
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ (fun u => -d u / centre u)
    Finset.univ_nonempty
  set s := -d t / centre t with hs
  have hc : ∀ u, 0 < centre u := fun u => by fin_cases u <;> simp [centre]
  have hbound : ∀ u, -d u ≤ s * centre u := fun u =>
    (div_le_iff₀ (hc u)).1 (ht u (Finset.mem_univ u))
  have hpos : 0 < s := by
    by_contra! hle
    have hd : ∀ u, 0 ≤ d u := fun u => by nlinarith [hbound u, hc u]
    have := hd 0
    have := hd 1
    have := hd 2
    have := hd 3
    have := hd 4
    simp [d] at *
    simp only [TruncatedDouble.sqNorm] at hn
    nlinarith
  let w : Fin 5 → ℝ := fun u => centre u + d u / s
  have hw : ∀ u, 0 ≤ w u := fun u => by
    have h1 : 0 ≤ (s * centre u + d u) / s := div_nonneg (by linarith [hbound u]) hpos.le
    rwa [add_div, mul_div_cancel_left₀ _ hpos.ne'] at h1
  have hwt : w t = 0 := by
    have e : s * centre t = -d t := by rw [hs, div_mul_cancel₀ _ (hc t).ne']
    have e' : d t / s = -centre t := by
      rw [div_eq_iff hpos.ne']
      linarith
    simp only [w, e', add_neg_cancel]
  have hsum : ∑ u, w u = 1 := by
    simp [w, d, centre, Fin.sum_univ_five]
    field_simp
    ring
  have hx : (fun a => w (name t a)) ∈ TuraevViro.truncatedTetrahedron (idealAt t) := by
    refine ⟨⟨fun a => hw _, ?_⟩, fun a ha => ?_⟩
    · simp only [Fin.sum_univ_five, Fin.sum_univ_four] at *
      fin_cases t <;> simp [name] at * <;> linarith
    · show w (name t a) ≤ 2 / 3
      rw [(ideal_iff t a).2 ha]
      simp [w, d, centre, neg_div]
      exact div_nonneg h0 hpos.le
  refine ⟨⟨t, _, hx⟩, Subtype.ext (funext fun i => ?_)⟩
  have e : weight ⟨t, _, hx⟩ = w := funext fun u => by
    by_cases hu : u = t
    · rw [hu, hwt]
      exact if_pos rfl
    · simp only [weight, if_neg hu, name_place t u hu]
  have e' : direction w = fun i => h i / s := funext fun i => by
    fin_cases i <;> simp [direction, w, d, centre, neg_div]
  show direction (weight ⟨t, _, hx⟩) i /
    Real.sqrt (TruncatedDouble.sqNorm (direction (weight ⟨t, _, hx⟩))) = h i
  rw [e, e', show TruncatedDouble.sqNorm (fun i => h i / s) = (1 / s) ^ 2 by
    simp only [TruncatedDouble.sqNorm] at hn ⊢
    linear_combination (1 / s) ^ 2 * hn, Real.sqrt_sq (by positivity)]
  field_simp

/-- The map of the glued space. -/
def spaceMap : GluedSpace sideEquiv faceMap idealAt → TruncatedDouble.Hemisphere :=
  Quot.lift toHemisphere fun p q h => Subtype.ext (by
    simp only [toHemisphere, weight_eq_of_glueStep h])

/-- The map of the glued space is a bijection. -/
theorem spaceMap_bijective : Function.Bijective spaceMap := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨t, x⟩ ⟨t', y⟩ h
    have e := weight_eq_of_toHemisphere_eq (p := ⟨t, x⟩) (q := ⟨t', y⟩) h
    rcases lt_trichotomy t t' with ht | rfl | ht
    · exact Quot.sound (glueStep_of_weight_eq ht e)
    · congr 2
      refine Subtype.ext (funext fun a => ?_)
      rw [← weight_name t x, ← weight_name t y, e]
    · exact (Quot.sound (glueStep_of_weight_eq ht e.symm)).symm
  · obtain ⟨s, hs⟩ := toHemisphere_surjective h
    exact ⟨Quot.mk _ s, hs⟩

/-- The glued space is the hemisphere. -/
def spaceHomeomorph : GluedSpace sideEquiv faceMap idealAt ≃ₜ TruncatedDouble.Hemisphere :=
  haveI : ∀ I, CompactSpace (TuraevViro.truncatedTetrahedron I) := fun _ =>
    isCompact_iff_compactSpace.1 (SpineCalculus.isCompact_truncatedTetrahedron _)
  haveI : CompactSpace (GluedSpace sideEquiv faceMap idealAt) :=
    inferInstanceAs (CompactSpace (Quot (GlueStep sideEquiv faceMap idealAt)))
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective spaceMap spaceMap_bijective)
    (continuous_quot_lift _ continuous_toHemisphere)

/-- The five tetrahedra as a triangulation of the ball. -/
@[reducible] def triangulation : GluedTetrahedra TruncatedDouble.Hemisphere where
  Tet := Fin 5
  Face := Face
  side := sideEquiv
  perm := faceMap
  perm_apex := perm_apex
  ideal := idealAt
  ideal_perm := ideal_perm
  homeo := spaceHomeomorph

/-- The neighbour across the side `a` of `t` has the name of `a`. -/
theorem neighbourSide_triangulation (t : Fin 5) (a : Fin 4) :
    triangulation.neighbourSide t a = (name t a, place (name t a) t) := by
  revert t a
  unfold neighbourSide
  decide

/-- The inverse of a gluing is the vertex map back. -/
theorem gluingPerm_triangulation : ∀ (t : Fin 5) (a b : Fin 4),
    (triangulation.gluingPerm t a).symm b = glueMap (name t a) t b := by
  unfold gluingPerm
  decide +kernel

/-! ### The lifts -/

/-- A tetrahedron less its corners lies in the truncated one. -/
theorem mem_truncated {t : Fin 5} {x : Fin 4 → ℝ}
    (h : x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3) :
    x ∈ TuraevViro.truncatedTetrahedron (idealAt t) :=
  ⟨h.1, fun a _ => (h.2 a).le⟩

/-- A tetrahedron less its corners goes into the interior of the ball. -/
theorem homeo_mem_interior (t : Fin 5)
    (x : {x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3}) :
    triangulation.homeo (Quot.mk _ ⟨t, ⟨x.1, mem_truncated x.2⟩⟩) ∈
      (𝓡∂ 3).interior TruncatedDouble.Hemisphere := by
  rw [DoubledBall.mem_interior_iff]
  show 0 < (toHemisphere ⟨t, ⟨x.1, mem_truncated x.2⟩⟩).1 0
  refine div_pos (sub_pos.2 ?_) (Real.sqrt_pos.2 (sqNorm_direction_pos _))
  simp only [weight]
  split_ifs
  exacts [by norm_num, x.2.2 _]

/-- The lift of the tetrahedron `t`, less its corners. -/
def liftMap (t : Fin 5) :
    C({x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3}, UpperHalfSpace) where
  toFun x := CoordinateModels.logChartHomeomorph
    (DoubledBall.centralProjection ⟨_, homeo_mem_interior t x⟩)
  continuous_toFun := by
    refine CoordinateModels.logChartHomeomorph.continuous.comp
      (DoubledBall.centralProjection.continuous.comp (Continuous.subtype_mk
        (triangulation.homeo.continuous.comp (continuous_quot_mk.comp ?_)) _))
    exact continuous_sigmaMk.comp (Continuous.subtype_mk continuous_subtype_val _)

/-- `liftMap t` lifts the inclusion of the tetrahedron `t`. -/
theorem proj_liftMap (t : Fin 5)
    (x : {x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3}) :
    (DoubledBall.hyperbolicStructure.proj (liftMap t x) : TruncatedDouble.Hemisphere) =
      triangulation.homeo (Quot.mk _ ⟨t, ⟨x.1, mem_truncated x.2⟩⟩) := by
  rw [DoubledBall.proj_eq]
  simp [liftMap]

/-- The lifts of neighbours agree on their common face. -/
theorem liftMap_eq (t : Fin 5) (a : Fin 4)
    (x y : {x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3})
    (hx : x.1 a = 0) (hy : y.1 = x.1 ∘ (triangulation.gluingPerm t a).symm) :
    liftMap (name t a) y = liftMap t x := by
  refine DoubledBall.eq_of_proj_eq ?_
  rw [proj_liftMap, proj_liftMap]
  refine congrArg triangulation.homeo ?_
  have e : weight ⟨name t a, ⟨y.1, mem_truncated y.2⟩⟩ = weight ⟨t, ⟨x.1, mem_truncated x.2⟩⟩ := by
    funext u
    simp only [weight, hy, Function.comp_apply, gluingPerm_triangulation, glueMap]
    by_cases hu : u = t
    · subst hu
      rw [if_neg (name_ne u a).symm, if_pos rfl, name_place _ _ (name_ne u a).symm, if_pos rfl,
        place_name, hx]
    · by_cases hu' : u = name t a
      · rw [if_pos hu', if_neg hu, hu', place_name, hx]
      · rw [if_neg hu', if_neg hu, name_place _ _ hu', if_neg hu]
  rcases lt_or_gt_of_ne (name_ne t a) with h | h
  · exact Quot.sound (glueStep_of_weight_eq h e)
  · exact (Quot.sound (glueStep_of_weight_eq h e.symm)).symm

/-! ### The pillow between two pyramids -/

open Complex OnePoint

/-- The quadrilateral `0, 1, 2, ∞` on the tetrahedron `0`; above it the tetrahedra `2, 4` with apex
`i`, below it `1, 3` with apex `-i`. -/
def vertices : Fin 5 → Fin 4 → OnePoint ℂ :=
  ![DoubledBall.flat,
    ![((-I : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞, ((2 : ℂ) : OnePoint ℂ)],
    ![((I : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ), ∞],
    ![((-I : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞, ((1 : ℂ) : OnePoint ℂ)],
    ![((I : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      ((2 : ℂ) : OnePoint ℂ)]]

/-- The five corners `-1, 0, 1, 2, ∞` of a pentagon. -/
def corners : Fin 5 → OnePoint ℂ :=
  ![((-1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ),
    ∞]

/-- The corners of the pentagon given to the five tetrahedra by their names. -/
def pentagon (t : Fin 5) (a : Fin 4) : OnePoint ℂ :=
  corners (name t a)

/-- The vertices of the pyramid above the quadrilateral. -/
def upper : Set (OnePoint ℂ) :=
  insert ((I : ℂ) : OnePoint ℂ) (range DoubledBall.flat)

/-- The vertices of the pyramid below the quadrilateral. -/
def lower : Set (OnePoint ℂ) :=
  insert ((-I : ℂ) : OnePoint ℂ) (range DoubledBall.flat)

/-- The four tetrahedra at the quadrilateral are positive, and the fifth is flat. -/
theorem isPositive_vertices (t : Fin 5) : IsPositiveTetrahedron (vertices t) ↔ t ≠ 0 := by
  fin_cases t <;>
    simp [IsPositiveTetrahedron, vertices, DoubledBall.flat, Matrix.det_fin_three, kleinPoint,
      idealPointMatrix] <;> norm_num

/-- **Two simplices on a common face triangulate their five points regularly**, when the segment
between the two others meets that face: heights one at these two and zero at the face. -/
theorem isRegular_two {w : Fin 4 → Fin 3 → ℝ} {e : Fin 3 → ℝ} {k : Fin 4}
    (hw : AffineIndependent ℝ w) (hw' : AffineIndependent ℝ (Function.update w k e))
    {p q : ℝ} {r : Fin 4 → ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hr : r k = 0)
    (hr1 : ∑ i, r i = 1) (hrpos : ∀ i, 0 ≤ r i) (hrel : p • w k + q • e = ∑ i, r i • w i) :
    Geometry.IsRegularTriangulation (insert e (range w))
      {range w, range (Function.update w k e)} := by
  classical
  have span4 : ∀ {u : Fin 4 → Fin 3 → ℝ}, AffineIndependent ℝ u → affineSpan ℝ (range u) = ⊤ :=
    fun hu => hu.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  set w' := Function.update w k e with hw'_def
  set A := insert e (range w)
  have hwk : w' k = e := Function.update_self k e w
  have hw'i : ∀ i, i ≠ k → w' i = w i := fun i h => Function.update_of_ne h e w
  have hAtop : affineSpan ℝ A = ⊤ :=
    top_unique ((span4 hw).ge.trans (affineSpan_mono ℝ (subset_insert _ _)))
  have hA' : range w' ⊆ A := by
    rintro _ ⟨i, rfl⟩
    by_cases h : i = k
    · exact h ▸ hwk.symm ▸ mem_insert _ _
    · exact hw'i i h ▸ mem_insert_of_mem _ (mem_range_self i)
  have hek : e ≠ w k := fun h => by
    have hd : (p + q) • w k = ∑ i, r i • w i := by rw [add_smul, ← hrel, h]
    rw [hpq, one_smul] at hd
    refine hw.notMem_affineSpan_sdiff k univ ?_
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ hr1] at hd
    rw [hd]
    refine affineCombination_mem_affineSpan_image hr1 (fun i _ hi => ?_) w
    obtain rfl : i = k := by
      by_contra hne
      exact hi ⟨mem_univ i, hne⟩
    exact hr
  have hne : ∀ i, i ≠ k → e ≠ w i := fun i hi h => hi (hw'.injective (by rw [hwk, hw'i i hi, h]))
  let h : (Fin 3 → ℝ) → ℝ := fun x => if x = e ∨ x = w k then 1 else 0
  have hh : ∀ i, h (w i) = if i = k then 1 else 0 := fun i => by
    by_cases hi : i = k
    · simp [h, hi]
    · simp [h, hi, (hne i hi).symm, hw.injective.ne hi]
  have hhe : h e = 1 := if_pos (Or.inl rfl)
  have map_comb : ∀ f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ,
      p * f (w k) + q * f e = ∑ i, r i * f (w i) := fun f => by
    have hlin : ∀ x, f x = f.linear x + f 0 := fun x => by simpa using f.map_vadd 0 x
    have := congrArg f.linear hrel
    simp only [map_add, map_sum, _root_.map_smul, smul_eq_mul] at this
    rw [hlin (w k), hlin e, Finset.sum_congr rfl fun i _ => congrArg (r i * ·) (hlin (w i))]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hr1]
    linear_combination this + (f 0) * hpq
  -- the two facets
  have facet : ∀ {u : Fin 4 → Fin 3 → ℝ}, AffineIndependent ℝ u → u k ∈ ({w k, e} : Set _) →
      (∀ i, i ≠ k → u i = w i) → Geometry.IsLowerFacet A h (range u) := by
    intro u hu huk hui
    let b : AffineBasis (Fin 4) ℝ (Fin 3 → ℝ) := ⟨u, hu, span4 hu⟩
    have hb : ∀ i, b.coord k (u i) = if k = i then 1 else 0 := fun i => b.coord_apply k i
    have hcomb := map_comb (b.coord k)
    have hzero : ∀ i, i ≠ k → b.coord k (w i) = 0 := fun i hi => by
      rw [← hui i hi, hb, if_neg (Ne.symm hi)]
    have hsum : ∑ i, r i * b.coord k (w i) = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : i = k
      · rw [hi, hr, zero_mul]
      · rw [hzero i hi, mul_zero]
    rw [hsum] at hcomb
    have huk1 : b.coord k (u k) = 1 := by rw [hb, if_pos rfl]
    have hlt : ∀ x ∈ A, x ∉ range u → b.coord k x < h x := by
      intro x hx hxu
      rcases huk with huk | huk <;> rw [huk] at huk1
      · rcases hx with rfl | ⟨i, rfl⟩
        · rw [hhe]
          nlinarith
        · exact absurd (by_cases (fun hi : i = k => ⟨k, by rw [huk, hi]⟩)
            fun hi => ⟨i, hui i hi⟩) hxu
      · rcases hx with rfl | ⟨i, rfl⟩
        · exact absurd ⟨k, huk⟩ hxu
        · have hi : i = k := by
            by_contra hi
            exact hxu ⟨i, hui i hi⟩
          rw [hh, if_pos hi, hi]
          nlinarith
    have heq : ∀ i, b.coord k (u i) = h (u i) := fun i => by
      by_cases hi : i = k
      · subst hi
        rw [hb, if_pos rfl]
        rcases huk with e' | e' <;> rw [e']
        · rw [hh, if_pos rfl]
        · exact hhe.symm
      · rw [hb, if_neg (Ne.symm hi), hui i hi, hh, if_neg hi]
    have hsub : range u ⊆ A := by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = k
      · subst hi
        rcases huk with e' | e' <;> rw [e']
        exacts [mem_insert_of_mem _ (mem_range_self _), mem_insert _ _]
      · exact hui i hi ▸ mem_insert_of_mem _ (mem_range_self i)
    refine ⟨b.coord k, fun x hx => ?_, Set.ext fun x => ⟨?_, ?_⟩, by rw [span4 hu, hAtop]⟩
    · by_cases hxu : x ∈ range u
      · obtain ⟨i, rfl⟩ := hxu
        exact (heq i).le
      · exact (hlt x hx hxu).le
    · rintro ⟨i, rfl⟩
      exact ⟨hsub (mem_range_self i), heq i⟩
    · rintro ⟨hx, hfx⟩
      by_contra hxu
      exact (hlt x hx hxu).ne hfx
  -- there are no others
  have honly : ∀ F, Geometry.IsLowerFacet A h F → F = range w ∨ F = range w' := by
    rintro F ⟨f, hle, hF, hspan⟩
    have hmem : ∀ x ∈ F, x ∈ A ∧ f x = h x := fun x hx => by rwa [hF] at hx
    have full : ∀ {u : Fin 4 → Fin 3 → ℝ}, AffineIndependent ℝ u → F ⊆ range u → F = range u := by
      intro u hu hFu
      refine hFu.antisymm ?_
      rintro _ ⟨i, rfl⟩
      by_contra hi
      refine hu.notMem_affineSpan_sdiff i univ (affineSpan_mono ℝ (s₁ := F) ?_ ?_)
      · intro x hx
        obtain ⟨j, rfl⟩ := hFu hx
        exact ⟨j, ⟨mem_univ j, fun hj => hi (by rwa [mem_singleton_iff.1 hj] at hx)⟩, rfl⟩
      · rw [hspan, hAtop]
        exact AffineSubspace.mem_top ℝ _ _
    by_cases he : e ∈ F
    · refine Or.inr (full hw' fun x hx => ?_)
      rcases (hmem x hx).1 with rfl | ⟨i, rfl⟩
      · exact ⟨k, hwk⟩
      · refine ⟨i, hw'i i fun hi => ?_⟩
        have h1 := (hmem e he).2
        have h2 := (hmem _ hx).2
        rw [hhe] at h1
        rw [hh, if_pos hi, hi] at h2
        have h3 := map_comb f
        have h4 : ∑ j, r j * f (w j) ≤ 0 := Finset.sum_nonpos fun j _ => by
          by_cases hj : j = k
          · rw [hj, hr, zero_mul]
          · have h5 := hle (w j) (mem_insert_of_mem _ (mem_range_self j))
            rw [hh, if_neg hj] at h5
            by_cases hrj : 0 ≤ r j
            · exact mul_nonpos_of_nonneg_of_nonpos hrj h5
            · exact absurd (hrpos j) hrj
        rw [h1, h2] at h3
        linarith
    · refine Or.inl (full hw fun x hx => ?_)
      rcases (hmem x hx).1 with rfl | hx'
      exacts [absurd hx he, hx']
  have hA : A.Finite := (finite_range w).insert e
  refine ⟨hA, h, fun F hF => ?_, Set.ext fun F => ⟨?_, honly F⟩⟩
  · rcases honly F hF with rfl | rfl
    exacts [hw.range, hw'.range]
  · rintro (rfl | rfl)
    exacts [facet hw (Or.inl rfl) fun _ _ => rfl, facet hw' (Or.inr (by rw [hwk]; rfl)) hw'i]

end FurtherTheory.PillowBall

end
