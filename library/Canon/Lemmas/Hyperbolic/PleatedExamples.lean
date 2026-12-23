/-
Two pleated surfaces.  The punctured monogon: one ideal triangle with two sides glued, its
universal cover by a fan of ideal triangles, the holonomy by powers of one matrix, and the change
of the universal cover.  The sphere with three punctures: two ideal triangles glued along their
three sides, the quotient of the upper half-plane by a group of integer matrices.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FareySet.Modular
import Canon.Lemmas.Hyperbolic.PleatedSurface
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The punctured monogon and the sphere with three punctures as pleated surfaces

## The punctured monogon and its fan of ideal triangles

The punctured monogon is the surface obtained from one ideal triangle by gluing the two sides
that meet at one vertex: a disc with one puncture, bounded by the third side.  Its fundamental
group is infinite cyclic.  Its universal cover is realised as the *fan*: the region of the upper
half-plane above the half-circles with diameters `[n, n + 1]`, `n : ℤ`, which is the union of the
ideal triangles with vertices `n`, `n + 1`, `∞`; the integers act on it by translations and the
quotient is the punctured monogon.

For a matrix `g` of `SL(2, ℂ)` that sends the vertical half-line over `0` to the vertical
half-line over `1`, height for height, the map that sends the `n`-th triangle of the fan to the
image under `g ^ n` of the ideal triangle with vertices `0`, `1`, `∞` is equivariant for the
homomorphism that sends the generator of the fundamental group to a power of `g`.

* `monogonSide`, `monogonTriangulation`: the punctured monogon and its ideal triangulation.
* `fan`, `fanShift`, `fanProj`, `fanBase`: the fan, the translations, the projection onto the
  punctured monogon and the base point; `isAddQuotientCoveringMap_fanProjFun`,
  `simplyConnectedSpace_fan`: the projection is a universal covering.
* `fanDev g`, `monogonHolonomy g`: the developing map and the holonomy for the matrix `g`;
  `fanDev_edge`, `fanDev_face`, `fanDev_equivariant`: the three clauses of a pleated surface.
* `bendMatrix u`: the matrix `!![u, conj u; 0, conj u]` for a unit complex number `u`, which
  acts by `z ↦ u² z + 1`: the fan is bent by the angle of `u²` along every edge.

Two universal covers of a space with an ideal triangulation are homeomorphic over the space, and
the homeomorphism carries the lifted edges and faces of one cover to those of the other; in
particular every universal cover of the punctured monogon is the fan.

* `connectedComponentIn_preimage_homeomorph`, `isEmbedding_domRestrict_comp_homeomorph`,
  `image_comp_preimage_homeomorph`: components, restrictions and images under a homeomorphism.
* `locallyPathConnectedSpace_of_idealTriangulation`: a space with an ideal triangulation is
  locally path-connected, so that its universal cover is unique.
* `exists_ne_mem_closure_face_of_isCoveringMap`: on every universal cover of the punctured
  monogon a face of the lifted triangulation contains two distinct points of one fibre.
* `trace_monogonHolonomy_bendMatrix_one`: the holonomy of the flat pleated surface on the
  punctured monogon has the character of the trivial homomorphism.

## The sphere with three punctures

The sphere with three punctures is the surface obtained from two ideal triangles by gluing the
side `k` of the first to the side `-k` of the second.  It is the quotient of the upper half-plane
by the level two group `FareySet.Modular.sanov`, the integer matrices of determinant one that are
congruent to the identity modulo `2` with diagonal entries congruent to `1` modulo `4`.  This
group acts freely and properly discontinuously; the quadrilateral with vertices `-1`, `0`, `1`,
`∞`, the union of the ideal triangles with vertices `0`, `1`, `∞` and `-1`, `0`, `∞`, meets
every orbit, and two of its points lie in one orbit only if they are equal or are paired on its
sides by `z ↦ z + 2` or by `z ↦ z / (2 z + 1)`.  The inclusion of the upper half-plane in the
upper half-space as the vertical half-plane over the real axis is a pleated surface without
bending, equivariant for the inclusion of the group in `SL(2, ℂ)`.

* `sphereDomain`, `exists_smul_mem_sphereDomain`, `pairing_of_mem`, `eq_one_of_smul_eq`,
  `finite_setOf_smul_mem_sphereDomain`: the fundamental quadrilateral of the level two group.
* `sphereSide`, `sphereTriangulation`: the sphere with three punctures and its ideal
  triangulation.
* `sphereTile`, `tileChart`, `tileCoord`, `sphereProj`: the two tiles, their charts and the
  projection of the upper half-plane; `isQuotientCoveringMap_sphereProjFun`: the projection is
  the quotient by the level two group.
* `connectedComponentIn_iUnion_of_isClosed`, `connectedComponentIn_iUnion_of_isOpen`: the
  members of a family of disjoint connected sets are the components of its union.
* `verticalPlane`, `sphereHolonomy`: the map and the homomorphism of the pleated surface;
  `verticalPlane_edge`, `verticalPlane_face`, `verticalPlane_equivariant`: its three clauses.
* `sphereHolonomy_injective`, `exists_sphereHolonomy_eq`,
  `nonempty_fundamentalGroup_sphere_mulEquiv`: the homomorphism is an isomorphism of the
  fundamental group onto the level two group.
-/

open Matrix Topology ComplexConjugate

namespace Hyperbolic

namespace Pleated

open UpperHalfSpace Geodesic Surface

/-- The side labelling of the punctured monogon: one triangle whose sides `1` and `2` carry the
edge `0` and whose side `0` carries the edge `1`. -/
def monogonSide : Unit → Fin 3 → Fin 2 :=
  fun _ k => if k = 0 then 1 else 0

/-- In the side labelling of the punctured monogon no edge is a side three times. -/
theorem sideLeTwo_monogonSide : SideLeTwo monogonSide := by
  rintro ⟨⟨⟩, k⟩ ⟨⟨⟩, l⟩ ⟨⟨⟩, m⟩ h1 h2
  fin_cases k <;> fin_cases l <;> fin_cases m <;> simp_all [monogonSide]

/-- In the side labelling of the punctured monogon every edge is a side. -/
theorem monogonSide_surjective (e : Fin 2) : ∃ f k, monogonSide f k = e := by
  fin_cases e
  · exact ⟨(), 1, rfl⟩
  · exact ⟨(), 0, rfl⟩

/-- The ideal triangulation of the punctured monogon by its one triangle. -/
def monogonTriangulation : IdealTriangulation (IdealRealization monogonSide) Unit (Fin 2) :=
  IdealTriangulation.ofSide monogonSide monogonSide_surjective sideLeTwo_monogonSide

/-- The fan: the points `(x, t)` of the upper half-plane that lie on or above every half-circle
with diameter from `n` to `n + 1`, `n` an integer.  It is the union of the ideal triangles with
vertices `n`, `n + 1`, `∞`. -/
def fan : Set (ℝ × ℝ) :=
  {q | 0 < q.2 ∧ ∀ n : ℤ, (q.1 - n) * (n + 1 - q.1) ≤ q.2 * q.2}

/-- A point over the interval from `n` to `n + 1` and on or above the half-circle with that
diameter lies in the fan. -/
theorem mem_fan_of_mem_Icc {x t : ℝ} (n : ℤ) (h1 : (n : ℝ) ≤ x) (h2 : x ≤ n + 1) (ht : 0 < t)
    (h : (x - n) * (n + 1 - x) ≤ t * t) : (x, t) ∈ fan := by
  refine ⟨ht, fun m => ?_⟩
  rcases lt_trichotomy m n with hm | rfl | hm
  · have h3 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr hm
    have : (x - m) * (m + 1 - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith [mul_self_nonneg t]
  · exact h
  · have h3 : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hm
    have : (x - m) * (m + 1 - x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith [mul_self_nonneg t]

/-- Translation by an integer on the fan. -/
def fanShift (n : ℤ) (q : fan) : fan :=
  ⟨(q.1.1 + n, q.1.2), q.2.1, fun m => by
    have h := q.2.2 (m - n)
    push_cast at h
    have e : (q.1.1 + n - m) * (m + 1 - (q.1.1 + n)) = (q.1.1 - (m - n)) * (m - n + 1 - q.1.1) := by
      ring
    rw [e]
    exact h⟩

/-- The integers act on the fan by translations. -/
@[reducible]
def fanAddAction : AddAction ℤ fan where
  vadd := fanShift
  zero_vadd q := Subtype.ext (Prod.ext (by
    show q.1.1 + ((0 : ℤ) : ℝ) = q.1.1
    simp) rfl)
  add_vadd m n q := Subtype.ext (Prod.ext (by
    show q.1.1 + ((m + n : ℤ) : ℝ) = q.1.1 + n + m
    push_cast
    ring) rfl)

attribute [local instance] fanAddAction

/-- The first coordinate of a translate of a point of the fan. -/
theorem fan_vadd_fst (n : ℤ) (q : fan) : (n +ᵥ q).1.1 = q.1.1 + n :=
  rfl

/-- The translations of the fan are continuous. -/
theorem continuous_fan_vadd (n : ℤ) : Continuous fun q : fan => n +ᵥ q := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The point of the upper half-space over the real number `x - n`, at height `t`, for a point
`(x, t)` of the fan. -/
noncomputable def fanPoint (n : ℤ) (q : fan) : UpperHalfSpace :=
  mk ((q.1.1 - n : ℝ) : ℂ) q.1.2 q.2.1

/-- Over the interval from `n` to `n + 1` the point `fanPoint n q` lies in the ideal triangle
with vertices `0`, `1`, `∞`. -/
theorem fanPoint_mem {n : ℤ} {q : fan} (h1 : (n : ℝ) ≤ q.1.1) (h2 : q.1.1 ≤ n + 1) :
    fanPoint n q ∈ {p : UpperHalfSpace | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧
      p.z.re * (1 - p.z.re) ≤ p.t * p.t} := by
  have h := q.2.2 n
  simp only [fanPoint, Set.mem_ofPred_eq, mk_z, mk_t, Complex.ofReal_im, Complex.ofReal_re,
    true_and]
  refine ⟨by linarith, by linarith, ?_⟩
  have e : (q.1.1 - n) * (1 - (q.1.1 - n)) = (q.1.1 - n) * (n + 1 - q.1.1) := by ring
  rw [e]
  exact h

/-- The map `fanPoint n` is continuous. -/
theorem continuous_fanPoint (n : ℤ) : Continuous (fanPoint n) := by
  rw [isOpenEmbedding_coords.isInducing.continuous_iff]
  have h1 : Continuous fun q : fan => q.1.1 := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun q : fan => q.1.2 := continuous_snd.comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp (h1.sub continuous_const)).prodMk h2

/-- The point of the ideal triangle over a point of the fan. -/
noncomputable def fanLift (q : fan) : idealTriangle :=
  ⟨triangleChartInv (fanPoint ⌊q.1.1⌋ q),
    triangleChartInv_mem (fanPoint_mem (Int.floor_le _) (Int.lt_floor_add_one _).le)⟩

/-- The projection of the fan onto the punctured monogon. -/
noncomputable def fanProjFun (q : fan) : IdealRealization monogonSide :=
  IdealRealization.mk monogonSide () (fanLift q)

/-- The barycentric coordinate `0` of `fanLift q` is positive: the side of the ideal triangle
that goes to the vertical line over `1` is not reached. -/
theorem fanLift_zero_pos (q : fan) : 0 < (fanLift q).1 0 := by
  have hd := triangleChartInv_denom_pos (fanPoint ⌊q.1.1⌋ q)
  have h1 := Int.lt_floor_add_one q.1.1
  show 0 < (1 - (fanPoint ⌊q.1.1⌋ q).z.re) / _
  refine div_pos ?_ hd
  simp only [fanPoint, mk_z, Complex.ofReal_re]
  linarith

/-- Over the closed interval from `n` to `n + 1` the projection of the fan is given by the chart
of the `n`-th triangle, also at the right end where the next triangle begins. -/
theorem fanProjFun_eq {n : ℤ} {q : fan} (h1 : (n : ℝ) ≤ q.1.1) (h2 : q.1.1 ≤ n + 1) :
    fanProjFun q = IdealRealization.mk monogonSide ()
      ⟨triangleChartInv (fanPoint n q), triangleChartInv_mem (fanPoint_mem h1 h2)⟩ := by
  rcases h2.lt_or_eq with h | h
  · have hn : ⌊q.1.1⌋ = n := Int.floor_eq_iff.mpr ⟨h1, h⟩
    unfold fanProjFun fanLift
    congr 2
    rw [hn]
  · have hn : ⌊q.1.1⌋ = n + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    apply IdealRealization.mk_eq_mk_of_glued
    have ea : (fanPoint ⌊q.1.1⌋ q).z.re = 0 := by
      simp only [fanPoint, mk_z, Complex.ofReal_re, hn]
      push_cast
      linarith
    have eb : (fanPoint n q).z.re = 1 := by
      simp only [fanPoint, mk_z, Complex.ofReal_re]
      linarith
    have et : (fanPoint ⌊q.1.1⌋ q).t = (fanPoint n q).t := rfl
    refine ⟨2, 1, by simp, rfl, ?_, ?_, ?_, ?_⟩
    · show (fanPoint ⌊q.1.1⌋ q).z.re / _ = 0
      rw [ea, zero_div]
    · show (1 - (fanPoint n q).z.re) / _ = 0
      rw [eb, sub_self, zero_div]
    · show (fanPoint n q).z.re / (1 + (fanPoint n q).t ^ 2 -
          (fanPoint n q).z.re * (1 - (fanPoint n q).z.re)) =
        (1 - (fanPoint ⌊q.1.1⌋ q).z.re) / (1 + (fanPoint ⌊q.1.1⌋ q).t ^ 2 -
          (fanPoint ⌊q.1.1⌋ q).z.re * (1 - (fanPoint ⌊q.1.1⌋ q).z.re))
      rw [ea, eb, et]
      simp
    · show 1 - 1 / (1 + (fanPoint n q).t ^ 2 -
          (fanPoint n q).z.re * (1 - (fanPoint n q).z.re)) =
        1 - 1 / (1 + (fanPoint ⌊q.1.1⌋ q).t ^ 2 -
          (fanPoint ⌊q.1.1⌋ q).z.re * (1 - (fanPoint ⌊q.1.1⌋ q).z.re))
      rw [ea, eb, et]
      simp

/-- The projection of the fan onto the punctured monogon is continuous: it is continuous on
every closed strip between two consecutive integers, and these strips form a locally finite
closed cover. -/
theorem continuous_fanProjFun : Continuous fanProjFun := by
  have hx : Continuous fun q : fan => q.1.1 := continuous_fst.comp continuous_subtype_val
  refine LocallyFinite.continuous
    (f := fun n : ℤ => {q : fan | (n : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ n + 1}) ?_ ?_ ?_ ?_
  · intro q
    refine ⟨{q' : fan | |q'.1.1 - q.1.1| < 1}, ?_, ?_⟩
    · refine IsOpen.mem_nhds ?_ (by simp)
      exact isOpen_lt ((hx.sub continuous_const).abs) continuous_const
    · refine (Set.finite_Icc (⌊q.1.1⌋ - 2) (⌊q.1.1⌋ + 2)).subset ?_
      rintro n ⟨q', ⟨h1, h2⟩, h3⟩
      have h3' : |q'.1.1 - q.1.1| < 1 := h3
      rw [abs_lt] at h3'
      have h4 := Int.floor_le q.1.1
      have h5 := Int.lt_floor_add_one q.1.1
      constructor
      · have : ((⌊q.1.1⌋ : ℤ) : ℝ) < n + 2 := by linarith
        have : ⌊q.1.1⌋ < n + 2 := by exact_mod_cast this
        omega
      · have : (n : ℝ) < ((⌊q.1.1⌋ : ℤ) : ℝ) + 2 := by linarith
        have : n < ⌊q.1.1⌋ + 2 := by exact_mod_cast this
        omega
  · refine Set.eq_univ_of_forall fun q => Set.mem_iUnion.mpr ⟨⌊q.1.1⌋, Int.floor_le _, ?_⟩
    exact (Int.lt_floor_add_one _).le
  · intro n
    exact (isClosed_le continuous_const hx).inter (isClosed_le hx continuous_const)
  · intro n
    rw [continuousOn_iff_continuous_domRestrict]
    have e : Set.domRestrict {q : fan | (n : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ n + 1} fanProjFun =
        fun q => IdealRealization.mk monogonSide ()
          ⟨triangleChartInv (fanPoint n q.1), triangleChartInv_mem (fanPoint_mem q.2.1 q.2.2)⟩ :=
      funext fun q => fanProjFun_eq q.2.1 q.2.2
    rw [e]
    exact (IdealRealization.continuous_mk _ _).comp
      (Continuous.subtype_mk (continuous_triangleChartInv.comp
        ((continuous_fanPoint n).comp continuous_subtype_val)) _)

/-- The chart of the ideal triangle into the fan: the coordinates of `triangleChart`. -/
noncomputable def fanChart (a : idealTriangle) : fan :=
  ⟨((triangleChart a).z.re, (triangleChart a).t), by
    have h := Set.mem_range_self (f := triangleChart) a
    rw [range_triangleChart] at h
    obtain ⟨-, h2, h3, h4⟩ := h
    refine mem_fan_of_mem_Icc 0 (by simpa using h2) (by simpa using h3) (triangleChart a).t_pos ?_
    simpa using h4⟩

/-- The map `fanChart` is continuous. -/
theorem continuous_fanChart : Continuous fanChart := by
  refine Continuous.subtype_mk ?_ _
  exact (Complex.continuous_re.comp (continuous_z.comp continuous_triangleChart)).prodMk
    (continuous_t.comp continuous_triangleChart)

/-- The point of the upper half-space over `fanChart a` is `triangleChart a`. -/
theorem fanPoint_zero_fanChart (a : idealTriangle) : fanPoint 0 (fanChart a) = triangleChart a := by
  have h := Set.mem_range_self (f := triangleChart) a
  rw [range_triangleChart] at h
  apply UpperHalfSpace.ext
  · simp only [fanPoint, fanChart, mk_z, Int.cast_zero, sub_zero]
    exact Complex.ext (by simp) (by simp [h.1])
  · rfl

/-- The projection of the fan restricted to the triangle over the interval from `0` to `1` is
the projection of the ideal triangle onto the punctured monogon. -/
theorem fanProjFun_fanChart (a : idealTriangle) :
    fanProjFun (fanChart a) = IdealRealization.mk monogonSide () a := by
  have h := Set.mem_range_self (f := triangleChart) a
  rw [range_triangleChart] at h
  have h1 : ((0 : ℤ) : ℝ) ≤ (fanChart a).1.1 := by simpa [fanChart] using h.2.1
  have h2 : (fanChart a).1.1 ≤ ((0 : ℤ) : ℝ) + 1 := by simpa [fanChart] using h.2.2.1
  rw [fanProjFun_eq h1 h2]
  congr 1
  apply Subtype.ext
  show triangleChartInv (fanPoint 0 (fanChart a)) = a.1
  rw [fanPoint_zero_fanChart, triangleChartInv_triangleChart]

/-- The projection of the fan onto the punctured monogon is a quotient map. -/
theorem isQuotientMap_fanProjFun : IsQuotientMap fanProjFun := by
  refine IsQuotientMap.of_comp (f := fun p : (_ : Unit) × idealTriangle => fanChart p.2)
    (continuous_sigma fun _ => continuous_fanChart) continuous_fanProjFun ?_
  have e : fanProjFun ∘ (fun p : (_ : Unit) × idealTriangle => fanChart p.2) =
      fun p : (_ : Unit) × idealTriangle => IdealRealization.mk monogonSide p.1 p.2 :=
    funext fun p => fanProjFun_fanChart p.2
  rw [e]
  exact IdealRealization.isQuotientMap_mk

/-- The chart of the ideal triangle sends `fanLift q` to the point over the fractional part of
the first coordinate of `q`. -/
theorem triangleChart_fanLift (q : fan) : triangleChart (fanLift q) = fanPoint ⌊q.1.1⌋ q :=
  triangleChart_triangleChartInv (fanPoint_mem (Int.floor_le _) (Int.lt_floor_add_one _).le)

/-- The map `fanLift` is invariant under the translations of the fan. -/
theorem fanLift_vadd (n : ℤ) (q : fan) : fanLift (n +ᵥ q) = fanLift q := by
  apply Subtype.ext
  show triangleChartInv (fanPoint ⌊(n +ᵥ q).1.1⌋ (n +ᵥ q)) = triangleChartInv (fanPoint ⌊q.1.1⌋ q)
  congr 1
  apply UpperHalfSpace.ext
  · simp only [fanPoint, mk_z, fan_vadd_fst, Int.floor_add_intCast]
    push_cast
    ring
  · rfl

/-- The projection of the fan is invariant under the translations. -/
theorem fanProjFun_vadd (n : ℤ) (q : fan) : fanProjFun (n +ᵥ q) = fanProjFun q := by
  unfold fanProjFun
  rw [fanLift_vadd]

/-- Two points of the fan with the same `fanLift` differ by a translation. -/
theorem fanLift_injective_mod {q₁ q₂ : fan} (h : fanLift q₁ = fanLift q₂) :
    ∃ n : ℤ, n +ᵥ q₂ = q₁ := by
  have h1 := congrArg triangleChart h
  rw [triangleChart_fanLift, triangleChart_fanLift] at h1
  have hz := congrArg UpperHalfSpace.z h1
  have ht : q₁.1.2 = q₂.1.2 := congrArg UpperHalfSpace.t h1
  simp only [fanPoint, mk_z] at hz
  have hz' := Complex.ofReal_injective hz
  refine ⟨⌊q₁.1.1⌋ - ⌊q₂.1.1⌋, Subtype.ext (Prod.ext ?_ ht.symm)⟩
  rw [fan_vadd_fst]
  push_cast
  linarith

/-- Two points of the fan have the same image in the punctured monogon exactly when they differ
by an integer translation. -/
theorem fanProjFun_eq_iff {q₁ q₂ : fan} :
    fanProjFun q₁ = fanProjFun q₂ ↔ q₁ ∈ AddAction.orbit ℤ q₂ := by
  constructor
  · intro h
    rcases (IdealRealization.mk_eq_mk_iff sideLeTwo_monogonSide).mp h with ⟨-, h⟩ | h
    · exact fanLift_injective_mod h
    · exfalso
      obtain ⟨k, l, hne, hs, hp, hq, -, -⟩ := h
      have h1 := (fanLift_zero_pos q₁).ne'
      have h2 := (fanLift_zero_pos q₂).ne'
      fin_cases k <;> fin_cases l <;> simp_all [monogonSide]
  · rintro ⟨n, rfl⟩
    exact fanProjFun_vadd n q₂

/-- The projection of the fan onto the punctured monogon is the quotient covering map of the
action of the integers by translations. -/
theorem isAddQuotientCoveringMap_fanProjFun : IsAddQuotientCoveringMap fanProjFun ℤ where
  toIsQuotientMap := isQuotientMap_fanProjFun
  toContinuousConstVAdd := ⟨continuous_fan_vadd⟩
  apply_eq_iff_mem_orbit := fanProjFun_eq_iff
  disjoint q := by
    have hx : Continuous fun q : fan => q.1.1 := continuous_fst.comp continuous_subtype_val
    refine ⟨{q' : fan | |q'.1.1 - q.1.1| < 1 / 2}, ?_, ?_⟩
    · refine IsOpen.mem_nhds ?_ (by simp)
      exact isOpen_lt ((hx.sub continuous_const).abs) continuous_const
    · rintro g ⟨q', ⟨q'', h1, rfl⟩, h2⟩
      have h1' : |q''.1.1 - q.1.1| < 1 / 2 := h1
      have h2' : |(g +ᵥ q'').1.1 - q.1.1| < 1 / 2 := h2
      rw [fan_vadd_fst] at h2'
      rw [abs_lt] at h1' h2'
      have h3 : |(g : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have h4 : |g| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.mp h4

/-- Every point of height at least `1` lies in the fan. -/
theorem mem_fan_of_one_le {x t : ℝ} (ht : 1 ≤ t) : (x, t) ∈ fan := by
  refine ⟨by linarith, fun n => ?_⟩
  show (x - n) * (n + 1 - x) ≤ t * t
  nlinarith [sq_nonneg (2 * x - 2 * n - 1)]

/-- The fan is stable under raising the height. -/
theorem mem_fan_add {q : ℝ × ℝ} (hq : q ∈ fan) {s : ℝ} (hs : 0 ≤ s) : (q.1, q.2 + s) ∈ fan := by
  refine ⟨by have := hq.1; show 0 < q.2 + s; linarith, fun n => ?_⟩
  have h := hq.2 n
  have := hq.1
  show (q.1 - n) * (n + 1 - q.1) ≤ (q.2 + s) * (q.2 + s)
  nlinarith

/-- The fan is contractible: push every point up by `1`, then contract the half-plane of the
points of height at least `1`, which is convex, to a point. -/
theorem contractibleSpace_fan : ContractibleSpace fan := by
  rw [contractible_iff_id_nullhomotopic]
  let raise : C(fan, fan) := ⟨fun q => ⟨(q.1.1, q.1.2 + 1), mem_fan_add q.2 zero_le_one⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  have H1 : ContinuousMap.Homotopic (ContinuousMap.id fan) raise := by
    refine ⟨⟨⟨fun p : unitInterval × fan => ⟨(p.2.1.1, p.2.1.2 + p.1), mem_fan_add p.2.2 p.1.2.1⟩,
      Continuous.subtype_mk (by fun_prop) _⟩, fun q => ?_, fun q => ?_⟩⟩
    · exact Subtype.ext (Prod.ext rfl (by simp))
    · exact Subtype.ext (Prod.ext rfl (by simp [raise]))
  have H2 : ContinuousMap.Homotopic raise
      (ContinuousMap.const fan ⟨(0, 1), mem_fan_of_one_le le_rfl⟩) := by
    refine ⟨⟨⟨fun p : unitInterval × fan =>
      ⟨((1 - p.1) * p.2.1.1, (1 - p.1) * (p.2.1.2 + 1) + p.1), mem_fan_of_one_le ?_⟩,
      Continuous.subtype_mk (by fun_prop) _⟩, fun q => ?_, fun q => ?_⟩⟩
    · have h1 := p.1.2.1
      have h2 := p.1.2.2
      have h3 := p.2.2.1
      nlinarith
    · exact Subtype.ext (Prod.ext (by simp [raise]) (by simp [raise]))
    · exact Subtype.ext (Prod.ext (by simp) (by simp))
  exact ⟨_, H1.trans H2⟩

/-- The fan is simply connected. -/
theorem simplyConnectedSpace_fan : SimplyConnectedSpace fan := by
  have := contractibleSpace_fan
  infer_instance

/-! ### Edges and faces of the lifted triangulation -/

theorem pos_of_mul_pos_of_add_eq_one {a b : ℝ} (h : 0 < a * b) (hab : a + b = 1) :
    0 < a ∧ 0 < b := by
  by_contra hcon
  rw [not_and_or, not_lt, not_lt] at hcon
  rcases hcon with h1 | h1
  · have : 0 ≤ b := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 this]
  · have : 0 ≤ a := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos this h1]

/-- A preconnected subset of the fan on which the first coordinate takes integer values only has
constant first coordinate. -/
theorem fst_eq_of_isPreconnected {C : Set fan} (hC : IsPreconnected C) {q₀ : fan} (h₀ : q₀ ∈ C)
    (hint : ∀ q ∈ C, ∃ m : ℤ, q.1.1 = m) {q : fan} (hq : q ∈ C) : q.1.1 = q₀.1.1 := by
  have hx : Continuous fun q : fan => q.1.1 := continuous_fst.comp continuous_subtype_val
  have hI := hC.image _ hx.continuousOn
  obtain ⟨m, hm⟩ := hint q hq
  obtain ⟨n, hn⟩ := hint q₀ h₀
  by_contra hne
  have key : ∀ a b : ℤ, (a : ℝ) ∈ (fun q : fan => q.1.1) '' C →
      (b : ℝ) ∈ (fun q : fan => q.1.1) '' C → a < b → False := by
    intro a b ha hb hab
    have h1 : (a : ℝ) + 1 / 2 ∈ Set.Icc (a : ℝ) b := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast Int.add_one_le_iff.mpr hab
      constructor <;> linarith
    obtain ⟨q', hq', hq'x⟩ := hI.Icc_subset ha hb h1
    obtain ⟨k, hk⟩ := hint q' hq'
    have h2 : (k : ℝ) = a + 1 / 2 := by rw [← hk]; exact hq'x
    have h3 : (2 * k : ℝ) = 2 * a + 1 := by linarith
    have h4 : 2 * k = 2 * a + 1 := by exact_mod_cast h3
    omega
  have hm' : (m : ℝ) ∈ (fun q : fan => q.1.1) '' C := ⟨q, hq, hm⟩
  have hn' : (n : ℝ) ∈ (fun q : fan => q.1.1) '' C := ⟨q₀, h₀, hn⟩
  rcases lt_trichotomy m n with h | h | h
  · exact key m n hm' hn' h
  · exact hne (by rw [hm, hn, h])
  · exact key n m hn' hm' h

/-- A preconnected subset of the fan on which the first coordinate takes no integer value lies
over one interval between two consecutive integers. -/
theorem fst_mem_Ioo_of_isPreconnected {C : Set fan} (hC : IsPreconnected C) {q₀ : fan}
    (h₀ : q₀ ∈ C) (hint : ∀ q ∈ C, ∀ m : ℤ, q.1.1 ≠ m) {n : ℤ} (h1 : (n : ℝ) < q₀.1.1)
    (h2 : q₀.1.1 < n + 1) {q : fan} (hq : q ∈ C) : (n : ℝ) < q.1.1 ∧ q.1.1 < n + 1 := by
  have hx : Continuous fun q : fan => q.1.1 := continuous_fst.comp continuous_subtype_val
  have hI := hC.image _ hx.continuousOn
  have hq' : q.1.1 ∈ (fun q : fan => q.1.1) '' C := ⟨q, hq, rfl⟩
  have h₀' : q₀.1.1 ∈ (fun q : fan => q.1.1) '' C := ⟨q₀, h₀, rfl⟩
  constructor
  · by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q', hq'C, hq'x⟩ := hI.Icc_subset hq' h₀' ⟨hcon, h1.le⟩
    exact hint q' hq'C n hq'x
  · by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q', hq'C, hq'x⟩ := hI.Icc_subset h₀' hq' ⟨h2.le, hcon⟩
    exact hint q' hq'C (n + 1) (by push_cast; exact hq'x)

/-- The barycentric coordinate `1` of `fanLift q` vanishes exactly over the integers. -/
theorem fanLift_one_eq_zero_iff (q : fan) : (fanLift q).1 1 = 0 ↔ ∃ n : ℤ, q.1.1 = n := by
  have hd := triangleChartInv_denom_pos (fanPoint ⌊q.1.1⌋ q)
  have e : (fanLift q).1 1 = (fanPoint ⌊q.1.1⌋ q).z.re /
      (1 + (fanPoint ⌊q.1.1⌋ q).t ^ 2 -
        (fanPoint ⌊q.1.1⌋ q).z.re * (1 - (fanPoint ⌊q.1.1⌋ q).z.re)) := rfl
  have ez : (fanPoint ⌊q.1.1⌋ q).z.re = q.1.1 - ⌊q.1.1⌋ := by simp [fanPoint]
  rw [e, div_eq_zero_iff, ez]
  constructor
  · rintro (h | h)
    · exact ⟨⌊q.1.1⌋, by linarith⟩
    · rw [ez] at hd
      exact absurd h hd.ne'
  · rintro ⟨n, hn⟩
    left
    rw [hn, Int.floor_intCast, sub_self]

/-- The barycentric coordinate `2` of `fanLift q` vanishes exactly on the half-circles that bound
the fan. -/
theorem fanLift_two_eq_zero_iff (q : fan) :
    (fanLift q).1 2 = 0 ↔ ∃ n : ℤ, (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2 := by
  have hd := triangleChartInv_denom_pos (fanPoint ⌊q.1.1⌋ q)
  have e : (fanLift q).1 2 = 1 - 1 /
      (1 + (fanPoint ⌊q.1.1⌋ q).t ^ 2 -
        (fanPoint ⌊q.1.1⌋ q).z.re * (1 - (fanPoint ⌊q.1.1⌋ q).z.re)) := rfl
  have ez : (fanPoint ⌊q.1.1⌋ q).z.re = q.1.1 - ⌊q.1.1⌋ := by simp [fanPoint]
  have et : (fanPoint ⌊q.1.1⌋ q).t = q.1.2 := rfl
  rw [e, sub_eq_zero, eq_comm, div_eq_one_iff_eq hd.ne', ez, et]
  constructor
  · intro h
    exact ⟨⌊q.1.1⌋, by linarith⟩
  · rintro ⟨n, hn⟩
    have hpos : 0 < (q.1.1 - n) * (n + 1 - q.1.1) := by
      rw [hn]
      exact mul_pos q.2.1 q.2.1
    obtain ⟨h1, h2⟩ := pos_of_mul_pos_of_add_eq_one hpos (by ring)
    have hfl : ⌊q.1.1⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl]
    linarith

/-- The preimage in the fan of the interior edge of the punctured monogon is the union of the
vertical lines over the integers. -/
theorem fanProjFun_mem_edgeSet_zero_iff (q : fan) :
    fanProjFun q ∈ monogonTriangulation.edgeSet 0 ↔ ∃ n : ℤ, q.1.1 = n := by
  rw [← fanLift_one_eq_zero_iff]
  constructor
  · intro h
    by_contra h1
    by_cases h2 : (fanLift q).1 2 = 0
    · have h3 : fanProjFun q ∈ monogonTriangulation.edgeSet 1 :=
        monogonTriangulation.faceMap_mem_edgeSet (f := ()) (k := 0) (x := fanLift q) h2
      exact Set.disjoint_left.mp (monogonTriangulation.edgeSet_disjoint (by decide)) h h3
    · refine monogonTriangulation.faceMap_notMem_edgeSet_of_pos (f := ()) (x := fanLift q)
        (fun i => ?_) 0 h
      have hn := idealTriangle_nonneg (fanLift q).2 i
      refine lt_of_le_of_ne hn (Ne.symm ?_)
      fin_cases i
      · exact (fanLift_zero_pos q).ne'
      · exact h1
      · exact h2
  · intro h
    exact monogonTriangulation.faceMap_mem_edgeSet (f := ()) (k := 2) (x := fanLift q) h

/-- The preimage in the fan of the boundary edge of the punctured monogon is the union of the
half-circles that bound the fan. -/
theorem fanProjFun_mem_edgeSet_one_iff (q : fan) :
    fanProjFun q ∈ monogonTriangulation.edgeSet 1 ↔
      ∃ n : ℤ, (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2 := by
  rw [← fanLift_two_eq_zero_iff]
  constructor
  · intro h
    by_contra h2
    by_cases h1 : (fanLift q).1 1 = 0
    · have h3 : fanProjFun q ∈ monogonTriangulation.edgeSet 0 :=
        monogonTriangulation.faceMap_mem_edgeSet (f := ()) (k := 2) (x := fanLift q) h1
      exact Set.disjoint_left.mp (monogonTriangulation.edgeSet_disjoint (by decide)) h3 h
    · refine monogonTriangulation.faceMap_notMem_edgeSet_of_pos (f := ()) (x := fanLift q)
        (fun i => ?_) 1 h
      have hn := idealTriangle_nonneg (fanLift q).2 i
      refine lt_of_le_of_ne hn (Ne.symm ?_)
      fin_cases i
      · exact (fanLift_zero_pos q).ne'
      · exact h1
      · exact h2
  · intro h
    exact monogonTriangulation.faceMap_mem_edgeSet (f := ()) (k := 0) (x := fanLift q) h

/-- The vertical line of the fan over an integer is preconnected. -/
theorem isPreconnected_fan_line (n : ℤ) : IsPreconnected {q : fan | q.1.1 = n} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have e : (Subtype.val '' {q : fan | q.1.1 = n} : Set (ℝ × ℝ)) = {(n : ℝ)} ×ˢ Set.Ioi 0 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.2.1⟩
    · rintro ⟨hx, ht⟩
      have hx' : p.1 = n := hx
      have ht' : 0 < p.2 := ht
      have hmem : (p.1, p.2) ∈ fan :=
        mem_fan_of_mem_Icc n hx'.ge (by linarith) ht' (by
          rw [hx']
          nlinarith [mul_self_nonneg p.2])
      exact ⟨⟨p, hmem⟩, hx', rfl⟩
  rw [e]
  exact ((convex_singleton (n : ℝ)).prod (convex_Ioi 0)).isPreconnected

/-- The connected components of the preimage of the interior edge are the vertical lines over
the integers. -/
theorem connectedComponentIn_edge_zero {q₀ : fan} {n : ℤ} (h : q₀.1.1 = n) :
    connectedComponentIn (fanProjFun ⁻¹' monogonTriangulation.edgeSet 0) q₀ =
      {q : fan | q.1.1 = n} := by
  have hsub : {q : fan | q.1.1 = n} ⊆ fanProjFun ⁻¹' monogonTriangulation.edgeSet 0 :=
    fun q hq => (fanProjFun_mem_edgeSet_zero_iff q).mpr ⟨n, hq⟩
  apply Set.Subset.antisymm
  · intro q hq
    have h1 := fst_eq_of_isPreconnected isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (hsub h))
      (fun q' hq' => (fanProjFun_mem_edgeSet_zero_iff q').mp
        (connectedComponentIn_subset (fanProjFun ⁻¹' monogonTriangulation.edgeSet 0) q₀ hq'))
      hq
    exact h1.trans h
  · exact (isPreconnected_fan_line n).subset_connectedComponentIn h hsub

/-- The half-circle of the fan over the interval from `n` to `n + 1` is preconnected. -/
theorem isPreconnected_fan_arc (n : ℤ) :
    IsPreconnected {q : fan | (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have e : (Subtype.val '' {q : fan | (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2} :
      Set (ℝ × ℝ)) =
      (fun x : ℝ => (x, √((x - n) * (n + 1 - x)))) '' Set.Ioo (n : ℝ) (n + 1) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2 := hq
      have hpos : 0 < (q.1.1 - n) * (n + 1 - q.1.1) := by
        rw [hq']
        exact mul_pos q.2.1 q.2.1
      obtain ⟨h1, h2⟩ := pos_of_mul_pos_of_add_eq_one hpos (by ring)
      refine ⟨q.1.1, ⟨by linarith, by linarith⟩, Prod.ext rfl ?_⟩
      show √((q.1.1 - n) * (n + 1 - q.1.1)) = q.1.2
      rw [hq', Real.sqrt_mul_self q.2.1.le]
    · rintro ⟨x', ⟨h1, h2⟩, rfl⟩
      have hpos : 0 < (x' - n) * (n + 1 - x') := mul_pos (by linarith) (by linarith)
      have hs := Real.mul_self_sqrt hpos.le
      exact ⟨⟨_, mem_fan_of_mem_Icc n h1.le h2.le (Real.sqrt_pos.mpr hpos) hs.ge⟩, hs.symm, rfl⟩
  rw [e]
  exact isPreconnected_Ioo.image _ (by fun_prop : Continuous fun x : ℝ =>
    (x, √((x - n) * (n + 1 - x)))).continuousOn

/-- The connected components of the preimage of the boundary edge are the half-circles over the
intervals between consecutive integers. -/
theorem connectedComponentIn_edge_one {q₀ : fan} {n : ℤ}
    (h : (q₀.1.1 - n) * (n + 1 - q₀.1.1) = q₀.1.2 * q₀.1.2) :
    connectedComponentIn (fanProjFun ⁻¹' monogonTriangulation.edgeSet 1) q₀ =
      {q : fan | (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2} := by
  have hsub : {q : fan | (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2} ⊆
      fanProjFun ⁻¹' monogonTriangulation.edgeSet 1 :=
    fun q hq => (fanProjFun_mem_edgeSet_one_iff q).mpr ⟨n, hq⟩
  have key : ∀ q : fan, ∀ m : ℤ, (q.1.1 - m) * (m + 1 - q.1.1) = q.1.2 * q.1.2 →
      (m : ℝ) < q.1.1 ∧ q.1.1 < m + 1 := by
    intro q m hm
    have hpos : 0 < (q.1.1 - m) * (m + 1 - q.1.1) := by
      rw [hm]
      exact mul_pos q.2.1 q.2.1
    obtain ⟨h1, h2⟩ := pos_of_mul_pos_of_add_eq_one hpos (by ring)
    exact ⟨by linarith, by linarith⟩
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨h1, h2⟩ := key q₀ n h
    have hnint : ∀ q' ∈ connectedComponentIn (fanProjFun ⁻¹' monogonTriangulation.edgeSet 1) q₀,
        ∀ m : ℤ, q'.1.1 ≠ m := by
      intro q' hq' m hm
      obtain ⟨k, hk⟩ := (fanProjFun_mem_edgeSet_one_iff q').mp
        (connectedComponentIn_subset (fanProjFun ⁻¹' monogonTriangulation.edgeSet 1) q₀ hq')
      obtain ⟨h3, h4⟩ := key q' k hk
      rw [hm] at h3 h4
      have h5 : k < m := by exact_mod_cast h3
      have h6 : m < k + 1 := by exact_mod_cast h4
      omega
    obtain ⟨h3, h4⟩ := fst_mem_Ioo_of_isPreconnected isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (hsub h)) hnint h1 h2 hq
    obtain ⟨k, hk⟩ := (fanProjFun_mem_edgeSet_one_iff q).mp
      (connectedComponentIn_subset (fanProjFun ⁻¹' monogonTriangulation.edgeSet 1) q₀ hq)
    obtain ⟨h5, h6⟩ := key q k hk
    have h7 : k < n + 1 := by exact_mod_cast (by linarith : (k : ℝ) < n + 1)
    have h8 : n < k + 1 := by exact_mod_cast (by linarith : (n : ℝ) < k + 1)
    have h9 : k = n := by omega
    rw [h9] at hk
    exact hk
  · exact (isPreconnected_fan_arc n).subset_connectedComponentIn h hsub

/-- The complement in the fan of the preimage of the edges: the points that are neither over an
integer nor on a bounding half-circle. -/
theorem mem_compl_edges_iff (q : fan) :
    q ∈ (fanProjFun ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ ↔
      (∀ n : ℤ, q.1.1 ≠ n) ∧ ∀ n : ℤ, (q.1.1 - n) * (n + 1 - q.1.1) ≠ q.1.2 * q.1.2 := by
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, not_exists]
  constructor
  · intro h
    refine ⟨fun n hn => h 0 ((fanProjFun_mem_edgeSet_zero_iff q).mpr ⟨n, hn⟩),
      fun n hn => h 1 ((fanProjFun_mem_edgeSet_one_iff q).mpr ⟨n, hn⟩)⟩
  · rintro ⟨h0, h1⟩ e he
    fin_cases e
    · obtain ⟨n, hn⟩ := (fanProjFun_mem_edgeSet_zero_iff q).mp he
      exact h0 n hn
    · obtain ⟨n, hn⟩ := (fanProjFun_mem_edgeSet_one_iff q).mp he
      exact h1 n hn

/-- The open triangle of the fan over the interval from `n` to `n + 1` is preconnected. -/
theorem isPreconnected_fan_open (n : ℤ) :
    IsPreconnected {q : fan | (n : ℝ) < q.1.1 ∧ q.1.1 < n + 1 ∧
      (q.1.1 - n) * (n + 1 - q.1.1) < q.1.2 * q.1.2} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have e : (Subtype.val '' {q : fan | (n : ℝ) < q.1.1 ∧ q.1.1 < n + 1 ∧
      (q.1.1 - n) * (n + 1 - q.1.1) < q.1.2 * q.1.2} : Set (ℝ × ℝ)) =
      (fun p : ℝ × ℝ => (p.1, p.2 + √((p.1 - n) * (n + 1 - p.1)))) ''
        (Set.Ioo (n : ℝ) (n + 1) ×ˢ Set.Ioi 0) := by
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      have hpos : 0 ≤ (q.1.1 - n) * (n + 1 - q.1.1) :=
        mul_nonneg (by linarith) (by linarith)
      have hlt : √((q.1.1 - n) * (n + 1 - q.1.1)) < q.1.2 := by
        rw [Real.sqrt_lt' q.2.1, pow_two]
        exact h3
      refine ⟨(q.1.1, q.1.2 - √((q.1.1 - n) * (n + 1 - q.1.1))), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · show 0 < q.1.2 - √((q.1.1 - n) * (n + 1 - q.1.1))
        linarith
      · exact Prod.ext rfl (by simp)
    · rintro ⟨p', ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      have h3' : 0 < p'.2 := h3
      have hpos : 0 ≤ (p'.1 - n) * (n + 1 - p'.1) :=
        mul_nonneg (by linarith) (by linarith)
      have hs := Real.mul_self_sqrt hpos
      have hs0 := Real.sqrt_nonneg ((p'.1 - n) * (n + 1 - p'.1))
      have hlt : (p'.1 - n) * (n + 1 - p'.1) <
          (p'.2 + √((p'.1 - n) * (n + 1 - p'.1))) * (p'.2 + √((p'.1 - n) * (n + 1 - p'.1))) := by
        nlinarith
      exact ⟨⟨_, mem_fan_of_mem_Icc n h1.le h2.le (by linarith) hlt.le⟩, ⟨h1, h2, hlt⟩, rfl⟩
  rw [e]
  exact ((convex_Ioo _ _).prod (convex_Ioi 0)).isPreconnected.image _
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (p.1, p.2 + √((p.1 - n) * (n + 1 - p.1)))).continuousOn

/-- The connected components of the complement of the preimage of the edges are the open
triangles over the intervals between consecutive integers. -/
theorem connectedComponentIn_face {q₀ : fan}
    (h : q₀ ∈ (fanProjFun ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ) :
    connectedComponentIn (fanProjFun ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ q₀ =
      {q : fan | ((⌊q₀.1.1⌋ : ℤ) : ℝ) < q.1.1 ∧ q.1.1 < (⌊q₀.1.1⌋ : ℤ) + 1 ∧
        (q.1.1 - (⌊q₀.1.1⌋ : ℤ)) * ((⌊q₀.1.1⌋ : ℤ) + 1 - q.1.1) < q.1.2 * q.1.2} := by
  have key : ∀ q : fan, q ∈ (fanProjFun ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ → ∀ n : ℤ,
      (n : ℝ) < q.1.1 → q.1.1 < n + 1 → (q.1.1 - n) * (n + 1 - q.1.1) < q.1.2 * q.1.2 :=
    fun q hq n _ _ => lt_of_le_of_ne (q.2.2 n) (((mem_compl_edges_iff q).mp hq).2 n)
  have h01 : ((⌊q₀.1.1⌋ : ℤ) : ℝ) < q₀.1.1 :=
    lt_of_le_of_ne (Int.floor_le _) (fun e => ((mem_compl_edges_iff q₀).mp h).1 _ e.symm)
  have h02 := Int.lt_floor_add_one q₀.1.1
  have hsub : {q : fan | ((⌊q₀.1.1⌋ : ℤ) : ℝ) < q.1.1 ∧ q.1.1 < (⌊q₀.1.1⌋ : ℤ) + 1 ∧
      (q.1.1 - (⌊q₀.1.1⌋ : ℤ)) * ((⌊q₀.1.1⌋ : ℤ) + 1 - q.1.1) < q.1.2 * q.1.2} ⊆
      (fanProjFun ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ := by
    rintro q ⟨h1, h2, h3⟩
    rw [mem_compl_edges_iff]
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rw [hm] at h1 h2
      have h5 : ⌊q₀.1.1⌋ < m := by exact_mod_cast h1
      have h6 : m < ⌊q₀.1.1⌋ + 1 := by exact_mod_cast h2
      omega
    · have hpos : 0 < (q.1.1 - m) * (m + 1 - q.1.1) := by
        rw [hm]
        exact mul_pos q.2.1 q.2.1
      obtain ⟨h4, h5⟩ := pos_of_mul_pos_of_add_eq_one hpos (by ring)
      have h7 : m < ⌊q₀.1.1⌋ + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (⌊q₀.1.1⌋ : ℤ) + 1)
      have h8 : ⌊q₀.1.1⌋ < m + 1 := by exact_mod_cast (by linarith : ((⌊q₀.1.1⌋ : ℤ) : ℝ) < m + 1)
      have h9 : m = ⌊q₀.1.1⌋ := by omega
      rw [h9] at hm
      exact h3.ne hm
  apply Set.Subset.antisymm
  · intro q hq
    have hqF := connectedComponentIn_subset
      (fanProjFun ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ q₀ hq
    obtain ⟨h3, h4⟩ := fst_mem_Ioo_of_isPreconnected isPreconnected_connectedComponentIn
      (mem_connectedComponentIn h)
      (fun q' hq' => ((mem_compl_edges_iff q').mp (connectedComponentIn_subset
        (fanProjFun ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ q₀ hq')).1) h01 h02 hq
    exact ⟨h3, h4, key q hqF _ h3 h4⟩
  · exact (isPreconnected_fan_open _).subset_connectedComponentIn
      ⟨h01, h02, key q₀ h _ h01 h02⟩ hsub

/-- The closure in the fan of the open triangle over the interval from `n` to `n + 1` is the
closed triangle. -/
theorem closure_fan_open (n : ℤ) :
    closure {q : fan | (n : ℝ) < q.1.1 ∧ q.1.1 < n + 1 ∧
      (q.1.1 - n) * (n + 1 - q.1.1) < q.1.2 * q.1.2} =
      {q : fan | (n : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ n + 1} := by
  have hx : Continuous fun q : fan => q.1.1 := continuous_fst.comp continuous_subtype_val
  apply Set.Subset.antisymm
  · refine closure_minimal (fun q hq => ⟨hq.1.le, hq.2.1.le⟩) ?_
    exact (isClosed_le continuous_const hx).inter (isClosed_le hx continuous_const)
  · rintro q ⟨h1, h2⟩
    rw [closure_subtype]
    have hcont : Continuous fun ε : ℝ =>
        ((1 - ε) * q.1.1 + ε * (n + 1 / 2), √(q.1.2 * q.1.2 + ε)) := by fun_prop
    have h0 : Filter.Tendsto (fun ε : ℝ =>
        ((1 - ε) * q.1.1 + ε * (n + 1 / 2), √(q.1.2 * q.1.2 + ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds q.1) := by
      have h := hcont.tendsto 0
      simp only [sub_zero, one_mul, zero_mul, add_zero, Real.sqrt_mul_self q.2.1.le] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    have hq := q.2.2 n
    have ht := q.2.1
    have hpos : 0 < q.1.2 * q.1.2 + ε := by positivity
    have hs := Real.mul_self_sqrt hpos.le
    have e : ((1 - ε) * q.1.1 + ε * (n + 1 / 2) - n) * (n + 1 - ((1 - ε) * q.1.1 + ε * (n + 1 / 2)))
        = (1 - ε) ^ 2 * ((q.1.1 - n) * (n + 1 - q.1.1)) + (1 - ε) * ε / 2 + ε ^ 2 / 4 := by ring
    have hnn : 0 ≤ (q.1.1 - n) * (n + 1 - q.1.1) := mul_nonneg (by linarith) (by linarith)
    have hlt : ((1 - ε) * q.1.1 + ε * (n + 1 / 2) - n) *
        (n + 1 - ((1 - ε) * q.1.1 + ε * (n + 1 / 2))) <
        √(q.1.2 * q.1.2 + ε) * √(q.1.2 * q.1.2 + ε) := by
      rw [hs, e]
      have h3 : (1 - ε) ^ 2 * ((q.1.1 - n) * (n + 1 - q.1.1)) ≤ (q.1.1 - n) * (n + 1 - q.1.1) := by
        have : (1 - ε) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      nlinarith
    have ha : (n : ℝ) < (1 - ε) * q.1.1 + ε * (n + 1 / 2) := by nlinarith
    have hb : (1 - ε) * q.1.1 + ε * (n + 1 / 2) < n + 1 := by nlinarith
    exact ⟨⟨_, mem_fan_of_mem_Icc n ha.le hb.le (Real.sqrt_pos.mpr hpos) hlt.le⟩,
      ⟨ha, hb, hlt⟩, rfl⟩

/-! ### The developing map and the holonomy -/

/-- The map `fanPoint n` is a homeomorphism of the fan onto its image. -/
theorem isEmbedding_fanPoint (n : ℤ) : Topology.IsEmbedding (fanPoint n) := by
  have hg : Continuous fun p : UpperHalfSpace => (p.z.re + n, p.t) :=
    ((Complex.continuous_re.comp continuous_z).add continuous_const).prodMk continuous_t
  refine Topology.IsEmbedding.of_comp (continuous_fanPoint n) hg ?_
  have e : (fun p : UpperHalfSpace => (p.z.re + n, p.t)) ∘ fanPoint n = Subtype.val := by
    funext q
    simp [fanPoint]
  rw [e]
  exact Topology.IsEmbedding.subtypeVal

/-- The map `fanPoint n` sends the vertical line of the fan over `n` onto the vertical line over
`0`. -/
theorem fanPoint_image_line (n : ℤ) :
    fanPoint n '' {q : fan | q.1.1 = n} = {p : UpperHalfSpace | p.z = 0} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q.1.1 = n := hq
    show ((q.1.1 - n : ℝ) : ℂ) = 0
    rw [hq']
    simp
  · intro hp
    have hp' : p.z = 0 := hp
    refine ⟨⟨(n, p.t), mem_fan_of_mem_Icc n le_rfl (by linarith) p.t_pos
      (by nlinarith [mul_self_nonneg p.t])⟩, rfl, ?_⟩
    apply UpperHalfSpace.ext
    · rw [hp']
      simp [fanPoint]
    · rfl

/-- The map `fanPoint n` sends the half-circle of the fan over the interval from `n` to `n + 1`
onto the half-circle with end points `0` and `1`. -/
theorem fanPoint_image_arc (n : ℤ) :
    fanPoint n '' {q : fan | (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2} =
      {p : UpperHalfSpace | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2 := hq
    refine ⟨by simp [fanPoint], ?_⟩
    simp only [fanPoint, mk_z, mk_t, Complex.ofReal_re]
    rw [← hq']
    ring
  · rintro ⟨hp1, hp2⟩
    have hpos : 0 < p.z.re * (1 - p.z.re) := by
      rw [hp2]
      exact mul_pos p.t_pos p.t_pos
    obtain ⟨h1, h2⟩ := pos_of_mul_pos_of_add_eq_one hpos (by ring)
    have hmem : (p.z.re + n, p.t) ∈ fan :=
      mem_fan_of_mem_Icc n (by linarith) (by linarith) p.t_pos (by
        have e : (p.z.re + n - n) * (n + 1 - (p.z.re + n)) = p.z.re * (1 - p.z.re) := by ring
        rw [e, hp2])
    refine ⟨⟨_, hmem⟩, ?_, ?_⟩
    · show (p.z.re + n - n) * (n + 1 - (p.z.re + n)) = p.t * p.t
      rw [← hp2]
      ring
    · apply UpperHalfSpace.ext
      · simp only [fanPoint, mk_z]
        apply Complex.ext
        · simp
        · simp [hp1]
      · rfl

/-- The map `fanPoint n` sends the closed triangle of the fan over the interval from `n` to
`n + 1` onto the ideal triangle with vertices `0`, `1`, `∞`. -/
theorem fanPoint_image_triangle (n : ℤ) :
    fanPoint n '' {q : fan | (n : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ n + 1} = standardIdealTriangle := by
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact fanPoint_mem h1 h2
  · rintro ⟨hp1, hp2, hp3, hp4⟩
    have hmem : (p.z.re + n, p.t) ∈ fan :=
      mem_fan_of_mem_Icc n (by linarith) (by linarith) p.t_pos (by
        have e : (p.z.re + n - n) * (n + 1 - (p.z.re + n)) = p.z.re * (1 - p.z.re) := by ring
        rw [e]
        exact hp4)
    refine ⟨⟨_, hmem⟩, ⟨?_, ?_⟩, ?_⟩
    · show (n : ℝ) ≤ p.z.re + n
      linarith
    · show p.z.re + n ≤ n + 1
      linarith
    · apply UpperHalfSpace.ext
      · simp only [fanPoint, mk_z]
        apply Complex.ext
        · simp
        · simp [hp1]
      · rfl

/-- The developing map of the fan for a matrix `g` of `SL(2, ℂ)`: the point `(x, t)` with
`n ≤ x < n + 1` is sent to the image under `g ^ n` of the point over `x - n` at height `t`. -/
noncomputable def fanDev (g : SpecialLinearGroup (Fin 2) ℂ) (q : fan) : UpperHalfSpace :=
  g ^ ⌊q.1.1⌋ • fanPoint ⌊q.1.1⌋ q

/-- The developing map is equivariant: translating by `n` in the fan multiplies by `g ^ n`. -/
theorem fanDev_fanShift (g : SpecialLinearGroup (Fin 2) ℂ) (n : ℤ) (q : fan) :
    fanDev g (fanShift n q) = g ^ n • fanDev g q := by
  have hfl : ⌊(fanShift n q).1.1⌋ = n + ⌊q.1.1⌋ := by
    show ⌊q.1.1 + n⌋ = n + ⌊q.1.1⌋
    rw [Int.floor_add_intCast, add_comm]
  have hpt : fanPoint (n + ⌊q.1.1⌋) (fanShift n q) = fanPoint ⌊q.1.1⌋ q := by
    apply UpperHalfSpace.ext
    · show (((q.1.1 + n - ((n + ⌊q.1.1⌋ : ℤ) : ℝ) : ℝ) : ℂ)) = ((q.1.1 - (⌊q.1.1⌋ : ℤ) : ℝ) : ℂ)
      push_cast
      ring
    · rfl
  unfold fanDev
  rw [hfl, hpt, zpow_add, mul_smul]

/-- Over the closed interval from `n` to `n + 1` the developing map is `g ^ n` after the chart of
the `n`-th triangle, also at the right end, when `g` sends the vertical line over `0` to the
vertical line over `1`, height for height. -/
theorem fanDev_eq {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : ∀ (t : ℝ) (ht : 0 < t), g • mk 0 t ht = mk 1 t ht) {n : ℤ} {q : fan}
    (h1 : (n : ℝ) ≤ q.1.1) (h2 : q.1.1 ≤ n + 1) : fanDev g q = g ^ n • fanPoint n q := by
  rcases h2.lt_or_eq with h | h
  · have hn : ⌊q.1.1⌋ = n := Int.floor_eq_iff.mpr ⟨h1, h⟩
    unfold fanDev
    rw [hn]
  · have hn : ⌊q.1.1⌋ = n + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have e1 : fanPoint (n + 1) q = mk 0 q.1.2 q.2.1 := by
      apply UpperHalfSpace.ext
      · show (((q.1.1 - ((n + 1 : ℤ) : ℝ) : ℝ)) : ℂ) = 0
        rw [h]
        push_cast
        ring
      · rfl
    have e2 : fanPoint n q = mk 1 q.1.2 q.2.1 := by
      apply UpperHalfSpace.ext
      · show (((q.1.1 - (n : ℝ) : ℝ)) : ℂ) = 1
        rw [h]
        push_cast
        ring
      · rfl
    unfold fanDev
    rw [hn, e1, e2, zpow_add_one, mul_smul, hg]

/-- The developing map restricted to a subset of the closed triangle over the interval from `n`
to `n + 1` is a homeomorphism onto its image. -/
theorem isEmbedding_domRestrict_fanDev {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : ∀ (t : ℝ) (ht : 0 < t), g • mk 0 t ht = mk 1 t ht) (n : ℤ) {C : Set fan}
    (hC : ∀ q ∈ C, (n : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ n + 1) :
    Topology.IsEmbedding (C.domRestrict (fanDev g)) := by
  have e : C.domRestrict (fanDev g) =
      (fun p : UpperHalfSpace => g ^ n • p) ∘ fanPoint n ∘ (Subtype.val : C → fan) :=
    funext fun q => fanDev_eq hg (hC q q.2).1 (hC q q.2).2
  rw [e]
  exact ((isometry_smul UpperHalfSpace (g ^ n)).isEmbedding.comp (isEmbedding_fanPoint n)).comp
    Topology.IsEmbedding.subtypeVal

/-- The image under the developing map of a subset of the closed triangle over the interval from
`n` to `n + 1`. -/
theorem fanDev_image {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : ∀ (t : ℝ) (ht : 0 < t), g • mk 0 t ht = mk 1 t ht) (n : ℤ) {C : Set fan}
    (hC : ∀ q ∈ C, (n : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ n + 1) :
    fanDev g '' C = (fun p : UpperHalfSpace => g ^ n • p) '' (fanPoint n '' C) := by
  rw [Set.image_image]
  exact Set.image_congr fun q hq => fanDev_eq hg (hC q hq).1 (hC q hq).2

/-- The base point `(1 / 2, 1)` of the fan. -/
noncomputable def fanBase : fan :=
  ⟨(1 / 2, 1), mem_fan_of_one_le le_rfl⟩

/-- The projection of the fan onto the punctured monogon, as a continuous map. -/
noncomputable def fanProj : C(fan, IdealRealization monogonSide) :=
  ⟨fanProjFun, continuous_fanProjFun⟩

/-- The projection of the fan onto the punctured monogon is a covering map. -/
theorem isCoveringMap_fanProj : IsCoveringMap fanProj :=
  isAddQuotientCoveringMap_fanProjFun.isCoveringMap

/-- Two points of the fan have the same image in the punctured monogon exactly when one is a
translate of the other. -/
theorem fanProj_eq_iff {q₁ q₂ : fan} : fanProj q₁ = fanProj q₂ ↔ ∃ n : ℤ, fanShift n q₂ = q₁ :=
  fanProjFun_eq_iff

/-- The developing map sends every component of the preimage of an edge of the punctured monogon
homeomorphically onto a geodesic line. -/
theorem fanDev_edge {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : ∀ (t : ℝ) (ht : 0 < t), g • mk 0 t ht = mk 1 t ht) (e : Fin 2) (x : fan)
    (hx : x ∈ fanProj ⁻¹' monogonTriangulation.edgeSet e) :
    Topology.IsEmbedding
        ((connectedComponentIn (fanProj ⁻¹' monogonTriangulation.edgeSet e) x).domRestrict
          (fanDev g)) ∧
      IsGeodesicLine (fanDev g '' connectedComponentIn
        (fanProj ⁻¹' monogonTriangulation.edgeSet e) x) := by
  fin_cases e
  · obtain ⟨n, hn⟩ := (fanProjFun_mem_edgeSet_zero_iff x).mp hx
    have e1 : connectedComponentIn (fanProj ⁻¹' monogonTriangulation.edgeSet 0) x =
        {q : fan | q.1.1 = n} := connectedComponentIn_edge_zero hn
    have hC : ∀ q ∈ {q : fan | q.1.1 = n}, (n : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ n + 1 := by
      intro q hq
      have hq' : q.1.1 = n := hq
      exact ⟨hq'.ge, by linarith⟩
    show Topology.IsEmbedding ((connectedComponentIn
      (fanProj ⁻¹' monogonTriangulation.edgeSet 0) x).domRestrict (fanDev g)) ∧
      IsGeodesicLine (fanDev g '' connectedComponentIn
        (fanProj ⁻¹' monogonTriangulation.edgeSet 0) x)
    rw [e1, fanDev_image hg n hC, fanPoint_image_line]
    exact ⟨isEmbedding_domRestrict_fanDev hg n hC,
      isGeodesicLine_image_smul _ (Or.inl ⟨0, rfl⟩)⟩
  · obtain ⟨n, hn⟩ := (fanProjFun_mem_edgeSet_one_iff x).mp hx
    have e1 : connectedComponentIn (fanProj ⁻¹' monogonTriangulation.edgeSet 1) x =
        {q : fan | (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2} :=
      connectedComponentIn_edge_one hn
    have hC : ∀ q ∈ {q : fan | (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2},
        (n : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ n + 1 := by
      intro q hq
      have hq' : (q.1.1 - n) * (n + 1 - q.1.1) = q.1.2 * q.1.2 := hq
      have hpos : 0 < (q.1.1 - n) * (n + 1 - q.1.1) := by
        rw [hq']
        exact mul_pos q.2.1 q.2.1
      obtain ⟨h1, h2⟩ := pos_of_mul_pos_of_add_eq_one hpos (by ring)
      exact ⟨by linarith, by linarith⟩
    show Topology.IsEmbedding ((connectedComponentIn
      (fanProj ⁻¹' monogonTriangulation.edgeSet 1) x).domRestrict (fanDev g)) ∧
      IsGeodesicLine (fanDev g '' connectedComponentIn
        (fanProj ⁻¹' monogonTriangulation.edgeSet 1) x)
    rw [e1, fanDev_image hg n hC, fanPoint_image_arc]
    exact ⟨isEmbedding_domRestrict_fanDev hg n hC,
      isGeodesicLine_image_smul _ isGeodesicLine_halfCircle_zero_one⟩

/-- The closure of the component of a point in the complement of the preimage of the edges is the
closed triangle of the fan over the interval between two consecutive integers that contains
it. -/
theorem closure_connectedComponentIn_face {x : fan}
    (hx : x ∈ (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ) :
    closure (connectedComponentIn (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ x) =
      {q : fan | ((⌊x.1.1⌋ : ℤ) : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ (⌊x.1.1⌋ : ℤ) + 1} := by
  rw [← closure_fan_open]
  exact congrArg closure (connectedComponentIn_face hx)

/-- The developing map sends the closure of every component of the complement of the preimage of
the edges homeomorphically onto an ideal triangle. -/
theorem fanDev_face {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : ∀ (t : ℝ) (ht : 0 < t), g • mk 0 t ht = mk 1 t ht) (x : fan)
    (hx : x ∈ (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ) :
    Topology.IsEmbedding
        ((closure (connectedComponentIn
          (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ x)).domRestrict (fanDev g)) ∧
      IsIdealTriangle (fanDev g '' closure (connectedComponentIn
        (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ x)) := by
  have hC : ∀ q ∈ {q : fan | ((⌊x.1.1⌋ : ℤ) : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ (⌊x.1.1⌋ : ℤ) + 1},
      ((⌊x.1.1⌋ : ℤ) : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ (⌊x.1.1⌋ : ℤ) + 1 := fun q hq => hq
  rw [closure_connectedComponentIn_face hx, fanDev_image hg _ hC, fanPoint_image_triangle]
  exact ⟨isEmbedding_domRestrict_fanDev hg _ hC, g ^ ⌊x.1.1⌋, rfl⟩

/-- The holonomy of the punctured monogon for a matrix `g`: the homomorphism from its fundamental
group to `SL(2, ℂ)` that sends the class of a loop to `g ^ (-m)`, where the lift of the loop to
the fan starting from the base point ends at the translate of the base point by `m`. -/
noncomputable def monogonHolonomy (g : SpecialLinearGroup (Fin 2) ℂ) :
    FundamentalGroup (IdealRealization monogonSide) (fanProj fanBase) →*
      SpecialLinearGroup (Fin 2) ℂ :=
  (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) g).comp
    (((MulEquiv.inv' (Multiplicative ℤ)).symm.toMonoidHom).comp
      (isAddQuotientCoveringMap_fanProjFun.fundamentalGroupToMulOpposite
        (⟨fanBase, rfl⟩ : fanProjFun ⁻¹' {fanProj fanBase})))

/-- The holonomy of the loop that follows the image of a path `a` of the fan from the base point
to `x` and returns along the image of a path `b` from the base point to `y`, when `x` is the
translate of `y` by `n`: it is `g ^ (-n)`. -/
theorem monogonHolonomy_fromPath (g : SpecialLinearGroup (Fin 2) ℂ) {x y : fan}
    (a : Path fanBase x) (b : Path fanBase y) (h : fanProj x = fanProj y) {n : ℤ}
    (hn : fanShift n y = x) :
    monogonHolonomy g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((a.map fanProj.continuous).cast rfl rfl).trans
        ((b.map fanProj.continuous).symm.cast h rfl)))) = g ^ (-n) := by
  have hp := isAddQuotientCoveringMap_fanProjFun
  set e₀ : fanProjFun ⁻¹' {fanProj fanBase} := ⟨fanBase, rfl⟩ with he₀
  set γ : FundamentalGroup (IdealRealization monogonSide) (fanProj fanBase) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((a.map fanProj.continuous).cast rfl rfl).trans
        ((b.map fanProj.continuous).symm.cast h rfl))) with hγ
  have hmono : hp.isCoveringMap.monodromy γ e₀ = ⟨n +ᵥ fanBase, fanProjFun_vadd n fanBase⟩ := by
    refine hp.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk
      (a.trans (((b.symm).map (continuous_fan_vadd n)).cast hn.symm rfl))) ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    show fanProjFun ((a.trans (((b.symm).map (continuous_fan_vadd n)).cast hn.symm rfl)) t) =
      (((a.map fanProj.continuous).cast rfl rfl).trans
        ((b.map fanProj.continuous).symm.cast h rfl)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rfl
    · exact fanProjFun_vadd n _
  have h1 := hp.unop_fundamentalGroupToMulOpposite_smul (e := e₀) (γ := γ)
  rw [hmono] at h1
  have h2 : Multiplicative.toAdd
      (MulOpposite.unop ((hp.fundamentalGroupToMulOpposite e₀) γ)) = n := by
    have h3 : fanBase.1.1 + ((Multiplicative.toAdd
        (MulOpposite.unop ((hp.fundamentalGroupToMulOpposite e₀) γ)) : ℤ) : ℝ) =
        fanBase.1.1 + n := congrArg (fun q : fan => q.1.1) h1
    exact_mod_cast add_left_cancel h3
  show g ^ (Multiplicative.toAdd ((MulEquiv.inv' (Multiplicative ℤ)).symm
    ((hp.fundamentalGroupToMulOpposite e₀) γ))) = g ^ (-n)
  rw [← h2]
  rfl

/-- The developing map is equivariant for the holonomy: for two points `x`, `y` of the fan over
the same point of the punctured monogon, the image of `y` is the image of `x` under the holonomy
of the loop that follows a path to `x` and returns along a path to `y`. -/
theorem fanDev_equivariant (g : SpecialLinearGroup (Fin 2) ℂ) {x y : fan}
    (a : Path fanBase x) (b : Path fanBase y) (h : fanProj x = fanProj y) :
    fanDev g y = monogonHolonomy g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((a.map fanProj.continuous).cast rfl rfl).trans
        ((b.map fanProj.continuous).symm.cast h rfl)))) • fanDev g x := by
  obtain ⟨n, hn⟩ := fanProj_eq_iff.mp h
  rw [monogonHolonomy_fromPath g a b h hn, ← hn, fanDev_fanShift, ← mul_smul, ← zpow_add,
    neg_add_cancel, zpow_zero, one_smul]

/-- Some loop of the punctured monogon has holonomy `g`: the holonomy is onto the powers of
`g`. -/
theorem exists_monogonHolonomy_eq (g : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ γ, monogonHolonomy g γ = g := by
  have := simplyConnectedSpace_fan
  have h : fanProj (fanShift (-1) fanBase) = fanProj fanBase := fanProjFun_vadd (-1) fanBase
  refine ⟨_, (monogonHolonomy_fromPath g (PathConnectedSpace.somePath fanBase
    (fanShift (-1) fanBase)) (Path.refl fanBase) h (n := -1) rfl).trans ?_⟩
  rw [neg_neg, zpow_one]

/-- The fundamental group of the punctured monogon is infinite cyclic. -/
theorem nonempty_fundamentalGroup_monogon_mulEquiv :
    Nonempty (FundamentalGroup (IdealRealization monogonSide) (fanProj fanBase) ≃*
      Multiplicative ℤ) := by
  have := simplyConnectedSpace_fan
  exact ⟨(isAddQuotientCoveringMap_fanProjFun.fundamentalGroupEquiv
    (⟨fanBase, rfl⟩ : fanProjFun ⁻¹' {fanProj fanBase})).trans MulOpposite.opMulEquiv.symm⟩

/-- The base point of the fan lies on no edge of the lifted triangulation. -/
theorem fanBase_mem_compl_edges :
    fanBase ∈ (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ := by
  rw [show (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ =
    (fanProjFun ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ from rfl, mem_compl_edges_iff]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h1 : (1 / 2 : ℝ) = n := hn
    have h2 : (2 * n : ℝ) = 1 := by linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  · have h1 : ((1 / 2 : ℝ) - n) * (n + 1 - 1 / 2) = 1 * 1 := hn
    nlinarith [sq_nonneg (n : ℝ)]

/-- The face of the lifted triangulation that contains the base point contains two distinct
points of one fibre of the projection: the points at height `1` over `0` and over `1`. -/
theorem exists_ne_mem_closure_face_fanProj_eq :
    ∃ q₁ q₂ : fan, q₁ ≠ q₂ ∧ fanProj q₁ = fanProj q₂ ∧
      q₁ ∈ closure (connectedComponentIn
        (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ fanBase) ∧
      q₂ ∈ closure (connectedComponentIn
        (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ fanBase) := by
  have hfl : ⌊fanBase.1.1⌋ = 0 := by
    show ⌊(1 / 2 : ℝ)⌋ = 0
    norm_num
  refine ⟨⟨(0, 1), mem_fan_of_one_le le_rfl⟩, ⟨(1, 1), mem_fan_of_one_le le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun q : fan => q.1.1) h
    norm_num at h1
  · refine (fanProjFun_vadd 1 ⟨(0, 1), mem_fan_of_one_le le_rfl⟩).symm.trans ?_
    congr 1
    exact Subtype.ext (Prod.ext (by show (0 : ℝ) + ((1 : ℤ) : ℝ) = 1; simp) rfl)
  · rw [closure_connectedComponentIn_face fanBase_mem_compl_edges, hfl]
    show ((0 : ℤ) : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ ((0 : ℤ) : ℝ) + 1
    norm_num
  · rw [closure_connectedComponentIn_face fanBase_mem_compl_edges, hfl]
    show ((0 : ℤ) : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ ((0 : ℤ) : ℝ) + 1
    norm_num

/-- The matrix `!![u, conj u; 0, conj u]` of `SL(2, ℂ)`, for a complex number `u` of modulus
`1`.  It acts on the boundary plane by `z ↦ u² z + 1`: the translation by `1` followed by the
rotation of angle the argument of `u²` about the vertical line over `1`. -/
def bendMatrix (u : ℂ) (hu : Complex.normSq u = 1) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![u, conj u; 0, conj u], by
    rw [det_fin_two_of, mul_zero, sub_zero, Complex.mul_conj, hu]
    simp⟩

/-- The matrix `bendMatrix u` sends the vertical line over `0` to the vertical line over `1`,
height for height. -/
theorem bendMatrix_smul (u : ℂ) (hu : Complex.normSq u = 1) (t : ℝ) (ht : 0 < t) :
    bendMatrix u hu • mk 0 t ht = mk 1 t ht := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hc : conj u ≠ 0 := (map_ne_zero _).mpr hu0
  apply UpperHalfSpace.ext
  · rw [smul_z_of_lower_left_eq_zero _ (by simp [bendMatrix]), mk_z, mk_z]
    simp [bendMatrix, hc]
  · rw [smul_t_of_lower_left_eq_zero _ (by simp [bendMatrix]), mk_t, mk_t]
    simp [bendMatrix, Complex.normSq_conj, hu]

/-- The matrix `bendMatrix u` acts on the upper half-space by `z ↦ u² z + 1` at every height. -/
theorem bendMatrix_smul_coords (u : ℂ) (hu : Complex.normSq u = 1) (p : UpperHalfSpace) :
    (bendMatrix u hu • p).z = u ^ 2 * p.z + 1 ∧ (bendMatrix u hu • p).t = p.t := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hc : conj u ≠ 0 := (map_ne_zero _).mpr hu0
  have huc : u * conj u = 1 := by
    rw [Complex.mul_conj, hu]
    simp
  constructor
  · rw [smul_z_of_lower_left_eq_zero _ (by simp [bendMatrix])]
    simp only [bendMatrix, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    rw [div_eq_iff hc]
    linear_combination (-(u * p.z)) * huc
  · rw [smul_t_of_lower_left_eq_zero _ (by simp [bendMatrix])]
    simp [bendMatrix, Complex.normSq_conj, hu]

/-- The trace of `bendMatrix u` is twice the real part of `u`. -/
theorem trace_bendMatrix (u : ℂ) (hu : Complex.normSq u = 1) :
    Matrix.trace (bendMatrix u hu).1 = 2 * (u.re : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [bendMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [Complex.add_conj]
  push_cast
  ring

section Covers

open Set

section Transport

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- A homeomorphism carries connected components to connected components: the component of `y`
in the preimage of `s` is the preimage of the component of the image of `y` in `s`. -/
theorem connectedComponentIn_preimage_homeomorph (φ : X' ≃ₜ X) (s : Set X) (y : X') :
    connectedComponentIn (φ ⁻¹' s) y = φ ⁻¹' connectedComponentIn s (φ y) := by
  by_cases hy : φ y ∈ s
  · have h := φ.symm.image_connectedComponentIn hy
    rw [φ.symm_apply_apply, φ.symm.image_eq_preimage_symm, φ.symm.image_eq_preimage_symm] at h
    exact h.symm
  · rw [connectedComponentIn_eq_empty hy, connectedComponentIn_eq_empty (by exact hy),
      preimage_empty]

/-- The restriction of a map composed with a homeomorphism to the preimage of a set is an
embedding as soon as the restriction of the map to the set is. -/
theorem isEmbedding_domRestrict_comp_homeomorph [TopologicalSpace Y] (φ : X' ≃ₜ X) (C : Set X)
    (f : X → Y) (h : IsEmbedding (C.domRestrict f)) :
    IsEmbedding ((φ ⁻¹' C).domRestrict (f ∘ φ)) :=
  h.comp (φ.isEmbedding.restrictPreimage C)

/-- The image of the preimage of a set under a map composed with a homeomorphism is the image of
the set under the map. -/
theorem image_comp_preimage_homeomorph (φ : X' ≃ₜ X) (C : Set X) (f : X → Y) :
    (f ∘ φ) '' (φ ⁻¹' C) = f '' C := by
  rw [image_comp, image_preimage_eq _ φ.surjective]

end Transport

section LocallyPathConnected

variable {F E : Type*}

/-- The space obtained by gluing ideal triangles along sides is locally path-connected. -/
theorem locallyPathConnectedSpace_idealRealization (side : F → Fin 3 → E) :
    LocallyPathConnectedSpace (IdealRealization side) := by
  have : LocallyPathConnectedSpace idealTriangle := convex_idealTriangle.locallyPathConnectedSpace
  exact (isQuotientMap_quot_mk (r := SideGlued side)).locallyPathConnectedSpace

/-- A space with an ideal triangulation is locally path-connected. -/
theorem locallyPathConnectedSpace_of_idealTriangulation {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) : LocallyPathConnectedSpace S := by
  have := locallyPathConnectedSpace_idealRealization T.side
  exact T.toHomeomorph.isQuotientMap.locallyPathConnectedSpace

end LocallyPathConnected

/-- On every universal cover of the punctured monogon some face of the lifted triangulation
contains two distinct points of one fibre in its closure. -/
theorem exists_ne_mem_closure_face_of_isCoveringMap {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] (p : C(X, IdealRealization monogonSide)) (hp : IsCoveringMap p)
    (x₀' : X) (h₀ : p x₀' = fanProj fanBase) :
    ∃ x q₁ q₂ : X, x ∈ (p ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ ∧ q₁ ≠ q₂ ∧ p q₁ = p q₂ ∧
      q₁ ∈ closure (connectedComponentIn (p ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ x) ∧
      q₂ ∈ closure (connectedComponentIn (p ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ x) := by
  have := locallyPathConnectedSpace_idealRealization monogonSide
  have := hp.locallyPathConnectedSpace
  have := isCoveringMap_fanProj.locallyPathConnectedSpace
  have := simplyConnectedSpace_fan
  obtain ⟨φ, hφ, hφ₀⟩ :=
    hp.exists_homeomorph_of_simplyConnected isCoveringMap_fanProj x₀' fanBase h₀
  have hφ' : ∀ y, fanProj (φ y) = p y := fun y => congrFun hφ y
  obtain ⟨q₁, q₂, hne, hpq, hm₁, hm₂⟩ := exists_ne_mem_closure_face_fanProj_eq
  have hset : (p ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ =
      φ ⁻¹' (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_preimage, hφ']
  have hcl : closure (connectedComponentIn (p ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ x₀') =
      φ ⁻¹' closure (connectedComponentIn
        (fanProj ⁻¹' ⋃ e, monogonTriangulation.edgeSet e)ᶜ fanBase) := by
    rw [hset, connectedComponentIn_preimage_homeomorph, hφ₀, φ.preimage_closure]
  refine ⟨x₀', φ.symm q₁, φ.symm q₂, ?_, fun h => hne (φ.symm.injective h), ?_, ?_, ?_⟩
  · rw [hset, mem_preimage, hφ₀]
    exact fanBase_mem_compl_edges
  · rw [← hφ', ← hφ', φ.apply_symm_apply, φ.apply_symm_apply]
    exact hpq
  · rw [hcl, mem_preimage, φ.apply_symm_apply]
    exact hm₁
  · rw [hcl, mem_preimage, φ.apply_symm_apply]
    exact hm₂

/-- The integral powers of `bendMatrix 1` are the matrices `!![1, n; 0, 1]`. -/
theorem bendMatrix_one_zpow (h : Complex.normSq 1 = 1) (n : ℤ) :
    ((bendMatrix 1 h) ^ n).1 = !![1, (n : ℂ); 0, 1] := by
  have hb : (bendMatrix 1 h).1 = !![1, 1; 0, 1] := by simp [bendMatrix]
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [zpow_add_one, SpecialLinearGroup.coe_mul, ih, hb]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  | pred n ih =>
    rw [zpow_sub_one, SpecialLinearGroup.coe_mul, ih, SpecialLinearGroup.coe_inv, hb,
      adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

/-- The holonomy of the punctured monogon for the matrix `bendMatrix 1` takes values of trace
`2`: its character is the character of the trivial homomorphism. -/
theorem trace_monogonHolonomy_bendMatrix_one (h : Complex.normSq 1 = 1)
    (γ : FundamentalGroup (IdealRealization monogonSide) (fanProj fanBase)) :
    Matrix.trace (monogonHolonomy (bendMatrix 1 h) γ).1 = 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, monogonHolonomy (bendMatrix 1 h) γ = (bendMatrix 1 h) ^ n := ⟨_, rfl⟩
  rw [hn, bendMatrix_one_zpow, Matrix.trace_fin_two_of]
  norm_num

end Covers

section Sphere

open scoped MatrixGroups UpperHalfPlane
open FareySet.Modular (sanov mem_sanov translation translation_mem)

/-! ### The level two group on the upper half-plane -/

/-- The squared modulus of the denominator `c z + d` of a Möbius transformation. -/
theorem normSq_denom (c d : ℤ) (z : ℍ) :
    Complex.normSq ((c : ℂ) * z + d) = (c * z.re + d) ^ 2 + (c * z.im) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-- The height of the image of a point under a matrix of the modular group. -/
theorem im_smul (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im = z.im / ((γ 1 0 * z.re + γ 1 1) ^ 2 + (γ 1 0 * z.im) ^ 2) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, normSq_denom]

/-- The denominator of a Möbius transformation does not vanish on the upper half-plane. -/
theorem denom_pos (γ : SL(2, ℤ)) (z : ℍ) :
    0 < ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 + (γ 1 0 * z.im) ^ 2 := by
  have h := (γ • z).im_pos
  rw [im_smul] at h
  by_contra hcon
  have h0 : ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 + (γ 1 0 * z.im) ^ 2 = 0 :=
    le_antisymm (not_lt.mp hcon) (by positivity)
  rw [h0, div_zero] at h
  exact lt_irrefl _ h

/-- The abscissa of the image of a point under a matrix of the modular group. -/
theorem re_smul (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).re = ((γ 0 0 * z.re + γ 0 1) * (γ 1 0 * z.re + γ 1 1) + γ 0 0 * γ 1 0 * z.im ^ 2) /
      ((γ 1 0 * z.re + γ 1 1) ^ 2 + (γ 1 0 * z.im) ^ 2) := by
  have h := UpperHalfPlane.specialLinearGroup_apply γ z
  have h2 : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [h]
    simp
  have h3 : (γ • z).re = ((γ • z : ℍ) : ℂ).re := rfl
  rw [h3, h2, Complex.div_re, normSq_denom]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-- The fundamental quadrilateral of the level two group: the points `z` of the upper half-plane
with `|Re z| ≤ 1` that lie on or outside the two half-circles with diameters `[-1, 0]` and
`[0, 1]`.  It is the union of the ideal triangles with vertices `-1, 0, ∞` and `0, 1, ∞`. -/
def sphereDomain : Set ℍ :=
  {z | |z.re| ≤ 1 ∧ |z.re| ≤ z.re ^ 2 + z.im ^ 2}

/-- On the fundamental quadrilateral the denominator `c z + d` of a matrix of the level two group
has modulus at least `1`: the points of the quadrilateral are the highest points of their
orbits. -/
theorem one_le_denom_of_mem {z : ℍ} (hz : z ∈ sphereDomain) {c d : ℤ} (hc : (2 : ℤ) ∣ c)
    (hd : ¬ (2 : ℤ) ∣ d) : 1 ≤ ((c : ℝ) * z.re + d) ^ 2 + (c * z.im) ^ 2 := by
  obtain ⟨h1, h2⟩ := hz
  have hu0 : 0 ≤ |z.re| := abs_nonneg _
  have hD : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h0 : d ≠ 0 := by
      rintro rfl
      exact hd (dvd_zero 2)
    have h3 : (1 : ℤ) ≤ d ^ 2 := by
      have := Int.one_le_abs h0
      nlinarith [sq_abs d]
    exact_mod_cast h3
  have hCD : (1 : ℝ) ≤ (|(c : ℝ)| - |(d : ℝ)|) ^ 2 := by
    have hne : |c| ≠ |d| := by
      intro h
      rcases abs_eq_abs.mp h with h | h
      · exact hd (h ▸ hc)
      · exact hd ((dvd_neg).mp (h ▸ hc))
    have h3 : (1 : ℤ) ≤ (|c| - |d|) ^ 2 := by
      have := Int.one_le_abs (sub_ne_zero.mpr hne)
      nlinarith [sq_abs (|c| - |d|)]
    exact_mod_cast h3
  have hcross : -(|(c : ℝ)| * |(d : ℝ)| * |z.re|) ≤ c * d * z.re := by
    have := neg_abs_le (c * d * z.re : ℝ)
    rwa [abs_mul, abs_mul] at this
  have hc2 : (c : ℝ) ^ 2 = |(c : ℝ)| ^ 2 := (sq_abs _).symm
  have hd2 : (d : ℝ) ^ 2 = |(d : ℝ)| ^ 2 := (sq_abs _).symm
  have t1 := mul_nonneg (sq_nonneg |(c : ℝ)|) (sub_nonneg.mpr h2)
  have t3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hD)
  have t4 := mul_nonneg hu0 (sub_nonneg.mpr hCD)
  nlinarith [t1, t3, t4, hcross, hc2, hd2]

/-- The matrices of the level two group whose denominator has modulus `1` at a point of the
fundamental quadrilateral: the translations, and two families that occur only on the two
half-circles. -/
theorem denom_eq_one_cases {z : ℍ} (hz : z ∈ sphereDomain) {c d : ℤ} (hc : (2 : ℤ) ∣ c)
    (hd : (4 : ℤ) ∣ d - 1) (h : ((c : ℝ) * z.re + d) ^ 2 + (c * z.im) ^ 2 = 1) :
    (c = 0 ∧ d = 1) ∨ (c = 2 ∧ d = 1 ∧ z.re < 0 ∧ z.re ^ 2 + z.im ^ 2 = -z.re) ∨
      (c = -2 ∧ d = 1 ∧ 0 < z.re ∧ z.re ^ 2 + z.im ^ 2 = z.re) := by
  obtain ⟨h1, h2⟩ := hz
  have hy := z.im_pos
  have hu0 : 0 ≤ |z.re| := abs_nonneg _
  have hd1 : d = 1 ∨ d = -1 → d = 1 := by
    rintro (h | h)
    · exact h
    · rw [h] at hd
      omega
  have hdodd : ¬ (2 : ℤ) ∣ d := by
    intro h2d
    omega
  have hD : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h0 : d ≠ 0 := by
      rintro rfl
      exact hdodd (dvd_zero 2)
    have h3 : (1 : ℤ) ≤ d ^ 2 := by
      have := Int.one_le_abs h0
      nlinarith [sq_abs d]
    exact_mod_cast h3
  have hCD : (1 : ℝ) ≤ (|(c : ℝ)| - |(d : ℝ)|) ^ 2 := by
    have hne : |c| ≠ |d| := by
      intro h
      rcases abs_eq_abs.mp h with h | h
      · exact hdodd (h ▸ hc)
      · exact hdodd ((dvd_neg).mp (h ▸ hc))
    have h3 : (1 : ℤ) ≤ (|c| - |d|) ^ 2 := by
      have := Int.one_le_abs (sub_ne_zero.mpr hne)
      nlinarith [sq_abs (|c| - |d|)]
    exact_mod_cast h3
  have hcross : -(|(c : ℝ)| * |(d : ℝ)| * |z.re|) ≤ c * d * z.re := by
    have := neg_abs_le (c * d * z.re : ℝ)
    rwa [abs_mul, abs_mul] at this
  have hc2 : (c : ℝ) ^ 2 = |(c : ℝ)| ^ 2 := (sq_abs _).symm
  have hd2 : (d : ℝ) ^ 2 = |(d : ℝ)| ^ 2 := (sq_abs _).symm
  have t1 := mul_nonneg (sq_nonneg |(c : ℝ)|) (sub_nonneg.mpr h2)
  have t3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hD)
  have t4 := mul_nonneg hu0 (sub_nonneg.mpr hCD)
  have e1 : |(c : ℝ)| ^ 2 * (z.re ^ 2 + z.im ^ 2 - |z.re|) = 0 := by nlinarith
  have e2 : (c : ℝ) * d * z.re = -(|(c : ℝ)| * |(d : ℝ)| * |z.re|) := by nlinarith
  have e3 : (1 - |z.re|) * ((d : ℝ) ^ 2 - 1) = 0 := by nlinarith
  have e4 : |z.re| * ((|(c : ℝ)| - |(d : ℝ)|) ^ 2 - 1) = 0 := by nlinarith
  by_cases hc0 : c = 0
  · left
    refine ⟨hc0, hd1 ?_⟩
    rw [hc0] at h
    have h3 : (d : ℝ) ^ 2 = 1 := by
      simpa using h
    have h4 : d ^ 2 = 1 := by exact_mod_cast h3
    have h5 : (d - 1) * (d + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · left; omega
    · right; omega
  · right
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
    have hC : 0 < |(c : ℝ)| := abs_pos.mpr hcR
    have hsum : z.re ^ 2 + z.im ^ 2 = |z.re| := by
      rcases mul_eq_zero.mp e1 with h3 | h3
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h3) hC.ne'
      · linarith
    have hupos : 0 < |z.re| := by
      rw [← hsum]
      positivity
    have hult : |z.re| < 1 := by
      refine lt_of_le_of_ne h1 fun h3 => ?_
      have h4 : z.re ^ 2 = 1 := by
        rw [← sq_abs, h3]
        norm_num
      nlinarith
    have hd3 : (d : ℝ) ^ 2 = 1 := by
      rcases mul_eq_zero.mp e3 with h3 | h3
      · linarith
      · linarith
    have hd4 : d = 1 := by
      apply hd1
      have h4 : d ^ 2 = 1 := by exact_mod_cast hd3
      have h5 : (d - 1) * (d + 1) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp h5 with h6 | h6
      · left; omega
      · right; omega
    have hDabs : |(d : ℝ)| = 1 := by
      rw [hd4]
      simp
    have hCabs : |(c : ℝ)| = 2 := by
      rcases mul_eq_zero.mp e4 with h3 | h3
      · exact absurd h3 hupos.ne'
      · rw [hDabs] at h3
        have h4 : |(c : ℝ)| * (|(c : ℝ)| - 2) = 0 := by linear_combination h3
        rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 hC.ne'
        · linarith
    rw [hCabs, hDabs, hd4] at e2
    have hc4 : c = 2 ∨ c = -2 := by
      have h3 : (c : ℝ) ^ 2 = 4 := by
        rw [hc2, hCabs]
        norm_num
      have h4 : c ^ 2 = 4 := by exact_mod_cast h3
      have h5 : (c - 2) * (c + 2) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp h5 with h6 | h6
      · left; omega
      · right; omega
    rcases hc4 with h3 | h3
    · left
      rw [h3] at e2
      have h4 : z.re = -|z.re| := by
        push_cast at e2
        linarith
      exact ⟨h3, hd4, by linarith, by linarith⟩
    · right
      rw [h3] at e2
      have h4 : z.re = |z.re| := by
        push_cast at e2
        linarith
      exact ⟨h3, hd4, by linarith, by linarith⟩

/-- The determinant of a matrix of the modular group, in terms of its entries. -/
theorem det_entries (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.det_coe
  rwa [Matrix.det_fin_two] at this

/-- The image of a point under a matrix of the modular group, as a complex number. -/
theorem coe_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp

/-- The level two group acts freely on the upper half-plane: a matrix of the group that fixes a
point is the identity. -/
theorem eq_one_of_smul_eq {γ : SL(2, ℤ)} (hγ : γ ∈ sanov) {z : ℍ} (h : γ • z = z) : γ = 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := mem_sanov.mp hγ
  have hdet := det_entries γ
  have hy := z.im_pos
  have hN := denom_pos γ z
  have hne : ((γ 1 0 : ℂ) * z + γ 1 1) ≠ 0 := by
    intro h0
    have h1 := normSq_denom (γ 1 0) (γ 1 1) z
    rw [h0, map_zero] at h1
    linarith
  have h1 : ((γ 0 0 : ℂ) * z + γ 0 1) = z * ((γ 1 0 : ℂ) * z + γ 1 1) := by
    have h2 := coe_smul_eq γ z
    rw [h, eq_div_iff hne] at h2
    exact h2.symm
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul,
    sub_zero, add_zero] at hre him
  -- `him : a y = x (c y) + y (c x + d)`, `hre : a x + b = x (c x + d) - y (c y)`
  have h3 : (γ 0 0 : ℝ) - γ 1 1 = 2 * γ 1 0 * z.re := by
    have : z.im * ((γ 0 0 : ℝ) - γ 1 1 - 2 * γ 1 0 * z.re) = 0 := by linarith
    rcases mul_eq_zero.mp this with h4 | h4
    · exact absurd h4 hy.ne'
    · linarith
  by_cases hc0 : γ 1 0 = 0
  · have hdet' : γ 0 0 * γ 1 1 = 1 := by rw [hc0] at hdet; linarith
    have h4 : (γ 0 0 : ℝ) = γ 1 1 := by
      rw [hc0] at h3
      push_cast at h3
      linarith
    have h5 : γ 0 0 = γ 1 1 := by exact_mod_cast h4
    have h6 : γ 1 1 = 1 := by
      rw [h5] at hdet'
      have h7 : (γ 1 1 - 1) * (γ 1 1 + 1) = 0 := by linear_combination hdet'
      rcases mul_eq_zero.mp h7 with h8 | h8
      · omega
      · omega
    have h7 : (γ 0 1 : ℝ) = 0 := by
      rw [hc0, h5, h6] at hre
      push_cast at hre
      linarith
    exact FareySet.Modular.eq_one_of_apply (by omega) (by exact_mod_cast h7) hc0 h6
  · exfalso
    have hcR : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc0
    -- the trace has absolute value less than `2`
    have h4 : ((γ 0 0 : ℝ) + γ 1 1) ^ 2 < 4 := by
      have h5 : (γ 1 0 : ℝ) * (z.re ^ 2 + z.im ^ 2) = -γ 0 1 := by
        linear_combination hre - z.re * h3
      have hdetR : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast hdet
      have h6 : ((γ 0 0 : ℝ) + γ 1 1) ^ 2 - 4 = -(2 * γ 1 0 * z.im) ^ 2 := by
        have e1 : ((γ 0 0 : ℝ) + γ 1 1) ^ 2 - 4 =
            ((γ 0 0 : ℝ) - γ 1 1) ^ 2 + 4 * (γ 0 1 * γ 1 0) := by linear_combination 4 * hdetR
        rw [e1, h3]
        linear_combination (4 * (γ 1 0 : ℝ)) * h5
      have h7 : 0 < (2 * (γ 1 0 : ℝ) * z.im) ^ 2 := by positivity
      linarith
    have h5 : (γ 0 0 + γ 1 1) ^ 2 < 4 := by exact_mod_cast h4
    obtain ⟨k, hk⟩ := ha
    obtain ⟨l, hl⟩ := hd
    have h6 : γ 0 0 + γ 1 1 = 4 * (k + l) + 2 := by omega
    rw [h6] at h5
    rcases le_or_gt 0 (k + l) with h7 | h7
    · nlinarith
    · have h8 : k + l + 1 ≤ 0 := by omega
      nlinarith

/-- The matrix with rows `(1, 0)` and `(2, 1)`, which acts by `z ↦ z / (2 z + 1)`: it fixes the
cusp `0` and exchanges the two half-circles of the fundamental quadrilateral. -/
def parabolicZero : SL(2, ℤ) :=
  ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

/-- The matrix `parabolicZero` belongs to the level two group. -/
theorem parabolicZero_mem : parabolicZero ∈ sanov := by
  rw [mem_sanov]
  simp [parabolicZero]

/-- The translation by `2` of the level two group acts by `z ↦ z + 2`. -/
theorem translation_zpow_smul (n : ℤ) (z : ℍ) :
    (translation ^ n • z).re = z.re + 2 * n ∧ (translation ^ n • z).im = z.im := by
  have e : translation = ModularGroup.T ^ (2 : ℤ) := by
    apply Subtype.ext
    rw [ModularGroup.coe_T_zpow]
    simp [translation]
  rw [e, ← zpow_mul, ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]
  exact ⟨by push_cast; ring, rfl⟩

/-- Two points of the fundamental quadrilateral in the same orbit of the level two group are
equal, or lie on the two vertical sides at the same height, or lie on the two half-circles and
are exchanged by the reflection in the imaginary axis. -/
theorem pairing_of_mem {z : ℍ} (hz : z ∈ sphereDomain) {γ : SL(2, ℤ)} (hγ : γ ∈ sanov)
    (hγz : γ • z ∈ sphereDomain) :
    γ • z = z ∨ (z.re = -1 ∧ (γ • z).re = 1 ∧ (γ • z).im = z.im) ∨
      (z.re = 1 ∧ (γ • z).re = -1 ∧ (γ • z).im = z.im) ∨
      (z.re ≠ 0 ∧ z.re ^ 2 + z.im ^ 2 = |z.re| ∧ (γ • z).re = -z.re ∧ (γ • z).im = z.im) := by
  obtain ⟨ha, hb, hc, hd⟩ := mem_sanov.mp hγ
  have hdet := det_entries γ
  have hy := z.im_pos
  have hdodd : ¬ (2 : ℤ) ∣ γ 1 1 := by
    intro h2d
    omega
  -- the denominator has modulus one
  have hN1 := one_le_denom_of_mem hz hc hdodd
  have hN : ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 + (γ 1 0 * z.im) ^ 2 = 1 := by
    obtain ⟨ha', hb', hc', hd'⟩ := mem_sanov.mp (sanov.inv_mem hγ)
    have hdodd' : ¬ (2 : ℤ) ∣ (γ⁻¹ : SL(2, ℤ)) 1 1 := by
      intro h2d
      omega
    have hN2 := one_le_denom_of_mem hγz hc' hdodd'
    have h1 := im_smul γ⁻¹ (γ • z)
    rw [inv_smul_smul, im_smul γ z] at h1
    have hpos := denom_pos γ z
    have hpos' := denom_pos γ⁻¹ (γ • z)
    rw [im_smul γ z] at hpos' hN2
    set N := ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 + (γ 1 0 * z.im) ^ 2 with hNdef
    set N' := (((γ⁻¹ : SL(2, ℤ)) 1 0 : ℝ) * (γ • z).re + (γ⁻¹ : SL(2, ℤ)) 1 1) ^ 2 +
      (((γ⁻¹ : SL(2, ℤ)) 1 0 : ℝ) * (z.im / N)) ^ 2 with hN'def
    have h2 : z.im * (N * N') = z.im := by
      rw [div_div, eq_div_iff (mul_pos hpos hpos').ne'] at h1
      exact h1
    have h3 : N * N' = 1 := by
      have : z.im * (N * N' - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h4 | h4
      · exact absurd h4 hy.ne'
      · linarith
    nlinarith
  have hre := re_smul γ z
  have him := im_smul γ z
  rw [hN, div_one] at hre him
  have hdetR : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast hdet
  obtain ⟨hb2, hb2'⟩ : ∃ b : ℤ, γ 0 1 = 2 * b := hb
  have hγz1 := hγz.1
  rw [abs_le] at hγz1
  have hz1 := hz.1
  rw [abs_le] at hz1
  rcases denom_eq_one_cases hz hc hd hN with ⟨hc0, hd1⟩ | ⟨hc2, hd1, hx, hs⟩ | ⟨hc2, hd1, hx, hs⟩
  · -- translations
    have ha1 : γ 0 0 = 1 := by
      rw [hc0, hd1] at hdet
      linarith
    rw [hc0, hd1, ha1] at hre
    push_cast at hre
    have hre' : (γ • z).re = z.re + γ 0 1 := by linarith
    have hbR : (γ 0 1 : ℝ) = 2 * (hb2 : ℝ) := by exact_mod_cast hb2'
    have h4 : -1 ≤ hb2 ∧ hb2 ≤ 1 := by
      constructor
      · have : (-2 : ℝ) < 2 * (hb2 : ℝ) + 1 := by linarith
        have : (-2 : ℤ) < 2 * hb2 + 1 := by exact_mod_cast this
        omega
      · have : 2 * (hb2 : ℝ) - 1 < 2 := by linarith
        have : 2 * hb2 - 1 < 2 := by exact_mod_cast this
        omega
    have h5 : hb2 = -1 ∨ hb2 = 0 ∨ hb2 = 1 := by omega
    rcases h5 with h5 | h5 | h5
    · right; right; left
      rw [h5] at hbR
      push_cast at hbR
      exact ⟨by linarith, by linarith, him⟩
    · left
      rw [h5] at hbR
      push_cast at hbR
      apply UpperHalfPlane.ext
      apply Complex.ext
      · show (γ • z).re = z.re
        linarith
      · exact him
    · right; left
      rw [h5] at hbR
      push_cast at hbR
      exact ⟨by linarith, by linarith, him⟩
  · -- the left half-circle
    right; right; right
    have ha1 : γ 0 0 = 1 + 2 * γ 0 1 := by
      rw [hc2, hd1] at hdet
      linarith
    rw [hc2, hd1, ha1] at hre
    push_cast at hre
    have hre' : (γ • z).re = -z.re + γ 0 1 := by
      rw [hre]
      linear_combination (2 + 4 * (γ 0 1 : ℝ)) * hs
    have hbR : (γ 0 1 : ℝ) = 2 * (hb2 : ℝ) := by exact_mod_cast hb2'
    have hx1 : -1 < z.re := by nlinarith
    have h4 : hb2 = 0 := by
      have h5 : (-2 : ℝ) < 2 * (hb2 : ℝ) := by linarith
      have h6 : 2 * (hb2 : ℝ) < 1 := by linarith
      have h5' : (-2 : ℤ) < 2 * hb2 := by exact_mod_cast h5
      have h6' : 2 * hb2 < 1 := by exact_mod_cast h6
      omega
    rw [h4] at hbR
    push_cast at hbR
    refine ⟨hx.ne, ?_, by linarith, him⟩
    rw [abs_of_neg hx]
    exact hs
  · -- the right half-circle
    right; right; right
    have ha1 : γ 0 0 = 1 - 2 * γ 0 1 := by
      rw [hc2, hd1] at hdet
      linarith
    rw [hc2, hd1, ha1] at hre
    push_cast at hre
    have hre' : (γ • z).re = -z.re + γ 0 1 := by
      rw [hre]
      linear_combination (-2 + 4 * (γ 0 1 : ℝ)) * hs
    have hbR : (γ 0 1 : ℝ) = 2 * (hb2 : ℝ) := by exact_mod_cast hb2'
    have hx1 : z.re < 1 := by nlinarith
    have h4 : hb2 = 0 := by
      have h5 : (-1 : ℝ) < 2 * (hb2 : ℝ) := by linarith
      have h6 : 2 * (hb2 : ℝ) < 2 := by linarith
      have h5' : (-1 : ℤ) < 2 * hb2 := by exact_mod_cast h5
      have h6' : 2 * hb2 < 2 := by exact_mod_cast h6
      omega
    rw [h4] at hbR
    push_cast at hbR
    refine ⟨hx.ne', ?_, by linarith, him⟩
    rw [abs_of_pos hx]
    exact hs

/-- The points of the fundamental quadrilateral are the highest points of their orbits under the
level two group. -/
theorem im_smul_le_of_mem {z : ℍ} (hz : z ∈ sphereDomain) {γ : SL(2, ℤ)} (hγ : γ ∈ sanov) :
    (γ • z).im ≤ z.im := by
  obtain ⟨-, -, hc, hd⟩ := mem_sanov.mp hγ
  have hdodd : ¬ (2 : ℤ) ∣ γ 1 1 := by
    intro h2d
    omega
  rw [im_smul]
  exact div_le_self z.im_pos.le (one_le_denom_of_mem hz hc hdodd)

/-- The entries of the second row of the inverse of `parabolicZero`. -/
theorem parabolicZero_inv_apply :
    (parabolicZero⁻¹ : SL(2, ℤ)) 1 0 = -2 ∧ (parabolicZero⁻¹ : SL(2, ℤ)) 1 1 = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [parabolicZero]

/-- Every orbit of the level two group meets the fundamental quadrilateral: a point of maximal
height in the orbit, translated so that its abscissa lies between `-1` and `1`, is on or outside
the two half-circles, since otherwise `z ↦ z / (2 z + 1)` or its inverse would raise it. -/
theorem exists_smul_mem_sphereDomain (z : ℍ) : ∃ γ ∈ sanov, γ • z ∈ sphereDomain := by
  obtain ⟨γ₀, hγ₀, hmax⟩ : ∃ γ₀ ∈ sanov, ∀ γ ∈ sanov, (γ • z).im ≤ (γ₀ • z).im := by
    have hfin : {p : Fin 2 → ℤ | Complex.normSq ((p 0 : ℂ) * z + p 1) ≤ 1}.Finite := by
      have h := (ModularGroup.tendsto_normSq_coprime_pair z).eventually
        (Filter.eventually_gt_atTop 1)
      exact (Filter.eventually_cofinite.mp h).subset fun p hp => not_lt.mpr hp
    let S : Set (Fin 2 → ℤ) := {p | (∃ γ ∈ sanov, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 = p) ∧
      Complex.normSq ((p 0 : ℂ) * z + p 1) ≤ 1}
    have hSfin : S.Finite := hfin.subset fun p hp => hp.2
    have hSne : S.Nonempty := by
      refine ⟨(1 : SL(2, ℤ)) 1, ⟨1, sanov.one_mem, rfl⟩, ?_⟩
      simp
    obtain ⟨p₀, ⟨⟨γ₀, hγ₀, hp₀⟩, hp₀1⟩, hmin⟩ :=
      S.exists_min_image (fun p => Complex.normSq ((p 0 : ℂ) * z + p 1)) hSfin hSne
    refine ⟨γ₀, hγ₀, fun γ hγ => ?_⟩
    rw [im_smul, im_smul, ← normSq_denom, ← normSq_denom]
    have hpos : 0 < Complex.normSq ((γ₀ 1 0 : ℂ) * z + γ₀ 1 1) := by
      rw [normSq_denom]
      exact denom_pos γ₀ z
    refine div_le_div_of_nonneg_left z.im_pos.le hpos ?_
    rw [← hp₀] at hp₀1 hmin
    by_cases h1 : Complex.normSq ((γ 1 0 : ℂ) * z + γ 1 1) ≤ 1
    · exact hmin (γ 1) ⟨⟨γ, hγ, rfl⟩, h1⟩
    · exact hp₀1.trans (not_le.mp h1).le
  set n : ℤ := -⌊((γ₀ • z).re + 1) / 2⌋ with hn
  set w := translation ^ n • γ₀ • z with hw
  have hw_re : w.re = (γ₀ • z).re + 2 * n := (translation_zpow_smul n _).1
  have hw_im : w.im = (γ₀ • z).im := (translation_zpow_smul n _).2
  have hmem : translation ^ n * γ₀ ∈ sanov :=
    sanov.mul_mem (sanov.zpow_mem translation_mem n) hγ₀
  refine ⟨translation ^ n * γ₀, hmem, ?_⟩
  rw [mul_smul]
  show w ∈ sphereDomain
  have h1 : -1 ≤ w.re ∧ w.re < 1 := by
    have hf1 := Int.floor_le (((γ₀ • z).re + 1) / 2)
    have hf2 := Int.lt_floor_add_one (((γ₀ • z).re + 1) / 2)
    rw [hw_re, hn]
    push_cast
    constructor <;> linarith
  have hmaxw : ∀ γ ∈ sanov, (γ • w).im ≤ w.im := by
    intro γ hγ
    have h2 := hmax (γ * (translation ^ n * γ₀)) (sanov.mul_mem hγ hmem)
    rw [mul_smul, mul_smul] at h2
    rw [hw_im]
    exact h2
  have hy := w.im_pos
  refine ⟨abs_le.mpr ⟨h1.1, h1.2.le⟩, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  rcases lt_trichotomy w.re 0 with hx | hx | hx
  · have h2 := hmaxw parabolicZero parabolicZero_mem
    have hpos := denom_pos parabolicZero w
    rw [im_smul, div_le_iff₀ hpos] at h2
    have e1 : ((parabolicZero 1 0 : ℤ) : ℝ) = 2 := by simp [parabolicZero]
    have e2 : ((parabolicZero 1 1 : ℤ) : ℝ) = 1 := by simp [parabolicZero]
    rw [e1, e2] at h2
    rw [abs_of_neg hx] at hcon
    nlinarith
  · rw [hx] at hcon
    simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hcon
    nlinarith
  · have h2 := hmaxw parabolicZero⁻¹ (sanov.inv_mem parabolicZero_mem)
    have hpos := denom_pos parabolicZero⁻¹ w
    rw [im_smul, div_le_iff₀ hpos] at h2
    rw [parabolicZero_inv_apply.1, parabolicZero_inv_apply.2] at h2
    push_cast at h2
    rw [abs_of_pos hx] at hcon
    nlinarith

/-- The level two group acts properly discontinuously on the upper half-plane. -/
instance properlyDiscontinuousSMul_sanov : ProperlyDiscontinuousSMul sanov ℍ where
  finite_disjoint_inter_image {K L} hK hL := by
    have h := properlyDiscontinuousSL2ZRange.finite_disjoint_inter_image hK hL
    let φ : sanov → (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range :=
      fun γ => ⟨Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)), ⟨_, rfl⟩⟩
    have hφ : Function.Injective φ := by
      intro γ γ' hγ
      have h1 : Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
          Matrix.SpecialLinearGroup.mapGL ℝ (γ' : SL(2, ℤ)) := congrArg Subtype.val hγ
      exact Subtype.ext (Matrix.SpecialLinearGroup.mapGL_injective h1)
    exact (h.preimage hφ.injOn).subset fun γ hγ => hγ

/-- The level two group acts on the upper half-plane by homeomorphisms. -/
instance continuousConstSMul_sanov : ContinuousConstSMul sanov ℍ where
  continuous_const_smul γ :=
    continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)))

/-- The level two group acts freely on the upper half-plane. -/
instance isCancelSMul_sanov : IsCancelSMul sanov ℍ :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ _ h => Subtype.ext (eq_one_of_smul_eq γ.2 h)

/-- The height of the image of a point under a matrix of the modular group is at most the
height of the point or its inverse. -/
theorem im_smul_le_max (γ : SL(2, ℤ)) (z : ℍ) : (γ • z).im ≤ max z.im (1 / z.im) := by
  have hy := z.im_pos
  have hpos := denom_pos γ z
  rw [im_smul]
  by_cases hc : γ 1 0 = 0
  · have hdet := det_entries γ
    rw [hc] at hdet
    have hd : (1 : ℤ) ≤ γ 1 1 ^ 2 := by
      have h0 : γ 1 1 ≠ 0 := by
        intro h0
        rw [h0] at hdet
        simp at hdet
      have := Int.one_le_abs h0
      nlinarith [sq_abs (γ 1 1)]
    have hd' : (1 : ℝ) ≤ (γ 1 1 : ℝ) ^ 2 := by exact_mod_cast hd
    refine le_max_of_le_left (div_le_self hy.le ?_)
    rw [hc]
    push_cast
    nlinarith
  · have hc1 : (1 : ℤ) ≤ γ 1 0 ^ 2 := by
      have := Int.one_le_abs hc
      nlinarith [sq_abs (γ 1 0)]
    have hc1' : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by exact_mod_cast hc1
    refine le_max_of_le_right ?_
    rw [div_le_div_iff₀ hpos hy]
    nlinarith [sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1), mul_pos hy hy]

/-- Only finitely many matrices of the level two group move a point of a given compact set into
the fundamental quadrilateral: the translates of the quadrilateral form a locally finite family. -/
theorem finite_setOf_smul_mem_sphereDomain {K : Set ℍ} (hK : IsCompact K) :
    {γ : sanov | ∃ w ∈ K, γ • w ∈ sphereDomain}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨w₁, hw₁, hmin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨w₂, hw₂, hmax⟩ := hK.exists_isMaxOn hne UpperHalfPlane.continuous_im.continuousOn
  have hm := w₁.im_pos
  let L : Set ℍ := {z | |z.re| ≤ 1 ∧ w₁.im ≤ z.im ∧ z.im ≤ max w₂.im (1 / w₁.im)}
  have hL : IsCompact L := by
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
    have e : (UpperHalfPlane.coe '' L : Set ℂ) =
        Set.Icc (-1) 1 ×ℂ Set.Icc w₁.im (max w₂.im (1 / w₁.im)) := by
      ext u
      rw [Complex.mem_reProdIm]
      constructor
      · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨abs_le.mp h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨u, lt_of_lt_of_le hm h2⟩, ⟨abs_le.mpr h1, h2, h3⟩, rfl⟩
    rw [e]
    exact isCompact_Icc.reProdIm isCompact_Icc
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := sanov) hK hL).subset ?_
  rintro γ ⟨w, hw, hγw⟩
  refine ⟨γ • w, ⟨w, hw, rfl⟩, hγw.1, ?_, ?_⟩
  · have h1 := im_smul_le_of_mem hγw (sanov.inv_mem γ.2)
    have h2 : (γ : SL(2, ℤ))⁻¹ • γ • w = w := inv_smul_smul (γ : SL(2, ℤ)) w
    rw [h2] at h1
    exact (isMinOn_iff.mp hmin w hw).trans h1
  · refine (im_smul_le_max (γ : SL(2, ℤ)) w).trans (max_le_max (isMaxOn_iff.mp hmax w hw) ?_)
    exact one_div_le_one_div_of_le hm (isMinOn_iff.mp hmin w hw)

/-! ### The sphere with three punctures -/

/-- The side labelling of the sphere with three punctures: two triangles, the side `k` of the
first and the side `-k` of the second carrying the edge `k`. -/
def sphereSide : Fin 2 → Fin 3 → Fin 3 :=
  fun f k => if f = 0 then k else -k

/-- In the side labelling of the sphere with three punctures no edge is a side three times. -/
theorem sideLeTwo_sphereSide : SideLeTwo sphereSide := by
  unfold SideLeTwo sphereSide
  decide

/-- In the side labelling of the sphere with three punctures every edge is a side. -/
theorem sphereSide_surjective (e : Fin 3) : ∃ f k, sphereSide f k = e :=
  ⟨0, e, rfl⟩

/-- The ideal triangulation of the sphere with three punctures by two triangles. -/
def sphereTriangulation : IdealTriangulation (IdealRealization sphereSide) (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide sphereSide sphereSide_surjective sideLeTwo_sphereSide

/-- The point of the upper half-space over a point of the upper half-plane: the upper half-plane
is the vertical half-plane over the real axis. -/
noncomputable def verticalPlane (z : ℍ) : UpperHalfSpace :=
  mk (z.re : ℂ) z.im z.im_pos

/-- The map `verticalPlane` is continuous. -/
theorem continuous_verticalPlane : Continuous verticalPlane := by
  rw [isOpenEmbedding_coords.isInducing.continuous_iff]
  exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_re).prodMk
    UpperHalfPlane.continuous_im

/-- The map `verticalPlane` is a homeomorphism of the upper half-plane onto its image. -/
theorem isEmbedding_verticalPlane : Topology.IsEmbedding verticalPlane := by
  have hg : Continuous fun p : UpperHalfSpace => ((p.z.re : ℂ) + p.t * Complex.I) :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_z)).add
      ((Complex.continuous_ofReal.comp continuous_t).mul continuous_const)
  refine Topology.IsEmbedding.of_comp continuous_verticalPlane hg ?_
  have e : (fun p : UpperHalfSpace => ((p.z.re : ℂ) + p.t * Complex.I)) ∘ verticalPlane =
      UpperHalfPlane.coe := by
    funext z
    apply Complex.ext <;> simp [verticalPlane]
  rw [e]
  exact UpperHalfPlane.isEmbedding_coe

/-- The two tiles of the fundamental quadrilateral: the tile `i` is the ideal triangle with
vertices `-i`, `1 - i` and `∞`. -/
def sphereTile (i : Fin 2) : Set ℍ :=
  {z | 0 ≤ z.re + (i : ℕ) ∧ z.re + (i : ℕ) ≤ 1 ∧
    (z.re + (i : ℕ)) * (1 - (z.re + (i : ℕ))) ≤ z.im * z.im}

/-- The point of the upper half-space over `z + i`, for a point `z` of the upper half-plane. -/
noncomputable def tilePoint (i : Fin 2) (z : ℍ) : UpperHalfSpace :=
  mk ((z.re + (i : ℕ) : ℝ) : ℂ) z.im z.im_pos

/-- The map `tilePoint i` is continuous. -/
theorem continuous_tilePoint (i : Fin 2) : Continuous (tilePoint i) := by
  rw [isOpenEmbedding_coords.isInducing.continuous_iff]
  exact (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_re.add continuous_const)).prodMk
    UpperHalfPlane.continuous_im

/-- On the tile `i` the point `tilePoint i z` lies in the ideal triangle with vertices `0`, `1`,
`∞`. -/
theorem tilePoint_mem {i : Fin 2} {z : ℍ} (hz : z ∈ sphereTile i) :
    tilePoint i z ∈ {p : UpperHalfSpace | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧
      p.z.re * (1 - p.z.re) ≤ p.t * p.t} := by
  obtain ⟨h1, h2, h3⟩ := hz
  simp only [tilePoint, Set.mem_ofPred_eq, mk_z, mk_t, Complex.ofReal_im, Complex.ofReal_re,
    true_and]
  exact ⟨h1, h2, h3⟩

/-- The barycentric coordinates of a point of the tile `i`. -/
noncomputable def tileCoord (i : Fin 2) (z : ℍ) (hz : z ∈ sphereTile i) : idealTriangle :=
  ⟨triangleChartInv (tilePoint i z), triangleChartInv_mem (tilePoint_mem hz)⟩

/-- The coordinates of a point of a tile depend only on the point. -/
theorem tileCoord_congr {i : Fin 2} {z w : ℍ} (h : z = w) (hz : z ∈ sphereTile i)
    (hw : w ∈ sphereTile i) : tileCoord i z hz = tileCoord i w hw := by
  subst h
  rfl

/-- The chart of the tile `i`: the point of the upper half-plane with given barycentric
coordinates in the ideal triangle with vertices `-i`, `1 - i`, `∞`. -/
noncomputable def tileChart (i : Fin 2) (a : idealTriangle) : ℍ :=
  ⟨⟨(triangleChart a).z.re - (i : ℕ), (triangleChart a).t⟩, (triangleChart a).t_pos⟩

/-- The abscissa of a point of the chart of a tile. -/
theorem tileChart_re (i : Fin 2) (a : idealTriangle) :
    (tileChart i a).re = (triangleChart a).z.re - (i : ℕ) :=
  rfl

/-- The height of a point of the chart of a tile. -/
theorem tileChart_im (i : Fin 2) (a : idealTriangle) : (tileChart i a).im = (triangleChart a).t :=
  rfl

/-- The chart of a tile is continuous. -/
theorem continuous_tileChart (i : Fin 2) : Continuous (tileChart i) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have h1 : Continuous fun a : idealTriangle => (triangleChart a).z.re - ((i : ℕ) : ℝ) :=
    (Complex.continuous_re.comp (continuous_z.comp continuous_triangleChart)).sub continuous_const
  have h2 : Continuous fun a : idealTriangle => (triangleChart a).t :=
    continuous_t.comp continuous_triangleChart
  have e : (UpperHalfPlane.coe ∘ tileChart i) = fun a : idealTriangle =>
      (((triangleChart a).z.re - ((i : ℕ) : ℝ) : ℝ) : ℂ) +
        ((triangleChart a).t : ℂ) * Complex.I := by
    funext a
    apply Complex.ext <;> simp [tileChart]
  rw [e]
  exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul
    continuous_const)

/-- The point of the upper half-space over a point of the chart of a tile. -/
theorem tilePoint_tileChart (i : Fin 2) (a : idealTriangle) :
    tilePoint i (tileChart i a) = triangleChart a := by
  have h := Set.mem_range_self (f := triangleChart) a
  rw [range_triangleChart] at h
  apply UpperHalfSpace.ext
  · simp only [tilePoint, mk_z, tileChart_re, sub_add_cancel]
    exact Complex.ext (by simp) (by simp [h.1])
  · rfl

/-- The chart of the tile `i` takes its values in the tile `i`. -/
theorem tileChart_mem (i : Fin 2) (a : idealTriangle) : tileChart i a ∈ sphereTile i := by
  have h := Set.mem_range_self (f := triangleChart) a
  rw [range_triangleChart] at h
  obtain ⟨-, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [tileChart_re, sub_add_cancel]
    exact h2
  · rw [tileChart_re, sub_add_cancel]
    exact h3
  · rw [tileChart_re, tileChart_im, sub_add_cancel]
    exact h4

/-- The coordinates of a point of the chart of a tile. -/
theorem tileCoord_tileChart (i : Fin 2) (a : idealTriangle) (h : tileChart i a ∈ sphereTile i) :
    tileCoord i (tileChart i a) h = a := by
  apply Subtype.ext
  show triangleChartInv (tilePoint i (tileChart i a)) = a.1
  rw [tilePoint_tileChart, triangleChartInv_triangleChart]

/-- The chart of a tile at the coordinates of a point of the tile is that point. -/
theorem tileChart_tileCoord {i : Fin 2} {z : ℍ} (hz : z ∈ sphereTile i) :
    tileChart i (tileCoord i z hz) = z := by
  have h := triangleChart_triangleChartInv (tilePoint_mem hz)
  have h' : triangleChart (tileCoord i z hz) = tilePoint i z := h
  apply UpperHalfPlane.ext
  apply Complex.ext
  · show (triangleChart (tileCoord i z hz)).z.re - (i : ℕ) = z.re
    rw [h']
    simp [tilePoint]
  · show (triangleChart (tileCoord i z hz)).t = z.im
    rw [h']
    rfl

/-- The fundamental quadrilateral is the union of the two tiles. -/
theorem mem_sphereDomain_iff (z : ℍ) : z ∈ sphereDomain ↔ z ∈ sphereTile 0 ∨ z ∈ sphereTile 1 := by
  have hy := z.im_pos
  simp only [sphereDomain, sphereTile, Set.mem_ofPred_eq, Fin.val_zero, Nat.cast_zero, add_zero,
    Fin.val_one, Nat.cast_one]
  constructor
  · rintro ⟨h1, h2⟩
    rw [abs_le] at h1
    rcases le_total 0 z.re with h | h
    · left
      rw [abs_of_nonneg h] at h2
      exact ⟨h, h1.2, by nlinarith⟩
    · right
      rw [abs_of_nonpos h] at h2
      exact ⟨by linarith, by linarith, by nlinarith⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rw [abs_of_nonneg h1]
      exact ⟨h2, by nlinarith⟩
    · rw [abs_of_nonpos (by linarith)]
      exact ⟨by linarith, by nlinarith⟩

/-- The tile `0` is the ideal triangle with vertices `0`, `1`, `∞`. -/
theorem mem_sphereTile_zero (z : ℍ) :
    z ∈ sphereTile 0 ↔ 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.re * (1 - z.re) ≤ z.im * z.im := by
  simp [sphereTile]

/-- The tile `1` is the ideal triangle with vertices `-1`, `0`, `∞`. -/
theorem mem_sphereTile_one (z : ℍ) :
    z ∈ sphereTile 1 ↔ 0 ≤ z.re + 1 ∧ z.re + 1 ≤ 1 ∧
      (z.re + 1) * (1 - (z.re + 1)) ≤ z.im * z.im := by
  simp [sphereTile]

/-- The three barycentric coordinates of a point of a tile. -/
theorem tileCoord_apply (i : Fin 2) (z : ℍ) (hz : z ∈ sphereTile i) :
    (tileCoord i z hz).1 0 = (1 - (z.re + (i : ℕ))) /
        (1 + z.im ^ 2 - (z.re + (i : ℕ)) * (1 - (z.re + (i : ℕ)))) ∧
      (tileCoord i z hz).1 1 = (z.re + (i : ℕ)) /
        (1 + z.im ^ 2 - (z.re + (i : ℕ)) * (1 - (z.re + (i : ℕ)))) ∧
      (tileCoord i z hz).1 2 = 1 - 1 /
        (1 + z.im ^ 2 - (z.re + (i : ℕ)) * (1 - (z.re + (i : ℕ)))) :=
  ⟨rfl, rfl, rfl⟩

/-- A point of both tiles, on the imaginary axis, is glued to itself: its coordinates in the two
tiles are glued along the sides `2` and `1`. -/
theorem sideGlued_tileCoord_zero_one {u : ℍ} (h0 : u ∈ sphereTile 0) (h1 : u ∈ sphereTile 1) :
    SideGlued sphereSide ⟨0, tileCoord 0 u h0⟩ ⟨1, tileCoord 1 u h1⟩ := by
  have hx : u.re = 0 := by
    have h2 := ((mem_sphereTile_zero u).mp h0).1
    have h3 := ((mem_sphereTile_one u).mp h1).2.1
    linarith
  obtain ⟨a0, a1, a2⟩ := tileCoord_apply 0 u h0
  obtain ⟨b0, b1, b2⟩ := tileCoord_apply 1 u h1
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, hx] at a0 a1 a2
  simp only [Fin.val_one, Nat.cast_one, hx, zero_add] at b0 b1 b2
  refine ⟨2, 1, (by decide : ((0 : Fin 2), (2 : Fin 3)) ≠ (1, 1)),
    (by decide : sphereSide 0 2 = sphereSide 1 1), ?_, ?_, ?_, ?_⟩
  · show (tileCoord 0 u h0).1 1 = 0
    rw [a1, zero_div]
  · show (tileCoord 1 u h1).1 0 = 0
    rw [b0, sub_self, zero_div]
  · show (tileCoord 1 u h1).1 1 = (tileCoord 0 u h0).1 0
    rw [b1, a0]
    norm_num
  · show (tileCoord 1 u h1).1 2 = (tileCoord 0 u h0).1 2
    rw [b2, a2]
    norm_num

/-- Two points at the same height on the two vertical sides of the fundamental quadrilateral are
glued. -/
theorem sideGlued_tileCoord_of_re_eq {u v : ℍ} (hu : u ∈ sphereTile 1) (hv : v ∈ sphereTile 0)
    (h1 : u.re = -1) (h2 : v.re = 1) (h3 : v.im = u.im) :
    SideGlued sphereSide ⟨1, tileCoord 1 u hu⟩ ⟨0, tileCoord 0 v hv⟩ := by
  obtain ⟨a0, a1, a2⟩ := tileCoord_apply 1 u hu
  obtain ⟨b0, b1, b2⟩ := tileCoord_apply 0 v hv
  simp only [Fin.val_one, Nat.cast_one, h1] at a0 a1 a2
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, h2, h3] at b0 b1 b2
  refine ⟨2, 1, (by decide : ((1 : Fin 2), (2 : Fin 3)) ≠ (0, 1)),
    (by decide : sphereSide 1 2 = sphereSide 0 1), ?_, ?_, ?_, ?_⟩
  · show (tileCoord 1 u hu).1 1 = 0
    rw [a1]
    norm_num
  · show (tileCoord 0 v hv).1 0 = 0
    rw [b0, sub_self, zero_div]
  · show (tileCoord 0 v hv).1 1 = (tileCoord 1 u hu).1 0
    rw [b1, a0]
    norm_num
  · show (tileCoord 0 v hv).1 2 = (tileCoord 1 u hu).1 2
    rw [b2, a2]
    norm_num

/-- Two points of the two half-circles of the fundamental quadrilateral that are exchanged by the
reflection in the imaginary axis are glued. -/
theorem sideGlued_tileCoord_of_halfCircle {u v : ℍ} (hu : u ∈ sphereTile 0)
    (hv : v ∈ sphereTile 1) (h1 : u.re ^ 2 + u.im ^ 2 = u.re) (h2 : v.re = -u.re)
    (h3 : v.im = u.im) :
    SideGlued sphereSide ⟨0, tileCoord 0 u hu⟩ ⟨1, tileCoord 1 v hv⟩ := by
  obtain ⟨a0, a1, a2⟩ := tileCoord_apply 0 u hu
  obtain ⟨b0, b1, b2⟩ := tileCoord_apply 1 v hv
  have hD : 1 + u.im ^ 2 - u.re * (1 - u.re) = 1 := by linarith
  have hD' : 1 + u.im ^ 2 - (-u.re + 1) * (1 - (-u.re + 1)) = 1 := by linarith
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, hD, div_one] at a0 a1 a2
  simp only [Fin.val_one, Nat.cast_one, h2, h3, hD', div_one] at b0 b1 b2
  refine ⟨0, 0, (by decide : ((0 : Fin 2), (0 : Fin 3)) ≠ (1, 0)),
    (by decide : sphereSide 0 0 = sphereSide 1 0), ?_, ?_, ?_, ?_⟩
  · show (tileCoord 0 u hu).1 2 = 0
    rw [a2, sub_self]
  · show (tileCoord 1 v hv).1 2 = 0
    rw [b2, sub_self]
  · show (tileCoord 1 v hv).1 0 = (tileCoord 0 u hu).1 1
    rw [b0, a1]
    ring
  · show (tileCoord 1 v hv).1 1 = (tileCoord 0 u hu).1 0
    rw [b1, a0]
    ring

/-- Two points of the tiles that are related as two points of one orbit in the fundamental
quadrilateral give the same point of the sphere with three punctures. -/
theorem mk_tileCoord_eq_of_rel {i j : Fin 2} {u v : ℍ} (hu : u ∈ sphereTile i)
    (hv : v ∈ sphereTile j)
    (h : v = u ∨ (u.re = -1 ∧ v.re = 1 ∧ v.im = u.im) ∨ (u.re = 1 ∧ v.re = -1 ∧ v.im = u.im) ∨
      (u.re ≠ 0 ∧ u.re ^ 2 + u.im ^ 2 = |u.re| ∧ v.re = -u.re ∧ v.im = u.im)) :
    IdealRealization.mk sphereSide i (tileCoord i u hu) =
      IdealRealization.mk sphereSide j (tileCoord j v hv) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · -- both in the tile `0`
    have hu' := (mem_sphereTile_zero u).mp hu
    have hv' := (mem_sphereTile_zero v).mp hv
    rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · rfl
    · linarith [hu'.1]
    · linarith [hv'.1]
    · have : u.re = 0 := by linarith [hu'.1, hv'.1]
      exact absurd this h0
  · -- from the tile `0` to the tile `1`
    have hu' := (mem_sphereTile_zero u).mp hu
    have hv' := (mem_sphereTile_one v).mp hv
    rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · exact IdealRealization.mk_eq_mk_of_glued (sideGlued_tileCoord_zero_one hu hv)
    · linarith [hu'.1]
    · exact (IdealRealization.mk_eq_mk_of_glued
        (sideGlued_tileCoord_of_re_eq hv hu h2 h1 h3.symm)).symm
    · rw [abs_of_nonneg hu'.1] at h1
      exact IdealRealization.mk_eq_mk_of_glued (sideGlued_tileCoord_of_halfCircle hu hv h1 h2 h3)
  · -- from the tile `1` to the tile `0`
    have hu' := (mem_sphereTile_one u).mp hu
    have hv' := (mem_sphereTile_zero v).mp hv
    rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · exact (IdealRealization.mk_eq_mk_of_glued (sideGlued_tileCoord_zero_one hv hu)).symm
    · exact IdealRealization.mk_eq_mk_of_glued (sideGlued_tileCoord_of_re_eq hu hv h1 h2 h3)
    · linarith [hv'.1]
    · rw [abs_of_nonpos (by linarith [hu'.2.1])] at h1
      refine (IdealRealization.mk_eq_mk_of_glued
        (sideGlued_tileCoord_of_halfCircle hv hu ?_ (by linarith) h3.symm)).symm
      rw [h2, h3]
      linarith
  · -- both in the tile `1`
    have hu' := (mem_sphereTile_one u).mp hu
    have hv' := (mem_sphereTile_one v).mp hv
    rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · rfl
    · linarith [hv'.2.1]
    · linarith [hu'.2.1]
    · have : u.re = 0 := by linarith [hu'.2.1, hv'.2.1]
      exact absurd this h0

/-- A point of a tile and its image under a matrix of the level two group, when it lies in a
tile again, give the same point of the sphere with three punctures. -/
theorem mk_tileCoord_smul {i j : Fin 2} {u : ℍ} (hu : u ∈ sphereTile i) {γ : SL(2, ℤ)}
    (hγ : γ ∈ sanov) (hv : γ • u ∈ sphereTile j) :
    IdealRealization.mk sphereSide i (tileCoord i u hu) =
      IdealRealization.mk sphereSide j (tileCoord j (γ • u) hv) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have hu' : u ∈ sphereDomain := by
    rw [mem_sphereDomain_iff]
    rcases hi with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
  have hv' : γ • u ∈ sphereDomain := by
    rw [mem_sphereDomain_iff]
    rcases hj with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv
  exact mk_tileCoord_eq_of_rel hu hv (pairing_of_mem hu' hγ hv')

/-- Every point of the upper half-plane is moved into one of the two tiles by a matrix of the
level two group. -/
theorem exists_smul_mem_sphereTile (z : ℍ) : ∃ (γ : sanov) (i : Fin 2), γ • z ∈ sphereTile i := by
  obtain ⟨γ, hγ, h⟩ := exists_smul_mem_sphereDomain z
  rcases (mem_sphereDomain_iff _).mp h with h | h
  · exact ⟨⟨γ, hγ⟩, 0, h⟩
  · exact ⟨⟨γ, hγ⟩, 1, h⟩

/-- The projection of the upper half-plane onto the sphere with three punctures: a point is moved
into a tile by the level two group and sent to the point with the same coordinates in the
corresponding triangle. -/
noncomputable def sphereProjFun (z : ℍ) : IdealRealization sphereSide :=
  IdealRealization.mk sphereSide (exists_smul_mem_sphereTile z).choose_spec.choose
    (tileCoord _ ((exists_smul_mem_sphereTile z).choose • z)
      (exists_smul_mem_sphereTile z).choose_spec.choose_spec)

/-- The projection does not depend on the matrix that moves the point into a tile. -/
theorem sphereProjFun_eq (z : ℍ) (γ : sanov) (i : Fin 2) (h : γ • z ∈ sphereTile i) :
    sphereProjFun z = IdealRealization.mk sphereSide i (tileCoord i (γ • z) h) := by
  set γ₀ := (exists_smul_mem_sphereTile z).choose with hγ₀
  have h₀ := (exists_smul_mem_sphereTile z).choose_spec.choose_spec
  have e : (γ * γ₀⁻¹ : sanov) • γ₀ • z = γ • z := by
    rw [smul_smul, inv_mul_cancel_right]
  have h' : ((γ * γ₀⁻¹ : sanov) : SL(2, ℤ)) • γ₀ • z ∈ sphereTile i := by
    have : (γ * γ₀⁻¹ : sanov) • γ₀ • z ∈ sphereTile i := by rw [e]; exact h
    exact this
  have key := mk_tileCoord_smul h₀ (γ * γ₀⁻¹ : sanov).2 h'
  exact key.trans (congrArg _ (tileCoord_congr e h' h))

/-- The entries of the first row of the inverse of `parabolicZero`. -/
theorem parabolicZero_inv_apply_zero :
    (parabolicZero⁻¹ : SL(2, ℤ)) 0 0 = 1 ∧ (parabolicZero⁻¹ : SL(2, ℤ)) 0 1 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [parabolicZero]

/-- A matrix `!![1, 0; c, 1]` of the modular group preserves the height of the points `z` with
`|c z + 1| = 1`. -/
theorem smul_of_denom_eq_one {γ : SL(2, ℤ)} (h00 : γ 0 0 = 1) (h01 : γ 0 1 = 0)
    (h11 : γ 1 1 = 1) {z : ℍ} (h : ((γ 1 0 : ℝ) * z.re + 1) ^ 2 + (γ 1 0 * z.im) ^ 2 = 1) :
    (γ • z).re = z.re * (γ 1 0 * z.re + 1) + γ 1 0 * z.im ^ 2 ∧ (γ • z).im = z.im := by
  rw [re_smul, im_smul, h00, h01, h11]
  push_cast
  rw [h]
  constructor <;> ring

/-- The denominator of the barycentric coordinates of a point of a tile is positive. -/
theorem tileCoord_denom_pos (i : Fin 2) (z : ℍ) :
    0 < 1 + z.im ^ 2 - (z.re + (i : ℕ)) * (1 - (z.re + (i : ℕ))) := by
  nlinarith [z.im_pos, sq_nonneg (z.re + (i : ℕ) - 1 / 2), sq_nonneg z.im]

/-- A point of a side of a tile is glued to its image under a matrix of the level two group, a
point of a side of the other tile. -/
theorem exists_sideGlued_smul {i : Fin 2} {u : ℍ} (hu : u ∈ sphereTile i) {m : Fin 3}
    (hm : (tileCoord i u hu).1 m = 0) :
    ∃ γ ∈ sanov, ∃ (j : Fin 2) (v : ℍ) (hv : v ∈ sphereTile j), v = γ • u ∧
      SideGlued sphereSide ⟨i, tileCoord i u hu⟩ ⟨j, tileCoord j v hv⟩ := by
  have hD := tileCoord_denom_pos i u
  have hy := u.im_pos
  obtain ⟨a0, a1, a2⟩ := tileCoord_apply i u hu
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
  rcases hi with rfl | rfl
  · have hu' := (mem_sphereTile_zero u).mp hu
    simp only [Fin.val_zero, Nat.cast_zero, add_zero] at a0 a1 a2 hD
    rcases hm' with rfl | rfl | rfl
    · -- the side over `1`
      have hx : u.re = 1 := by
        rw [a0, div_eq_zero_iff] at hm
        rcases hm with h | h
        · linarith
        · exact absurd h hD.ne'
      obtain ⟨e1, e2⟩ := translation_zpow_smul (-1) u
      rw [zpow_neg_one] at e1 e2
      have hv : translation⁻¹ • u ∈ sphereTile 1 := by
        rw [mem_sphereTile_one, e1, e2, hx]
        norm_num
        positivity
      exact ⟨translation⁻¹, inv_mem translation_mem, 1, _, hv, rfl,
        (sideGlued_tileCoord_of_re_eq hv hu (by rw [e1, hx]; norm_num) hx e2.symm).symm⟩
    · -- the side over `0`
      have hx : u.re = 0 := by
        rw [a1, div_eq_zero_iff] at hm
        rcases hm with h | h
        · exact h
        · exact absurd h hD.ne'
      have hv : u ∈ sphereTile 1 := by
        rw [mem_sphereTile_one, hx]
        norm_num
        positivity
      exact ⟨1, one_mem _, 1, u, hv, (one_smul _ u).symm, sideGlued_tileCoord_zero_one hu hv⟩
    · -- the half-circle
      have hc : u.re ^ 2 + u.im ^ 2 = u.re := by
        rw [a2, sub_eq_zero, eq_comm, div_eq_one_iff_eq hD.ne'] at hm
        linarith
      obtain ⟨e1, e2⟩ := smul_of_denom_eq_one (γ := parabolicZero⁻¹) (z := u)
        parabolicZero_inv_apply_zero.1 parabolicZero_inv_apply_zero.2 parabolicZero_inv_apply.2
        (by rw [parabolicZero_inv_apply.1]; push_cast; linarith)
      rw [parabolicZero_inv_apply.1] at e1
      push_cast at e1
      have e1' : (parabolicZero⁻¹ • u).re = -u.re := by rw [e1]; linarith
      have hv : parabolicZero⁻¹ • u ∈ sphereTile 1 := by
        rw [mem_sphereTile_one, e1', e2]
        refine ⟨by linarith, by linarith, by nlinarith⟩
      exact ⟨parabolicZero⁻¹, inv_mem parabolicZero_mem, 1, _, hv, rfl,
        sideGlued_tileCoord_of_halfCircle hu hv hc e1' e2⟩
  · have hu' := (mem_sphereTile_one u).mp hu
    simp only [Fin.val_one, Nat.cast_one] at a0 a1 a2 hD
    rcases hm' with rfl | rfl | rfl
    · -- the side over `0`
      have hx : u.re = 0 := by
        rw [a0, div_eq_zero_iff] at hm
        rcases hm with h | h
        · linarith
        · exact absurd h hD.ne'
      have hv : u ∈ sphereTile 0 := by
        rw [mem_sphereTile_zero, hx]
        norm_num
        positivity
      exact ⟨1, one_mem _, 0, u, hv, (one_smul _ u).symm,
        (sideGlued_tileCoord_zero_one hv hu).symm⟩
    · -- the side over `-1`
      have hx : u.re = -1 := by
        rw [a1, div_eq_zero_iff] at hm
        rcases hm with h | h
        · linarith
        · exact absurd h hD.ne'
      obtain ⟨e1, e2⟩ := translation_zpow_smul 1 u
      rw [zpow_one] at e1 e2
      have hv : translation • u ∈ sphereTile 0 := by
        rw [mem_sphereTile_zero, e1, e2, hx]
        norm_num
        positivity
      exact ⟨translation, translation_mem, 0, _, hv, rfl,
        sideGlued_tileCoord_of_re_eq hu hv hx (by rw [e1, hx]; norm_num) e2⟩
    · -- the half-circle
      have hc : u.re ^ 2 + u.im ^ 2 = -u.re := by
        rw [a2, sub_eq_zero, eq_comm, div_eq_one_iff_eq hD.ne'] at hm
        linarith
      have p10 : (parabolicZero : SL(2, ℤ)) 1 0 = 2 := rfl
      obtain ⟨e1, e2⟩ := smul_of_denom_eq_one (γ := parabolicZero) (z := u) rfl rfl rfl
        (by rw [p10]; push_cast; linarith)
      rw [p10] at e1
      push_cast at e1
      have e1' : (parabolicZero • u).re = -u.re := by rw [e1]; linarith
      have hv : parabolicZero • u ∈ sphereTile 0 := by
        rw [mem_sphereTile_zero, e1', e2]
        refine ⟨by linarith, by linarith, by nlinarith⟩
      refine ⟨parabolicZero, parabolicZero_mem, 0, _, hv, rfl,
        (sideGlued_tileCoord_of_halfCircle hv hu ?_ (by rw [e1']; ring) e2.symm).symm⟩
      rw [e1', e2]
      linarith

/-- Two glued points of the triangles have charts in one orbit of the level two group. -/
theorem exists_smul_eq_of_sideGlued {i j : Fin 2} {a b : idealTriangle}
    (h : SideGlued sphereSide ⟨i, a⟩ ⟨j, b⟩) :
    ∃ γ ∈ sanov, γ • tileChart i a = tileChart j b := by
  have hk : ∃ m : Fin 3, a.1 m = 0 := by
    obtain ⟨k, l, -, -, hp, -⟩ := h
    exact ⟨k + 2, hp⟩
  obtain ⟨m, hm⟩ := hk
  have hu := tileChart_mem i a
  have ea : tileCoord i (tileChart i a) hu = a := tileCoord_tileChart i a hu
  rw [← ea] at hm h
  obtain ⟨γ, hγ, j', v, hv, rfl, hg⟩ := exists_sideGlued_smul hu hm
  have key := SideGlued.eq_of_glued sideLeTwo_sphereSide h.symm hg
  obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.mp key
  have hb' : b = tileCoord j (γ • tileChart i a) hv := eq_of_heq hb
  exact ⟨γ, hγ, by rw [hb', tileChart_tileCoord]⟩

/-- The projection is invariant under the level two group. -/
theorem sphereProjFun_smul (γ : sanov) (z : ℍ) : sphereProjFun (γ • z) = sphereProjFun z := by
  obtain ⟨γ₀, i, h⟩ := exists_smul_mem_sphereTile z
  have e : (γ₀ * γ⁻¹ : sanov) • γ • z = γ₀ • z := by
    rw [smul_smul, inv_mul_cancel_right]
  have h' : (γ₀ * γ⁻¹ : sanov) • γ • z ∈ sphereTile i := by
    rw [e]
    exact h
  rw [sphereProjFun_eq (γ • z) (γ₀ * γ⁻¹) i h', sphereProjFun_eq z γ₀ i h]
  exact congrArg _ (tileCoord_congr e h' h)

/-- The projection sends the point of the tile `i` with coordinates `a` to the point of the
triangle `i` with the same coordinates. -/
theorem sphereProjFun_tileChart (i : Fin 2) (a : idealTriangle) :
    sphereProjFun (tileChart i a) = IdealRealization.mk sphereSide i a := by
  have h : (1 : sanov) • tileChart i a ∈ sphereTile i := by
    rw [one_smul]
    exact tileChart_mem i a
  rw [sphereProjFun_eq _ 1 i h, tileCoord_congr (one_smul _ _) h (tileChart_mem i a),
    tileCoord_tileChart]

/-- Two points of the upper half-plane have the same image in the sphere with three punctures
exactly when they lie in one orbit of the level two group. -/
theorem sphereProjFun_eq_iff {z₁ z₂ : ℍ} :
    sphereProjFun z₁ = sphereProjFun z₂ ↔ z₁ ∈ MulAction.orbit sanov z₂ := by
  constructor
  · intro h
    obtain ⟨γ₁, i, h₁⟩ := exists_smul_mem_sphereTile z₁
    obtain ⟨γ₂, j, h₂⟩ := exists_smul_mem_sphereTile z₂
    rw [sphereProjFun_eq z₁ γ₁ i h₁, sphereProjFun_eq z₂ γ₂ j h₂,
      IdealRealization.mk_eq_mk_iff sideLeTwo_sphereSide] at h
    rcases h with ⟨rfl, h⟩ | h
    · have e : γ₁ • z₁ = γ₂ • z₂ := by
        rw [← tileChart_tileCoord h₁, ← tileChart_tileCoord h₂, h]
      refine ⟨γ₁⁻¹ * γ₂, ?_⟩
      show (γ₁⁻¹ * γ₂) • z₂ = z₁
      rw [mul_smul, ← e, inv_smul_smul]
    · obtain ⟨γ, hγ, e⟩ := exists_smul_eq_of_sideGlued h
      rw [tileChart_tileCoord, tileChart_tileCoord] at e
      have e' : (⟨γ, hγ⟩ : sanov) • γ₁ • z₁ = γ₂ • z₂ := e
      refine ⟨γ₁⁻¹ * (⟨γ, hγ⟩ : sanov)⁻¹ * γ₂, ?_⟩
      show (γ₁⁻¹ * (⟨γ, hγ⟩ : sanov)⁻¹ * γ₂) • z₂ = z₁
      rw [mul_smul, ← e', mul_smul, inv_smul_smul, inv_smul_smul]
  · rintro ⟨γ, rfl⟩
    exact sphereProjFun_smul γ z₂

/-- The tiles are closed. -/
theorem isClosed_sphereTile (i : Fin 2) : IsClosed (sphereTile i) := by
  have hre : Continuous fun z : ℍ => z.re + ((i : ℕ) : ℝ) :=
    UpperHalfPlane.continuous_re.add continuous_const
  have him := UpperHalfPlane.continuous_im
  exact (isClosed_le continuous_const hre).inter ((isClosed_le hre continuous_const).inter
    (isClosed_le (hre.mul (continuous_const.sub hre)) (him.mul him)))

/-- The translates of the two tiles by the level two group form a locally finite family. -/
theorem locallyFinite_smul_mem_sphereTile :
    LocallyFinite fun q : sanov × Fin 2 => {z : ℍ | q.1 • z ∈ sphereTile q.2} := by
  intro z
  obtain ⟨K, hK, hzK⟩ := exists_compact_mem_nhds z
  refine ⟨K, hzK, ?_⟩
  refine ((finite_setOf_smul_mem_sphereDomain hK).prod (Set.finite_univ (α := Fin 2))).subset ?_
  rintro ⟨γ, i⟩ ⟨w, hw, hwK⟩
  refine ⟨⟨w, hwK, ?_⟩, Set.mem_univ _⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hw' : γ • w ∈ sphereTile i := hw
  rw [mem_sphereDomain_iff]
  rcases hi with rfl | rfl
  · exact Or.inl hw'
  · exact Or.inr hw'

/-- The projection of the upper half-plane onto the sphere with three punctures is continuous: it
is continuous on every translate of a tile, and these form a locally finite closed cover. -/
theorem continuous_sphereProjFun : Continuous sphereProjFun := by
  refine locallyFinite_smul_mem_sphereTile.continuous ?_ ?_ ?_
  · refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨γ, i, h⟩ := exists_smul_mem_sphereTile z
    exact Set.mem_iUnion.mpr ⟨(γ, i), h⟩
  · intro q
    exact (isClosed_sphereTile q.2).preimage (continuous_const_smul q.1)
  · intro q
    rw [continuousOn_iff_continuous_domRestrict]
    have e : Set.domRestrict {z : ℍ | q.1 • z ∈ sphereTile q.2} sphereProjFun =
        fun z => IdealRealization.mk sphereSide q.2 (tileCoord q.2 (q.1 • z.1) z.2) :=
      funext fun z => sphereProjFun_eq z.1 q.1 q.2 z.2
    rw [e]
    exact (IdealRealization.continuous_mk _ _).comp
      (Continuous.subtype_mk (continuous_triangleChartInv.comp
        ((continuous_tilePoint q.2).comp
          ((continuous_const_smul q.1).comp continuous_subtype_val))) _)

/-- The projection of the upper half-plane onto the sphere with three punctures is a quotient
map. -/
theorem isQuotientMap_sphereProjFun : IsQuotientMap sphereProjFun := by
  refine IsQuotientMap.of_comp (f := fun p : (_ : Fin 2) × idealTriangle => tileChart p.1 p.2)
    (continuous_sigma fun i => continuous_tileChart i) continuous_sphereProjFun ?_
  have e : sphereProjFun ∘ (fun p : (_ : Fin 2) × idealTriangle => tileChart p.1 p.2) =
      fun p : (_ : Fin 2) × idealTriangle => IdealRealization.mk sphereSide p.1 p.2 :=
    funext fun p => sphereProjFun_tileChart p.1 p.2
  rw [e]
  exact IdealRealization.isQuotientMap_mk

/-- The projection of the upper half-plane onto the sphere with three punctures is the quotient
by the free and properly discontinuous action of the level two group. -/
theorem isQuotientCoveringMap_sphereProjFun : IsQuotientCoveringMap sphereProjFun sanov :=
  isQuotientMap_sphereProjFun.isQuotientCoveringMap_of_properlyDiscontinuousSMul
    sphereProjFun_eq_iff

/-- The projection of the upper half-plane onto the sphere with three punctures, as a continuous
map. -/
noncomputable def sphereProj : C(ℍ, IdealRealization sphereSide) :=
  ⟨sphereProjFun, continuous_sphereProjFun⟩

/-- The projection of the upper half-plane onto the sphere with three punctures is a covering
map. -/
theorem isCoveringMap_sphereProj : IsCoveringMap sphereProj :=
  isQuotientCoveringMap_sphereProjFun.isCoveringMap

/-- Two points of the upper half-plane have the same image in the sphere with three punctures
exactly when a matrix of the level two group sends one to the other. -/
theorem sphereProj_eq_iff {z₁ z₂ : ℍ} :
    sphereProj z₁ = sphereProj z₂ ↔ ∃ γ : sanov, γ • z₂ = z₁ :=
  sphereProjFun_eq_iff

/-! ### Components of a union of disjoint sets -/

/-- In a locally finite family of closed, pairwise disjoint, preconnected sets every member is
the connected component of its points in the union of the family. -/
theorem connectedComponentIn_iUnion_of_isClosed {X ι : Type*} [TopologicalSpace X]
    {A : ι → Set X} (hlf : LocallyFinite A) (hcl : ∀ i, IsClosed (A i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hconn : ∀ i, IsPreconnected (A i)) {i : ι}
    {x : X} (hx : x ∈ A i) : connectedComponentIn (⋃ j, A j) x = A i := by
  have hxU : x ∈ ⋃ j, A j := Set.mem_iUnion.mpr ⟨i, hx⟩
  apply Set.Subset.antisymm
  · have hB : IsClosed (⋃ j : {j // j ≠ i}, A j) :=
      (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hcl j
    have hpre : IsPreconnected (connectedComponentIn (⋃ j, A j) x) :=
      isPreconnected_connectedComponentIn
    have h1 : connectedComponentIn (⋃ j, A j) x ⊆ A i ∪ ⋃ j : {j // j ≠ i}, A j := by
      intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (connectedComponentIn_subset _ _ hy)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
    have h2 : connectedComponentIn (⋃ j, A j) x ∩ (A i ∩ ⋃ j : {j // j ≠ i}, A j) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨⟨j, hj⟩, hyj⟩ := Set.mem_iUnion.mp hy.2.2
      exact Set.disjoint_left.mp (hdisj j i hj) hyj hy.2.1
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre (A i) (⋃ j : {j // j ≠ i}, A j)
      (hcl i) hB h1 h2 with h | h
    · exact h
    · obtain ⟨⟨j, hj⟩, hxj⟩ := Set.mem_iUnion.mp (h (mem_connectedComponentIn hxU))
      exact absurd hx (Set.disjoint_left.mp (hdisj j i hj) hxj)
  · exact (hconn i).subset_connectedComponentIn hx (Set.subset_iUnion A i)

/-- In a family of open, pairwise disjoint, preconnected sets every member is the connected
component of its points in the union of the family. -/
theorem connectedComponentIn_iUnion_of_isOpen {X ι : Type*} [TopologicalSpace X]
    {A : ι → Set X} (hop : ∀ i, IsOpen (A i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hconn : ∀ i, IsPreconnected (A i)) {i : ι}
    {x : X} (hx : x ∈ A i) : connectedComponentIn (⋃ j, A j) x = A i := by
  have hxU : x ∈ ⋃ j, A j := Set.mem_iUnion.mpr ⟨i, hx⟩
  apply Set.Subset.antisymm
  · have hB : IsOpen (⋃ j : {j // j ≠ i}, A j) := isOpen_iUnion fun j => hop j
    have hpre : IsPreconnected (connectedComponentIn (⋃ j, A j) x) :=
      isPreconnected_connectedComponentIn
    have h1 : connectedComponentIn (⋃ j, A j) x ⊆ A i ∪ ⋃ j : {j // j ≠ i}, A j := by
      intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (connectedComponentIn_subset _ _ hy)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
    have h2 : connectedComponentIn (⋃ j, A j) x ∩ (A i ∩ ⋃ j : {j // j ≠ i}, A j) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨⟨j, hj⟩, hyj⟩ := Set.mem_iUnion.mp hy.2.2
      exact Set.disjoint_left.mp (hdisj j i hj) hyj hy.2.1
    rcases isPreconnected_iff_subset_of_disjoint.mp hpre (A i) (⋃ j : {j // j ≠ i}, A j)
      (hop i) hB h1 h2 with h | h
    · exact h
    · obtain ⟨⟨j, hj⟩, hxj⟩ := Set.mem_iUnion.mp (h (mem_connectedComponentIn hxU))
      exact absurd hx (Set.disjoint_left.mp (hdisj j i hj) hxj)
  · exact (hconn i).subset_connectedComponentIn hx (Set.subset_iUnion A i)

/-! ### The half-plane in the half-space -/

/-- The inclusion of the upper half-plane in the upper half-space is equivariant for the
inclusion of the modular group in `SL(2, ℂ)`. -/
theorem verticalPlane_smul (γ : SL(2, ℤ)) (z : ℍ) :
    verticalPlane (γ • z) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ • verticalPlane z := by
  have hg : ∀ i j, (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ) i j = ((γ i j : ℤ) : ℂ) :=
    fun i j => rfl
  have e1 : ((γ 1 0 : ℤ) : ℂ) * ((z.re : ℝ) : ℂ) + ((γ 1 1 : ℤ) : ℂ) =
      (((γ 1 0 : ℝ) * z.re + γ 1 1 : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : ((γ 0 0 : ℤ) : ℂ) * ((z.re : ℝ) : ℂ) + ((γ 0 1 : ℤ) : ℂ) =
      (((γ 0 0 : ℝ) * z.re + γ 0 1 : ℝ) : ℂ) := by
    push_cast
    ring
  have e3 : ((γ 1 0 : ℤ) : ℂ) = (((γ 1 0 : ℤ) : ℝ) : ℂ) := by push_cast; rfl
  apply UpperHalfSpace.ext
  · rw [smul_z, hg, hg, hg, hg]
    simp only [verticalPlane, mk_z, mk_t]
    rw [e1, e2, e3, Complex.conj_ofReal, Complex.conj_ofReal, Complex.normSq_ofReal,
      Complex.normSq_ofReal, re_smul]
    push_cast
    ring
  · rw [smul_t, hg, hg]
    simp only [verticalPlane, mk_z, mk_t]
    rw [e1, e3, Complex.normSq_ofReal, Complex.normSq_ofReal, im_smul]
    congr 1
    ring

/-- The image in the upper half-space of the preimage of a subset of the upper half-plane under
a matrix of the modular group. -/
theorem verticalPlane_image_smul_mem (δ : SL(2, ℤ)) (L : Set ℍ) :
    verticalPlane '' {z | δ • z ∈ L} =
      (fun p : UpperHalfSpace => (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) δ)⁻¹ • p) ''
        (verticalPlane '' L) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨verticalPlane (δ • z), ⟨δ • z, hz, rfl⟩, ?_⟩
    show (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) δ)⁻¹ • verticalPlane (δ • z) =
      verticalPlane z
    rw [verticalPlane_smul, inv_smul_smul]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨δ⁻¹ • w, ?_, ?_⟩
    · show δ • δ⁻¹ • w ∈ L
      rw [smul_inv_smul]
      exact hw
    · rw [verticalPlane_smul, map_inv]

/-- The tile `0` is the standard ideal triangle of the vertical half-plane over the real axis. -/
theorem verticalPlane_image_sphereTile_zero :
    verticalPlane '' sphereTile 0 = standardIdealTriangle := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := (mem_sphereTile_zero z).mp hz
    simpa [standardIdealTriangle, verticalPlane] using h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨p.z.re, p.t⟩, p.t_pos⟩, ?_, ?_⟩
    · rw [mem_sphereTile_zero]
      exact ⟨h2, h3, h4⟩
    · apply UpperHalfSpace.ext
      · show ((p.z.re : ℝ) : ℂ) = p.z
        exact Complex.ext (by simp) (by simp [h1])
      · rfl

/-- The tile `1` is the preimage of the tile `0` under the translation by `1`. -/
theorem mem_sphereTile_one_iff_T_smul (z : ℍ) :
    z ∈ sphereTile 1 ↔ ModularGroup.T • z ∈ sphereTile 0 := by
  rw [mem_sphereTile_one, mem_sphereTile_zero, ModularGroup.re_T_smul, ModularGroup.im_T_smul]

/-! ### The edges of the lifted triangulation -/

/-- The side of the tile `0` that carries the edge `e` of the sphere with three punctures. -/
def sphereLine (e : Fin 3) : Set ℍ :=
  tileChart 0 '' {a : idealTriangle | a.1 (e + 2) = 0}

/-- The points of the side `e` of the tile `0`, by their barycentric coordinates. -/
theorem mem_sphereLine_iff (e : Fin 3) (z : ℍ) :
    z ∈ sphereLine e ↔ z ∈ sphereTile 0 ∧ triangleChartInv (tilePoint 0 z) (e + 2) = 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨tileChart_mem 0 a, ?_⟩
    rw [tilePoint_tileChart, triangleChartInv_triangleChart]
    exact ha
  · rintro ⟨hz, h⟩
    exact ⟨tileCoord 0 z hz, h, tileChart_tileCoord hz⟩

/-- The sides of the tile `0` are closed in the upper half-plane. -/
theorem isClosed_sphereLine (e : Fin 3) : IsClosed (sphereLine e) := by
  have h : sphereLine e =
      sphereTile 0 ∩ {z | triangleChartInv (tilePoint 0 z) (e + 2) = 0} :=
    Set.ext (mem_sphereLine_iff e)
  rw [h]
  refine (isClosed_sphereTile 0).inter (isClosed_eq ?_ continuous_const)
  exact (continuous_apply (e + 2)).comp (continuous_triangleChartInv.comp (continuous_tilePoint 0))

/-- The sides of the tile `0` are preconnected. -/
theorem isPreconnected_sphereLine (e : Fin 3) : IsPreconnected (sphereLine e) :=
  (isPreconnected_coord_eq_zero (e + 2)).image _ (continuous_tileChart 0).continuousOn

/-- A matrix of the level two group that sends a point of the tile `0` into the tile `0` is the
identity: the tile `0` meets every orbit at most once. -/
theorem eq_one_of_smul_mem_sphereTile_zero {w : ℍ} (hw : w ∈ sphereTile 0) {γ : SL(2, ℤ)}
    (hγ : γ ∈ sanov) (h : γ • w ∈ sphereTile 0) : γ = 1 := by
  have hw' := (mem_sphereTile_zero w).mp hw
  have h' := (mem_sphereTile_zero _).mp h
  rcases pairing_of_mem ((mem_sphereDomain_iff w).mpr (Or.inl hw)) hγ
    ((mem_sphereDomain_iff _).mpr (Or.inl h)) with h1 | ⟨h1, -, -⟩ | ⟨-, h1, -⟩ | ⟨h0, -, h1, -⟩
  · exact eq_one_of_smul_eq hγ h1
  · linarith [hw'.1]
  · linarith [h'.1]
  · have : w.re = 0 := by linarith [hw'.1, h'.1]
    exact absurd this h0

/-- A point of a side of the triangle `1` has the same image in the sphere with three punctures
as a point of the side of the tile `0` with the same label. -/
theorem exists_mem_sphereLine_of_one {x : idealTriangle} {k : Fin 3} (hx : x.1 (k + 2) = 0) :
    ∃ v ∈ sphereLine (sphereSide 1 k),
      sphereProjFun v = IdealRealization.mk sphereSide 1 x := by
  have hu := tileChart_mem 1 x
  have ex : tileCoord 1 (tileChart 1 x) hu = x := tileCoord_tileChart 1 x hu
  have hm : (tileCoord 1 (tileChart 1 x) hu).1 (k + 2) = 0 := by
    rw [ex]
    exact hx
  obtain ⟨γ, hγ, j, v, hv, rfl, hg⟩ := exists_sideGlued_smul hu hm
  rw [ex] at hg
  obtain ⟨k', l', hne, hs, hp, hq, -, -⟩ := hg
  obtain rfl : k' = k := side_unique x.2 hp hx
  have hj : j = 0 := by
    have hj' : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj' with rfl | rfl
    · rfl
    · exfalso
      have hs' : sphereSide 1 k' = sphereSide 1 l' := hs
      have hkl : k' = l' := by
        simp only [sphereSide, one_ne_zero, if_false, neg_inj] at hs'
        exact hs'
      exact hne (by rw [hkl])
  subst hj
  have hl : l' = sphereSide 1 k' := hs.symm
  refine ⟨γ • tileChart 1 x, ⟨tileCoord 0 _ hv, ?_, tileChart_tileCoord hv⟩, ?_⟩
  · rw [← hl]
    exact hq
  · rw [show γ • tileChart 1 x = (⟨γ, hγ⟩ : sanov) • tileChart 1 x from rfl, sphereProjFun_smul,
      sphereProjFun_tileChart]

/-- The preimage of an edge of the sphere with three punctures in the upper half-plane is the
union of the translates of a side of the tile `0` by the level two group. -/
theorem sphereProj_preimage_edgeSet (e : Fin 3) :
    sphereProj ⁻¹' sphereTriangulation.edgeSet e =
      ⋃ γ : sanov, {z : ℍ | γ • z ∈ sphereLine e} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, k, x, hk, hx, hz⟩
    have hz' : IdealRealization.mk sphereSide f x = sphereProjFun z := hz
    have hk' : sphereSide f k = e := hk
    obtain ⟨v, hv, hvz⟩ : ∃ v ∈ sphereLine e, sphereProjFun v = sphereProjFun z := by
      have hf : f = 0 ∨ f = 1 := by fin_cases f <;> simp
      rcases hf with rfl | rfl
      · refine ⟨tileChart 0 x, ⟨x, ?_, rfl⟩, ?_⟩
        · have hke : k = e := hk'
          rw [← hke]
          exact hx
        · rw [sphereProjFun_tileChart]
          exact hz'
      · obtain ⟨v, hv, hv'⟩ := exists_mem_sphereLine_of_one hx
        rw [hk'] at hv
        exact ⟨v, hv, hv'.trans hz'⟩
    obtain ⟨γ, hγ⟩ := sphereProjFun_eq_iff.mp hvz
    have hγ' : γ • z = v := hγ
    exact ⟨γ, by rw [hγ']; exact hv⟩
  · rintro ⟨γ, a, ha, hγz⟩
    refine ⟨0, e, a, rfl, ha, ?_⟩
    show IdealRealization.mk sphereSide 0 a = sphereProjFun z
    rw [← sphereProjFun_tileChart, hγz, sphereProjFun_smul]

/-- The translates of a side of the tile `0` by two different matrices of the level two group
are disjoint. -/
theorem disjoint_smul_mem_sphereTile_zero {γ₁ γ₂ : sanov} (h : γ₁ ≠ γ₂) :
    Disjoint {z : ℍ | γ₁ • z ∈ sphereTile 0} {z : ℍ | γ₂ • z ∈ sphereTile 0} := by
  rw [Set.disjoint_left]
  intro z h1 h2
  apply h
  have h1' : γ₁ • z ∈ sphereTile 0 := h1
  have h2' : (γ₂ * γ₁⁻¹ : sanov) • γ₁ • z ∈ sphereTile 0 := by
    rw [smul_smul, inv_mul_cancel_right]
    exact h2
  have key := eq_one_of_smul_mem_sphereTile_zero h1' (γ₂ * γ₁⁻¹ : sanov).2 h2'
  have key' : γ₂ * γ₁⁻¹ = 1 := Subtype.ext key
  exact (mul_inv_eq_one.mp key').symm

/-- The component of a point in the preimage of an edge of the sphere with three punctures is a
translate of a side of the tile `0`. -/
theorem connectedComponentIn_sphereProj_edge {e : Fin 3} {x : ℍ} {γ : sanov}
    (hx : γ • x ∈ sphereLine e) :
    connectedComponentIn (sphereProj ⁻¹' sphereTriangulation.edgeSet e) x =
      {z : ℍ | γ • z ∈ sphereLine e} := by
  have hsub : ∀ δ : sanov, {z : ℍ | δ • z ∈ sphereLine e} ⊆ {z : ℍ | δ • z ∈ sphereTile 0} :=
    fun δ z hz => ((mem_sphereLine_iff e _).mp hz).1
  rw [sphereProj_preimage_edgeSet]
  refine connectedComponentIn_iUnion_of_isClosed
    (A := fun δ : sanov => {z : ℍ | δ • z ∈ sphereLine e}) ?_ ?_ ?_ ?_ hx
  · exact (locallyFinite_smul_mem_sphereTile.comp_injective
      (g := fun δ : sanov => (δ, (0 : Fin 2))) fun _ _ h => (Prod.mk.inj h).1).subset hsub
  · intro δ
    exact (isClosed_sphereLine e).preimage (continuous_const_smul δ)
  · intro δ₁ δ₂ h
    exact (disjoint_smul_mem_sphereTile_zero h).mono (hsub δ₁) (hsub δ₂)
  · intro δ
    have e1 : {z : ℍ | δ • z ∈ sphereLine e} = (fun z : ℍ => δ⁻¹ • z) '' sphereLine e := by
      ext z
      constructor
      · intro hz
        exact ⟨δ • z, hz, inv_smul_smul δ z⟩
      · rintro ⟨w, hw, rfl⟩
        show δ • δ⁻¹ • w ∈ sphereLine e
        rw [smul_inv_smul]
        exact hw
    rw [e1]
    exact (isPreconnected_sphereLine e).image _ (continuous_const_smul δ⁻¹).continuousOn

/-- The image in the upper half-space of a side of the tile `0` is a geodesic line. -/
theorem isGeodesicLine_verticalPlane_image_sphereLine (e : Fin 3) :
    IsGeodesicLine (verticalPlane '' sphereLine e) := by
  have h : verticalPlane '' sphereLine e =
      triangleChart '' {a : idealTriangle | a.1 (e + 2) = 0} := by
    unfold sphereLine
    rw [Set.image_image]
    refine Set.image_congr fun a _ => ?_
    rw [← tilePoint_tileChart 0 a]
    simp [verticalPlane, tilePoint]
  rw [h]
  exact isGeodesicLine_image_triangleChart e

/-- The inclusion of the upper half-plane in the upper half-space sends every component of the
preimage of an edge of the sphere with three punctures homeomorphically onto a geodesic line. -/
theorem verticalPlane_edge (e : Fin 3) (x : ℍ)
    (hx : x ∈ sphereProj ⁻¹' sphereTriangulation.edgeSet e) :
    Topology.IsEmbedding
        ((connectedComponentIn (sphereProj ⁻¹' sphereTriangulation.edgeSet e) x).domRestrict
          verticalPlane) ∧
      IsGeodesicLine (verticalPlane '' connectedComponentIn
        (sphereProj ⁻¹' sphereTriangulation.edgeSet e) x) := by
  refine ⟨isEmbedding_verticalPlane.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  have hx' := hx
  rw [sphereProj_preimage_edgeSet] at hx'
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hx'
  rw [connectedComponentIn_sphereProj_edge hγ]
  have h := verticalPlane_image_smul_mem (γ : SL(2, ℤ)) (sphereLine e)
  have h' : verticalPlane '' {z : ℍ | γ • z ∈ sphereLine e} =
      verticalPlane '' {z : ℍ | (γ : SL(2, ℤ)) • z ∈ sphereLine e} := rfl
  rw [h', h]
  exact isGeodesicLine_image_smul _ (isGeodesicLine_verticalPlane_image_sphereLine e)

/-! ### The faces of the lifted triangulation -/

/-- The interior of the tile `i`: the open ideal triangle with vertices `-i`, `1 - i`, `∞`. -/
def sphereTileInterior (i : Fin 2) : Set ℍ :=
  {z | 0 < z.re + (i : ℕ) ∧ z.re + (i : ℕ) < 1 ∧
    (z.re + (i : ℕ)) * (1 - (z.re + (i : ℕ))) < z.im * z.im}

/-- The interiors of the tiles are open. -/
theorem isOpen_sphereTileInterior (i : Fin 2) : IsOpen (sphereTileInterior i) := by
  have hre : Continuous fun z : ℍ => z.re + ((i : ℕ) : ℝ) :=
    UpperHalfPlane.continuous_re.add continuous_const
  have him := UpperHalfPlane.continuous_im
  exact (isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter
    (isOpen_lt (hre.mul (continuous_const.sub hre)) (him.mul him)))

/-- The interior of a tile is contained in the tile. -/
theorem sphereTileInterior_subset (i : Fin 2) : sphereTileInterior i ⊆ sphereTile i :=
  fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

/-- A point of a tile is in its interior exactly when none of its barycentric coordinates
vanishes. -/
theorem mem_sphereTileInterior_iff {i : Fin 2} {z : ℍ} (hz : z ∈ sphereTile i) :
    z ∈ sphereTileInterior i ↔ ∀ m, (tileCoord i z hz).1 m ≠ 0 := by
  have hD := tileCoord_denom_pos i z
  obtain ⟨a0, a1, a2⟩ := tileCoord_apply i z hz
  obtain ⟨h1, h2, h3⟩ := hz
  constructor
  · rintro ⟨g1, g2, g3⟩ m
    have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
    rcases hm with rfl | rfl | rfl
    · rw [a0]
      exact div_ne_zero (by linarith) hD.ne'
    · rw [a1]
      exact div_ne_zero g1.ne' hD.ne'
    · rw [a2, sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hD.ne']
      intro h
      nlinarith
  · intro h
    have g0 := h 0
    have g1 := h 1
    have g2 := h 2
    rw [a0] at g0
    rw [a1] at g1
    rw [a2] at g2
    refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, lt_of_le_of_ne h3 ?_⟩
    · intro h0
      apply g1
      rw [← h0, zero_div]
    · intro h0
      apply g0
      rw [h0, sub_self, zero_div]
    · intro h0
      apply g2
      have e : 1 + z.im ^ 2 - (z.re + (i : ℕ)) * (1 - (z.re + (i : ℕ))) = 1 := by
        rw [h0]
        ring
      rw [e]
      norm_num

/-- The interior of a tile is the image under its chart of the points of the ideal triangle with
no vanishing barycentric coordinate. -/
theorem sphereTileInterior_eq_image (i : Fin 2) :
    sphereTileInterior i = tileChart i '' {a : idealTriangle | ∀ m, a.1 m ≠ 0} := by
  ext z
  constructor
  · intro hz
    have hz' := sphereTileInterior_subset i hz
    exact ⟨tileCoord i z hz', (mem_sphereTileInterior_iff hz').mp hz, tileChart_tileCoord hz'⟩
  · rintro ⟨a, ha, rfl⟩
    rw [mem_sphereTileInterior_iff (tileChart_mem i a), tileCoord_tileChart]
    exact ha

/-- The interiors of the tiles are preconnected. -/
theorem isPreconnected_sphereTileInterior (i : Fin 2) : IsPreconnected (sphereTileInterior i) := by
  rw [sphereTileInterior_eq_image]
  exact isPreconnected_coord_ne_zero.image _ (continuous_tileChart i).continuousOn

/-- The closure of the interior of a tile is the tile. -/
theorem closure_sphereTileInterior (i : Fin 2) : closure (sphereTileInterior i) = sphereTile i := by
  apply Set.Subset.antisymm
  · exact closure_minimal (sphereTileInterior_subset i) (isClosed_sphereTile i)
  · intro z hz
    have h1 : tileCoord i z hz ∈ closure {a : idealTriangle | ∀ m, a.1 m ≠ 0} := by
      rw [closure_coord_ne_zero]
      exact Set.mem_univ _
    have h2 := image_closure_subset_closure_image (continuous_tileChart i)
      (Set.mem_image_of_mem (tileChart i) h1)
    rw [tileChart_tileCoord hz, ← sphereTileInterior_eq_image] at h2
    exact h2

/-- A matrix of the level two group that sends a point of the interior of a tile into the
fundamental quadrilateral is the identity. -/
theorem eq_one_of_smul_of_mem_sphereTileInterior {i : Fin 2} {w : ℍ}
    (hw : w ∈ sphereTileInterior i) {γ : SL(2, ℤ)} (hγ : γ ∈ sanov) (h : γ • w ∈ sphereDomain) :
    γ = 1 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hw' : w ∈ sphereDomain := by
    rw [mem_sphereDomain_iff]
    rcases hi with rfl | rfl
    · exact Or.inl (sphereTileInterior_subset 0 hw)
    · exact Or.inr (sphereTileInterior_subset 1 hw)
  obtain ⟨g1, g2, g3⟩ := hw
  rcases pairing_of_mem hw' hγ h with h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h1, -, -⟩
  · exact eq_one_of_smul_eq hγ h1
  · rcases hi with rfl | rfl
    · simp only [Fin.val_zero, Nat.cast_zero, add_zero] at g1
      linarith
    · simp only [Fin.val_one, Nat.cast_one] at g1
      linarith
  · rcases hi with rfl | rfl
    · simp only [Fin.val_zero, Nat.cast_zero, add_zero] at g2
      linarith
    · simp only [Fin.val_one, Nat.cast_one] at g2
      linarith
  · rcases hi with rfl | rfl
    · simp only [Fin.val_zero, Nat.cast_zero, add_zero] at g1 g3
      rw [abs_of_pos g1] at h1
      nlinarith
    · simp only [Fin.val_one, Nat.cast_one] at g1 g2 g3
      rw [abs_of_neg (by linarith)] at h1
      nlinarith

/-- A point of the upper half-plane lies in the translate of the interior of a tile for at most
one matrix of the level two group and one tile. -/
theorem eq_of_smul_mem_sphereTileInterior {z : ℍ} {q₁ q₂ : sanov × Fin 2}
    (h1 : q₁.1 • z ∈ sphereTileInterior q₁.2) (h2 : q₂.1 • z ∈ sphereTileInterior q₂.2) :
    q₁ = q₂ := by
  obtain ⟨γ₁, i⟩ := q₁
  obtain ⟨γ₂, j⟩ := q₂
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have h2' : (γ₂ * γ₁⁻¹ : sanov) • γ₁ • z ∈ sphereTileInterior j := by
    rw [smul_smul, inv_mul_cancel_right]
    exact h2
  have h2'' : ((γ₂ * γ₁⁻¹ : sanov) : SL(2, ℤ)) • γ₁ • z ∈ sphereDomain := by
    rw [mem_sphereDomain_iff]
    rcases hj with rfl | rfl
    · exact Or.inl (sphereTileInterior_subset 0 h2')
    · exact Or.inr (sphereTileInterior_subset 1 h2')
  have key := eq_one_of_smul_of_mem_sphereTileInterior h1 (γ₂ * γ₁⁻¹ : sanov).2 h2''
  have key' : γ₂ * γ₁⁻¹ = 1 := Subtype.ext key
  obtain rfl : γ₂ = γ₁ := mul_inv_eq_one.mp key'
  have hij : i = j := by
    obtain ⟨a1, a2, -⟩ := h1
    obtain ⟨b1, b2, -⟩ := h2
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rfl
    · simp only [Fin.val_zero, Nat.cast_zero, add_zero] at a1
      simp only [Fin.val_one, Nat.cast_one] at b2
      linarith
    · simp only [Fin.val_zero, Nat.cast_zero, add_zero] at b1
      simp only [Fin.val_one, Nat.cast_one] at a2
      linarith
    · rfl
  rw [hij]

/-- The complement of the preimage of the edges of the sphere with three punctures is the union
of the translates of the interiors of the two tiles by the level two group. -/
theorem sphereProj_compl_edges :
    (sphereProj ⁻¹' ⋃ e, sphereTriangulation.edgeSet e)ᶜ =
      ⋃ q : sanov × Fin 2, {z : ℍ | q.1 • z ∈ sphereTileInterior q.2} := by
  ext z
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
    Prod.exists]
  constructor
  · intro h
    obtain ⟨γ, i, hγ⟩ := exists_smul_mem_sphereTile z
    refine ⟨γ, i, (mem_sphereTileInterior_iff hγ).mpr fun m hm => ?_⟩
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hm
    apply h (sphereSide i k)
    have e : sphereProj z = sphereTriangulation.faceMap i (tileCoord i (γ • z) hγ) :=
      sphereProjFun_eq z γ i hγ
    rw [e]
    exact sphereTriangulation.faceMap_mem_edgeSet hk
  · rintro ⟨γ, i, hγ⟩ e he
    have hγ' := sphereTileInterior_subset i hγ
    have hpos : ∀ m, 0 < (tileCoord i (γ • z) hγ').1 m := fun m =>
      lt_of_le_of_ne (idealTriangle_nonneg (tileCoord i (γ • z) hγ').2 m)
        (Ne.symm ((mem_sphereTileInterior_iff hγ').mp hγ m))
    have e' : sphereProj z = sphereTriangulation.faceMap i (tileCoord i (γ • z) hγ') :=
      sphereProjFun_eq z γ i hγ'
    rw [e'] at he
    exact sphereTriangulation.faceMap_notMem_edgeSet_of_pos hpos e he

/-- The component of a point in the complement of the preimage of the edges of the sphere with
three punctures is a translate of the interior of a tile. -/
theorem connectedComponentIn_sphereProj_face {x : ℍ} {q : sanov × Fin 2}
    (hx : q.1 • x ∈ sphereTileInterior q.2) :
    connectedComponentIn (sphereProj ⁻¹' ⋃ e, sphereTriangulation.edgeSet e)ᶜ x =
      {z : ℍ | q.1 • z ∈ sphereTileInterior q.2} := by
  rw [sphereProj_compl_edges]
  refine connectedComponentIn_iUnion_of_isOpen
    (A := fun q : sanov × Fin 2 => {z : ℍ | q.1 • z ∈ sphereTileInterior q.2}) ?_ ?_ ?_ hx
  · intro q
    exact (isOpen_sphereTileInterior q.2).preimage (continuous_const_smul q.1)
  · intro q₁ q₂ h
    exact Set.disjoint_left.mpr fun z h1 h2 => h (eq_of_smul_mem_sphereTileInterior h1 h2)
  · intro q
    have e1 : {z : ℍ | q.1 • z ∈ sphereTileInterior q.2} =
        (fun z : ℍ => q.1⁻¹ • z) '' sphereTileInterior q.2 := by
      ext z
      constructor
      · intro hz
        exact ⟨q.1 • z, hz, inv_smul_smul q.1 z⟩
      · rintro ⟨w, hw, rfl⟩
        show q.1 • q.1⁻¹ • w ∈ sphereTileInterior q.2
        rw [smul_inv_smul]
        exact hw
    rw [e1]
    exact (isPreconnected_sphereTileInterior q.2).image _
      (continuous_const_smul q.1⁻¹).continuousOn

/-- The closure of a translate of the interior of a tile is the translate of the tile. -/
theorem closure_smul_mem_sphereTileInterior (γ : sanov) (i : Fin 2) :
    closure {z : ℍ | γ • z ∈ sphereTileInterior i} = {z : ℍ | γ • z ∈ sphereTile i} := by
  have h := (Homeomorph.smul γ).preimage_closure (sphereTileInterior i)
  rw [closure_sphereTileInterior] at h
  exact h.symm

/-- The image in the upper half-space of a translate of a tile by the modular group is an ideal
triangle. -/
theorem isIdealTriangle_verticalPlane_image (γ : SL(2, ℤ)) (i : Fin 2) :
    IsIdealTriangle (verticalPlane '' {z : ℍ | γ • z ∈ sphereTile i}) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [verticalPlane_image_smul_mem, verticalPlane_image_sphereTile_zero]
    exact ⟨_, rfl⟩
  · have e : {z : ℍ | γ • z ∈ sphereTile 1} =
        {z : ℍ | (ModularGroup.T * γ) • z ∈ sphereTile 0} := by
      ext z
      show γ • z ∈ sphereTile 1 ↔ (ModularGroup.T * γ) • z ∈ sphereTile 0
      rw [mem_sphereTile_one_iff_T_smul, mul_smul]
    rw [e, verticalPlane_image_smul_mem, verticalPlane_image_sphereTile_zero]
    exact ⟨_, rfl⟩

/-- The inclusion of the upper half-plane in the upper half-space sends the closure of every
component of the complement of the preimage of the edges of the sphere with three punctures
homeomorphically onto an ideal triangle. -/
theorem verticalPlane_face (x : ℍ)
    (hx : x ∈ (sphereProj ⁻¹' ⋃ e, sphereTriangulation.edgeSet e)ᶜ) :
    Topology.IsEmbedding
        ((closure (connectedComponentIn
          (sphereProj ⁻¹' ⋃ e, sphereTriangulation.edgeSet e)ᶜ x)).domRestrict verticalPlane) ∧
      IsIdealTriangle (verticalPlane '' closure (connectedComponentIn
        (sphereProj ⁻¹' ⋃ e, sphereTriangulation.edgeSet e)ᶜ x)) := by
  refine ⟨isEmbedding_verticalPlane.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  have hx' := hx
  rw [sphereProj_compl_edges] at hx'
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx'
  rw [connectedComponentIn_sphereProj_face hq, closure_smul_mem_sphereTileInterior]
  exact isIdealTriangle_verticalPlane_image (q.1 : SL(2, ℤ)) q.2

/-! ### The holonomy of the sphere with three punctures -/

/-- The holonomy of the sphere with three punctures: the homomorphism from its fundamental group
to `SL(2, ℂ)` that sends the class of a loop to the inverse of the matrix of the level two group
that moves the base point `i` to the end of the lift of the loop starting from `i`. -/
noncomputable def sphereHolonomy :
    FundamentalGroup (IdealRealization sphereSide) (sphereProj UpperHalfPlane.I) →* SL(2, ℂ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)).comp
    (sanov.subtype.comp
      (((MulEquiv.inv' sanov).symm.toMonoidHom).comp
        (isQuotientCoveringMap_sphereProjFun.fundamentalGroupToMulOpposite
          (⟨UpperHalfPlane.I, rfl⟩ : sphereProjFun ⁻¹' {sphereProj UpperHalfPlane.I}))))

/-- The holonomy of the loop that follows the image of a path `a` of the upper half-plane from
the base point to `x` and returns along the image of a path `b` from the base point to `y`, when
`x` is the image of `y` under the matrix `γ₀` of the level two group: it is the inverse of
`γ₀`. -/
theorem sphereHolonomy_fromPath {x y : ℍ} (a : Path UpperHalfPlane.I x)
    (b : Path UpperHalfPlane.I y) (h : sphereProj x = sphereProj y) {γ₀ : sanov}
    (hγ : γ₀ • y = x) :
    sphereHolonomy (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((a.map sphereProj.continuous).cast rfl rfl).trans
        ((b.map sphereProj.continuous).symm.cast h rfl)))) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) ((γ₀⁻¹ : sanov) : SL(2, ℤ)) := by
  have hp := isQuotientCoveringMap_sphereProjFun
  set e₀ : sphereProjFun ⁻¹' {sphereProj UpperHalfPlane.I} := ⟨UpperHalfPlane.I, rfl⟩ with he₀
  set c : FundamentalGroup (IdealRealization sphereSide) (sphereProj UpperHalfPlane.I) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((a.map sphereProj.continuous).cast rfl rfl).trans
        ((b.map sphereProj.continuous).symm.cast h rfl))) with hc
  have hmono : hp.isCoveringMap.monodromy c e₀ =
      ⟨γ₀ • UpperHalfPlane.I, sphereProjFun_smul γ₀ UpperHalfPlane.I⟩ := by
    refine hp.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk
      (a.trans (((b.symm).map (continuous_const_smul γ₀)).cast hγ.symm rfl))) ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    show sphereProjFun ((a.trans (((b.symm).map (continuous_const_smul γ₀)).cast hγ.symm rfl)) t) =
      (((a.map sphereProj.continuous).cast rfl rfl).trans
        ((b.map sphereProj.continuous).symm.cast h rfl)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rfl
    · exact sphereProjFun_smul γ₀ _
  have h1 := hp.unop_fundamentalGroupToMulOpposite_smul (e := e₀) (γ := c)
  rw [hmono] at h1
  have h2 : MulOpposite.unop ((hp.fundamentalGroupToMulOpposite e₀) c) = γ₀ :=
    IsCancelSMul.right_cancel _ _ UpperHalfPlane.I h1
  show Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)
    (((MulEquiv.inv' sanov).symm ((hp.fundamentalGroupToMulOpposite e₀) c) : sanov) : SL(2, ℤ)) =
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) ((γ₀⁻¹ : sanov) : SL(2, ℤ))
  rw [← h2]
  rfl

/-- The inclusion of the upper half-plane in the upper half-space is equivariant for the
holonomy: for two points `x`, `y` of the upper half-plane over the same point of the sphere with
three punctures, the image of `y` is the image of `x` under the holonomy of the loop that follows
a path to `x` and returns along a path to `y`. -/
theorem verticalPlane_equivariant {x y : ℍ} (a : Path UpperHalfPlane.I x)
    (b : Path UpperHalfPlane.I y) (h : sphereProj x = sphereProj y) :
    verticalPlane y = sphereHolonomy (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((a.map sphereProj.continuous).cast rfl rfl).trans
        ((b.map sphereProj.continuous).symm.cast h rfl)))) • verticalPlane x := by
  obtain ⟨γ₀, hγ⟩ := sphereProj_eq_iff.mp h
  rw [sphereHolonomy_fromPath a b h hγ, ← verticalPlane_smul, ← hγ]
  show verticalPlane y = verticalPlane ((γ₀⁻¹ : sanov) • γ₀ • y)
  rw [inv_smul_smul]

/-- Every matrix of the level two group is the holonomy of a loop of the sphere with three
punctures. -/
theorem exists_sphereHolonomy_eq (γ₀ : sanov) :
    ∃ c, sphereHolonomy c = Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (γ₀ : SL(2, ℤ)) := by
  have h : sphereProj (γ₀⁻¹ • UpperHalfPlane.I) = sphereProj UpperHalfPlane.I :=
    sphereProjFun_smul γ₀⁻¹ UpperHalfPlane.I
  refine ⟨_, (sphereHolonomy_fromPath (PathConnectedSpace.somePath UpperHalfPlane.I
    (γ₀⁻¹ • UpperHalfPlane.I)) (Path.refl UpperHalfPlane.I) h (γ₀ := γ₀⁻¹) rfl).trans ?_⟩
  rw [inv_inv]

/-- The holonomy of the sphere with three punctures is injective. -/
theorem sphereHolonomy_injective : Function.Injective sphereHolonomy := by
  have hp := isQuotientCoveringMap_sphereProjFun
  have h1 : Function.Injective (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) :
      SL(2, ℤ) → SL(2, ℂ)) := by
    intro g g' hg
    apply Subtype.ext
    ext i j
    have := congrArg (fun m : SL(2, ℂ) => m i j) hg
    exact Int.cast_injective (α := ℂ) this
  exact h1.comp (Subtype.val_injective.comp ((MulEquiv.inv' sanov).symm.injective.comp
    (hp.fundamentalGroupToMulOpposite_injective _)))

/-- Every value of the holonomy of the sphere with three punctures is a matrix of the level two
group. -/
theorem exists_mem_sanov_eq_sphereHolonomy
    (c : FundamentalGroup (IdealRealization sphereSide) (sphereProj UpperHalfPlane.I)) :
    ∃ γ ∈ sanov, Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ = sphereHolonomy c :=
  ⟨_, Subtype.property _, rfl⟩

/-- The translation by `2` of the level two group, as a complex matrix. -/
theorem map_translation :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) translation).1 = !![1, 2; 0, 1] := by
  ext i j
  have h : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) translation).1 i j =
      ((translation i j : ℤ) : ℂ) := rfl
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [translation]

/-- The matrix `parabolicZero` of the level two group, as a complex matrix. -/
theorem map_parabolicZero :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) parabolicZero).1 = !![1, 0; 2, 1] := by
  ext i j
  have h : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) parabolicZero).1 i j =
      ((parabolicZero i j : ℤ) : ℂ) := rfl
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [parabolicZero]

/-- No edge of the sphere with three punctures is a boundary edge: every edge is a side of both
triangles. -/
theorem not_isBoundaryEdge_sphere (e : Fin 3) : ¬ sphereTriangulation.IsBoundaryEdge e := by
  rintro ⟨p, -, hp⟩
  have h1 := hp ((0 : Fin 2), e) rfl
  have h2 := hp ((1 : Fin 2), -e) (by show sphereSide 1 (-e) = e; simp [sphereSide])
  rw [← h2] at h1
  have h3 : (0 : Fin 2) = 1 := congrArg Prod.fst h1
  exact absurd h3 (by decide)

/-- The fundamental group of the sphere with three punctures is isomorphic to the level two
group. -/
theorem nonempty_fundamentalGroup_sphere_mulEquiv :
    Nonempty (FundamentalGroup (IdealRealization sphereSide) (sphereProj UpperHalfPlane.I) ≃*
      sanov) :=
  ⟨(isQuotientCoveringMap_sphereProjFun.fundamentalGroupEquiv
    (⟨UpperHalfPlane.I, rfl⟩ : sphereProjFun ⁻¹' {sphereProj UpperHalfPlane.I})).trans
      (MulEquiv.inv' sanov).symm⟩

end Sphere

end Pleated

end Hyperbolic
