import Canon.Lemmas.FurtherNotions.FermionTwist.CoreSigns
import Canon.Lemmas.Supergeometry.Line.HarmonicSpinors
import Canon.Lemmas.Supergeometry.Line.NoClosedSpinors

/-!
# Harmonic spinors as functions that are constant up to signs

Over a point a harmonic spinor is near each point a multiple of the odd coordinate of the chart
around the point.  Its coefficients are constant up to the signs between the charts.

## Main definitions

* `FurtherNotions.coefficients hS h s`: the coefficients of harmonic spinors at the points of a set.

## Main results

* `FurtherNotions.exists_coefficients_eq`: every function that is constant up to signs on a set of
  points consists of the coefficients of a harmonic spinor near the set.
-/

open TopologicalSpace Set Filter Topology Supermanifold
open SuperCommAlgebra (LinePoint LineIsometry)

noncomputable section

namespace FurtherNotions

theorem units_smul_eq (ε : ℤˣ) (r : ℝ) : ε • r = r * ((ε : ℤ) : ℝ) := by
  rw [Units.smul_def, zsmul_eq_mul, mul_comm]

theorem isMultipleAt_symm {M : Supermanifold.{0}} {U V : Opens M.space} {a : M.functions U}
    {b : M.functions V} {x : M.space} {ε : ℤˣ} (h : IsMultipleAt a b x ((ε : ℤ) : ℝ)) :
    IsMultipleAt b a x ((ε : ℤ) : ℝ) := by
  obtain ⟨W, hW, hW', hx, e⟩ := h
  refine ⟨W, hW', hW, hx, ?_⟩
  rw [e, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_smul]

variable {S : Supermanifold.{0}}

/-- Over a point the odd coordinates of two charts differ by the sign. -/
theorem HasSign.isMultipleAt [Subsingleton S.space] (hS : S.oddDim = 0) {M : Supermanifold.{0}}
    {p : Supermanifold.Hom M S} {c c' : LineChart M} {y : M.space} {ε : ℤˣ}
    (h : HasSign p c c' y ε) : IsMultipleAt c'.coords.odd c.coords.odd y ((ε : ℤ) : ℝ) := by
  obtain ⟨V, g, ⟨W, hc, hc', hV, hy, e⟩, hg⟩ := h
  have hη : g.translation = 0 := by
    obtain ⟨r, hr⟩ := exists_eq_algebraMap hS g.translation
    have h := g.oddIsometry.parity_translation
    rw [show g.oddIsometry.translation = _ from hr, AlgEquiv.commutes, eq_neg_iff_add_eq_zero,
      ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h
    exact hr.trans h
  refine ⟨W, hc', hc, hy, (congrArg LinePoint.odd e).trans ?_⟩
  change p.pullTo hV g.translation + p.pullTo hV g.sign * M.restrict hc c.coords.odd = _
  rw [hη, hg, map_zero, zero_add, map_intCast, Int.cast_smul_eq_zsmul, zsmul_eq_mul]

variable {Y : LineFamily S} {A : Set Y.total.space} {U : Opens Y.total.space}

theorem existsUnique_coefficient (hS : S.oddDim = 0) {a : Y.total.functions U}
    (ha : a ∈ harmonicSpinors Y U) {x : Y.total.space} (hx : x ∈ U) :
    ∃! r, IsMultipleAt a (nearChart Y x).coords.odd x r :=
  existsUnique_of_exists_of_unique
    (exists_isMultipleAt hS ha (nearChart_mem Y x) (mem_nearChart Y x) hx)
    fun _ _ => (Y.isOpenEmbedding _ (nearChart_mem Y x)).eq_of_isMultipleAt

variable [Subsingleton S.space] (hS : S.oddDim = 0)

include hS

theorem isMultipleAt_chartSign {x y : Y.total.space} (h : y ∈ (nearChart Y x).domain) :
    IsMultipleAt (nearChart Y x).coords.odd (nearChart Y y).coords.odd y
      ((chartSign Y x y : ℤ) : ℝ) :=
  isMultipleAt_symm ((hasSign_chartSign h).isMultipleAt hS)

/-- The coefficients of a harmonic spinor are constant up to the signs between the charts. -/
theorem eventually_coefficient {a : Y.total.functions U} {x : Y.total.space} {r : ℝ}
    (h : IsMultipleAt a (nearChart Y x).coords.odd x r) :
    ∀ᶠ y in 𝓝 x, IsMultipleAt a (nearChart Y y).coords.odd y (chartSign Y x y • r) := by
  obtain ⟨W, hW, hW', hx, e⟩ := h
  filter_upwards [W.2.mem_nhds hx] with y hy
  rw [units_smul_eq]
  exact IsMultipleAt.trans ⟨W, hW, hW', hy, e⟩ (isMultipleAt_chartSign hS (hW' hy))

/-- The coefficients of harmonic spinors at the points of a set, in the charts around them. -/
def coefficients (hA : A ⊆ U) (s : S.space) :
    harmonicSpinors Y U →ₗ[ℝ] (signs Y A).spinors (fun x => Y.proj x.1) ℝ s where
  toFun a := ⟨fun x => (existsUnique_coefficient hS a.2 (hA x.1.2)).choose, fun x => by
    have h := (existsUnique_coefficient hS a.2 (hA x.1.2)).choose_spec.1
    filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).continuousAt.eventually
      (eventually_coefficient hS h)] with y hy
    exact ((existsUnique_coefficient hS a.2 (hA y.1.2)).choose_spec.2 _ hy).symm⟩
  map_add' a b := Subtype.ext (funext fun x =>
    ((existsUnique_coefficient hS (a + b).2 (hA x.1.2)).choose_spec.2 _
      ((existsUnique_coefficient hS a.2 (hA x.1.2)).choose_spec.1.add
        (existsUnique_coefficient hS b.2 (hA x.1.2)).choose_spec.1)).symm)
  map_smul' r a := Subtype.ext (funext fun x =>
    ((existsUnique_coefficient hS (r • a).2 (hA x.1.2)).choose_spec.2 _
      ((existsUnique_coefficient hS a.2 (hA x.1.2)).choose_spec.1.smul r)).symm)

theorem isMultipleAt_coefficients (hA : A ⊆ U) {s : S.space} (a : harmonicSpinors Y U)
    (x : {x : A // Y.proj x.1 = s}) :
    IsMultipleAt a.1 (nearChart Y x.1).coords.odd x.1.1 ((coefficients hS hA s a).1 x) :=
  (existsUnique_coefficient hS a.2 (hA x.1.2)).choose_spec.1

theorem coefficients_eq_iff (hA : A ⊆ U) {s : S.space} {a : harmonicSpinors Y U}
    {h : (signs Y A).spinors (fun x => Y.proj x.1) ℝ s} : coefficients hS hA s a = h ↔
      ∀ x, IsMultipleAt a.1 (nearChart Y x.1.1).coords.odd x.1.1 (h.1 x) := by
  refine ⟨?_, fun h' => Subtype.ext (funext fun x =>
    ((existsUnique_coefficient hS a.2 (hA x.1.2)).choose_spec.2 _ (h' x)).symm)⟩
  rintro rfl x
  exact isMultipleAt_coefficients hS hA a x

/-- On a connected open set near a point the odd coordinates of two charts differ by one sign. -/
theorem restrict_odd_eq {x y : Y.total.space} {D : Opens Y.total.space} (hy : y ∈ D)
    (h : D ≤ (nearChart Y x).domain) (h' : D ≤ (nearChart Y y).domain)
    (hD : IsPreconnected (D : Set Y.total.space)) :
    Y.total.restrict h (nearChart Y x).coords.odd =
      ((chartSign Y x y : ℤ) : ℝ) • Y.total.restrict h' (nearChart Y y).coords.odd := by
  have hx : (nearChart Y x).coords.odd ∈ harmonicSpinors Y (nearChart Y x).domain :=
    mem_harmonicSpinors_of_exists hS fun z hz => ⟨_, nearChart_mem Y x, hz, 1, _, le_rfl, le_rfl,
      hz, (one_smul ℝ _).symm⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (restrict_mem_span hS hx (nearChart_mem Y y) h h' hD)
  rw [← hr, (Y.isOpenEmbedding _ (nearChart_mem Y y)).eq_of_isMultipleAt ⟨D, h, h', hy, hr.symm⟩
    (isMultipleAt_chartSign hS (h hy))]

/-- Every function that is constant up to signs on a set of points consists of the coefficients of a
harmonic spinor near the set. -/
theorem exists_coefficients_eq {s : S.space}
    (h : (signs Y A).spinors (fun x => Y.proj x.1) ℝ s) :
    ∃ (U : Opens Y.total.space) (hA : A ⊆ U) (a : harmonicSpinors Y U),
      coefficients hS hA s a = h := by
  let := metrizableSpaceMetric Y.total.space
  let v (x : A) : ℝ := h.1 ⟨x, Subsingleton.elim _ _⟩
  have hv (x : A) : ∀ᶠ y in 𝓝 x.1, y ∈ (nearChart Y x).domain ∧
      ∀ hy : y ∈ A, v ⟨y, hy⟩ = chartSign Y x y • v x := by
    refine Eventually.and ((nearChart Y x).domain.2.mem_nhds (mem_nearChart Y x)) ?_
    have e := h.2 ⟨x, Subsingleton.elim _ _⟩
    rw [(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).nhds_eq_comap,
      eventually_comap] at e
    exact e.mono fun y he hy => he ⟨⟨y, hy⟩, Subsingleton.elim _ _⟩ rfl
  choose r hr hrv using fun x => Metric.eventually_nhds_iff_ball.1 (hv x)
  choose D hxD hD hDr hP using fun x : A => (Y.isOpenEmbedding _ (nearChart_mem Y x)).exists_box
    (mem_nearChart Y x) (Metric.ball_mem_nhds x.1 (div_pos (hr x) three_pos))
  have hconn (x) : IsPreconnected (D x : Set Y.total.space) := by
    convert hP x s using 1
    exact Set.ext fun z => ⟨fun h => ⟨h, Subsingleton.elim _ _⟩, And.left⟩
  let b (x : A) : Y.total.functions (D x) :=
    v x • Y.total.restrict (hD x) (nearChart Y x).coords.odd
  have key (x y : A) (hxy : r y ≤ r x) {z} (hz : z ∈ D x ⊓ D y) :
      Y.total.restrict (inf_le_left : D x ⊓ D y ≤ D x) (b x) =
        Y.total.restrict (inf_le_right : D x ⊓ D y ≤ D y) (b y) := by
    have hy : (D y : Set Y.total.space) ⊆ Metric.ball x.1 (r x) := fun w hw => by
      have h₁ := Metric.mem_ball.1 (hDr y hw)
      have h₂ := Metric.mem_ball.1 (hDr x hz.1)
      have h₃ := Metric.mem_ball.1 (hDr y hz.2)
      have h₄ := dist_triangle4 w y.1 z x.1
      rw [dist_comm y.1 z] at h₄
      exact Metric.mem_ball.2 (by linarith)
    have h' : D y ≤ (nearChart Y x).domain := fun w hw => (hrv x w (hy hw)).1
    have e := congrArg (Y.total.restrict (inf_le_right : D x ⊓ D y ≤ D y))
      (restrict_odd_eq hS (hxD y) h' (hD y) (hconn y))
    rw [Y.total.restrict_restrict, map_smul] at e
    rw [map_smul, map_smul, Y.total.restrict_restrict, e, smul_smul,
      (hrv x y.1 (hy (hxD y))).2 y.2, units_smul_eq]
  obtain ⟨a, ha, -⟩ := Y.total.glue D b fun x y => by
    by_cases hz : ∃ z, z ∈ D x ⊓ D y
    swap
    · exact (Y.total.subsingleton_functions fun z h => (hz ⟨z, h⟩).elim).elim _ _
    obtain ⟨z, hz⟩ := hz
    obtain h | h := le_total (r y) (r x)
    · exact key x y h hz
    · have e := congrArg (Y.total.restrict (inf_comm (D x) (D y)).le) (key y x h hz.symm)
      rw [Y.total.restrict_restrict, Y.total.restrict_restrict] at e
      exact e.symm
  have ha' (x : A) {y} (hy : y ∈ D x) : IsMultipleAt a (nearChart Y x).coords.odd y (v x) :=
    ⟨D x, le_iSup D x, hD x, hy, ha x⟩
  refine ⟨iSup D, fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxD _⟩, ⟨a, ?_⟩, ?_⟩
  · exact mem_harmonicSpinors_of_exists hS fun y hy =>
      let ⟨x, hx⟩ := Opens.mem_iSup.1 hy
      ⟨_, nearChart_mem Y x, hD x hx, _, ha' x hx⟩
  · exact (coefficients_eq_iff hS _).2 fun x => ha' x.1 (hxD _)

section Closed

variable {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}

/-- The harmonic spinors on the closed components are the functions that are constant up to signs
and vanish on the boundary of the core. -/
theorem exists_mem_closedSpinors {s : S.space}
    (h : (signs B.family B.core).spinors (fun x => B.family.proj x.1) ℝ s)
    (h0 : ∀ x, x.1.1 ∈ frontier B.core → h.1 x = 0) : ∃ a ∈ B.closedSpinors,
      ∀ x, IsMultipleAt a (nearChart B.family x.1.1).coords.odd x.1.1 (h.1 x) := by
  classical
  let v (x : B.family.total.space) : ℝ :=
    if hx : x ∈ B.core then h.1 ⟨⟨x, hx⟩, Subsingleton.elim _ _⟩ else 0
  have hv : (fun x => v x.1.1) ∈
      (signs B.family univ).spinors (fun x => B.family.proj x.1) ℝ s := fun x => by
    suffices h : ∀ᶠ y in 𝓝 x.1.1, v y = chartSign B.family x.1.1 y • v x.1.1 from
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt.eventually h
    by_cases hx : x.1.1 ∈ B.core
    · have e := h.2 ⟨⟨x.1.1, hx⟩, Subsingleton.elim _ _⟩
      rw [(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).nhds_eq_comap,
        eventually_comap] at e
      by_cases hi : x.1.1 ∈ interior B.core
      · filter_upwards [e, mem_interior_iff_mem_nhds.1 hi] with y he hy
        simp only [v, dif_pos hx, dif_pos hy]
        exact he ⟨⟨y, hy⟩, Subsingleton.elim _ _⟩ rfl
      · have hx0 : h.1 ⟨⟨x.1.1, hx⟩, Subsingleton.elim _ _⟩ = 0 :=
          h0 _ ⟨subset_closure hx, hi⟩
        filter_upwards [e] with y he
        simp only [v, dif_pos hx, hx0, smul_zero]
        split_ifs with hy
        · exact (he ⟨⟨y, hy⟩, Subsingleton.elim _ _⟩ rfl).trans
            ((congrArg _ hx0).trans (smul_zero _))
        · rfl
    · filter_upwards [B.isClosed_core.isOpen_compl.mem_nhds hx] with y hy
      simp only [v, dif_neg hx, dif_neg hy, smul_zero]
  obtain ⟨U, hU, ⟨a, ha⟩, e⟩ := exists_coefficients_eq hS ⟨_, hv⟩
  obtain rfl : U = ⊤ := top_unique hU
  rw [coefficients_eq_iff] at e
  replace e (x) : IsMultipleAt a (nearChart B.family x).coords.odd x (v x) :=
    e ⟨⟨x, trivial⟩, Subsingleton.elim _ _⟩
  refine ⟨a, ⟨ha, fun W hW => eq_of_locally_eq fun x hx => ?_⟩, fun x => ?_⟩
  · have h := e x
    simp only [v, dif_neg fun h => disjoint_left.1 hW hx h] at h
    obtain ⟨V, h₁, h₂, hxV, e'⟩ := h
    have e'' := congrArg (B.family.total.restrict (inf_le_left : V ⊓ W ≤ V)) e'
    rw [zero_smul, map_zero, B.family.total.restrict_restrict] at e''
    exact ⟨V ⊓ W, inf_le_right, ⟨hxV, hx⟩, by
      rw [map_zero, B.family.total.restrict_restrict, e'']⟩
  · convert e x.1.1
    simp only [v, dif_pos x.1.2]

variable {a : B.family.total.functions ⊤}

omit [Subsingleton S.space] in
/-- The harmonic spinors on the closed components vanish on the boundary of the core. -/
theorem isMultipleAt_zero_of_mem_frontier (ha : a ∈ B.closedSpinors) {x : B.family.total.space}
    (hx : x ∈ frontier B.core) : IsMultipleAt a (nearChart B.family x).coords.odd x 0 := by
  obtain ⟨r, W, hW, hW', hxW, e⟩ :=
    exists_isMultipleAt hS ha.1 (nearChart_mem B.family x) (mem_nearChart B.family x) trivial
  have hc : x ∈ closure B.coreᶜ := closure_compl (s := B.core) ▸ hx.2
  obtain ⟨z, hzW, hz⟩ := mem_closure_iff.1 hc W W.2 hxW
  obtain rfl : r = 0 := (B.family.isOpenEmbedding _ (nearChart_mem B.family x)).eq_of_isMultipleAt
    ⟨W, hW, hW', hzW, e⟩ (LineBordism.isMultipleAt_zero ha hz (hW' hzW))
  exact ⟨W, hW, hW', hxW, e⟩

omit [Subsingleton S.space] hS in
/-- The harmonic spinors on the closed components are determined by their coefficients on the
core. -/
theorem eq_zero_of_isMultipleAt_core (ha : a ∈ B.closedSpinors)
    (h : ∀ x ∈ B.core, IsMultipleAt a (nearChart B.family x).coords.odd x 0) : a = 0 := by
  refine eq_of_locally_eq fun x _ => ?_
  have h : IsMultipleAt a (nearChart B.family x).coords.odd x 0 := by
    by_cases hx : x ∈ B.core
    · exact h x hx
    · exact LineBordism.isMultipleAt_zero ha hx (mem_nearChart B.family x)
  obtain ⟨W, hW, hW', hxW, e⟩ := h
  exact ⟨W, hW, hxW, by rw [e, zero_smul, map_zero]⟩

end Closed

end FurtherNotions

end
