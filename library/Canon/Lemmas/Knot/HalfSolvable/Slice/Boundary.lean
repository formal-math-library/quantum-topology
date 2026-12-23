/-
The boundary of the glued four-manifold of a metabolic Seifert surface is the zero surgery.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.BoundaryModel
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.TubeBoundary

/-!
# The boundary of `B⁴ ∪ (H × S¹)`

Let `T` be a tube of a knot of the 3-sphere and `β : F × [-1, 1] → exterior` a band about a
surface `F` that meets the boundary torus exactly over the rim, in the arc
`T (t, exp (i · arctan s))`.  Let `Σ` be the union of a copy of `F` and of a disc along the rim,
and let two arcs make up the circle.  Then the sphere minus the open band, glued to
`Σ × S¹` minus the open part `F × arc` along the two copies of the edge of the band, is the zero
surgery: the part `F × (other arc)` fills the band, and the tube and `disc × S¹` together make
the new solid torus, split as in `BoundaryModel`.

## Main results

* `Knot.SliceBoundary.nonempty_homeomorph_zeroSurgerySpace`.
-/

open Set Metric Topology Manifold3 SolidTorusExtension
open scoped Manifold

noncomputable section

namespace Knot.SliceBoundary

open CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} (T : Tube L) {F S : Type*} [TopologicalSpace F]
  [TopologicalSpace S]

/-- The band over the open interval, in the exterior. -/
def openBand (β : C(F × Iv, T.exterior)) : Set T.exterior :=
  β '' {q | -1 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1}

/-- The sphere minus the band over the open interval and off the rim. -/
def cutSphere (rim : C(Circle, F)) (β : C(F × Iv, T.exterior)) : Set Sphere₃ :=
  ((fun q => (β q).1) '' {q | q.1 ∉ range rim ∧ -1 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1})ᶜ

/-- The product of the closed surface with the circle, minus `F × arc`. -/
def cutSide (δ : C(Disc, S)) (jArc : C(Iv, Circle)) : Set (S × Circle) :=
  {q | q.1 ∈ range δ ∨ q.2 ∈ range jArc}

variable {T}

/-- The two end parameters. -/
theorem end_or_mem_open (s : Iv) :
    ((s : ℝ) = -1 ∨ (s : ℝ) = 1) ∨ (-1 < (s : ℝ) ∧ (s : ℝ) < 1) := by
  rcases s.2.1.eq_or_lt with h | h
  · exact .inl (.inl h.symm)
  · rcases s.2.2.eq_or_lt with h' | h'
    · exact .inl (.inr h')
    · exact .inr ⟨h, h'⟩

theorem not_end_of_mem_open {s : Iv} (h : -1 < (s : ℝ) ∧ (s : ℝ) < 1) :
    ¬((s : ℝ) = -1 ∨ (s : ℝ) = 1) := by
  rintro (e | e) <;> linarith [h.1, h.2]

/-- The seam of the surgery in the coordinates of the framing torus. -/
theorem toSurgery_eq_newTorus {x : T.exterior} {u : Disc} {v : Circle} :
    T.toSurgery x = T.newTorus (u, v) ↔
      ∃ z : Circle, x = T.framingTorus (z, v) ∧ u = circleToDisc z := by
  rw [Tube.toSurgery_eq_newTorus_iff]
  constructor
  · rintro ⟨t, hx, hu⟩
    exact ⟨Circle.exp t, Subtype.ext (hx.trans (T.framingTorus_exp t v).symm),
      Subtype.ext (hu.trans (Circle.coe_exp t).symm)⟩
  · rintro ⟨z, rfl, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    exact ⟨t, T.framingTorus_exp t v, Circle.coe_exp t⟩

/-- A point of the exterior lies on the solid torus only as a point of the framing torus. -/
theorem solidTorusMap_eq_exterior {w : Disc} {z : Circle} {x : T.exterior}
    (h : T.solidTorusMap 0 (w, z) = x) :
    ∃ v : Circle, w = circleToDisc v ∧ x = T.framingTorus (z, v) := by
  have hm : T.solidTorusMap 0 (w, z) ∈ T.exterior := h ▸ x.2
  have h1 : 1 ≤ ‖(w : ℂ)‖ := T.apply_mem_exterior_iff.1 hm
  refine ⟨⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 w.2) h1)⟩, rfl,
    Subtype.ext h.symm⟩

/-- A point of the sphere is in the exterior or in the solid torus. -/
theorem mem_exterior_or_solidTorus (x : Sphere₃) :
    x ∈ T.exterior ∨ ∃ p, T.solidTorusMap 0 p = x := by
  by_cases h : x ∈ T.exterior
  · exact .inl h
  · rw [Tube.exterior, mem_compl_iff, not_not, Tube.openTube, mem_iUnion] at h
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := h
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact .inr ⟨(⟨w, ball_subset_closedBall hw⟩, Circle.exp t), T.solidTorusMap_exp 0 _ t⟩

/-- The product of a number in `[0, 1]` and a point of the disc. -/
def scaleDisc (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (x : Disc) : Disc :=
  ⟨(r : ℂ) * x.1, mem_closedBall_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact mul_le_one₀ hr.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2))⟩

theorem edgeRadial_bounds (s : Iv) : 0 ≤ edgeRadial s ∧ edgeRadial s ≤ 1 :=
  ⟨le_trans (by norm_num) (radial_mem _).1, (radial_mem _).2⟩

theorem radial_bounds (w : Disc) : 0 ≤ radial w ∧ radial w ≤ 1 :=
  ⟨le_trans (by norm_num) (radial_mem w).1, (radial_mem w).2⟩

/-- The sources of the five pieces: the tube, the exterior minus the open band, the band, and
the two halves of `disc × S¹`. -/
abbrev Pieces (β : C(F × Iv, T.exterior)) : Type _ :=
  (Disc × Circle) ⊕ ↥(openBand T β)ᶜ ⊕ (F × Iv) ⊕ (Disc × Iv) ⊕ (Disc × Iv)

variable (T) in
/-- The pieces in the zero surgery. -/
def toModel (β : C(F × Iv, T.exterior)) : Pieces β → T.ZeroSurgerySpace :=
  Sum.elim (fun p => T.newTorus
      (scaleDisc (radial p.1) (radial_bounds _) (circleToDisc p.2), angle p.1)) <|
    Sum.elim (fun x => T.toSurgery x.1) <|
    Sum.elim (fun q => T.toSurgery (β q)) <|
    Sum.elim (fun q => T.newTorus (scaleDisc (edgeRadial q.2) (edgeRadial_bounds _) q.1,
      edgeAngle q.2))
      fun q => T.newTorus (q.1, arcPoint q.2)

theorem continuous_toModel (β : C(F × Iv, T.exterior)) : Continuous (toModel T β) := by
  have h1 := continuous_radial
  have h2 := continuous_angle
  have h3 := continuous_edge.1
  have h4 := continuous_edge.2
  have h5 := continuous_arcPoint
  refine continuous_sumElim.2 ⟨T.newTorus.continuous.comp ?_, continuous_sumElim.2
    ⟨T.toSurgery.continuous.comp continuous_subtype_val, continuous_sumElim.2
      ⟨T.toSurgery.continuous.comp β.continuous, continuous_sumElim.2
        ⟨T.newTorus.continuous.comp ?_, T.newTorus.continuous.comp ?_⟩⟩⟩⟩
  · refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    change Continuous fun p : Disc × Circle => (radial p.1 : ℂ) * (p.2 : ℂ)
    fun_prop
  · refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    fun_prop
  · fun_prop

variable {rim : C(Circle, F)} {β : C(F × Iv, T.exterior)} {iArc jArc : C(Iv, Circle)}
  {ι : C(F, S)} {δ : C(Disc, S)} {Z : Type*} [TopologicalSpace Z]
  {f₁ : C(cutSphere T rim β, Z)} {f₂ : C(cutSide δ jArc, Z)}

/-- The band meets the framing torus only over the rim, in the arc. -/
theorem band_eq_framingTorus
    (hrim : ∀ z s, β (rim z, s) = T.framingTorus (z, arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus → q.1 ∈ range rim)
    {q : F × Iv} {z v : Circle} (h : β q = T.framingTorus (z, v)) :
    q.1 = rim z ∧ v = arcPoint q.2 := by
  obtain ⟨z', hz⟩ := htor q ⟨_, h.symm⟩
  obtain ⟨p, s⟩ := q
  simp only at hz
  subst hz
  rw [hrim] at h
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 (T.isClosedEmbedding_framingTorus.injective h)
  exact ⟨rfl, h2.symm⟩

/-- The tube lies in the cut sphere. -/
theorem solidTorusMap_mem_cutSphere
    (hrim : ∀ z s, β (rim z, s) = T.framingTorus (z, arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus → q.1 ∈ range rim) (p : Disc × Circle) :
    T.solidTorusMap 0 p ∈ cutSphere T rim β := by
  rintro ⟨q, ⟨hq, -⟩, h⟩
  obtain ⟨v, -, hx⟩ := solidTorusMap_eq_exterior (x := β q) h.symm
  exact hq ⟨p.2, (band_eq_framingTorus hrim htor hx).1.symm⟩

/-- The exterior minus the open band lies in the cut sphere. -/
theorem val_mem_cutSphere (x : ↥(openBand T β)ᶜ) : (x.1 : Sphere₃) ∈ cutSphere T rim β := by
  rintro ⟨q, ⟨-, hq⟩, h⟩
  exact x.2 ⟨q, hq, Subtype.ext h⟩

variable (f₁ f₂) in
/-- The pieces in the glued space. -/
def toGlued (hrim : ∀ z s, β (rim z, s) = T.framingTorus (z, arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus → q.1 ∈ range rim)
    (ι : C(F, S)) (iArc : C(Iv, Circle)) : Pieces β → Z :=
  Sum.elim (fun p => f₁ ⟨_, solidTorusMap_mem_cutSphere hrim htor p⟩) <|
    Sum.elim (fun x => f₁ ⟨_, val_mem_cutSphere x⟩) <|
    Sum.elim (fun q => f₂ ⟨(ι q.1, jArc q.2), .inr (mem_range_self _)⟩) <|
    Sum.elim (fun q => f₂ ⟨(δ q.1, iArc q.2), .inl (mem_range_self _)⟩)
      fun q => f₂ ⟨(δ q.1, jArc q.2), .inl (mem_range_self _)⟩

theorem continuous_toGlued (hrim : ∀ z s, β (rim z, s) = T.framingTorus (z, arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus → q.1 ∈ range rim) :
    Continuous (toGlued f₁ f₂ hrim htor ι iArc) := by
  have h := T.continuous_solidTorusMap 0
  refine continuous_sumElim.2 ⟨?_, continuous_sumElim.2 ⟨?_, continuous_sumElim.2
    ⟨?_, continuous_sumElim.2 ⟨?_, ?_⟩⟩⟩⟩ <;> fun_prop

/-- A radius below one stays below one after scaling. -/
theorem scaleDisc_eq_circle {r : ℝ} {hr : 0 ≤ r ∧ r ≤ 1} {x : Disc} {z : Circle}
    (h : scaleDisc r hr x = circleToDisc z) : r = 1 ∧ x = circleToDisc z := by
  have h' : (r : ℂ) * x.1 = z := congrArg Subtype.val h
  have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  have hn : r * ‖x.1‖ = 1 := by
    have := congrArg norm h'
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1, Circle.norm_coe]
      at this
  obtain rfl : r = 1 := le_antisymm hr.2 (by nlinarith [norm_nonneg x.1])
  exact ⟨rfl, Subtype.ext (by simpa [circleToDisc] using h')⟩

theorem scaleDisc_one {hr : 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1} (x : Disc) : scaleDisc 1 hr x = x :=
  Subtype.ext (by simp [scaleDisc])

/-- The first half of `disc × S¹` at an end is the second half. -/
theorem scaleDisc_edge {s : Iv} (h : (s : ℝ) = -1 ∨ (s : ℝ) = 1) (x : Disc) :
    scaleDisc (edgeRadial s) (edgeRadial_bounds s) x = x := by
  have := (edgeRadial_eq_one_iff s).2 h
  exact Subtype.ext (by simp [scaleDisc, this])

theorem circleToDisc_injective {z z' : Circle} (h : circleToDisc z = circleToDisc z') : z = z' :=
  Circle.ext (congrArg (fun w : Disc => w.1) h)

/-- What the hypotheses of the theorem give about the two parts: their gluing. -/
structure GluingData (f₁ : C(cutSphere T rim β, Z)) (f₂ : C(cutSide δ jArc, Z))
    (ι : C(F, S)) (iArc : C(Iv, Circle)) : Prop where
  /-- The band over the rim is the arc of the framing torus. -/
  hrim : ∀ z s, β (rim z, s) = T.framingTorus (z, arcPoint s)
  /-- The band meets the torus only over the rim. -/
  htor : ∀ q, β q ∈ range T.framingTorus → q.1 ∈ range rim
  /-- The band is injective. -/
  hβ : Function.Injective β
  /-- The surface is injective in the closed surface. -/
  hι : Function.Injective ι
  /-- The disc is injective in the closed surface. -/
  hδ : Function.Injective δ
  /-- Surface and disc meet along the rim. -/
  hιδ : ∀ p x, ι p = δ x ↔ ∃ z, p = rim z ∧ x = circleToDisc z
  /-- Surface and disc cover the closed surface. -/
  hcovS : range ι ∪ range δ = univ
  /-- The band arc is injective. -/
  hi : Function.Injective iArc
  /-- The other arc is injective. -/
  hj : Function.Injective jArc
  /-- The arcs cover the circle. -/
  hcovC : range iArc ∪ range jArc = univ
  /-- The arcs meet at their ends. -/
  hij : ∀ s t : Iv, iArc s = jArc t ↔ s = t ∧ ((s : ℝ) = -1 ∨ (s : ℝ) = 1)
  /-- The first part is injective. -/
  hf₁ : Function.Injective f₁
  /-- The second part is injective. -/
  hf₂ : Function.Injective f₂
  /-- The parts cover. -/
  hcov : range f₁ ∪ range f₂ = univ
  /-- The parts are glued along the edge of the band. -/
  hedge : ∀ y q, f₁ y = f₂ q ↔ ∃ (p : F) (s : Iv), (p ∈ range rim ∨ (s : ℝ) = -1 ∨ (s : ℝ) = 1) ∧
    y.1 = (β (p, s)).1 ∧ q.1 = (ι p, iArc s)

namespace GluingData

variable (D : GluingData f₁ f₂ ι iArc)

include D

theorem glued_band_end {p : F} {s : Iv} (h : (s : ℝ) = -1 ∨ (s : ℝ) = 1) (y : cutSphere T rim β)
    (hy : y.1 = (β (p, s)).1) : f₁ y = f₂ ⟨(ι p, jArc s), .inr (mem_range_self _)⟩ :=
  (D.hedge _ _).2 ⟨p, s, .inr h, hy, Prod.ext rfl ((D.hij s s).2 ⟨rfl, h⟩).symm⟩

theorem glued_rim (z : Circle) (s : Iv) (y : cutSphere T rim β)
    (hy : y.1 = (T.framingTorus (z, arcPoint s)).1) :
    f₁ y = f₂ ⟨(δ (circleToDisc z), iArc s), .inl (mem_range_self _)⟩ :=
  (D.hedge _ _).2 ⟨rim z, s, .inl (mem_range_self _), by rw [hy, D.hrim],
    Prod.ext ((D.hιδ _ _).2 ⟨z, rfl, rfl⟩).symm rfl⟩

theorem halves_agree {s : Iv} (h : (s : ℝ) = -1 ∨ (s : ℝ) = 1) (x : Disc) :
    f₂ ⟨(δ x, iArc s), .inl (mem_range_self _)⟩ =
      f₂ ⟨(δ x, jArc s), .inl (mem_range_self _)⟩ :=
  congrArg f₂ (Subtype.ext (Prod.ext rfl ((D.hij s s).2 ⟨rfl, h⟩)))

/-- The model respects the identifications of the glued space. -/
theorem toModel_eq_of_toGlued_eq (a b : Pieces β)
    (h : toGlued f₁ f₂ D.hrim D.htor ι iArc a = toGlued f₁ f₂ D.hrim D.htor ι iArc b) :
    toModel T β a = toModel T β b := by
  -- the solid torus against the exterior
  have hTE : ∀ (p : Disc × Circle) (x : ↥(openBand T β)ᶜ),
      T.solidTorusMap 0 p = (x.1 : Sphere₃) →
      toModel T β (.inl p) = toModel T β (.inr (.inl x)) := by
    rintro ⟨w, z⟩ x hx
    obtain ⟨v, rfl, hxv⟩ := solidTorusMap_eq_exterior hx
    refine (toSurgery_eq_newTorus.2 ⟨z, ?_, ?_⟩).symm
    · rcases radial_ofCircle_cases v with h1 | ⟨s, rfl⟩
      · rw [hxv, show angle (circleToDisc v) = v from Circle.ext (angle_eq_of_radial_eq_one h1)]
      · rcases end_or_mem_open s with hs | hs
        · rw [hxv, show angle (circleToDisc (arcPoint s)) = arcPoint s from edgeAngle_of_end hs]
        · exact absurd ⟨(rim z, s), hs, (D.hrim z s).trans hxv.symm⟩ x.2
    · rcases radial_ofCircle_cases v with h1 | ⟨s, rfl⟩
      · exact Subtype.ext (by simp [scaleDisc, h1])
      · rcases end_or_mem_open s with hs | hs
        · exact scaleDisc_edge hs _
        · exact absurd ⟨(rim z, s), hs, (D.hrim z s).trans hxv.symm⟩ x.2
  have hTC : ∀ (p : Disc × Circle) (q : F × Iv),
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inl p) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inl q))) →
      toModel T β (.inl p) = toModel T β (.inr (.inr (.inl q))) := by
    rintro ⟨w, z⟩ ⟨p, t⟩ h
    obtain ⟨p', s, -, hy, hq⟩ := (D.hedge _ _).1 h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
    obtain rfl := D.hι h1
    obtain ⟨rfl, hs⟩ := (D.hij s t).1 h2.symm
    obtain ⟨v, rfl, hxv⟩ := solidTorusMap_eq_exterior hy
    obtain ⟨rfl, rfl⟩ := band_eq_framingTorus D.hrim D.htor hxv
    exact (toSurgery_eq_newTorus.2
      ⟨z, by rw [hxv]; exact congrArg _ (Prod.ext rfl (edgeAngle_of_end hs).symm),
        scaleDisc_edge hs _⟩).symm
  have hTI : ∀ (p : Disc × Circle) (q : Disc × Iv),
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inl p) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inl q)))) →
      toModel T β (.inl p) = toModel T β (.inr (.inr (.inr (.inl q)))) := by
    rintro ⟨w, z⟩ ⟨x, t⟩ h
    obtain ⟨p', s, -, hy, hq⟩ := (D.hedge _ _).1 h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
    obtain rfl := D.hi h2
    obtain ⟨z', rfl, rfl⟩ := (D.hιδ _ _).1 h1.symm
    rw [D.hrim] at hy
    obtain ⟨v, rfl, hxv⟩ := solidTorusMap_eq_exterior hy
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (T.isClosedEmbedding_framingTorus.injective hxv)
    rfl
  have hEC : ∀ (x : ↥(openBand T β)ᶜ) (q : F × Iv),
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inl x)) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inl q))) →
      toModel T β (.inr (.inl x)) = toModel T β (.inr (.inr (.inl q))) := by
    rintro x ⟨p, t⟩ h
    obtain ⟨p', s, -, hy, hq⟩ := (D.hedge _ _).1 h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
    obtain rfl := D.hι h1
    obtain ⟨rfl, -⟩ := (D.hij s t).1 h2.symm
    exact congrArg T.toSurgery (Subtype.ext hy)
  have hEI : ∀ (x : ↥(openBand T β)ᶜ) (q : Disc × Iv),
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inl x)) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inl q)))) →
      toModel T β (.inr (.inl x)) = toModel T β (.inr (.inr (.inr (.inl q)))) := by
    rintro x ⟨u, t⟩ h
    obtain ⟨p', s, -, hy, hq⟩ := (D.hedge _ _).1 h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
    obtain rfl := D.hi h2
    obtain ⟨z', rfl, rfl⟩ := (D.hιδ _ _).1 h1.symm
    have hx : x.1 = β (rim z', t) := Subtype.ext hy
    have ht : (t : ℝ) = -1 ∨ (t : ℝ) = 1 :=
      (end_or_mem_open t).resolve_right fun hs => x.2 ⟨_, hs, hx.symm⟩
    exact toSurgery_eq_newTorus.2 ⟨z', by rw [hx, D.hrim, edgeAngle_of_end ht],
      scaleDisc_edge ht _⟩
  have hIJ : ∀ (u : Disc) (s : Iv), ((s : ℝ) = -1 ∨ (s : ℝ) = 1) →
      toModel T β (.inr (.inr (.inr (.inl (u, s))))) =
        toModel T β (.inr (.inr (.inr (.inr (u, s))))) := by
    intro u s hs
    exact congrArg T.newTorus (Prod.ext (scaleDisc_edge hs u) (edgeAngle_of_end hs))
  have hfirst : ∀ (a : Pieces β) (u : Disc) (t : Iv),
      (∀ y : cutSphere T rim β, f₁ y = f₂ ⟨(δ u, jArc t), .inl (mem_range_self _)⟩ →
        ∀ q, toGlued f₁ f₂ D.hrim D.htor ι iArc a = f₁ y →
        toGlued f₁ f₂ D.hrim D.htor ι iArc a =
          toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inl q)))) →
        toModel T β a = toModel T β (.inr (.inr (.inr (.inl q))))) →
      ∀ y : cutSphere T rim β, toGlued f₁ f₂ D.hrim D.htor ι iArc a = f₁ y →
      f₁ y = f₂ ⟨(δ u, jArc t), .inl (mem_range_self _)⟩ →
      toModel T β a = toModel T β (.inr (.inr (.inr (.inr (u, t))))) := by
    intro a u t H y ha hy
    obtain ⟨p', s, -, -, hq⟩ := (D.hedge _ _).1 hy
    obtain ⟨rfl, hs⟩ := (D.hij s t).1 (Prod.ext_iff.1 hq).2.symm
    rw [← hIJ u s hs]
    exact H y hy (u, s) ha (ha.trans (hy.trans (D.halves_agree hs u).symm))
  rcases a with ⟨w, z⟩ | x | ⟨p, s⟩ | ⟨u, s⟩ | ⟨u, s⟩ <;>
    rcases b with ⟨w', z'⟩ | x' | ⟨p', s'⟩ | ⟨u', s'⟩ | ⟨u', s'⟩
  · rw [T.injective_solidTorusMap 0 (congrArg Subtype.val (D.hf₁ h))]
  · exact hTE _ _ (congrArg Subtype.val (D.hf₁ h))
  · exact hTC _ _ h
  · exact hTI _ _ h
  · exact hfirst _ _ _ (fun _ _ q _ hq => hTI _ q hq) _ rfl h
  · exact (hTE _ _ (congrArg Subtype.val (D.hf₁ h)).symm).symm
  · rw [show x = x' from Subtype.ext (Subtype.ext (congrArg Subtype.val (D.hf₁ h) :))]
  · exact hEC _ _ h
  · exact hEI _ _ h
  · exact hfirst _ _ _ (fun _ _ q _ hq => hEI _ q hq) _ rfl h
  · exact (hTC _ _ h.symm).symm
  · exact (hEC _ _ h.symm).symm
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (D.hf₂ h))
    rw [show p = p' from D.hι h1, show s = s' from D.hj h2]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (D.hf₂ h))
    obtain ⟨rfl, hs⟩ := (D.hij s' s).1 h2.symm
    obtain ⟨z, rfl, rfl⟩ := (D.hιδ _ _).1 h1
    exact toSurgery_eq_newTorus.2 ⟨z, by rw [D.hrim, edgeAngle_of_end hs], scaleDisc_edge hs _⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (D.hf₂ h))
    obtain ⟨z, rfl, rfl⟩ := (D.hιδ _ _).1 h1
    rw [show s = s' from D.hj h2]
    exact toSurgery_eq_newTorus.2 ⟨z, D.hrim z _, rfl⟩
  · exact (hTI _ _ h.symm).symm
  · exact (hEI _ _ h.symm).symm
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (D.hf₂ h))
    obtain ⟨rfl, hs⟩ := (D.hij s s').1 h2
    obtain ⟨z, rfl, rfl⟩ := (D.hιδ _ _).1 h1.symm
    exact (toSurgery_eq_newTorus.2
      ⟨z, by rw [D.hrim, edgeAngle_of_end hs], scaleDisc_edge hs _⟩).symm
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (D.hf₂ h))
    rw [show u = u' from D.hδ h1, show s = s' from D.hi h2]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (D.hf₂ h))
    obtain ⟨rfl, hs⟩ := (D.hij s s').1 h2
    rw [show u = u' from D.hδ h1]
    exact hIJ _ _ hs
  · exact (hfirst _ _ _ (fun _ _ q _ hq => hTI _ q hq) _ rfl h.symm).symm
  · exact (hfirst _ _ _ (fun _ _ q _ hq => hEI _ q hq) _ rfl h.symm).symm
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (D.hf₂ h))
    obtain ⟨z, rfl, rfl⟩ := (D.hιδ _ _).1 h1.symm
    rw [show s = s' from D.hj h2]
    exact (toSurgery_eq_newTorus.2 ⟨z, D.hrim z _, rfl⟩).symm
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (D.hf₂ h))
    obtain ⟨rfl, hs⟩ := (D.hij s' s).1 h2.symm
    rw [show u = u' from D.hδ h1]
    exact (hIJ _ _ hs).symm
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (D.hf₂ h))
    rw [show u = u' from D.hδ h1, show s = s' from D.hj h2]

/-- The glued space respects the identifications of the model. -/
theorem toGlued_eq_of_toModel_eq (a b : Pieces β) (h : toModel T β a = toModel T β b) :
    toGlued f₁ f₂ D.hrim D.htor ι iArc a = toGlued f₁ f₂ D.hrim D.htor ι iArc b := by
  have hE : Function.Injective T.toSurgery := T.isClosedEmbedding_toSurgery.injective
  have hN : Function.Injective T.newTorus := T.isClosedEmbedding_newTorus.injective
  have hTT : ∀ (w w' : Disc) (z z' : Circle),
      toModel T β (.inl (w, z)) = toModel T β (.inl (w', z')) → w = w' ∧ z = z' := by
    intro w w' z z' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hN h)
    have h1' : (radial w : ℂ) * (z : ℂ) = (radial w' : ℂ) * (z' : ℂ) := congrArg Subtype.val h1
    have hr : radial w = radial w' := by
      have := congrArg norm h1'
      rwa [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (radial_bounds w).1,
        Real.norm_of_nonneg (radial_bounds w').1] at this
    have h0 : (radial w' : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (by norm_num) (radial_mem w').1).ne'
    rw [hr] at h1'
    exact ⟨model_injective hr h2, Circle.ext (mul_left_cancel₀ h0 h1')⟩
  have hTE : ∀ (p : Disc × Circle) (x : ↥(openBand T β)ᶜ),
      toModel T β (.inl p) = toModel T β (.inr (.inl x)) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inl p) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inl x)) := by
    rintro ⟨w, z⟩ x h
    obtain ⟨z', hx, hu⟩ := toSurgery_eq_newTorus.1 h.symm
    obtain ⟨hr, hz⟩ := scaleDisc_eq_circle hu
    obtain rfl := circleToDisc_injective hz
    refine congrArg f₁ (Subtype.ext ?_)
    change _ = (x.1 : Sphere₃)
    rw [hx]
    change T.solidTorusMap 0 (w, z) = T.solidTorusMap 0 (circleToDisc (angle w), z)
    rw [show circleToDisc (angle w) = w from Subtype.ext (angle_eq_of_radial_eq_one hr)]
  have hTC : ∀ (p : Disc × Circle) (q : F × Iv),
      toModel T β (.inl p) = toModel T β (.inr (.inr (.inl q))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inl p) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inl q))) := by
    rintro ⟨w, z⟩ ⟨p, s⟩ h
    obtain ⟨z', hx, hu⟩ := toSurgery_eq_newTorus.1 h.symm
    obtain ⟨hr, hz⟩ := scaleDisc_eq_circle hu
    obtain rfl := circleToDisc_injective hz
    obtain ⟨hp, hv⟩ := band_eq_framingTorus D.hrim D.htor hx
    have hs : (s : ℝ) = -1 ∨ (s : ℝ) = 1 :=
      (re_arcPoint_eq_iff s).1 (hv ▸ re_angle_le w)
    refine D.glued_band_end hs _ ?_
    rw [hx]
    change T.solidTorusMap 0 (w, z) = T.solidTorusMap 0 (circleToDisc (angle w), z)
    rw [show circleToDisc (angle w) = w from Subtype.ext (angle_eq_of_radial_eq_one hr)]
  have hTI : ∀ (w : Disc) (z : Circle) (u : Disc) (s : Iv),
      toModel T β (.inl (w, z)) = toModel T β (.inr (.inr (.inr (.inl (u, s))))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inl (w, z)) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inl (u, s))))) := by
    intro w z u s h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hN h)
    have h1' : (radial w : ℂ) * (z : ℂ) = (edgeRadial s : ℂ) * u.1 := congrArg Subtype.val h1
    have hle : edgeRadial s ≤ radial w := edgeRadial_le_radial h2
    have hn : radial w = edgeRadial s * ‖u.1‖ := by
      have := congrArg norm h1'
      rwa [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (radial_bounds w).1, Real.norm_of_nonneg (edgeRadial_bounds s).1]
        at this
    have hu := mem_closedBall_zero_iff.1 u.2
    have hr : radial w = edgeRadial s :=
      le_antisymm (by nlinarith [(edgeRadial_bounds s).1]) hle
    obtain rfl : w = circleToDisc (arcPoint s) := model_injective hr h2
    have h0 : (edgeRadial s : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (by norm_num) (radial_mem _).1).ne'
    obtain rfl : u = circleToDisc z :=
      Subtype.ext (mul_left_cancel₀ h0 (h1'.symm.trans (by rw [hr]; rfl)))
    exact D.glued_rim z s _ rfl
  have hEI : ∀ (x : ↥(openBand T β)ᶜ) (u : Disc) (s : Iv),
      toModel T β (.inr (.inl x)) = toModel T β (.inr (.inr (.inr (.inl (u, s))))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inl x)) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inl (u, s))))) := by
    intro x u s h
    obtain ⟨z, hx, hu⟩ := toSurgery_eq_newTorus.1 h
    obtain ⟨hr, rfl⟩ := scaleDisc_eq_circle hu
    rw [edgeAngle_of_end ((edgeRadial_eq_one_iff s).1 hr)] at hx
    exact D.glued_rim z s _ (congrArg Subtype.val hx)
  have hEC : ∀ (x : ↥(openBand T β)ᶜ) (q : F × Iv),
      toModel T β (.inr (.inl x)) = toModel T β (.inr (.inr (.inl q))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inl x)) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inl q))) := by
    rintro x ⟨p, s⟩ h
    have hx := hE h
    exact D.glued_band_end ((end_or_mem_open s).resolve_right fun hs => x.2 ⟨_, hs, hx.symm⟩) _
      (congrArg Subtype.val hx)
  have hCI : ∀ (q : F × Iv) (u : Disc) (s : Iv),
      toModel T β (.inr (.inr (.inl q))) = toModel T β (.inr (.inr (.inr (.inl (u, s))))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inl q))) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inl (u, s))))) := by
    rintro ⟨p, t⟩ u s h
    obtain ⟨z, hx, hu⟩ := toSurgery_eq_newTorus.1 h
    obtain ⟨hr, rfl⟩ := scaleDisc_eq_circle hu
    have hs := (edgeRadial_eq_one_iff s).1 hr
    rw [edgeAngle_of_end hs] at hx
    obtain ⟨rfl, hv⟩ := band_eq_framingTorus D.hrim D.htor hx
    obtain rfl : s = t := Subtype.ext (arcPoint_injective hv)
    exact congrArg f₂ (Subtype.ext (Prod.ext ((D.hιδ _ _).2 ⟨z, rfl, rfl⟩)
      ((D.hij s s).2 ⟨rfl, hs⟩).symm))
  have hCJ : ∀ (q : F × Iv) (u : Disc) (s : Iv),
      toModel T β (.inr (.inr (.inl q))) = toModel T β (.inr (.inr (.inr (.inr (u, s))))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inl q))) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inr (u, s))))) := by
    rintro ⟨p, t⟩ u s h
    obtain ⟨z, hx, rfl⟩ := toSurgery_eq_newTorus.1 h
    obtain ⟨rfl, hv⟩ := band_eq_framingTorus D.hrim D.htor hx
    obtain rfl : s = t := Subtype.ext (arcPoint_injective hv)
    exact congrArg f₂ (Subtype.ext (Prod.ext ((D.hιδ _ _).2 ⟨z, rfl, rfl⟩) rfl))
  have hJend : ∀ (a : Pieces β) (u : Disc) (s : Iv),
      ((s : ℝ) = -1 ∨ (s : ℝ) = 1) →
      (toModel T β a = toModel T β (.inr (.inr (.inr (.inl (u, s))))) →
        toGlued f₁ f₂ D.hrim D.htor ι iArc a =
          toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inl (u, s)))))) →
      toModel T β a = toModel T β (.inr (.inr (.inr (.inr (u, s))))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc a =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inr (u, s))))) := by
    intro a u s hs H h
    refine (H (h.trans ?_)).trans (D.halves_agree hs u)
    exact congrArg T.newTorus (Prod.ext (scaleDisc_edge hs u).symm (edgeAngle_of_end hs).symm)
  have hTJ : ∀ (w : Disc) (z : Circle) (u : Disc) (s : Iv),
      toModel T β (.inl (w, z)) = toModel T β (.inr (.inr (.inr (.inr (u, s))))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inl (w, z)) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inr (u, s))))) := fun w z u s h =>
    hJend _ u s ((re_arcPoint_eq_iff s).1
      ((show angle w = arcPoint s from (Prod.ext_iff.1 (hN h)).2) ▸ re_angle_le w))
      (hTI w z u s) h
  have hEJ : ∀ (x : ↥(openBand T β)ᶜ) (u : Disc) (s : Iv),
      toModel T β (.inr (.inl x)) = toModel T β (.inr (.inr (.inr (.inr (u, s))))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inl x)) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inr (u, s))))) := by
    intro x u s h
    obtain ⟨z, hx, -⟩ := toSurgery_eq_newTorus.1 h
    exact hJend _ u s ((end_or_mem_open s).resolve_right fun hs =>
      x.2 ⟨(rim z, s), hs, (D.hrim z s).trans hx.symm⟩) (hEI x u s) h
  have hIJ : ∀ (u u' : Disc) (s s' : Iv),
      toModel T β (.inr (.inr (.inr (.inl (u, s))))) =
        toModel T β (.inr (.inr (.inr (.inr (u', s'))))) →
      toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inl (u, s))))) =
        toGlued f₁ f₂ D.hrim D.htor ι iArc (.inr (.inr (.inr (.inr (u', s'))))) := by
    intro u u' s s' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hN h)
    have hs := (re_arcPoint_eq_iff s').1
      ((show edgeAngle s = arcPoint s' from h2) ▸ re_angle_le (circleToDisc (arcPoint s)))
    obtain rfl : s = s' := edgeAngle_injective (h2.trans (edgeAngle_of_end hs).symm)
    obtain rfl : u = u' := (scaleDisc_edge hs u).symm.trans h1
    exact D.halves_agree hs u
  rcases a with ⟨w, z⟩ | x | ⟨p, s⟩ | ⟨u, s⟩ | ⟨u, s⟩ <;>
    rcases b with ⟨w', z'⟩ | x' | ⟨p', s'⟩ | ⟨u', s'⟩ | ⟨u', s'⟩
  · obtain ⟨rfl, rfl⟩ := hTT _ _ _ _ h; rfl
  · exact hTE _ _ h
  · exact hTC _ _ h
  · exact hTI _ _ _ _ h
  · exact hTJ _ _ _ _ h
  · exact (hTE _ _ h.symm).symm
  · rw [show x = x' from Subtype.ext (hE h)]
  · exact hEC _ _ h
  · exact hEI _ _ _ h
  · exact hEJ _ _ _ h
  · exact (hTC _ _ h.symm).symm
  · exact (hEC _ _ h.symm).symm
  · rw [D.hβ (hE h)]
  · exact hCI _ _ _ h
  · exact hCJ _ _ _ h
  · exact (hTI _ _ _ _ h.symm).symm
  · exact (hEI _ _ _ h.symm).symm
  · exact (hCI _ _ _ h.symm).symm
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hN h)
    obtain rfl := edgeAngle_injective h2
    have h0 : (edgeRadial s : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (by norm_num) (radial_mem _).1).ne'
    rw [show u = u' from Subtype.ext (mul_left_cancel₀ h0 (congrArg Subtype.val h1 :))]
  · exact hIJ _ _ _ _ h
  · exact (hTJ _ _ _ _ h.symm).symm
  · exact (hEJ _ _ _ h.symm).symm
  · exact (hCJ _ _ _ h.symm).symm
  · exact (hIJ _ _ _ _ h.symm).symm
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hN h)
    rw [show u = u' from h1, show s = s' from Subtype.ext (arcPoint_injective h2)]

/-- The pieces cover the glued space. -/
theorem surjective_toGlued : Function.Surjective (toGlued f₁ f₂ D.hrim D.htor ι iArc) := by
  intro y
  rcases (D.hcov.symm ▸ mem_univ y : y ∈ range f₁ ∪ range f₂) with ⟨⟨x, hx⟩, rfl⟩ | ⟨⟨q, hq⟩, rfl⟩
  · rcases mem_exterior_or_solidTorus (T := T) x with hx' | ⟨p, rfl⟩
    · by_cases hB : (⟨x, hx'⟩ : T.exterior) ∈ openBand T β
      · obtain ⟨⟨p, s⟩, hs, hb⟩ := hB
        have hp : p ∈ range rim := by
          by_contra hp
          exact hx ⟨(p, s), ⟨hp, hs⟩, congrArg Subtype.val hb⟩
        obtain ⟨z, rfl⟩ := hp
        refine ⟨.inl (circleToDisc (arcPoint s), z), congrArg f₁ (Subtype.ext ?_)⟩
        rw [D.hrim] at hb
        exact congrArg (fun y : T.exterior => (y : Sphere₃)) hb
      · exact ⟨.inr (.inl ⟨⟨x, hx'⟩, hB⟩), rfl⟩
    · exact ⟨.inl p, rfl⟩
  · obtain ⟨σ, φ⟩ := q
    rcases (D.hcovS.symm ▸ mem_univ σ : σ ∈ range ι ∪ range δ) with ⟨p, rfl⟩ | ⟨u, rfl⟩
    · rcases hq with ⟨u, hu⟩ | ⟨s, hs⟩
      · rcases (D.hcovC.symm ▸ mem_univ φ : φ ∈ range iArc ∪ range jArc) with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact ⟨.inr (.inr (.inr (.inl (u, s)))), congrArg f₂ (Subtype.ext (Prod.ext hu rfl))⟩
        · exact ⟨.inr (.inr (.inl (p, s))), rfl⟩
      · exact ⟨.inr (.inr (.inl (p, s))), congrArg f₂ (Subtype.ext (Prod.ext rfl hs))⟩
    · rcases (D.hcovC.symm ▸ mem_univ φ : φ ∈ range iArc ∪ range jArc) with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨.inr (.inr (.inr (.inl (u, s)))), rfl⟩
      · exact ⟨.inr (.inr (.inr (.inr (u, s)))), rfl⟩

end GluingData

/-- The pieces cover the zero surgery. -/
theorem surjective_toModel :
    Function.Surjective (toModel T β) := by
  intro m
  rcases T.surgery_cases m with ⟨x, rfl⟩ | ⟨⟨u, v⟩, rfl⟩
  · by_cases hB : x ∈ openBand T β
    · obtain ⟨q, -, rfl⟩ := hB
      exact ⟨.inr (.inr (.inl q)), rfl⟩
    · exact ⟨.inr (.inl ⟨x, hB⟩), rfl⟩
  · rcases le_or_gt (v : ℂ).re (1 / √2) with hv | hv
    · obtain ⟨s, rfl, hρ⟩ := exists_model hv
      have hpos : 0 < edgeRadial s := lt_of_lt_of_le (by norm_num) (radial_mem _).1
      rcases le_or_gt ‖u.1‖ (edgeRadial s) with hu | hu
      · have h0 : (edgeRadial s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
        refine ⟨.inr (.inr (.inr (.inl (⟨u.1 / (edgeRadial s : ℂ), ?_⟩, s)))),
          congrArg T.newTorus (Prod.ext (Subtype.ext ?_) rfl)⟩
        · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hpos, div_le_one hpos]
          exact hu
        · exact mul_div_cancel₀ _ h0
      · obtain ⟨w, hw, hwa⟩ := hρ ‖u.1‖ hu.le (mem_closedBall_zero_iff.1 u.2)
        have hn : ‖u.1‖ ≠ 0 := (hpos.trans hu).ne'
        let z : Circle := ⟨u.1 / (‖u.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn])⟩
        refine ⟨.inl (w, z), congrArg T.newTorus (Prod.ext (Subtype.ext ?_) hwa)⟩
        change (radial w : ℂ) * (u.1 / (‖u.1‖ : ℂ)) = u.1
        rw [hw, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn)]
    · obtain ⟨s, rfl⟩ := exists_arcPoint hv.le
      exact ⟨.inr (.inr (.inr (.inr (u, s)))), rfl⟩

/-- **The boundary of `B⁴ ∪ (H × S¹)` is the zero surgery.**  A Hausdorff space that is the union
of the sphere minus the open band and of `S × S¹` minus the open `F × arc`, glued along the edge
of the band, is homeomorphic to the zero surgery along the tube. -/
theorem nonempty_homeomorph_zeroSurgerySpace [CompactSpace F] [T2Space Z]
    (D : GluingData f₁ f₂ ι iArc) (hopen : IsOpen (openBand T β)) :
    Nonempty (Z ≃ₜ T.ZeroSurgerySpace) := by
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have : CompactSpace ↥(openBand T β)ᶜ :=
    isCompact_iff_compactSpace.1 hopen.isClosed_compl.isCompact
  have hc := continuous_toGlued (f₁ := f₁) (f₂ := f₂) (ι := ι) (iArc := iArc) D.hrim D.htor
  set π := toGlued f₁ f₂ D.hrim D.htor ι iArc with hπ
  have hq : IsQuotientMap π := hc.isClosedMap.isQuotientMap hc D.surjective_toGlued
  have : CompactSpace Z := ⟨D.surjective_toGlued.range_eq ▸ isCompact_range hc⟩
  let g : Z → T.ZeroSurgerySpace := fun y =>
    toModel T β (Function.surjInv D.surjective_toGlued y)
  have hg : g ∘ π = toModel T β := funext fun a =>
    D.toModel_eq_of_toGlued_eq _ _ (Function.surjInv_eq D.surjective_toGlued (π a))
  have hgc : Continuous g := hq.continuous_iff.2 (hg ▸ continuous_toModel β)
  have hbij : Function.Bijective g := by
    refine ⟨fun y y' h => ?_, fun m => ?_⟩
    · have := D.toGlued_eq_of_toModel_eq _ _ h
      rwa [Function.surjInv_eq D.surjective_toGlued, Function.surjInv_eq D.surjective_toGlued]
        at this
    · obtain ⟨a, rfl⟩ := surjective_toModel (β := β) m
      exact ⟨π a, congrFun hg a⟩
  let e : Z ≃ T.ZeroSurgerySpace := Equiv.ofBijective g hbij
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hgc⟩

end Knot.SliceBoundary
