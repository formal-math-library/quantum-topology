/-
Lemmas only: the field against the directions of the sectors.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Slope

/-!
# The field against the directions

The directions of the sectors at the corners of a cube are mixed by a partition of unity of the
vertices, which switches only where a point is further than a quarter from the lattice planes.
Next to a lattice plane all corners with a weight share the coordinate there, so where a sector
reaches a sheet on that axis the mixed field is exactly one, against the direction.  Hence it
raises the smoothed indicator of the sector strictly.

## Main definitions

* `FloerLinks.Lattice.cubesAt`, `FloerLinks.Lattice.openCells`
* `FloerLinks.Lattice.mixedField`, `FloerLinks.Lattice.collarField`

## Main results

* `FloerLinks.Lattice.pointCoord_mixedField`: next to a sheet the field is against it.
* `FloerLinks.Lattice.fderiv_sectorFun_mixedField_pos`: it raises the smoothed indicator.
* `FloerLinks.Lattice.contDiffOn_collarField`: it is smooth between the sheets.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- The closed cubes at a point. -/
def cubesAt (p : ℝ × ℝ × ℝ) : Set Vertex := {c | p ∈ closedCube c}

/-- The points of a set of cubes between the sheets: all cubes at the point are in the set and in
one sector. -/
def openCells (sheets : Set Square) (R : Set Vertex) : Set (ℝ × ℝ × ℝ) :=
  {p | cubesAt p ⊆ R ∧ (cubesAt p).Pairwise (InSector sheets)}

variable {sheets : Set Square} {R : Set Vertex} {S : Set Vertex} {v w : Vertex} {o b : Octant}
  {p : ℝ × ℝ × ℝ}

/-- A cube at a point near a vertex is the cube of an octant there. -/
theorem exists_octant_of_isNear (h : IsNear v p) {c : Vertex} (hc : c ∈ cubesAt p) :
    ∃ o, octantCube v o = c := by
  refine (exists_eq_octantCube fun q => ?_).imp fun o ho => ho.symm
  obtain ⟨h₁, h₂⟩ := hc q
  obtain ⟨h₃, h₄⟩ := abs_lt.1 (h q)
  have e₁ : normalCoord q c < normalCoord q v + 1 := by
    have : (normalCoord q c : ℝ) < (normalCoord q v : ℝ) + 1 := by linarith
    exact_mod_cast this
  have e₂ : normalCoord q v < normalCoord q c + 2 := by
    have : (normalCoord q v : ℝ) < (normalCoord q c : ℝ) + 2 := by linarith
    exact_mod_cast this
  omega

/-- The cube of the rounded down coordinates is at the point. -/
theorem floor_mem_cubesAt (p : ℝ × ℝ × ℝ) : (⟨⌊p.1⌋, ⌊p.2.1⌋, ⌊p.2.2⌋⟩ : Vertex) ∈ cubesAt p :=
  fun q => by cases q <;> exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- Some cube of an octant is at each point near a vertex. -/
theorem exists_octantCube_mem (h : IsNear v p) : ∃ o, octantCube v o ∈ cubesAt p := by
  obtain ⟨o, ho⟩ := exists_octant_of_isNear h (floor_mem_cubesAt p)
  exact ⟨o, by rw [ho]; exact floor_mem_cubesAt p⟩

/-- Near a point only its cubes are present. -/
theorem eventually_cubesAt_subset (p : ℝ × ℝ × ℝ) :
    ∀ᶠ p' in nhds p, cubesAt p' ⊆ cubesAt p := by
  have hcl : ∀ c : Vertex, IsClosed (closedCube c) := fun c => by
    simp only [closedCube, Set.ofPred_forall]
    exact isClosed_iInter fun q => (isClosed_le continuous_const
      (contDiff_pointCoord q).continuous).inter
        (isClosed_le (contDiff_pointCoord q).continuous continuous_const)
  have hfar : ∀ᶠ p' in nhds p, ∀ o ∈ (univ : Finset Octant),
      octantCube (nearestVertex p) o ∉ cubesAt p →
        octantCube (nearestVertex p) o ∉ cubesAt p' :=
    (Finset.eventually_all univ).2 fun o _ => by
      by_cases ho : octantCube (nearestVertex p) o ∈ cubesAt p
      · exact Filter.Eventually.of_forall fun p' h => absurd ho h
      · exact ((hcl _).isOpen_compl.eventually_mem ho).mono fun p' h _ => h
  filter_upwards [eventually_isNear (isNear_nearestVertex p), hfar] with p' h₁ h₂ c hc
  obtain ⟨o, rfl⟩ := exists_octant_of_isNear h₁ hc
  by_contra hn
  exact h₂ o (mem_univ o) hn hc

/-- The cells between the sheets are open. -/
theorem isOpen_openCells (sheets : Set Square) (R : Set Vertex) :
    IsOpen (openCells sheets R) := by
  refine isOpen_iff_eventually.2 fun p hp => ?_
  filter_upwards [eventually_cubesAt_subset p] with p' h
  exact ⟨h.trans hp.1, hp.2.mono h⟩

/-- Being in one sector is reflexive. -/
theorem inSector_refl (sheets : Set Square) (c : Vertex) : InSector sheets c c :=
  ⟨c, (true, true, true), (true, true, true), by simp [octantCube], by simp [octantCube], .refl⟩

/-- The octants of coherent cubes at a vertex are in one sector. -/
theorem sameSector_of_pairwise (hac : ∀ u, IsAcuteAt sheets u)
    (hS : S.Pairwise (InSector sheets)) (ho : octantCube v o ∈ S) (hb : octantCube v b ∈ S) :
    SameSector sheets v o b := by
  rw [← inSector_iff hac]
  rcases eq_or_ne (octantCube v o) (octantCube v b) with e | e
  · rw [e]; exact inSector_refl _ _
  · exact hS ho hb e

/-- The direction of a sector is unique. -/
theorem IsDirection.eq_of_sameSector {d d' : Plane → ℤ} (hd : IsDirection sheets v o d)
    (hd' : IsDirection sheets v b d') (h : SameSector sheets v o b) : d = d' := by
  funext q
  by_cases he : ∃ a, SameSector sheets v o a ∧ IsExposed sheets v a q
  · obtain ⟨a, ha, hea⟩ := he
    rw [hd.2 a q ha hea, hd'.2 a q (h.symm.trans ha) hea]
  · rw [(hd.1 q).2 fun a ha hea => he ⟨a, ha, hea⟩,
      (hd'.1 q).2 fun a ha hea => he ⟨a, h.trans ha, hea⟩]

open Classical in
/-- The direction at a vertex of the sector of a set of cubes. -/
def directionAt (sheets : Set Square) (S : Set Vertex) (w : Vertex) : ℝ × ℝ × ℝ :=
  if h : ∃ d o, octantCube w o ∈ S ∧ IsDirection sheets w o d then directionVec h.choose else 0

/-- The direction at a vertex is that of any octant of the cubes. -/
theorem directionAt_eq (hac : ∀ u, IsAcuteAt sheets u) (hS : S.Pairwise (InSector sheets))
    (ho : octantCube w o ∈ S) {d : Plane → ℤ} (hd : IsDirection sheets w o d) :
    directionAt sheets S w = directionVec d := by
  have h : ∃ d o, octantCube w o ∈ S ∧ IsDirection sheets w o d := ⟨d, o, ho, hd⟩
  rw [directionAt, dif_pos h]
  obtain ⟨o', ho', hd'⟩ := h.choose_spec
  rw [hd'.eq_of_sameSector hd (sameSector_of_pairwise hac hS ho' ho)]

/-- Half a step along every axis. -/
def halfStep : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)

/-- Coordinates after the half step. -/
theorem pointCoord_add_halfStep (q : Plane) (p : ℝ × ℝ × ℝ) :
    pointCoord q (p + halfStep) = pointCoord q p + 1 / 2 := by
  cases q <;> rfl

/-- The weight of a vertex at a point. -/
def vertexWeight (w : Vertex) (p : ℝ × ℝ × ℝ) : ℝ := cubeWeight w (p + halfStep)

/-- Only vertices near a point have a weight. -/
theorem isNear_of_vertexWeight_ne_zero (h : vertexWeight w p ≠ 0) : IsNear w p := by
  intro q
  rw [vertexWeight, cubeWeight] at h
  have h0 := prod_ne_zero_iff.1 h q (mem_planes q)
  rw [pointCoord_add_halfStep, cellWeight] at h0
  rw [abs_lt]
  constructor <;> by_contra! hc <;> apply h0
  · rw [step_of_le (by linarith), step_of_le (by linarith), sub_self]
  · rw [step_of_ge (by linarith), step_of_ge (by linarith), sub_self]

/-- The upper corner of the cube of a point. -/
def upperCorner (p : ℝ × ℝ × ℝ) : Vertex := nearestVertex (p + halfStep)

/-- The mixture of the directions of the sectors of a set of cubes, reversed. -/
def mixedField (sheets : Set Square) (S : Set Vertex) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  -∑ a : Octant, vertexWeight (octantCube (upperCorner p) a) p •
    directionAt sheets S (octantCube (upperCorner p) a)

/-- Near a point the mixture runs over the corners of its cube. -/
theorem mixedField_eq_sum {p' : ℝ × ℝ × ℝ} (h : IsNear (upperCorner p) (p' + halfStep)) :
    mixedField sheets S p' = -∑ a : Octant, vertexWeight (octantCube (upperCorner p) a) p' •
      directionAt sheets S (octantCube (upperCorner p) a) := by
  classical
  let F : Vertex → ℝ × ℝ × ℝ := fun c => vertexWeight c p' • directionAt sheets S c
  have key : ∀ u u', IsNear u (p' + halfStep) → IsNear u' (p' + halfStep) →
      ∑ a : Octant, F (octantCube u a) = ∑ a : Octant, F (octantCube u' a) := fun u u' hu hu' => by
    have hzero : ∀ {u}, IsNear u (p' + halfStep) → ∀ c, F c ≠ 0 → ∃ a, c = octantCube u a :=
      fun hu c hc => exists_eq_octantCube_of_cubeWeight_ne_zero hu
        (left_ne_zero_of_smul hc)
    refine sum_bij_ne_zero (fun a _ h => (hzero hu' _ h).choose) (fun _ _ _ => mem_univ _)
      (fun a _ ha a' _ ha' e => ?_) (fun a' _ ha' => ?_) fun a _ ha => ?_
    · exact octantCube_injective u ((hzero hu' _ ha).choose_spec.trans
        ((congrArg (octantCube u') e).trans (hzero hu' _ ha').choose_spec.symm))
    · obtain ⟨a, ha⟩ := hzero hu _ ha'
      refine ⟨a, mem_univ a, ha ▸ ha', octantCube_injective u' ?_⟩
      exact (hzero hu' _ (ha ▸ ha')).choose_spec.symm.trans ha.symm
    · exact congrArg F (hzero hu' _ ha).choose_spec
  exact congrArg Neg.neg (key (upperCorner p') _ (isNear_nearestVertex (p' + halfStep)) h)

/-- The mixture is smooth. -/
theorem contDiff_mixedField (sheets : Set Square) (S : Set Vertex) :
    ContDiff ℝ ∞ (mixedField sheets S) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hs : ContDiff ℝ ∞ fun p' => -∑ a : Octant,
      vertexWeight (octantCube (upperCorner p) a) p' •
        directionAt sheets S (octantCube (upperCorner p) a) :=
    (ContDiff.sum fun a _ => ((contDiff_cubeWeight _).comp
      (contDiff_id.add contDiff_const)).smul contDiff_const).neg
  refine hs.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
    (eventually_isNear (p := p + halfStep) (isNear_nearestVertex _))] with p' h
  exact mixedField_eq_sum h

/-- The field between the sheets. -/
def collarField (sheets : Set Square) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  mixedField sheets (cubesAt p) p

/-- On the cubes of a coherent set the field is the mixture of the set. -/
theorem collarField_eq_mixedField (hac : ∀ u, IsAcuteAt sheets u)
    (hS : S.Pairwise (InSector sheets)) (h : cubesAt p ⊆ S) :
    collarField sheets p = mixedField sheets S p := by
  rw [collarField, mixedField, mixedField, neg_inj]
  refine sum_congr rfl fun a _ => ?_
  by_cases h0 : vertexWeight (octantCube (upperCorner p) a) p = 0
  · simp [h0]
  obtain ⟨o, ho⟩ := exists_octantCube_mem (isNear_of_vertexWeight_ne_zero h0)
  obtain ⟨d, hd⟩ := (hac _).exists_direction o
  rw [directionAt_eq hac (hS.mono h) ho hd, directionAt_eq hac hS (h ho) hd]

/-- The field is smooth between the sheets. -/
theorem contDiffOn_collarField (hac : ∀ u, IsAcuteAt sheets u) (R : Set Vertex) :
    ContDiffOn ℝ ∞ (collarField sheets) (openCells sheets R) := fun p hp =>
  ((contDiff_mixedField sheets (cubesAt p)).contDiffAt.congr_of_eventuallyEq <| by
    filter_upwards [eventually_cubesAt_subset p] with p' h
    exact collarField_eq_mixedField hac hp.2 h).contDiffWithinAt

/-- The weights of the vertices share one. -/
theorem sum_vertexWeight (p : ℝ × ℝ × ℝ) :
    ∑ a : Octant, vertexWeight (octantCube (upperCorner p) a) p = 1 :=
  (sum_congr rfl fun a _ => cubeWeight_octantCube (isNear_nearestVertex _) a).trans
    (sum_octantWeight _ _)

/-- **Next to a sheet the field is against it.**  Let an octant `b` of the sector of a set of cubes
at `v` reach a sheet on the axis `q`, let the point be within a quarter of that plane and let `b`
be on the side of the point on the axes on which it is further away. -/
theorem pointCoord_mixedField (hac : ∀ u, IsAcuteAt sheets u) (hS : S.Pairwise (InSector sheets))
    (hv : IsNear v p) (hoS : octantCube v o ∈ S) (ho : octantCube v o ∈ cubesAt p)
    {d : Plane → ℤ} (hd : IsDirection sheets v o d) (hb : SameSector sheets v o b) {q : Plane}
    (he : IsExposed sheets v b q) (hq : |pointCoord q p - normalCoord q v| < 1 / 4)
    (hfar : ∀ r, 1 / 4 ≤ |pointCoord r p - normalCoord r v| →
      (b.side r = true ↔ (normalCoord r v : ℝ) ≤ pointCoord r p)) :
    pointCoord q (mixedField sheets S p) = -d q := by
  have key : ∀ w, vertexWeight w p ≠ 0 → pointCoord q (directionAt sheets S w) = d q := by
    intro w hw
    have hwn := isNear_of_vertexWeight_ne_zero hw
    have hcoord : ∀ r, (|pointCoord r p - normalCoord r v| < 1 / 4 →
        normalCoord r w = normalCoord r v) ∧
        (normalCoord r w = normalCoord r v ∨
          b.side r = true ∧ normalCoord r w = normalCoord r v + 1 ∨
          b.side r = false ∧ normalCoord r w = normalCoord r v - 1) := fun r => by
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (hwn r)
      obtain ⟨h₃, h₄⟩ := abs_lt.1 (hv r)
      have near : |pointCoord r p - normalCoord r v| < 1 / 4 →
          normalCoord r w = normalCoord r v := fun h => by
        obtain ⟨h₅, h₆⟩ := abs_lt.1 h
        have e₁ : normalCoord r w < normalCoord r v + 1 := by
          have : (normalCoord r w : ℝ) < (normalCoord r v : ℝ) + 1 := by linarith
          exact_mod_cast this
        have e₂ : normalCoord r v < normalCoord r w + 1 := by
          have : (normalCoord r v : ℝ) < (normalCoord r w : ℝ) + 1 := by linarith
          exact_mod_cast this
        omega
      refine ⟨near, ?_⟩
      by_cases h : |pointCoord r p - normalCoord r v| < 1 / 4
      · exact .inl (near h)
      have hs := hfar r (not_lt.1 h)
      rcases le_or_gt (normalCoord r v : ℝ) (pointCoord r p) with hle | hlt
      · rw [abs_of_nonneg (sub_nonneg.2 hle)] at h
        have e₁ : normalCoord r v < normalCoord r w + 1 := by
          have : (normalCoord r v : ℝ) < (normalCoord r w : ℝ) + 1 := by linarith [not_lt.1 h]
          exact_mod_cast this
        have e₂ : normalCoord r w < normalCoord r v + 2 := by
          have : (normalCoord r w : ℝ) < (normalCoord r v : ℝ) + 2 := by linarith
          exact_mod_cast this
        have := hs.2 hle
        simp only [this, true_and, Bool.true_eq_false, false_and, or_false]
        omega
      · rw [abs_of_neg (sub_neg.2 hlt)] at h
        have e₁ : normalCoord r w < normalCoord r v + 1 := by
          have : (normalCoord r w : ℝ) < (normalCoord r v : ℝ) + 1 := by linarith [not_lt.1 h]
          exact_mod_cast this
        have e₂ : normalCoord r v < normalCoord r w + 2 := by
          have : (normalCoord r v : ℝ) < (normalCoord r w : ℝ) + 2 := by linarith
          exact_mod_cast this
        have : b.side r = false := Bool.eq_false_iff.2 fun ht => hlt.not_ge (hs.1 ht)
        simp only [this, true_and, Bool.false_eq_true, false_and, false_or]
        omega
    obtain ⟨b', hb'⟩ : ∃ b', octantCube v b = octantCube w b' := by
      refine exists_eq_octantCube fun r => ?_
      rw [normalCoord_octantCube]
      rcases (hcoord r).2 with e | ⟨hs, e⟩ | ⟨hs, e⟩ <;> cases h : b.side r <;>
        simp_all
    obtain ⟨o', ho'⟩ := exists_octant_of_isNear hwn ho
    obtain ⟨d', hd'⟩ := (hac w).exists_direction o'
    rw [directionAt_eq hac hS (ho' ▸ hoS) hd', pointCoord_directionVec]
    have hwq : normalCoord q w = normalCoord q v := (hcoord q).1 hq
    have hside : b'.side q = b.side q := by
      have e := congrArg (normalCoord q) hb'
      rw [normalCoord_octantCube, normalCoord_octantCube, hwq] at e
      cases h₁ : b.side q <;> cases h₂ : b'.side q <;> simp [h₁, h₂] at e <;> first | rfl | omega
    have hflip : octantCube v (b.flip q) = octantCube w (b'.flip q) := ext_normalCoord fun r => by
      have e := congrArg (normalCoord r) hb'
      rw [normalCoord_octantCube, normalCoord_octantCube] at e ⊢
      rcases eq_or_ne r q with rfl | hr
      · rw [Octant.side_flip_self, Octant.side_flip_self, hwq, hside]
      · rwa [Octant.side_flip_of_ne _ hr, Octant.side_flip_of_ne _ hr]
    have he' : IsExposed sheets w b' q := by
      rwa [IsExposed, ← octantFace_eq_of_cubes hb' hflip]
    rw [hd.2 b q hb he, hd'.2 b' q
      (sameSector_of_octantCube_eq (hac v) hb ho'.symm hb') he', hside]
  have hlin : ∀ f : Octant → ℝ × ℝ × ℝ,
      pointCoord q (-∑ a, f a) = -∑ a, pointCoord q (f a) := fun f => by
    cases q <;> simp [pointCoord, Prod.fst_sum, Prod.snd_sum]
  rw [mixedField, hlin, ← one_mul (d q : ℝ), ← sum_vertexWeight p, sum_mul, neg_inj]
  refine sum_congr rfl fun a _ => ?_
  by_cases h0 : vertexWeight (octantCube (upperCorner p) a) p = 0
  · cases q <;> simp [h0, pointCoord]
  · rw [← key _ h0]
    cases q <;> simp [pointCoord]

/-- The point magnified `1 / κ` times about a vertex. -/
def magnify (κ : ℝ) (v : Vertex) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.x + (p.1 - v.x) / κ, v.y + (p.2.1 - v.y) / κ, v.z + (p.2.2 - v.z) / κ)

/-- Coordinates of a magnified point. -/
theorem pointCoord_magnify (κ : ℝ) (v : Vertex) (q : Plane) (p : ℝ × ℝ × ℝ) :
    pointCoord q (magnify κ v p) - normalCoord q v =
      (pointCoord q p - normalCoord q v) / κ := by
  cases q <;> simp [magnify, pointCoord, normalCoord]

/-- The step is flat off its width. -/
theorem deriv_step_eq_zero {t : ℝ} (h : 1 / 4 ≤ |t|) : deriv step t = 0 := by
  rcases le_abs.1 h with h | h
  · exact (show IsLocalMax step t from Filter.Eventually.of_forall fun s =>
      (step_le_one s).trans_eq (step_of_ge h).symm).deriv_eq_zero
  · exact (show IsLocalMin step t from Filter.Eventually.of_forall fun s =>
      (step_of_le (show t ≤ -1 / 4 by linarith)).trans_le (step_nonneg s)).deriv_eq_zero

/-- **The field raises the smoothed indicator of the sector.** -/
theorem fderiv_sectorFun_mixedField_pos (hac : ∀ u, IsAcuteAt sheets u)
    (hS : S.Pairwise (InSector sheets)) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hv : IsNear v p)
    (hoS : octantCube v o ∈ S) (ho : octantCube v o ∈ cubesAt p)
    (h₀ : 0 < sectorFun sheets v o (magnify κ v p))
    (h₁ : sectorFun sheets v o (magnify κ v p) < 1) :
    0 < fderiv ℝ (sectorFun sheets v o) (magnify κ v p) (mixedField sheets S p) := by
  classical
  obtain ⟨d, hd⟩ := (hac v).exists_direction o
  set P := magnify κ v p with hP
  have hformula : ∀ e, fderiv ℝ (sectorFun sheets v o) P e =
      -∑ q ∈ planes, pointCoord q e * d q * (deriv step (pointCoord q P - normalCoord q v) *
        exposedWeight sheets v o q P) := fun e => by
    have hf : HasFDerivAt (sectorFun sheets v o) (fderiv ℝ (sectorFun sheets v o) P)
        ((fun t : ℝ => P + t • e) 0) := by
      simpa using (contDiff_sectorFun.differentiable (by simp) P).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => P + t • e) e 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add P
    have h2 : HasDerivAt (fun t : ℝ => sectorFun sheets v o (P + t • e))
        (fderiv ℝ (sectorFun sheets v o) P e) 0 :=
      hf.comp_hasDerivAt (f := fun t : ℝ => P + t • e) (0 : ℝ) hl
    simpa using h2.unique (hasDerivAt_sectorFun hd P e 0)
  have heq : ∀ q, deriv step (pointCoord q P - normalCoord q v) * exposedWeight sheets v o q P ≠ 0 →
      pointCoord q (mixedField sheets S p) = -d q := fun q hne => by
    obtain ⟨b, hb, hwb⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
    simp only [mem_filter, mem_sector] at hb
    have hq : |pointCoord q p - normalCoord q v| < 1 / 4 := by
      refine lt_of_not_ge fun h => left_ne_zero_of_mul hne (deriv_step_eq_zero ?_)
      rw [hP, pointCoord_magnify, abs_div, abs_of_pos hκ, le_div_iff₀ hκ]
      linarith
    refine pointCoord_mixedField hac hS hv hoS ho hd hb.1 hb.2 hq fun r hr => ?_
    have hrq : r ≠ q := fun e => hr.not_gt (e ▸ hq)
    have hside := prod_ne_zero_iff.1 hwb r (mem_erase.2 ⟨hrq, mem_planes r⟩)
    rw [hP, pointCoord_magnify] at hside
    rcases le_abs.1 hr with h | h <;> cases hbr : b.side r <;>
      simp only [sideWeight, hbr, if_true, Bool.false_eq_true, if_false] at hside
    · exact absurd (by rw [step_of_ge (by rw [le_div_iff₀ hκ]; linarith), sub_self]) hside
    · exact iff_of_true rfl (by linarith)
    · exact iff_of_false (by simp) (by linarith)
    · exact absurd (step_of_le (by rw [div_le_iff₀ hκ]; linarith)) hside
  have hval : fderiv ℝ (sectorFun sheets v o) P (mixedField sheets S p) =
      -fderiv ℝ (sectorFun sheets v o) P (directionVec d) := by
    rw [hformula, hformula, neg_inj, ← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [pointCoord_directionVec]
    by_cases hne : deriv step (pointCoord q P - normalCoord q v) *
        exposedWeight sheets v o q P = 0
    · simp [hne]
    · rw [heq q hne]; ring
  rw [hval]
  exact neg_pos.2 (fderiv_sectorFun_neg hd h₀ h₁)

/-- A magnified weight of a cube at the point is at least an eighth. -/
theorem eighth_le_octantWeight_magnify {κ : ℝ} (hκ : 0 < κ) (ho : octantCube v o ∈ cubesAt p) :
    1 / 8 ≤ octantWeight v o (magnify κ v p) := by
  refine le_trans ?_ (prod_le_prod (f := fun _ : Plane => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
    fun q _ => ?_)
  · simp [planes]
    norm_num
  · have h := ho q
    rw [normalCoord_octantCube] at h
    rw [pointCoord_magnify]
    cases hb : o.side q <;>
      simp only [sideWeight, hb, if_true, Bool.false_eq_true, if_false, Int.cast_sub,
        Int.cast_one, sub_zero] at h ⊢
    · linarith [step_le_half (div_nonpos_of_nonpos_of_nonneg
        (show pointCoord q p - normalCoord q v ≤ 0 by linarith [h.2]) hκ.le)]
    · exact half_le_step (div_nonneg (by linarith [h.1]) hκ.le)

/-- A magnified smoothed indicator of the sector of a cube at the point is at least an eighth. -/
theorem eighth_le_sectorFun_magnify {κ : ℝ} (hκ : 0 < κ) (ho : octantCube v o ∈ cubesAt p) :
    1 / 8 ≤ sectorFun sheets v o (magnify κ v p) :=
  (eighth_le_octantWeight_magnify hκ ho).trans (single_le_sum
    (fun a _ => octantWeight_nonneg v a _) (mem_sector.2 (.refl : SameSector sheets v o o)))

end FloerLinks.Lattice
