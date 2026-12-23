/-
Lemmas only: at a fine mesh each vertex of an interface sees one sign or one monotone axis.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveWindowExists
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Fine.Subdivision

/-!
# Axes at the zeros on an interface

At each zero on the interface of a function that cuts it some axis off the lattice planes through
the zero has a derivative that is not zero.  By compactness there is one distance within which
each point of the interface sees one sign or one such axis.  So from some subdivision on, at each
vertex of the fine interface the sampled signs are equal or grow along an axis along which the
fine interface is invariant.

## Main definitions

* `FloerLinks.Lattice.SeesSign`, `FloerLinks.Lattice.SeesAxis`

## Main results

* `FloerLinks.Lattice.IsSignedInterface.exists_fderiv_axis_ne_zero`
* `FloerLinks.Lattice.IsSignedInterface.exists_threshold`
* `FloerLinks.Lattice.IsSignedInterface.exists_threshold_layered`
-/

noncomputable section

open Set Metric Topology Grid.Cubical
open FloerLinks.Detection (outerFaces mem_outerFaces)
open FloerLinks.Sampling (point vertexVector)
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ} {P : Finset Vertex} {g : Space → ℝ} {v : Vertex}

/-- Derivatives along axes of smooth functions are continuous. -/
theorem continuous_fderiv_axis (hg : ContDiff ℝ ∞ g) (r : Plane) :
    Continuous fun z => fderiv ℝ g z (EuclideanSpace.single (axisIndex r) 1) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The function has one sign within two meshes of the vertex. -/
def SeesSign (N : ℕ) (g : Space → ℝ) (v : Vertex) : Prop :=
  ∀ z ∈ closedBall (vertexPoint N v) (2 / N), g z ≠ 0

/-- Along the axis the function is strictly monotone within two meshes of the vertex. -/
def SeesAxis (N : ℕ) (g : Space → ℝ) (v : Vertex) (r : Plane) : Prop :=
  ∀ z ∈ closedBall (vertexPoint N v) (2 / N),
    fderiv ℝ g z (EuclideanSpace.single (axisIndex r) 1) ≠ 0

/-- **At a zero on the interface some axis off the lattice planes has a slope.** -/
theorem IsSignedInterface.exists_fderiv_axis_ne_zero (h : IsSignedInterface N P g) {y : Space}
    (hy : y ∈ interfaceSet N P) (h0 : g y = 0) :
    ∃ r, (∀ k : ℤ, pointCoord r (latticeCoords N y) ≠ k) ∧
      fderiv ℝ g y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 := by
  obtain ⟨δ, hδ, hδ8, hmargin⟩ := exists_margin (latticeCoords N y)
  have hclose : ∀ q, |pointCoord q (latticeCoords N y) - pointCoord q (latticeCoords N y)| ≤ δ :=
    fun q => by simpa using hδ.le
  obtain ⟨⟨c, hc, hyc⟩, c', hc', hyc'⟩ := hy
  obtain ⟨o, rfl, ho⟩ := exists_fits_of_mem hδ hδ8 hmargin hclose hyc
  obtain ⟨o', rfl, ho'⟩ := exists_fits_of_mem hδ hδ8 hmargin hclose hyc'
  obtain ⟨u, p, hu, hp, hex⟩ := exists_exposed ho ho' hc hc'
  obtain ⟨r, -, hr, hint⟩ := h.exists_axis h0 hu hp hex
  refine ⟨r, fun k hk => hint ?_, hr⟩
  have hd := abs_le.1 (abs_sub_nearestVertex (latticeCoords N y) r)
  rw [hk] at hd
  have h₁ : k < normalCoord r (nearestVertex (latticeCoords N y)) + 1 := by
    exact_mod_cast (show (k : ℝ) < normalCoord r (nearestVertex (latticeCoords N y)) + 1 by
      linarith)
  have h₂ : normalCoord r (nearestVertex (latticeCoords N y)) < k + 1 := by
    exact_mod_cast (show (normalCoord r (nearestVertex (latticeCoords N y)) : ℝ) < k + 1 by
      linarith)
  rw [IsIntegral, hk, show k = normalCoord r (nearestVertex (latticeCoords N y)) by omega]

/-- The lattice coordinates of a fine vertex. -/
theorem pointCoord_fineVertex (hN : 0 < N) (hM : 0 < M) (v : Vertex) (q : Plane) :
    pointCoord q (latticeCoords N (vertexPoint (N * M) v)) = normalCoord q v / M := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  cases q <;> simp [latticeCoords, vertexPoint, latticePoint, pointCoord, normalCoord] <;>
    field_simp

/-- The vertices of the fine interface lie on the interface. -/
theorem fineVertex_mem_interfaceSet (hN : 0 < N) (hM : 0 < M) {v : Vertex} {o : Octant}
    {p : Plane} (he : IsExposed (↑(outerFaces (fineCubes M P)) : Set Square) v o p) :
    vertexPoint (N * M) v ∈ interfaceSet N P := by
  have hx : ∀ a : Octant, latticeCoords N (vertexPoint (N * M) v) ∈
      closedCube (octantCube (coarseCube M v) (coarseOctant M v a)) := fun a => by
    convert vertexVector_mem_closedCube hM v a using 1
    refine ext_pointCoord fun q => ?_
    rw [pointCoord_fineVertex hN hM, pointCoord_smul_vertexVector]
  rw [isExposed_outerFaces_iff, octantCube_mem_fineCubes hM, octantCube_mem_fineCubes hM] at he
  by_cases h : octantCube (coarseCube M v) (coarseOctant M v o) ∈ P
  · exact ⟨⟨_, h, hx o⟩, _, fun h' => he (iff_of_true h' h), hx _⟩
  · exact ⟨⟨_, not_not.1 fun h' => he (iff_of_false h' h), hx _⟩, _, h, hx o⟩

/-- **From some subdivision on each vertex of the fine interface sees one sign or one axis.** -/
theorem IsSignedInterface.exists_threshold (h : IsSignedInterface N P g) :
    ∃ M₀, 0 < M₀ ∧ ∀ M, M₀ ≤ M → ∀ v o p,
      IsExposed (↑(outerFaces (fineCubes M P)) : Set Square) v o p →
        SeesSign (N * M) g v ∨ ∃ r, ¬OnCoarse M v r ∧ SeesAxis (N * M) g v r := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  let W : Option Plane → Set Space := fun
    | none => {z | g z ≠ 0}
    | some r => {z | fderiv ℝ g z (EuclideanSpace.single (axisIndex r) 1) ≠ 0} ∩
        {z | pointCoord r (latticeCoords N z) ∉ range ((↑) : ℤ → ℝ)}
  have hW : ∀ i, IsOpen (W i) := by
    rintro (_ | r)
    · exact isOpen_ne.preimage h.contDiff.continuous
    · exact (isOpen_ne.preimage (continuous_fderiv_axis h.contDiff r)).inter
        (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage
          ((contDiff_pointCoord r).continuous.comp (hT ▸ T.continuous)))
  have hcov : interfaceSet N P ⊆ ⋃ i, W i := fun y hy => by
    by_cases h0 : g y = 0
    · obtain ⟨r, hr, hd⟩ := h.exists_fderiv_axis_ne_zero hy h0
      exact mem_iUnion.2 ⟨some r, hd, fun ⟨k, hk⟩ => hr k hk.symm⟩
    · exact mem_iUnion.2 ⟨none, h0⟩
  obtain ⟨δ, hδ, hball⟩ :=
    lebesgue_number_lemma_of_metric (isCompact_interfaceSet h.pos) hW hcov
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / (δ * N))
  refine ⟨M₀ + 1, M₀.succ_pos, fun M hM v o p he => ?_⟩
  have hM' : 0 < M := by omega
  have hNM : (0 : ℝ) < (N * M : ℕ) := by exact_mod_cast Nat.mul_pos h.pos hM'
  have hsub : closedBall (vertexPoint (N * M) v) (2 / (N * M : ℕ)) ⊆
      ball (vertexPoint (N * M) v) δ := by
    refine closedBall_subset_ball ?_
    have hN0 : (0 : ℝ) < N := by exact_mod_cast h.pos
    rw [div_lt_iff₀ hNM]
    have hMr : (M₀ : ℝ) + 1 ≤ M := by exact_mod_cast hM
    rw [div_lt_iff₀ (mul_pos hδ hN0)] at hM₀
    push_cast
    nlinarith [mul_pos hδ hN0]
  obtain ⟨i, hi⟩ := hball _ (fineVertex_mem_interfaceSet h.pos hM' he)
  rcases i with _ | r
  · exact .inl fun z hz => hi (hsub hz)
  · refine .inr ⟨r, fun hon => (hi (mem_ball_self hδ)).2 ?_, fun z hz => (hi (hsub hz)).1⟩
    obtain ⟨k, hk⟩ := onCoarse_iff.1 hon
    refine ⟨k, ?_⟩
    rw [pointCoord_fineVertex h.pos hM', hk]
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM'.ne'
    push_cast
    field_simp

/-- Off the coarse planes of an axis the fine interface is invariant along it. -/
theorem isExposed_flip_of_not_onCoarse (hM : 0 < M) {v : Vertex} {r : Plane}
    (hr : ¬OnCoarse M v r) {o : Octant} {p : Plane}
    (he : IsExposed (↑(outerFaces (fineCubes M P)) : Set Square) v o p) :
    p ≠ r ∧ IsExposed (↑(outerFaces (fineCubes M P)) : Set Square) v (o.flip r) p ∧
      (octantCube v (o.flip r) ∈ fineCubes M P ↔ octantCube v o ∈ fineCubes M P) := by
  rw [isExposed_fineCubes_iff hM] at he ⊢
  refine ⟨fun e => hr (e ▸ he.1), ⟨he.1, ?_⟩, ?_⟩
  · rw [coarseOctant_flip_of_not_on hr]
    exact he.2
  · rw [octantCube_mem_fineCubes hM, octantCube_mem_fineCubes hM, coarseOctant_flip_of_not_on hr]

/-- A point within half a mesh of a vertex on each axis is within one mesh of it. -/
theorem dist_vertexPoint_le (hN : 0 < N) {v : Vertex} {z : Space}
    (hz : ∀ q, |pointCoord q (latticeCoords N z) - normalCoord q v| ≤ 1 / 2) :
    dist z (vertexPoint N v) ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ q, |(z - vertexPoint N v) (axisIndex q)| ≤ 1 / (2 * N) := fun q => by
    have h := hz q
    rw [pointCoord_latticeCoords] at h
    have e : vertexPoint N v (axisIndex q) = (normalCoord q v : ℝ) / N := by
      cases q <;> simp [vertexPoint, latticePoint, axisIndex, normalCoord, div_eq_inv_mul]
    rw [PiLp.sub_apply, e, le_div_iff₀ (by positivity)]
    rw [show |z (axisIndex q) - normalCoord q v / (N : ℝ)| * (2 * N) =
      2 * (|z (axisIndex q) - normalCoord q v / (N : ℝ)| * |(N : ℝ)|) by
        rw [abs_of_pos hN']; ring, ← abs_mul, sub_mul, div_mul_cancel₀ _ hN'.ne']
    linarith
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  have k₁ := pow_le_pow_left₀ (abs_nonneg _) (key .yz) 2
  have k₂ := pow_le_pow_left₀ (abs_nonneg _) (key .xz) 2
  have k₃ := pow_le_pow_left₀ (abs_nonneg _) (key .xy) 2
  simp only [axisIndex] at k₁ k₂ k₃
  have e : (1 / (2 * (N : ℝ))) ^ 2 * 4 = (1 / (N : ℝ)) ^ 2 := by
    field_simp
    ring
  have hpos : 0 ≤ (1 / (2 * (N : ℝ))) ^ 2 := sq_nonneg _
  linarith

/-- Seeing one sign, all nearby values have the sign of that at the vertex. -/
theorem SeesSign.pos_iff (h : SeesSign N g v) (hg : Continuous g) {z z' : Space}
    (hz : z ∈ closedBall (vertexPoint N v) (2 / N))
    (hz' : z' ∈ closedBall (vertexPoint N v) (2 / N)) : 0 < g z ↔ 0 < g z' := by
  have key : ∀ a ∈ closedBall (vertexPoint N v) (2 / N),
      ∀ b ∈ closedBall (vertexPoint N v) (2 / N), 0 < g a → 0 < g b := fun a ha b hb hpos => by
    by_contra! hle
    obtain ⟨u, hu, hu0⟩ := (convex_closedBall _ _).isPreconnected.intermediate_value hb ha
      hg.continuousOn ⟨hle, hpos.le⟩
    exact h u hu hu0
  exact ⟨key z hz z' hz', key z' hz' z hz⟩

/-- Seeing an axis, the slope along it has one sign nearby. -/
theorem SeesAxis.mul_pos {r : Plane} (h : SeesAxis N g v r) (hg : ContDiff ℝ ∞ g) :
    ∃ t : Bool, ∀ z ∈ closedBall (vertexPoint N v) (2 / N),
      0 < sideSgn t * fderiv ℝ g z (EuclideanSpace.single (axisIndex r) 1) := by
  have h0 := h _ (mem_closedBall_self (by positivity))
  refine ⟨decide (0 < fderiv ℝ g (vertexPoint N v) (EuclideanSpace.single (axisIndex r) 1)),
    fun z hz => ?_⟩
  by_contra! hle
  obtain ⟨u, hu, hu0⟩ := (convex_closedBall _ _).isPreconnected.intermediate_value hz
    (mem_closedBall_self (show (0 : ℝ) ≤ 2 / N by positivity))
    ((continuous_const (y := sideSgn 
      (decide (0 < fderiv ℝ g (vertexPoint N v) (EuclideanSpace.single (axisIndex r) 1))))).mul
      (continuous_fderiv_axis hg r)).continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, by
      rcases h0.lt_or_gt with hs | hs
      · simp [sideSgn, hs.le, not_lt.2 hs.le]
      · simp [sideSgn, hs, hs.le]⟩)
  refine h u hu ?_
  rcases mul_eq_zero.1 hu0 with e | e
  · simp only [sideSgn] at e
    split_ifs at e <;> norm_num at e
  · exact e

/-- Along an axis of slope the function grows on segments of the ball. -/
theorem SeesAxis.lt_of_pos {r : Plane} {t : Bool} (hg : ContDiff ℝ ∞ g)
    (ht : ∀ z ∈ closedBall (vertexPoint N v) (2 / N),
      0 < sideSgn t * fderiv ℝ g z (EuclideanSpace.single (axisIndex r) 1))
    {z z' : Space} (hz : z ∈ closedBall (vertexPoint N v) (2 / N))
    (hz' : z' ∈ closedBall (vertexPoint N v) (2 / N)) {d : ℝ} (hd : 0 < d)
    (he : z' = z + (sideSgn t * d) • EuclideanSpace.single (axisIndex r) (1 : ℝ)) :
    g z < g z' := by
  set e : Space := (sideSgn t * d) • EuclideanSpace.single (axisIndex r) (1 : ℝ)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => g (z + s • e))
      (sideSgn t * d * fderiv ℝ g (z + s • e) (EuclideanSpace.single (axisIndex r) 1)) s :=
    fun s => by
    have hl : HasDerivAt (fun s : ℝ => z + s • e) e s := by
      simpa using ((hasDerivAt_id' s).smul_const e).const_add z
    exact (((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hl).congr_deriv
      (by rw [map_smul, smul_eq_mul])
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, z + s • e ∈ closedBall (vertexPoint N v) (2 / N) :=
    fun s hs => (convex_closedBall _ _).add_smul_mem hz (he ▸ hz') hs
  have := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1)
    (fun s _ => (hline s).continuousAt.continuousWithinAt) (fun s _ => (hline s).hasDerivWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs
      rw [mul_right_comm]
      exact _root_.mul_pos (ht _ (hseg s ⟨hs.1.le, hs.2.le⟩)) hd)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simpa [he] using this

/-- The centre of a square at a vertex: half a mesh out on the axes in it. -/
theorem pointCoord_squareCentre (v : Vertex) (o : Octant) (p q : Plane) :
    pointCoord q (squareCentre (octantFace v o p)) =
      normalCoord q v + if q = p then 0 else sideSgn (o.side q) / 2 := by
  obtain ⟨a, b, c⟩ := o
  cases p <;> cases q <;> cases a <;> cases b <;> cases c <;>
    simp [squareCentre, point, centre, octantFace, Square.cubeOn, Plane.normal, pointCoord,
      normalCoord, Octant.side, sideSgn] <;> ring

/-- The centres of the squares at a vertex are within one mesh. -/
theorem latticeSpace_squareCentre_mem (hN : 0 < N) (v : Vertex) (o : Octant) (p : Plane) :
    latticeSpace N (squareCentre (octantFace v o p)) ∈ closedBall (vertexPoint N v) (2 / N) := by
  rw [mem_closedBall]
  refine (dist_vertexPoint_le hN fun q => ?_).trans
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N))
  rw [latticeCoords_latticeSpace hN, pointCoord_squareCentre, add_sub_cancel_left]
  split_ifs
  · simp
  · cases o.side q <;> norm_num [sideSgn]

/-- **Along an axis of slope off the coarse planes the fine squares come in two layers** with
signs growing towards the side to which the function grows. -/
theorem sampledSign_layers (hN : 0 < N) (hM : 0 < M) (hg : ContDiff ℝ ∞ g) {r : Plane} {t : Bool}
    (hr : ¬OnCoarse M v r)
    (ht : ∀ z ∈ closedBall (vertexPoint (N * M) v) (2 / (N * M : ℕ)),
      0 < sideSgn t * fderiv ℝ g z (EuclideanSpace.single (axisIndex r) 1))
    {o : Octant} {p : Plane}
    (he : IsExposed (↑(outerFaces (fineCubes M P)) : Set Square) v o p) :
    p ≠ r ∧ IsExposed (↑(outerFaces (fineCubes M P)) : Set Square) v (o.flip r) p ∧
      (o.side r = t → sampledSign (N * M) g (octantFace v (o.flip r) p) = true →
        sampledSign (N * M) g (octantFace v o p) = true) := by
  have hNM : 0 < N * M := Nat.mul_pos hN hM
  obtain ⟨hpr, hflip, -⟩ := isExposed_flip_of_not_onCoarse hM hr he
  refine ⟨hpr, hflip, fun hside hpos => ?_⟩
  have hpos' := of_decide_eq_true hpos
  refine decide_eq_true (hpos'.trans (SeesAxis.lt_of_pos hg ht
    (latticeSpace_squareCentre_mem hNM v _ p) (latticeSpace_squareCentre_mem hNM v o p)
    (show (0 : ℝ) < 1 / (N * M : ℕ) by positivity) ?_))
  ext i
  obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
    fin_cases i
    exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
  simp only [PiLp.add_apply, PiLp.smul_apply, latticeSpace_apply, PiLp.single_apply,
    axisIndex_injective.eq_iff, pointCoord_squareCentre]
  by_cases hq : q = r
  · subst hq
    rw [if_neg hpr.symm, if_neg hpr.symm, Octant.side_flip_self, ← hside]
    cases o.side q <;> simp [sideSgn] <;> ring
  · rw [Octant.side_flip_of_ne _ hq]
    simp [hq]

/-- **Sampled on a fine subdivision the function gives layered signs.** -/
theorem IsSignedInterface.exists_threshold_layered (h : IsSignedInterface N P g) :
    ∃ M₀, 0 < M₀ ∧ ∀ M, M₀ ≤ M →
      IsLayeredSign (fineCubes M P) (sampledSign (N * M) g) := by
  obtain ⟨M₀, hM₀, hall⟩ := h.exists_threshold
  refine ⟨M₀, hM₀, fun M hM v => ?_⟩
  have hM' : 0 < M := by omega
  have hNM : 0 < N * M := Nat.mul_pos h.pos hM'
  by_cases hex : ∃ o p, IsExposed (↑(outerFaces (fineCubes M P)) : Set Square) v o p
  swap
  · exact .inl fun o _ p _ he => absurd ⟨o, p, he⟩ hex
  obtain ⟨o₀, p₀, he₀⟩ := hex
  rcases hall M hM v o₀ p₀ he₀ with hs | ⟨r, hr, ha⟩
  · refine .inl fun o o' p p' _ _ => decide_eq_decide.2 ?_
    exact hs.pos_iff h.contDiff.continuous (latticeSpace_squareCentre_mem hNM v o p)
      (latticeSpace_squareCentre_mem hNM v o' p')
  obtain ⟨t, ht⟩ := ha.mul_pos h.contDiff
  exact .inr ⟨r, t, fun o p he => sampledSign_layers h.pos hM' h.contDiff hr ht he⟩

end FloerLinks.Lattice

end
