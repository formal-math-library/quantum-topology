/-
Lemmas only: the rounded part of a region as a closed set in space and in the sphere.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Position

/-!
# The topology of a rounding

The smoothed share of a sector does not depend on the vertex from which it is read.  So near each
of its points the rounded part of a region is where one share is at least fifteen sixteenths: it
is closed, lies in the open region, and its frontier is where the share is exactly that, a regular
level that stays in a bounded part of space.  The point at infinity is therefore on the edge of no
rounding.

## Main results

* `FloerLinks.Lattice.sectorValue_eq_of_octantCube`: independence of the vertex.
* `FloerLinks.Lattice.eventually_mem_roundedPart_iff`: the local form.
* `FloerLinks.Lattice.mem_frontier_roundedPart_iff`: the frontier.
* `FloerLinks.Lattice.roundedPart_subset_openRegion`: the rounded part is in the open region.
* `FloerLinks.Lattice.northPole_notMem_frontier_roundedSide`: infinity is off the edge.
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open Canon (SphereThree)
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {sheets : Set Square} {c₀ v v' : Vertex} {o o' : Octant} {y : Space}

variable (N) in
/-- Mesh coordinates are linear. -/
theorem exists_latticeCoords_eq : ∃ T : Space →L[ℝ] ℝ × ℝ × ℝ, ⇑T = latticeCoords N :=
  ⟨((N : ℝ) • EuclideanSpace.proj (1 : Fin 3)).prod
    (((N : ℝ) • EuclideanSpace.proj (0 : Fin 3)).prod
    ((N : ℝ) • EuclideanSpace.proj (2 : Fin 3))), funext fun y => by
      simp [latticeCoords, mul_comm]⟩

/-- Magnified coordinates have the derivative of mesh coordinates, magnified. -/
theorem exists_hasFDerivAt_magnified (v : Vertex) (y : Space) : ∃ T : Space →L[ℝ] ℝ × ℝ × ℝ,
    (∀ w, T w = κ⁻¹ • latticeCoords N w) ∧ HasFDerivAt (magnified N κ v) T y := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  refine ⟨κ⁻¹ • T, fun w => by simp [hT], ?_⟩
  refine ((κ⁻¹ • T).hasFDerivAt.const_add
    ((v.x - v.x / κ, v.y - v.y / κ, v.z - v.z / κ) : ℝ × ℝ × ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  simp only [smul_apply, hT, magnified, latticeCoords, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The share of a sector is smooth in space. -/
theorem contDiff_sectorValue : ContDiff ℝ ∞ (sectorValue N κ sheets v o) :=
  contDiff_sectorFun.comp (f := magnified N κ v)
    (ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop) (by fun_prop)))

/-- The slope of a share is read in magnified coordinates. -/
theorem fderiv_sectorValue (y w : Space) : fderiv ℝ (sectorValue N κ sheets v o) y w =
    fderiv ℝ (sectorFun sheets v o) (magnified N κ v y) (κ⁻¹ • latticeCoords N w) := by
  obtain ⟨T, hT, hd⟩ := exists_hasFDerivAt_magnified (N := N) (κ := κ) v y
  have := ((contDiff_sectorFun (sheets := sheets) (v := v) (o := o)).differentiable (by simp)
    (magnified N κ v y)).hasFDerivAt.comp y hd
  rw [show sectorValue N κ sheets v o = sectorFun sheets v o ∘ magnified N κ v from rfl,
    this.fderiv, ContinuousLinearMap.comp_apply, hT]

/-- Points near a point are near the same vertices. -/
theorem eventually_isNear_latticeCoords (hv : IsNear v (latticeCoords N y)) :
    ∀ᶠ z in 𝓝 y, IsNear v (latticeCoords N z) := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  rw [← hT] at hv ⊢
  exact (T.continuous.tendsto y).eventually (eventually_isNear hv)

variable (N) in
/-- A point is in the closed cube of its octant at its vertex. -/
theorem mem_closedCube_cubeOf (y : Space) : latticeCoords N y ∈ closedCube (cubeOf N y) := by
  intro q
  have hs : (octantOf N y).side q =
      decide ((normalCoord q (vertexNear N y) : ℝ) ≤ pointCoord q (latticeCoords N y)) := by
    cases q <;> rfl
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_sub_nearestVertex (latticeCoords N y) q)
  rw [cubeOf, normalCoord_octantCube, hs]
  unfold vertexNear
  split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> push_cast <;>
    constructor <;> linarith

/-- At a vertex near the point the magnified share is that of the shrunk point. -/
theorem sectorValue_eq_sectorFun_shrinkPoint (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hv : IsNear v (latticeCoords N y)) :
    sectorValue N κ sheets v o y = sectorFun sheets v o (shrinkPoint κ (latticeCoords N y)) :=
  (sectorFun_shrinkPoint hκ hκ' hv o).symm

/-- From a near vertex the cube of a point is that of an octant of share at least an eighth. -/
theorem exists_octantCube_eq_of_mem_closedCube (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hv : IsNear v (latticeCoords N y)) {c : Vertex} (hc : latticeCoords N y ∈ closedCube c) :
    ∃ a, octantCube v a = c ∧ 1 / 8 ≤ octantWeight v a (magnified N κ v y) := by
  have h8 := eighth_le_cubeWeight (shrinkPoint_mem_closedCube hκ hc)
  have hn := isNear_shrinkPoint hκ hκ' hv
  obtain ⟨a, rfl⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hn (c := c) (by linarith)
  rw [cubeWeight_octantCube hn, octantWeight_shrinkPoint hκ hκ' hv] at h8
  exact ⟨a, rfl, h8⟩

/-- A sector's share of a point is the same from every vertex near the point. -/
theorem sectorFun_eq_of_octantCube (hac : ∀ w, IsAcuteAt sheets w) {p : ℝ × ℝ × ℝ}
    (hv : IsNear v p) (hv' : IsNear v' p) (e : octantCube v o = octantCube v' o') :
    sectorFun sheets v o p = sectorFun sheets v' o' p := by
  classical
  have key : ∀ {a b : Vertex} {i j : Octant}, IsNear a p → IsNear b p →
      octantCube a i = octantCube b j → sectorFun sheets a i p ≤ sectorFun sheets b j p := by
    intro a b i j ha hb hij
    have hsum : ∀ {w : Vertex} {k : Octant}, IsNear w p → sectorFun sheets w k p =
        ∑ c ∈ (sector sheets w k).image (octantCube w), cubeWeight c p := fun hw => by
      rw [Finset.sum_image fun _ _ _ _ h => octantCube_injective _ h]
      exact Finset.sum_congr rfl fun _ _ => (cubeWeight_octantCube hw _).symm
    rw [hsum ha, hsum hb, ← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_)
      fun c _ _ => cubeWeight_nonneg c p
    obtain ⟨hc, hne⟩ := Finset.mem_filter.1 hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨l, hl⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hb hne
    exact Finset.mem_image.2 ⟨l, mem_sector.2 (sameSector_of_octantCube_eq (hac a)
      (mem_sector.1 hk) hij hl), hl.symm⟩
  exact le_antisymm (key hv hv' e) (key hv' hv e.symm)

/-- The share of a sector is the same from every vertex near the point. -/
theorem sectorValue_eq_of_octantCube (hac : ∀ w, IsAcuteAt sheets w) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hv : IsNear v (latticeCoords N y)) (hv' : IsNear v' (latticeCoords N y))
    (e : octantCube v o = octantCube v' o') :
    sectorValue N κ sheets v o y = sectorValue N κ sheets v' o' y := by
  rw [sectorValue_eq_sectorFun_shrinkPoint hκ hκ' hv,
    sectorValue_eq_sectorFun_shrinkPoint hκ hκ' hv']
  exact sectorFun_eq_of_octantCube hac (isNear_shrinkPoint hκ hκ' hv)
    (isNear_shrinkPoint hκ hκ' hv') e

/-- The share of the own sector of a point is read at every vertex near it. -/
theorem sectorValue_eq_of_octantCube_eq (hac : ∀ w, IsAcuteAt sheets w) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hv : IsNear v (latticeCoords N y)) (e : octantCube v o = cubeOf N y) :
    sectorValue N κ sheets v o y =
      sectorValue N κ sheets (vertexNear N y) (octantOf N y) y :=
  sectorValue_eq_of_octantCube hac hκ hκ' hv (isNear_nearestVertex _) e

/-- Octants of one sector have one share. -/
theorem sectorValue_eq_of_sameSector (h : SameSector sheets v o o') (y : Space) :
    sectorValue N κ sheets v o' y = sectorValue N κ sheets v o y := by
  rw [sectorValue, sectorValue, sectorFun, sectorFun, sector_eq_of_sameSector h]

/-- Where a share exceeds seven eighths all cubes at the point are in that sector. -/
theorem exists_sameSector_of_mem_closedCube (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hv : IsNear v (latticeCoords N y))
    (h : 7 / 8 < sectorValue N κ sheets v o y) {c : Vertex}
    (hc : latticeCoords N y ∈ closedCube c) :
    ∃ a, octantCube v a = c ∧ SameSector sheets v o a := by
  obtain ⟨a, ha, h8⟩ := exists_octantCube_eq_of_mem_closedCube hκ hκ' hv hc
  refine ⟨a, ha, by_contra fun hs => ?_⟩
  have := sectorFun_add_octantWeight_le (p := magnified N κ v y) hs
  simp only [sectorValue] at h
  linarith

/-- The rounded part seen from a vertex. -/
theorem mem_roundedPart_iff (hac : ∀ w, IsAcuteAt sheets w) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hv : IsNear v (latticeCoords N y)) : y ∈ roundedPart N κ sheets c₀ ↔
      ∃ o, SameRegion sheets c₀ (octantCube v o) ∧ 15 / 16 ≤ sectorValue N κ sheets v o y := by
  constructor
  · rintro ⟨hr, hF⟩
    obtain ⟨o, ho, -⟩ :=
      exists_octantCube_eq_of_mem_closedCube hκ hκ' hv (mem_closedCube_cubeOf N y)
    exact ⟨o, ho.symm ▸ hr, by rwa [sectorValue_eq_of_octantCube_eq hac hκ hκ' hv ho]⟩
  · rintro ⟨o, hr, hF⟩
    obtain ⟨a, ha, hs⟩ := exists_sameSector_of_mem_closedCube hκ hκ' hv
      (show 7 / 8 < sectorValue N κ sheets v o y by linarith) (mem_closedCube_cubeOf N y)
    refine ⟨ha ▸ hr.trans hs.sameRegion, ?_⟩
    rwa [← sectorValue_eq_of_octantCube_eq hac hκ hκ' hv ha, sectorValue_eq_of_sameSector hs]

/-- **The rounded part is closed.** -/
theorem isClosed_roundedPart (hac : ∀ w, IsAcuteAt sheets w) (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    IsClosed (roundedPart N κ sheets c₀) := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro y hy
  have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
  rw [mem_compl_iff, mem_roundedPart_iff hac hκ hκ' hv] at hy
  have ho : ∀ o : Octant, ∀ᶠ z in 𝓝 y, ¬(SameRegion sheets c₀ (octantCube (vertexNear N y) o) ∧
      15 / 16 ≤ sectorValue N κ sheets (vertexNear N y) o z) := by
    intro o
    by_cases hr : SameRegion sheets c₀ (octantCube (vertexNear N y) o)
    · filter_upwards [(contDiff_sectorValue.continuous.tendsto y).eventually
        (gt_mem_nhds (lt_of_not_ge fun h => hy ⟨o, hr, h⟩))] with z hz h
      exact not_le.2 hz h.2
    · exact Eventually.of_forall fun _ h => hr h.1
  filter_upwards [eventually_all.2 ho, eventually_isNear_latticeCoords hv] with z hz hzv
  rw [mem_compl_iff, mem_roundedPart_iff hac hκ hκ' hzv]
  exact fun ⟨o, h⟩ => hz o h

/-- **The local form.** Near a point of the rounded part it is where the share of the sector of
that point is at least fifteen sixteenths, and there this is the share of the own sector. -/
theorem eventually_mem_roundedPart_iff (hac : ∀ w, IsAcuteAt sheets w) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hy : y ∈ roundedPart N κ sheets c₀) : ∀ᶠ z in 𝓝 y,
      (z ∈ roundedPart N κ sheets c₀ ↔
        15 / 16 ≤ sectorValue N κ sheets (vertexNear N y) (octantOf N y) z) ∧
      (z ∈ roundedPart N κ sheets c₀ → sectorValue N κ sheets (vertexNear N z) (octantOf N z) z =
        sectorValue N κ sheets (vertexNear N y) (octantOf N y) z) := by
  have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
  filter_upwards [eventually_isNear_latticeCoords hv,
    (contDiff_sectorValue.continuous.tendsto y).eventually
      (lt_mem_nhds (show (7 / 8 : ℝ) < sectorValue N κ sheets (vertexNear N y) (octantOf N y) y by
        linarith [hy.2]))] with z hzv hz
  refine ⟨?_, fun _ => ?_⟩
  · rw [mem_roundedPart_iff hac hκ hκ' hzv]
    refine ⟨?_, fun h => ⟨_, hy.1, h⟩⟩
    rintro ⟨o, -, h⟩
    by_cases hs : SameSector sheets (vertexNear N y) (octantOf N y) o
    · rwa [← sectorValue_eq_of_sameSector hs]
    · have := sectorFun_add_sectorFun_le (p := magnified N κ (vertexNear N y) z) hs
      simp only [sectorValue] at h hz
      linarith
  · obtain ⟨a, ha, hs⟩ :=
      exists_sameSector_of_mem_closedCube hκ hκ' hzv hz (mem_closedCube_cubeOf N z)
    rw [← sectorValue_eq_of_octantCube_eq hac hκ hκ' hzv ha, sectorValue_eq_of_sameSector hs]

/-- A share strictly between zero and one decreases along every vector that points along the
direction of its sector. -/
theorem fderiv_sectorValue_neg (hN : 0 < N) (hκ : 0 < κ) {d : Plane → ℤ}
    (hd : IsDirection sheets v o d) (h₀ : 0 < sectorValue N κ sheets v o y)
    (h₁ : sectorValue N κ sheets v o y < 1) {w : Space}
    (hw : ∀ q, d q ≠ 0 → 0 < w (axisIndex q) * d q) :
    fderiv ℝ (sectorValue N κ sheets v o) y w < 0 := by
  have h := fderiv_sectorFun_pos hd h₀ h₁ (e := -(κ⁻¹ • latticeCoords N w)) fun q hq => by
    have e : pointCoord q (-(κ⁻¹ • latticeCoords N w)) = -(κ⁻¹ * (w (axisIndex q) * N)) := by
      cases q <;> rfl
    rw [e, neg_mul, neg_lt_zero]
    have : 0 < κ⁻¹ * N * (w (axisIndex q) * d q) :=
      mul_pos (mul_pos (inv_pos.2 hκ) (Nat.cast_pos.2 hN)) (hw q hq)
    linarith
  rw [map_neg, neg_pos] at h
  rwa [fderiv_sectorValue]

/-- A share strictly between zero and one has a direction of decrease. -/
theorem exists_fderiv_sectorValue_neg (hN : 0 < N) (hκ : 0 < κ) (hac : IsAcuteAt sheets v)
    (h₀ : 0 < sectorValue N κ sheets v o y) (h₁ : sectorValue N κ sheets v o y < 1) :
    ∃ w, fderiv ℝ (sectorValue N κ sheets v o) y w < 0 := by
  obtain ⟨d, hd⟩ := hac.exists_direction o
  refine ⟨!₂[(d .xz : ℝ), (d .yz : ℝ), (d .xy : ℝ)], fderiv_sectorValue_neg hN hκ hd h₀ h₁ ?_⟩
  intro q hq
  have hq' : (d q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : 0 < (d q : ℝ) * d q := mul_self_pos.2 hq'
  cases q <;> simpa [axisIndex] using h

/-- **The frontier of the rounded part** is the level fifteen sixteenths. -/
theorem mem_frontier_roundedPart_iff (hN : 0 < N) (hac : ∀ w, IsAcuteAt sheets w)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    y ∈ frontier (roundedPart N κ sheets c₀) ↔ y ∈ roundedPart N κ sheets c₀ ∧
      sectorValue N κ sheets (vertexNear N y) (octantOf N y) y = 15 / 16 := by
  rw [(isClosed_roundedPart hac hκ hκ').frontier_eq, Set.mem_sdiff]
  refine and_congr_right fun hy => ⟨fun hi => ?_, fun he hi => ?_⟩
  · by_contra hne
    refine hi (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [eventually_mem_roundedPart_iff hac hκ hκ' hy,
      (contDiff_sectorValue.continuous.tendsto y).eventually
        (lt_mem_nhds (lt_of_le_of_ne hy.2 (Ne.symm hne)))] with z hz hlt
    exact hz.1.2 hlt.le
  · have hmin : IsLocalMin (sectorValue N κ sheets (vertexNear N y) (octantOf N y)) y := by
      filter_upwards [eventually_mem_roundedPart_iff hac hκ hκ' hy, mem_interior_iff_mem_nhds.1 hi]
        with z hz hzi
      rw [he]
      exact hz.1.1 hzi
    obtain ⟨w, hd⟩ := exists_fderiv_sectorValue_neg hN hκ (hac (vertexNear N y))
      (o := octantOf N y) (y := y) (by rw [he]; norm_num) (by rw [he]; norm_num)
    rw [hmin.fderiv_eq_zero, zero_apply] at hd
    exact lt_irrefl _ hd

/-- **The rounded part lies in the open region.** -/
theorem roundedPart_subset_openRegion (hac : ∀ w, IsAcuteAt sheets w) (hκ : 0 < κ)
    (hκ' : κ ≤ 1) : roundedPart N κ sheets c₀ ⊆ openRegion N sheets c₀ := by
  intro y hy v o ho
  have hbox : ∀ o, y ∈ octantBox N v o → latticeCoords N y ∈ closedCube (octantCube v o) := by
    intro o ho q
    have := ho q
    rw [normalCoord_octantCube, pointCoord_latticeCoords]
    by_cases hs : o.side q = true <;> simp only [hs] at this ⊢ <;> simp at this ⊢ <;>
      constructor <;> linarith [this.1, this.2]
  have hF : 7 / 8 < sectorValue N κ sheets (vertexNear N y) (octantOf N y) y :=
    lt_of_lt_of_le (by norm_num) hy.2
  have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
  obtain ⟨a, e, hs⟩ := exists_sameSector_of_mem_closedCube hκ hκ' hv hF (hbox o ho)
  refine ⟨e ▸ hy.1.trans hs.sameRegion, fun o' ho' => ?_⟩
  obtain ⟨a', e', hs'⟩ := exists_sameSector_of_mem_closedCube hκ hκ' hv hF (hbox o' ho')
  exact sameSector_of_octantCube_eq (hac _) (hs.symm.trans hs') e e'

/-- At a vertex with no sheet the share is one. -/
theorem sectorValue_eq_one (h : ∀ o p, ¬IsExposed sheets v o p) (o : Octant) (y : Space) :
    sectorValue N κ sheets v o y = 1 := by
  have h1 : ∀ (a : Octant) (p : Plane), SameSector sheets v a (a.flip p) := fun a p =>
    SameSector.flip (h a p)
  have hall : sector sheets v o = Finset.univ := by
    refine Finset.eq_univ_iff_forall.2 fun o' => mem_sector.2 ?_
    obtain ⟨a, b, c⟩ := o
    obtain ⟨a', b', c'⟩ := o'
    have s₁ : SameSector sheets v (a, b, c) (a', b, c) := by
      cases a <;> cases a' <;> first | exact .refl | exact h1 _ .yz
    have s₂ : SameSector sheets v (a', b, c) (a', b', c) := by
      cases b <;> cases b' <;> first | exact .refl | exact h1 _ .xz
    have s₃ : SameSector sheets v (a', b', c) (a', b', c') := by
      cases c <;> cases c' <;> first | exact .refl | exact h1 _ .xy
    exact (s₁.trans s₂).trans s₃
  rw [sectorValue, sectorFun, hall, sum_octantWeight]

/-- Finitely many squares leave shares below one only in a bounded part of space. -/
theorem exists_radius_of_sectorValue_lt_one (hN : 0 < N) (hfin : sheets.Finite) :
    ∃ r : ℝ, ∀ y, sectorValue N κ sheets (vertexNear N y) (octantOf N y) y < 1 → ‖y‖ ≤ r := by
  let V : Set Vertex := ⋃ (o : Octant) (p : Plane) (_ : p ∈ planes),
    (fun v => octantFace v o p) ⁻¹' sheets
  have hVfin : V.Finite := finite_iUnion fun o => planes.finite_toSet.biUnion fun p _ =>
    hfin.preimage fun a _ b _ e => by
      obtain ⟨_, _, _⟩ := o
      cases p <;> simp [octantFace, Square.ext_iff, Vertex.ext_iff] at e ⊢ <;> omega
  let back : ℝ × ℝ × ℝ → Space := fun p => !₂[p.2.1 / N, p.1 / N, p.2.2 / N]
  let box : Vertex → Set (ℝ × ℝ × ℝ) := fun v => closedBall ((v.x : ℝ), (v.y : ℝ), (v.z : ℝ)) 1
  have hK : IsCompact (back '' ⋃ v ∈ V, box v) :=
    (hVfin.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).image <| by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  refine ⟨r, fun y hy => hr y ⟨latticeCoords N y, ?_, ?_⟩⟩
  · have hV : vertexNear N y ∈ V := by
      by_contra hV
      refine hy.ne (sectorValue_eq_one (fun o p he => hV ?_) _ _)
      exact mem_iUnion₂.2 ⟨o, p, mem_iUnion.2 ⟨mem_planes p, he⟩⟩
    refine mem_biUnion hV ?_
    have h := abs_sub_nearestVertex (latticeCoords N y)
    simp only [box, mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, vertexNear]
    refine ⟨(h .yz).trans ?_, (h .xz).trans ?_, (h .xy).trans ?_⟩ <;> norm_num
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    ext i
    fin_cases i <;> simp [back, latticeCoords, hN']

/-- Outside a ball all points or none are in the rounded part. -/
theorem exists_radius_mem_roundedPart (hN : 0 < N) (hac : ∀ w, IsAcuteAt sheets w)
    (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hfin : sheets.Finite) : ∃ r : ℝ,
      (∀ y : Space, r < ‖y‖ → y ∈ roundedPart N κ sheets c₀) ∨
        ∀ y : Space, r < ‖y‖ → y ∉ roundedPart N κ sheets c₀ := by
  obtain ⟨r₀, hr₀⟩ := exists_radius_of_sectorValue_lt_one hN hfin
  set r := max r₀ 0
  refine ⟨r, ?_⟩
  have hrank : 1 < Module.rank ℝ Space := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hS : IsPreconnected {y : Space | r < ‖y‖} := by
    have h := ((isConnected_sphere hrank (0 : Space) zero_le_one).prod
      (isConnected_Ioi (a := r))).isPreconnected.image (fun q : Space × ℝ => q.2 • q.1)
      (continuous_snd.smul continuous_fst).continuousOn
    convert h using 1
    ext y
    constructor
    · intro hy
      have h0 : (0 : ℝ) < ‖y‖ := lt_of_le_of_lt (le_max_right _ _) hy
      refine ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨?_, hy⟩, ?_⟩
      · simp [norm_smul, h0.ne']
      · simp [smul_smul, h0.ne']
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have h0 : (0 : ℝ) < t := lt_of_le_of_lt (le_max_right _ _) ht
      simp only [mem_sphere_zero_iff_norm] at hu
      simpa [norm_smul, hu, abs_of_pos h0] using ht
  have hcl := isClosed_roundedPart (N := N) (c₀ := c₀) hac hκ hκ'
  refine (isPreconnected_iff_subset_of_disjoint.1 hS (interior (roundedPart N κ sheets c₀))
    (roundedPart N κ sheets c₀)ᶜ isOpen_interior hcl.isOpen_compl (fun y hy => ?_) ?_).imp
    (fun h y hy => interior_subset (h hy)) fun h y hy => h hy
  · by_cases hm : y ∈ roundedPart N κ sheets c₀
    · refine .inl (by_contra fun hi => ?_)
      have hf : y ∈ frontier (roundedPart N κ sheets c₀) := by
        rw [hcl.frontier_eq]
        exact ⟨hm, hi⟩
      have := hr₀ y (by rw [((mem_frontier_roundedPart_iff hN hac hκ hκ').1 hf).2]; norm_num)
      exact absurd (lt_of_le_of_lt (le_max_left _ _) (show r < ‖y‖ from hy)) this.not_gt
    · exact .inr hm
  · exact eq_empty_of_forall_notMem fun y hy => hy.2.2 (interior_subset hy.2.1)

/-- A point of space is in the rounding in the sphere just when it is in the rounded part. -/
theorem toSphereThree_mem_roundedSide_iff (hac : ∀ w, IsAcuteAt sheets w)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    Canon.toSphereThree y ∈ roundedSide N κ sheets c₀ ↔ y ∈ roundedPart N κ sheets c₀ := by
  rw [roundedSide, ← mem_preimage,
    ← Canon.isOpenEmbedding_toSphereThree.isEmbedding.closure_eq_preimage_closure_image,
    (isClosed_roundedPart hac hκ hκ').closure_eq]

/-- A point of space is on the edge of the rounding just when it is on the frontier of the
rounded part. -/
theorem toSphereThree_mem_frontier_roundedSide_iff (hac : ∀ w, IsAcuteAt sheets w)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    Canon.toSphereThree y ∈ frontier (roundedSide N κ sheets c₀) ↔
      y ∈ frontier (roundedPart N κ sheets c₀) := by
  rw [← mem_preimage,
    Canon.isOpenEmbedding_toSphereThree.isOpenMap.preimage_frontier_eq_frontier_preimage
    Canon.isOpenEmbedding_toSphereThree.continuous]
  rw [show Canon.toSphereThree ⁻¹' roundedSide N κ sheets c₀ = roundedPart N κ sheets c₀ from
    Set.ext fun z => toSphereThree_mem_roundedSide_iff hac hκ hκ']

/-- **The point at infinity is on the edge of no rounding.** -/
theorem northPole_notMem_frontier_roundedSide (hN : 0 < N) (hac : ∀ w, IsAcuteAt sheets w)
    (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hfin : sheets.Finite) :
    SphereThree.northPole ∉ frontier (roundedSide N κ sheets c₀) := by
  obtain ⟨r, hr⟩ := exists_radius_mem_roundedPart (c₀ := c₀) hN hac hκ hκ' hfin
  have hW : (Canon.toSphereThree '' closedBall (0 : Space) r)ᶜ ∈ 𝓝 SphereThree.northPole :=
    ((isCompact_closedBall (0 : Space) r).image Canon.continuous_toSphereThree).isClosed
      |>.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => Canon.toSphereThree_ne_northPole z hz
  intro hf
  rcases hr with hr | hr
  · refine hf.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [hW] with z hz
    have hd : ∀ z, z ≠ SphereThree.northPole → z ∉ Canon.toSphereThree '' closedBall (0 : Space) r →
        z ∈ Canon.toSphereThree '' roundedPart N κ sheets c₀ := fun z hne hz => by
      obtain ⟨x, rfl⟩ : z ∈ range Canon.toSphereThree := by
        rw [Canon.range_toSphereThree]
        exact hne
      exact ⟨x, hr x (lt_of_not_ge fun h => hz ⟨x, by simpa using h, rfl⟩), rfl⟩
    by_cases hne : z = SphereThree.northPole
    · subst hne
      exact isClosed_closure.closure_subset hf.1
    · exact subset_closure (hd z hne hz)
  · have hmem : SphereThree.northPole ∈ roundedSide N κ sheets c₀ :=
      isClosed_closure.closure_subset hf.1
    obtain ⟨z, hz, x, hx, rfl⟩ := mem_closure_iff_nhds.1 hmem _ hW
    exact hr x (lt_of_not_ge fun h => hz ⟨x, by simpa using h, rfl⟩) hx

end FloerLinks.Lattice
