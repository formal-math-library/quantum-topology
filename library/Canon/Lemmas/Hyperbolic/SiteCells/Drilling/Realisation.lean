/-
The glued space of a drilling without its vertices at infinity is the drilled orbit space.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Collapse
import Mathlib.Topology.LocalAtTarget

/-!
# The realisation of a drilling

The maps of the pieces agree on glued faces and give a map of the glued space to the one-point
compactification of the orbit space without the images of the axes. Exactly the vertices at
infinity go to infinity, and elsewhere the map is bijective: a point with an outer minimiser lies
in a kept tetrahedron, any other on the ray through exactly one point with both kinds of
minimisers, and pieces through one point are linked.

## Main results

* `Drilling.exists_homeomorph`: the glued space without its vertices at infinity is the orbit
  space without the images of the axes.
* `Drilling.exists_gluing`: the gluing, its marks and the number of its tetrahedra.
-/

noncomputable section

open Filter Set
open SingularSubdivision (Splx)
open scoped Topology Pointwise OnePoint

namespace Hyperbolic.SiteCells.Sites.Action.Drilling

open Tetrahedron

variable {ι G : Type*} [Group G] [MulAction G ι] [DecidableEq ι] {S : Sites ι} {ρ : S.Action G}
  (D : Drilling ρ) {C : S.Centres}

omit [DecidableEq ι] in
/-- A barycentric point with first weight one is the first vertex. -/
theorem eq_single_of_zero_eq_one {x : Splx 3} (h : x 0 = 1) :
    x = ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩ := by
  refine Subtype.ext (funext fun j => ?_)
  rcases eq_or_ne j 0 with rfl | hj
  · change x 0 = (Pi.single 0 1 : Fin 4 → ℝ) 0
    rw [Pi.single_eq_same]
    exact h
  have hs := stdSimplex.sum_eq_one x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4)), h, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => stdSimplex.zero_le x i] at hs
  change x j = (Pi.single 0 1 : Fin 4 → ℝ) j
  rw [Pi.single_eq_of_ne hj]
  exact hs j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

omit [DecidableEq ι] in
/-- A point of the cone of a tetrahedron is a multiple of a barycentric combination. -/
theorem exists_comb_eq_smul {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {y : Space}
    (hr : C.IsRep σ w y) {T : S.Tetrahedron} (hσ : σ ⊆ T.cells) :
    ∃ (s : Splx 3) (c : ℝ), 0 < c ∧ T.comb C s = c • y ∧ ∀ j, s j ≠ 0 → T.vertex j ∈ σ := by
  classical
  set u : Fin 4 → ℝ := fun j => if T.vertex j ∈ σ then w (T.vertex j) else 0
  have hu : ∀ j, 0 ≤ u j := fun j => by
    simp only [u]
    split_ifs with h
    exacts [(hr.pos _ h).le, le_rfl]
  obtain ⟨A, hA⟩ := hr.nonempty
  obtain ⟨l, rfl⟩ := T.mem_cells.1 (hσ hA)
  have hW : 0 < ∑ j, u j :=
    Finset.sum_pos' (fun j _ => hu j) ⟨l, Finset.mem_univ l, by simpa [u, hA] using hr.pos _ hA⟩
  refine ⟨⟨(∑ j, u j)⁻¹ • u, fun j => mul_nonneg (inv_nonneg.2 hW.le) (hu j), ?_⟩,
    (∑ j, u j)⁻¹, inv_pos.2 hW, ?_, fun j hj => by_contra fun hn => hj ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hW.ne']
  · have hy : y = ∑ j, u j • C.centre (T.vertex j) := by
      rw [← hr.sum_eq]
      calc ∑ B ∈ σ, w B • C.centre B
          = ∑ B ∈ T.cells, if B ∈ σ then w B • C.centre B else 0 := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hσ]
        _ = _ := by
            rw [Tetrahedron.cells, Finset.sum_image T.strictMono_vertex.injective.injOn]
            simp [u]
    rw [hy, Flag.comb, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; rfl
  · show (∑ j, u j)⁻¹ * u j = 0
    simp [u, hn]

omit [DecidableEq ι] in
/-- Combinations on one ray have the same weights and the same vertices with positive weight. -/
theorem weight_eq_of_comb_eq (ρ : S.Action G) {T T' : S.Tetrahedron} {x x' : Splx 3}
    (hf : T'.comb C x' ∈ future) {c : ℝ} (hc : 0 < c) (h : T.comb C x = c • T'.comb C x') :
    x = x' ∧ ∀ j, x j ≠ 0 → T.vertex j = T'.vertex j := by
  have hf' : T.comb C x ∈ future := h ▸ smul_mem_future hc hf
  have he : ρ.realise C T x = ρ.realise C T' x' := by
    show ρ.realiseFun C T x = ρ.realiseFun C T' x'
    rw [realiseFun_of_mem hf', realiseFun_of_mem hf]
    refine congrArg ρ.ballSystem.incl (Point.vec_injective ?_)
    rw [← normalise_smul hc hf]
    simp [h]
  exact ⟨Subtype.ext (funext fun j => (weight_eq_of_realise_eq he j).1),
    fun j => (weight_eq_of_realise_eq he j).2⟩

omit [DecidableEq ι] in
/-- A combination in the open cone over a kept tetrahedron is kept. -/
theorem isKept_comb {T : S.Tetrahedron} (hT : D.IsKeptFlag T) {x : Splx 3}
    (hf : T.comb C x ∈ future) : D.IsKept (T.comb C x) := by
  classical
  obtain ⟨a, hao, ha⟩ := hT
  obtain ⟨w, -, hr⟩ := Flag.exists_isRep_comb C T x one_pos hf
  rw [one_smul] at hr
  obtain ⟨A, hA, hle⟩ := Centres.exists_least hr.nonempty hr.chain
  have hmin := hr.minimisers_eq hf hA hle
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA
  exact ⟨a, hao, (S.mem_minimisers hf).1 (hmin.symm ▸
    T.strictMono_vertex.monotone (Fin.zero_le j) (ha ▸ Finset.mem_singleton_self a))⟩

omit [DecidableEq ι] in
/-- A kept point lies off the axes. -/
theorem not_axis_of_isKept {v : Space} (hk : D.IsKept v) : ¬(v ∈ D.region ∧ D.base v = v) :=
  fun h => D.base_ne_of_isKept h.1 hk h.2

/-- **Kept tetrahedra through one point give one glued point.** -/
theorem keptPoint_eq_of_comb_eq {T T' : S.Tetrahedron} (hT : D.IsKeptFlag T)
    (hT' : D.IsKeptFlag T') {x x' : Splx 3} (hf : T'.comb C x' ∈ future) {c : ℝ} (hc : 0 < c)
    (h : T.comb C x = c • T'.comb C x') :
    D.keptPoint C T hT x = D.keptPoint C T' hT' x' := by
  obtain ⟨rfl, hv⟩ := weight_eq_of_comb_eq ρ hf hc h
  obtain ⟨w, -, hr⟩ := Flag.exists_isRep_comb C T x one_pos (h ▸ smul_mem_future hc hf)
  rw [one_smul] at hr
  refine D.keptPoint_eq_of_step C (D.reflTransGen_step C hr (h ▸ smul_mem_future hc hf) hT
    (fun A hA => ?_) hT' (fun A hA => ?_)) (fun j hj => ?_) hT hT'
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA
    exact T.vertex_mem_cells j
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hA
    rw [hv j (Finset.mem_filter.1 hj).2.ne']
    exact T'.vertex_mem_cells j
  · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ j, lt_of_le_of_ne (stdSimplex.zero_le x j) (Ne.symm hj)⟩)

omit [DecidableEq ι] in
/-- A point of a cone with an outer minimiser lies on its base. -/
theorem zero_eq_of_isKept_coneVec {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) {x : Splx 3}
    (hx : x 0 ≠ 1) (hk : D.IsKept (D.coneVec C T x)) : x 0 = 0 := by
  obtain ⟨hzk, hzd, hz⟩ := D.faceVec_spec C hT x hx
  obtain ⟨hv, hvb, -⟩ := D.coneVec_spec C hT x hx
  have hε : 0 < 1 - x 0 := sub_pos.2 (lt_of_le_of_ne (stdSimplex.le_one x 0) hx)
  have he : D.ray (D.coneVec C T x) (1 - x 0)⁻¹ = faceVec C T x := by
    rw [coneVec, D.ray_ray hvb, mul_inv_cancel₀ hε.ne', D.ray_one]
  have hle := D.le_of_isKept_of_isDeep hv hk (inv_nonneg.2 hε.le) (by rw [he]; exact hz)
    (by rw [he]; exact hvb.symm) (by rw [he]; exact hzd)
  rw [inv_le_one₀ hε] at hle
  linarith [stdSimplex.zero_le x 0]

omit [DecidableEq ι] in
/-- On the base of a cone the combination is that of the tetrahedron. -/
theorem coneVec_of_zero {T : S.Tetrahedron} {x : Splx 3} (hx : x 0 = 0) :
    D.coneVec C T x = T.comb C x := by
  have h : Function.update (x : Fin 4 → ℝ) 0 0 = x := Function.update_eq_self_iff.2 hx.symm
  simp [coneVec, faceVec, hx, h]

/-- **Cones through one point give one glued point.** -/
theorem conePoint_eq_of_coneVec_eq {T T' : S.Tetrahedron} (hT : D.IsBoundaryFlag T)
    (hT' : D.IsBoundaryFlag T') {x x' : Splx 3} (hx : x 0 ≠ 1) (hx' : x' 0 ≠ 1) {c : ℝ}
    (hc : 0 < c) (h : D.coneVec C T x = c • D.coneVec C T' x') :
    D.conePoint C T hT x = D.conePoint C T' hT' x' := by
  obtain ⟨hzk, hzd, hz⟩ := D.faceVec_spec C hT x hx
  obtain ⟨hwk, hwd, hw⟩ := D.faceVec_spec C hT' x' hx'
  obtain ⟨hv, hvb, -⟩ := D.coneVec_spec C hT x hx
  obtain ⟨hv', hvb', -⟩ := D.coneVec_spec C hT' x' hx'
  set z := faceVec C T x
  set w := c • faceVec C T' x'
  have hwr : w ∈ D.region := D.smul_mem_region c hc _ hw
  set ε := 1 - x 0 with hεdef
  set ε' := 1 - x' 0 with hε'def
  have hε : 0 < ε := sub_pos.2 (lt_of_le_of_ne (stdSimplex.le_one x 0) hx)
  have hε' : 0 < ε' := sub_pos.2 (lt_of_le_of_ne (stdSimplex.le_one x' 0) hx')
  have hrw : D.ray w ε' = D.ray z ε := by
    show _ = D.coneVec C T x
    rw [h, coneVec, ray, ray, D.base_smul c hc _ hw]
    module
  have hwb : D.base (D.ray w ε') = D.base w := by
    rw [hrw]
    show D.base (D.coneVec C T x) = D.base (c • faceVec C T' x')
    rw [h, D.base_smul c hc _ hv', hvb', D.base_smul c hc _ hw]
  have he : D.ray z (ε * ε'⁻¹) = w := by
    rw [← D.ray_ray (show D.base (D.ray z ε) = D.base z from hvb), ← hrw, D.ray_ray hwb,
      mul_inv_cancel₀ hε'.ne', D.ray_one]
  have h1 := D.eq_one_of_mixed hz hzk hzd (mul_pos hε (inv_pos.2 hε')) (he.symm ▸ hwr)
    (by rw [he, ← hwb, hrw]; exact hvb)
    (he.symm ▸ (D.isKept_smul hc).2 hwk) (he.symm ▸ (D.isDeep_smul hc).2 hwd)
  rw [mul_inv_eq_one₀ hε'.ne'] at h1
  have hzw : z = w := by rw [← he, h1, mul_inv_cancel₀ hε'.ne', D.ray_one]
  have hf := (D.comb_spec_of_isBoundaryFlag C hT (facePoint_zero x hx)).1
  have hcomb : T.comb C (facePoint x hx) = c • T'.comb C (facePoint x' hx') := by
    refine smul_right_injective Space hε.ne' ?_
    show ε • _ = ε • _
    rw [← faceVec_eq C T x hx, smul_comm]
    conv_rhs => rw [h1, ← faceVec_eq C T' x' hx']
    exact hzw
  obtain ⟨hs, hvert⟩ := weight_eq_of_comb_eq ρ
    (D.comb_spec_of_isBoundaryFlag C hT' (facePoint_zero x' hx')).1 hc hcomb
  have hxx : x = x' := Subtype.ext (funext fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · change x 0 = x' 0
      linarith
    have := congrArg (fun s : Splx 3 => s j) hs
    simp only [facePoint_apply _ _ hj, ← hεdef, ← hε'def, h1] at this
    exact mul_left_cancel₀ (inv_ne_zero hε'.ne') this)
  subst hxx
  obtain ⟨u, -, hr⟩ := Flag.exists_isRep_comb C T (facePoint x hx) one_pos hf
  rw [one_smul] at hr
  obtain ⟨-, hk, hd, -⟩ := D.comb_spec_of_isBoundaryFlag C hT (facePoint_zero x hx)
  refine D.conePoint_eq_of_reflTransGen C (D.reflTransGen_boundaryStep C hr hf hk hd hT
    (fun A hA => ?_) hT' (fun A hA => ?_)) (fun j hj0 hj => ?_) hT hT'
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA
    exact T.vertex_mem_cells j
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hA
    rw [hvert j (Finset.mem_filter.1 hj).2.ne']
    exact T'.vertex_mem_cells j
  · refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_⟩)
    rw [facePoint_apply _ _ hj0]
    exact mul_pos (inv_pos.2 hε) (lt_of_le_of_ne (stdSimplex.zero_le x j) (Ne.symm hj))

section Map

variable {X : Type*} [TopologicalSpace X] {p : ρ.Point → X}

variable (p C) in
/-- The map of a piece. -/
def pieceMap (q : D.Piece) (x : Splx 3) : OnePoint ↥(p '' D.axis)ᶜ :=
  Sum.elim (fun q => D.keptMap p C (ρ.orbitRep q.1) x)
    (fun q => D.coneMap p C (ρ.orbitRep q.1) x) q

variable (hC : ρ.IsEquivariant C) (hfib : ∀ u u' : ρ.Point, p u = p u' ↔ ∃ g : G, g • u = u')

omit [TopologicalSpace X] in
include hC hfib in
/-- The map of the piece of a kept tetrahedron is its own. -/
theorem pieceMap_keptPiece {T : S.Tetrahedron} (hT : D.IsKeptFlag T) (x : Splx 3) :
    D.pieceMap C p (D.keptPiece T hT) x = D.keptMap p C T x := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  conv_rhs => rw [← hg, D.keptMap_smulFlag hC hfib]
  rfl

omit [TopologicalSpace X] in
include hC hfib in
/-- The map of the cone over a boundary face is its own. -/
theorem pieceMap_conePiece {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) (x : Splx 3) :
    D.pieceMap C p (D.conePiece T hT) x = D.coneMap p C T x := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  conv_rhs => rw [← hg, D.coneMap_smulFlag hC hfib g (D.isBoundaryFlag_orbitRep hT)]
  rfl

omit [TopologicalSpace X] in
include hC hfib in
/-- Glued points have one image. -/
theorem pieceMap_eq_of_glued {a b : Σ _ : Fin (Nat.card D.Piece), Splx 3}
    (h : (D.gluing C).Glued a b) :
    D.pieceMap C p (D.pieceEquiv.symm a.1) a.2 = D.pieceMap C p (D.pieceEquiv.symm b.1) b.2 := by
  obtain ⟨t, x⟩ := a
  obtain ⟨u, y⟩ := b
  obtain ⟨i, hi, hu, hy⟩ := h
  obtain rfl : y = x := Subtype.ext (funext fun c => hy c)
  subst hu
  obtain ⟨q, rfl⟩ := D.pieceEquiv.surjective t
  simp only [gluing, Prod.map, id_eq, Equiv.symm_apply_apply]
  rcases D.piece_eq q with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
  · by_cases h : i = 0 ∧ D.IsBoundaryFlag T
    · obtain ⟨rfl, hb⟩ := h
      rw [D.pairing_keptPiece_zero C hb, D.pieceMap_keptPiece hC hfib,
        D.pieceMap_conePiece hC hfib, keptMap, coneMap, if_neg (by rw [hi]; norm_num),
        D.coneVec_of_zero hi]
    · rw [D.pairing_keptPiece C hT h, D.pieceMap_keptPiece hC hfib, D.pieceMap_keptPiece hC hfib,
        keptMap, keptMap]
      refine congrArg (D.toTarget p) (Finset.sum_congr rfl fun j _ => ?_)
      rcases eq_or_ne j i with rfl | hj
      · simp [hi]
      · rw [neighbour_vertex C T hj]
  · by_cases h0 : i = 0
    · subst h0
      rw [D.pairing_conePiece_zero C, D.pieceMap_keptPiece hC hfib, D.pieceMap_conePiece hC hfib,
        keptMap, coneMap, if_neg (by rw [hi]; norm_num), D.coneVec_of_zero hi]
    · obtain ⟨-, -, hag⟩ := D.boundaryNeighbour_spec C hT h0
      rw [D.pairing_conePiece C hT h0, D.pieceMap_conePiece hC hfib,
        D.pieceMap_conePiece hC hfib, coneMap, coneMap]
      have hvec : faceVec C (D.boundaryNeighbour C hT h0) y = faceVec C T y := by
        simp only [faceVec, Flag.comb]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases eq_or_ne j 0 with rfl | hj
        · simp
        rcases eq_or_ne j i with rfl | hji
        · simp [hj, hi]
        · rw [hag j hj hji]
      rw [coneVec, coneVec, hvec]

/-- The map of the glued space. -/
def spaceMap : (D.gluing C).space → OnePoint ↥(p '' D.axis)ᶜ :=
  Quot.lift (fun a => D.pieceMap C p (D.pieceEquiv.symm a.1) a.2)
    fun _ _ h => D.pieceMap_eq_of_glued hC hfib h

omit [TopologicalSpace X] in
/-- The map at a point of a kept tetrahedron. -/
theorem spaceMap_keptPoint {T : S.Tetrahedron} (hT : D.IsKeptFlag T) (x : Splx 3) :
    D.spaceMap hC hfib (D.keptPoint C T hT x) = D.keptMap p C T x := by
  show D.pieceMap C p (D.pieceEquiv.symm _) x = _
  rw [Equiv.symm_apply_apply, D.pieceMap_keptPiece hC hfib]

omit [TopologicalSpace X] in
/-- The map at a point of a cone. -/
theorem spaceMap_conePoint {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) (x : Splx 3) :
    D.spaceMap hC hfib (D.conePoint C T hT x) = D.coneMap p C T x := by
  show D.pieceMap C p (D.pieceEquiv.symm _) x = _
  rw [Equiv.symm_apply_apply, D.pieceMap_conePiece hC hfib]

omit [TopologicalSpace X] in
/-- A glued point is that of a kept tetrahedron, or of a cone off its base. -/
theorem exists_point_eq (z : (D.gluing C).space) :
    (∃ (T : S.Tetrahedron) (hT : D.IsKeptFlag T) (x : Splx 3), z = D.keptPoint C T hT x) ∨
      ∃ (T : S.Tetrahedron) (hT : D.IsBoundaryFlag T) (x : Splx 3),
        x 0 ≠ 0 ∧ z = D.conePoint C T hT x := by
  induction z using Quot.ind with
  | _ a =>
  obtain ⟨t, x⟩ := a
  obtain ⟨q, rfl⟩ := D.pieceEquiv.surjective t
  rcases D.piece_eq q with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
  · exact .inl ⟨T, hT, x, rfl⟩
  · by_cases hx : x 0 = 0
    · exact .inl ⟨T, hT.1, x, (D.keptPoint_eq_conePoint C hT hx).symm⟩
    · exact .inr ⟨T, hT, x, hx, rfl⟩

omit [TopologicalSpace X] in
/-- **Exactly the marked vertices go to infinity.** -/
theorem spaceMap_eq_infty_iff (z : (D.gluing C).space) :
    D.spaceMap hC hfib z = ∞ ↔ z ∈ (fun a => (D.gluing C).vertex a.1 a.2) '' D.marked := by
  constructor
  · intro h
    rcases D.exists_point_eq z with ⟨T, hT, x, rfl⟩ | ⟨T, hT, x, -, rfl⟩
    · rw [spaceMap_keptPoint, keptMap] at h
      have hf : T.comb C x ∉ future := fun hf => by
        rw [D.toTarget_of_mem hfib hf (D.not_axis_of_isKept (D.isKept_comb hT hf))] at h
        exact OnePoint.coe_ne_infty _ h
      obtain ⟨h0, a, ha, hq, -⟩ := T.eq_of_comb_notMem_future C x hf
      refine ⟨(D.pieceEquiv (D.keptPiece T hT), 0), (D.mem_marked_keptPiece hT).2
        ⟨rfl, fun b hb => by rw [ha, Finset.mem_singleton] at hb; rwa [hb]⟩, ?_⟩
      have hx : x 0 = 1 := by
        rw [← stdSimplex.sum_eq_one x, Finset.sum_eq_single 0 (fun i _ hi => h0 i hi) (by simp)]
      exact congrArg (fun x => D.keptPoint C T hT x) (eq_single_of_zero_eq_one hx).symm
    · rw [spaceMap_conePoint, coneMap] at h
      by_cases hx : x 0 = 1
      · exact ⟨(D.pieceEquiv (D.conePiece T hT), 0), (D.mem_marked_conePiece hT).2 rfl,
          congrArg (fun x => D.conePoint C T hT x) (eq_single_of_zero_eq_one hx).symm⟩
      obtain ⟨hreg, -, hne⟩ := D.coneVec_spec C hT x hx
      rw [if_neg hx, D.toTarget_of_mem hfib (D.region_subset hreg) fun h => hne h.2] at h
      exact absurd h (OnePoint.coe_ne_infty _)
  · rintro ⟨⟨t, c⟩, hmem, rfl⟩
    obtain ⟨q, rfl⟩ := D.pieceEquiv.surjective t
    show D.pieceMap C p (D.pieceEquiv.symm (D.pieceEquiv q)) _ = ∞
    rw [Equiv.symm_apply_apply]
    rcases D.piece_eq q with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · obtain ⟨rfl, hnull⟩ := (D.mem_marked_keptPiece hT).1 hmem
      obtain ⟨a, ha⟩ := exists_vertex_zero C T
      rw [D.pieceMap_keptPiece hC hfib, keptMap, D.toTarget_of_notMem]
      have he : T.comb C (Pi.single 0 1 : Fin 4 → ℝ) = S.site a := by
        rw [Flag.comb, Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp), ha,
          C.centre_singleton]
        simp
      intro hf
      exact (he ▸ hf : S.site a ∈ future).2.ne'
        (hnull a (ha ▸ Finset.mem_singleton_self a))
    · obtain rfl : c = 0 := (D.mem_marked_conePiece hT).1 hmem
      rw [D.pieceMap_conePiece hC hfib, coneMap]
      exact if_pos (show Pi.single (M := fun _ : Fin 4 => ℝ) 0 1 0 = 1 from Pi.single_eq_same _ _)

omit [TopologicalSpace X] in
/-- **Surjectivity off infinity.** -/
theorem exists_spaceMap_eq (hps : Function.Surjective p) (y : ↥(p '' D.axis)ᶜ) :
    ∃ z, D.spaceMap hC hfib z = some y := by
  classical
  obtain ⟨u, hu⟩ := hps y.1
  have hax : u ∉ D.axis := fun h => y.2 (hu ▸ mem_image_of_mem p h)
  have hnorm : ρ.normalise u.vec u.vec_mem_future = u :=
    Point.vec_injective (by simp [u.quad_vec])
  have hax' : ¬(u.vec ∈ D.region ∧ D.base u.vec = u.vec) := hax
  have hgoal : D.toTarget p u.vec = some y := by
    rw [D.toTarget_of_mem hfib u.vec_mem_future hax']
    exact congrArg some (Subtype.ext (by simp [hnorm, hu]))
  by_cases hk : D.IsKept u.vec
  · obtain ⟨σ, w, hr⟩ := C.exists_isRep u.vec_mem_future
    obtain ⟨A, hA, hle⟩ := Centres.exists_least hr.nonempty hr.chain
    obtain ⟨q, hqo, hq⟩ := hk
    rw [← S.mem_minimisers u.vec_mem_future, hr.minimisers_eq u.vec_mem_future hA hle] at hq
    have hsub : ∀ B ∈ σ, ({q} : Finset ι) ⊆ B := fun B hB =>
      Finset.singleton_subset_iff.2 (hle B hB hq)
    obtain ⟨T, hT⟩ := exists_tetrahedron_range_supset C (σ := insert {q} σ)
      ⟨Finset.insert_nonempty _ _, fun B hB => by
        rcases Finset.mem_insert.1 hB with rfl | hB
        exacts [S.isCell_singleton q, hr.isCell B hB], fun B hB B' hB' => by
        rcases Finset.mem_insert.1 hB with rfl | hB <;>
          rcases Finset.mem_insert.1 hB' with rfl | hB'
        exacts [Or.inl subset_rfl, Or.inl (hsub _ hB'), Or.inr (hsub _ hB), hr.chain B hB B' hB']⟩
    obtain ⟨l, hl⟩ := T.mem_cells.1 (hT (Finset.mem_insert_self _ _))
    obtain rfl : l = 0 := by
      by_contra hne
      simpa [hl] using T.one_lt_card_vertex hne
    obtain ⟨s, c, hc, hs, -⟩ :=
      exists_comb_eq_smul hr ((Finset.subset_insert _ _).trans hT)
    refine ⟨D.keptPoint C T ⟨q, hqo, hl⟩ s, (D.spaceMap_keptPoint hC hfib _ _).trans ?_⟩
    rw [keptMap, hs, D.toTarget_smul hc, hgoal]
  have hd : D.IsDeep u.vec := (D.isKept_or_isDeep u.vec_mem_future).resolve_left hk
  have hreg := hd.mem_region u.vec_mem_future
  obtain ⟨d, hd1, hdreg, hb, hdk, hdd⟩ :=
    D.exists_mixed_ray hreg hk fun h => hax' ⟨hreg, h⟩
  have hzf := D.region_subset hdreg
  obtain ⟨σ, w, hr⟩ := C.exists_isRep hzf
  obtain ⟨A, hA, hle⟩ := Centres.exists_least hr.nonempty hr.chain
  have hm : D.IsMixed A := hr.minimisers_eq hzf hA hle ▸ D.isMixed_minimisers hzf hdk hdd
  obtain ⟨T, hT, hσ⟩ := D.exists_isBoundaryFlag_of_chain C hr.isChainOfCells hA hle hm
  obtain ⟨s, c, hc, hs, hpos⟩ := exists_comb_eq_smul hr hσ
  have hd0 : 0 < d := zero_lt_one.trans hd1
  have hs0 : s 0 = 0 := by_contra fun hne => by
    obtain ⟨a, ha⟩ := exists_vertex_zero C T
    have := (hm.mono (hle _ (hpos 0 hne))).one_lt_card
    rw [ha, Finset.card_singleton] at this
    omega
  let x : Splx 3 := ⟨Function.update (d⁻¹ • (s : Fin 4 → ℝ)) 0 (1 - d⁻¹), fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [inv_le_one_of_one_le₀ hd1.le]
    · simpa [hj] using mul_nonneg (inv_nonneg.2 hd0.le) (stdSimplex.zero_le s j), by
    rw [Fin.sum_univ_succ]
    have h1 := stdSimplex.sum_eq_one s
    rw [Fin.sum_univ_succ, hs0, zero_add] at h1
    simp [Fin.succ_ne_zero, ← Finset.mul_sum, h1]⟩
  have hx0 : x 0 = 1 - d⁻¹ := by
    show Function.update (d⁻¹ • (s : Fin 4 → ℝ)) 0 (1 - d⁻¹) 0 = _
    simp
  refine ⟨D.conePoint C T hT x, ?_⟩
  have hne : x 0 ≠ 1 := by
    rw [hx0]
    linarith [inv_pos.2 hd0]
  have hface : faceVec C T x = (d⁻¹ * c) • D.ray u.vec d := by
    rw [mul_smul, ← hs, faceVec, Flag.comb, Flag.comb, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hs0]
    · rw [smul_smul, Function.update_of_ne hj]
      refine congrArg (· • _) ?_
      show Function.update (d⁻¹ • (s : Fin 4 → ℝ)) 0 (1 - d⁻¹) j = _
      simp [hj]
  have hvec : D.coneVec C T x = (d⁻¹ * c) • u.vec := by
    rw [coneVec, hface, hx0, sub_sub_cancel, ray,
      D.base_smul _ (mul_pos (inv_pos.2 hd0) hc) _ hdreg, hb, ray, ← smul_sub, add_sub_cancel_left,
      smul_comm (d⁻¹ : ℝ) (d⁻¹ * c), smul_smul d⁻¹ d, inv_mul_cancel₀ hd0.ne', one_smul,
      ← smul_add, add_sub_cancel]
  rw [spaceMap_conePoint, coneMap, if_neg hne, hvec,
    D.toTarget_smul (mul_pos (inv_pos.2 hd0) hc), hgoal]

omit [TopologicalSpace X] in
/-- **Injectivity off infinity.** -/
theorem eq_of_spaceMap_eq {z z' : (D.gluing C).space} (hz : D.spaceMap hC hfib z ≠ ∞)
    (h : D.spaceMap hC hfib z = D.spaceMap hC hfib z') : z = z' := by
  have kk : ∀ {T T' : S.Tetrahedron} (hT : D.IsKeptFlag T) (hT' : D.IsKeptFlag T')
      {x x' : Splx 3}, D.keptMap p C T x ≠ ∞ → D.keptMap p C T x = D.keptMap p C T' x' →
      D.keptPoint C T hT x = D.keptPoint C T' hT' x' := by
    intro T T' hT hT' x x' hne he
    have hf : T.comb C x ∈ future := by_contra fun hn => hne (D.toTarget_of_notMem hn)
    obtain ⟨g, c, hc, hf', hg⟩ := D.exists_smul_eq_of_toTarget_eq hfib hf
      (D.not_axis_of_isKept (D.isKept_comb hT hf)) he
    rw [← comb_smulFlag hC] at hg
    exact (congrArg (fun q => (Quot.mk _ ⟨D.pieceEquiv q, x⟩ : (D.gluing C).space))
      (D.keptPiece_congr hT g rfl).symm).trans
      (D.keptPoint_eq_of_comb_eq (D.isKeptFlag_smulFlag.2 hT) hT' hf' hc hg)
  have kc : ∀ {T T' : S.Tetrahedron} (_ : D.IsKeptFlag T) (hT' : D.IsBoundaryFlag T')
      {x x' : Splx 3}, x' 0 ≠ 0 → D.keptMap p C T x ≠ ∞ →
      D.keptMap p C T x ≠ D.coneMap p C T' x' := by
    intro T T' hT hT' x x' hx' hne he
    have hf : T.comb C x ∈ future := by_contra fun hn => hne (D.toTarget_of_notMem hn)
    rw [coneMap] at he
    split_ifs at he with h1
    · exact hne he
    obtain ⟨g, c, hc, -, hg⟩ := D.exists_smul_eq_of_toTarget_eq hfib hf
      (D.not_axis_of_isKept (D.isKept_comb hT hf)) he
    have hk : D.IsKept (D.coneVec C T' x') :=
      (D.isKept_smul hc).1 (hg ▸ D.isKept_rep.2 (D.isKept_comb hT hf))
    exact hx' (D.zero_eq_of_isKept_coneVec hT' h1 hk)
  rcases D.exists_point_eq z with ⟨T, hT, x, rfl⟩ | ⟨T, hT, x, hx, rfl⟩ <;>
    rcases D.exists_point_eq z' with ⟨T', hT', x', rfl⟩ | ⟨T', hT', x', hx', rfl⟩ <;>
    simp only [spaceMap_keptPoint, spaceMap_conePoint] at hz h
  · exact kk hT hT' hz h
  · exact absurd h (kc hT hT' hx' hz)
  · exact absurd h.symm (kc hT' hT hx (h ▸ hz))
  · have hx1 : x 0 ≠ 1 := fun h1 => hz (by rw [coneMap, if_pos h1])
    have hx1' : x' 0 ≠ 1 := fun h1 => hz (by rw [h, coneMap, if_pos h1])
    rw [coneMap, if_neg hx1, coneMap, if_neg hx1'] at h
    obtain ⟨hreg, -, hne⟩ := D.coneVec_spec C hT x hx1
    obtain ⟨g, c, hc, -, hg⟩ :=
      D.exists_smul_eq_of_toTarget_eq hfib (D.region_subset hreg) (fun h => hne h.2) h
    have e : D.coneVec C (ρ.smulFlag g T) x = ρ.rep g (D.coneVec C T x) := by
      have e' : faceVec C (ρ.smulFlag g T) x = ρ.rep g (faceVec C T x) := comb_smulFlag hC g T _
      rw [coneVec, e', D.ray_rep g (D.faceVec_spec C hT x hx1).2.2, coneVec]
    exact (congrArg (fun q => (Quot.mk _ ⟨D.pieceEquiv q, x⟩ : (D.gluing C).space))
      (D.conePiece_congr hT g rfl).symm).trans
      (D.conePoint_eq_of_coneVec_eq (D.isBoundaryFlag_smulFlag.2 hT) hT' hx1 hx1' hc
        (e.trans hg))

variable [T2Space X] [LocallyCompactSpace X] (hpc : Continuous p) (hpo : IsOpenMap p)
  (hps : Function.Surjective p)

include hC hfib hpc hpo hps in
/-- **The realisation**: the glued space without its vertices at infinity is the orbit space
without the images of the axes. -/
theorem exists_homeomorph :
    Nonempty (↥((fun a => (D.gluing C).vertex a.1 a.2) '' D.marked)ᶜ ≃ₜ ↥(p '' D.axis)ᶜ) := by
  have hpre : p ⁻¹' (p '' D.axis) = D.axis := Set.ext fun u => D.mem_image_axis hfib
  have hZ : IsClosed (p '' D.axis) := by
    rw [← (hpo.isQuotientMap hpc hps).isClosed_preimage, hpre]
    exact D.isClosed_axis
  have : LocallyCompactSpace ↥(p '' D.axis)ᶜ := hZ.isOpen_compl.locallyCompactSpace
  set f := D.spaceMap hC hfib
  have hf : Continuous f := continuous_quot_lift _ (continuous_sigma fun t => by
    rcases D.piece_eq (D.pieceEquiv.symm t) with ⟨T, hT, e⟩ | ⟨T, hT, e⟩ <;> simp only [e]
    · simpa only [D.pieceMap_keptPiece hC hfib] using
        D.continuous_keptMap C hpc hpo hps hfib hZ hT
    · simpa only [D.pieceMap_conePiece hC hfib] using D.continuous_coneMap C hpc hfib hZ hT)
  have hcl : IsClosedMap f := hf.isClosedMap
  set s := range (OnePoint.some : ↥(p '' D.axis)ᶜ → OnePoint ↥(p '' D.axis)ᶜ)
  have hs : f ⁻¹' s = ((fun a => (D.gluing C).vertex a.1 a.2) '' D.marked)ᶜ := by
    ext z
    rw [mem_preimage, mem_compl_iff, ← D.spaceMap_eq_infty_iff hC hfib]
    exact OnePoint.ne_infty_iff_exists.symm
  have hbij : Function.Bijective (s.restrictPreimage f) := by
    refine ⟨fun a b hab => Subtype.ext (D.eq_of_spaceMap_eq hC hfib ?_
      (congrArg Subtype.val hab)), fun y => ?_⟩
    · obtain ⟨y, hy⟩ := a.2
      exact fun h => OnePoint.coe_ne_infty y (hy.trans h)
    · obtain ⟨_, y, rfl⟩ := y
      obtain ⟨z, hz⟩ := D.exists_spaceMap_eq hC hfib hps y
      exact ⟨⟨z, y, hz.symm⟩, Subtype.ext hz⟩
  exact ⟨(Homeomorph.setCongr hs.symm).trans
    (((isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨hf.restrictPreimage, IsClosedMap.restrictPreimage hcl s, hbij⟩).homeomorph _).trans
      (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph).symm)⟩

include hC hfib hpc hpo hps in
/-- **The triangulation of a drilling**: at most twice as many tetrahedra as orbits of kept
ones, all glued preserving the numbers of the vertices, realise the orbit space without the
images of the axes. -/
theorem exists_gluing :
    ∃ (n : ℕ) (K : TetrahedralGluing (Fin n)) (marked : Set (Fin n × Fin 4)),
      n ≤ 2 * Nat.card D.KeptOrbit ∧ (∀ f, K.vertexMap f = 1) ∧
      (∀ f c, c ≠ f.2 → ((f.1, c) ∈ marked ↔ ((K.partner f).1, c) ∈ marked)) ∧
      Nonempty (↥((fun a => K.vertex a.1 a.2) '' marked)ᶜ ≃ₜ ↥(p '' D.axis)ᶜ) := by
  refine ⟨_, D.gluing C, D.marked, ?_, fun _ => rfl, fun f c hc => D.marked_partner C f hc,
    D.exists_homeomorph hC hfib hpc hpo hps⟩
  have hle : Nat.card D.BoundaryOrbit ≤ Nat.card D.KeptOrbit :=
    Nat.card_le_card_of_injective (fun q => ⟨q.1, q.2.1⟩)
      fun a b h => Subtype.ext (congrArg (fun q : D.KeptOrbit => q.1) h)
  rw [Nat.card_sum]
  omega

end Map

end Hyperbolic.SiteCells.Sites.Action.Drilling
