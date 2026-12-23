/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceThick
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlacedPoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.Refilled
import Canon.Lemmas.Tangle.ProductWords

/-!
# The word of the tangle over a face

The part above the bottom of a web in standard position is, over a face, a tangle all of whose ends
are on the bottom line of its box.  The directions of the web at the sides of the face and its
vertices are the word of these ends.

## Main definitions

* `FurtherTheorems.SLnInjective.rowPlaces`: the places and signs of the ends of the tangle.

## Main results

* `FurtherTheorems.SLnInjective.IsPlugged.botWord_eq_row`: the word of the tangle.
* `FurtherTheorems.SLnInjective.IsPlugged.botWord_eq`: for vertices at the standard places.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The ends of `N` parallel strands at the place `a` on the bottom line of the box over a face,
from left to right: the `j`-th strand is directed upwards if `g j` is true. -/
def endPlaces (N : ℕ) (a : ℝ) (g : Fin N → Bool) : List (ℝ × Bool) :=
  (List.ofFn fun j : Fin N => (3 - (a + strandPos N j / 4), !g j)).reverse

/-- The places and signs of the ends of the tangle over a face, from left to right on the bottom
line of its box: the strands with the directions `w` at the sides, and the edges of the vertices at
the places of the entries of `P`. -/
def rowPlaces (n : ℕ) (w : Fin 3 → List Bool) (P : List (ℝ × Bool)) : List (ℝ × Bool) :=
  (List.ofFn fun k : Fin 3 => endPlaces (w k).length (portPlace k) (w k).get).flatten ++
    (P.map fun a => endPlaces n a.1 fun _ => !a.2).flatten

variable {n : ℕ} {w : Fin 3 → List Bool} {P : List (ℝ × Bool)}

/-- The ends of parallel strands. -/
theorem mem_endPlaces {N : ℕ} {a : ℝ} {g : Fin N → Bool} {p : ℝ × Bool} :
    p ∈ endPlaces N a g ↔ ∃ j, (3 - (a + strandPos N j / 4), !g j) = p := by
  rw [endPlaces, List.mem_reverse, List.mem_ofFn]

/-- The ends of the tangle over a face. -/
theorem mem_rowPlaces {p : ℝ × Bool} : p ∈ rowPlaces n w P ↔
    (∃ k j, (3 - strandPlace k (w k).length j, !(w k).get j) = p) ∨
      ∃ a ∈ P, ∃ j : Fin n, (3 - (a.1 + strandPos n j / 4), a.2) = p := by
  simp only [rowPlaces, List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_map,
    exists_exists_eq_and, exists_exists_and_eq_and, mem_endPlaces, Bool.not_not]
  rfl

/-- The word of the ends. -/
theorem map_snd_rowPlaces :
    (rowPlaces n w P).map Prod.snd = portWord w ++ fans n (P.map Prod.snd) := by
  have h : ∀ {N : ℕ} {a : ℝ} {g : Fin N → Bool},
      (endPlaces N a g).map Prod.snd = ((List.ofFn g).reverse).map not := fun {N a g} => by
    rw [endPlaces, List.map_reverse, List.map_ofFn, List.map_reverse, List.map_ofFn]
    rfl
  rw [rowPlaces, List.map_append, List.map_flatten, List.map_flatten, List.map_ofFn, List.map_map,
    fans, List.flatMap, List.map_map]
  congr 1
  · simp [List.ofFn_succ, Function.comp_def, h, portWord]
  · congr 1
    refine List.map_congr_left fun a _ => ?_
    simp [h]

/-- The place of a strand increases with its number. -/
theorem strictMono_strandPos (N : ℕ) : StrictMono (strandPos N) := fun i j h => by
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have h' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  exact div_lt_div_of_pos_right (by linarith) hN

/-- The ends of parallel strands are listed from left to right. -/
theorem pairwise_endPlaces {N : ℕ} {a : ℝ} {g : Fin N → Bool} :
    (endPlaces N a g).Pairwise fun p q => p.1 < q.1 := by
  rw [endPlaces, List.pairwise_reverse, List.pairwise_ofFn]
  intro j k hjk
  have := strictMono_strandPos _ hjk
  show 3 - _ < 3 - _
  linarith

/-- The ends of parallel strands are to the left of those at smaller places. -/
theorem lt_of_mem_endPlaces {N M : ℕ} {a b : ℝ} (hab : b + 1 ≤ a) {g : Fin N → Bool}
    {g' : Fin M → Bool} {p q : ℝ × Bool} (hp : p ∈ endPlaces N a g) (hq : q ∈ endPlaces M b g') :
    p.1 < q.1 := by
  obtain ⟨k, rfl⟩ := mem_endPlaces.1 hp
  obtain ⟨l, rfl⟩ := mem_endPlaces.1 hq
  have h1 := abs_lt.1 (abs_strandPos_lt k)
  have h2 := abs_lt.1 (abs_strandPos_lt l)
  show 3 - _ < 3 - _
  linarith

/-- The ends are listed from left to right. -/
theorem pairwise_rowPlaces (hP : IsVertexRow P) :
    (rowPlaces n w P).Pairwise fun p q => p.1 < q.1 := by
  rw [rowPlaces, List.pairwise_append, List.pairwise_flatten, List.pairwise_flatten,
    List.pairwise_ofFn, List.pairwise_map]
  refine ⟨⟨fun l hl => ?_, fun i j hij p hp q hq => lt_of_mem_endPlaces ?_ hp hq⟩,
    ⟨fun l hl => ?_, hP.pairwise.imp fun h p hp q hq => lt_of_mem_endPlaces h hp hq⟩,
    fun p hp q hq => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    exact pairwise_endPlaces
  · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    simp only [portPlace]
    linarith
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    exact pairwise_endPlaces
  · simp only [List.mem_flatten, List.mem_ofFn, List.mem_map, exists_exists_eq_and,
      exists_exists_and_eq_and] at hp hq
    obtain ⟨k, hp⟩ := hp
    obtain ⟨a, ha, hq⟩ := hq
    refine lt_of_mem_endPlaces ?_ hp hq
    have h3 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    have h4 := hP.le a ha
    simp only [portPlace]
    linarith

/-- **The picture above the bottom** of a face: vertical strands at the places of the ends. -/
theorem mem_rowPicture_iff {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hx : 1 / 8 ≤ x.1 0) : x ∈ rowPicture n w P ↔ ∃ p ∈ rowPlaces n w P,
      x ∈ upRay !₂[x.1 0, 3 - p.1, 0] (dirSign (!p.2) • !₂[1, 0, 0]) := by
  have key : ∀ (a : ℝ × Bool) (j : Fin n) (t : ℝ), 1 / 8 ≤ t →
      upRay !₂[t, fanGraph n a.1 j t, 0]
        (dirSign (!a.2) • !₂[1, deriv (fanGraph n a.1 j) t, 0]) =
      upRay !₂[t, a.1 + strandPos n j / 4, 0] (dirSign (!a.2) • !₂[1, 0, 0]) :=
    fun a j t ht => by rw [fanGraph_of_le ht, deriv_fanGraph_of_le ht]
  constructor
  · rintro (h | h)
    · obtain ⟨k, h⟩ := mem_iUnion.1 h
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      rw [oriented_upLine] at h
      obtain ⟨t, ht⟩ := mem_iUnion.1 h
      refine ⟨_, mem_rowPlaces.2 (.inl ⟨k, j, rfl⟩), ?_⟩
      have h0 : x.1 0 = t := by rw [fst_of_mem_upRay ht]; simp
      rwa [h0, sub_sub_cancel, Bool.not_not]
    · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 h
      rw [oriented_upFan] at h
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨t, ht⟩ := mem_iUnion.1 h
      refine ⟨_, mem_rowPlaces.2 (.inr ⟨a, ha, j, rfl⟩), ?_⟩
      have h0 : x.1 0 = t := by rw [fst_of_mem_upRay ht]; simp
      rwa [h0, sub_sub_cancel, ← key a j t (h0 ▸ hx)]
  · rintro ⟨p, hp, h⟩
    rcases mem_rowPlaces.1 hp with ⟨k, j, rfl⟩ | ⟨a, ha, j, rfl⟩
    · refine .inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨j, ?_⟩⟩)
      rw [oriented_upLine]
      rw [sub_sub_cancel, Bool.not_not] at h
      exact mem_iUnion.2 ⟨_, h⟩
    · refine .inr (mem_iUnion₂.2 ⟨a, ha, ?_⟩)
      rw [oriented_upFan]
      rw [sub_sub_cancel, ← key a j _ hx] at h
      exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨x.1 0, show 1 / 16 ≤ x.1 0 by linarith⟩, h⟩⟩

/-- The standard places are a row of places of vertices. -/
theorem isVertexRow_standardRow (v : List Bool) : IsVertexRow (standardRow v) := by
  refine ⟨List.pairwise_ofFn.2 fun i j hij => ?_, fun a ha => ?_⟩
  · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    simp only [vertexPlace]
    linarith
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    simp only [vertexPlace]
    linarith

/-- The signs of the vertices at the standard places. -/
theorem map_snd_standardRow (v : List Bool) : (standardRow v).map Prod.snd = v := by
  rw [standardRow, List.map_ofFn]
  exact List.ofFn_get v

/-- The picture with the vertices at the standard places. -/
theorem rowPicture_standardRow (n : ℕ) (w : Fin 3 → List Bool) (v : List Bool) :
    rowPicture n w (standardRow v) = bottomPicture n w (v.map not) := by
  refine congrArg _ (Set.ext fun x => ?_)
  simp only [mem_iUnion, standardRow, List.mem_ofFn, exists_prop]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨⟨i, by simp⟩, by simpa using h⟩
  · rintro ⟨i, h⟩
    exact ⟨_, ⟨⟨i, by simpa using i.2⟩, rfl⟩, by simpa using h⟩

/-- The vertices at the standard places. -/
theorem rowVertices_standardRow (v : List Bool) :
    rowVertices (standardRow v) = bottomVertices (v.map not) := by
  refine Set.ext fun p => ?_
  simp only [rowVertices, standardRow, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, by simp, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, ⟨⟨i, by simpa using hi⟩, rfl⟩, h⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}

/-- The coordinates of the box over a face, read in the thickened coordinates of the face. -/
theorem IsFaceCharts.exists_tangentPairMap_eq (hk : IsFaceCharts o lam κ) (f : F) (ε : Fin 3 → ℝ)
    (z : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ∃ y : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      y.1 = !₂[boxDistance (z.1 0), z.1 1 + 3, z.1 2] ∧
      (∃ c : ℝ, 0 < c ∧ (show EuclideanSpace ℝ (Fin 3) from y.2.1) 0 =
        c * (show EuclideanSpace ℝ (Fin 3) from z.2.1) 0) ∧
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (boxChart (κ f) ε) z =
        tangentPairMap (thickChart (κ f) ε) y := by
  let σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[boxDistance (q 0), q 1 + 3, q 2]
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hσ : ContDiff ℝ ∞ σ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [contDiff_boxDistance.comp (hp 0), (hp 1).add contDiff_const, hp 2]
  refine ⟨tangentPairMap σ z, rfl, ⟨deriv boxDistance (z.1 0), deriv_boxDistance_pos _, ?_⟩, ?_⟩
  · have h1 : HasFDerivAt (fun q => σ q 0)
        ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ σ z.1)) z.1 :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp z.1
        (hσ.differentiable (by simp) z.1).hasFDerivAt
    have h2 := (contDiff_boxDistance.differentiable (by simp) (z.1 0)).hasDerivAt.comp_hasFDerivAt
      z.1 (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      L z.2.1 0) (mfderiv_eq_fderiv (f := σ))).trans
        (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L z.2.1) (h1.unique h2))
  · exact tangentPairMap_comp_apply (φ := σ) ((contMDiffAt_thickChart (hk.contMDiffAt f
      !₂[σ z.1 0, σ z.1 1] (boxDistance_pos (z.1 0)))).mdifferentiableAt (by simp))
      (hσ.contMDiff.mdifferentiableAt (by simp))

/-- The thickened coordinates of a face are injective on pairs of tangent vectors. -/
theorem IsFaceCharts.eq_of_tangentPairMap_eq (hk : IsFaceCharts o lam κ) {f : F} {ε : Fin 3 → ℝ}
    {y y' : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hy : 0 < y.1 0) (hy' : 0 < y'.1 0)
    (h : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) ε) y =
      tangentPairMap (thickChart (κ f) ε) y') : y = y' := by
  obtain ⟨p, u, v⟩ := y
  obtain ⟨q, u', v'⟩ := y'
  obtain rfl : p = q := hk.injOn_thickChart f ε hy hy' (congrArg Sigma.fst h)
  exact tangentPairMap_injective (injective_mfderiv_of_preservesAt (preservesAt_thickChart
    (hk.contMDiffAt f !₂[p 0, p 1] hy) (hk.preservesAt f !₂[p 0, p 1] hy))) h

/-- The direction of a vertical strand. -/
theorem dirSign_mul_pos_of_mem_upRay {p : EuclideanSpace ℝ (Fin 3)} {b : Bool}
    {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : x ∈ upRay p (dirSign b • !₂[1, 0, 0])) :
    0 < dirSign b * (show EuclideanSpace ℝ (Fin 3) from x.2.1) 0 := by
  obtain ⟨r, -, -, hr, -, rfl⟩ := h
  show 0 < dirSign b * (r * (dirSign b * 1))
  cases b <;> simpa [dirSign] using hr

/-- **The word of the tangle over a face** of a web with vertices at the places of the entries of
`P`. -/
theorem IsPlugged.botWord_eq_row (hk : IsFaceCharts o lam κ) (hP : IsVertexRow P) {f : F}
    {ε : Fin 3 → ℝ} {W : FramedWeb (𝓡∂ 2) S n}
    (hW : W.HasPicture (thickChart (κ f) ε) {p | p 0 ∈ Ioo (0 : ℝ) (3 / 16)}
      (rowPicture n w P) (rowVertices P) fun _ => ∅)
    {a c : ℕ} {T : FramedTangleB a c} (hT : IsPlugged (boxChart (κ f) ε) T W)
    (hbox : ∀ q, 0 ≤ q 0 → boxChart (κ f) ε q ∈ W.carrier → q ∈ tangleBox T.width T.height) :
    T.toTangleB.botWord = portWord w ++ fans n (P.map Prod.snd) := by
  have h8 : boxDistance 0 = 1 / 8 := by rw [boxDistance_of_nonneg le_rfl, zero_add]
  -- the directions of the ends
  have h1 : ∀ z ∈ tanglePicture T, z.1 ∈ tangleBox T.width T.height → z.1 0 = 0 →
      ∃ p ∈ rowPlaces n w P, z.1 1 = -p.1 ∧
        0 < dirSign (!p.2) * (show EuclideanSpace ℝ (Fin 3) from z.2.1) 0 := by
    intro z hz hzb hz0
    obtain ⟨y, hy, ⟨c, hc, hyc⟩, he⟩ := hk.exists_tangentPairMap_eq f ε z
    have hfr := (hT.1.superset ⟨z, ⟨hz, hzb⟩, rfl⟩).1
    have hy0 : y.1 0 = 1 / 8 := by
      rw [hy, hz0, h8]
      rfl
    have hy1 : y.1 0 ∈ Ioo (0 : ℝ) (3 / 16) := by
      rw [hy0]
      norm_num
    rw [he] at hfr
    obtain ⟨y', hy', he'⟩ := hW.1.subset ⟨hfr, y.1, hy1, rfl⟩
    obtain rfl := hk.eq_of_tangentPairMap_eq hy'.2.1 hy1.1 he'
    obtain ⟨p, hp, hyp⟩ := (mem_rowPicture_iff hy0.ge).1 hy'.1
    refine ⟨p, hp, ?_, ?_⟩
    · have h3 : y'.1 1 = 3 - p.1 := by
        rw [fst_of_mem_upRay hyp]
        rfl
      have h4 : y'.1 1 = z.1 1 + 3 := by
        rw [hy]
        rfl
      linarith
    · have h3 := dirSign_mul_pos_of_mem_upRay hyp
      rw [hyc, mul_left_comm] at h3
      exact (mul_pos_iff_of_pos_left hc).1 h3
  have h2 : ∀ p ∈ rowPlaces n w P, ∃ z ∈ tanglePicture T, z.1 = !₂[0, -p.1, 0] ∧
      0 < dirSign (!p.2) * (show EuclideanSpace ℝ (Fin 3) from z.2.1) 0 := by
    intro p hp
    let y : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
      ⟨!₂[1 / 8, 3 - p.1, 0], dirSign (!p.2) • !₂[1, 0, 0], upVector⟩
    have hyp : y ∈ upRay !₂[1 / 8, 3 - p.1, 0] (dirSign (!p.2) • !₂[1, 0, 0]) :=
      ⟨1, 1, 0, one_pos, one_pos, tangentPair_ext rfl (one_smul ℝ _).symm
        (by rw [one_smul, zero_smul, add_zero])⟩
    have hyB : y ∈ rowPicture n w P := (mem_rowPicture_iff (x := y) le_rfl).2 ⟨p, hp, hyp⟩
    have hy1 : y.1 0 ∈ Ioo (0 : ℝ) (3 / 16) := by
      show (1 / 8 : ℝ) ∈ _
      norm_num
    have hfr := (hW.1.superset ⟨y, ⟨hyB, hy1⟩, rfl⟩).1
    have hB : boxChart (κ f) ε !₂[0, -p.1, 0] = thickChart (κ f) ε y.1 := by
      rw [boxChart_of_nonneg _ _ le_rfl]
      congr 1
      ext i
      fin_cases i <;> simp [y]
      ring
    have hq := hbox !₂[0, -p.1, 0] le_rfl (hB ▸ ⟨_, hfr, rfl⟩)
    obtain ⟨z, hz, he⟩ := hT.1.subset ⟨hfr, _, hq, hB⟩
    refine ⟨z, hz.1, hk.injective_boxChart f ε ((congrArg Sigma.fst he).trans hB.symm), ?_⟩
    obtain ⟨y', hy', ⟨c, hc, hyc⟩, he'⟩ := hk.exists_tangentPairMap_eq f ε z
    have h3 := dirSign_mul_pos_of_mem_upRay hyp
    rw [← hk.eq_of_tangentPairMap_eq (by rw [hy']; exact boxDistance_pos _) hy1.1
      (he'.symm.trans he), hyc, mul_left_comm] at h3
    exact (mul_pos_iff_of_pos_left hc).1 h3
  have hd := T.deriv_arc_snd_snd_of_bot
  rw [← map_snd_rowPlaces]
  refine T.faceWord_eq_map_snd false (pairwise_rowPlaces hP) fun x s => ⟨fun hp => ?_, ?_⟩
  · obtain ⟨_, ⟨p, u, _, hu, _, _, _, _, rfl⟩, hz, hs⟩ := h2 _ hp
    have hp' : p = (x, 0, 0) := boxCoord.injective (hz.trans (by simp [boxCoord_apply]))
    subst hp'
    obtain ⟨i, t, ht, hi, r, hr, rfl⟩ := (T.mem_orientedCarrier_face_iff (.inl rfl)).1 hu
    have hs' : 0 < dirSign (!s) * (r * (deriv (T.arc i) t).2.2) := hs
    refine ⟨i, ?_⟩
    rcases ht with rfl | rfl <;> cases s
    · simpa using hi
    · have h3 := mul_nonneg hr.le ((hd i).1 (by rw [hi]))
      simp only [Bool.not_true, dirSign, cond_false] at hs'
      linarith
    · have h3 := mul_nonpos_of_nonneg_of_nonpos hr.le ((hd i).2 (by rw [hi]))
      simp only [Bool.not_false, dirSign, cond_true] at hs'
      linarith
    · simpa using hi
  · rintro ⟨i, hi⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (if s = false then (0 : ℝ) else 1) = t := ⟨_, rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [← ht]
      split_ifs <;> simp
    rw [ht, if_neg Bool.false_ne_true] at hi
    obtain ⟨p, hp, hp1, hp2⟩ := h1 ⟨boxCoord (T.arc i t), boxCoord ((1 : ℝ) • deriv (T.arc i) t),
      (1 : ℝ) • boxCoord (T.arcFrame i t) + (0 : ℝ) • boxCoord ((1 : ℝ) • deriv (T.arc i) t)⟩
      ⟨_, _, _, T.mem_orientedCarrier_arc i ht' one_pos, .inl ⟨i, t, ht', rfl⟩, 1, 0, one_pos, rfl⟩
      (mem_image_of_mem _ (T.arc_mem_closedBox i ht')) (by rw [hi]; rfl)
    obtain ⟨y, s'⟩ := p
    obtain rfl : x = y := by
      have h3 : -(T.arc i t).1 = -y := hp1
      rw [hi] at h3
      exact neg_inj.1 h3
    replace hp2 : 0 < dirSign (!s') * (1 * (deriv (T.arc i) t).2.2) := hp2
    suffices s' = s from this ▸ hp
    cases s <;> cases s'
    · rfl
    · obtain rfl : 0 = t := ht
      have h3 := (hd i).1 (by rw [hi])
      simp only [Bool.not_true, dirSign, cond_false] at hp2
      linarith
    · obtain rfl : 1 = t := ht
      have h3 := (hd i).2 (by rw [hi])
      simp only [Bool.not_false, dirSign, cond_true] at hp2
      linarith
    · rfl

/-- **The word of the tangle over a face** of a web in standard position. -/
theorem IsPlugged.botWord_eq (hk : IsFaceCharts o lam κ) {f : F} {ε : Fin 3 → ℝ}
    {v : List Bool} {W : FramedWeb (𝓡∂ 2) S n}
    (hW : W.HasPicture (thickChart (κ f) ε) {p | p 0 ∈ Ioo (0 : ℝ) (3 / 16)}
      (bottomPicture n w v) (bottomVertices v) fun _ => ∅)
    {a c : ℕ} {T : FramedTangleB a c} (hT : IsPlugged (boxChart (κ f) ε) T W)
    (hbox : ∀ q, 0 ≤ q 0 → boxChart (κ f) ε q ∈ W.carrier → q ∈ tangleBox T.width T.height) :
    T.toTangleB.botWord = portWord w ++ fans n (v.map not) := by
  have hv : (v.map not).map not = v := by
    rw [List.map_map, show not ∘ not = id from funext Bool.not_not, List.map_id]
  rw [← map_snd_standardRow (v.map not)]
  exact hT.botWord_eq_row hk (isVertexRow_standardRow _)
    (by rwa [rowPicture_standardRow, rowVertices_standardRow, hv]) hbox

end FurtherTheorems.SLnInjective
