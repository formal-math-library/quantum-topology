/-
Polygon codes in natural coordinates.
-/
import Canon.Knot.PolygonCode
import Canon.Lemmas.LinkHomotopy.Decide.GridChain
import Canon.Lemmas.LinkHomotopy.Decide.GridMeet

/-!
# Polygon codes on the grid

Multiplying by a common denominator and translating turns the codes of finitely many polygons
into polygons with natural coordinates.  So link homotopy of polygon codes is witnessed by
certificates, and the failure of disjointness by common points with rational parameters.

## Main results

* `LinkHomotopy.linkHomotopic_components_iff`: link homotopy is certified on the grid.
* `LinkHomotopy.not_disjoint_components_iff`: common points are found on the grid.
-/

open Set AffineMap Real

noncomputable section

namespace LinkHomotopy

open Knot (RationalVertexList)
open Knot.PolygonCode (components point curve)

/-- The absolute value of an integer, by its positive and negative part. -/
def absPart (a : ℤ) : ℕ := a.toNat + (-a).toNat

/-- A common denominator of all coordinates of some codes. -/
def commonDenominator (L : List RationalVertexList) : ℕ :=
  (L.flatten.map fun v => (v.1.2 + 1) * (v.2.1.2 + 1) * (v.2.2.2 + 1)).prod

/-- A shift that makes all scaled coordinates natural. -/
def commonShift (L : List RationalVertexList) : ℕ :=
  (L.flatten.map fun v =>
    commonDenominator L * (absPart v.1.1 + absPart v.2.1.1 + absPart v.2.2.1)).sum

/-- A coordinate in the scale `D` with the shift `S`. -/
def gridCoord (D S : ℕ) (x : ℤ × ℕ) : ℕ :=
  x.1.toNat * (D / (x.2 + 1)) + S - (-x.1).toNat * (D / (x.2 + 1))

/-- A code in the scale `D` with the shift `S`; the empty code becomes the origin. -/
def gridPoly (D S : ℕ) (c : RationalVertexList) : List Vertex :=
  if c.length = 0 then [(S, S, S)]
  else c.map fun v => (gridCoord D S v.1, gridCoord D S v.2.1, gridCoord D S v.2.2)

/-- The grid polygons of `L` in the common scale of `L ++ L'`. -/
def toGrid (A L : List RationalVertexList) : List (List Vertex) :=
  L.map (gridPoly (commonDenominator A) (commonShift A))

/-- The common denominator is positive. -/
theorem commonDenominator_ne_zero (L : List RationalVertexList) : commonDenominator L ≠ 0 :=
  List.prod_ne_zero fun h => by
    obtain ⟨v, -, e⟩ := List.mem_map.1 h
    simp at e

/-- A scaled coordinate. -/
theorem cast_gridCoord {D S : ℕ} {x : ℤ × ℕ} (hD : x.2 + 1 ∣ D) (hS : D * absPart x.1 ≤ S) :
    (gridCoord D S x : ℝ) = (D : ℝ) * ((x.1 : ℝ) / (x.2 + 1)) + S := by
  obtain ⟨q, rfl⟩ := hD
  have hx : (0 : ℝ) < (x.2 : ℝ) + 1 := by positivity
  rw [gridCoord, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  have hle : (-x.1).toNat * q ≤ x.1.toNat * q + S := by
    refine le_add_left (le_trans ?_ hS)
    rw [absPart, mul_comm]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_left _ _)
  have e : (x.1 : ℝ) = (x.1.toNat : ℝ) - ((-x.1).toNat : ℝ) := by
    exact_mod_cast (Int.toNat_sub_toNat_neg x.1).symm
  rw [Nat.cast_sub hle, e]
  push_cast
  field_simp
  ring

/-- The empty code is the origin. -/
theorem curve_nil (θ : ℝ) : curve [] θ = 0 := by
  simp [curve, Knot.PolygonCode.vertex, point]

/-- A code in natural coordinates is the code in the new scale and origin. -/
theorem gridCurve_gridPoly {D S : ℕ} {c : RationalVertexList}
    (hD : ∀ v ∈ c, v.1.2 + 1 ∣ D ∧ v.2.1.2 + 1 ∣ D ∧ v.2.2.2 + 1 ∣ D)
    (hS : ∀ v ∈ c, D * absPart v.1.1 ≤ S ∧ D * absPart v.2.1.1 ≤ S ∧ D * absPart v.2.2.1 ≤ S)
    (θ : ℝ) : gridCurve (gridPoly D S c) θ = fitPoint 1 D S (curve c θ) := by
  by_cases hc : c.length = 0
  · have hc' := List.length_eq_zero_iff.1 hc
    subst hc'
    simp [gridPoly, curve_nil, gridCurve, closedPoly, fitPoint, vec, Nat.mod_one]
  set f : (ℝ × ℝ × ℝ) →ᵃ[ℝ] ℝ × ℝ × ℝ := ((D : ℝ) • LinearMap.id : _ →ₗ[ℝ] ℝ × ℝ × ℝ).toAffineMap +
    AffineMap.const ℝ _ ((S : ℝ), (S : ℝ), (S : ℝ))
  have hf : ∀ x, f x = fitPoint 1 D S x := fun x => by simp [f, fitPoint]
  have e : curve c θ = closedPoly c.length (fun k => point (c.getD k ((0, 0), (0, 0), 0, 0))) θ :=
    rfl
  rw [e, ← hf, ← closedPoly_map, gridCurve, gridPoly, if_neg hc, List.length_map]
  refine closedPoly_congr _ hc (fun k hk => ?_) θ
  obtain ⟨d1, d2, d3⟩ := hD _ (List.getElem_mem hk)
  obtain ⟨s1, s2, s3⟩ := hS _ (List.getElem_mem hk)
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk, List.getElem_map,
    hf, vec, cast_gridCoord d1 s1, cast_gridCoord d2 s2, cast_gridCoord d3 s3]
  simp [fitPoint, point]

/-- The grid polygons are never empty. -/
theorem length_gridPoly_ne_zero (D S : ℕ) (c : RationalVertexList) : (gridPoly D S c).length ≠ 0 := by
  unfold gridPoly
  split_ifs with h <;> simp [h]

/-- The grid polygons of a list are the components in the common scale. -/
theorem gridComponents_toGrid {n : ℕ} {A L : List RationalVertexList} (hn : L.length = n)
    (hLA : ∀ c ∈ L, c ∈ A) : gridComponents n (toGrid A L) =
      fun i θ => fitPoint 1 (commonDenominator A) (commonShift A) (components n L i θ) := by
  funext i θ
  have hi : (i : ℕ) < L.length := hn ▸ i.2
  have e : (toGrid A L).getD i [] =
      gridPoly (commonDenominator A) (commonShift A) (L.getD i []) := by
    rw [List.getD_eq_getElem _ _ (by simpa [toGrid] using hi), List.getD_eq_getElem _ _ hi]
    simp [toGrid]
  have hmem : ∀ v ∈ L.getD i [], v ∈ A.flatten := fun v hv => List.mem_flatten.2
    ⟨_, hLA _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi), hv⟩
  rw [gridComponents, e]
  refine gridCurve_gridPoly (fun v hv => ?_) (fun v hv => ?_) θ
  · have h : (v.1.2 + 1) * (v.2.1.2 + 1) * (v.2.2.2 + 1) ∣ commonDenominator A :=
      List.dvd_prod (List.mem_map.2 ⟨v, hmem v hv, rfl⟩)
    exact ⟨(dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans h,
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans h, (dvd_mul_left _ _).trans h⟩
  · have h : commonDenominator A * (absPart v.1.1 + absPart v.2.1.1 + absPart v.2.2.1) ≤
        commonShift A :=
      List.le_sum_of_mem (List.mem_map.2 ⟨v, hmem v hv, rfl⟩)
    simp only [mul_add] at h
    omega

/-- The grid polygons of a list have nonzero length. -/
theorem length_ne_zero_of_mem_toGrid {A L : List RationalVertexList} {c : List Vertex}
    (hc : c ∈ toGrid A L) : c.length ≠ 0 := by
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
  exact length_gridPoly_ne_zero _ _ _

/-- Going to the common scale is injective. -/
theorem fitPoint_injective {K D : ℕ} (hK : K ≠ 0) (hD : D ≠ 0) (S : ℕ) :
    Function.Injective (fitPoint K D S) := fun x y e => by
  have h := dist_fitPoint K D S x y
  rw [e, dist_self, eq_comm, mul_eq_zero] at h
  exact dist_eq_zero.1 (h.resolve_left (by exact_mod_cast mul_ne_zero hD hK))

/-- **Link homotopy of polygon codes is certified on the grid.** -/
theorem linkHomotopic_components_iff {n : ℕ} {L L' : List RationalVertexList} (hn : L.length = n)
    (hn' : L'.length = n) :
    Knot.LinkHomotopic (components n L) (components n L') ↔
      ∃ z, Certifies z (toGrid (L ++ L') L) (toGrid (L ++ L') L') := by
  set A := L ++ L'
  have hD := commonDenominator_ne_zero A
  have hC := gridComponents_toGrid (A := A) hn fun c hc => List.mem_append_left _ hc
  have hC' := gridComponents_toGrid (A := A) hn' fun c hc => List.mem_append_right _ hc
  constructor
  · intro h
    have hh := h.map (f := fitPoint 1 (commonDenominator A) (commonShift A))
      (by unfold fitPoint; fun_prop) (fitPoint_injective one_ne_zero hD _)
    rw [← hC, ← hC'] at hh
    obtain ⟨F, hF, hper, hF0, hF1, hdisj⟩ := hh
    obtain ⟨z, hz, -⟩ := exists_certifies (F := F) (by simp [toGrid, hn]) (by simp [toGrid, hn'])
      (fun c hc => (List.mem_append.1 hc).elim length_ne_zero_of_mem_toGrid
        length_ne_zero_of_mem_toGrid) hF (fun i u t => hper i u t) hF0 hF1 hdisj
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    have h := hz.linkHomotopic (n := n) (by simp [toGrid, hn])
    rw [hC, hC'] at h
    have hD' : ((commonDenominator A * 1 : ℕ) : ℝ) ≠ 0 := by simpa using hD
    have := h.map (f := fun x => ((commonDenominator A * 1 : ℕ) : ℝ)⁻¹ •
        (x - ((commonShift A : ℝ), (commonShift A : ℝ), (commonShift A : ℝ))))
      (by fun_prop) fun x y e => sub_left_injective
        (smul_right_injective _ (inv_ne_zero hD') e)
    simpa only [fitPoint, add_sub_cancel_right, inv_smul_smul₀ hD'] using this

/-- **Common points of polygon codes are found on the grid.** -/
theorem not_disjoint_components_iff {n : ℕ} {L : List RationalVertexList} (hn : L.length = n) :
    (∃ i j, i ≠ j ∧ ∃ s t, components n L i s = components n L j t) ↔
      ∃ N, Meets N (toGrid L L) := by
  have hC := gridComponents_toGrid (A := L) hn fun c hc => hc
  have hlen : (toGrid L L).length = n := by simp [toGrid, hn]
  have hinj := fitPoint_injective one_ne_zero (commonDenominator_ne_zero L) (commonShift L)
  rw [exists_meets_iff fun i hi => length_ne_zero_of_mem_toGrid (A := L) (L := L)
    (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)]
  have e : ∀ (i : Fin n) s, gridCurve ((toGrid L L).getD i []) s =
      fitPoint 1 (commonDenominator L) (commonShift L) (components n L i s) := fun i s =>
    congrFun (congrFun hC i) s
  constructor
  · rintro ⟨i, j, hij, s, t, h⟩
    exact ⟨i, hlen ▸ i.2, j, hlen ▸ j.2, Fin.val_ne_of_ne hij, s, t, by rw [e, e, h]⟩
  · rintro ⟨i, hi, j, hj, hij, s, t, h⟩
    exact ⟨⟨i, hlen ▸ hi⟩, ⟨j, hlen ▸ hj⟩, fun e => hij (congrArg Fin.val e), s, t,
      hinj ((e ⟨i, hlen ▸ hi⟩ s).symm.trans (h.trans (e ⟨j, hlen ▸ hj⟩ t)))⟩

end LinkHomotopy

end
