/-
The relations of the transverse moves and Khovanov's chain maps.
-/
import Canon.Lemmas.Khovanov.BatsonSeedComplex
import Canon.Lemmas.Khovanov.Torsion.PairingWeight
import Canon.Lemmas.Khovanov.Transverse.TriangleIdentification
import Canon.Lemmas.Links3.Khovanov.IsotopyComposition
import Canon.Lemmas.Links3.Khovanov.TriangleHomology
import Canon.Lemmas.StatementNotions.TriangleIdentification.AwayFromTriangle
import Canon.Published3.Khovanov.MoveMap

/-!
# The chain maps of transverse moves

The isomorphisms of Khovanov homology along the moves of closed braid diagrams are given by
relations between cycles.  These relations are Khovanov's maps `ρ₂` and `ρ₃` for a bigon between
parallel strands and for a triangle, and the chain map of a planar isotopy for a relabelling.

## Main results

* `KhovanovB.bigonRelation_iff`: the relation of a bigon is `ρ₂`.
* `KhovanovB.triangleRelation.exists_eq_triangleMap`: the relation of a triangle is `ρ₃`.
* `KhovanovB.IsRelabellingMap.exists_isotopyMap`: a relabelling is a planar isotopy.
* `KhovanovB.cycleClass_eq_iff`: the cycles with the same class.
-/

namespace KhovanovB

open Diagram Published3.Khovanov

variable {D D' : PD}

/-- The place of a second move between parallel strands is one of Khovanov's map `ρ₂`. -/
theorem IsParallelBigonPosition.isBigon {o' : D'.Orientation} {a b : D'.Dart}
    {a' : (D'.resolve b.1 true).Crossing}
    {o : ((D'.resolve b.1 true).resolve a' false).Orientation}
    (h : IsParallelBigonPosition D' o' a b a' o) : IsBigon D' a b a' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- **The relation of a bigon is Khovanov's map `ρ₂`**, on cycles of one bidegree. -/
theorem bigonRelation_iff {a b : D'.Dart} {a' : (D'.resolve b.1 true).Crossing}
    (h : IsBigon D' a b a') {o : ((D'.resolve b.1 true).resolve a' false).Orientation} {i j : ℤ}
    (z : shiftedCycles ℤ ((D'.resolve b.1 true).resolve a' false) o i j)
    (w : EnhancedState D' → ℤ) : bigonRelation a b a' i z.1 w ↔ w = bigonMap ℤ h o z.1 := by
  have hs : (LinearMap.pi fun S => ((S.homologicalDegree o).negOnePow : ℤ) • LinearMap.proj S :
      (EnhancedState ((D'.resolve b.1 true).resolve a' false) → ℤ) →ₗ[ℤ] _) z.1 =
        (i.negOnePow : ℤ) • z.1 := by
    funext S
    by_cases hS : z.1 S = 0
    · simp [hS]
    · have h2 : S.homologicalDegree o = i := sub_eq_of_eq_add (z.2.2 S hS).1
      simp [h2]
  have : bigonMap ℤ h o z.1 = (i.negOnePow : ℤ) •
      (resolveIncl ℤ D' b.1 true (resolveIncl ℤ (D'.resolve b.1 true) a' false z.1) -
        splitOff ℤ D' b.1 a false (differentialComponent ℤ D' a.1
          (resolveIncl ℤ D' b.1 true (resolveIncl ℤ (D'.resolve b.1 true) a' false z.1)))) := by
    simp only [bigonMap, LinearMap.comp_apply, hs, map_zsmul, LinearMap.sub_apply,
      LinearMap.id_apply]
  rw [this]
  exact Iff.rfl

/-- **The relation of a third move is Khovanov's map `ρ₃`.** -/
theorem triangleRelation.exists_eq_triangleMap {o : D.Orientation} {a b c : D.Crossing}
    {x y z : D.Dart} {f : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    {Ψ : D.Dart → D'.Dart} {b₁ : (D.resolve c false).Crossing}
    {a₂ : ((D.resolve c false).resolve b₁ false).Crossing}
    (hpos : IsTrianglePosition D o a b c x y z) (hb₁ : (b₁ : ℕ) = b) (ha₂ : (a₂ : ℕ) = a)
    (h : IsTriangle D D' a b c x y z f r Ψ)
    {ζ : EnhancedState D → ℤ} {ζ' : EnhancedState D' → ℤ}
    (hζ : triangleRelation D D' a b c x y z f r Ψ b₁ a₂ ζ ζ') :
    ∃ hz, ζ' = triangleMap ℤ h ⟨ζ, hz⟩ := by
  obtain ⟨J, v, w, hJ, hv, hw, rfl, rfl⟩ := hζ
  have hv' := fun S hS => (mem_range_resolveIncl_last_three D a b c hpos.1 hpos.2.1 hpos.2.2.1 b₁
    hb₁ false a₂ ha₂ true v).1 hv S hS
  have hw' := (mem_range_resolveIncl ℤ).1 hw
  obtain ⟨hu, hmap⟩ := triangleMap_apply (R := ℤ) h (v := v) (w := w)
    (fun S hS => ⟨(hv' S hS).2.2, (hv' S hS).2.1, (hv' S hS).1⟩) hw' _ rfl
  have hJv := StatementNotions.triangleIdentification_eq_of_isTriangleIdentification h.fst_x
    h.fst_y_z h.isOver_x h.isOver_y h.isOver_z rfl rfl rfl h.isOmega3At hJ
    (support_of_mem_range hpos hb₁ ha₂ hv)
  have hJw := StatementNotions.triangleIdentification_eq_of_isTriangleIdentification h.fst_x
    h.fst_y_z h.isOver_x h.isOver_y h.isOver_z rfl rfl rfl h.isOmega3At hJ
    (support_of_mem_range_resolveIncl hw)
  rw [hJv, hJw] at hmap
  refine ⟨hu, Eq.trans ?_ hmap.symm⟩
  have hx : oppositeCorner f r x = (f b, x.2 + 2 + r b) := by rw [← h.fst_x]; rfl
  rw [hx]
  rfl

section Classes

universe u

variable {R : Type u} [CommRing R]

/-- Two cycles of one bidegree have the same class exactly when they differ by a boundary, of a
chain of any bidegrees. -/
theorem cycleClass_eq_iff {D : PD} {o : D.Orientation} {i j : ℤ} (z z' : shiftedCycles R D o i j) :
    cycleClass R D o i j z = cycleClass R D o i j z' ↔
      ∃ y, z.1 = z'.1 + differential R D y := by
  refine (Submodule.Quotient.eq _).trans ⟨?_, ?_⟩
  · rintro ⟨y, -, hy⟩
    exact ⟨y, eq_add_of_sub_eq' hy.symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨bidegreePart _ _ y, bidegreePart_mem_bracketPiece _ _ y, ?_⟩
    rw [differential_bidegreePart D.isPlanar, eq_sub_of_add_eq' hy.symm]
    funext S
    exact ite_eq_left_iff.2 fun hS => by_contra fun h0 => hS ((z - z').2.2 S fun h => h0 h.symm)

/-- A chain map of bidegree `(0, 0)` sends cycles to cycles. -/
theorem mem_shiftedCycles_of_isGradedChainMap {X Y : Σ D : PD, D.Orientation}
    {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)} (hf : IsGradedChainMap R X Y f)
    {i j : ℤ} (z : shiftedCycles R X.1 X.2 i j) : f z.1 ∈ shiftedCycles R Y.1 Y.2 i j := by
  refine ⟨?_, ?_⟩
  · have h := LinearMap.congr_fun hf.1 z.1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 z.2.1, map_zero] at h
    exact h
  · rw [← bigradedCochains_eq_shiftedBracketPiece]
    refine hf.2 i j ⟨z.1, ?_, rfl⟩
    rw [SetLike.mem_coe, bigradedCochains_eq_shiftedBracketPiece]
    exact z.2.2

end Classes

variable {X Y : Σ D : PD, D.Orientation}

/-- The isomorphisms of a planar isotopy are induced by its chain map. -/
theorem IsRelabellingMap.exists_isotopyMap {e : HomologyIso X Y} (h : IsRelabellingMap e) :
    ∃ φ : CodeIsotopy X.1 Y.1, (∀ c k, Y.2.out (φ.crossing c, k + φ.turn c) = X.2.out (c, k)) ∧
      ∀ i j (z : shiftedCycles ℤ X.1 X.2 i j) (z' : shiftedCycles ℤ Y.1 Y.2 i j),
        z'.1 = isotopyMap ℤ φ z.1 →
          e i j (cycleClass ℤ X.1 X.2 i j z) = cycleClass ℤ Y.1 Y.2 i j z' := by
  obtain ⟨f, r, σ, he, ho, hout, hind⟩ := h
  refine ⟨⟨f, r, σ, he, ho⟩, hout, fun i j z z' hz => (hind i j).2 z z' fun S S' h1 h2 h3 => ?_⟩
  obtain rfl := (CodeIsotopy.carries_iff ⟨f, r, σ, he, ho⟩).1 ⟨h1, h2, h3⟩
  rw [hz, isotopyMap_apply_carry, mul_comm]
  rfl

end KhovanovB
