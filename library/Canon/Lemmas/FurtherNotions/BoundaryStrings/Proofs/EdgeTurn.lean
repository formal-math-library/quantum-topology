/-
How often a map to the circle turns along the edges of a lattice.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.OuterSurface
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgeCocycle
import Canon.Lemmas.FurtherNotions.BoundaryStrings.Region
import Canon.Models.FirstHomology

/-!
# The turns of a map to the circle along the edges of a lattice

A map to the circle from the region that a lattice fills turns along each edge. With chosen angles
at the vertices and at the middles of the edges these turns are integers, and they form a cocycle:
they add up to zero round each two-cell.

## Main definitions

* `FurtherNotions.BoundaryStrings.LatticeIn.halfEdge`: half an edge of a lattice, from its middle to a
  vertex.
* `FurtherNotions.BoundaryStrings.LatticeIn.turn`: how often a map to the circle turns along it.

## Main results

* `FurtherNotions.BoundaryStrings.LatticeIn.sub_eq_turn`: the turns, read off from any lift.
* `FurtherNotions.BoundaryStrings.LatticeIn.sum_turn_mul_edgeChain`: the turns are a cocycle.
-/

open CombinatorialMapB LatticeConjectures SimplexGluing Set FirstHomology.Winding

/-- The winding number of a path does not depend on the names of its ends. -/
theorem FirstHomology.Winding.wn_congr {x y x' y' : Circle} (γ : Path x y) (δ : Path x' y')
    (h : ∀ s, γ s = δ s) : wn γ = wn δ := by
  obtain rfl : x = x' := γ.source.symm.trans ((h 0).trans δ.source)
  obtain rfl : y = y' := γ.target.symm.trans ((h 1).trans δ.target)
  exact congrArg wn (Path.ext (funext h))

namespace FurtherNotions.BoundaryStrings

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {X : Type*} [TopologicalSpace X]

/-- The point of a tetrahedron on the edge from the second vertex to the first. -/
def edgeSimplex (s : unitInterval) : stdSimplex ℝ (Fin 4) :=
  ⟨![s, 1 - s, 0, 0], fun i => by fin_cases i <;> simp [s.2.1, s.2.2], by simp [Fin.sum_univ_four]⟩

/-- The side of a triangle from one vertex to another. -/
noncomputable def triangleSide (i j : Fin 3) : Path (X := stdSimplex ℝ (Fin 3))
    ⟨_, single_mem_stdSimplex ℝ i⟩ ⟨_, single_mem_stdSimplex ℝ j⟩ where
  toFun s := ⟨(1 - s.1) • Pi.single i 1 + s.1 • Pi.single j 1, convex_stdSimplex ℝ (Fin 3)
    (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ j) (sub_nonneg.2 s.2.2) s.2.1 (by ring)⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

namespace LatticeIn

variable (S : LatticeIn L X)

/-! ### Edges -/

/-- A flag at a dart. -/
noncomputable def flagAt (d : D) : L.Flag :=
  (⟨(S.hasPassage d).choose, (S.hasPassage d).choose_spec.choose_spec.1⟩, true)

/-- It is at this dart. -/
theorem flagAt_dart (d : D) : (S.flagAt d).1.1.1 = d :=
  (S.hasPassage d).choose_spec.choose_spec.2.1

/-- Half an edge of a lattice, from its middle to the vertex of a dart, in the region that the
lattice fills. -/
noncomputable def halfEdge (d : D) : C(unitInterval, region L S.outside) where
  toFun s := ⟨L.toCellulatedSpace (S.flagAt d) (edgeSimplex s), S.flagAt d, edgeSimplex s, rfl,
    fun _ => rfl⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_mk L.change _).comp (Continuous.subtype_mk ?_ _)) _
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop

/-- Every flag at the dart gives the same half edge. -/
theorem halfEdge_apply (f : L.Flag) (s : unitInterval) :
    (S.halfEdge f.1.1.1 s : L.cellulatedSpace) = L.toCellulatedSpace f (edgeSimplex s) :=
  (mk_eq_iff _ _ _ _ _).2 ⟨rfl, changeSetoid_mono _ (by
    rintro i (rfl | rfl) <;> rfl) (L.changeSetoid_of_dart_eq _ _ (S.flagAt_dart _))⟩

/-- The two halves of an edge meet in its middle. -/
theorem halfEdge_flip (d : D) : S.halfEdge (Γ.flip d) 0 = S.halfEdge d 0 := by
  refine Subtype.ext ((mk_eq_iff _ _ _ _ _).2 ⟨rfl, changeSetoid_mono _ (S := {i | i ≠ 1}) ?_
    (FurtherTheorems.WalkerWang.changeSetoid_of_edge_eq ?_)⟩)
  · intro i hi
    fin_cases i
    exacts [rfl, absurd rfl hi, rfl, rfl]
  · rw [S.flagAt_dart, S.flagAt_dart]
    exact (Γ.edge_eq_iff _ _).2 (Or.inr (Γ.flip_flip d).symm)

/-- The half edges at a vertex meet there. -/
theorem halfEdge_one {d d' : D} (h : Γ.vert d = Γ.vert d') : S.halfEdge d 1 = S.halfEdge d' 1 := by
  refine Subtype.ext ((mk_eq_iff _ _ _ _ _).2 ⟨rfl, changeSetoid_mono _ (S := {i | i ≠ 0}) ?_
    (L.hasConnectedLinks S.hasPassage _ _ ?_)⟩)
  · intro i hi
    fin_cases i
    exacts [absurd rfl hi, sub_self 1, rfl, rfl]
  · rwa [S.flagAt_dart, S.flagAt_dart]

/-! ### Turns -/

variable (g : C(region L S.outside, Circle))

/-- How often a map to the circle turns along half an edge, with chosen angles at its ends. -/
noncomputable def turn (d : D) : ℤ :=
  wn ((⟨S.halfEdge d, rfl, rfl⟩ : Path (S.halfEdge d 0) (S.halfEdge d 1)).map g.continuous)

/-- The turns along half an edge, read off from any lift. -/
theorem sub_eq_turn (d : D) {ℓ : unitInterval → ℝ} (hℓ : Continuous ℓ)
    (h : ∀ s, Circle.exp (ℓ s) = g (S.halfEdge d s)) : ℓ 1 - ℓ 0 =
      S.turn g d * (2 * Real.pi) + (ang (g (S.halfEdge d 1)) - ang (g (S.halfEdge d 0))) :=
  sub_eq_wn _ hℓ h

/-- The triangle of a two-cell at a flag, in the region. -/
noncomputable def triangle (f : L.Flag) : C(stdSimplex ℝ (Fin 3), region L S.outside) where
  toFun u := ⟨L.toCellulatedSpace f (coneSimplex u 0 (left_mem_Icc.2 zero_le_one)), f, _, rfl,
    fun _ => coneSimplex_last _ _ _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_mk L.change _).comp (Continuous.subtype_mk ?_ _)) _
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_const
    · simp only [Fin.snoc_castSucc]
      exact continuous_const.mul (continuous_simplexCoord j)

/-- How often a map to the circle turns along a side of a triangle. -/
noncomputable def sideTurn (f : L.Flag) (i j : Fin 3) : ℤ :=
  wn (((triangleSide i j).map (S.triangle f).continuous).map g.continuous)

/-- The turns add up round a triangle. -/
theorem sideTurn_add (f : L.Flag) (i j k : Fin 3) :
    S.sideTurn g f i j + S.sideTurn g f j k = S.sideTurn g f i k := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  rw [sideTurn, sideTurn, ← wn_trans, ← Path.map_trans, ← Path.map_trans]
  exact wn_homotopic (((SimplyConnectedSpace.paths_homotopic _ _).map (S.triangle f)).map g)

/-- On a common side of two triangles the turns agree. -/
theorem sideTurn_change (f : L.Flag) {i j k : Fin 3} (hi : k ≠ i) (hj : k ≠ j) :
    S.sideTurn g (L.change k.castSucc f) i j = S.sideTurn g f i j := by
  refine wn_congr _ _ fun s => congrArg g (Subtype.ext
    (Eq.symm (Quot.sound ⟨k.castSucc, rfl, rfl, ?_⟩)))
  change (coneSimplex (triangleSide i j s) 0 (left_mem_Icc.2 zero_le_one)).1 k.castSucc = 0
  rw [coneSimplex_castSucc]
  simp [triangleSide, hi, hj]

/-- Half an edge is a side of a triangle. -/
theorem turn_eq_sideTurn (f : L.Flag) : S.turn g f.1.1.1 = S.sideTurn g f 1 0 := by
  refine wn_congr _ _ fun s => congrArg g (Subtype.ext ((S.halfEdge_apply f s).trans
    (congrArg (L.toCellulatedSpace f) (Subtype.ext (funext fun i => ?_)))))
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (coneSimplex_last _ _ _).symm
  · refine Eq.trans ?_ (coneSimplex_castSucc _ _ _ _).symm
    fin_cases j <;> simp [triangleSide, edgeSimplex]

/-- **The turns of a map to the circle are a cocycle.** -/
theorem sum_turn_mul_edgeChain (p : P) : ∑ d, S.turn g d * edgeChain (L.loop p) d = 0 := by
  rw [sum_mul_edgeChain_eq]
  refine sum_loop_eq_zero (b := fun f => S.sideTurn g f 0 2) (fun f => ?_) (fun f => ?_) p
  · have h1 := S.sideTurn_add g (L.change 0 f) 1 0 2
    have h2 := S.sideTurn_add g f 1 0 2
    have h3 := S.sideTurn_change g f (i := 1) (j := 2) (k := 0) (by decide) (by decide)
    have h4 := S.turn_eq_sideTurn g (L.change 0 f)
    rw [show (L.change 0 f).1.1.1 = Γ.flip f.1.1.1 from L.dart_otherEnd f] at h4
    rw [edgeStep, if_neg (by simp [f.1.2]), h4, S.turn_eq_sideTurn g f]
    change S.sideTurn g (L.change 0 f) 1 2 = _ at h3
    linarith
  · exact S.sideTurn_change g f (k := 1) (by decide) (by decide)

end LatticeIn

end FurtherNotions.BoundaryStrings
