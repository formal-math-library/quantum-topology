import Canon.Lemmas.DefectTQFT.TrivialRT.DatumLabels
import Canon.Lemmas.FurtherTheory.TrivialRT.BallStates
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Restriction
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.TetrahedronState

/-!
# The balls around the points of a spherical category

In the theory of state sums, the ball around a point of the orbifold datum of a spherical category
is bounded by the dual of the boundary of a tetrahedron and has the state of the point label.

## Main results

* `FurtherTheory.exists_ball_stateSum`.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ} {ε : ℤˣ}

/-- The dual of the boundary of a tetrahedron in other labels. -/
theorem tetrahedronSphere_mapLabel {L L' : Fin 4 → Type u} (f : ∀ i, L i → L' i) (r : L 3)
    (σ : L 2) (l : L 1) :
    (tetrahedronSphere r σ l).mapLabel f = tetrahedronSphere (f 3 r) (f 2 σ) (f 1 l) := by
  have hl : ∀ u, ((tetrahedronSphere r σ l).mapLabel f).label u =
      (tetrahedronSphere (f 3 r) (f 2 σ) (f 1 l)).label u := fun u => by
    simp only [StratifiedComplex.mapLabel, tetrahedronSphere, tetrahedronLabel]
    split_ifs <;> rfl
  refine ext_of_isTop hl fun u hu => ?_
  obtain ⟨x, hx, hc⟩ := hu
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact (if_pos ⟨y, hy, hc⟩).trans (if_pos ⟨_, (hl u).symm.trans hx, hc⟩).symm

/-- The vertices of the dual of the boundary of a tetrahedron are numbers of its faces. -/
theorem lt_of_mem_vertices_tetrahedronSphere {L : Fin 4 → Type u} {r : L 3} {σ : L 2} {l : L 1}
    {v : ℕ} (hv : v ∈ (tetrahedronSphere r σ l).vertices) : v < 15 := by
  by_cases hc : IsFaceChain {v}
  · exact Nat.lt_succ_of_le (hc.2 v (mem_singleton_self v)).2.1
  · have h : (tetrahedronLabel r σ l {v}).isSome := hv
    rw [tetrahedronLabel, dif_neg hc] at h
    cases h

/-- The ball around a point of the orbifold datum of a spherical category, and its state sum. -/
theorem exists_ball_stateSum {p : PointLabel k} (hp : IsSphericalPointLabel S hS ψ φ ε p)
    (T : DefectObj (eulerRTData k)) (hT : T.complex = (if ε = 1 then id else .reverse)
      (tetrahedronSphere (ULift.up φ) (sphericalSurface ψ φ) (sphericalLine S ψ φ))) :
    ∃ B : DefectBordism (DefectObj.empty (_root_.trivialRTData k)) ((TrivialRT.toPointed k).obj T),
      IsPointBall B p ε ∧ ∀ (μ : EndFraming T.complex)
        (m : ObjectMarking (DefectObj.empty (_root_.trivialRTData k)).complex)
        (d : Decoration B.complex B.inMap B.outMap m
          (endFraming EulerRT.fixesStrata_higherLabel T.complex μ))
        (i : ObjectColouring (DefectObj.empty (_root_.trivialRTData k)).complex)
        (a : EndColouring T.complex),
        d.1.stateSum B.inMap B.outMap i (endColouring EulerRT.fixesStrata_higherLabel T.complex a) =
          sphericalPointState S hS ψ φ ε μ a := by
  obtain ⟨p', hp'⟩ := DatumSphere.exists_pointLabel ψ φ hS (-ε)
  let A : OrbifoldLabels (_root_.trivialRTData k) :=
    .mk (fun | 0 => sphericalLine S ψ φ | 1 => sphericalSurface ψ φ | 2 => ULift.up φ)
      (if ε = 1 then p else p') (if ε = 1 then p' else p)
  have hM : ((TrivialRT.toPointed k).obj T).complex =
      (if ε = 1 then id else .reverse) (A.lowerSphere 4 0) := by
    have h : (tetrahedronSphere (L := trivialRTLabels k PEmpty.{u + 2}) (ULift.up φ)
        (sphericalSurface ψ φ) (sphericalLine S ψ φ)).mapLabel higherLabel = A.lowerSphere 4 0 := by
      refine (tetrahedronSphere_mapLabel _ _ _ _).trans ?_
      refine Eq.trans ?_ (TetrahedronModel.mapLabel_lowerModel A (i := 0) (Nat.zero_le _))
      rw [TetrahedronModel.lowerModel_zero, TetrahedronModel.mapLabel_sphere]
      rfl
    change T.complex.mapLabel higherLabel = _
    rw [hT, ← h]
    split_ifs
    exacts [rfl, mapLabel_reverse _ _]
  have hlt : ∀ v ∈ ((TrivialRT.toPointed k).obj T).complex.vertices, v < 15 := fun v hv => by
    refine lt_of_mem_vertices_tetrahedronSphere (L := trivialRTLabels k PEmpty.{u + 2})
      (r := ULift.up φ) (σ := sphericalSurface ψ φ) (l := sphericalLine S ψ φ) ?_
    have h : (T.complex.label {v}).isSome := by rwa [← Option.isSome_map]
    rw [hT] at h
    split_ifs at h <;> exact h
  have hadj : Class.mk ((TrivialRT.toPointed k).obj T).complex =
      (_root_.trivialRTData k).adjacency 0 p ε := by
    change Class.mk (T.complex.mapLabel higherLabel) = if ε = 1 then
      Class.mk (p.sphere.mapLabel higherLabel) else Class.mk (p.sphere.mapLabel higherLabel).reverse
    rw [hT, hp.1]
    split_ifs
    exacts [rfl, congrArg Class.mk (mapLabel_reverse _ _)]
  have hpos : IsSphericalPointLabel S hS ψ φ 1 A.pos := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [hp, hp']
  have hneg : IsSphericalPointLabel S hS ψ φ (-1) A.neg := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [hp', hp]
  have hp : p = if ε = 1 then A.pos else A.neg := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl
  let B := pointBall _ 15 (fun h => lt_irrefl _ (hlt 15 h)) p ε hadj
  have hD : B.complex = A.dualComplex 0 (N := 4) ⊤ fun _ => ε := by
    refine Eq.trans ?_ (ballComplex_lowerSphere A ε)
    rw [← hM, ← hp]
    rfl
  refine ⟨B, isPointBall_pointBall hadj, fun μ m d i a => ?_⟩
  have hW := B.isDecorated
  have hO : ∀ s, s ∉ (DefectObj.empty (_root_.trivialRTData k)).complex.faces := fun s hs =>
    nomatch (show false = true from hs)
  have hlines := (label_eq_of_dualComplex hD).2
  have h := Diagonal.isDiagonal_of_hasFacets (S := S) (ψ := ψ) (φ := φ) hW.hasFacets hW.label_in
    hW.label_out hW.injOn_in hW.injOn_out hW.disjoint_ends d.1 (label_eq_of_dualComplex hD).1 hlines
    (fun l => absurd (mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, l.label_eq⟩)) (hO _))
    (fun l => hlines (ballLine p ε (fun h => lt_irrefl _ (hlt 15 h)) l))
    (fun e v hv => d.turn_isSymmetry e v hv) (Prebordism.IsDecorated.isContractedOnce hW d.1)
  exact stateSum_ball hlt hD rfl d h hO rfl hpos hneg
    (Diagonal.simplexWeight_interiorPair hW.hasFacets) i a

end FurtherTheory
