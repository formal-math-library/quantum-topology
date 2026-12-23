/-
The dihedral angles of the two octahedra, cut into eight tetrahedra.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.DeckVertices
import Canon.Hyperbolic.ShapeParameter
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The angles of a subordinate triangulation

In the subordinate triangulation of two regular ideal octahedra by eight tetrahedra the ideal
vertices of every lift give it the angle `π / 2` at the diagonal and the opposite edge and `π / 4`
at the other four edges, and these angles add up to `π` at every vertex and to `2π` around each
of the eight edges.

## Main results

* `FurtherTheory.OctahedralAngles.edgeEquiv`: the eight edges.
* `FurtherTheory.OctahedralAngles.sum_edge`: the angles around an edge.
* `FurtherTheory.OctahedralAngles.exists_isSubordinate_angles`: they are those of the lifts.
-/

noncomputable section

open Set
open scoped Manifold MatrixGroups OnePoint
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping

namespace FurtherTheory.OctahedralAngles

open OctahedralKnot

/-- The place of an edge in the list `01, 02, 03, 12, 13, 23`. -/
def edgePlace (s : TetEdge) : Fin 6 :=
  if 0 ∈ s.1 then (if 1 ∈ s.1 then 0 else if 2 ∈ s.1 then 1 else 2)
  else if 1 ∈ s.1 then (if 2 ∈ s.1 then 3 else 4) else 5

/-- The edge of the triangulation at an edge of a tetrahedron. -/
def edgeClass (x : (Bool × Fin 4) × TetEdge) : Fin 8 :=
  if x.1.1 then ![![1, 0, 7, 3, 5, 4], ![0, 3, 7, 5, 4, 6], ![3, 0, 7, 1, 6, 6],
    ![0, 1, 7, 4, 6, 5]] x.1.2 (edgePlace x.2)
  else ![![0, 1, 2, 3, 4, 5], ![3, 0, 2, 5, 6, 4], ![0, 3, 2, 1, 6, 6],
    ![1, 0, 2, 4, 5, 6]] x.1.2 (edgePlace x.2)

/-- The number of gluings to the chosen representative of the edge. -/
def edgeRank (x : (Bool × Fin 4) × TetEdge) : ℕ :=
  if x.1.1 then ![![3, 3, 0, 1, 1, 1], ![2, 3, 1, 2, 2, 3], ![2, 4, 2, 2, 2, 2],
    ![3, 2, 1, 2, 1, 2]] x.1.2 (edgePlace x.2)
  else ![![0, 0, 0, 0, 0, 0], ![2, 1, 1, 3, 0, 1], ![1, 1, 2, 1, 3, 1],
    ![1, 2, 1, 3, 1, 4]] x.1.2 (edgePlace x.2)

/-- The chosen representatives of the eight edges. -/
def edgeRoot : Fin 8 → (Bool × Fin 4) × TetEdge :=
  ![((false, 0), ⟨{0, 1}, by decide⟩), ((false, 0), ⟨{0, 2}, by decide⟩),
    ((false, 0), ⟨{0, 3}, by decide⟩), ((false, 0), ⟨{1, 2}, by decide⟩),
    ((false, 0), ⟨{1, 3}, by decide⟩), ((false, 0), ⟨{2, 3}, by decide⟩),
    ((false, 1), ⟨{1, 3}, by decide⟩), ((true, 0), ⟨{0, 3}, by decide⟩)]

/-- The triangulation has eight edges. -/
def edgeEquiv : triangulation.Edge ≃ Fin 8 :=
  GluedTetrahedra.IndexExamples.quotEquiv edgeClass
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) edgeRoot edgeRank
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The edges with the angle `π / 2`: the diagonal and the one opposite to it. -/
def quarters (s : TetEdge) : ℕ :=
  if s.1 = {0, 3} ∨ s.1 = {1, 2} then 2 else 1

/-- The angle at an edge of each tetrahedron. -/
def angle (s : TetEdge) : ℝ :=
  quarters s * (Real.pi / 4)

/-- The angles at each vertex add up to `π`. -/
theorem sum_vertex (a : Fin 4) : ∑ s : TetEdge with a ∈ s.1, angle s = Real.pi := by
  have h : ∀ a : Fin 4, ∑ s : TetEdge with a ∈ s.1, quarters s = 4 := by decide +kernel
  simp only [angle, ← Finset.sum_mul, ← Nat.cast_sum, h a]
  ring

open Classical in
/-- The angles around each edge add up to `2π`. -/
theorem sum_edge (e : triangulation.Edge) :
    ∑ t, ∑ s : TetEdge with triangulation.edge t s = e, angle s = 2 * Real.pi := by
  have h : ∀ c : Fin 8, ∑ t : Bool × Fin 4,
      ∑ s ∈ (Finset.univ : Finset TetEdge).filter (fun s => edgeClass (t, s) = c),
        quarters s = 8 := by decide +kernel
  have hf : ∀ t, (Finset.univ : Finset TetEdge).filter (fun s => triangulation.edge t s = e) =
      Finset.univ.filter fun s => edgeClass (t, s) = edgeEquiv e := fun t =>
    Finset.filter_congr fun s _ => ⟨fun hs => congrArg edgeEquiv hs,
      fun hs => edgeEquiv.injective hs⟩
  simp only [hf, angle, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [h (edgeEquiv e)]
  ring

/-- A number on an axis or a diagonal of the plane, on the side of positive real part, has the
argument `±π / 2` or `±π / 4`. -/
theorem abs_arg_eq {z : ℂ} {k : ℕ}
    (h : (k = 2 ∧ z.re = 0 ∧ z.im ≠ 0) ∨ (k = 1 ∧ 0 < z.re ∧ (z.im = z.re ∨ z.im = -z.re))) :
    |Complex.arg z| = k * (Real.pi / 4) := by
  have hπ := Real.pi_pos
  rcases h with ⟨rfl, hre, him⟩ | ⟨rfl, hre, him⟩
  · rcases him.lt_or_gt with him | him
    · rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨hre, him⟩, abs_neg, abs_of_pos (by positivity)]
      push_cast
      ring
    · rw [Complex.arg_eq_pi_div_two_iff.2 ⟨hre, him⟩, abs_of_pos (by positivity)]
      push_cast
      ring
  · have hr : 0 < Real.sqrt 2 * z.re := by positivity
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rcases him with him | him
    · have e : z = (Real.sqrt 2 * z.re : ℝ) *
          (Complex.cos (Real.pi / 4 : ℝ) + Complex.sin (Real.pi / 4 : ℝ) * Complex.I) := by
        refine Complex.ext ?_ ?_ <;>
          simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
            Real.sin_pi_div_four, -Complex.ofReal_div] <;> nlinarith
      rw [e, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith, by linarith⟩,
        abs_of_pos (by positivity)]
      simp
    · have e : z = (Real.sqrt 2 * z.re : ℝ) *
          (Complex.cos (-(Real.pi / 4) : ℝ) + Complex.sin (-(Real.pi / 4) : ℝ) * Complex.I) := by
        refine Complex.ext ?_ ?_ <;>
          simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
            Real.sin_pi_div_four, -Complex.ofReal_div] <;> nlinarith
      rw [e, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith, by linarith⟩, abs_neg,
        abs_of_pos (by positivity)]
      simp

/-- The label of a mirrored tetrahedron of shape `(1 + i) / 2` at each ordered edge has the
argument of absolute value the angle. -/
theorem abs_arg_shapeParameter_mirror (π : Equiv.Perm (Fin 4)) :
    |Complex.arg (shapeParameter fun i =>
        (idealVertices ((1 + Complex.I) / 2) (π i)).map (starRingEnd ℂ))| =
      angle (TetEdge.join (π 0) (π 1)) := by
  refine abs_arg_eq ?_
  have hlist : ∀ π : Equiv.Perm (Fin 4), [π 0, π 1, π 2, π 3] ∈ ([
      [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
      [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
      [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
      [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]] :
        List (List (Fin 4))) := by decide +kernel
  have := hlist π
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at this
  have hq : ∀ a b : Fin 4, quarters (TetEdge.join a b) =
      if (a, b) ∈ ([(0, 3), (3, 0), (1, 2), (2, 1)] : List (Fin 4 × Fin 4)) then 2
      else if a = b then quarters (TetEdge.join a b) else 1 := by decide +kernel
  simp only [shapeParameter]
  rw [hq]
  rcases this with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ |
    ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ |
    ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ |
    ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ <;>
    rw [ha, hb, hc, hd] <;>
    simp [idealVertices, idealBracket, homogeneousCoord, Complex.div_re, Complex.div_im,
      Complex.normSq_apply] <;>
    norm_num

/-- **The eight tetrahedra are subordinate and these are their angles.** -/
theorem exists_isSubordinate_angles :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True))
      (S : CompleteStructure
        ↥((𝓡∂ 3).interior (GluedSpace pairing glueMap fun _ _ => True))),
      S.volume < ⊤ ∧ triangulation.IsSubordinate S ∧
        ∀ (L : triangulation.Lift S) (w : Fin 4 → OnePoint ℂ), L.HasIdealVertices w →
          ∀ π : Equiv.Perm (Fin 4),
            |Complex.arg (shapeParameter (w ∘ π))| = angle (TetEdge.join (π 0) (π 1)) := by
  obtain ⟨F, S₀, G, hvol, hD, hp⟩ := exists_development
  obtain ⟨_, hint⟩ := exists_chartedSpace isOrientedIdeal.1 hD isOrientedIdeal
    (triangulation.cuspAt (false, 0) 0)
  obtain ⟨S', hΓ, hvol', hproj⟩ := exists_conjugate_structure S₀ Hyperbolic.reflection
  obtain ⟨g, hg⟩ := exists_cuspCoordinate_reflected hD
  have hplace := isOctahedralPlacement_reflected hD hp hΓ hproj
  refine ⟨inferInstance, S'.transport (Homeomorph.setCongr hint), lt_of_eq_of_lt hvol' hvol,
    ?_, fun L w hw π => ?_⟩
  · refine isSubordinate_of_placement hplace (fun p => rfl) rfl (hg.trans ?_)
      (isEqualVolumeSystem_transport (isEqualVolumeSystem_reflected hD hp hΓ hg) _)
    rw [cuspVector, map_smul, placed, linearOf_one, LinearMap.id_apply, linearOf_mul,
      LinearMap.comp_apply]
  obtain ⟨f, hf, -⟩ := existsUnique_deckMap (F := F) hplace.isPlacement (fun p => rfl) L
  have hGt : G L.tet ∈ orientationPreserving := hD.mem L.tet
  have hfo : f ∈ orientationPreserving := hplace.group_le hf.1
  have hnot : f * (Hyperbolic.reflection * G L.tet) ∉ orientationPreserving := fun h =>
    reflection_notMem_orientationPreserving (((mul_mem_orientationPreserving_iff _ _).1
      (((mul_mem_orientationPreserving_iff _ _).1 h).1 hfo)).2 hGt)
  obtain ⟨A, e | e⟩ :=
    exists_moebius_eq_or_eq_mul_reflection (f * (Hyperbolic.reflection * G L.tet))
  · exact absurd ⟨A, e.symm⟩ hnot
  have hrefl : linearOf Hyperbolic.reflection = reflectionLinear :=
    linearMap_ext_sheetVector fun X => by rw [linearOf_sheetVector, reflectionLinear_sheetVector]
  have hw' : w = fun a => moebiusAtInfinity A
      ((idealVertices ((1 + Complex.I) / 2) a).map (starRingEnd ℂ)) := by
    refine (idealVertices_unique L hw (hasIdealVertices_of_deckMap hf)).trans (funext fun a => ?_)
    rw [← LinearMap.comp_apply, ← linearOf_mul, e, linearOf_mul, LinearMap.comp_apply,
      linearOf_moebius, hrefl, FittedDecoration.vec, map_smul, map_smul]
    set p := idealVertices ((1 + Complex.I) / 2) a
    have hr : reflectionLinear (nullVector p) = nullVector (p.map (starRingEnd ℂ)) := by
      induction p using OnePoint.rec with
      | infty =>
        funext i
        fin_cases i <;> simp [reflectionLinear, nullVector, unherm, idealPointMatrix,
          Matrix.mulVec_diagonal]
      | coe x =>
        funext i
        fin_cases i <;> simp [reflectionLinear, nullVector, unherm, idealPointMatrix,
          Matrix.mulVec_diagonal]
    obtain ⟨κ, hκ, hA⟩ := exists_smul_nullVector A (p.map (starRingEnd ℂ))
    rw [hr, hA, smul_smul]
    exact idealPoint_eq_of_smul (mul_pos (F.scale_pos _ _) hκ) rfl
  rw [hw', ← abs_arg_shapeParameter_mirror π]
  exact congrArg (fun z => |Complex.arg z|) (shapeParameter_smul A _)

end FurtherTheory.OctahedralAngles

end
