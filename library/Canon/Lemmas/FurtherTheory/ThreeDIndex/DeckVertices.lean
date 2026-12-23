/-
The ideal vertices of translated lifts.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.OctahedralMirror
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Hyperbolic.SimplexSign

/-!
# The ideal vertices of translated lifts

A deck transformation carries the ideal vertices of a lift to those of the translated lift, by
its extension to the sphere at infinity.  A Möbius transformation keeps the orientation of an
ideal tetrahedron and the mirror image reverses it, so a manifold with a triangulation subordinate
to the canonical decomposition that has a lift is oriented by hyperbolic space.

## Main results

* `FurtherTheory.hasIdealVertices_of_deck`: the vertices of a translate.
* `FurtherTheory.isPositiveTetrahedron_moebiusAtInfinity_iff`,
  `FurtherTheory.isPositiveTetrahedron_mirror`: orientations.
* `FurtherTheory.exists_isPositive_of_isFilled`: a filling with a lift has a solid lift.
* `FurtherTheory.isOriented_of_isFilled`: the group preserves orientation.
-/

noncomputable section

open Set Filter
open scoped Manifold MatrixGroups OnePoint Topology
open UpperHalfSpace (minkowskiPairing)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping

namespace FurtherTheory

open OctahedralKnot

/-- The point of a null vector of a point at infinity is that point. -/
theorem idealPoint_nullVector (p : OnePoint ℂ) : idealPoint (nullVector p) = p :=
  idealPoint_eq_of_smul one_pos (one_smul ℝ (nullVector p)).symm

/-- The volume determinant of four points of the Klein model and that of their null vectors. -/
theorem det_klein_mul_prod_nullVector (p : Fin 4 → OnePoint ℂ) :
    (Matrix.of fun (i j : Fin 3) => kleinPoint (p i.succ) j - kleinPoint (p 0) j).det *
        ∏ a, nullVector (p a) 0 = (Matrix.of fun a => nullVector (p a)).det := by
  have h := OctahedralFlat.det_klein_mul_prod (p := fun a => nullVector (p a))
    (fun a => minkowskiPairing_nullVector_self (p a)) fun a => nullVector_zero_pos (p a)
  simpa only [idealPoint_nullVector] using h

/-- Four ideal points are positive exactly when the determinant of their null vectors is. -/
theorem isPositiveTetrahedron_iff_det_nullVector (p : Fin 4 → OnePoint ℂ) :
    IsPositiveTetrahedron p ↔ 0 < (Matrix.of fun a => nullVector (p a)).det := by
  rw [← det_klein_mul_prod_nullVector p,
    mul_pos_iff_of_pos_right (Finset.prod_pos fun a _ => nullVector_zero_pos (p a))]
  rfl

/-- Möbius transformations keep positive ideal tetrahedra positive. -/
theorem isPositiveTetrahedron_moebiusAtInfinity_iff (A : SL(2, ℂ)) (p : Fin 4 → OnePoint ℂ) :
    IsPositiveTetrahedron (fun a => moebiusAtInfinity A (p a)) ↔ IsPositiveTetrahedron p := by
  choose κ hκ h using fun a => exists_smul_nullVector A (p a)
  have e : (Matrix.of fun a => moebiusLinear A (nullVector (p a))) =
      Matrix.diagonal κ * Matrix.of fun a => nullVector (moebiusAtInfinity A (p a)) := by
    ext a i
    simp [Matrix.diagonal_mul, h a]
  have hd := congrArg Matrix.det e
  rw [det_of_map, det_moebiusLinear, one_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
  rw [isPositiveTetrahedron_iff_det_nullVector, isPositiveTetrahedron_iff_det_nullVector, hd,
    mul_pos_iff_of_pos_left (Finset.prod_pos fun a _ => hκ a)]

/-- The mirror image of a positive ideal tetrahedron is not positive, and becomes positive when
two vertices are exchanged. -/
theorem isPositiveTetrahedron_mirror {p : Fin 4 → OnePoint ℂ} (h : IsPositiveTetrahedron p) :
    ¬IsPositiveTetrahedron (fun a => (p a).map (starRingEnd ℂ)) ∧
      IsPositiveTetrahedron fun a => (p (Equiv.swap 0 1 a)).map (starRingEnd ℂ) := by
  have e : ∀ q : OnePoint ℂ, kleinPoint (q.map (starRingEnd ℂ)) =
      ![kleinPoint q 0, -kleinPoint q 1, kleinPoint q 2] := fun q => by
    induction q using OnePoint.rec with
    | infty => ext j; fin_cases j <;> simp [kleinPoint, idealPointMatrix]
    | coe x => ext j; fin_cases j <;> simp [kleinPoint, idealPointMatrix]
  simp only [IsPositiveTetrahedron, e, Matrix.det_fin_three, Matrix.of_apply] at h ⊢
  simp [Equiv.swap_apply_def, Fin.ext_iff] at h ⊢
  constructor <;> nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- **A translate of a lift has the translated ideal vertices.** -/
theorem hasIdealVertices_of_deck {L L' : T.Lift S} {γ : Hyperbolic.UpperHalfSpace ≃ᵢ
    Hyperbolic.UpperHalfSpace} (h : ∀ x, L'.map x = γ (L.map x)) {v : Fin 4 → OnePoint ℂ}
    (hv : L.HasIdealVertices v) : L'.HasIdealVertices fun a => sphereMap γ (v a) :=
  fun a y hy hya => ((tendsto_sphereMap γ (v a)).comp (hv a y hy hya)).congr fun x => (h x).symm

/-- In a filling some lift is positive as soon as there is one. -/
theorem exists_isPositive_of_isFilled {v : T.Lift S → Fin 4 → OnePoint ℂ}
    {C : Set (Set (OnePoint ℂ))} (h : IsFilled v C) (L : T.Lift S) :
    ∃ K, IsPositiveTetrahedron (v K) := by
  rcases h.2.2 L with ⟨P, -, -, hp⟩ | ⟨P, -, P', -, -, h3, l, hl, -⟩
  · exact ⟨L, hp⟩
  · have hU := (isPolygonTriangulation_first hl).2.2.2.1
    by_contra hno
    rw [show sidesAlong v P P' = ∅ from eq_empty_iff_forall_notMem.2
      fun s hs => hno ⟨_, hs.1.2⟩, biUnion_empty, eq_comm, convexHull_eq_empty,
      image_eq_empty] at hU
    rw [hU, ncard_empty] at h3
    omega

/-- In a filling the vertices of a positive lift are carried by each deck transformation to those
of a positive lift, so the group of the structure consists of Möbius transformations. -/
theorem isOriented_of_isFilled {v : T.Lift S → Fin 4 → OnePoint ℂ}
    {C : Set (Set (OnePoint ℂ))} (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
    (h : IsFilled v C) (L₀ : T.Lift S) : S.IsOriented := by
  obtain ⟨K, hK⟩ := exists_isPositive_of_isFilled h L₀
  intro γ hγ
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection γ
  · exact ⟨A, rfl⟩
  exfalso
  let γ := moebius A * Hyperbolic.reflection
  let K' : T.Lift S := ⟨K.tet, ⟨fun x => γ (K.map x), γ.continuous.comp K.map.continuous⟩,
    fun x => (congrArg Subtype.val (S.proj_apply_of_mem hγ _)).trans (K.proj_map x)⟩
  have hv' : v K' = fun a => moebiusAtInfinity A ((v K a).map (starRingEnd ℂ)) := by
    refine (idealVertices_unique K' (hv K') (hasIdealVertices_of_deck (fun x => rfl) (hv K))).trans
      (funext fun a => ?_)
    rw [sphereMap_mul, sphereMap_moebius, sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds _)]
  have hnot : ¬IsPositiveTetrahedron (v K') := by
    rw [hv', isPositiveTetrahedron_moebiusAtInfinity_iff A]
    exact (isPositiveTetrahedron_mirror hK).1
  have hswap : IsPositiveTetrahedron fun a => v K' (Equiv.swap 0 1 a) := by
    rw [hv']
    exact (isPositiveTetrahedron_moebiusAtInfinity_iff A _).2 (isPositiveTetrahedron_mirror hK).2
  rcases h.2.2 K' with ⟨P, -, -, hp⟩ | ⟨P, -, P', -, -, -, l, hl, hmem⟩
  · exact hnot hp
  -- a bridge is flat, and the mirror image of a solid tetrahedron is not
  refine affineSpan_ne_top (isPolygonTriangulation_first hl) (top_unique ?_)
  rw [← (affineIndependent_of_isPositiveTetrahedron
    hswap).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp), range_comp]
  refine affineSpan_mono ℝ (image_mono ?_)
  rintro _ ⟨a, rfl⟩
  exact range_subset_of_mem hl hmem ⟨_, rfl⟩

end FurtherTheory

end
