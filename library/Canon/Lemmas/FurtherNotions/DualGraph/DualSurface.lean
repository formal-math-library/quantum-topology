import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.FurtherTheory.DualStrata.Flags
import Canon.Lemmas.FurtherTheory.SurfaceDual.Curves

/-!
# The marks of a dual surface and the decorated dual of its triangulation

The labels of an orbifold datum decorate the dual stratification of a triangulated closed surface.
Its points are the marks of the dual surface, and each of its lines runs between two of them.

## Main results

* `FurtherNotions.DualGraph.natCard_triangles`: an edge lies in exactly two triangles.
* `FurtherNotions.DualGraph.sum_sign_triangles`: the signs of the triangles add up to zero.
* `FurtherNotions.DualGraph.exists_label_iff`: the points of the decorated dual.
* `FurtherNotions.DualGraph.isBarycentre_dualMark_iff`: where the marks sit.
-/

open CategoryTheory DefectTQFT FurtherTheory.SurfaceDual MonoidalCategory
open scoped Manifold

namespace FurtherNotions.DualGraph

universe w v u

variable {F : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation F)

/-- **Every edge of a triangulated closed surface lies in exactly two triangles.** -/
theorem natCard_triangles (e : τ.toTriangulation.Simplex 1) :
    Nat.card {s : τ.toTriangulation.Simplex 2 // e.1 ⊆ s.1} = 2 := by
  classical
  obtain ⟨oT, hoT⟩ := τ.isOfClass.exists_orientation_isFundamental F.orientation
    finrank_euclideanSpace_fin
  have hle : Nat.card {s : τ.toTriangulation.Simplex 2 // e.1 ⊆ s.1} ≤ 2 :=
    oT.natCard_cofaces_le_two (oT.isFundamentalCycle_singularChain_iff.2 hoT) e
  have hne : Nonempty {s : τ.toTriangulation.Simplex 2 // e.1 ⊆ s.1} := by
    obtain ⟨r, hr, hc, her⟩ := τ.isOfClass.exists_top_containing e.2.1
    exact ⟨⟨r, hr, hc.trans (by rw [finrank_euclideanSpace_fin])⟩, her⟩
  have hpos : 0 < Nat.card {s : τ.toTriangulation.Simplex 2 // e.1 ⊆ s.1} := Nat.card_pos
  refine le_antisymm hle (Nat.lt_of_le_of_ne hpos fun h1 => ?_)
  -- the coefficient of an edge with one triangle does not vanish
  obtain ⟨⟨s, hs⟩, hu⟩ := Nat.card_eq_one_iff_exists.1 h1.symm
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hs
  have h0 : faceCoefficient τ.sign e = (-1) ^ (i : ℕ) * ((τ.sign s : ℤˣ) : ℤ) :=
    (Finset.sum_eq_single s (fun s' _ hne => Finset.sum_eq_zero fun j _ => if_neg fun h =>
      hne (congrArg Subtype.val (hu ⟨s', h.ge.trans (Finset.erase_subset _ _)⟩)))
        fun h => absurd (Finset.mem_univ s) h).trans
      ((Finset.sum_eq_single i (fun j _ hj => if_neg fun h =>
        hj (s.face_injective (Subtype.ext (h.trans (congrArg Subtype.val hi).symm))))
          fun h => absurd (Finset.mem_univ i) h).trans (if_pos (congrArg Subtype.val hi)))
  rw [faceCoefficient_eq_zero τ.isFundamentalCycle e (b := stdSimplex.barycenter)
    BoundarylessManifold.isInteriorPoint] at h0
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (τ.sign s).ne_zero h0.symm

/-- The signs of the triangles of a closed oriented surface add up to zero. -/
theorem sum_sign_triangles : ∑ s, ((τ.sign s : ℤˣ) : ℤ) = 0 := by
  classical
  have h0 : ∑ e, faceCoefficient τ.sign e = 0 := Finset.sum_eq_zero fun e _ =>
    faceCoefficient_eq_zero τ.isFundamentalCycle e (b := stdSimplex.barycenter)
      BoundarylessManifold.isInteriorPoint
  unfold faceCoefficient at h0
  rw [Finset.sum_comm] at h0
  refine (Finset.sum_congr rfl fun s _ => ?_).trans h0
  have hi (i : Fin 3) : ∑ e : τ.toTriangulation.Simplex 1,
      (if s.1.erase (s.vertex i) = e.1 then (-1) ^ (i : ℕ) * ((τ.sign s : ℤˣ) : ℤ) else 0) =
        (-1) ^ (i : ℕ) * ((τ.sign s : ℤˣ) : ℤ) :=
    (Finset.sum_eq_single (s.face i) (fun e _ he => if_neg fun h => he (Subtype.ext h.symm))
      fun h => absurd (Finset.mem_univ _) h).trans (if_pos rfl)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => hi i, Fin.sum_univ_three]
  simp

variable {D : DefectData.{u} (2 + 1)} (A : OrbifoldLabels D)

/-- In dimension three the strata of index one are dual to the simplices with three vertices. -/
theorem stratum_fst_eq_one {p : ℕ} {ε : ℤˣ} : (A.stratum p ε).1 = 1 ↔ p = 3 := by
  unfold OrbifoldLabels.stratum
  split_ifs with h h₀
  · rw [Fin.ext_iff]
    simp only [Fin.val_succ, Fin.val_one]
    omega
  all_goals exact iff_of_false (by simp) (by omega)

/-- **The points of the decorated dual** of a triangulated surface are the middles of the
triangles. -/
theorem exists_label_iff (v : ℕ) :
    (∃ x, (A.dualObjectComplex τ).label {v} = some ⟨1, x⟩) ↔
      ∃ s : τ.toTriangulation.Simplex 2, barycentreNumber s.1 = v := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    replace hx : A.dualLabel 1 τ.toTriangulation.complex.toPreAbstractSimplicialComplex
      (extendSign τ.sign) {v} = _ := hx
    rw [OrbifoldLabels.dualLabel] at hx
    split_ifs at hx with h
    have hd : dualCell (chainOf τ.toTriangulation.numVertices {v}) = vertexSetOf _ v := by
      simp [dualCell, chainOf]
    rw [hd] at hx
    exact ⟨⟨vertexSetOf _ v,
      h.1.2.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v)),
      (stratum_fst_eq_one A).1 (congrArg Sigma.fst (Option.some.inj hx))⟩,
        h.1.1 v (Finset.mem_singleton_self v)⟩
  · rintro ⟨s, rfl⟩
    rcases h : A.stratum s.1.card (extendSign τ.sign s.1) with ⟨i, x⟩
    obtain rfl : i = 1 := (congrArg Sigma.fst h).symm.trans ((stratum_fst_eq_one A).2 s.2.2)
    exact ⟨x, (FurtherTheory.DualStrata.label_singleton A s.2.1 (by have := s.2.2; omega)).trans
      (congrArg some h)⟩

/-- A point of the decorated dual has the sign of its triangle. -/
theorem orient_point (s : τ.toTriangulation.Simplex 2) :
    (A.dualObjectComplex τ).orient {barycentreNumber s.1} = τ.sign s :=
  (FurtherTheory.DualStrata.orient_singleton A s.2.1 (by have := s.2.2; omega)).trans
    (dif_pos s.2)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {τ}

/-- The mark dual to a triangle sits at its barycentre. -/
theorem isBarycentre_dualMark (s : τ.toTriangulation.Simplex 2) :
    τ.toTriangulation.IsBarycentre s.1 (D.dualMark τ s).pt := by
  refine ⟨⟨_, τ.toTriangulation.complex.map_mem_realization s.vertex s.2.1
    (Finset.orderEmbOfFin_mem s.1 s.2.2) _⟩, fun v => ?_, rfl⟩
  by_cases hv : v ∈ s.1
  · obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = v := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
    rw [if_pos hv]
    refine (map_vertex_apply s _ j).trans ?_
    have hc : (s.1.card : ℝ) = 3 := by exact_mod_cast s.2.2
    rw [hc]
    fin_cases j <;> norm_num
  · rw [if_neg hv]
    exact map_vertex_apply_of_notMem s _ hv

/-- The mark dual to a triangle sits at the barycentre of no other simplex. -/
theorem isBarycentre_dualMark_iff (s : τ.toTriangulation.Simplex 2)
    {r : Finset (Fin τ.toTriangulation.numVertices)} :
    τ.toTriangulation.IsBarycentre r (D.dualMark τ s).pt ↔ s.1 = r := by
  refine ⟨?_, fun h => h ▸ isBarycentre_dualMark D s⟩
  rintro ⟨y, hy, e⟩
  obtain ⟨z, hz, e'⟩ := isBarycentre_dualMark D s
  obtain rfl := τ.toTriangulation.toHomeomorph.injective (e.trans e'.symm)
  ext i
  have h := (hz i).symm.trans (hy i)
  constructor <;> intro hi <;> by_contra hn <;> rw [if_pos hi, if_neg hn] at h
  · exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)) h
  · exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)) h.symm

end FurtherNotions.DualGraph
