/-
A map of a closed manifold with a smooth triangulation is cellular.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.TriangulatedMap
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.TopCells

/-!
# Maps of triangulated manifolds are cellular

A smooth triangulation of a closed oriented manifold `M` of positive dimension gives each map `f`
of `M` to a space the structure of a cellular map.  Its chain is the image of the fundamental cycle
of the triangulation.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X] {m : ℕ} {M : ClosedOrientedManifold m}
  {T : TriangulationB M.carrier}

/-- Every point of a triangulated space is on a simplex. -/
theorem exists_toSingular_eq {A : Type} [TopologicalSpace A] (T : TriangulationB A) (x : A) :
    ∃ (d : ℕ) (s : T.Simplex d) (t : stdSimplex ℝ (Fin (d + 1))), s.toSingular t = x := by
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  have hc : s.card = (s.card - 1) + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.2 (T.complex.isRelLowerSet_faces hs).1)).symm
  exact ⟨s.card - 1, ⟨s, hs, hc⟩, TriangulationB.Simplex.mem_range_toSingular _ hy⟩

/-- The simplices of a triangulated manifold have at most its dimension. -/
theorem simplex_dim_le {d : ℕ} (s : T.Simplex d) : d ≤ m :=
  (TriangulationB.Simplex.le_finrank (𝓡 m) s).trans finrank_euclideanSpace_fin.le

open Classical in
/-- The cells of a map of a triangulated manifold. -/
def triangulationCells (T : TriangulationB M.carrier) (f : C(M.carrier, X)) : Finset (Cell X) :=
  Finset.univ.image fun p : Σ d : Fin (m + 1), T.Simplex d => ⟨p.1, f.comp p.2.toSingular⟩

/-- The simplices give cells. -/
theorem mem_triangulationCells (f : C(M.carrier, X)) {d : ℕ} (s : T.Simplex d) :
    (⟨d, f.comp s.toSingular⟩ : Cell X) ∈ triangulationCells T f := by
  classical
  exact Finset.mem_image.2 ⟨⟨⟨d, Nat.lt_succ_of_le (simplex_dim_le s)⟩, s⟩, Finset.mem_univ _, rfl⟩

/-- The cells come from simplices. -/
theorem exists_of_mem_triangulationCells {f : C(M.carrier, X)} {τ : Cell X}
    (h : τ ∈ triangulationCells T f) :
    ∃ (d : ℕ) (s : T.Simplex d), (⟨d, f.comp s.toSingular⟩ : Cell X) = τ := by
  classical
  obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
  exact ⟨p.1, p.2, hp⟩

/-- **A map of a closed oriented manifold with a smooth triangulation is cellular.** -/
def CellularMap.ofTriangulation {n : ℕ} {M : ClosedOrientedManifold (n + 1)}
    {T : TriangulationB M.carrier} (hT : T.IsOfClass (𝓡 (n + 1)) ∞) (o : T.Orientation (n + 1))
    (ho : o.IsFundamental M.orientation) (f : C(M.carrier, X)) : CellularMap M f where
  cells := triangulationCells T f
  isFaceClosed := fun τ hτ j φ hφ => by
    obtain ⟨d, s, rfl⟩ := exists_of_mem_triangulationCells hτ
    rw [face_comp_toSingular f s hφ]
    exact mem_triangulationCells f _
  dim_le := fun τ hτ => by
    obtain ⟨d, s, rfl⟩ := exists_of_mem_triangulationCells hτ
    exact simplex_dim_le s
  map := ⟨cellMap T f, continuous_cellMap T f⟩
  exists_coord := fun x => by
    obtain ⟨d, s, t, rfl⟩ := exists_toSingular_eq T x
    exact ⟨_, mem_triangulationCells f s, t, cellMap_toSingular f s t, rfl⟩
  ι := T.Simplex (n + 1)
  label s := f.comp s.toSingular
  label_mem s := mem_triangulationCells f s
  sign := o.sign
  tube s w := s.toSingular (centred (n + 1) w)
  isLocalDiffeomorphAt_tube s w hw :=
    isLocalDiffeomorphAt_cube hT finrank_euclideanSpace_fin s hw
  preservesAt_tube s w hw := preservesAt_cube (isOfClass_one hT) finrank_euclideanSpace_fin
    M.orientation s hw (ho.2 s _ fun i => centredCoord_pos (n + 1) w i)
  eq_of_tube_eq s s' w w' _ _ h :=
    TriangulationB.Simplex.eq_of_toSingular_eq (centred_ne_zero (n + 1) w') h
  map_tube s w _ := cellMap_toSingular f s _
  exists_tube x τ h := by
    obtain ⟨d, s, t, rfl⟩ := exists_toSingular_eq T x
    have h1 : coord τ (stdSimplex.barycenter) = coord (f.comp s.toSingular) t :=
      h.symm.trans (cellMap_toSingular f s t)
    have hb : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1 + 1))) i ≠ 0 := by
      rw [← centred_zero]
      exact centred_ne_zero (n + 1) 0
    obtain ⟨φ, hφ, -⟩ := exists_face_of_coord_ne_zero (h1 ▸ coord_self_ne_zero τ hb)
    have h2 := Fintype.card_le_of_injective φ hφ.injective
    simp only [Fintype.card_fin] at h2
    obtain rfl : d = n + 1 := le_antisymm (simplex_dim_le s) (by omega)
    refine ⟨s, ?_⟩
    rw [centred_zero, (eq_and_eq_of_coord_eq hb h1).2]

/-- **The chain of a map of a triangulated manifold** is the image of the cycle of the
triangulation. -/
theorem CellularMap.chain_ofTriangulation {n : ℕ} {M : ClosedOrientedManifold (n + 1)}
    {T : TriangulationB M.carrier} (hT : T.IsOfClass (𝓡 (n + 1)) ∞) (o : T.Orientation (n + 1))
    (ho : o.IsFundamental M.orientation) (f : C(M.carrier, X)) :
    (CellularMap.ofTriangulation hT o ho f).chain =
      AlgebraicTopology.singularChainPush (n + 1) f o.singularChain :=
  (Finset.sum_congr rfl fun s _ => (AlgebraicTopology.singularChainPush_single (n + 1) f s.toSSet
    ((o.sign s : ℤˣ) : ℤ)).symm).trans
      (map_sum (AlgebraicTopology.singularChainPush (n + 1) f) _ _).symm

end FurtherTheorems.StableTheory
