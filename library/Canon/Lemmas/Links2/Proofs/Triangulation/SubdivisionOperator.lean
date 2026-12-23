import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Subdivision
import Canon.Published2.SubdivisionOperator

/-!
# The subdivision operator as a family of matrices

The proof that the one-loop torsion is invariant describes the chain map from the twisted chains of
a triangulation to those of a linear subdivision by its matrices.  They satisfy the conditions of
that proof exactly when the chain map is the official subdivision operator.
-/

noncomputable section

open CategoryTheory Matrix SpineCalculus

namespace Published2.Links.Triangulation

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type} [Field F] {r : ℕ}
  {T A : TriangulationB X} {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F}
  {γ : ∀ x, Path.Homotopic.Quotient x₀ x}

/-- The matrices of a chain map between twisted simplicial chain complexes, in the bases of the
simplices. -/
def chainMatrix (f : T.twistedChainComplex ρ γ ⟶ A.twistedChainComplex ρ γ) (k : ℕ) :
    Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F :=
  LinearMap.toMatrix' (n := T.Simplex k × Fin r) (m := A.Simplex k × Fin r) (f.f k).hom

/-- The chain map of its matrices. -/
theorem toLin'_chainMatrix (f : T.twistedChainComplex ρ γ ⟶ A.twistedChainComplex ρ γ) (k : ℕ) :
    Matrix.toLin' (chainMatrix f k) = (f.f k).hom :=
  Matrix.toLin'_toMatrix' (n := T.Simplex k × Fin r) (m := A.Simplex k × Fin r) (f.f k).hom

/-- The differential of a twisted simplicial chain complex is given by the boundary matrix. -/
theorem d_twistedChainComplex (U : TriangulationB X) (k : ℕ) :
    (U.twistedChainComplex ρ γ).d (k + 1) k =
      ModuleCat.ofHom (Matrix.toLin' (U.twistedBoundary ρ γ k)) :=
  ChainComplex.of_d (fun n => ModuleCat.of F (U.Simplex n × Fin r → F))
    (fun n => ModuleCat.ofHom (Matrix.mulVecLin (U.twistedBoundary ρ γ n))) k

/-- The matrices of a chain map commute with the boundaries. -/
theorem twistedBoundary_mul_chainMatrix
    (f : T.twistedChainComplex ρ γ ⟶ A.twistedChainComplex ρ γ) (k : ℕ) :
    A.twistedBoundary ρ γ k * chainMatrix f (k + 1) =
      chainMatrix f k * T.twistedBoundary ρ γ k := by
  refine Matrix.toLin'.injective ?_
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, toLin'_chainMatrix, toLin'_chainMatrix]
  have h := congrArg ModuleCat.Hom.hom (f.comm (k + 1) k)
  rw [d_twistedChainComplex, d_twistedChainComplex] at h
  exact h

/-- Every family of matrices that commutes with the boundaries is that of a chain map. -/
theorem exists_chainMatrix_eq
    {P : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F}
    (hP : ∀ k, A.twistedBoundary ρ γ k * P (k + 1) = P k * T.twistedBoundary ρ γ k) :
    ∃ f : T.twistedChainComplex ρ γ ⟶ A.twistedChainComplex ρ γ, chainMatrix f = P := by
  refine ⟨{ f := fun k => ModuleCat.ofHom (Matrix.toLin' (P k)), comm' := ?_ }, ?_⟩
  · rintro _ k rfl
    rw [d_twistedChainComplex, d_twistedChainComplex]
    refine ModuleCat.hom_ext ?_
    refine (Matrix.toLin'_mul _ _).symm.trans ((congrArg _ (hP k)).trans (Matrix.toLin'_mul _ _))
  · exact funext fun k => LinearMap.toMatrix'_toLin' (P k)

open Singular AbstractSimplicialComplex

/-- The closed simplex of a vertex is the vertex. -/
theorem simplex_eq_singleton (U : TriangulationB X) (s : U.Simplex 0) :
    U.simplex s.1 = {U.vertex (s.vertex 0)} := by
  have hs : ∀ i ∉ s.1, i ≠ s.vertex 0 := fun i hi h => hi (h ▸ s.vertex_mem 0)
  have hs' : ∀ i, i ≠ s.vertex 0 → i ∉ s.1 := fun i hi h => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 s.2.2
    have h0 := s.vertex_mem 0
    rw [ha, Finset.mem_singleton] at h h0
    exact hi (h.trans h0.symm)
  ext x
  rw [Set.mem_singleton_iff]
  refine (mem_carrier_iff U).trans ⟨fun h => coords_injective U ?_, ?_⟩
  · rw [coords_vertex]
    funext i
    by_cases hi : i = s.vertex 0
    · rw [hi, Pi.single_eq_same, ← h.1.2]
      exact (Finset.sum_eq_single _ (fun j _ hj => h.2 j (hs' j hj)) (by simp)).symm
    · rw [Pi.single_eq_of_ne hi]
      exact h.2 i (hs' i hi)
  · rintro rfl
    rw [coords_vertex]
    exact single_mem_closedFace (s.vertex_mem 0)

/-- A vertex of a triangulation is determined by its point. -/
theorem eq_of_vertex_eq {U : TriangulationB X} {s s' : U.Simplex 0}
    (h : U.vertex (s.vertex 0) = U.vertex (s'.vertex 0)) : s = s' := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 s.2.2
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 s'.2.2
  have h0 := s.vertex_mem 0
  have h1 := s'.vertex_mem 0
  rw [ha, Finset.mem_singleton] at h0
  rw [hb, Finset.mem_singleton] at h1
  exact Subtype.ext (by rw [ha, hb, ← h0, ← h1, U.vertex_injective h])

/-- **The subdivision operator.**  Let `A` be a linear subdivision of the triangulation `T`.  The
matrices of a chain map from the twisted chains of `T` to those of `A` satisfy the condition
`SpineCalculus.IsSubdivisionMap` exactly when the chain map is the official subdivision operator. -/
theorem isSubdivisionMap_iff (h : IsLinearSubdivision T A)
    (f : T.twistedChainComplex ρ γ ⟶ A.twistedChainComplex ρ γ) :
    IsSubdivisionMap T A γ ρ (chainMatrix f) ↔
      SubdivisionOperator.IsSubdivisionOperator f := by
  -- the block of a vertex of `T` that is the vertex `v'` of `A`
  have key : ∀ (v : T.Simplex 0) (v' : A.Simplex 0),
      A.vertex (v'.vertex 0) = T.vertex (v.vertex 0) → ∀ (s : A.Simplex 0) (l j : Fin r),
      (Pi.single (v', j) (1 : F) : A.Simplex 0 × Fin r → F) (s, l) = (open Classical in
        if A.vertex (s.vertex 0) = T.vertex (v.vertex 0) then (1 : Matrix (Fin r) (Fin r) F)
        else 0) l j := by
    intro v v' hv s l j
    by_cases hs : s = v'
    · rw [hs, if_pos hv, Matrix.one_apply, Pi.single_apply]
      simp
    · rw [if_neg fun h' => hs (eq_of_vertex_eq (h'.trans hv.symm)), Pi.single_apply]
      simp [hs]
  constructor
  · intro hf'
    refine ⟨fun n s s' hne => ?_, fun v => ?_⟩
    · refine h.carrier_subset_iff.2 (by_contra fun hs => hne ?_)
      exact congrFun (congrFun (hf'.carried n s'.1 s.1 hs) s'.2) s.2
    · obtain ⟨i, hi⟩ := h.exists_vertex_eq (v.vertex 0)
      let v' : A.Simplex 0 := ⟨{i}, A.singleton_mem i, Finset.card_singleton i⟩
      have hv : A.vertex (v'.vertex 0) = T.vertex (v.vertex 0) := by
        rw [Finset.mem_singleton.1 (v'.vertex_mem 0), hi]
      refine ⟨v', by rw [simplex_eq_singleton, simplex_eq_singleton, hv], fun j => ?_⟩
      funext ⟨s, l⟩
      exact (congrFun (congrFun (hf'.vertex s v) l) j).trans (key v v' hv s l j).symm
  · intro hf'
    refine ⟨twistedBoundary_mul_chainMatrix f, fun k s t hst => ?_, fun s v => ?_⟩
    · ext i j
      exact by_contra fun hne => hst (h.carrier_subset_iff.1 (hf'.carried k (t, j) (s, i) hne))
    · obtain ⟨v', hv', hfv⟩ := hf'.vertex v
      rw [simplex_eq_singleton, simplex_eq_singleton, Set.singleton_eq_singleton_iff] at hv'
      ext l j
      exact (congrFun (hfv j) (s, l)).trans (key v v' hv' s l j)

end Published2.Links.Triangulation
