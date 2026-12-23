/-
The torsion of a local system and the Reidemeister torsion of a triangulated space.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Sections
import Canon.Lemmas.Triangulation.HollowTriangle
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Triangulation.Torsion

/-!
# The local system of a representation of the fundamental group

For a representation `ρ` of the fundamental group of a triangulated space and lifts of the
simplices to the universal covering, the transition matrices
`Gauge.IsReidemeisterTorsion.twistRepresentation` give a local system whose simplicial cochain
complex is dual to the twisted chain complex `TriangulationB.twistedChainComplex`, and
`Gauge.IsReidemeisterTorsion.value` is the inverse of the absolute value of the torsion
`TriangulationB.twistedTorsion`.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

namespace IsReidemeisterTorsion

variable {N r : ℕ} {R S : Type*} [CommRing R] [CommRing S]

section Representation

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The faces of dimension `q` in the finite set of the faces of a triangulation are its simplices
of dimension `q`. -/
def faceEquivSimplex (T : TriangulationB X) (q : ℕ) : Face (faces T) q ≃ T.Simplex q where
  toFun s := ⟨s.1, mem_faces.1 s.2.1, s.2.2⟩
  invFun s := ⟨s.1, mem_faces.2 s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The transition matrices of the local system of a representation `ρ` of the fundamental group
on a triangulated space, in the frames given by lifts `γ` of the simplices to the universal
covering: for faces `s ⊆ s'` the transpose of the matrix of `ρ` at the class of the loop that
runs along `γ` to the least vertex of `s'`, along the edge to the least vertex of `s` and back
along `γ`.  (The identity when one of the two sets is empty.) -/
noncomputable def twistRepresentation (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (s s' : Finset (Fin T.numVertices)) :
    Matrix (Fin r) (Fin r) ℝ :=
  if h : s.Nonempty ∧ s'.Nonempty then
    ((ρ (T.edgeLoop γ (s'.min' h.2) (s.min' h.1)) : Matrix (Fin r) (Fin r) ℝ))ᵀ
  else 1

/-- The vertex number zero of the simplex that `faceEquivSimplex` assigns to a face `s` is the least
element of `s`. -/
theorem vertex_zero_faceEquivSimplex (T : TriangulationB X) (q : ℕ) (s : Face (faces T) q) :
    (faceEquivSimplex T q s).vertex 0 =
      s.1.min' (Finset.card_pos.1 (by rw [s.2.2]; exact Nat.succ_pos q)) :=
  Finset.orderEmbOfFin_zero _ _

/-- The coboundary matrix of the local system of a representation is the transpose of the
boundary matrix of the simplicial chain complex twisted by the representation
(`TriangulationB.twistedBoundary`). -/
theorem coboundary_twistRepresentation (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ)
    (q : Face (faces T) (n + 1) × Fin r) (p : Face (faces T) n × Fin r) :
    coboundary (faces T) (twistRepresentation T ρ γ) (n + 1) n q p =
      T.twistedBoundary ρ γ n (faceEquivSimplex T n p.1, p.2)
        (faceEquivSimplex T (n + 1) q.1, q.2) := by
  have hp : p.1.1.Nonempty := Finset.card_pos.1 (by rw [p.1.2.2]; exact Nat.succ_pos n)
  have hq : q.1.1.Nonempty := Finset.card_pos.1 (by rw [q.1.2.2]; exact Nat.succ_pos (n + 1))
  unfold coboundary TriangulationB.twistedBoundary
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : q.1.1.erase v = p.1.1
  · rw [if_pos h.symm]
    have h' : (faceEquivSimplex T (n + 1) q.1).1.erase v = (faceEquivSimplex T n p.1).1 := h
    rw [if_pos h', vertex_zero_faceEquivSimplex, vertex_zero_faceEquivSimplex]
    unfold twistRepresentation
    rw [dif_pos ⟨hp, hq⟩, Matrix.transpose_apply]
    rfl
  · have h' : ¬ (faceEquivSimplex T (n + 1) q.1).1.erase v = (faceEquivSimplex T n p.1).1 := h
    rw [if_neg (fun h2 => h h2.symm), if_neg h']

/-- The coboundaries of the local system of a representation compose to zero. -/
theorem coboundary_mul_coboundary_twistRepresentation (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (q : ℕ) :
    coboundary (faces T) (twistRepresentation T ρ γ) (q + 2) (q + 1) *
      coboundary (faces T) (twistRepresentation T ρ γ) (q + 1) q = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h := congrFun (congrFun (T.twistedBoundary_mul_twistedBoundary ρ γ q)
    (faceEquivSimplex T q b.1, b.2)) (faceEquivSimplex T (q + 2) a.1, a.2)
  rw [Matrix.mul_apply, Matrix.zero_apply] at h
  rw [← h]
  refine Fintype.sum_equiv ((faceEquivSimplex T (q + 1)).prodCongr (Equiv.refl (Fin r))) _ _
    fun c => ?_
  rw [coboundary_twistRepresentation, coboundary_twistRepresentation, mul_comm]
  rfl

/-- The chain complex dual to the cochain complex of the local system of a representation is the
simplicial chain complex twisted by the representation (`TriangulationB.twistedChainComplex`):
the identification of the chain spaces, which renames the faces. -/
noncomputable def chainEquivTwisted (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (i : ℕ) :
    (chainComplex (faces T) (twistRepresentation T ρ γ)
      (coboundary_mul_coboundary_twistRepresentation T ρ γ)).X i ≃ₗ[ℝ]
      (T.twistedChainComplex ρ γ).X i :=
  LinearEquiv.funCongrLeft ℝ ℝ ((faceEquivSimplex T i).prodCongr (Equiv.refl (Fin r))).symm

/-- The identification of the chain spaces commutes with the differentials. -/
theorem chainEquivTwisted_d (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (i : ℕ)
    (x : (chainComplex (faces T) (twistRepresentation T ρ γ)
      (coboundary_mul_coboundary_twistRepresentation T ρ γ)).X (i + 1)) :
    chainEquivTwisted T ρ γ i
        (((chainComplex (faces T) (twistRepresentation T ρ γ)
          (coboundary_mul_coboundary_twistRepresentation T ρ γ)).d (i + 1) i).hom x) =
      ((T.twistedChainComplex ρ γ).d (i + 1) i).hom (chainEquivTwisted T ρ γ (i + 1) x) := by
  have h1 := Torsion.matrixComplex_d_apply
    (ι := fun q => Face (faces T) q × Fin r)
    (fun q => (coboundary (faces T) (twistRepresentation T ρ γ) (q + 1) q)ᵀ)
    (fun q => by
      rw [← Matrix.transpose_mul, coboundary_mul_coboundary_twistRepresentation T ρ γ q,
        Matrix.transpose_zero]) i x
  have h2 := Torsion.matrixComplex_d_apply (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) i (chainEquivTwisted T ρ γ (i + 1) x)
  refine (congrArg (chainEquivTwisted T ρ γ i) h1).trans (Eq.trans ?_ h2.symm)
  funext p
  change ((coboundary (faces T) (twistRepresentation T ρ γ) (i + 1) i)ᵀ *ᵥ x)
      (((faceEquivSimplex T i).prodCongr (Equiv.refl (Fin r))).symm p) =
    (T.twistedBoundary ρ γ i *ᵥ fun c =>
      x (((faceEquivSimplex T (i + 1)).prodCongr (Equiv.refl (Fin r))).symm c)) p
  simp only [Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv ((faceEquivSimplex T (i + 1)).prodCongr (Equiv.refl (Fin r))) _ _
    fun c => ?_
  rw [Matrix.transpose_apply, coboundary_twistRepresentation, Equiv.symm_apply_apply]
  rfl

/-- **Acyclic means acyclic, for a representation.**  The simplicial chain complex twisted by a
representation is acyclic (Mathlib's `HomologicalComplex.Acyclic`) exactly when the combinatorial
Laplacians of the cochain complex of its local system are invertible. -/
theorem acyclic_twistedChainComplex_iff_det_laplacian (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    (T.twistedChainComplex ρ γ).Acyclic ↔
      ∀ q, (laplacian (faces T) (twistRepresentation T ρ γ) q).det ≠ 0 := by
  rw [← acyclic_chainComplex_iff (faces T) (twistRepresentation T ρ γ)
    (coboundary_mul_coboundary_twistRepresentation T ρ γ)]
  have φ : chainComplex (faces T) (twistRepresentation T ρ γ)
      (coboundary_mul_coboundary_twistRepresentation T ρ γ) ≅ T.twistedChainComplex ρ γ :=
    HomologicalComplex.Hom.isoOfComponents (fun i => (chainEquivTwisted T ρ γ i).toModuleIso) (by
      intro i j hij
      obtain rfl : j + 1 = i := hij
      ext x
      exact (chainEquivTwisted_d T ρ γ j x).symm)
  exact ⟨fun h i => (h i).of_iso φ.symm, fun h i => (h i).of_iso φ⟩

/-- **The torsion of a representation.**  For a representation `ρ` of the fundamental group of
a triangulated space whose twisted chain complex is acyclic, the number
`Gauge.IsReidemeisterTorsion.value` of the local system of `ρ` is the inverse of the absolute
value of the torsion `TriangulationB.twistedTorsion` of the space with coefficients twisted by
`ρ` (the torsion of the based complex `C_*(X̃) ⊗ ℝ ^ r` in the normalisation of Turaev), for
all lifts `γ` of the simplices and every order `e` of the basis. -/
theorem value_twistRepresentation (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {K : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin r ≃ Fin (K n))
    (hdet : ∀ q, (laplacian (faces T) (twistRepresentation T ρ γ) q).det ≠ 0) :
    value (k := 0) (faces T) (twistRepresentation T ρ γ) 0 = |T.twistedTorsion ρ γ e|⁻¹ := by
  rw [value_eq_inv_abs_acyclicTorsion (faces T) (twistRepresentation T ρ γ)
    (coboundary_mul_coboundary_twistRepresentation T ρ γ) hdet
    (fun q => ((faceEquivSimplex T q).prodCongr (Equiv.refl (Fin r))).trans (e q))]
  rw [Torsion.acyclicTorsion_eq_of_linearEquiv (C := T.twistedChainComplex ρ γ) _
    (chainEquivTwisted T ρ γ) (chainEquivTwisted_d T ρ γ) T.numVertices
    (T.eq_zero_of_numVertices_lt e)]
  unfold TriangulationB.twistedTorsion
  congr 3
  funext i
  refine Module.Basis.eq_of_apply_eq fun j => ?_
  rw [Module.Basis.map_apply]
  have h1 := Torsion.matrixBasis_apply (ι := fun q => Face (faces T) q × Fin r)
    (fun q => (coboundary (faces T) (twistRepresentation T ρ γ) (q + 1) q)ᵀ)
    (fun q => by
      rw [← Matrix.transpose_mul, coboundary_mul_coboundary_twistRepresentation T ρ γ q,
        Matrix.transpose_zero])
    (fun q => ((faceEquivSimplex T q).prodCongr (Equiv.refl (Fin r))).trans (e q)) i j
  have h2 := Torsion.matrixBasis_apply (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) e i j
  refine (congrArg (chainEquivTwisted T ρ γ i) h1).trans (Eq.trans ?_ h2.symm)
  funext p
  change (Pi.single ((((faceEquivSimplex T i).prodCongr (Equiv.refl (Fin r))).trans (e i)).symm j)
      (1 : ℝ) : Face (faces T) i × Fin r → ℝ)
        (((faceEquivSimplex T i).prodCongr (Equiv.refl (Fin r))).symm p) =
    (Pi.single ((e i).symm j) (1 : ℝ) : T.Simplex i × Fin r → ℝ) p
  rw [Pi.single_apply, Pi.single_apply, Equiv.symm_trans_apply]
  exact if_congr (Equiv.apply_eq_iff_eq _) rfl rfl

/-- **Link with the torsion of a representation.**  If the simplicial chain complex of a
triangulated space twisted by a representation `ρ` is acyclic, the space has a torsion `τ` with
coefficients twisted by `ρ` in the sense of `TriangulationB.IsSimplicialTorsion`, a torsion in the
normalisation of Turaev, and the number `Gauge.IsReidemeisterTorsion.value` of the local system
of `ρ` is `|τ|⁻¹`. -/
theorem exists_isSimplicialTorsion_value_eq (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (hac : (T.twistedChainComplex ρ γ).Acyclic) :
    ∃ τ : ℝ, TriangulationB.IsSimplicialTorsion x₀ ρ τ ∧
      value (k := 0) (faces T) (twistRepresentation T ρ γ) 0 = |τ|⁻¹ :=
  ⟨T.twistedTorsion ρ γ (fun n => Fintype.equivFin (T.Simplex n × Fin r)),
    ⟨T, γ, _, fun n => Fintype.equivFin (T.Simplex n × Fin r), rfl⟩,
    value_twistRepresentation T ρ γ _ ((acyclic_twistedChainComplex_iff_det_laplacian T ρ γ).1 hac)⟩

/-- **Triangulated graphs with as many vertices as edges.**  For a triangulation without simplices
of dimension two or more, with as many vertices as edges, and a representation whose twisted
boundary matrix from edges to vertices (a square matrix, in the order `e` of the basis) has
non-zero determinant `D`: the torsion `TriangulationB.twistedTorsion` is `D⁻¹`, and the local
system of the representation has the number `|D|`. -/
theorem value_twistRepresentation_of_twoTerm (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {K : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin r ≃ Fin (K n)) (hK : ∀ i, 2 ≤ i → K i = 0) (h01 : K 0 = K 1)
    (hdet : ((T.twistedBoundary ρ γ 0).submatrix (e 0).symm
      (fun j => (e 1).symm (Fin.cast h01 j))).det ≠ 0) :
    T.twistedTorsion ρ γ e = (((T.twistedBoundary ρ γ 0).submatrix (e 0).symm
        (fun j => (e 1).symm (Fin.cast h01 j))).det)⁻¹ ∧
      value (k := 0) (faces T) (twistRepresentation T ρ γ) 0 =
        |((T.twistedBoundary ρ γ 0).submatrix (e 0).symm
          (fun j => (e 1).symm (Fin.cast h01 j))).det| := by
  have hac : (T.twistedChainComplex ρ γ).Acyclic :=
    (Torsion.acyclic_matrixComplex_iff (fun n => T.twistedBoundary ρ γ n)
      (T.twistedBoundary_mul_twistedBoundary ρ γ) e hK h01).2 hdet
  have htor : T.twistedTorsion ρ γ e = (((T.twistedBoundary ρ γ 0).submatrix (e 0).symm
      (fun j => (e 1).symm (Fin.cast h01 j))).det)⁻¹ :=
    Torsion.acyclicTorsion_matrixComplex (fun n => T.twistedBoundary ρ γ n)
      (T.twistedBoundary_mul_twistedBoundary ρ γ) e hK h01
  refine ⟨htor, ?_⟩
  rw [value_twistRepresentation T ρ γ e
      ((acyclic_twistedChainComplex_iff_det_laplacian T ρ γ).1 hac), htor, abs_inv, inv_inv]

open AbstractSimplicialComplex in
/-- **The circle, as a triangulated space.**  On the boundary of a triangle, with the character
of the fundamental group that takes the value `t ≠ 1` on the loop running once around, the
torsion `TriangulationB.twistedTorsion` is `(1 - t)⁻¹`, the torsion of the circle in the
normalisation of Turaev, and the local system of the character has the number `|1 - t|`, as
`Gauge.IsReidemeisterTorsion.value_circleFaces` finds for the combinatorial circle. -/
theorem value_twistRepresentation_hollowTriangle (t : ℝˣ) (ht : t ≠ 1) :
    hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleRep 1 t) hollowTriangleSection
        hollowTriangleOrder = (1 - (t : ℝ))⁻¹ ∧
      value (k := 0) (faces hollowTriangle.toTriangulationB)
        (twistRepresentation hollowTriangle.toTriangulationB (hollowTriangleRep 1 t)
          hollowTriangleSection) 0 = |1 - (t : ℝ)| := by
  have hdet : ((hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t)
      hollowTriangleSection 0).submatrix (hollowTriangleOrder 0).symm
        (fun j => (hollowTriangleOrder 1).symm (Fin.cast rfl j))).det = 1 - (t : ℝ) :=
    TriangulationB.det_twistedBoundary_hollowTriangle t
  have h := value_twistRepresentation_of_twoTerm hollowTriangle.toTriangulationB
    (hollowTriangleRep 1 t) hollowTriangleSection hollowTriangleOrder
    (fun i hi => match i, hi with
      | i + 2, _ => rfl) rfl
    (by
      rw [hdet, sub_ne_zero]
      exact fun h => ht (Units.ext h.symm))
  rw [hdet] at h
  exact h

/-- The local system of the trivial representation has the identity transition matrices. -/
theorem twistRepresentation_one (T : TriangulationB X) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    twistRepresentation T (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ) γ =
      fun _ _ => 1 := by
  funext s s'
  unfold twistRepresentation
  split_ifs
  · rw [MonoidHom.one_apply, Units.val_one, Matrix.transpose_one]
  · rfl

end Representation

end IsReidemeisterTorsion

end Gauge
