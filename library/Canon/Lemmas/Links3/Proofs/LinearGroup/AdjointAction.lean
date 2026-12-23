/-
The adjoint action of a Zariski closed group of complex matrices as that of its group scheme.
-/
import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra
import Canon.Lemmas.LinearAlgebraicGroup.DualNumbers
import Canon.Lemmas.LinearAlgebraicGroup.ReductiveLie
import Canon.Lemmas.Links3.Proofs.LinearGroup.MatrixGroupScheme

/-!
# The adjoint action of a group of matrices

A Zariski closed group `G` of invertible complex matrices is the group of complex points of the
linear group `groupScheme G`.  The Lie algebra of this group scheme, its points with values in the
dual numbers over the identity, is the Lie algebra of `G`, a Lie algebra of matrices, and the
adjoint action of a point becomes conjugation by its matrix.

## Main results

* `Published3.Links.MatrixGroup.mem_points_iff`: the complex points of the group scheme are the
  elements of the group.
* `Published3.Links.MatrixGroup.exists_lieEquiv_adjoint`: the isomorphism of Lie algebras, under
  which the adjoint actions agree.
-/

open scoped Topology

open CategoryTheory TensorProduct Module.GeneralLinearBasis LinearAlgebraicGroup TrivSqZeroExt
  AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Published3.Links.MatrixGroup

variable {n : ℕ}

/-- The regular function that a polynomial in the entries of a matrix and its inverse gives. -/
def toRegular : EntryPoly ℂ n →ₐ[ℂ] regularFunctions (Fin n) ℂ :=
  (AlgHom.pi fun g : GL (Fin n) ℂ => evalAt g).codRestrict (regularFunctions (Fin n) ℂ) fun p => by
    have h : (AlgHom.pi fun g : GL (Fin n) ℂ => evalAt (k := ℂ) g).range ≤
        regularFunctions (Fin n) ℂ := by
      rw [← Algebra.map_top, ← MvPolynomial.adjoin_range_X, AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨_, ⟨⟨c, i, j⟩, rfl⟩, rfl⟩
      rw [SetLike.mem_coe]
      cases c
      · rw [show (AlgHom.pi fun g : GL (Fin n) ℂ => evalAt (k := ℂ) g)
          (MvPolynomial.X (false, i, j)) =
            fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) i j from
            funext fun g => by simp [evalAt]]
        exact entry_mem_regularFunctions ℂ i j
      · rw [show (AlgHom.pi fun g : GL (Fin n) ℂ => evalAt (k := ℂ) g)
          (MvPolynomial.X (true, i, j)) =
            fun g : GL (Fin n) ℂ => ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j from
            funext fun g => by simp [evalAt]]
        exact inverse_mem_regularFunctions (entry_mem_regularFunctions ℂ i j)
    exact h ⟨p, rfl⟩

/-- The value of the regular function of a polynomial. -/
theorem toRegular_apply (p : EntryPoly ℂ n) (g : GL (Fin n) ℂ) :
    (toRegular p : GL (Fin n) ℂ → ℂ) g = evalAt g p :=
  rfl

/-- Every regular function is a polynomial in the entries of a matrix and its inverse. -/
theorem toRegular_surjective : Function.Surjective (toRegular (n := n)) := by
  have h : regularFunctions (Fin n) ℂ ≤
      (AlgHom.pi fun g : GL (Fin n) ℂ => evalAt (k := ℂ) g).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨⟨i, j⟩, rfl⟩ | rfl)
    · refine ⟨MvPolynomial.X (false, i, j), funext fun g => ?_⟩
      simp [evalAt]
    · refine ⟨(genericMat ℂ n true).det, funext fun g => ?_⟩
      change (evalAt g).toRingHom (genericMat ℂ n true).det = _
      rw [RingHom.map_det, evalAt_genericMat]
      simp [Matrix.det_nonsing_inv]
  rintro ⟨f, hf⟩
  obtain ⟨p, hp⟩ := h hf
  exact ⟨p, Subtype.ext hp⟩

variable {G : Subgroup (GL (Fin n) ℂ)}

/-- **The complex points of the group scheme of a Zariski closed group are its elements.** -/
theorem mem_points_iff (hG : IsClosed[zariskiTopology (Fin n) ℂ] (G : Set (GL (Fin n) ℂ)))
    {g : GL (Fin n) ℂ} : g ∈ points G ℂ ↔ g ∈ G := by
  refine ⟨fun h => ?_, fun h p hp => hp g h⟩
  obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff (regularFunctions (Fin n) ℂ) _).1 hG
  have hg : g ∈ (G : Set (GL (Fin n) ℂ)) := by
    rw [hS]
    intro f hf
    obtain ⟨p, rfl⟩ := toRegular_surjective f
    exact h p fun g' hg' => (hS.le hg') _ hf
  exact hg

section Tangent

variable (G)

/-- The matrix of a tangent vector: the parts of the entries along `ε`. -/
def tangentMatrix (x : AlgebraicGeometry.AffineGroupScheme.lieAlgebra (groupScheme G)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (((show points G (DualNumber ℂ) from x.1) : (Matrix (Fin n) (Fin n) (DualNumber ℂ))ˣ) :
    Matrix (Fin n) (Fin n) (DualNumber ℂ)).map snd

/-- The coordinates of the part of a column along `ε`. -/
theorem lid_rTensor_sndHom_apply (w : DualNumber ℂ ⊗[ℂ] (Fin n → ℂ)) (i : Fin n) :
    TensorProduct.lid ℂ (Fin n → ℂ) ((sndHom ℂ ℂ).rTensor (Fin n → ℂ) w) i =
      snd (((Pi.basisFun ℂ (Fin n)).baseChange (DualNumber ℂ)).repr w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp [mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy, snd_add]

/-- The matrix of a tangent vector is that of its action on columns. -/
theorem toMatrix_lieAlgebraToEnd
    (x : AlgebraicGeometry.AffineGroupScheme.lieAlgebra (groupScheme G)) :
    LinearMap.toMatrix' ((columns G).lieAlgebraToEnd x) = tangentMatrix G x := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  refine (lid_rTensor_sndHom_apply _ i).trans (congrArg snd ?_)
  refine Eq.trans ?_ (congrArg (fun U : (Matrix (Fin n) (Fin n) (DualNumber ℂ))ˣ =>
    (U : Matrix (Fin n) (Fin n) (DualNumber ℂ)) i j) (matEquiv_columnsHom G (DualNumber ℂ) x.1))
  rw [matEquiv_apply, Pi.basisFun_apply]
  rfl

variable {G}

/-- The constant part of a function at a tangent vector is its value at the identity. -/
theorem fst_evalAt (x : AlgebraicGeometry.AffineGroupScheme.lieAlgebra (groupScheme G))
    (p : EntryPoly ℂ n) :
    fst (evalAt (show points G (DualNumber ℂ) from x.1).1 p) = evalAt (1 : GL (Fin n) ℂ) p := by
  have h : Units.map (fstHom ℂ ℂ ℂ).toRingHom.mapMatrix.toMonoidHom
      (show points G (DualNumber ℂ) from x.1).1 = 1 :=
    congrArg Subtype.val (MonoidHom.mem_ker.1 x.2)
  rw [← h, evalAt_map]
  rfl

/-- The matrix of a tangent vector is in the Lie algebra of the group. -/
theorem tangentMatrix_mem (hG : IsClosed[zariskiTopology (Fin n) ℂ] (G : Set (GL (Fin n) ℂ)))
    (x : AlgebraicGeometry.AffineGroupScheme.lieAlgebra (groupScheme G)) :
    tangentMatrix G x ∈ LinearAlgebraicGroup.lieAlgebra G := by
  let U : points G (DualNumber ℂ) := x.1
  have hle : ∀ p : EntryPoly ℂ n, toRegular p = 0 → evalAt U.1 p = 0 := fun p hp =>
    U.2 p fun g _ => congrFun (congrArg Subtype.val hp) g
  let φ : regularFunctions (Fin n) ℂ →ₐ[ℂ] DualNumber ℂ :=
    AlgHom.liftOfSurjective toRegular toRegular_surjective (evalAt U.1) hle
  have hφ : ∀ p, φ (toRegular p) = evalAt U.1 p := AlgHom.liftOfSurjective_apply _ _ _ hle
  refine (mem_lieAlgebra_iff_exists_dualNumber hG _).2 ⟨φ, fun f => ?_, fun f hf => ?_,
    fun i j => ?_⟩
  · obtain ⟨p, rfl⟩ := toRegular_surjective f
    rw [hφ]
    exact fst_evalAt x p
  · obtain ⟨p, rfl⟩ := toRegular_surjective f
    rw [hφ]
    exact U.2 p hf
  · have h : toRegular (MvPolynomial.X (false, i, j)) =
        ⟨_, entry_mem_regularFunctions ℂ i j⟩ := Subtype.ext (funext fun g => by
      rw [toRegular_apply]
      simp [evalAt])
    rw [← h, hφ]
    simp [evalAt, tangentMatrix, U]

/-- Every element of the Lie algebra of the group is the matrix of a tangent vector. -/
theorem exists_tangentMatrix_eq
    (hG : IsClosed[zariskiTopology (Fin n) ℂ] (G : Set (GL (Fin n) ℂ)))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ LinearAlgebraicGroup.lieAlgebra G) :
    ∃ x, tangentMatrix G x = X := by
  obtain ⟨φ, h1, h0, hφ⟩ := (mem_lieAlgebra_iff_exists_dualNumber hG X).1 hX
  let f : CoordRing ℂ n →ₐ[ℂ] DualNumber ℂ :=
    Ideal.Quotient.liftₐ _ (φ.comp toRegular) fun p hp => by
      have h : toRegular p = 0 := Subtype.ext (funext fun g => evalAt_relations g hp)
      rw [AlgHom.comp_apply, h, map_zero]
  let U := Module.GeneralLinearBasis.points ℂ n (DualNumber ℂ) f
  have hU : ∀ p, evalAt U p = φ (toRegular p) := fun p => evalAt_points f p
  have hentry : ∀ i j, (U : Matrix (Fin n) (Fin n) (DualNumber ℂ)) i j =
      φ ⟨_, entry_mem_regularFunctions ℂ i j⟩ := fun i j => by
    have h := hU (MvPolynomial.X (false, i, j))
    have h' : toRegular (MvPolynomial.X (false, i, j)) =
        ⟨_, entry_mem_regularFunctions ℂ i j⟩ := Subtype.ext (funext fun g => by
      rw [toRegular_apply]
      simp [evalAt])
    rw [h'] at h
    rw [← h]
    simp [evalAt]
  have hker : mapHom G (fstHom ℂ ℂ ℂ) ⟨U, fun p hp => by rw [hU]; exact h0 _ hp⟩ = 1 := by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    rw [mapHom_apply, hentry]
    exact h1 _
  refine ⟨⟨⟨U, fun p hp => by rw [hU]; exact h0 _ hp⟩, MonoidHom.mem_ker.2 hker⟩, ?_⟩
  ext i j
  exact (congrArg snd (hentry i j)).trans (hφ i j)

/-- The adjoint action conjugates the matrix of a tangent vector. -/
theorem tangentMatrix_adjoint (g : points G ℂ)
    (x : AlgebraicGeometry.AffineGroupScheme.lieAlgebra (groupScheme G)) :
    tangentMatrix G (AlgebraicGeometry.AffineGroupScheme.adjoint (groupScheme G) g x) =
      (g.1 : Matrix (Fin n) (Fin n) ℂ) * tangentMatrix G x *
        ((g.1⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
  let U : points G (DualNumber ℂ) := x.1
  let γ : points G (DualNumber ℂ) := mapHom G (Algebra.ofId ℂ (DualNumber ℂ)) g
  have h : (AlgebraicGeometry.AffineGroupScheme.adjoint (groupScheme G) g x).1 = γ * U * γ⁻¹ :=
    adjoint_val (groupScheme G) g x
  have hγ : γ⁻¹ = mapHom G (Algebra.ofId ℂ (DualNumber ℂ)) g⁻¹ := (map_inv _ g).symm
  ext i j
  change snd (((AlgebraicGeometry.AffineGroupScheme.adjoint (groupScheme G) g x).1.1 :
    (Matrix (Fin n) (Fin n) (DualNumber ℂ))ˣ).1 i j) = _
  rw [h, hγ]
  have hc : ∀ (g : points G ℂ) (a b : Fin n),
      ((mapHom G (Algebra.ofId ℂ (DualNumber ℂ)) g).1 : Matrix (Fin n) (Fin n) (DualNumber ℂ)) a b =
        inl ((g.1 : Matrix (Fin n) (Fin n) ℂ) a b) := fun _ _ _ => rfl
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_apply, γ, hc, snd_sum, tangentMatrix, Matrix.map_apply, Finset.sum_mul,
    snd_mul, fst_mul, fst_inl, snd_inl, smul_eq_mul, mul_zero, smul_zero, add_zero, zero_add,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rfl

end Tangent

/-- **The Lie algebra and the adjoint action.**  The Lie algebra of the group scheme of a Zariski
closed group of matrices is isomorphic to the Lie algebra of matrices of the group, and the
adjoint action of a point becomes conjugation by its matrix. -/
theorem exists_lieEquiv_adjoint
    (hG : IsClosed[zariskiTopology (Fin n) ℂ] (G : Set (GL (Fin n) ℂ))) :
    letI := lieRingLinear (groupScheme G) (isLinear_groupScheme G)
    letI := lieAlgebraLinear (groupScheme G) (isLinear_groupScheme G)
    ∃ e : LieVec (groupScheme G) ≃ₗ⁅ℂ⁆ LinearAlgebraicGroup.lieAlgebra G,
      ∀ (g : GL (Fin n) ℂ) (hg : g ∈ G) (x : LieVec (groupScheme G)),
        e (adjointLieEquiv (groupScheme G) (isLinear_groupScheme G)
            (show points G ℂ from ⟨g, (mem_points_iff hG).2 hg⟩) x) =
          adjointHom G g hg (e x) := by
  let _ := lieRingLinear (groupScheme G) (isLinear_groupScheme G)
  let _ := lieAlgebraLinear (groupScheme G) (isLinear_groupScheme G)
  let e : LieVec (groupScheme G) →ₗ⁅ℂ⁆ LinearAlgebraicGroup.lieAlgebra G :=
    { toFun := fun v => ⟨tangentMatrix G (ofVec v), tangentMatrix_mem hG _⟩
      map_add' := fun v w => Subtype.ext (by
        refine (toMatrix_lieAlgebraToEnd G (ofVec v * ofVec w)).symm.trans ?_
        rw [lieAlgebraToEnd_mul, map_add, toMatrix_lieAlgebraToEnd, toMatrix_lieAlgebraToEnd]
        rfl)
      map_smul' := fun c v => Subtype.ext (by
        refine (toMatrix_lieAlgebraToEnd G (c • ofVec v)).symm.trans ?_
        rw [lieAlgebraToEnd_smul, map_smul, toMatrix_lieAlgebraToEnd]
        rfl)
      map_lie' := fun {v w} => Subtype.ext (by
        refine (toMatrix_lieAlgebraToEnd G (bracket _ (ofVec v) (ofVec w))).symm.trans ?_
        rw [(adHocAgrees (groupScheme G) _ (columns G) _ (isFaithful_columns G)
          (isCommutatorBracket_bracket (groupScheme G))).2, Ring.lie_def, map_sub,
          LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, toMatrix_lieAlgebraToEnd,
          toMatrix_lieAlgebraToEnd]
        rfl) }
  have he : Function.Bijective e := by
    refine ⟨fun v w h => ?_, fun ⟨X, hX⟩ => ?_⟩
    · refine tangentInjective (groupScheme G) _ (columns G) (isFaithful_columns G)
        (LinearMap.toMatrix'.injective ?_)
      exact (toMatrix_lieAlgebraToEnd G (ofVec v)).trans ((congrArg Subtype.val h).trans
        (toMatrix_lieAlgebraToEnd G (ofVec w)).symm)
    · obtain ⟨x, hx⟩ := exists_tangentMatrix_eq hG hX
      exact ⟨toVec x, Subtype.ext hx⟩
  exact ⟨LieEquiv.ofBijective e he, fun g hg x => Subtype.ext (tangentMatrix_adjoint _ _)⟩

end Published3.Links.MatrixGroup
