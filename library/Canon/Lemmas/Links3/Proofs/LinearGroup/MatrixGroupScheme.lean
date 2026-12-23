/-
The affine group scheme of a Zariski closed group of complex matrices.
-/
import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Canon.Lemmas.Checks.ReductivePoints.Subgroups
import Canon.LinearAlgebraicGroup.Basic
import Canon.Models.GeneralLinearCorep

/-!
# The group scheme of a group of complex matrices

Let `G` be a group of invertible complex matrices.  Its points with values in a commutative
algebra `R` are the invertible matrices over `R` that satisfy all polynomial equations, in the
entries of a matrix and of its inverse, that hold on `G`.  They form an affine group scheme, a
closed subgroup of the general linear group.

## Main definitions

* `Published3.Links.MatrixGroup.groupScheme G`: the affine group scheme.

## Main results

* `Published3.Links.MatrixGroup.isLinear_groupScheme`: it is a linear group.
-/

open CategoryTheory TensorProduct Module.GeneralLinearBasis LinearAlgebraicGroup
  AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace Published3.Links.MatrixGroup

variable {n : ℕ}

section Evaluation

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The comultiplication of the entries of a matrix and of its inverse. -/
def comul : EntryPoly ℂ n →ₐ[ℂ] EntryPoly ℂ n ⊗[ℂ] EntryPoly ℂ n :=
  MvPolynomial.aeval fun x =>
    if x.1 then ∑ l, MvPolynomial.X (true, l, x.2.2) ⊗ₜ MvPolynomial.X (true, x.2.1, l)
    else ∑ l, MvPolynomial.X (false, x.2.1, l) ⊗ₜ MvPolynomial.X (false, l, x.2.2)

/-- The value of a polynomial at a product. -/
theorem evalAt_mul (U V : (Matrix (Fin n) (Fin n) R)ˣ) (p : EntryPoly ℂ n) :
    evalAt (U * V) p = Algebra.TensorProduct.lmul' ℂ
      (Algebra.TensorProduct.map (evalAt U) (evalAt V) (comul p)) := by
  change _ = ((Algebra.TensorProduct.lmul' ℂ).comp
    ((Algebra.TensorProduct.map (evalAt U) (evalAt V)).comp comul)) p
  congr 1
  refine MvPolynomial.algHom_ext fun ⟨c, i, j⟩ => ?_
  cases c
  · simp [comul, evalAt, Matrix.mul_apply]
  · simp [comul, evalAt, Matrix.mul_apply, mul_inv_rev, mul_comm]

/-- The value of a polynomial at an inverse. -/
theorem evalAt_inv (U : (Matrix (Fin n) (Fin n) R)ˣ) (p : EntryPoly ℂ n) :
    evalAt U⁻¹ p = evalAt U (MvPolynomial.rename (fun x => (!x.1, x.2)) p) := by
  change _ = ((evalAt U).comp (MvPolynomial.rename fun x => (!x.1, x.2))) p
  congr 1
  refine MvPolynomial.algHom_ext fun ⟨c, i, j⟩ => ?_
  cases c <;> simp [evalAt]

/-- Maps of algebras commute with evaluation. -/
theorem evalAt_map (f : R →ₐ[ℂ] S) (U : (Matrix (Fin n) (Fin n) R)ˣ) (p : EntryPoly ℂ n) :
    evalAt (Units.map f.toRingHom.mapMatrix.toMonoidHom U) p = f (evalAt U p) := by
  change _ = (f.comp (evalAt U)) p
  congr 1
  refine MvPolynomial.algHom_ext fun ⟨c, i, j⟩ => ?_
  cases c
  · simp [evalAt]
  · simp [evalAt, ← map_inv]

end Evaluation

variable (G : Subgroup (GL (Fin n) ℂ))

/-- The points of `G` with values in an algebra: the invertible matrices that satisfy the
polynomial equations of `G`. -/
def points (R : Type) [CommRing R] [Algebra ℂ R] : Subgroup (Matrix (Fin n) (Fin n) R)ˣ where
  carrier := {U | ∀ p : EntryPoly ℂ n, (∀ g ∈ G, evalAt g p = 0) → evalAt U p = 0}
  mul_mem' {U V} hU hV p hp := by
    rw [evalAt_mul]
    refine Checks.ReductivePoints.lmul_map_eq_zero (S := evalAt '' (G : Set (GL (Fin n) ℂ)))
      (T := evalAt '' (G : Set (GL (Fin n) ℂ))) (fun a ha => hU a fun g hg => ha _ ⟨g, hg, rfl⟩)
      (fun a ha => hV a fun g hg => ha _ ⟨g, hg, rfl⟩) ?_
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    exact (evalAt_mul g h p).symm.trans (hp _ (mul_mem hg hh))
  one_mem' p hp := by
    have h := evalAt_map (Algebra.ofId ℂ R) (1 : GL (Fin n) ℂ) p
    rw [hp 1 (one_mem G), map_zero, map_one] at h
    exact h
  inv_mem' {U} hU p hp := by
    rw [evalAt_inv]
    refine hU _ fun g hg => ?_
    rw [← evalAt_inv]
    exact hp _ (inv_mem hg)

/-- Maps of algebras carry points to points. -/
theorem map_mem_points {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) {U : (Matrix (Fin n) (Fin n) R)ˣ} (hU : U ∈ points G R) :
    Units.map f.toRingHom.mapMatrix.toMonoidHom U ∈ points G S := fun p hp => by
  rw [evalAt_map, hU p hp, map_zero]

/-- The map of points along a map of algebras. -/
def mapHom {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S) :
    points G R →* points G S where
  toFun U := ⟨Units.map f.toRingHom.mapMatrix.toMonoidHom U.1, by
    have h := map_mem_points G f (U := U.1) U.2
    exact h⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' U V := Subtype.ext (map_mul _ U.1 V.1)

/-- The entries of a point mapped along a map of algebras. -/
theorem mapHom_apply {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (U : points G R) (i j : Fin n) :
    ((mapHom G f U : (Matrix (Fin n) (Fin n) S)ˣ) : Matrix (Fin n) (Fin n) S) i j =
      f (((U : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) i j) :=
  rfl

/-- **The group scheme of a group of matrices.** -/
def groupScheme : CommAlgCat.{0} ℂ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (points G R)
  map f := GrpCat.ofHom (mapHom G f.hom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Units.ext rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Units.ext rfl))

/-- The polynomials that vanish on the group. -/
def vanishing : Ideal (EntryPoly ℂ n) where
  carrier := {p | ∀ g ∈ G, evalAt g p = 0}
  add_mem' hp hq g hg := by rw [map_add, hp g hg, hq g hg, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' r p hp g hg := by rw [smul_eq_mul, map_mul, hp g hg, mul_zero]

/-- The relations between the entries of a matrix and of its inverse hold on the group. -/
theorem relations_le : Ideal.span (relations ℂ n) ≤ vanishing G :=
  fun _ hp g _ => evalAt_relations g hp

/-- The matrix of a map out of the coordinate ring, evaluated. -/
theorem evalAt_points {R : Type} [CommRing R] [Algebra ℂ R] (f : CoordRing ℂ n →ₐ[ℂ] R)
    (p : EntryPoly ℂ n) :
    evalAt (Module.GeneralLinearBasis.points ℂ n R f) p = f (Ideal.Quotient.mkₐ ℂ _ p) :=
  AlgHom.congr_fun ((Module.GeneralLinearBasis.points ℂ n R).symm_apply_apply f)
    (Ideal.Quotient.mkₐ ℂ _ p)

/-- The coordinate ring of the group of matrices corepresents its group scheme. -/
def corepresentableBy : (groupScheme G ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of ℂ (EntryPoly ℂ n ⧸ vanishing G)) where
  homEquiv {R} :=
    { toFun := fun f => ⟨Module.GeneralLinearBasis.points ℂ n R
          (f.hom.comp (Ideal.Quotient.factorₐ ℂ (relations_le G))), fun p hp => by
        rw [evalAt_points]
        have h : Ideal.Quotient.mkₐ ℂ (vanishing G) p = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 hp
        exact (congrArg f.hom h).trans (map_zero _)⟩
      invFun := fun U => CommAlgCat.ofHom (Ideal.Quotient.liftₐ (vanishing G) (evalAt U.1) U.2)
      left_inv := fun f => by
        refine CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun p => ?_))
        exact evalAt_points _ p
      right_inv := fun U => Subtype.ext (by
        refine (Module.GeneralLinearBasis.points ℂ n R).symm.injective
          (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun p => ?_))
        rw [Equiv.symm_apply_apply]
        rfl) }
  homEquiv_comp f g := Subtype.ext (Units.ext rfl)

instance : (groupScheme G ⋙ forget GrpCat).IsCorepresentable :=
  (corepresentableBy G).isCorepresentable

/-- The action of the points on columns with entries in an algebra. -/
def columnsHom (R : Type) [CommRing R] [Algebra ℂ R] :
    points G R →* LinearMap.GeneralLinearGroup R (R ⊗[ℂ] (Fin n → ℂ)) :=
  (matEquiv (Pi.basisFun ℂ (Fin n)) R).symm.toMonoidHom.comp (points G R).subtype

/-- The matrix of the action on columns. -/
theorem matEquiv_columnsHom (R : Type) [CommRing R] [Algebra ℂ R] (U : points G R) :
    matEquiv (Pi.basisFun ℂ (Fin n)) R (columnsHom G R U) = U.1 :=
  (matEquiv (Pi.basisFun ℂ (Fin n)) R).apply_symm_apply U.1

/-- The action on columns commutes with extensions of scalars. -/
theorem columnsHom_map {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (U : points G R) : columnsHom G S (mapHom G f U) =
      Units.map (Module.End.baseChangeAlgHom f) (columnsHom G R U) := by
  refine (matEquiv (Pi.basisFun ℂ (Fin n)) S).injective ?_
  rw [matEquiv_columnsHom, matEquiv_map, matEquiv_columnsHom]
  rfl

/-- The representation on columns. -/
def columns : Representation (groupScheme G) (Fin n → ℂ) where
  app R := GrpCat.ofHom (columnsHom G R)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun U => columnsHom_map G f.hom U)

/-- The function on the general linear group that a polynomial gives. -/
theorem corep_symm_apply (R : CommAlgCat.{0} ℂ)
    (T : (Module.generalLinearGroupFunctor ℂ (Fin n → ℂ)).obj R) (p : EntryPoly ℂ n) :
    ((corep (Pi.basisFun ℂ (Fin n))).homEquiv.symm T).hom (Ideal.Quotient.mkₐ ℂ _ p) =
      evalAt (matEquiv (Pi.basisFun ℂ (Fin n)) R T) p :=
  rfl

/-- The representation on columns is faithful. -/
theorem isFaithful_columns : (columns G).IsFaithful := by
  refine GeneralLinearCorep.isClosedEmbedding_of_corep (corepresentableBy G)
    (corep (Pi.basisFun ℂ (Fin n))) (columns G) fun y => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mkₐ ℂ _ p, (corep_symm_apply _ _ p).trans ?_⟩
  refine (congrArg (fun T => evalAt T p) (matEquiv_columnsHom G _ _)).trans ?_
  exact evalAt_points _ p

/-- **The group scheme of a group of matrices is linear.** -/
theorem isLinear_groupScheme : IsLinear (groupScheme G) :=
  ⟨Fin n → ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    columns G, isFaithful_columns G⟩

end Published3.Links.MatrixGroup
