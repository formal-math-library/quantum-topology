/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.EuclideanPeriodicity
import Canon.Lemmas.KTheory.Banach.SymbolSum
import Canon.Lemmas.KTheory.EquivariantTrace

/-!
# Multiplication of classes by a character

A continuous character of the group multiplies the representation of an equivariant idempotent
and keeps its matrix.  This operation on equivariant `K_0` commutes with the homomorphisms of
equivariant maps, so with the boundaries of extensions and with periodicity.

## Main definitions

* `KTheory.twistClass`: a class times a character.
* `KTheory.AlgAction.twistK0`: the same on classes of rank zero.

## Main results

* `KTheory.AlgAction.IsExtension.suspendedBoundary_twistK0`: it commutes with boundaries.
* `KTheory.character_twistClass`: the character of the product.
* `KTheory.exteriorMul_charClass`: the exterior product with the class of a character is the
  multiplication by it.
-/

open Matrix Topology
open scoped Kronecker OnePoint ZeroAtInfty
open ZeroAtInftyContinuousMap (constHom mapValues)

noncomputable section

namespace KTheory

variable {G : Type*} [Group G]

/-- A representation times a character. -/
def scalarTwistRep {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : G →* ℂ)
    (ρ : G →* Matrix ι ι ℂ) : G →* Matrix ι ι ℂ where
  toFun g := ν g • ρ g
  map_one' := by simp
  map_mul' g g' := by rw [map_mul, map_mul, smul_mul_smul_comm]

/-- The values of a representation times a character. -/
theorem scalarTwistRep_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : G →* ℂ)
    (ρ : G →* Matrix ι ι ℂ) (g : G) : scalarTwistRep ν ρ g = ν g • ρ g := rfl

/-- Scalars go to scalars. -/
theorem map_smul_algebraMap {R ι κ : Type*} [Semiring R] [Algebra ℂ R] (c : ℂ)
    (M : Matrix ι κ ℂ) : (c • M).map (algebraMap ℂ R) = c • M.map (algebraMap ℂ R) := by
  ext i j
  simp [Algebra.smul_def]

/-- Matrices that intertwine two representations intertwine their multiples by a character. -/
theorem Intertwines.scalarTwist {R : Type*} [Semiring R] [Algebra ℂ R]
    {σ : G →* (R →ₐ[ℂ] R)} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {u : Matrix ι κ R}
    (h : Intertwines σ ρ π u) (ν : G →* ℂ) :
    Intertwines σ (scalarTwistRep ν ρ) (scalarTwistRep ν π) u := fun g => by
  have hg := h g
  simp only [scalarTwistRep_apply, map_smul_algebraMap, Matrix.smul_mul, Matrix.mul_smul, hg]

variable [TopologicalSpace G] {ν : G →* ℂ}

section Class

variable {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
  {σ : G →* (R →ₐ[ℂ] R)} {τ : G →* (S →ₐ[ℂ] S)} (hν : Continuous ν)

/-- An equivariant idempotent times a character. -/
def twistIdempotent (P : EquivariantIdempotent σ) : EquivariantIdempotent σ where
  rank := P.rank
  rep := scalarTwistRep ν P.rep
  continuous_rep := hν.smul P.continuous_rep
  matrix := P.matrix
  isIdempotentElem := P.isIdempotentElem
  equivariant := Intertwines.scalarTwist (ρ := P.rep) (π := P.rep) P.equivariant ν

/-- **A class times a character.** -/
def twistClass : equivariantK0 σ →+ equivariantK0 σ :=
  equivariantK0.lift (fun P => equivariantK0.of (twistIdempotent hν P))
    (by
      rintro P Q ⟨u, v, hvu, huv, hu, hv⟩
      exact equivariantK0.of_eq_of_equivalent ⟨u, v, hvu, huv,
        Intertwines.scalarTwist (ρ := Q.rep) (π := P.rep) hu ν,
        Intertwines.scalarTwist (ρ := P.rep) (π := Q.rep) hv ν⟩)
    (fun P Q => by
      rw [← equivariantK0.of_sum]
      congr 1
      simp only [twistIdempotent, EquivariantIdempotent.sum]
      congr 1
      refine MonoidHom.ext fun g => ?_
      show ν g • (fromBlocks (P.rep g) 0 0 (Q.rep g)).submatrix _ _ =
        (fromBlocks (ν g • P.rep g) 0 0 (ν g • Q.rep g)).submatrix _ _
      ext i j
      rw [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp)

/-- The value on the class of an idempotent. -/
@[simp]
theorem twistClass_of (P : EquivariantIdempotent σ) :
    twistClass hν (equivariantK0.of P) = equivariantK0.of (twistIdempotent hν P) :=
  equivariantK0.lift_of _ _ _ P

/-- **Multiplication by a character commutes with the maps.** -/
theorem map_twistClass (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (σ g r) = τ g (f r))
    (x : equivariantK0 σ) :
    equivariantK0.map f hf (twistClass hν x) = twistClass hν (equivariantK0.map f hf x) :=
  DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.map f hf).comp (twistClass hν))
    (ψ := (twistClass hν).comp (equivariantK0.map f hf)) fun P => by
      simp only [AddMonoidHom.comp_apply, twistClass_of, equivariantK0.map, equivariantK0.lift_of]
      rfl) x

end Class

/-- Products commute with multiplication by a character in the second factor. -/
theorem k0Product_twistClass (hν : Continuous ν) {A B R : Type*} [Semiring A] [Algebra ℂ A]
    [Semiring B] [Algebra ℂ B] [Semiring R] [Algebra ℂ R] {σA : G →* (A →ₐ[ℂ] A)}
    {σB : G →* (B →ₐ[ℂ] B)} {σR : G →* (R →ₐ[ℂ] R)} {f : A →ₐ[ℂ] R} {g : B →ₐ[ℂ] R}
    (h : IsCommutingPair σA σB σR f g) (a : equivariantK0 σA) (b : equivariantK0 σB) :
    k0Product h a (twistClass hν b) = twistClass hν (k0Product h a b) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (k0Product h a).comp (twistClass hν)) (ψ := (twistClass hν).comp (k0Product h a))
    fun Q => ?_) b
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (k0Product h).flip (twistClass hν (equivariantK0.of Q)))
    (ψ := (twistClass hν).comp ((k0Product h).flip (equivariantK0.of Q))) fun P => ?_) a
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, twistClass_of, k0Product_of,
    tensorClass, idemClass]
  congr 1
  simp only [twistIdempotent, numbered]
  congr 1
  refine MonoidHom.ext fun x => Matrix.ext fun i j => ?_
  exact mul_left_comm _ _ _

/-- **The character of a class times a character is the product.** -/
theorem character_twistClass (hν : Continuous ν) (g : G)
    (x : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    equivariantK0.character g (twistClass hν x) = ν g * equivariantK0.character g x := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.character g).comp (twistClass hν))
    (ψ := (AddMonoidHom.mulLeft (ν g)).comp (equivariantK0.character g)) fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, twistClass_of, equivariantK0.character_of,
    AddMonoidHom.coe_mulLeft]
  show Matrix.trace ((ν g • P.rep g) * P.matrix) = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **The exterior product with the class of a character.** -/
theorem exteriorMul_charClass {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hν : Continuous ν)
    (b : equivariantK0 (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)) :
    exteriorMul X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) b (charClass ν hν) =
      twistClass hν b := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (exteriorMul X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id).flip (charClass ν hν))
    (ψ := twistClass hν) fun P => ?_) b
  have hP : Intertwines (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) P.rep P.rep
      P.matrix := P.equivariant
  rw [AddMonoidHom.flip_apply, twistClass_of, ← idemClass_matrix (twistIdempotent hν P),
    show equivariantK0.of P = idemClass _ P.rep P.continuous_rep P.matrix P.isIdempotentElem hP from
      (idemClass_matrix P).symm]
  unfold exteriorMul charClass repClass
  refine (k0Product_idemClass _ _ _ _ _ _ _).trans ?_
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  set a : Fin P.rank × Fin 1 ≃ Fin P.rank := Equiv.prodUnique _ _
  have hrep : ∀ g, tensorRep P.rep (diagRep fun _ : Fin 1 => ν) g =
      ((twistIdempotent hν P).rep g).submatrix a a := by
    intro g
    ext ⟨x, i⟩ ⟨y, j⟩
    obtain rfl := Subsingleton.elim i j
    simp [a, twistIdempotent, diagRep, mul_comm]
    rfl
  have hmat : tensorMatrix (scalarFun ℂ X) (constAlgHom (X := X)) P.matrix
      (1 : Matrix (Fin 1) (Fin 1) ℂ) = P.matrix.submatrix a a := by
    ext ⟨x, i⟩ ⟨y, j⟩ z
    obtain rfl := Subsingleton.elim i j
    simp [a]
  rw [hmat, funext hrep]
  exact idemEquiv_submatrix a P.isIdempotentElem (twistIdempotent hν P).equivariant

namespace AlgAction

variable {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {α : AlgAction G A} {β : AlgAction G B} (hν : Continuous ν)

/-- **A class of rank zero times a character.** -/
def twistK0 : α.k0 →+ α.k0 :=
  ((twistClass hν).comp α.k0.subtype).codRestrict α.k0 fun x => by
    show α.augmentation _ = 0
    rw [AddMonoidHom.comp_apply, augmentation, map_twistClass]
    exact (congrArg (twistClass hν) x.2).trans (map_zero _)

@[simp]
theorem coe_twistK0 (x : α.k0) :
    (twistK0 hν x : equivariantK0 α.unitAction) = twistClass hν (x : equivariantK0 α.unitAction) :=
  rfl

/-- Multiplication by a character commutes with the maps. -/
theorem k0Map_twistK0 (f : A →ₙₐ[ℂ] B) (hf : α.IsEquivariant β f) (x : α.k0) :
    k0Map f hf (twistK0 hν x) = twistK0 hν (k0Map f hf x) :=
  Subtype.ext (by
    simp only [coe_k0Map, coe_twistK0, unitK0Map, map_twistClass])

/-- Multiplication by a character commutes with the isomorphism of mutually inverse maps. -/
theorem k0Equiv_twistK0 (f : A →ₙₐ[ℂ] B) (g : B →ₙₐ[ℂ] A) (hf : α.IsEquivariant β f)
    (hg : β.IsEquivariant α g) (h₁ : ∀ a, g (f a) = a) (h₂ : ∀ b, f (g b) = b) (x : α.k0) :
    k0Equiv f g hf hg h₁ h₂ (twistK0 hν x) = twistK0 hν (k0Equiv f g hf hg h₁ h₂ x) :=
  k0Map_twistK0 hν f hf x

/-- Multiplication by a character commutes with the inverse of such an isomorphism. -/
theorem k0Equiv_symm_twistK0 (f : A →ₙₐ[ℂ] B) (g : B →ₙₐ[ℂ] A) (hf : α.IsEquivariant β f)
    (hg : β.IsEquivariant α g) (h₁ : ∀ a, g (f a) = a) (h₂ : ∀ b, f (g b) = b) (x : β.k0) :
    (k0Equiv f g hf hg h₁ h₂).symm (twistK0 hν x) =
      twistK0 hν ((k0Equiv f g hf hg h₁ h₂).symm x) :=
  k0Map_twistK0 hν g hg x

section Periodicity

variable [IsTopologicalGroup G] [CompleteSpace A]

omit [CompleteSpace A] in
/-- Multiplication by a character commutes with the product with the Bott element. -/
theorem bottHom_twistK0 (χ : G →ₜ* Circle) (x : α.k0) :
    α.bottHom χ (twistK0 hν x) = twistK0 hν (α.bottHom χ x) := by
  refine α.sectionsHom_injective (WeightLine χ) ?_
  rw [sectionsHom_bottHom]
  show _ = equivariantK0.map _ _ (twistClass hν _)
  rw [map_twistClass]
  refine (congrArg (bottMul χ α.l1Action α.continuous_l1Action) ?_).trans
    ((k0Product_twistClass hν _ _ _).trans
      (congrArg (twistClass hν) (α.sectionsHom_bottHom χ x).symm))
  exact map_twistClass hν _ _ _

/-- Multiplication by a character commutes with one step of periodicity. -/
theorem euclideanPeriodicity_twistK0 (j : ℕ)
    (x : (α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) :
    α.euclideanPeriodicity j (twistK0 hν x) = twistK0 hν (α.euclideanPeriodicity j x) := by
  have h := bottHom_twistK0 (α := α.zeroAtInfty (EuclideanSpace ℝ (Fin j))) hν
    (1 : G →ₜ* Circle) x
  exact ((α.euclideanPeriodicity_apply j _).trans
    (congrArg (k0Map (fromTrivialLine G A j) (α.isEquivariant_fromTrivialLine j)) h)).trans
    ((k0Map_twistK0 hν _ _ _).trans
      (congrArg (twistK0 hν) (α.euclideanPeriodicity_apply j x).symm))

/-- Multiplication by a character commutes with periodicity. -/
theorem k0EquivEuclideanEven_twistK0 :
    ∀ (k : ℕ) (x : α.k0), α.k0EquivEuclideanEven k (twistK0 hν x) =
      twistK0 hν (α.k0EquivEuclideanEven k x)
  | 0, x => by
    rw [k0EquivEuclideanEven]
    delta k0EquivEuclideanZero
    exact k0Equiv_symm_twistK0 hν _ _ _ _ _ _ x
  | k + 1, x => by
    rw [k0EquivEuclideanEven]
    simp only [AddEquiv.trans_apply]
    exact (congrArg (α.euclideanPeriodicity (2 * k))
      (k0EquivEuclideanEven_twistK0 k x)).trans (euclideanPeriodicity_twistK0 hν (2 * k) _)

end Periodicity

variable {I : Type*} [NonUnitalNormedRing I] [NormedSpace ℂ I] [IsScalarTower ℂ I I]
  [SMulCommClass ℂ I I] [CompleteSpace I] [CompleteSpace A] [CompleteSpace B]
  {η : AlgAction G I} {i : I →ₙₐ[ℂ] A} {p : A →ₙₐ[ℂ] B} [IsTopologicalGroup G] [CompactSpace G]

/-- Multiplication by a character commutes with the boundary. -/
theorem IsExtension.boundary_twistK0 (h : IsExtension η α β i p) (x : (β.zeroAtInfty ℝ).k0) :
    h.boundary (twistK0 hν x) = twistK0 hν (h.boundary x) := by
  refine h.bijective_k0Map_coneInl.1 ?_
  rw [h.k0Map_coneInl_boundary]
  exact ((k0Map_twistK0 hν _ _ _).trans
    ((congrArg (twistK0 hν) (h.k0Map_coneInl_boundary x).symm).trans
      (k0Map_twistK0 hν _ _ _).symm))

/-- **Multiplication by a character commutes with the boundaries in every degree.** -/
theorem IsExtension.suspendedBoundary_twistK0 (h : IsExtension η α β i p) (j : ℕ)
    (x : (β.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 1)))).k0) :
    h.suspendedBoundary j (twistK0 hν x) = twistK0 hν (h.suspendedBoundary j x) := by
  simp only [IsExtension.suspendedBoundary, AddMonoidHom.comp_apply]
  rw [← IsExtension.boundary_twistK0]
  refine congrArg h.zeroAtInfty.boundary ?_
  simp only [euclideanShift, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    AddEquiv.trans_apply, k0EquivHomeomorph, k0EquivCurry, k0Equiv_twistK0]

end AlgAction

end KTheory

end
