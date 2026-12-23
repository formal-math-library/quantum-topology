/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Action
import Canon.Lemmas.KTheory.Banach.Idempotents

/-!
# Classes of rank zero over an algebra without unit

An idempotent matrix over the algebra with a unit adjoined, fixed by a representation, gives the
class of rank zero that is its class minus the class of its scalar part.  Every element of
`K_0` of the algebra without unit is of this form, and such an element vanishes exactly when,
after adding a free module and a zero block, the idempotent is conjugate to its scalar part by
an invertible intertwiner with scalar part one.

## Main results

* `KTheory.AlgAction.relClass`: the class of rank zero of an idempotent.
* `KTheory.AlgAction.exists_eq_relClass`: every element is of this form.
* `KTheory.AlgAction.relClass_eq_zero_iff`: the criterion for the class to vanish.
* `KTheory.AlgAction.k0Map_relClass`: the image of such a class under an equivariant map.
-/

open Matrix

namespace KTheory

section Map

variable {G : Type*} [Group G] {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
  {σ : G →* (R →ₐ[ℂ] R)} {τ : G →* (S →ₐ[ℂ] S)}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- An equivariant map of algebras takes intertwiners to intertwiners. -/
theorem Intertwines.map_algHom {π : G → Matrix κ κ ℂ} {ρ : G → Matrix ι ι ℂ} {u : Matrix κ ι R}
    (hu : Intertwines σ π ρ u) (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (σ g r) = τ g (f r)) :
    Intertwines τ π ρ (u.map f) := fun g => by
  have h := congrArg (fun M : Matrix κ ι R => M.map f) (hu g)
  have h₁ : (u.map (σ g)).map f = (u.map f).map (τ g) := by
    ext i j
    simp [hf]
  have h₂ : ((π g).map (algebraMap ℂ R)).map f = (π g).map (algebraMap ℂ S) := by
    ext i j
    simp
  have h₃ : ((ρ g).map (algebraMap ℂ R)).map f = (ρ g).map (algebraMap ℂ S) := by
    ext i j
    simp
  simp only [Matrix.map_mul, h₁, h₂, h₃] at h
  exact h

omit [DecidableEq ι] [DecidableEq κ] in
/-- An equivariant map of algebras keeps the equivalence of idempotents. -/
theorem IdemEquiv.map_algHom {π : G → Matrix κ κ ℂ} {ρ : G → Matrix ι ι ℂ} {e : Matrix ι ι R}
    {d : Matrix κ κ R} (h : IdemEquiv σ ρ e π d) (f : R →ₐ[ℂ] S)
    (hf : ∀ g r, f (σ g r) = τ g (f r)) : IdemEquiv τ ρ (e.map f) π (d.map f) := by
  obtain ⟨u, v, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨u.map f, v.map f, by rw [← Matrix.map_mul, h₁], by rw [← Matrix.map_mul, h₂],
    h₃.map_algHom f hf, h₄.map_algHom f hf⟩

omit [DecidableEq ι] in
/-- An equivariant map of algebras takes idempotent matrices to idempotent matrices. -/
theorem isIdempotentElem_map_algHom {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (f : R →ₐ[ℂ] S) : IsIdempotentElem (e.map f) := by
  rw [IsIdempotentElem, ← Matrix.map_mul, he.eq]

variable [TopologicalSpace G]

/-- Idempotents with the same matrix have the same class. -/
theorem idemClass_of_eq {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e e' : Matrix ι ι R}
    (he : IsIdempotentElem e) (he' : IsIdempotentElem e') (heq : Intertwines σ ρ ρ e)
    (heq' : Intertwines σ ρ ρ e') (h : e = e') :
    idemClass σ ρ hρ e he heq = idemClass σ ρ hρ e' he' heq' := by
  subst h
  rfl

/-- The induced map takes the class of an idempotent matrix to the class of its image. -/
theorem map_idemClass {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e : Matrix ι ι R}
    (he : IsIdempotentElem e) (heq : Intertwines σ ρ ρ e) (f : R →ₐ[ℂ] S)
    (hf : ∀ g r, f (σ g r) = τ g (f r)) :
    equivariantK0.map f hf (idemClass σ ρ hρ e he heq) =
      idemClass τ ρ hρ (e.map f) (isIdempotentElem_map_algHom he f) (heq.map_algHom f hf) := by
  refine (equivariantK0.lift_of _ _ _ _).trans (congrArg equivariantK0.of ?_)
  simp [EquivariantIdempotent.map, numbered, ← submatrix_map]

end Map

section Conjugation

variable {G : Type*} [Group G] {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
  {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- Equivalent idempotents with one representation become conjugate after adding a zero block. -/
theorem exists_conj_of_idemEquiv {Q : G →* Matrix ι ι ℂ} {e d : Matrix ι ι R}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d) (heq : Intertwines σ Q Q e)
    (hdq : Intertwines σ Q Q d) (h : IdemEquiv σ Q e Q d) :
    ∃ w w' : Matrix (ι ⊕ ι) (ι ⊕ ι) R, Intertwines σ (blockRep Q Q) (blockRep Q Q) w ∧
      Intertwines σ (blockRep Q Q) (blockRep Q Q) w' ∧ w' * w = 1 ∧ w * w' = 1 ∧
      w * fromBlocks e 0 0 0 = fromBlocks d 0 0 0 * w := by
  obtain ⟨u₀, v₀, h₁, h₂, h₃, h₄⟩ := h
  let u := d * u₀ * e
  let v := e * v₀ * d
  have hvu : v * u = e := by
    calc e * v₀ * d * (d * u₀ * e) = e * v₀ * (d * d) * u₀ * e := by
          simp only [Matrix.mul_assoc]
      _ = e * (v₀ * u₀) * (v₀ * u₀) * e := by
          rw [hd.eq, ← h₂]; simp only [Matrix.mul_assoc]
      _ = e := by rw [h₁]; simp only [he.eq]
  have huv : u * v = d := by
    calc d * u₀ * e * (e * v₀ * d) = d * u₀ * (e * e) * v₀ * d := by
          simp only [Matrix.mul_assoc]
      _ = d * (u₀ * v₀) * (u₀ * v₀) * d := by
          rw [he.eq, ← h₁]; simp only [Matrix.mul_assoc]
      _ = d := by rw [h₂]; simp only [hd.eq]
  have hue : u * e = u := by simp only [u, Matrix.mul_assoc, he.eq]
  have hdu : d * u = u := by simp only [u, ← Matrix.mul_assoc, hd.eq]
  have hev : e * v = v := by simp only [v, ← Matrix.mul_assoc, he.eq]
  have hvd : v * d = v := by simp only [v, Matrix.mul_assoc, hd.eq]
  let W := fromBlocks (1 - e) v u (1 - d)
  let T : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks 0 1 1 0
  have hWq : Intertwines σ (blockRep Q Q) (blockRep Q Q) W :=
    heq.one_sub.fromBlocks ((heq.mul h₄).mul hdq) ((hdq.mul h₃).mul heq) hdq.one_sub
  have hTq : Intertwines σ (blockRep Q Q) (blockRep Q Q) T :=
    intertwines_zero.fromBlocks intertwines_one intertwines_one intertwines_zero
  have hWW : W * W = 1 := by
    rw [← fromBlocks_one, fromBlocks_multiply, hvu, huv]
    congr 1
    · rw [he.one_sub.eq, sub_add_cancel]
    · rw [sub_mul, mul_sub, one_mul, mul_one, hev, hvd]; abel
    · rw [mul_sub, sub_mul, one_mul, mul_one, hue, hdu]; abel
    · rw [hd.one_sub.eq, add_sub_cancel]
  have hTT : T * T = 1 := by simp [T, fromBlocks_multiply]
  refine ⟨T * W, W * T, hTq.mul hWq, hWq.mul hTq, ?_, ?_, ?_⟩
  · rw [← mul_assoc, mul_assoc W T T, hTT, mul_one, hWW]
  · rw [← mul_assoc, mul_assoc T W W, hWW, mul_one, hTT]
  · simp only [T, W, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      Matrix.mul_one, zero_add, add_zero, sub_mul, mul_sub, he.eq, hd.eq, hdu, hue, sub_self]

/-- The two bracketings of a block sum of three idempotents are equivalent. -/
theorem idemEquiv_assoc {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
    {θ : G →* Matrix μ μ ℂ} {e : Matrix ι ι R} {d : Matrix κ κ R} {s : Matrix μ μ R}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d) (hs : IsIdempotentElem s)
    (heq : Intertwines σ ρ ρ e) (hdq : Intertwines σ π π d) (hsq : Intertwines σ θ θ s) :
    IdemEquiv σ (blockRep ρ (blockRep π θ)) (fromBlocks e 0 0 (fromBlocks d 0 0 s))
      (blockRep (blockRep ρ π) θ) (fromBlocks (fromBlocks e 0 0 d) 0 0 s) := by
  have b := idemEquiv_submatrix (σ := σ) (Equiv.sumAssoc ι κ μ)
    (isIdempotentElem_fromBlocks he (isIdempotentElem_fromBlocks hd hs))
    (ρ := blockRep ρ (blockRep π θ))
    (heq.fromBlocks intertwines_zero intertwines_zero
      (hdq.fromBlocks intertwines_zero intertwines_zero hsq))
  have e₁ : (fromBlocks e 0 0 (fromBlocks d 0 0 s)).submatrix (Equiv.sumAssoc ι κ μ)
      (Equiv.sumAssoc ι κ μ) = fromBlocks (fromBlocks e 0 0 d) 0 0 s := by
    ext ((i | i) | i) ((j | j) | j) <;> simp
  have e₂ : (fun g => (blockRep ρ (blockRep π θ) g).submatrix (Equiv.sumAssoc ι κ μ)
      (Equiv.sumAssoc ι κ μ)) = ⇑(blockRep (blockRep ρ π) θ) := by
    funext g
    ext ((i | i) | i) ((j | j) | j) <;> simp
  rw [e₁, e₂] at b
  exact b

/-- A stable equivalence becomes an equivalence after adding a free module in place of the
summand. -/
theorem idemEquiv_free_of_sum {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
    {θ : G →* Matrix μ μ ℂ} {e : Matrix ι ι R} {d : Matrix κ κ R} {s : Matrix μ μ R}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d) (hs : IsIdempotentElem s)
    (heq : Intertwines σ ρ ρ e) (hdq : Intertwines σ π π d) (hsq : Intertwines σ θ θ s)
    (h : IdemEquiv σ (blockRep ρ θ) (fromBlocks e 0 0 s) (blockRep π θ) (fromBlocks d 0 0 s)) :
    IdemEquiv σ (blockRep ρ θ) (fromBlocks e 0 0 1) (blockRep π θ) (fromBlocks d 0 0 1) := by
  have hS : IdemEquiv σ θ 1 (blockRep θ θ) (fromBlocks s 0 0 (1 - s)) :=
    (idemEquiv_add_complement hs hsq).symm
  have he₁ := isIdempotentElem_fromBlocks he (IsIdempotentElem.one (M := Matrix μ μ R))
  have hd₁ := isIdempotentElem_fromBlocks hd (IsIdempotentElem.one (M := Matrix μ μ R))
  have he₂ := isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks he hs) hs.one_sub
  have hd₂ := isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks hd hs) hs.one_sub
  have a := ((IdemEquiv.refl he heq).fromBlocks hS).trans he₁ he₂ (idemEquiv_assoc he hs hs.one_sub heq hsq hsq.one_sub)
  have c := ((IdemEquiv.refl hd hdq).fromBlocks hS).trans hd₁ hd₂ (idemEquiv_assoc hd hs hs.one_sub hdq hsq hsq.one_sub)
  exact (a.trans he₁ hd₂ (h.fromBlocks (IdemEquiv.refl hs.one_sub hsq.one_sub))).trans he₁ hd₁
    c.symm

end Conjugation

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {α : AlgAction G A} {β : AlgAction G B}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The scalar part of a matrix over the algebra with a unit adjoined, as such a matrix. -/
noncomputable def scalarPart {m n : Type*} (e : Matrix m n (Unitization ℂ A)) :
    Matrix m n (Unitization ℂ A) :=
  (e.map (Unitization.fstHom ℂ A)).map (Algebra.ofId ℂ (Unitization ℂ A))

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The scalar part of a block matrix is the block matrix of the scalar parts. -/
theorem scalarPart_fromBlocks [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {m n k l : Type*}
    (a : Matrix m k (Unitization ℂ A)) (b : Matrix m l (Unitization ℂ A))
    (c : Matrix n k (Unitization ℂ A)) (d : Matrix n l (Unitization ℂ A)) :
    scalarPart (fromBlocks a b c d) =
      fromBlocks (scalarPart a) (scalarPart b) (scalarPart c) (scalarPart d) := by
  simp [scalarPart, fromBlocks_map]

omit [Fintype ι] in
/-- The scalar part of the identity matrix is the identity matrix. -/
theorem scalarPart_one : scalarPart (1 : Matrix ι ι (Unitization ℂ A)) = 1 := by
  simp [scalarPart, Matrix.map_one]

/-- The scalar part of zero is zero. -/
theorem scalarPart_zero {m n : Type*} :
    scalarPart (0 : Matrix m n (Unitization ℂ A)) = 0 := by
  simp [scalarPart]

omit [DecidableEq κ] in
/-- The scalar part is multiplicative. -/
theorem scalarPart_mul {m n : Type*} (a : Matrix m κ (Unitization ℂ A))
    (b : Matrix κ n (Unitization ℂ A)) : scalarPart (a * b) = scalarPart a * scalarPart b := by
  simp [scalarPart, Matrix.map_mul]

/-- Taking the scalar part twice changes nothing. -/
theorem scalarPart_scalarPart {m n : Type*} (a : Matrix m n (Unitization ℂ A)) :
    scalarPart (scalarPart a) = scalarPart a := by
  ext i j <;> simp [scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]

omit [Fintype ι] [DecidableEq ι] in
/-- An equivariant map keeps scalar parts. -/
theorem scalarPart_map_unitMap (f : A →ₙₐ[ℂ] B) (e : Matrix ι ι (Unitization ℂ A)) :
    scalarPart (e.map (unitMap f)) = (scalarPart e).map (unitMap f) := by
  ext i j <;> simp [scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]

/-- The constants with the trivial action map equivariantly to the algebra with a unit
adjoined. -/
theorem ofId_unitAction (g : G) (r : ℂ) :
    Algebra.ofId ℂ (Unitization ℂ A) ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g r) =
      α.unitAction g (Algebra.ofId ℂ (Unitization ℂ A) r) := by
  simp [Algebra.ofId_apply]

omit [DecidableEq ι] in
/-- The scalar part of an idempotent is idempotent. -/
theorem isIdempotentElem_scalarPart {e : Matrix ι ι (Unitization ℂ A)}
    (he : IsIdempotentElem e) : IsIdempotentElem (scalarPart e) :=
  isIdempotentElem_map_algHom (isIdempotentElem_map_algHom he _) _

omit [DecidableEq ι] [DecidableEq κ] in
/-- The scalar part of an intertwiner is an intertwiner. -/
theorem intertwines_scalarPart {π : G → Matrix κ κ ℂ} {ρ : G → Matrix ι ι ℂ}
    {u : Matrix κ ι (Unitization ℂ A)} (hu : Intertwines α.unitAction π ρ u) :
    Intertwines α.unitAction π ρ (scalarPart u) :=
  (hu.map_algHom (τ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) _ α.fstHom_unitAction).map_algHom _
    fun g r => α.ofId_unitAction g r

variable {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
  {e : Matrix ι ι (Unitization ℂ A)} {d : Matrix κ κ (Unitization ℂ A)}

/-- The class of rank zero of an idempotent matrix: its class minus that of its scalar part. -/
noncomputable def relClass (hρ : Continuous ρ) (he : IsIdempotentElem e)
    (heq : Intertwines α.unitAction ρ ρ e) : α.k0 :=
  ⟨idemClass α.unitAction ρ hρ e he heq - idemClass α.unitAction ρ hρ (scalarPart e)
      (isIdempotentElem_scalarPart he) (intertwines_scalarPart heq), by
    show α.augmentation _ = 0
    rw [augmentation, map_sub, map_idemClass, map_idemClass, sub_eq_zero]
    refine idemClass_congr _ _ _ _ _ _ ?_
    have h : (scalarPart e).map (Unitization.fstHom ℂ A) = e.map (Unitization.fstHom ℂ A) := by
      ext i j
      simp [scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
    rw [h]
    exact IdemEquiv.refl (isIdempotentElem_map_algHom he _)
      (heq.map_algHom _ α.fstHom_unitAction)⟩

/-- The value of the class of rank zero. -/
theorem coe_relClass (hρ : Continuous ρ) (he : IsIdempotentElem e)
    (heq : Intertwines α.unitAction ρ ρ e) :
    (relClass hρ he heq : equivariantK0 α.unitAction) =
      idemClass α.unitAction ρ hρ e he heq - idemClass α.unitAction ρ hρ (scalarPart e)
        (isIdempotentElem_scalarPart he) (intertwines_scalarPart heq) := rfl

/-- Equivalent idempotents have the same class of rank zero. -/
theorem relClass_congr (hρ : Continuous ρ) (hπ : Continuous π) (he : IsIdempotentElem e)
    (hd : IsIdempotentElem d) (heq : Intertwines α.unitAction ρ ρ e)
    (hdq : Intertwines α.unitAction π π d) (h : IdemEquiv α.unitAction ρ e π d) :
    relClass hρ he heq = relClass hπ hd hdq := by
  refine Subtype.ext ?_
  rw [coe_relClass, coe_relClass]
  congr 1
  · exact idemClass_congr _ _ _ _ _ _ h
  · exact idemClass_congr _ _ _ _ _ _
      ((h.map_algHom (τ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) _ α.fstHom_unitAction).map_algHom _
        fun g r => α.ofId_unitAction g r)

/-- The class of a block sum is the sum of the classes. -/
theorem relClass_fromBlocks (hρ : Continuous ρ) (hπ : Continuous π) (he : IsIdempotentElem e)
    (hd : IsIdempotentElem d) (heq : Intertwines α.unitAction ρ ρ e)
    (hdq : Intertwines α.unitAction π π d) :
    relClass (continuous_blockRep hρ hπ) (isIdempotentElem_fromBlocks he hd)
        (heq.fromBlocks intertwines_zero intertwines_zero hdq) =
      relClass hρ he heq + relClass hπ hd hdq := by
  refine Subtype.ext ?_
  have h : idemClass α.unitAction (blockRep ρ π) (continuous_blockRep hρ hπ)
      (scalarPart (fromBlocks e 0 0 d))
      (isIdempotentElem_scalarPart (isIdempotentElem_fromBlocks he hd))
      (intertwines_scalarPart (heq.fromBlocks intertwines_zero intertwines_zero hdq)) =
      idemClass α.unitAction ρ hρ (scalarPart e) (isIdempotentElem_scalarPart he)
          (intertwines_scalarPart heq) +
        idemClass α.unitAction π hπ (scalarPart d) (isIdempotentElem_scalarPart hd)
          (intertwines_scalarPart hdq) :=
    (idemClass_of_eq _ _ _ _ _ (by rw [scalarPart_fromBlocks, scalarPart_zero,
      scalarPart_zero])).trans (idemClass_fromBlocks hρ hπ _ _ _ _)
  rw [AddSubgroup.coe_add, coe_relClass, coe_relClass, coe_relClass, h,
    idemClass_fromBlocks hρ hπ he hd heq hdq]
  abel

/-- An idempotent with scalar entries has class zero. -/
theorem relClass_eq_zero_of_scalarPart_eq (hρ : Continuous ρ) (he : IsIdempotentElem e)
    (heq : Intertwines α.unitAction ρ ρ e) (h : scalarPart e = e) : relClass hρ he heq = 0 := by
  refine Subtype.ext ?_
  simp [coe_relClass, h]

/-- An equivariant map takes the class of an idempotent to the class of its image. -/
theorem k0Map_relClass (f : A →ₙₐ[ℂ] B) (hf : α.IsEquivariant β f) (hρ : Continuous ρ)
    (he : IsIdempotentElem e) (heq : Intertwines α.unitAction ρ ρ e) :
    k0Map f hf (relClass hρ he heq) =
      relClass hρ (isIdempotentElem_map_algHom he (unitMap f))
        (heq.map_algHom (unitMap f) hf.unitMap) := by
  refine Subtype.ext ?_
  rw [coe_k0Map, coe_relClass, coe_relClass, map_sub]
  exact congrArg₂ (· - ·) (map_idemClass hρ he heq (unitMap f) hf.unitMap)
    ((map_idemClass hρ _ _ (unitMap f) hf.unitMap).trans
      (idemClass_of_eq _ _ _ _ _ (scalarPart_map_unitMap f e).symm))

/-- Every element of `K_0` is the class of rank zero of an idempotent. -/
theorem exists_eq_relClass (x : α.k0) :
    ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (hρ : Continuous ρ)
      (e : Matrix (Fin n) (Fin n) (Unitization ℂ A)) (he : IsIdempotentElem e)
      (heq : Intertwines α.unitAction ρ ρ e), x = relClass hρ he heq := by
  obtain ⟨n, m, ρ, hρ, e, he, heq, π, hπ, hx⟩ :=
    exists_eq_idemClass_sub_free (x : equivariantK0 α.unitAction)
  have haug : α.augmentation (x : equivariantK0 α.unitAction) = 0 := x.2
  rw [hx, augmentation, map_sub, map_idemClass, map_idemClass, sub_eq_zero] at haug
  obtain ⟨S, hS⟩ := exists_sum_equivalent_of_eq (haug.trans (idemClass_of_eq hπ _
    IsIdempotentElem.one _ intertwines_one (Matrix.map_one _ (map_zero _) (map_one _))))
  let ι₀ := Algebra.ofId ℂ (Unitization ℂ A)
  let ε := Unitization.fstHom ℂ A
  have hι : ∀ (g : G) (r : ℂ), ι₀ ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g r) = α.unitAction g (ι₀ r) :=
    fun g r => α.ofId_unitAction g r
  have hs : IsIdempotentElem (S.matrix.map ι₀) :=
    isIdempotentElem_map_algHom S.isIdempotentElem _
  have hsq : Intertwines α.unitAction S.rep S.rep (S.matrix.map ι₀) :=
    Intertwines.map_algHom S.equivariant ι₀ hι
  have hce : IsIdempotentElem (e.map ε) := isIdempotentElem_map_algHom he _
  have hceq : Intertwines (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ρ ρ (e.map ε) :=
    heq.map_algHom ε α.fstHom_unitAction
  -- the stable equivalence of the scalar parts, moved to the original index types
  have h₁ : IdemEquiv (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (blockRep ρ S.rep)
      (fromBlocks (e.map ε) 0 0 S.matrix) (blockRep π S.rep) (fromBlocks 1 0 0 S.matrix) := by
    have a := (idemEquiv_numbered (σ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) hρ hce hceq).fromBlocks
      (IdemEquiv.refl S.isIdempotentElem S.equivariant)
    have b := (idemEquiv_numbered (σ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) hπ IsIdempotentElem.one
      intertwines_one).fromBlocks (IdemEquiv.refl S.isIdempotentElem S.equivariant)
    refine (a.trans (isIdempotentElem_fromBlocks hce S.isIdempotentElem)
      (isIdempotentElem_fromBlocks (numbered _ _ _ _ _ _).isIdempotentElem S.isIdempotentElem)
      ?_).trans (isIdempotentElem_fromBlocks hce S.isIdempotentElem)
      (isIdempotentElem_fromBlocks IsIdempotentElem.one S.isIdempotentElem) b.symm
    exact hS
  obtain ⟨N, e', hN⟩ : ∃ (N : EquivariantIdempotent α.unitAction)
      (e' : _), e' = N.matrix ∧ N = numbered α.unitAction (blockRep ρ S.rep)
        (continuous_blockRep hρ S.continuous_rep) (fromBlocks e 0 0 (S.matrix.map ι₀))
        (isIdempotentElem_fromBlocks he hs)
        (heq.fromBlocks intertwines_zero intertwines_zero hsq) := ⟨_, _, rfl, rfl⟩
  refine ⟨_, N.rep, N.continuous_rep, N.matrix, N.isIdempotentElem, N.equivariant, ?_⟩
  have key : relClass N.continuous_rep N.isIdempotentElem N.equivariant =
      relClass (continuous_blockRep hρ S.continuous_rep) (isIdempotentElem_fromBlocks he hs)
        (heq.fromBlocks intertwines_zero intertwines_zero hsq) := by
    obtain rfl := hN.2
    exact (relClass_congr _ _ _ _ _ _ (idemEquiv_numbered _ _ _ _)).symm
  rw [key]
  refine Subtype.ext ?_
  rw [hx, coe_relClass, idemClass_fromBlocks hρ S.continuous_rep he hs heq hsq]
  have hsp : scalarPart (fromBlocks e 0 0 (S.matrix.map ι₀)) =
      (fromBlocks (e.map ε) 0 0 S.matrix).map ι₀ := by
    rw [scalarPart_fromBlocks, fromBlocks_map, scalarPart_zero, scalarPart_zero]
    simp only [Matrix.map_zero _ (map_zero ι₀)]
    congr 1
  have h₂ : idemClass α.unitAction (blockRep ρ S.rep) (continuous_blockRep hρ S.continuous_rep)
        (scalarPart (fromBlocks e 0 0 (S.matrix.map ι₀)))
        (isIdempotentElem_scalarPart (isIdempotentElem_fromBlocks he hs))
        (intertwines_scalarPart (heq.fromBlocks intertwines_zero intertwines_zero hsq)) =
      idemClass α.unitAction π hπ 1 IsIdempotentElem.one intertwines_one +
        idemClass α.unitAction S.rep S.continuous_rep (S.matrix.map ι₀) hs hsq := by
    rw [← idemClass_fromBlocks hπ S.continuous_rep IsIdempotentElem.one hs intertwines_one hsq]
    refine idemClass_congr _ _ _ _ _ _ ?_
    have := h₁.map_algHom ι₀ hι
    rw [fromBlocks_map (f := ι₀) (1 : Matrix (Fin m) (Fin m) ℂ)] at this
    simpa [hsp, Matrix.map_zero _ (map_zero ι₀)] using this
  rw [h₂]
  abel

/-- A zero block and a free summand do not change the class of rank zero. -/
theorem relClass_pad {m : ℕ} {θ : G →* Matrix (Fin m) (Fin m) ℂ} (hρ : Continuous ρ)
    (hθ : Continuous θ) (he : IsIdempotentElem e) (heq : Intertwines α.unitAction ρ ρ e) :
    relClass (continuous_blockRep (continuous_blockRep hρ hθ) (continuous_blockRep hρ hθ))
        (isIdempotentElem_fromBlocks
          (isIdempotentElem_fromBlocks he (IsIdempotentElem.one
            (M := Matrix (Fin m) (Fin m) (Unitization ℂ A))))
          (IsIdempotentElem.zero (M₀ := Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) (Unitization ℂ A))))
        ((heq.fromBlocks intertwines_zero intertwines_zero intertwines_one).fromBlocks
          intertwines_zero intertwines_zero intertwines_zero) =
      relClass hρ he heq := by
  have z₁ : relClass (α := α) hθ (IsIdempotentElem.one
      (M := Matrix (Fin m) (Fin m) (Unitization ℂ A))) (intertwines_one (ρ := θ)) = 0 :=
    relClass_eq_zero_of_scalarPart_eq _ _ _ scalarPart_one
  have z₂ : relClass (α := α) (continuous_blockRep hρ hθ) (IsIdempotentElem.zero
      (M₀ := Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) (Unitization ℂ A)))
      (intertwines_zero (π := blockRep ρ θ) (ρ := blockRep ρ θ)) = 0 :=
    relClass_eq_zero_of_scalarPart_eq _ _ _ scalarPart_zero
  have h₁ := isIdempotentElem_fromBlocks he
    (IsIdempotentElem.one (M := Matrix (Fin m) (Fin m) (Unitization ℂ A)))
  have q₁ : Intertwines α.unitAction (blockRep ρ θ) (blockRep ρ θ)
      (fromBlocks e 0 0 (1 : Matrix (Fin m) (Fin m) (Unitization ℂ A))) :=
    heq.fromBlocks intertwines_zero intertwines_zero intertwines_one
  have q₂ : Intertwines α.unitAction (blockRep ρ θ) (blockRep ρ θ)
      (0 : Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) (Unitization ℂ A)) := intertwines_zero
  have h₀ := IsIdempotentElem.zero (M₀ := Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) (Unitization ℂ A))
  have hc := continuous_blockRep hρ hθ
  refine (relClass_fromBlocks (e := fromBlocks e 0 0 1) (d := 0) hc hc h₁ h₀ q₁ q₂).trans ?_
  refine (congrArg₂ (· + ·) (relClass_fromBlocks (e := e) (d := 1) hρ hθ he IsIdempotentElem.one
    heq intertwines_one) z₂).trans ?_
  rw [z₁, add_zero, add_zero]

/-- An idempotent conjugate to its scalar part, after padding, has class zero. -/
theorem relClass_eq_zero_of_conj {m : ℕ} {θ : G →* Matrix (Fin m) (Fin m) ℂ}
    (hρ : Continuous ρ) (hθ : Continuous θ) (he : IsIdempotentElem e)
    (heq : Intertwines α.unitAction ρ ρ e)
    {w w' : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) (Unitization ℂ A)}
    (hw : Intertwines α.unitAction (blockRep (blockRep ρ θ) (blockRep ρ θ))
      (blockRep (blockRep ρ θ) (blockRep ρ θ)) w)
    (hw' : Intertwines α.unitAction (blockRep (blockRep ρ θ) (blockRep ρ θ))
      (blockRep (blockRep ρ θ) (blockRep ρ θ)) w')
    (h₁ : w' * w = 1) (h₂ : w * w' = 1)
    (hconj : w * fromBlocks (fromBlocks e 0 0 1) 0 0 0 =
      scalarPart (fromBlocks (fromBlocks e 0 0 1) 0 0 0) * w) :
    relClass hρ he heq = 0 := by
  have h₁₁ := isIdempotentElem_fromBlocks
    (isIdempotentElem_fromBlocks he (IsIdempotentElem.one
      (M := Matrix (Fin m) (Fin m) (Unitization ℂ A))))
    (IsIdempotentElem.zero (M₀ := Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) (Unitization ℂ A)))
  have hq₁ : Intertwines α.unitAction (blockRep (blockRep ρ θ) (blockRep ρ θ))
      (blockRep (blockRep ρ θ) (blockRep ρ θ)) (fromBlocks (fromBlocks e 0 0 1) 0 0 0) :=
    (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one).fromBlocks
      intertwines_zero intertwines_zero intertwines_zero
  have hc := continuous_blockRep (continuous_blockRep hρ hθ) (continuous_blockRep hρ hθ)
  rw [← relClass_pad hρ hθ he heq,
    relClass_congr hc hc h₁₁ (isIdempotentElem_scalarPart h₁₁) hq₁
      (intertwines_scalarPart hq₁) (IdemEquiv.of_conj hw hw' h₁ h₂ h₁₁ hq₁ hconj)]
  exact relClass_eq_zero_of_scalarPart_eq _ _ _ (scalarPart_scalarPart _)

/-- The class of rank zero of an idempotent vanishes exactly when, after adding a free module and
a zero block, an invertible intertwiner with scalar part one conjugates it to its scalar part. -/
theorem relClass_eq_zero_iff (hρ : Continuous ρ) (he : IsIdempotentElem e)
    (heq : Intertwines α.unitAction ρ ρ e) :
    relClass hρ he heq = 0 ↔
      ∃ (m : ℕ) (θ : G →* Matrix (Fin m) (Fin m) ℂ) (_ : Continuous θ)
        (w w' : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m))
          (Unitization ℂ A)),
        Intertwines α.unitAction (blockRep (blockRep ρ θ) (blockRep ρ θ))
          (blockRep (blockRep ρ θ) (blockRep ρ θ)) w ∧
        Intertwines α.unitAction (blockRep (blockRep ρ θ) (blockRep ρ θ))
          (blockRep (blockRep ρ θ) (blockRep ρ θ)) w' ∧
        w' * w = 1 ∧ w * w' = 1 ∧ scalarPart w = 1 ∧
        w * fromBlocks (fromBlocks e 0 0 1) 0 0 0 =
          scalarPart (fromBlocks (fromBlocks e 0 0 1) 0 0 0) * w := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    rw [coe_relClass, ZeroMemClass.coe_zero, sub_eq_zero] at h'
    obtain ⟨S, hS⟩ := exists_sum_equivalent_of_eq h'
    refine ⟨S.rank, S.rep, S.continuous_rep, ?_⟩
    have hN : ∀ {d : Matrix ι ι (Unitization ℂ A)} (hd : IsIdempotentElem d)
        (hdq : Intertwines α.unitAction ρ ρ d),
        IdemEquiv α.unitAction (blockRep ρ S.rep) (fromBlocks d 0 0 S.matrix)
          (blockRep (numbered α.unitAction ρ hρ d hd hdq).rep S.rep)
          (fromBlocks (numbered α.unitAction ρ hρ d hd hdq).matrix 0 0 S.matrix) := fun hd hdq =>
      (idemEquiv_numbered α.unitAction hρ hd hdq).fromBlocks
        (IdemEquiv.refl S.isIdempotentElem S.equivariant)
    have hp := isIdempotentElem_scalarPart he
    have hpq := intertwines_scalarPart heq
    have hst : IdemEquiv α.unitAction (blockRep ρ S.rep) (fromBlocks e 0 0 S.matrix)
        (blockRep ρ S.rep) (fromBlocks (scalarPart e) 0 0 S.matrix) :=
      ((hN he heq).trans (isIdempotentElem_fromBlocks he S.isIdempotentElem)
        (isIdempotentElem_fromBlocks (numbered α.unitAction ρ hρ _ hp hpq).isIdempotentElem
          S.isIdempotentElem) hS).trans (isIdempotentElem_fromBlocks he S.isIdempotentElem)
        (isIdempotentElem_fromBlocks hp S.isIdempotentElem) (hN hp hpq).symm
    obtain ⟨w₀, w₀', hw₀, hw₀', k₁, k₂, hconj⟩ := exists_conj_of_idemEquiv
      (isIdempotentElem_fromBlocks he IsIdempotentElem.one)
      (isIdempotentElem_fromBlocks hp IsIdempotentElem.one)
      (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one)
      (hpq.fromBlocks intertwines_zero intertwines_zero intertwines_one)
      (idemEquiv_free_of_sum he hp S.isIdempotentElem heq hpq S.equivariant hst)
    set E := fromBlocks (fromBlocks e 0 0 (1 : Matrix (Fin S.rank) (Fin S.rank) (Unitization ℂ A)))
      0 0 (0 : Matrix (ι ⊕ Fin S.rank) (ι ⊕ Fin S.rank) (Unitization ℂ A)) with hE
    have hconj' : w₀ * E = scalarPart E * w₀ := by
      rw [hconj]
      simp only [hE, scalarPart_fromBlocks, scalarPart_zero, scalarPart_one]
    have c₁ : scalarPart w₀' * scalarPart w₀ = 1 := by rw [← scalarPart_mul, k₁, scalarPart_one]
    have c₂ : scalarPart w₀ * scalarPart w₀' = 1 := by rw [← scalarPart_mul, k₂, scalarPart_one]
    have hcomm : scalarPart w₀ * scalarPart E = scalarPart E * scalarPart w₀ := by
      rw [← scalarPart_mul, hconj', scalarPart_mul, scalarPart_scalarPart]
    have hinv : scalarPart w₀' * scalarPart E = scalarPart E * scalarPart w₀' := by
      calc scalarPart w₀' * scalarPart E
          = scalarPart w₀' * scalarPart E * (scalarPart w₀ * scalarPart w₀') := by
            rw [c₂, mul_one]
        _ = scalarPart w₀' * (scalarPart E * scalarPart w₀) * scalarPart w₀' := by
            simp only [mul_assoc]
        _ = scalarPart E * scalarPart w₀' := by
            rw [← hcomm, ← mul_assoc, c₁, one_mul]
    refine ⟨scalarPart w₀' * w₀, w₀' * scalarPart w₀, (intertwines_scalarPart hw₀').mul hw₀,
      hw₀'.mul (intertwines_scalarPart hw₀), ?_, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc (scalarPart w₀), c₂, one_mul, k₁]
    · rw [mul_assoc, ← mul_assoc w₀, k₂, one_mul, c₁]
    · rw [scalarPart_mul, scalarPart_scalarPart, c₁]
    · rw [mul_assoc, hconj', ← mul_assoc, hinv, mul_assoc]
  · rintro ⟨m, θ, hθ, w, w', hw, hw', h₁, h₂, -, hconj⟩
    exact relClass_eq_zero_of_conj hρ hθ he heq hw hw' h₁ h₂ hconj

end AlgAction

end KTheory
