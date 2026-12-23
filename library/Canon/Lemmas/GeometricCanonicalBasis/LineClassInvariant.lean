import Canon.Lemmas.GeometricCanonicalBasis.ContractibleMorphism
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Isomorphic lines have the same class

Lines that can be deformed into each other along an affine line have the same class, and isomorphic
lines in a free module can be deformed into each other in the sum of two copies of this module. So
classes of the lines in the sum of two copies give classes of the lines in the first copy that only
depend on the isomorphism classes of the lines.

## Main results

* `LineClass.cls_eq_of_isDeformation`: the class of a deformed line.
* `LineClass.exists_isNontrivial_isInvariant`: classes that do not change under isomorphisms.
-/

universe u

open CategoryTheory AlgebraicGeometry Matrix

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Matrices

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- Two embeddings of a vector space into another one, each with a complement, are conjugate. -/
theorem exists_mul_eq_and_mul_eq [DecidableEq n] {K : Type*} [Field K] {v v' : Matrix m n K}
    {w w' : Matrix n m K} (h : w * v = 1) (h' : w' * v' = 1) :
    ∃ P Q : Matrix m m K, Q * P = 1 ∧ P * v = v' ∧ w * Q = w' := by
  have key {v : Matrix m n K} {w : Matrix n m K} (h : w * v = 1) :
      ∃ e : ((n → K) × w.mulVecLin.ker) ≃ₗ[K] (m → K), (∀ a, e (a, 0) = v.mulVec a) ∧
        ∀ a, w.mulVec (e a) = a.1 := by
    have hw (a : n → K) : w.mulVec (v.mulVec a) = a := by
      rw [mulVec_mulVec, h, one_mulVec]
    have hk (b : w.mulVecLin.ker) : w.mulVec b = 0 := b.2
    let e : ((n → K) × w.mulVecLin.ker) ≃ₗ[K] (m → K) :=
      { v.mulVecLin.coprod w.mulVecLin.ker.subtype with
        invFun x := (w.mulVec x, ⟨x - v.mulVec (w.mulVec x), by
          rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hw, sub_self]⟩)
        left_inv a := by
          refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [mulVec_add, hw, hk, -mulVec_mulVec]
        right_inv x := by simp [-mulVec_mulVec] }
    exact ⟨e, fun a => by simp [e], fun a => by simp [e, mulVec_add, hw, hk, -mulVec_mulVec]⟩
  obtain ⟨e, he₁, he₂⟩ := key h
  obtain ⟨e', he₁', he₂'⟩ := key h'
  have hk : Module.finrank K w.mulVecLin.ker = Module.finrank K w'.mulVecLin.ker := by
    simpa using e.finrank_eq.trans e'.finrank_eq.symm
  let E := e.symm ≪≫ₗ (LinearEquiv.prodCongr (.refl K _) (LinearEquiv.ofFinrankEq _ _ hk)) ≪≫ₗ e'
  refine ⟨E.toLinearMap.toMatrix', E.symm.toLinearMap.toMatrix', ?_,
    toLin'.injective (LinearMap.ext fun a => ?_), toLin'.injective (LinearMap.ext fun a => ?_)⟩
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [toLin'_mul, toLin'_toMatrix', LinearMap.comp_apply, toLin'_apply, toLin'_apply, ← he₁,
      ← he₁']
    simp [E]
  · obtain ⟨a, rfl⟩ := e'.surjective a
    rw [toLin'_mul, toLin'_toMatrix', LinearMap.comp_apply, toLin'_apply, toLin'_apply, he₂']
    simp [E, he₂]

variable {R : Type*} [CommRing R]

/-- Deformations of lines carry over to a free module that contains the given one as a summand. -/
theorem IsDeformation.mul_mul {e e' : Matrix m m R} (h : IsDeformation e e') {P : Matrix n m R}
    {Q : Matrix m n R} (hQP : Q * P = 1) : IsDeformation (P * e * Q) (P * e' * Q) := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  have key (x : R) : (P.map Polynomial.C * E * Q.map Polynomial.C).map (Polynomial.evalRingHom x) =
      P * E.map (Polynomial.evalRingHom x) * Q := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 2 <;> ext a b <;> simp
  refine ⟨P.map Polynomial.C * E * Q.map Polynomial.C, hE.of_mul_eq ?_, key 0, key 1⟩
  rw [Matrix.mul_assoc, ← Matrix.map_mul, hQP]
  simp

/-- A line in the first summand of a sum of two free modules. -/
theorem IsLine.fromBlocks {f : Matrix m m R} (hf : IsLine f) :
    IsLine (fromBlocks f 0 0 0 : Matrix (m ⊕ n) (m ⊕ n) R) := by
  have h := hf.of_mul_eq (p := m ⊕ n) (g := fromRows 1 0) (h := fromCols 1 0)
    (by simp [fromCols_mul_fromRows])
  rw [fromRows_mul, fromRows_mul_fromCols] at h
  simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero] using h

end Matrices

namespace LineClass

open AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {T T' : Scheme.{u}} (t : T ⟶ Spec (.of k))
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The constant functions on a scheme over `k`. -/
noncomputable def scalar : k →+* Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom

/-- Constant functions are pulled back to constant functions. -/
theorem scalar_comp (g : T' ⟶ T) : scalar (g ≫ t) = g.appTop.hom.comp (scalar t) := by
  rw [scalar, Scheme.Hom.comp_appTop]
  rfl

/-- A left inverse of a matrix over `k` stays one for the matrices of constant functions. -/
theorem map_scalar_mul_map_scalar [DecidableEq ι] {P Q : Matrix ι ι k} (h : Q * P = 1) :
    Q.map (scalar t) * P.map (scalar t) = 1 := by
  rw [← Matrix.map_mul, h]
  simp

/-- The classes of the lines in the image of the first summand under a constant automorphism. -/
noncomputable def inner [DecidableEq ι] [DecidableEq κ] (c : LineClass ℓ k (ι ⊕ κ))
    {P Q : Matrix (ι ⊕ κ) (ι ⊕ κ) k} (h : Q * P = 1) : LineClass ℓ k ι where
  cls t f := c.cls t (P.map (scalar t) * fromBlocks f 0 0 0 * Q.map (scalar t))
  pullbackClass_cls g t f hf := by
    rw [c.pullbackClass_cls]
    · rw [Matrix.map_mul, Matrix.map_mul, fromBlocks_map, scalar_comp]
      simp
    · refine hf.fromBlocks.of_mul_eq ?_
      rw [Matrix.mul_assoc, map_scalar_mul_map_scalar t h, Matrix.mul_one]

variable [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)

include hℓ

/-- Lines that can be deformed into each other have the same class. -/
theorem cls_eq_of_isDeformation (c : LineClass ℓ k ι) {e e' : Matrix ι ι Γ(T, ⊤)}
    (h : IsDeformation e e') : c.cls t e = c.cls t e' := by
  obtain ⟨E, hE, rfl, rfl⟩ := h
  let p := 𝔸(PUnit.{u + 1}; T) ↘ T
  let φ : Polynomial Γ(T, ⊤) →+* Γ(𝔸(PUnit.{u + 1}; T), ⊤) :=
    Polynomial.eval₂RingHom p.appTop.hom (AffineSpace.coord T PUnit.unit)
  let s (x : Γ(T, ⊤)) : T ⟶ 𝔸(PUnit.{u + 1}; T) := AffineSpace.homOfVector (𝟙 T) fun _ => x
  have hs (x : Γ(T, ⊤)) : s x ≫ p = 𝟙 T := AffineSpace.homOfVector_over _ _
  have hφ (x : Γ(T, ⊤)) : (s x).appTop.hom.comp φ = Polynomial.evalRingHom x := by
    refine Polynomial.ringHom_ext (fun r => ?_) (by simp [φ, s])
    have h := congrArg (fun f => f.appTop.hom r) (hs x)
    rw [Scheme.Hom.comp_appTop] at h
    simpa [φ] using h
  have h (x : Γ(T, ⊤)) : c.cls t (E.map (Polynomial.evalRingHom x)) =
      pullbackClass (s x) (c.cls (p ≫ t) (E.map φ)) := by
    rw [c.pullbackClass_cls _ _ (hE.map φ), ← hφ x, reassoc_of% hs]
    rfl
  have := isIso_constantUnit_line hℓ t
  rw [h, h]
  exact pullbackClass_eq_of_comp_eq_id (hs _) (hs _) _

/-- The classes of the lines in the first summand only depend on the isomorphism classes of the
lines. -/
theorem isInvariant_inner [DecidableEq ι] (c : LineClass ℓ k (ι ⊕ ι))
    {P Q : Matrix (ι ⊕ ι) (ι ⊕ ι) k} (h : Q * P = 1) : (c.inner h).IsInvariant := by
  intro T t f g g' hf e
  have key {e e' : Matrix (ι ⊕ ι) (ι ⊕ ι) Γ(T, ⊤)} (he : Relation.TransGen IsDeformation e e') :
      c.cls t (P.map (scalar t) * e * Q.map (scalar t)) =
        c.cls t (P.map (scalar t) * e' * Q.map (scalar t)) := by
    have hQP := map_scalar_mul_map_scalar t h
    induction he with
    | single he => exact c.cls_eq_of_isDeformation t hℓ (he.mul_mul hQP)
    | tail _ he ih => exact ih.trans (c.cls_eq_of_isDeformation t hℓ (he.mul_mul hQP))
  have h₁ := key (hf.transGen_isDeformation e)
  have h₂ := key ((hf.of_mul_eq e).transGen_isDeformation (g := 1) (h := 1) (by simp))
  rw [Matrix.one_mul, Matrix.mul_one] at h₂
  exact h₂.trans h₁.symm

/-- There are classes of lines that do not vanish and that only depend on the isomorphism classes of
the lines. -/
theorem exists_isNontrivial_isInvariant {N : ℕ} (hN : 2 ≤ N)
    (h : ∃ c : LineClass ℓ k (Fin N ⊕ Fin N), c.IsNontrivial) :
    ∃ c : LineClass ℓ k (Fin N), c.IsNontrivial ∧ c.IsInvariant := by
  obtain ⟨c, T, t, g, v, w, hg, hwv, hc⟩ := h
  let v₁ : Matrix (Fin N) (Fin 2) k := submatrix 1 id (Fin.castLE hN)
  let w₁ : Matrix (Fin 2) (Fin N) k := submatrix 1 (Fin.castLE hN) id
  have h₁ : w₁ * v₁ = 1 := by
    rw [← submatrix_mul 1 1 _ id _ Function.bijective_id, Matrix.one_mul,
      submatrix_one _ (Fin.castLE_injective hN)]
  obtain ⟨P, Q, hQP, rfl, rfl⟩ := exists_mul_eq_and_mul_eq (v := fromRows v₁ 0)
    (w := fromCols w₁ 0) (by simp [fromCols_mul_fromRows, h₁]) hwv
  refine ⟨c.inner hQP, ⟨T, t, g, v₁, w₁, hg, h₁, fun h => hc (Eq.trans ?_ h)⟩,
    isInvariant_inner hℓ c hQP⟩
  have h₂ : fromBlocks (v₁.map (scalar t) * g * w₁.map (scalar t)) 0 0 0 =
      (fromRows v₁ (0 : Matrix (Fin N) _ k)).map (scalar t) * g *
        (fromCols w₁ (0 : Matrix _ (Fin N) k)).map (scalar t) := by
    rw [fromRows_map, fromCols_map, fromRows_mul, fromRows_mul_fromCols]
    simp
  refine congrArg (c.cls t) (Eq.trans ?_
    (congrArg (P.map (scalar t) * · * Q.map (scalar t)) h₂.symm))
  rw [Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]
  rfl

end LineClass

end ComparisonTheorems.GeometricCanonicalBasis
