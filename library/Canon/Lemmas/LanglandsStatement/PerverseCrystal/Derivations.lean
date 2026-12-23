import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.AffinePoints
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations and the homology of crystals on affine space

Let `D` be a derivation of an algebra `A`.  The maps `a ↦ a` and `a ↦ a + D(a) ε` to the dual
numbers of `A` have the same reduction, so that a crystal has the same base change along both.
Hence the annihilator of its homology is closed under derivations.

## Main results

* `LinearMap.IsSemilinearBaseChange.smul_eq_zero_of_eq_add`: the argument for modules.
* `DerivedGeometry.smul_homology_eq_zero`: crystals on affine space.
-/

universe u

open CategoryTheory CommDGAlgCat Opposite Simplicial TensorProduct

noncomputable section

namespace LinearMap.IsSemilinearBaseChange

variable {R M S N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S]
  [AddCommGroup N] [Module S N] {φ ψ : R →+* S} {g : M →ₛₗ[φ] N} {h : M →ₛₗ[ψ] N}

/-- What kills a module kills its base change. -/
theorem smul_eq_zero (hg : g.IsSemilinearBaseChange) {r : R} (hr : ∀ m : M, r • m = 0) (x : N) :
    φ r • x = 0 := by
  let := φ.toAlgebra
  obtain ⟨t, rfl⟩ := ((isSemilinearBaseChange_iff g).1 hg).2 x
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul s m => rw [tensorLift_tmul, smul_comm, ← g.map_smulₛₗ, hr, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, smul_add, hx, hy, add_zero]

/-- An element with a coefficient equal to one kills no images of elements of the module. -/
theorem eq_zero_of_smul_eq_zero (hg : g.IsSemilinearBaseChange) {e : S} (l : S →+ R)
    (hl : ∀ r s, l (φ r * s) = r * l s) (he : l e = 1) {m : M} (hm : e • g m = 0) : m = 0 := by
  let := φ.toAlgebra
  have h₀ : e ⊗ₜ[R] m = 0 := ((isSemilinearBaseChange_iff g).1 hg).1
    ((tensorLift_tmul g e m).trans (hm.trans (map_zero _).symm))
  let l' : S →ₗ[R] R := { toFun := l, map_add' := map_add l, map_smul' := hl }
  have h₁ := congrArg (fun t => TensorProduct.lid R M (l'.rTensor M t)) h₀
  rw [map_zero, map_zero, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h₁
  rwa [show l' e = 1 from he, one_smul] at h₁

/-- If two maps that differ at `r` by a multiple `e r'` of an element `e` with a coefficient equal
to one have the same base change, then `r'` kills the module when `r` does. -/
theorem smul_eq_zero_of_eq_add (hg : g.IsSemilinearBaseChange) (hh : h.IsSemilinearBaseChange)
    {e : S} (l : S →+ R) (hl : ∀ r s, l (φ r * s) = r * l s) (he : l e = 1) {r r' : R}
    (hr : ψ r = φ r + e * φ r') (h₀ : ∀ m : M, r • m = 0) (m : M) : r' • m = 0 := by
  refine hg.eq_zero_of_smul_eq_zero l hl he ?_
  have h₁ := hh.smul_eq_zero h₀ (g m)
  rw [hr, add_smul, hg.smul_eq_zero h₀, zero_add] at h₁
  rw [g.map_smulₛₗ, smul_smul, h₁]

end LinearMap.IsSemilinearBaseChange

namespace Derivation

open TrivSqZeroExt

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (D : Derivation k A A)

/-- The map `a + b ε ↦ a + (b + D a) ε` of the dual numbers. -/
def shear : TrivSqZeroExt A A →ₐ[k] TrivSqZeroExt A A where
  toFun x := inl x.fst + inr (x.snd + D x.fst)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp
      ring
  commutes' r := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem shear_comp_neg : D.shear.comp (-D).shear = AlgHom.id k _ :=
  AlgHom.ext fun x => by ext <;> simp [shear]

/-- It is invertible. -/
def shearEquiv : TrivSqZeroExt A A ≃ₐ[k] TrivSqZeroExt A A :=
  AlgEquiv.ofAlgHom D.shear (-D).shear D.shear_comp_neg (by simpa using (-D).shear_comp_neg)

theorem shear_inl (a : A) :
    D.shear (inl a) = inl a + inr 1 * (inl (D a) : TrivSqZeroExt A A) := by
  ext <;> simp [shear]

omit [Algebra k A] in
theorem snd_inl_mul (a : A) (x : TrivSqZeroExt A A) : (inl a * x).snd = a * x.snd := by
  simp

variable (k A) in
/-- The dual numbers are flat. -/
theorem flat_inl : (inlAlgHom k A A).toRingHom.Flat := by
  have h : (inlAlgHom k A A).toRingHom = algebraMap A (TrivSqZeroExt A A) :=
    RingHom.ext fun _ => rfl
  rw [h, RingHom.flat_algebraMap_iff]
  exact inferInstanceAs (Module.Flat A (A × A))

/-- They are flat along `a ↦ a + D(a) ε`. -/
theorem flat_shear_inl : (D.shear.comp (inlAlgHom k A A)).toRingHom.Flat :=
  RingHom.Flat.respectsIso.1 _ D.shearEquiv.toRingEquiv (flat_inl k A)

end Derivation

namespace DerivedGeometry

open DGExamples

variable {k : Type u} [Field k] {n : ℕ}

variable (k n) in
/-- The homology of the algebra of affine space. -/
abbrev polynomialHomologyEquiv :
    (polynomialDGAlgebra k n).1.zeroHomology ≃ₐ[k] MvPolynomial (Fin n) k :=
  zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin n) k)

/-- Maps from the homology of the polynomials lift to the polynomials. -/
theorem exists_zeroHomologyMap_eq {S : CommDGAlgCat.{u} k}
    (b : (polynomialDGAlgebra k n).1.zeroHomology →ₐ[k] S.zeroHomology) :
    ∃ p : (polynomialDGAlgebra k n).1 ⟶ S, zeroHomologyMap p = b := by
  choose a ha using fun i => Ideal.Quotient.mk_surjective
    (b (CommDGAlgCat.toZeroHomology _ (polynomialCoordinate k n i)))
  exact ⟨polynomialDesc a, polynomial_zeroHomology_hom_ext fun i =>
    (congrArg (CommDGAlgCat.toZeroHomology S) (Subtype.ext (polynomialDesc_X a i))).trans (ha i)⟩

variable [CharZero k]

open Prestack in
/-- The maps `a ↦ a` and `a ↦ a + D(a) ε` to the dual numbers of the polynomials end in one point of
the de Rham prestack of affine space. -/
theorem exists_dualNumbers (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p q : (polynomialDGAlgebra k n).1 ⟶ S.1)
      (z : (dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌)
      (e₁ e₂ : SSet.Edge (affineSpaceChart k n) z) (ε : S.1.zeroHomology)
      (l : S.1.zeroHomology →+ (polynomialDGAlgebra k n).1.zeroHomology),
      IsFlatMap p ∧ IsFlatMap q ∧
      (dgPoints.algebra _).app _ e₁.edge = (algebraEdge p).edge ∧
      (dgPoints.algebra _).app _ e₂.edge = (algebraEdge q).edge ∧
      (∀ f, zeroHomologyMap q ((polynomialHomologyEquiv k n).symm f) =
        zeroHomologyMap p ((polynomialHomologyEquiv k n).symm f) +
          ε * zeroHomologyMap p ((polynomialHomologyEquiv k n).symm (D f))) ∧
      (∀ r s, l (zeroHomologyMap p r * s) = r * l s) ∧ l ε = 1 := by
  let A := MvPolynomial (Fin n) k
  let B := TrivSqZeroExt A A
  let S := resolvedObj k (CommAlgCat.of k B)
  let e : S.1.zeroHomology ≃ₐ[k] B :=
    (AlgEquiv.ofBijective (zeroHomologyMap (resolutionProj (ofAlgebra k B)))
      (bijective_zeroHomologyMap_resolutionProj (CommAlgCat.of k B))).trans
        (zeroHomologyOfAlgebraEquiv k B)
  let eA := polynomialHomologyEquiv k n
  have hS (i : ℤ) (hi : i ≠ 0) : Subsingleton (S.1.homologyModule i) :=
    subsingleton_homologyModule_resolvedObj _ hi
  have hflat {b : A →ₐ[k] B} (hb : b.toRingHom.Flat) : ∃ p : (polynomialDGAlgebra k n).1 ⟶ S.1,
      IsFlatMap p ∧ ∀ x, e (zeroHomologyMap p x) = b (eA x) := by
    obtain ⟨p, hp⟩ := exists_zeroHomologyMap_eq (e.symm.toAlgHom.comp (b.comp eA.toAlgHom))
    refine ⟨p, isFlatMap_of_flat ?_
      (fun m hm => subsingleton_homologyModule_ofAlgebra k _ hm) hS, fun x => ?_⟩
    · rw [hp]
      exact RingHom.Flat.respectsIso.1 _ e.symm.toRingEquiv
        (RingHom.Flat.respectsIso.2 _ eA.toRingEquiv hb)
    · rw [hp]
      exact e.apply_symm_apply _
  obtain ⟨p, hpf, hp⟩ := hflat (Derivation.flat_inl k A)
  obtain ⟨q, hqf, hq⟩ := hflat D.flat_shear_inl
  let ε : S.1.zeroHomology := e.symm (TrivSqZeroExt.inr 1)
  have heε : e ε = TrivSqZeroExt.inr 1 := e.apply_symm_apply _
  have hε : ε * ε = 0 := e.injective (by
    rw [map_mul, map_zero, heε]
    exact TrivSqZeroExt.inr_mul_inr A 1 1)
  have hpq (f) : zeroHomologyMap q (eA.symm f) =
      zeroHomologyMap p (eA.symm f) + ε * zeroHomologyMap p (eA.symm (D f)) := by
    refine e.injective ?_
    rw [hq, map_add, map_mul, hp, hp, heε, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact D.shear_inl _
  have hred (a : zeroCycles (polynomialDGAlgebra k n).1) :
      toReducedComponents S (zeroCyclesMap q a) = toReducedComponents S (zeroCyclesMap p a) := by
    rw [← sub_eq_zero, ← map_sub, toReducedComponents_eq_zero_iff]
    refine ⟨2, ?_⟩
    have h₀ : CommDGAlgCat.toZeroHomology S.1
        ((zeroCyclesMap q a - zeroCyclesMap p a) ^ 2) = 0 := by
      obtain ⟨f, hf⟩ := eA.symm.surjective (CommDGAlgCat.toZeroHomology _ a)
      have h : CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap q a - zeroCyclesMap p a) = ε * _ :=
        (map_sub _ _ _).trans (sub_eq_iff_eq_add'.2 (by
          have := hpq f
          rw [hf] at this
          exact this))
      rw [map_pow, h, mul_pow, pow_two, hε, zero_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h₀
  obtain ⟨e₁, he₁⟩ := exists_edge_pointOfMap p
  have h₂ := exists_edge_pointOfMap q
  rw [pointOfMap_congr hred] at h₂
  obtain ⟨e₂, he₂⟩ := h₂
  let l : S.1.zeroHomology →+ (polynomialDGAlgebra k n).1.zeroHomology :=
    AddMonoidHom.mk' (fun s => eA.symm (e s).snd) fun s t => by
      rw [map_add]
      exact map_add eA.symm _ _
  refine ⟨S, p, q, _, e₁, e₂, ε, l, hpf, hqf, he₁, he₂, hpq,
    fun r s => ?_, ?_⟩
  · have h₁ : (e (zeroHomologyMap p r * s)).snd = eA r * (e s).snd := by
      rw [map_mul, hp]
      exact Derivation.snd_inl_mul (eA r) (e s)
    exact (congrArg eA.symm h₁).trans ((map_mul eA.symm _ _).trans
      (congrArg (· * _) (eA.symm_apply_apply r)))
  · exact (congrArg (fun y => eA.symm (TrivSqZeroExt.snd y)) heε).trans (map_one eA.symm)

open Prestack in
/-- **The annihilator of the homology of a crystal on affine space is closed under derivations.** -/
theorem smul_homology_eq_zero (F : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌)
    {M : SemifreeModule (polynomialDGAlgebra k n).1.obj}
    (hM : valueTuple _ F (affineSpaceChart k n) = oneTuple (polynomialDGAlgebra k n) M) {m : ℤ}
    (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    {f : MvPolynomial (Fin n) k}
    (hf : ∀ x : M.toDGModule.homology m, (polynomialHomologyEquiv k n).symm f • x = 0)
    (x : M.toDGModule.homology m) : (polynomialHomologyEquiv k n).symm (D f) • x = 0 := by
  obtain ⟨S, p, q, z, e₁, e₂, ε, l, hp, hq, he₁, he₂, hpq, hl, hε⟩ := exists_dualNumbers D
  obtain ⟨M₁, N₁, hM₁, hN₁, h₁⟩ := exists_homology_baseChange F e₁ hp he₁
  obtain ⟨M₂, N₂, hM₂, hN₂, h₂⟩ := exists_homology_baseChange F e₂ hq he₂
  have hinj {T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P P' : SemifreeModule T.1.obj}
      (h : oneTuple T P = oneTuple T P') : P = P' := by
    injection h with _ _ h
    exact congrFun h (⟨0, Nat.one_pos⟩ : Fin 1)
  obtain rfl := hinj (hM.symm.trans hM₁)
  obtain rfl := hinj (hM.symm.trans hM₂)
  obtain rfl := hinj (hN₁.symm.trans hN₂)
  obtain ⟨g, hg⟩ := h₁ m
  obtain ⟨h, hh⟩ := h₂ m
  exact hg.smul_eq_zero_of_eq_add hh l hl hε (hpq f) hf x

end DerivedGeometry
