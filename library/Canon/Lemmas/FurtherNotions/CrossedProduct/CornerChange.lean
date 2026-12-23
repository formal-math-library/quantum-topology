/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.CornerClasses

/-!
# The algebras of fixed matrices of a representation and of a larger one

Let `π` be a direct summand of a representation `π'`.  The matrices over `A` that `π` fixes map to
those that `π'` fixes, and this respects the homomorphisms to the equivariant `K_0` of `A`.  A
class over the fixed matrices of `π` that dies in the equivariant `K_0` dies over those of `π'`, as
soon as `π'` is large enough.

## Main results

* `FurtherNotions.CrossedProduct.IsSummandMap.k0Hom_k0Map`: the homomorphisms are compatible.
* `FurtherNotions.CrossedProduct.IsSummandMap.k0Map_eq_zero`: the classes that die.
-/

open Matrix KTheory KTheory.AlgAction Checks.GreenJulg
open scoped Kronecker

noncomputable section

namespace FurtherNotions.CrossedProduct

/-- The class of a sum of orthogonal idempotent matrices over an algebra. -/
theorem classOf_eq_add {ι S : Type*} [Fintype ι] [DecidableEq ι] [Semiring S] [Algebra ℂ S]
    {w u c : Matrix ι ι S} (hw : IsIdempotentElem w) (hu : IsIdempotentElem u)
    (hc : IsIdempotentElem c) (huc : u * c = 0) (hcu : c * u = 0) (h : w = u + c) :
    classOf w hw = classOf u hu + classOf c hc := by
  rw [← classOf_fromBlocks]
  refine classOf_congr hw _ (fromRows u c) (fromCols u c) ?_ ?_
  · rw [fromCols_mul_fromRows, hu.eq, hc.eq, h]
  · rw [fromRows_mul_fromCols, hu.eq, hc.eq, huc, hcu]

/-- A product with scalar matrices of a multiple of a representation, taken blockwise. -/
theorem kronecker_mul_flatten_mul {G : Type*} [Group G] {R : Type*} [Ring R] [Algebra ℂ R]
    {σ : G →* (R →ₐ[ℂ] R)} {κ κ' ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {π : G →* Matrix κ κ ℂ} (i : Matrix κ' κ ℂ)
    (a : Matrix ι ι (fixedAlgebra σ π)) (q : Matrix κ κ' ℂ) (x y : ι × κ') :
    (((1 : Matrix ι ι ℂ) ⊗ₖ i).map (algebraMap ℂ R) * flatten a *
      ((1 : Matrix ι ι ℂ) ⊗ₖ q).map (algebraMap ℂ R)) x y =
      (i.map (algebraMap ℂ R) * (a x.1 y.1 : Matrix κ κ R) * q.map (algebraMap ℂ R)) x.2 y.2 := by
  have h : ∀ b, (((1 : Matrix ι ι ℂ) ⊗ₖ i).map (algebraMap ℂ R) * flatten a) x (y.1, b) =
      (i.map (algebraMap ℂ R) * (a x.1 y.1 : Matrix κ κ R)) x.2 b := fun b => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1
      (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [hc.symm]) (by simp)]
    simp [Matrix.mul_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y.1
    (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [hc]) (by simp), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [h]; simp

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {α : AlgAction G A}
  {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  {π : G →* Matrix κ κ ℂ} {π' : G →* Matrix κ' κ' ℂ}
  {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
  [SMulCommClass ℂ D D] {s : D →ₙₐ[ℂ] Matrix κ κ A}
  {D' : Type*} [NonUnitalNormedRing D'] [NormedSpace ℂ D'] [IsScalarTower ℂ D' D']
  [SMulCommClass ℂ D' D'] {s' : D' →ₙₐ[ℂ] Matrix κ' κ' A}

/-- A map between the algebras of the fixed matrices of a representation and of another one, given
by matrices `i` and `q` that make the first a direct summand of the second. -/
structure IsSummandMap (π : G →* Matrix κ κ ℂ) (π' : G →* Matrix κ' κ' ℂ)
    (s : D →ₙₐ[ℂ] Matrix κ κ A) (s' : D' →ₙₐ[ℂ] Matrix κ' κ' A) (i : Matrix κ' κ ℂ)
    (q : Matrix κ κ' ℂ) (t : D →ₙₐ[ℂ] D') : Prop where
  /-- The second matrix is a left inverse of the first. -/
  mul_eq_one : q * i = 1
  /-- The first matrix is an intertwiner. -/
  rep_mul_incl : ∀ g, π' g * i = i * π g
  /-- The second matrix is an intertwiner. -/
  rep_mul_proj : ∀ g, π g * q = q * π' g
  /-- The map is the product with the two matrices. -/
  map_eq : ∀ d, s' (t d) = sandwich i (s d) q

namespace IsSummandMap

variable (hs : IsFixedModel α π s) (hs' : IsFixedModel α π' s') {i : Matrix κ' κ ℂ}
  {q : Matrix κ κ' ℂ} {t : D →ₙₐ[ℂ] D'} (ht : IsSummandMap π π' s s' i q t)

include ht in
/-- The map with a unit adjoined, as a map of matrices. -/
theorem coe_unitHom_unitMap (x : Unitization ℂ D) :
    (hs'.unitHom (unitMap t x) : Matrix κ' κ' (Unitization ℂ A)) =
      i.map (algebraMap ℂ (Unitization ℂ A)) * (hs.unitHom x : Matrix κ κ (Unitization ℂ A)) *
          q.map (algebraMap ℂ (Unitization ℂ A)) +
        (x.fst • (1 - i * q)).map (algebraMap ℂ (Unitization ℂ A)) := by
  rw [IsFixedModel.coe_unitHom, IsFixedModel.coe_unitHom, snd_unitMap, fst_unitMap, ht.map_eq,
    map_inr_sandwich, algebraMap_matrix_eq, algebraMap_matrix_eq, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.map_mul, ← Matrix.map_mul, add_right_comm,
    ← Matrix.map_add _ (map_add (algebraMap ℂ (Unitization ℂ A)))]
  congr 2
  simp [smul_sub]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

include hs ht in
/-- The image of an idempotent is the sum of an idempotent equivalent to it and of a scalar
one. -/
theorem exists_classOf_eq {e : Matrix ι ι (Unitization ℂ D)} (he : IsIdempotentElem e)
    {e₀ : Matrix ι ι ℂ} (he₀ : e.map (Unitization.fstHom ℂ D) = e₀) :
    ∃ (u c : Matrix ι ι (fixedAlgebra α.unitAction π')) (hu : IsIdempotentElem u)
      (hc : IsIdempotentElem c),
      flatten c = (e₀ ⊗ₖ (1 - i * q)).map (algebraMap ℂ (Unitization ℂ A)) ∧
      IdemEquiv α.unitAction (tensorRep (1 : G →* Matrix ι ι ℂ) π) (flatten (e.map hs.unitHom))
        (tensorRep (1 : G →* Matrix ι ι ℂ) π') (flatten u) ∧
      classOf ((e.map (unitMap t)).map hs'.unitHom)
          (isIdempotentElem_map (isIdempotentElem_map he _) _) = classOf u hu + classOf c hc := by
  have hqi : ((1 : Matrix ι ι ℂ) ⊗ₖ q) * ((1 : Matrix ι ι ℂ) ⊗ₖ i) = 1 := by
    rw [← mul_kronecker_mul, ht.mul_eq_one, one_mul, one_kronecker_one]
  obtain ⟨u, hu, hu', hue⟩ := exists_flatten_idemEquiv (σ := α.unitAction)
    (ρ := tensorRep (1 : G →* Matrix ι ι ℂ) π) (π := π') hqi
    (fun g => by
      rw [tensorRep_apply, tensorRep_apply, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ht.rep_mul_incl, mul_one, MonoidHom.one_apply, one_mul])
    (fun g => by
      rw [tensorRep_apply, tensorRep_apply, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ht.rep_mul_proj, mul_one, MonoidHom.one_apply, one_mul])
    (isIdempotentElem_flatten (isIdempotentElem_map he hs.unitHom)) (intertwines_flatten _)
  have hp : IsIdempotentElem (i * q) := by
    rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc q, ht.mul_eq_one, Matrix.one_mul]
  have hz : IsIdempotentElem e₀ := he₀ ▸ isIdempotentElem_map he _
  obtain ⟨c, hc'⟩ := exists_flatten_eq (σ := α.unitAction) (π := π')
    (u := (e₀ ⊗ₖ (1 - i * q)).map (algebraMap ℂ (Unitization ℂ A)))
    (intertwines_map_algebraMap fun g => by
      rw [tensorRep_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_sub, sub_mul, mul_one,
        one_mul, MonoidHom.one_apply, one_mul, mul_one, ← Matrix.mul_assoc, ht.rep_mul_incl,
        Matrix.mul_assoc, Matrix.mul_assoc, ht.rep_mul_proj])
  have hc : IsIdempotentElem c := flatten_injective (by
    rw [flatten_mul, hc', ← Matrix.map_mul, ← mul_kronecker_mul, hz.eq, hp.one_sub.eq])
  have hsum : (e.map (unitMap t)).map hs'.unitHom = u + c := by
    refine flatten_injective ?_
    have hadd : flatten (u + c) = flatten u + flatten c := rfl
    rw [hadd, hu', hc']
    ext x y : 1
    rw [Matrix.add_apply, kronecker_mul_flatten_mul, flatten_apply]
    rw [Matrix.map_apply, Matrix.map_apply, ht.coe_unitHom_unitMap hs hs', Matrix.add_apply]
    congr 1
    rw [← he₀]
    simp
  have huc : u * c = 0 := by
    refine flatten_injective ?_
    rw [flatten_mul, hu', hc', Matrix.mul_assoc, ← Matrix.map_mul, ← mul_kronecker_mul,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ht.mul_eq_one, Matrix.one_mul q, sub_self,
      kronecker_zero, Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
    rfl
  have hcu : c * u = 0 := by
    refine flatten_injective ?_
    rw [flatten_mul, hu', hc', Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul,
      ← mul_kronecker_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc i, ht.mul_eq_one,
      Matrix.mul_one i, sub_self, kronecker_zero, Matrix.map_zero _ (map_zero _), Matrix.zero_mul]
    rfl
  exact ⟨u, c, hu, hc, hc', hue, classOf_eq_add _ hu hc huc hcu hsum⟩

variable {β : AlgAction Unit D} {β' : AlgAction Unit D'} (hβ : β.IsEquivariant β' t)

include hs ht in
/-- The image of a class of rank zero is the difference of idempotents equivalent to those of the
class. -/
theorem exists_map_k0Map_eq {ρ : Unit →* Matrix ι ι ℂ} (hρ : Continuous ρ)
    {e : Matrix ι ι (Unitization ℂ D)} (he : IsIdempotentElem e)
    (heq : Intertwines β.unitAction ρ ρ e) :
    ∃ (u v : Matrix ι ι (fixedAlgebra α.unitAction π')) (hu : IsIdempotentElem u)
      (hv : IsIdempotentElem v),
      IdemEquiv α.unitAction (tensorRep (1 : G →* Matrix ι ι ℂ) π) (flatten (e.map hs.unitHom))
        (tensorRep (1 : G →* Matrix ι ι ℂ) π') (flatten u) ∧
      IdemEquiv α.unitAction (tensorRep (1 : G →* Matrix ι ι ℂ) π)
        (flatten ((scalarPart e).map hs.unitHom)) (tensorRep (1 : G →* Matrix ι ι ℂ) π')
        (flatten v) ∧
      equivariantK0.map hs'.unitHom (hs'.unitHom_unitAction β')
        (k0Map t hβ (relClass hρ he heq) : equivariantK0 β'.unitAction) =
          classOf u hu - classOf v hv := by
  have he₀ := isIdempotentElem_scalarPart he
  have hfst : (scalarPart e).map (Unitization.fstHom ℂ D) = e.map (Unitization.fstHom ℂ D) := by
    ext k l
    simp [scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  obtain ⟨u, c, hu, hc, hcf, hue, hus⟩ := ht.exists_classOf_eq hs hs' he rfl
  obtain ⟨v, d, hv, hd, hdf, hve, hvs⟩ := ht.exists_classOf_eq hs hs' he₀ hfst
  obtain rfl : c = d := flatten_injective (hcf.trans hdf.symm)
  refine ⟨u, v, hu, hv, hue, hve, ?_⟩
  rw [k0Map_relClass, coe_relClass, map_sub, hs'.map_unitHom_idemClass, hs'.map_unitHom_idemClass,
    hus]
  refine (congrArg _ ((idemClass_of_eq _ _ (isIdempotentElem_map (isIdempotentElem_map he₀ _) _) _
    (intertwines_unit _ _ _) ?_).trans hvs)).trans (add_sub_add_right_eq_sub _ _ _)
  rw [scalarPart_map_unitMap]

include ht in
/-- **The homomorphisms to the equivariant `K_0` are compatible.** -/
theorem k0Hom_k0Map (hπ : Continuous π) (hπ' : Continuous π') (z : β.k0) :
    hs'.k0Hom hπ' (k0Map t hβ z) = hs.k0Hom hπ z := by
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass z
  obtain ⟨u, v, hu, hv, hue, hve, h⟩ := ht.exists_map_k0Map_eq hs hs' hβ hρ he heq
  refine Subtype.ext ?_
  rw [IsFixedModel.coe_k0Hom, IsFixedModel.coe_k0Hom, IsFixedModel.unitK0Hom,
    IsFixedModel.unitK0Hom, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h, coe_relClass,
    map_sub, map_sub, hs.map_unitHom_idemClass, hs.map_unitHom_idemClass, map_sub]
  simp only [flattenHom_classOf]
  exact congrArg₂ (· - ·) (idemClass_congr _ _ _ _ _ _ hue).symm
    (idemClass_congr _ _ _ _ _ _ hve).symm

/-- A class that dies in the equivariant `K_0` is given by an idempotent that becomes equivalent to
its scalar part after adding a free module. -/
theorem exists_idemEquiv_of_k0Hom_eq_zero (hπ : Continuous π) {ρ : Unit →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {e : Matrix ι ι (Unitization ℂ D)} (he : IsIdempotentElem e)
    (heq : Intertwines β.unitAction ρ ρ e) (h : hs.k0Hom hπ (relClass hρ he heq) = 0) :
    ∃ (m : ℕ) (θ : G →* Matrix (Fin m) (Fin m) ℂ), Continuous θ ∧
      IdemEquiv α.unitAction (blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π) θ)
        (fromBlocks (flatten (e.map hs.unitHom)) 0 0 1)
        (blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π) θ)
        (fromBlocks (flatten ((scalarPart e).map hs.unitHom)) 0 0 1) := by
  have h' := congrArg Subtype.val h
  rw [IsFixedModel.coe_k0Hom, IsFixedModel.unitK0Hom, AddMonoidHom.comp_apply, coe_relClass,
    map_sub, hs.map_unitHom_idemClass, hs.map_unitHom_idemClass, map_sub, flattenHom_classOf,
    flattenHom_classOf, ZeroMemClass.coe_zero, sub_eq_zero] at h'
  have hE := isIdempotentElem_flatten (isIdempotentElem_map he hs.unitHom)
  have hF := isIdempotentElem_flatten
    (isIdempotentElem_map (isIdempotentElem_scalarPart he) hs.unitHom)
  obtain ⟨m, θ, hθ, w, w', hw, hw', h₁, h₂, hc⟩ := exists_conj_pad_of_idemClass_eq
    (continuous_tensorRep_one hπ) hE hF (intertwines_flatten _) (intertwines_flatten _) h'
  have hE' := isIdempotentElem_fromBlocks hE
    (IsIdempotentElem.one (M := Matrix (Fin m) (Fin m) (Unitization ℂ A)))
  have hF' := isIdempotentElem_fromBlocks hF
    (IsIdempotentElem.one (M := Matrix (Fin m) (Fin m) (Unitization ℂ A)))
  have hEq : Intertwines α.unitAction (blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π) θ)
      (blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π) θ)
      (fromBlocks (flatten (e.map hs.unitHom)) 0 0 1) :=
    (intertwines_flatten _).fromBlocks intertwines_zero intertwines_zero intertwines_one
  have hFq : Intertwines α.unitAction (blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π) θ)
      (blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π) θ)
      (fromBlocks (flatten ((scalarPart e).map hs.unitHom)) 0 0 1) :=
    (intertwines_flatten _).fromBlocks intertwines_zero intertwines_zero intertwines_one
  have hpad := IdemEquiv.of_conj hw hw' h₁ h₂ (isIdempotentElem_padMatrix m hE)
    ((intertwines_flatten _).pad θ) hc
  exact ⟨m, θ, hθ, ((idemEquiv_fromBlocks_zero hE' hEq).symm.trans hE'
    (isIdempotentElem_padMatrix m hF) hpad).trans hE' hF' (idemEquiv_fromBlocks_zero hF' hFq)⟩

include hs hs' ht in
/-- **A class that dies in the equivariant `K_0` dies over the fixed matrices of a representation**
that contains the free module that was added. -/
theorem k0Map_eq_zero [Nonempty κ'] {ρ : Unit →* Matrix ι ι ℂ} (hρ : Continuous ρ)
    {e : Matrix ι ι (Unitization ℂ D)} (he : IsIdempotentElem e)
    (heq : Intertwines β.unitAction ρ ρ e) {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    [DecidableEq ν] {θ : G →* Matrix ν ν ℂ} {j : Matrix (μ × κ') ν ℂ} {p : Matrix ν (μ × κ') ℂ}
    (hpj : p * j = 1) (hj : ∀ g, tensorRep (1 : G →* Matrix μ μ ℂ) π' g * j = j * θ g)
    (hp : ∀ g, θ g * p = p * tensorRep (1 : G →* Matrix μ μ ℂ) π' g)
    (h : IdemEquiv α.unitAction (blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π) θ)
      (fromBlocks (flatten (e.map hs.unitHom)) 0 0 1)
      (blockRep (tensorRep (1 : G →* Matrix ι ι ℂ) π) θ)
      (fromBlocks (flatten ((scalarPart e).map hs.unitHom)) 0 0 1)) :
    k0Map t hβ (relClass hρ he heq) = 0 := by
  obtain ⟨u, v, hu, hv, hue, hve, hsub⟩ := ht.exists_map_k0Map_eq hs hs' hβ hρ he heq
  have hE := isIdempotentElem_flatten (isIdempotentElem_map he hs.unitHom)
  have hF := isIdempotentElem_flatten
    (isIdempotentElem_map (isIdempotentElem_scalarPart he) hs.unitHom)
  have hone := IsIdempotentElem.one (M := Matrix ν ν (Unitization ℂ A))
  have hrefl : IdemEquiv α.unitAction θ (1 : Matrix ν ν (Unitization ℂ A)) θ 1 :=
    IdemEquiv.refl hone intertwines_one
  have hu' := isIdempotentElem_fromBlocks (isIdempotentElem_flatten hu) hone
  have hv' := isIdempotentElem_fromBlocks (isIdempotentElem_flatten hv) hone
  have huv : classOf u hu = classOf v hv := classOf_eq_of_idemEquiv hpj hj hp hu hv
    (((hue.fromBlocks hrefl).symm.trans hu' (isIdempotentElem_fromBlocks hF hone) h).trans hu' hv'
      (hve.fromBlocks hrefl))
  refine Subtype.ext ((hs'.isSplitQuotient β').eq_zero_of_map_eq_zero
    (k0Map t hβ (relClass hρ he heq)).2 ?_)
  exact hsub.trans (sub_eq_zero.2 huv)

end IsSummandMap

end FurtherNotions.CrossedProduct
