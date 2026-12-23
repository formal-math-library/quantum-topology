/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.TwistedRep
import Canon.Lemmas.KTheory.SplitAugmentation

/-!
# Matrix algebras with a unit adjoined and their compressions

The classes of rank zero over a matrix algebra with a unit adjoined are the equivariant `K_0` of
the matrix algebra.  If the matrix algebra of a summand `δ` of a twisted representation `δ'`
enters that of `δ'` as a corner, flattening idempotents does not see the enlargement on classes
of rank zero: the complement of the summand only adds a class depending on the scalar part.

## Main results

* `KTheory.idemClass_add_of_mul_eq_zero`: the class of a sum of orthogonal idempotents.
* `KTheory.AlgAction.bijective_map_k0`: rank zero classes over an algebra isomorphic to a unital
  algebra.
* `KTheory.collapseHom_map_eq_of_compress`: flattening does not see the enlargement.
-/

open Matrix
open scoped Kronecker

namespace KTheory

section Orthogonal

variable {G : Type*} [Group G] {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Algebra ℂ R] in
/-- A sum of orthogonal idempotents is idempotent. -/
theorem isIdempotentElem_add_of_mul_eq_zero {s t : Matrix ι ι R} (hs : IsIdempotentElem s)
    (ht : IsIdempotentElem t) (hst : s * t = 0) (hts : t * s = 0) :
    IsIdempotentElem (s + t) := by
  rw [IsIdempotentElem, add_mul, mul_add, mul_add, hs.eq, ht.eq, hst, hts, add_zero, zero_add]

/-- The class of a sum of orthogonal fixed idempotents is the sum of their classes. -/
theorem idemClass_add_of_mul_eq_zero [TopologicalSpace G] {ρ : G →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {s t : Matrix ι ι R} (hs : IsIdempotentElem s) (ht : IsIdempotentElem t)
    (hsq : Intertwines σ ρ ρ s) (htq : Intertwines σ ρ ρ t) (hst : s * t = 0) (hts : t * s = 0)
    (hd : IsIdempotentElem (s + t)) (hdq : Intertwines σ ρ ρ (s + t)) :
    idemClass σ ρ hρ (s + t) hd hdq = idemClass σ ρ hρ s hs hsq + idemClass σ ρ hρ t ht htq := by
  rw [← idemClass_fromBlocks hρ hρ hs ht hsq htq]
  refine idemClass_congr _ _ _ _ _ _ ⟨fromRows s t, fromCols s t, ?_, ?_, fun g => ?_, fun g => ?_⟩
  · rw [fromCols_mul_fromRows, hs.eq, ht.eq]
  · rw [fromRows_mul_fromCols, hs.eq, ht.eq, hst, hts]
  · have hmap : (fromRows s t).map (σ g) = fromRows (s.map (σ g)) (t.map (σ g)) := by
      ext (i | i) j <;> simp
    rw [hmap, blockRep_apply, fromBlocks_map, fromBlocks_mul_fromRows, Matrix.fromRows_mul]
    simp [Matrix.map_zero _ (map_zero _), hsq g, htq g]
  · have hmap : (fromCols s t).map (σ g) = fromCols (s.map (σ g)) (t.map (σ g)) := by
      ext i (j | j) <;> simp
    rw [hmap, blockRep_apply, fromBlocks_map, fromCols_mul_fromBlocks, Matrix.mul_fromCols]
    simp [Matrix.map_zero _ (map_zero _), hsq g, htq g]

end Orthogonal

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [NonUnitalNormedRing B]
  [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] {β : AlgAction G B}
  {S : Type*} [Ring S] [Algebra ℂ S] {σ : G →* (S →ₐ[ℂ] S)}

/-- The extension of a map to a unital algebra is equivariant. -/
theorem lift_unitAction (f : B →ₙₐ[ℂ] S) (hf : ∀ g b, f (β.toFun g b) = σ g (f b)) (g : G)
    (r : Unitization ℂ B) :
    Unitization.lift f (β.unitAction g r) = σ g (Unitization.lift f r) := by
  simp [unitAction_apply, hf]

/-- For an algebra isomorphic to a unital one the classes of rank zero are the equivariant
`K_0` of the latter. -/
theorem bijective_map_k0 (f : B →ₙₐ[ℂ] S) (hf : ∀ g b, f (β.toFun g b) = σ g (f b))
    (hbij : Function.Bijective f) :
    Function.Bijective fun x : β.k0 =>
      equivariantK0.map (Unitization.lift f) (β.lift_unitAction f hf)
        (x : equivariantK0 β.unitAction) := by
  let e := (Equiv.ofBijective f hbij).symm
  have he : ∀ a, f (e a) = a := fun a => (Equiv.ofBijective f hbij).apply_symm_apply a
  let ι : S →ₙₐ[ℂ] Unitization ℂ B :=
    { toFun := fun a => (e a : Unitization ℂ B)
      map_smul' := fun c a => by
        rw [MonoidHom.id_apply, ← Unitization.inr_smul]
        exact congrArg _ (hbij.1 (by rw [he, map_smul, he]))
      map_zero' := by
        rw [← Unitization.inr_zero ℂ]
        exact congrArg _ (hbij.1 (by rw [he, map_zero]))
      map_add' := fun a b => by
        rw [← Unitization.inr_add]
        exact congrArg _ (hbij.1 (by rw [he, map_add, he, he]))
      map_mul' := fun a b => by
        rw [← Unitization.inr_mul]
        exact congrArg _ (hbij.1 (by rw [he, map_mul, he, he])) }
  have hι : ∀ a, ι a = (e a : Unitization ℂ B) := fun a => rfl
  have hπι : ∀ a, Unitization.lift f (ι a) = a := fun a => by simp [hι, he]
  have hιβ : ∀ g a, ι (σ g a) = β.unitAction g (ι a) := fun g a => by
    refine Unitization.ext ?_ ?_
    · simp [hι, unitAction_apply]
    · simp only [hι, Unitization.snd_inr, unitAction_apply, snd_unitMap]
      exact hbij.1 (by rw [he, hf, he])
  obtain ⟨φ, -, hφ⟩ := equivariantK0.exists_addEquiv_ker (Unitization.lift f)
    (β.lift_unitAction f hf) ι hιβ (Unitization.fstHom ℂ B) β.fstHom_unitAction hπι
    (fun a => by simp [hι]) fun r => by
      refine Unitization.ext ?_ ?_
      · simp [hι, sub_eq_add_neg]
      · refine hbij.1 ?_
        simp [hι, he, sub_eq_add_neg, Algebra.algebraMap_eq_smul_one]
  exact (funext hφ).symm ▸ φ.symm.bijective

end AlgAction

section Compression

variable {G E : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  {q : E →* G} {χ : E → ℂ} {δ δ' : Type} [Fintype δ] [DecidableEq δ] [Fintype δ']
  [DecidableEq δ'] {W : E →* Matrix δ δ ℂ} {W' : E →* Matrix δ' δ' ℂ}
  {σ : G →* (Matrix δ δ ℂ →ₐ[ℂ] Matrix δ δ ℂ)}
  {σ' : G →* (Matrix δ' δ' ℂ →ₐ[ℂ] Matrix δ' δ' ℂ)}
  {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] {β : AlgAction G B}

/-- Let the corner of a summand, given by `J` and `K`, carry the values of `π` into those of
`π'` and let the complement carry the scalar part.  Then flattening gives the same classes of
rank zero for `π` and `π'`. -/
theorem collapseHom_map_eq_of_compress
    (hσ : ∀ e X, σ (q e) X = W e * X * W e⁻¹) (hσ' : ∀ e X, σ' (q e) X = W' e * X * W' e⁻¹)
    (hsurj : Function.Surjective q) (hX : IsTwistedExtension χ W q)
    (hX' : IsTwistedExtension χ W' q) (π : Unitization ℂ B →ₐ[ℂ] Matrix δ δ ℂ)
    (hπ : ∀ g r, π (β.unitAction g r) = σ g (π r))
    (π' : Unitization ℂ B →ₐ[ℂ] Matrix δ' δ' ℂ)
    (hπ' : ∀ g r, π' (β.unitAction g r) = σ' g (π' r))
    {J : Matrix δ' δ ℂ} {K : Matrix δ δ' ℂ} (hKJ : K * J = 1)
    (hJ : ∀ e, W' e * J = J * W e) (hK : ∀ e, W e * K = K * W' e)
    (hππ : ∀ r, π' r = r.fst • (1 - J * K) + J * π r * K) (x : β.k0) :
    collapseHom hσ' hsurj hX' (equivariantK0.map π' hπ' (x : equivariantK0 β.unitAction)) =
      collapseHom hσ hsurj hX (equivariantK0.map π hπ (x : equivariantK0 β.unitAction)) := by
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := AlgAction.exists_eq_relClass x
  set c : Matrix δ' δ' ℂ := 1 - J * K with hc₀
  have hcJ : c * J = 0 := by
    rw [hc₀, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hKJ, Matrix.mul_one, sub_self]
  have hKc : K * c = 0 := by
    rw [hc₀, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hKJ, Matrix.one_mul, sub_self]
  have hc : IsIdempotentElem c := by
    rw [IsIdempotentElem]
    nth_rw 2 [hc₀]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hcJ, Matrix.zero_mul, sub_zero]
  have hcW : ∀ g, W' g * c = c * W' g := fun g => by
    rw [hc₀, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc,
      hJ, Matrix.mul_assoc, hK, ← Matrix.mul_assoc]
  set J₁ := (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J with hJ₁
  set K₁ := (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ K with hK₁
  have hKJ₁ : K₁ * J₁ = 1 := by
    rw [hJ₁, hK₁, ← Matrix.mul_kronecker_mul, hKJ, Matrix.one_mul, Matrix.one_kronecker_one]
  have hJt : ∀ g, tensorRep (ρ.comp q) W' g * J₁ = J₁ * tensorRep (ρ.comp q) W g := fun g => by
    simp [hJ₁, ← Matrix.mul_kronecker_mul, hJ]
  have hKt : ∀ g, tensorRep (ρ.comp q) W g * K₁ = K₁ * tensorRep (ρ.comp q) W' g := fun g => by
    simp [hK₁, ← Matrix.mul_kronecker_mul, hK]
  have key : ∀ (d : Matrix (Fin n) (Fin n) (Unitization ℂ B)) (hd : IsIdempotentElem d)
      (hdq : Intertwines β.unitAction ρ ρ d),
      ∀ (hs : IsIdempotentElem (d.map (Unitization.fstHom ℂ B) ⊗ₖ c))
        (hsq : Intertwines (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep (ρ.comp q) W')
          (tensorRep (ρ.comp q) W')
          (d.map (Unitization.fstHom ℂ B) ⊗ₖ c)),
      collapseHom hσ' hsurj hX' (equivariantK0.map π' hπ' (idemClass _ ρ hρ d hd hdq)) =
        idemClass _ (tensorRep (ρ.comp q) W') (hX'.continuous_tensorRep hρ)
            (d.map (Unitization.fstHom ℂ B) ⊗ₖ c) hs hsq +
          collapseHom hσ hsurj hX (equivariantK0.map π hπ (idemClass _ ρ hρ d hd hdq)) := by
    intro d hd hdq hs hsq
    rw [map_idemClass, map_idemClass, collapseHom_idemClass, collapseHom_idemClass]
    set d' := comp (Fin n) (Fin n) δ δ ℂ (d.map π)
    have hd' : IsIdempotentElem d' := isIdempotentElem_comp (isIdempotentElem_map_algHom hd π)
    have hdq' : Intertwines (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep (ρ.comp q) W)
        (tensorRep (ρ.comp q) W) d' :=
      intertwines_comp hσ hsurj (hdq.map_algHom π hπ)
    obtain ⟨ht, htq, hequiv⟩ := idemEquiv_summand (T := ℂ) hKJ₁ hJt hKt hd' hdq'
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at ht htq hequiv
    have hsum : comp (Fin n) (Fin n) δ' δ' ℂ (d.map π') =
        d.map (Unitization.fstHom ℂ B) ⊗ₖ c + J₁ * d' * K₁ := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [d', hJ₁, hK₁, comp_apply, Matrix.mul_apply, Fintype.sum_prod_type, hππ,
        Matrix.one_apply, ite_mul, mul_ite]
    have hcJ₁ : (d.map (Unitization.fstHom ℂ B) ⊗ₖ c) * J₁ = 0 := by
      rw [hJ₁, ← Matrix.mul_kronecker_mul, hcJ, Matrix.kronecker_zero]
    have hKc₁ : K₁ * (d.map (Unitization.fstHom ℂ B) ⊗ₖ c) = 0 := by
      rw [hK₁, ← Matrix.mul_kronecker_mul, hKc, Matrix.kronecker_zero]
    rw [idemClass_congr (hX.continuous_tensorRep hρ)
      (hX'.continuous_tensorRep hρ) hd' ht hdq' htq
        hequiv, ← idemClass_add_of_mul_eq_zero _ hs ht hsq htq
      (by rw [Matrix.mul_assoc J₁, ← Matrix.mul_assoc, hcJ₁, Matrix.zero_mul])
      (by rw [Matrix.mul_assoc, hKc₁, Matrix.mul_zero])
      (hsum ▸ isIdempotentElem_comp (isIdempotentElem_map_algHom hd π'))
      (hsum ▸ intertwines_comp hσ' hsurj (hdq.map_algHom π' hπ'))]
    exact idemClass_of_eq _ _ _ _ _ hsum
  have hs₀ : IsIdempotentElem (e.map (Unitization.fstHom ℂ B) ⊗ₖ c) := by
    rw [IsIdempotentElem, ← Matrix.mul_kronecker_mul, (isIdempotentElem_map_algHom he _).eq,
      hc.eq]
  have hsq₀ : Intertwines (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep (ρ.comp q) W') (tensorRep (ρ.comp q) W')
      (e.map (Unitization.fstHom ℂ B) ⊗ₖ c) := intertwines_trivial_iff.2 fun g => by
    rw [tensorRep_apply, MonoidHom.comp_apply, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hcW,
      intertwines_trivial_iff.1 (heq.map_algHom _ β.fstHom_unitAction) (q g)]
  have hfst : (AlgAction.scalarPart e).map (Unitization.fstHom ℂ B) =
      e.map (Unitization.fstHom ℂ B) := by
    ext i j
    simp [AlgAction.scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  have hs₁ : IsIdempotentElem ((AlgAction.scalarPart e).map (Unitization.fstHom ℂ B) ⊗ₖ c) := by
    rw [hfst]; exact hs₀
  have hsq₁ : Intertwines (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep (ρ.comp q) W') (tensorRep (ρ.comp q) W')
      ((AlgAction.scalarPart e).map (Unitization.fstHom ℂ B) ⊗ₖ c) := by
    rw [hfst]; exact hsq₀
  simp only [AlgAction.coe_relClass, map_sub]
  rw [key e he heq hs₀ hsq₀, key _ _ _ hs₁ hsq₁,
    idemClass_of_eq (hX'.continuous_tensorRep hρ) hs₁ hs₀ hsq₁ hsq₀ (by rw [hfst])]
  abel

end Compression

end KTheory
