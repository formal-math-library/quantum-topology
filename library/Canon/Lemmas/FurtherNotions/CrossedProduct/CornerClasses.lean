/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Functorial
import Canon.Lemmas.FurtherNotions.CrossedProduct.Corner
import Canon.Lemmas.FurtherNotions.CrossedProduct.Endomorphisms
import Canon.Lemmas.FurtherNotions.CrossedProduct.SplitQuotient
import Canon.Lemmas.FurtherNotions.CrossedProduct.Summands

/-!
# `K_0` of the algebras of fixed matrices

Let a compact group act on a Banach algebra `A`.  The matrices over `A` that a representation `π`
fixes form an algebra, and an idempotent matrix over it with a unit adjoined is an equivariant
idempotent over `A` with a unit adjoined.

## Main results

* `FurtherNotions.CrossedProduct.IsFixedModel`: an algebra isomorphic to that of the fixed matrices.
* `FurtherNotions.CrossedProduct.IsFixedModel.k0Hom`: the homomorphism of `K_0`.
-/

open Matrix KTheory KTheory.AlgAction Checks.GreenJulg
open scoped Kronecker

noncomputable section

namespace FurtherNotions.CrossedProduct

/-! ### Naturality in the algebra -/

section Map

variable {G : Type*} [Group G] {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {σ : G →* (R →ₐ[ℂ] R)} {τ : G →* (S →ₐ[ℂ] S)} {κ : Type*} [Fintype κ] [DecidableEq κ]
  (π : G →* Matrix κ κ ℂ) (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (σ g r) = τ g (f r))

/-- An equivariant map of algebras takes fixed matrices to fixed matrices. -/
def fixedMap : fixedAlgebra σ π →ₐ[ℂ] fixedAlgebra τ π :=
  ((f.mapMatrix).comp (fixedAlgebra σ π).val).codRestrict _ fun x => x.2.map_algHom f hf

/-- The image of a fixed matrix is taken entrywise. -/
@[simp]
theorem coe_fixedMap (x : fixedAlgebra σ π) :
    (fixedMap π f hf x : Matrix κ κ S) = (x : Matrix κ κ R).map f := rfl

variable {π} [TopologicalSpace G] (hπ : Continuous π)

/-- The equivariant class of a matrix over the fixed algebra is natural in the algebra. -/
theorem map_flattenHom (x : equivariantK0 (1 : Unit →* (fixedAlgebra σ π →ₐ[ℂ] fixedAlgebra σ π))) :
    equivariantK0.map f hf (flattenHom hπ x) =
      flattenHom hπ (equivariantK0.map (fixedMap π f hf) (fun _ _ => rfl) x) := by
  refine DFunLike.congr_fun (k0_hom_ext (φ := (equivariantK0.map f hf).comp (flattenHom hπ))
    (ψ := (flattenHom hπ).comp (equivariantK0.map (fixedMap π f hf) fun _ _ => rfl))
    fun P => ?_) x
  rw [← classOf_matrix, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_classOf,
    flattenHom_classOf, flattenHom_classOf, flattenClass, map_idemClass]
  exact idemClass_of_eq _ _ _ _ _ rfl

end Map

/-! ### Direct summands of multiples of a representation -/

section Summand

variable {G : Type*} [Group G] {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
  {κ ι μ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype μ]
  [DecidableEq μ] [Fintype ν] [DecidableEq ν] {π : G →* Matrix κ κ ℂ} {ρ : G →* Matrix ι ι ℂ}
  {i : Matrix (μ × κ) ι ℂ} {q : Matrix ι (μ × κ) ℂ} (hqi : q * i = 1)
  (hi : ∀ g, tensorRep (1 : G →* Matrix μ μ ℂ) π g * i = i * ρ g)
  (hq : ∀ g, ρ g * q = q * tensorRep (1 : G →* Matrix μ μ ℂ) π g)

include hqi hi hq

/-- An equivariant idempotent on a direct summand of a multiple of a representation is equivalent
to an idempotent matrix over the algebra of the fixed matrices. -/
theorem exists_flatten_idemEquiv {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (heq : Intertwines σ ρ ρ e) :
    ∃ a : Matrix μ μ (fixedAlgebra σ π), IsIdempotentElem a ∧
      flatten a = i.map (algebraMap ℂ R) * e * q.map (algebraMap ℂ R) ∧
        IdemEquiv σ ρ e (tensorRep (1 : G →* Matrix μ μ ℂ) π) (flatten a) := by
  obtain ⟨h₁, h₂, h₃⟩ := idemEquiv_summand (σT := σ)
    (π := ⇑(tensorRep (1 : G →* Matrix μ μ ℂ) π)) hqi hi hq he heq
  obtain ⟨a, ha⟩ := exists_flatten_eq h₂
  exact ⟨a, flatten_injective (by rw [flatten_mul, ha, h₁.eq]), ha, ha ▸ h₃⟩

/-- Idempotents over the algebra of the fixed matrices have the same class when they become
equivalent over `R` after adding the free module of a direct summand. -/
theorem classOf_eq_of_idemEquiv {a b : Matrix ν ν (fixedAlgebra σ π)} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b)
    (h : IdemEquiv σ (blockRep (tensorRep (1 : G →* Matrix ν ν ℂ) π) ρ)
      (fromBlocks (flatten a) 0 0 1) (blockRep (tensorRep (1 : G →* Matrix ν ν ℂ) π) ρ)
      (fromBlocks (flatten b) 0 0 1)) : classOf a ha = classOf b hb := by
  obtain ⟨c, hc, -, hce⟩ := exists_flatten_idemEquiv (σ := σ) hqi hi hq
    (IsIdempotentElem.one (M := Matrix ι ι R)) intertwines_one
  have key : ∀ {a : Matrix ν ν (fixedAlgebra σ π)} (ha : IsIdempotentElem a),
      IdemEquiv σ (tensorRep (1 : G →* Matrix (ν ⊕ μ) (ν ⊕ μ) ℂ) π) (flatten (fromBlocks a 0 0 c))
        (blockRep (tensorRep (1 : G →* Matrix ν ν ℂ) π) ρ) (fromBlocks (flatten a) 0 0 1) :=
    fun {a} ha => (idemEquiv_flatten_fromBlocks ha hc).trans
      (isIdempotentElem_flatten (isIdempotentElem_fromBlocks ha hc))
      (isIdempotentElem_fromBlocks (isIdempotentElem_flatten ha) IsIdempotentElem.one)
      ((IdemEquiv.refl (isIdempotentElem_flatten ha) (intertwines_flatten a)).fromBlocks hce.symm)
  have hac := isIdempotentElem_fromBlocks ha hc
  have hbc := isIdempotentElem_fromBlocks hb hc
  have h' := ((key ha).trans (isIdempotentElem_flatten hac)
    (isIdempotentElem_fromBlocks (isIdempotentElem_flatten hb) IsIdempotentElem.one) h).trans
    (isIdempotentElem_flatten hac) (isIdempotentElem_flatten hbc) (key hb).symm
  refine add_right_cancel (b := classOf c hc) ?_
  rw [← classOf_fromBlocks, ← classOf_fromBlocks]
  exact idemClass_congr _ _ _ _ _ _ ((idemEquiv_flatten_iff _ _).2 h')

end Summand

/-! ### Algebras of fixed matrices -/

section Model

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {α : AlgAction G A}
  {κ : Type*} [Fintype κ] [DecidableEq κ] {π : G →* Matrix κ κ ℂ}
  {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
  [SMulCommClass ℂ D D] {s : D →ₙₐ[ℂ] Matrix κ κ A}

/-- A map of algebras identifies its source with the algebra of the fixed matrices over `A`. -/
structure IsFixedModel (α : AlgAction G A) (π : G →* Matrix κ κ ℂ) (s : D →ₙₐ[ℂ] Matrix κ κ A) :
    Prop where
  /-- The map is injective. -/
  injective : Function.Injective s
  /-- The image is the algebra of the fixed matrices. -/
  mem_iff : ∀ T, T ∈ fixedMatrices α π ↔ ∃ d, s d = T

namespace IsFixedModel

variable (hs : IsFixedModel α π s)

/-- The map of the algebras with a unit adjoined. -/
def unitHom : Unitization ℂ D →ₐ[ℂ] fixedAlgebra α.unitAction π :=
  Unitization.lift
    { toFun := fun d => ⟨(s d).map fun x => (x : Unitization ℂ A),
        (intertwines_map_inr_iff α π π _).2 ((hs.mem_iff _).2 ⟨d, rfl⟩)⟩
      map_smul' := fun c d => Subtype.ext (by ext i j <;> simp)
      map_zero' := Subtype.ext (by ext i j <;> simp)
      map_add' := fun d d' => Subtype.ext (by ext i j <;> simp)
      map_mul' := fun d d' => Subtype.ext ((congrArg
        (fun M : Matrix κ κ A => M.map fun x => (x : Unitization ℂ A)) (map_mul s d d')).trans
          (map_inr_mul _ _)) }

/-- The values of the map. -/
theorem coe_unitHom (x : Unitization ℂ D) :
    (hs.unitHom x : Matrix κ κ (Unitization ℂ A)) =
      algebraMap ℂ (Matrix κ κ (Unitization ℂ A)) x.fst +
        (s x.snd).map fun x => (x : Unitization ℂ A) := rfl

/-- The trivial group acts trivially. -/
theorem unitHom_unitAction (β : AlgAction Unit D) (g : Unit) (x : Unitization ℂ D) :
    hs.unitHom (β.unitAction g x) =
      (1 : Unit →* (fixedAlgebra α.unitAction π →ₐ[ℂ] fixedAlgebra α.unitAction π)) g
        (hs.unitHom x) := by
  rw [Subsingleton.elim g 1, map_one, map_one]
  rfl

/-- The fixed matrices with a unit adjoined are the split extension of the commutant of the
representation by the algebra of the fixed matrices. -/
theorem isSplitQuotient [Nonempty κ] (β : AlgAction Unit D) :
    IsSplitQuotient (R := fixedAlgebra α.unitAction π)
      (S := fixedAlgebra (1 : G →* (ℂ →ₐ[ℂ] ℂ)) π) (J := Unitization ℂ D) 1 1 β.unitAction
      (fixedMap π (Unitization.fstHom ℂ A) α.fstHom_unitAction)
      (fixedMap π (Algebra.ofId ℂ (Unitization ℂ A)) fun g r => α.ofId_unitAction g r) hs.unitHom
      (Unitization.fstHom ℂ D) where
  map_proj _ _ := rfl
  map_sec _ _ := rfl
  map_incl := hs.unitHom_unitAction β
  map_aug := β.fstHom_unitAction
  proj_sec x := Subtype.ext (by ext i j; simp)
  proj_incl x := Subtype.ext (by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [coe_unitHom, Matrix.algebraMap_matrix_apply, Unitization.algebraMap_eq_inl]
    · simp [coe_unitHom, Matrix.algebraMap_matrix_apply, hij])
  injective := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h := congrArg Subtype.val hx
    rw [coe_unitHom] at h
    have h₁ : x.fst = 0 := by
      obtain ⟨i⟩ := ‹Nonempty κ›
      have := congrArg (fun y : Unitization ℂ A => y.fst) (congrFun (congrFun h i) i)
      simpa [Matrix.algebraMap_matrix_apply, Unitization.algebraMap_eq_inl] using this
    rw [h₁, map_zero, zero_add] at h
    refine Unitization.ext h₁ (hs.injective (map_inr_injective (h.trans ?_)))
    ext i j <;> simp
  exists_incl_eq r c hr := by
    have hc : ∀ i j, ((r : Matrix κ κ (Unitization ℂ A)) i j).fst =
        algebraMap ℂ (Matrix κ κ ℂ) c i j := fun i j =>
      congrFun (congrFun (congrArg Subtype.val hr) i) j
    have hT : (r : Matrix κ κ (Unitization ℂ A)) - algebraMap ℂ (Matrix κ κ (Unitization ℂ A)) c =
        ((r : Matrix κ κ (Unitization ℂ A)).map fun x => x.snd).map
          fun x => (x : Unitization ℂ A) := by
      ext i j
      · rw [sub_eq_add_neg, Matrix.add_apply, Unitization.fst_add, hc]
        rcases eq_or_ne i j with rfl | hij
        · simp [Matrix.algebraMap_matrix_apply, Unitization.algebraMap_eq_inl]
        · simp [Matrix.algebraMap_matrix_apply, hij]
      · rcases eq_or_ne i j with rfl | hij
        · simp [Matrix.algebraMap_matrix_apply, Unitization.algebraMap_eq_inl, sub_eq_add_neg]
        · simp [Matrix.algebraMap_matrix_apply, hij]
    have hmem := sub_mem r.2 ((fixedAlgebra α.unitAction π).algebraMap_mem c)
    rw [hT] at hmem
    obtain ⟨d, hd⟩ := (hs.mem_iff _).1 ((intertwines_map_inr_iff α π π _).1 hmem)
    refine ⟨Unitization.inl c + (d : Unitization ℂ D), Subtype.ext ?_⟩
    rw [coe_unitHom]
    simp only [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
      Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add, hd, ← hT]
    exact add_sub_cancel _ _

variable (hπ : Continuous π) {β : AlgAction Unit D}

/-- The homomorphism with a unit adjoined. -/
def unitK0Hom : equivariantK0 β.unitAction →+ equivariantK0 α.unitAction :=
  (flattenHom hπ).comp (equivariantK0.map hs.unitHom (hs.unitHom_unitAction β))

/-- The homomorphism with a unit adjoined keeps the classes of rank zero. -/
theorem unitK0Hom_mem {x : equivariantK0 β.unitAction} (hx : x ∈ β.k0) :
    hs.unitK0Hom hπ x ∈ α.k0 := by
  show α.augmentation (hs.unitK0Hom hπ x) = 0
  have hx' : equivariantK0.map (Unitization.fstHom ℂ D) β.fstHom_unitAction x = 0 := hx
  rw [augmentation, unitK0Hom, AddMonoidHom.comp_apply, map_flattenHom]
  have hk : ∀ (g : Unit) (y : Unitization ℂ D),
      (Algebra.ofId ℂ (fixedAlgebra (1 : G →* (ℂ →ₐ[ℂ] ℂ)) π)).comp (Unitization.fstHom ℂ D)
        (β.unitAction g y) = (1 : Unit →* (fixedAlgebra (1 : G →* (ℂ →ₐ[ℂ] ℂ)) π →ₐ[ℂ]
          fixedAlgebra (1 : G →* (ℂ →ₐ[ℂ] ℂ)) π)) g
        ((Algebra.ofId ℂ (fixedAlgebra (1 : G →* (ℂ →ₐ[ℂ] ℂ)) π)).comp
          (Unitization.fstHom ℂ D) y) := fun g y => by
    rw [Subsingleton.elim g 1, map_one, map_one]
    rfl
  refine (congrArg (flattenHom hπ) ((k0_map_map_eq _ _ _ _ _ hk (fun y => Subtype.ext ?_)
    x).trans ?_)).trans (map_zero _)
  · ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [coe_unitHom, Matrix.algebraMap_matrix_apply, Unitization.algebraMap_eq_inl,
        Algebra.ofId_apply]
    · simp [coe_unitHom, Matrix.algebraMap_matrix_apply, hij, Algebra.ofId_apply]
  · exact (k0_map_map (τ := (1 : Unit →* (ℂ →ₐ[ℂ] ℂ))) _ β.fstHom_unitAction _
      (fun _ _ => rfl) hk x).symm.trans (by rw [hx', map_zero])

/-- **The homomorphism from `K_0` of the algebra of the fixed matrices** to the equivariant `K_0`
of `A`. -/
def k0Hom : β.k0 →+ α.k0 :=
  ((hs.unitK0Hom hπ).comp β.k0.subtype).codRestrict _ fun x => hs.unitK0Hom_mem hπ x.2

/-- The value of the homomorphism. -/
theorem coe_k0Hom (x : β.k0) :
    (hs.k0Hom hπ x : equivariantK0 α.unitAction) =
      hs.unitK0Hom hπ (x : equivariantK0 β.unitAction) := rfl

/-- A class of rank zero given by an idempotent on a direct summand of a multiple of the
representation comes from the algebra of the fixed matrices. -/
theorem exists_k0Hom_eq [Nonempty κ] (β : AlgAction Unit D) {ι μ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype μ] [DecidableEq μ] {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ)
    {i : Matrix (μ × κ) ι ℂ} {q : Matrix ι (μ × κ) ℂ} (hqi : q * i = 1)
    (hi : ∀ g, tensorRep (1 : G →* Matrix μ μ ℂ) π g * i = i * ρ g)
    (hq : ∀ g, ρ g * q = q * tensorRep (1 : G →* Matrix μ μ ℂ) π g)
    {e : Matrix ι ι (Unitization ℂ A)} (he : IsIdempotentElem e)
    (heq : Intertwines α.unitAction ρ ρ e) :
    ∃ z : β.k0, hs.k0Hom hπ z = relClass hρ he heq := by
  have he₀ := isIdempotentElem_scalarPart he
  have heq₀ : Intertwines α.unitAction ρ ρ (scalarPart e) := intertwines_scalarPart heq
  obtain ⟨a, ha, ha', hae⟩ := exists_flatten_idemEquiv hqi hi hq he heq
  obtain ⟨b, hb, hb', hbe⟩ := exists_flatten_idemEquiv hqi hi hq he₀ heq₀
  have hab : a.map (fixedMap π (Unitization.fstHom ℂ A) α.fstHom_unitAction) =
      b.map (fixedMap π (Unitization.fstHom ℂ A) α.fstHom_unitAction) := by
    refine flatten_injective ?_
    have key : ∀ c : Matrix μ μ (fixedAlgebra α.unitAction π),
        flatten (c.map (fixedMap π (Unitization.fstHom ℂ A) α.fstHom_unitAction)) =
          (flatten c).map (Unitization.fstHom ℂ A) := fun c => rfl
    have hε : (scalarPart e).map (Unitization.fstHom ℂ A) = e.map (Unitization.fstHom ℂ A) := by
      ext k l
      simp [scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
    rw [key, key, ha', hb', Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hε]
  obtain ⟨z, hz, hzy⟩ := (hs.isSplitQuotient β).exists_map_eq (y := classOf a ha - classOf b hb) (by
    rw [map_sub, sub_eq_zero, map_classOf, map_classOf]
    exact idemClass_of_eq _ _ _ _ _ hab)
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  rw [coe_k0Hom, coe_relClass, unitK0Hom, AddMonoidHom.comp_apply]
  refine (congrArg (flattenHom hπ) hzy).trans ?_
  rw [map_sub, flattenHom_classOf, flattenHom_classOf]
  exact congrArg₂ (· - ·) (idemClass_congr _ _ _ _ _ _ hae).symm
    (idemClass_congr _ _ _ _ _ _ hbe).symm

/-- The class over the algebra of the fixed matrices of an idempotent with a unit adjoined. -/
theorem map_unitHom_idemClass {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Unit →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {e : Matrix ι ι (Unitization ℂ D)} (he : IsIdempotentElem e)
    (heq : Intertwines β.unitAction ρ ρ e) :
    equivariantK0.map hs.unitHom (hs.unitHom_unitAction β) (idemClass β.unitAction ρ hρ e he heq) =
      classOf (e.map hs.unitHom) (isIdempotentElem_map he _) :=
  (map_idemClass hρ he heq hs.unitHom _).trans (idemClass_congr _ _ _ _ _ _
    ⟨_, _, (isIdempotentElem_map he hs.unitHom).eq, (isIdempotentElem_map he hs.unitHom).eq,
      intertwines_unit _ _ _, intertwines_unit _ _ _⟩)

end IsFixedModel

end Model

end FurtherNotions.CrossedProduct
