import Canon.Lemmas.KTheory.GradedK0
import Canon.Lemmas.GradedModule.IdemMatrix

/-!
# Classes of homogeneous idempotent matrices in the Grothendieck group of a graded ring

A homogeneous idempotent matrix `p` over a `ℤ`-graded ring `A`, with shifts `d`, cuts out the
finitely generated graded projective module `(⊕ᵢ A{dᵢ}) p`. Every finitely generated graded
projective module is of this form, two such modules are isomorphic exactly when the matrices
are equivalent, and block sums give direct sums. Hence a homomorphism out of the Grothendieck
group `KTheory.GradedK0 𝒜` can be given by a formula on homogeneous idempotent matrices that is
invariant under equivalence and additive on block sums.

## Main definitions

* `IdemModule.Datum 𝒜 ι`: a homogeneous idempotent matrix indexed by `ι`, with its shifts.
* `IdemModule.gradedModule`, `IdemModule.Datum.module`: the graded module `(⊕ᵢ A{dᵢ}) p`.
* `KTheory.GradedK0.ofMatrix d p hp hd`, `KTheory.GradedK0.ofIdem P`: its class.
* `KTheory.GradedK0.liftIdem`, `KTheory.GradedK0.liftIdem₂`: homomorphisms out of the
  Grothendieck group, in one and in two variables, from formulas on idempotent matrices.
-/

universe u w u' w' u'' w''

open CategoryTheory GradedModuleCatB

namespace IdemModule

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]

/-- The graded module `(⊕ᵢ A{dᵢ}) p` cut out by a homogeneous matrix `p` with shifts `d`: the
row vectors `v` with `v p = v`; such a vector has degree `m` when each entry `v i` has degree
`m - d i`, so that the `i`-th basis vector has degree `d i`. -/
def gradedModule (𝒜 : ℤ → σ) [GradedRing 𝒜] {ι : Type} [Fintype ι] (d : ι → ℤ)
    (p : Matrix ι ι A) (hd : IsHomog 𝒜 d d p) : GradedModuleCatB 𝒜 where
  carrier := carrier p
  deg := piece 𝒜 d p
  isInternal := by
    classical
    exact isInternal hd
  smul_mem := fun ha hm => (gradedSMul d p).smul_mem ha hm

/-- A homogeneous idempotent matrix over a graded ring `A`, with its shifts: an idempotent
matrix `matrix` indexed by a finite type `ι` and integers `shift i` such that the entry at
`(i, j)` has degree `shift i - shift j`. It is the datum of the finitely generated graded
projective module `(⊕ᵢ A{shift i}) matrix`. -/
structure Datum (𝒜 : ℤ → σ) (ι : Type) [Fintype ι] where
  /-- The shifts of the free summands. -/
  shift : ι → ℤ
  /-- The idempotent matrix. -/
  matrix : Matrix ι ι A
  /-- The matrix is idempotent. -/
  idem : matrix * matrix = matrix
  /-- The entry at `(i, j)` has degree `shift i - shift j`. -/
  homog : IsHomog 𝒜 shift shift matrix

namespace Datum

variable {𝒜 : ℤ → σ} [GradedRing 𝒜] {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- The graded module cut out by a homogeneous idempotent matrix `p` with shifts `d`: the row
vectors `v` with `v p = v`; such a vector has degree `m` when each entry `v i` has degree
`m - d i`. -/
def module (P : Datum 𝒜 ι) : GradedModuleCatB 𝒜 :=
  gradedModule 𝒜 P.shift P.matrix P.homog

/-- The module cut out by a homogeneous idempotent matrix is finitely generated projective. -/
theorem isFGProjective_module (P : Datum 𝒜 ι) : isFGProjective 𝒜 P.module :=
  ⟨IdemModule.finite P.idem, IdemModule.projective P.idem⟩

/-- The module cut out by a homogeneous idempotent matrix, as a finitely generated graded
projective module. -/
def obj (P : Datum 𝒜 ι) : (isFGProjective 𝒜).FullSubcategory :=
  ⟨P.module, P.isFGProjective_module⟩

/-- The modules cut out by two homogeneous idempotent matrices are isomorphic exactly when the
matrices are equivalent. -/
theorem nonempty_iso_iff (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') :
    Nonempty (P.module ≅ P'.module) ↔ Equivalent 𝒜 P.shift P.matrix P'.shift P'.matrix := by
  classical
  constructor
  · rintro ⟨e⟩
    exact Equivalent.of_equiv P.idem P.homog P'.idem P'.homog (linearEquivOfIso e)
      (linearEquivOfIso_mem_deg e)
  · intro h
    obtain ⟨e, he⟩ := h.exists_equiv P.idem P'.idem
    exact ⟨isoOfLinearEquiv (M := P.module) (N := P'.module) e he⟩

/-- The block diagonal sum of two homogeneous idempotent matrices. -/
def sum (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') : Datum 𝒜 (ι ⊕ ι') where
  shift := Sum.elim P.shift P'.shift
  matrix := Matrix.fromBlocks P.matrix 0 0 P'.matrix
  idem := fromBlocks_mul_self P.idem P'.idem
  homog := isHomog_fromBlocks 𝒜 P.homog P'.homog

/-- The module cut out by a block diagonal sum is the product of the modules cut out by the
blocks. -/
theorem nonempty_sum_iso (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') :
    Nonempty ((P.sum P').module ≅ prod P.module P'.module) :=
  ⟨isoOfLinearEquiv (M := (P.sum P').module) (N := prod P.module P'.module)
    (prodEquiv P.matrix P'.matrix) (prodEquiv_mem_piece_iff 𝒜 P.matrix P'.matrix)⟩

/-- Every finitely generated graded projective module is isomorphic to the module cut out by a
homogeneous idempotent matrix. -/
theorem exists_iso_module (M : (isFGProjective 𝒜).FullSubcategory) :
    ∃ (n : ℕ) (P : Datum 𝒜 (Fin n)), Nonempty (M.obj ≅ P.module) := by
  obtain ⟨hfin, hproj⟩ := M.property
  let _ : DirectSum.Decomposition M.obj.deg := M.obj.isInternal.chooseDecomposition
  have : SetLike.GradedSMul 𝒜 M.obj.deg := ⟨fun _ _ _ _ ha hm => M.obj.smul_mem ha hm⟩
  obtain ⟨n, d, p, hp, hh, e, he⟩ := exists_linearEquiv_carrier 𝒜 M.obj.deg
  exact ⟨n, ⟨d, p, hp, hh⟩, ⟨isoOfLinearEquiv (N := Datum.module ⟨d, p, hp, hh⟩) e he⟩⟩

end Datum

end IdemModule

namespace KTheory

namespace GradedK0

open IdemModule

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- The class in the Grothendieck group of the finitely generated graded projective module
`(⊕ᵢ A{dᵢ}) p` cut out by a homogeneous idempotent matrix `p` with shifts `d`. -/
def ofMatrix (d : ι → ℤ) (p : Matrix ι ι A) (hp : p * p = p) (hd : IsHomog 𝒜 d d p) :
    GradedK0 𝒜 :=
  GradedK0.of (gradedModule 𝒜 d p hd) ⟨IdemModule.finite hp, IdemModule.projective hp⟩

/-- The class in the Grothendieck group of the graded module cut out by a homogeneous
idempotent matrix. -/
def ofIdem (P : Datum 𝒜 ι) : GradedK0 𝒜 :=
  SplitK0.of P.obj

theorem ofIdem_eq_ofMatrix (P : Datum 𝒜 ι) :
    ofIdem P = ofMatrix P.shift P.matrix P.idem P.homog := rfl

theorem ofMatrix_eq_ofIdem (d : ι → ℤ) (p : Matrix ι ι A) (hp : p * p = p)
    (hd : IsHomog 𝒜 d d p) : ofMatrix d p hp hd = ofIdem ⟨d, p, hp, hd⟩ := rfl

/-- The class of a homogeneous idempotent matrix depends only on the shifts and the matrix. -/
theorem ofMatrix_congr {d d' : ι → ℤ} {p p' : Matrix ι ι A} (hd : d = d') (hp : p = p')
    (h₁ : p * p = p) (h₂ : IsHomog 𝒜 d d p) (h₁' : p' * p' = p') (h₂' : IsHomog 𝒜 d' d' p') :
    ofMatrix d p h₁ h₂ = ofMatrix d' p' h₁' h₂' := by
  subst hd; subst hp; rfl

/-- Equivalent homogeneous idempotent matrices have the same class. -/
theorem ofIdem_eq_of_equivalent {P : Datum 𝒜 ι} {P' : Datum 𝒜 ι'}
    (h : Equivalent 𝒜 P.shift P.matrix P'.shift P'.matrix) : ofIdem P = ofIdem P' := by
  obtain ⟨e⟩ := (P.nonempty_iso_iff P').2 h
  exact of_iso (P := P.obj) (Q := P'.obj) e

/-- The class of a block diagonal sum is the sum of the classes. -/
theorem ofIdem_sum (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') :
    ofIdem (P.sum P') = ofIdem P + ofIdem P' := by
  obtain ⟨e⟩ := P.nonempty_sum_iso P'
  exact of_eq_add (P := (P.sum P').obj) (Q := P.obj) (R := P'.obj) e

/-- Every class of a finitely generated graded projective module is the class of a homogeneous
idempotent matrix. -/
theorem exists_of_eq_ofIdem (M : (isFGProjective 𝒜).FullSubcategory) :
    ∃ (n : ℕ) (P : Datum 𝒜 (Fin n)), (SplitK0.of M : GradedK0 𝒜) = ofIdem P := by
  obtain ⟨n, P, ⟨e⟩⟩ := Datum.exists_iso_module M
  exact ⟨n, P, of_iso (P := M) (Q := P.obj) e⟩

/-- Two homomorphisms on the Grothendieck group that agree on the classes of homogeneous
idempotent matrices are equal. -/
theorem hom_ext_ofIdem {G : Type*} [AddCommGroup G] {f g : GradedK0 𝒜 →+ G}
    (h : ∀ (n : ℕ) (P : Datum 𝒜 (Fin n)), f (ofIdem P) = g (ofIdem P)) : f = g := by
  refine hom_ext fun M => ?_
  obtain ⟨n, P, hP⟩ := exists_of_eq_ofIdem M
  rw [hP, h]

/-- Two homomorphisms on the Grothendieck group that agree on the classes of homogeneous
idempotent matrices are equal. -/
theorem hom_ext_ofMatrix {G : Type*} [AddCommGroup G] {f g : GradedK0 𝒜 →+ G}
    (h : ∀ (n : ℕ) (d : Fin n → ℤ) (p : Matrix (Fin n) (Fin n) A) (hp : p * p = p)
      (hd : IsHomog 𝒜 d d p), f (ofMatrix d p hp hd) = g (ofMatrix d p hp hd)) : f = g :=
  hom_ext_ofIdem fun n P => h n P.shift P.matrix P.idem P.homog

section Lift

variable {G : Type*} [AddCommGroup G]

/-- A homomorphism out of the Grothendieck group of a graded ring, given by a formula `f` on
homogeneous idempotent matrices: the class of a finitely generated graded projective module is
sent to the value of `f` at a matrix that cuts out an isomorphic module. The formula has to be
invariant under equivalence of matrices, so that the value does not depend on the matrix, and
additive on block sums. -/
noncomputable def liftIdem (f : ∀ (ι : Type) [Fintype ι], Datum 𝒜 ι → G)
    (hequiv : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι'),
      Equivalent 𝒜 P.shift P.matrix P'.shift P'.matrix → f ι P = f ι' P')
    (hsum : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι'),
      f (ι ⊕ ι') (P.sum P') = f ι P + f ι' P') : GradedK0 𝒜 →+ G :=
  lift (fun M => f (Fin (Datum.exists_iso_module M).choose)
      (Datum.exists_iso_module M).choose_spec.choose)
    (by
      rintro M N ⟨e⟩
      obtain ⟨eM⟩ := (Datum.exists_iso_module M).choose_spec.choose_spec
      obtain ⟨eN⟩ := (Datum.exists_iso_module N).choose_spec.choose_spec
      exact hequiv _ _ _ _ ((Datum.nonempty_iso_iff _ _).1 ⟨eM.symm ≪≫ e ≪≫ eN⟩))
    (by
      intro M N
      obtain ⟨eM⟩ := (Datum.exists_iso_module M).choose_spec.choose_spec
      obtain ⟨eN⟩ := (Datum.exists_iso_module N).choose_spec.choose_spec
      obtain ⟨eMN⟩ := (Datum.exists_iso_module (fgProd M N)).choose_spec.choose_spec
      obtain ⟨es⟩ := Datum.nonempty_sum_iso (Datum.exists_iso_module M).choose_spec.choose
        (Datum.exists_iso_module N).choose_spec.choose
      rw [← hsum]
      refine hequiv _ _ _ _ ((Datum.nonempty_iso_iff _ _).1 ⟨eMN.symm ≪≫ ?_ ≪≫ es.symm⟩)
      exact isoOfLinearEquiv (M := prod M.obj N.obj) (N := prod (Datum.module _) (Datum.module _))
        (LinearEquiv.prodCongr (linearEquivOfIso eM) (linearEquivOfIso eN))
        (fun n x => and_congr (linearEquivOfIso_mem_deg eM n x.1)
          (linearEquivOfIso_mem_deg eN n x.2)))

/-- The homomorphism `liftIdem f` takes the value of `f` on the class of a homogeneous
idempotent matrix. -/
theorem liftIdem_ofIdem (f : ∀ (ι : Type) [Fintype ι], Datum 𝒜 ι → G)
    (hequiv : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι'),
      Equivalent 𝒜 P.shift P.matrix P'.shift P'.matrix → f ι P = f ι' P')
    (hsum : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι'),
      f (ι ⊕ ι') (P.sum P') = f ι P + f ι' P') (P : Datum 𝒜 ι) :
    liftIdem f hequiv hsum (ofIdem P) = f ι P := by
  obtain ⟨e⟩ := (Datum.exists_iso_module P.obj).choose_spec.choose_spec
  exact (lift_of _ _ _ P.obj).trans (hequiv _ _ _ _ ((Datum.nonempty_iso_iff _ _).1 ⟨e.symm⟩))

/-- A homomorphism in two variables out of the Grothendieck groups of two graded rings, given
by a formula on pairs of homogeneous idempotent matrices that is invariant under equivalence
and additive on block sums in each variable. -/
noncomputable def liftIdem₂ {B : Type u'} [Ring B] {σ' : Type w'} [SetLike σ' B]
    [AddSubgroupClass σ' B] {ℬ : ℤ → σ'} [GradedRing ℬ]
    (f : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'], Datum 𝒜 ι → Datum ℬ ι' → G)
    (hequiv₁ : ∀ (ι κ ι' : Type) [Fintype ι] [Fintype κ] [Fintype ι'] (P : Datum 𝒜 ι)
      (Q : Datum 𝒜 κ) (P' : Datum ℬ ι'),
      Equivalent 𝒜 P.shift P.matrix Q.shift Q.matrix → f ι ι' P P' = f κ ι' Q P')
    (hequiv₂ : ∀ (ι ι' κ' : Type) [Fintype ι] [Fintype ι'] [Fintype κ'] (P : Datum 𝒜 ι)
      (P' : Datum ℬ ι') (Q' : Datum ℬ κ'),
      Equivalent ℬ P'.shift P'.matrix Q'.shift Q'.matrix → f ι ι' P P' = f ι κ' P Q')
    (hsum₁ : ∀ (ι κ ι' : Type) [Fintype ι] [Fintype κ] [Fintype ι'] (P : Datum 𝒜 ι)
      (Q : Datum 𝒜 κ) (P' : Datum ℬ ι'),
      f (ι ⊕ κ) ι' (P.sum Q) P' = f ι ι' P P' + f κ ι' Q P')
    (hsum₂ : ∀ (ι ι' κ' : Type) [Fintype ι] [Fintype ι'] [Fintype κ'] (P : Datum 𝒜 ι)
      (P' : Datum ℬ ι') (Q' : Datum ℬ κ'),
      f ι (ι' ⊕ κ') P (P'.sum Q') = f ι ι' P P' + f ι κ' P Q') :
    GradedK0 𝒜 →+ GradedK0 ℬ →+ G :=
  liftIdem
    (fun ι _ P => liftIdem (fun ι' _ P' => f ι ι' P P')
      (fun ι' κ' _ _ P' Q' h => hequiv₂ ι ι' κ' P P' Q' h)
      (fun ι' κ' _ _ P' Q' => hsum₂ ι ι' κ' P P' Q'))
    (fun ι κ _ _ P Q h => hom_ext_ofIdem fun n P' => by
      rw [liftIdem_ofIdem, liftIdem_ofIdem]
      exact hequiv₁ ι κ (Fin n) P Q P' h)
    (fun ι κ _ _ P Q => hom_ext_ofIdem fun n P' => by
      rw [AddMonoidHom.add_apply, liftIdem_ofIdem, liftIdem_ofIdem, liftIdem_ofIdem]
      exact hsum₁ ι κ (Fin n) P Q P')

/-- The homomorphism `liftIdem₂ f` takes the value of `f` on the classes of two homogeneous
idempotent matrices. -/
theorem liftIdem₂_ofIdem {B : Type u'} [Ring B] {σ' : Type w'} [SetLike σ' B]
    [AddSubgroupClass σ' B] {ℬ : ℤ → σ'} [GradedRing ℬ]
    (f : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'], Datum 𝒜 ι → Datum ℬ ι' → G)
    (hequiv₁ : ∀ (ι κ ι' : Type) [Fintype ι] [Fintype κ] [Fintype ι'] (P : Datum 𝒜 ι)
      (Q : Datum 𝒜 κ) (P' : Datum ℬ ι'),
      Equivalent 𝒜 P.shift P.matrix Q.shift Q.matrix → f ι ι' P P' = f κ ι' Q P')
    (hequiv₂ : ∀ (ι ι' κ' : Type) [Fintype ι] [Fintype ι'] [Fintype κ'] (P : Datum 𝒜 ι)
      (P' : Datum ℬ ι') (Q' : Datum ℬ κ'),
      Equivalent ℬ P'.shift P'.matrix Q'.shift Q'.matrix → f ι ι' P P' = f ι κ' P Q')
    (hsum₁ : ∀ (ι κ ι' : Type) [Fintype ι] [Fintype κ] [Fintype ι'] (P : Datum 𝒜 ι)
      (Q : Datum 𝒜 κ) (P' : Datum ℬ ι'),
      f (ι ⊕ κ) ι' (P.sum Q) P' = f ι ι' P P' + f κ ι' Q P')
    (hsum₂ : ∀ (ι ι' κ' : Type) [Fintype ι] [Fintype ι'] [Fintype κ'] (P : Datum 𝒜 ι)
      (P' : Datum ℬ ι') (Q' : Datum ℬ κ'),
      f ι (ι' ⊕ κ') P (P'.sum Q') = f ι ι' P P' + f ι κ' P Q')
    (P : Datum 𝒜 ι) (P' : Datum ℬ ι') :
    liftIdem₂ f hequiv₁ hequiv₂ hsum₁ hsum₂ (ofIdem P) (ofIdem P') = f ι ι' P P' := by
  rw [liftIdem₂, liftIdem_ofIdem, liftIdem_ofIdem]

end Lift

end GradedK0

end KTheory
