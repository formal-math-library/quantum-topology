import Canon.Lemmas.KTheory.IdemOperations
import Mathlib.Algebra.DirectSum.Ring

/-!
# The graded ring of Grothendieck groups of a family of graded rings

Let `A ν` be a family of `ℤ`-graded rings indexed by an additive monoid, with biadditive maps
`j ν ν' : A ν × A ν' → A (ν + ν')` that are multiplicative, add degrees, and are associative
and unital up to the identifications `A (ν + ν' + ν'') = A (ν + (ν' + ν''))`,
`A (0 + ν) = A ν = A (ν + 0)`. Then the products of the Grothendieck groups
`KTheory.GradedK0 (𝒜 ν)` induced by the maps `j ν ν'` are associative, with the class of the
ring `A 0` as unit, up to the same identifications: these are the laws of a graded ring in the
sense of `DirectSum.GRing`.
-/

universe u w

namespace KTheory

namespace GradedK0

open IdemModule

section Cast

variable {Γ : Type*} {A : Γ → Type u} [∀ ν, Ring (A ν)] {σ : Γ → Type w}
  [∀ ν, SetLike (σ ν) (A ν)] [∀ ν, AddSubgroupClass (σ ν) (A ν)] (𝒜 : ∀ ν, ℤ → σ ν)
  [∀ ν, GradedRing (𝒜 ν)] {ι : Type} [Fintype ι]

/-- The transport of a homogeneous idempotent matrix along an equality of indices. -/
def castDatum {ν μ : Γ} (h : ν = μ) (P : Datum (𝒜 ν) ι) : Datum (𝒜 μ) ι :=
  h ▸ P

omit [∀ ν, GradedRing (𝒜 ν)] [∀ ν, AddSubgroupClass (σ ν) (A ν)] in
theorem castDatum_shift {ν μ : Γ} (h : ν = μ) (P : Datum (𝒜 ν) ι) :
    (castDatum 𝒜 h P).shift = P.shift := by
  subst h
  rfl

omit [∀ ν, GradedRing (𝒜 ν)] [∀ ν, AddSubgroupClass (σ ν) (A ν)] in
theorem castDatum_matrix {ν μ : Γ} (h : ν = μ) (P : Datum (𝒜 ν) ι) (i k : ι) :
    (castDatum 𝒜 h P).matrix i k = cast (congrArg A h) (P.matrix i k) := by
  subst h
  rfl

/-- The transport of classes along an equality of indices. -/
def castHom {ν μ : Γ} (h : ν = μ) : GradedK0 (𝒜 ν) →+ GradedK0 (𝒜 μ) :=
  h ▸ AddMonoidHom.id _

theorem castHom_ofIdem {ν μ : Γ} (h : ν = μ) (P : Datum (𝒜 ν) ι) :
    castHom 𝒜 h (ofIdem P) = ofIdem (castDatum 𝒜 h P) := by
  subst h
  rfl

theorem mk_castHom {ν μ : Γ} (h : ν = μ) (x : GradedK0 (𝒜 ν)) :
    (GradedMonoid.mk μ (castHom 𝒜 h x) : GradedMonoid fun ν => GradedK0 (𝒜 ν)) =
      GradedMonoid.mk ν x := by
  subst h
  rfl

end Cast

section Ring

variable {Γ : Type*} [AddMonoid Γ] {A : Γ → Type u} [∀ ν, Ring (A ν)] {σ : Γ → Type w}
  [∀ ν, SetLike (σ ν) (A ν)] [∀ ν, AddSubgroupClass (σ ν) (A ν)] (𝒜 : ∀ ν, ℤ → σ ν)
  [∀ ν, GradedRing (𝒜 ν)]
  (j : ∀ ν ν', A ν →+ A ν' →+ A (ν + ν'))
  (hj : ∀ ν ν' a a' b b', j ν ν' (a * a') (b * b') = j ν ν' a b * j ν ν' a' b')
  (hdeg : ∀ ν ν' (m n : ℤ) (a : A ν) (b : A ν'), a ∈ 𝒜 ν m → b ∈ 𝒜 ν' n →
    j ν ν' a b ∈ 𝒜 (ν + ν') (m + n))

/-- The unit of the graded ring of Grothendieck groups: the class of the ring `A 0` as a module
over itself. -/
def unitClass : GradedK0 (𝒜 (0 : Γ)) :=
  ofIdem (Datum.single (1 : A 0) (one_mul 1) SetLike.GradedOne.one_mem 0)

include hj hdeg in
/-- The product of classes is associative up to the identification of indices. -/
theorem extProd_assoc
    (hassoc : ∀ ν ν' ν'' (a : A ν) (b : A ν') (c : A ν''),
      cast (congrArg A (add_assoc ν ν' ν'')) (j (ν + ν') ν'' (j ν ν' a b) c) =
        j ν (ν' + ν'') a (j ν' ν'' b c))
    {ν ν' ν'' : Γ} (x : GradedK0 (𝒜 ν)) (y : GradedK0 (𝒜 ν')) (z : GradedK0 (𝒜 ν'')) :
    castHom 𝒜 (add_assoc ν ν' ν'')
        (extProd (j (ν + ν') ν'') (hj _ _) (hdeg _ _)
          (extProd (j ν ν') (hj _ _) (hdeg _ _) x y) z) =
      extProd (j ν (ν' + ν'')) (hj _ _) (hdeg _ _) x
        (extProd (j ν' ν'') (hj _ _) (hdeg _ _) y z) := by
  have hx : (castHom 𝒜 (add_assoc ν ν' ν'')).comp
      (((extProd (j (ν + ν') ν'') (hj _ _) (hdeg _ _)).flip z).comp
        ((extProd (j ν ν') (hj _ _) (hdeg _ _)).flip y)) =
      (extProd (j ν (ν' + ν'')) (hj _ _) (hdeg _ _)).flip
        (extProd (j ν' ν'') (hj _ _) (hdeg _ _) y z) := by
    refine hom_ext_ofIdem fun n P => ?_
    have hy : (castHom 𝒜 (add_assoc ν ν' ν'')).comp
        (((extProd (j (ν + ν') ν'') (hj _ _) (hdeg _ _)).flip z).comp
          (extProd (j ν ν') (hj _ _) (hdeg _ _) (ofIdem P))) =
        (extProd (j ν (ν' + ν'')) (hj _ _) (hdeg _ _) (ofIdem P)).comp
          ((extProd (j ν' ν'') (hj _ _) (hdeg _ _)).flip z) := by
      refine hom_ext_ofIdem fun n' P' => ?_
      have hz : (castHom 𝒜 (add_assoc ν ν' ν'')).comp
          (extProd (j (ν + ν') ν'') (hj _ _) (hdeg _ _)
            (extProd (j ν ν') (hj _ _) (hdeg _ _) (ofIdem P) (ofIdem P'))) =
          (extProd (j ν (ν' + ν'')) (hj _ _) (hdeg _ _) (ofIdem P)).comp
            (extProd (j ν' ν'') (hj _ _) (hdeg _ _) (ofIdem P')) := by
        refine hom_ext_ofIdem fun n'' P'' => ?_
        simp only [AddMonoidHom.comp_apply, extProd_ofIdem, castHom_ofIdem]
        refine ofIdem_eq_of_reindex (Equiv.prodAssoc (Fin n) (Fin n') (Fin n'')) ?_ ?_
        · rw [castDatum_shift]
          funext x
          obtain ⟨i, i', i''⟩ := x
          simp [Datum.kron, prodShift, add_assoc]
        · ext ⟨i, i', i''⟩ ⟨k, k', k''⟩
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
            castDatum_matrix]
          exact hassoc ν ν' ν'' _ _ _
      exact DFunLike.congr_fun hz z
    exact DFunLike.congr_fun hy y
  exact DFunLike.congr_fun hx x

include hj hdeg in
/-- The class of `A 0` is a left unit up to the identification of indices. -/
theorem unitClass_extProd
    (hone : ∀ ν (b : A ν), cast (congrArg A (zero_add ν)) (j 0 ν 1 b) = b)
    {ν : Γ} (x : GradedK0 (𝒜 ν)) :
    castHom 𝒜 (zero_add ν) (extProd (j 0 ν) (hj _ _) (hdeg _ _) (unitClass 𝒜) x) = x := by
  have hx : (castHom 𝒜 (zero_add ν)).comp (extProd (j 0 ν) (hj _ _) (hdeg _ _) (unitClass 𝒜)) =
      AddMonoidHom.id _ := by
    refine hom_ext_ofIdem fun n P => ?_
    simp only [AddMonoidHom.comp_apply, unitClass, extProd_ofIdem, castHom_ofIdem,
      AddMonoidHom.id_apply]
    refine ofIdem_eq_of_reindex (Equiv.punitProd (Fin n)) ?_ ?_
    · rw [castDatum_shift]
      funext i
      simp [Datum.kron, prodShift, Datum.single]
    · ext i k
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, castDatum_matrix]
      exact hone ν _
  exact DFunLike.congr_fun hx x

include hj hdeg in
/-- The class of `A 0` is a right unit up to the identification of indices. -/
theorem extProd_unitClass
    (hone : ∀ ν (a : A ν), cast (congrArg A (add_zero ν)) (j ν 0 a 1) = a)
    {ν : Γ} (x : GradedK0 (𝒜 ν)) :
    castHom 𝒜 (add_zero ν) (extProd (j ν 0) (hj _ _) (hdeg _ _) x (unitClass 𝒜)) = x := by
  have hx : (castHom 𝒜 (add_zero ν)).comp
      ((extProd (j ν 0) (hj _ _) (hdeg _ _)).flip (unitClass 𝒜)) = AddMonoidHom.id _ := by
    refine hom_ext_ofIdem fun n P => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, unitClass, extProd_ofIdem,
      castHom_ofIdem, AddMonoidHom.id_apply]
    refine ofIdem_eq_of_reindex (Equiv.prodPUnit (Fin n)) ?_ ?_
    · rw [castDatum_shift]
      funext i
      simp [Datum.kron, prodShift, Datum.single]
    · ext i k
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, castDatum_matrix]
      exact hone ν _
  exact DFunLike.congr_fun hx x

end Ring

end GradedK0

end KTheory
