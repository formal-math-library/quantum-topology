/-
Partial contractions and Gaussian elimination for complexes over a preadditive category.
-/
import Mathlib.Algebra.Homology.Homotopy

/-!
# Partial contractions of complexes

Let `K` be a complex over a preadditive category and let objects `L p` be given with maps
`incl p : L p ⟶ K.X p`, `proj p : K.X p ⟶ L p` and a family `htpy p q : K.X p ⟶ K.X q` of degree
`-1` such that `incl ≫ proj = 𝟙`, `incl ≫ htpy = 0`, `htpy ≫ proj = 0` and
`proj ≫ incl + (d ≫ htpy + htpy ≫ d) = 𝟙`.  Then the `L p`, with the differential
`incl ≫ d ≫ proj`, form a complex that is homotopy equivalent to `K`
(`FoamCat.PartialContraction.homotopyEquiv`).  No finiteness, no biproducts and no further
condition on the homotopy are needed, so the same statement serves complexes of webs of any
length.
-/

open CategoryTheory HomologicalComplex

noncomputable section

universe v u

namespace FoamCat

variable {V : Type u} [Category.{v} V] [Preadditive V] {ι : Type*} {c : ComplexShape ι}

/-- A partial contraction of the complex `K`: in each degree the object `L p` is a retract of
`K.X p`, and the homotopy `htpy` contracts the rest. -/
structure PartialContraction (K : HomologicalComplex V c) (L : ι → V) where
  /-- The inclusion of the retract. -/
  incl : ∀ p, L p ⟶ K.X p
  /-- The projection to the retract. -/
  proj : ∀ p, K.X p ⟶ L p
  /-- The contraction of the rest. -/
  htpy : ∀ p q, K.X p ⟶ K.X q
  htpy_zero : ∀ p q, ¬c.Rel q p → htpy p q = 0
  incl_proj : ∀ p, incl p ≫ proj p = 𝟙 (L p)
  incl_htpy : ∀ p q, incl p ≫ htpy p q = 0
  htpy_proj : ∀ p q, htpy p q ≫ proj q = 0
  total : ∀ p, proj p ≫ incl p + (dNext p htpy + prevD p htpy) = 𝟙 (K.X p)

namespace PartialContraction

variable {K : HomologicalComplex V c} {L : ι → V} (P : PartialContraction K L)

/-- The differential of the collapsed complex. -/
def diff (p q : ι) : L p ⟶ L q := P.incl p ≫ K.d p q ≫ P.proj q

/-- The composite of the inclusion, the differential and the projection back into `K` is the
composite of the inclusion and the differential. -/
theorem incl_d_proj_incl (p q : ι) :
    P.incl p ≫ K.d p q ≫ P.proj q ≫ P.incl q = P.incl p ≫ K.d p q := by
  by_cases hpq : c.Rel p q
  · have h0 : P.incl p ≫ K.d p q ≫ P.htpy q p = 0 := by
      have h := P.incl p ≫= P.total p
      rw [dNext_eq _ hpq] at h
      have h' : P.incl p ≫ prevD p P.htpy = 0 := by
        by_cases hp : c.Rel (c.prev p) p
        · rw [prevD_eq _ hp, ← Category.assoc, P.incl_htpy, Limits.zero_comp]
        · simp [prevD, K.shape _ _ hp]
      rw [Preadditive.comp_add, Preadditive.comp_add, h', add_zero, Category.comp_id,
        reassoc_of% P.incl_proj p] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have hq := P.total q
    rw [prevD_eq _ hpq] at hq
    have h1 : K.d p q ≫ dNext q P.htpy = 0 := by
      by_cases hq' : c.Rel q (c.next q)
      · rw [dNext_eq _ hq', ← Category.assoc, K.d_comp_d, Limits.zero_comp]
      · simp [dNext, K.shape _ _ hq']
    have h := (P.incl p ≫ K.d p q) ≫= hq
    simp only [Preadditive.comp_add, Category.comp_id, Category.assoc] at h
    rw [reassoc_of% h0, h1, Limits.comp_zero, Limits.zero_comp, zero_add, add_zero] at h
    exact h
  · simp [K.shape _ _ hpq]

/-- The collapsed complex. -/
def complex : HomologicalComplex V c where
  X := L
  d := P.diff
  shape p q h := by simp [diff, K.shape _ _ h]
  d_comp_d' p q r _ _ := by
    have h := P.incl_d_proj_incl p q
    calc P.diff p q ≫ P.diff q r
        = (P.incl p ≫ K.d p q ≫ P.proj q ≫ P.incl q) ≫ K.d q r ≫ P.proj r := by simp [diff]
      _ = 0 := by rw [h]; simp

/-- The objects of the collapsed complex are the retracts. -/
@[simp] theorem complex_X (p : ι) : P.complex.X p = L p := rfl

/-- The inclusion of the collapsed complex. -/
def inclHom : P.complex ⟶ K where
  f := P.incl
  comm' p q _ := by
    show P.incl p ≫ K.d p q = (P.incl p ≫ K.d p q ≫ P.proj q) ≫ P.incl q
    simp [P.incl_d_proj_incl]

/-- The projection to the retract, followed by the inclusion and the differential and the
projection, is the differential followed by the projection. -/
theorem proj_incl_d_proj (p q : ι) :
    P.proj p ≫ P.incl p ≫ K.d p q ≫ P.proj q = K.d p q ≫ P.proj q := by
  by_cases hpq : c.Rel p q
  · have h0 : P.htpy q p ≫ K.d p q ≫ P.proj q = 0 := by
      have h := P.total q =≫ P.proj q
      rw [prevD_eq _ hpq] at h
      have h' : dNext q P.htpy ≫ P.proj q = 0 := by
        by_cases hq : c.Rel q (c.next q)
        · rw [dNext_eq _ hq, Category.assoc, P.htpy_proj, Limits.comp_zero]
        · simp [dNext, K.shape _ _ hq]
      rw [Preadditive.add_comp, Preadditive.add_comp, h', zero_add, Category.id_comp,
        Category.assoc, P.incl_proj q, Category.comp_id, Category.assoc] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have hp := P.total p
    rw [dNext_eq _ hpq] at hp
    have h1 : prevD p P.htpy ≫ K.d p q = 0 := by
      by_cases hp' : c.Rel (c.prev p) p
      · rw [prevD_eq _ hp', Category.assoc, K.d_comp_d, Limits.comp_zero]
      · simp [prevD, K.shape _ _ hp']
    have h := hp =≫ (K.d p q ≫ P.proj q)
    simp only [Preadditive.add_comp, Category.id_comp, Category.assoc] at h
    rw [h0, Limits.comp_zero, reassoc_of% h1, Limits.zero_comp, zero_add, add_zero] at h
    exact h
  · simp [K.shape _ _ hpq]

/-- The projection to the collapsed complex. -/
def projHom : K ⟶ P.complex where
  f := P.proj
  comm' p q _ := P.proj_incl_d_proj p q

/-- The collapsed complex is a retract of `K`. -/
theorem inclHom_projHom : P.inclHom ≫ P.projHom = 𝟙 P.complex := by
  ext p
  exact P.incl_proj p

/-- A partial contraction gives a homotopy equivalence between the complex and the collapsed
complex. -/
def homotopyEquiv : HomotopyEquiv K P.complex where
  hom := P.projHom
  inv := P.inclHom
  homotopyHomInvId :=
    { hom := fun p q => -P.htpy p q
      zero := fun p q h => by simp [P.htpy_zero p q h]
      comm := fun p => by
        show P.proj p ≫ P.incl p = _
        rw [eq_sub_of_add_eq (P.total p)]
        simp [dNext, prevD]
        abel }
  homotopyInvHomId := Homotopy.ofEq P.inclHom_projHom

end PartialContraction

end FoamCat
