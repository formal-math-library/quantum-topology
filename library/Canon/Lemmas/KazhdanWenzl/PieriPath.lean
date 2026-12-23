import Canon.Lemmas.KazhdanWenzl.PieriSystem
import Canon.Lemmas.KazhdanWenzl.TensorPower
import Canon.Lemmas.Semisimple.SchurMultiplicity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma

/-!
# Paths of a Pieri system and the tensor powers of its object

Let `P` be a Pieri system for an object `X` of a linear monoidal category: objects `P.T m i`
labelled level by level, the rule `P.T m i ⊗ X = ⨁ P.T (m + 1) j` over the edges `i → j`. Then
the `m`-th tensor power of `X` is the direct sum of the objects `P.T m i`, one copy for every
path from the label of level `0` to `i`.

* `KazhdanWenzl.PieriPath edge m i`, `P.Path m i`: the paths to the label `i` of level `m`.
* `P.incl m i p`, `P.proj m i p`: the inclusion of `P.T m i` into `lpow X m` and the
  projection onto it along the path `p`; `P.incl_proj_self`, `P.incl_proj_of_ne`,
  `P.sum_proj_incl`: they split the tensor power.
* `P.coeff`: the scalar of an endomorphism of `P.T m i` (`CategoryTheory.Semisimple.scalar`
  for the objects of the level `m`).
* `P.eq_sum_smul_incl`: every morphism `P.T m i ⟶ lpow X m` is a combination of the
  inclusions.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

variable {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}

/-- The paths from level `0` to a label of level `m`: sequences of labels, one at each level,
consecutive ones related by `edge`. A path to a label `j` of level `m + 1` is a label `i` of
level `m` with an edge to `j` and a path to `i`. -/
def PieriPath (edge : ∀ m, I m → I (m + 1) → Prop) : ∀ m, I m → Type
  | 0, _ => Unit
  | m + 1, j => Σ i : {i : I m // edge m i j}, PieriPath edge m i.1

namespace PieriPath

open Classical in
/-- There are finitely many paths to a label. -/
noncomputable instance fintype : ∀ (m : ℕ) (i : I m), Fintype (PieriPath edge m i)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | m + 1, j =>
    haveI : ∀ i : {i : I m // edge m i j}, Fintype (PieriPath edge m i.1) := fun i =>
      fintype m i.1
    inferInstanceAs (Fintype (Σ i : {i : I m // edge m i j}, PieriPath edge m i.1))

/-- Equality of paths is decidable. -/
noncomputable instance decidableEq (m : ℕ) (i : I m) : DecidableEq (PieriPath edge m i) :=
  Classical.decEq _

/-- There is one path to a label of level `0`. -/
instance unique (i : I 0) : Unique (PieriPath edge 0 i) :=
  inferInstanceAs (Unique Unit)

open Classical in
/-- A sum over the paths to a label of level `m + 1` is a sum over the labels of level `m`
joined to it by an edge and over the paths to these. -/
theorem sum_succ {M : Type*} [AddCommMonoid M] {m : ℕ} {j : I (m + 1)}
    (f : PieriPath edge (m + 1) j → M) :
    ∑ q, f q =
      ∑ i : I m, if h : edge m i j then ∑ p : PieriPath edge m i, f ⟨⟨i, h⟩, p⟩ else 0 := by
  have h1 : ∑ q, f q = ∑ i : {i : I m // edge m i j}, ∑ p : PieriPath edge m i.1, f ⟨i, p⟩ :=
    Fintype.sum_sigma _
  rw [h1]
  let g : I m → M := fun i =>
    if h : edge m i j then ∑ p : PieriPath edge m i, f ⟨⟨i, h⟩, p⟩ else 0
  have h2 : ∑ i : {i : I m // edge m i j}, ∑ p : PieriPath edge m i.1, f ⟨i, p⟩ =
      ∑ i : {i : I m // edge m i j}, g i.1 :=
    Fintype.sum_congr _ _ fun i => by simp only [g, dif_pos i.2]
  rw [h2, ← Finset.sum_subtype (Finset.univ.filter fun i => edge m i j) (by simp) g,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : edge m i j <;> simp [g, h]

end PieriPath

namespace PieriSystem

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C}

/-- The paths to a label of a Pieri system; they depend on the labels and the edges only. -/
abbrev Path (_P : PieriSystem k X I edge) (m : ℕ) (i : I m) : Type :=
  PieriPath edge m i

variable (P : PieriSystem k X I edge)

/-- The inclusion of the object of a label into the tensor power, along a path. -/
noncomputable def incl : ∀ (m : ℕ) (i : I m), P.Path m i → (P.T m i ⟶ lpow X m)
  | 0, i, _ => eqToHom (congrArg (P.T 0) (P.root_unique i)) ≫ P.unitIso.hom
  | m + 1, j, ⟨i, p⟩ => P.inclR i.1 j ≫ incl m i.1 p ▷ X

/-- The projection of the tensor power onto the object of a label, along a path. -/
noncomputable def proj : ∀ (m : ℕ) (i : I m), P.Path m i → (lpow X m ⟶ P.T m i)
  | 0, i, _ => P.unitIso.inv ≫ eqToHom (congrArg (P.T 0) (P.root_unique i).symm)
  | m + 1, j, ⟨i, p⟩ => proj m i.1 p ▷ X ≫ P.projR i.1 j

/-- The inclusion along a path to a label of level `m + 1`. -/
theorem incl_succ {m : ℕ} {j : I (m + 1)} (i : {i : I m // edge m i j}) (p : P.Path m i.1) :
    P.incl (m + 1) j ⟨i, p⟩ = P.inclR i.1 j ≫ P.incl m i.1 p ▷ X :=
  rfl

/-- The projection along a path to a label of level `m + 1`. -/
theorem proj_succ {m : ℕ} {j : I (m + 1)} (i : {i : I m // edge m i j}) (p : P.Path m i.1) :
    P.proj (m + 1) j ⟨i, p⟩ = P.proj m i.1 p ▷ X ≫ P.projR i.1 j :=
  rfl

/-- There are no nonzero morphisms between the objects of two different labels of one
level. -/
theorem hom_eq_zero {m : ℕ} {i i' : I m} (h : i ≠ i') (f : P.T m i ⟶ P.T m i') : f = 0 :=
  (P.orth m).eq_zero h f

/-- The inclusion along a path followed by the projection along a path to another label is
zero. -/
theorem incl_proj_of_label_ne {m : ℕ} {i i' : I m} (h : i ≠ i') (p : P.Path m i)
    (q : P.Path m i') : P.incl m i p ≫ P.proj m i' q = 0 :=
  P.hom_eq_zero h _

section Coeff

open CategoryTheory.Semisimple hiding scalar

variable {m : ℕ} {i : I m}

/-- The scalar by which an endomorphism of the object of a label acts. -/
noncomputable def coeff (f : P.T m i ⟶ P.T m i) : k :=
  Semisimple.scalar (P.scalar m) i f

/-- An endomorphism of the object of a label is its scalar times the identity. -/
theorem coeff_smul_id (f : P.T m i ⟶ P.T m i) : P.coeff f • 𝟙 (P.T m i) = f :=
  scalar_smul_id (P.scalar m) i f

/-- The scalar of a multiple of the identity. -/
@[simp]
theorem coeff_smul (c : k) : P.coeff (c • 𝟙 (P.T m i)) = c :=
  scalar_eq (P.scalar m) (P.ne_zero m i) rfl

/-- The scalar of the identity is one. -/
@[simp]
theorem coeff_id : P.coeff (𝟙 (P.T m i)) = 1 :=
  scalar_id (P.scalar m) (P.ne_zero m i)

/-- The scalar of the zero morphism is zero. -/
@[simp]
theorem coeff_zero : P.coeff (0 : P.T m i ⟶ P.T m i) = 0 :=
  scalar_zero (P.scalar m) (P.ne_zero m i)

/-- The scalar of a sum is the sum of the scalars. -/
theorem coeff_add (f g : P.T m i ⟶ P.T m i) : P.coeff (f + g) = P.coeff f + P.coeff g :=
  scalar_add (P.scalar m) (P.ne_zero m i) f g

/-- The scalar of a multiple is the multiple of the scalar. -/
theorem coeff_smul_hom (c : k) (f : P.T m i ⟶ P.T m i) : P.coeff (c • f) = c * P.coeff f :=
  scalar_smul (P.scalar m) (P.ne_zero m i) c f

end Coeff

section Splitting

variable [MonoidalPreadditive C]

/-- The inclusion along a path followed by the projection along a path to the same label is
the identity when the paths are equal and zero otherwise. -/
theorem incl_proj_aux : ∀ (m : ℕ) (i : I m) (p q : P.Path m i),
    (p = q → P.incl m i p ≫ P.proj m i q = 𝟙 (P.T m i)) ∧
      (p ≠ q → P.incl m i p ≫ P.proj m i q = 0)
  | 0, i, p, q => by
    refine ⟨fun _ => ?_, fun h => absurd (Subsingleton.elim (α := Unit) p q) h⟩
    show (eqToHom _ ≫ P.unitIso.hom) ≫ (P.unitIso.inv ≫ eqToHom _) = _
    simp
  | m + 1, j, ⟨i, p⟩, ⟨i', q⟩ => by
    have hstep : P.incl (m + 1) j ⟨i, p⟩ ≫ P.proj (m + 1) j ⟨i', q⟩ =
        P.inclR i.1 j ≫ (P.incl m i.1 p ≫ P.proj m i'.1 q) ▷ X ≫ P.projR i'.1 j := by
      show (P.inclR i.1 j ≫ P.incl m i.1 p ▷ X) ≫ (P.proj m i'.1 q ▷ X ≫ P.projR i'.1 j) = _
      rw [comp_whiskerRight]
      simp only [Category.assoc]
    rw [hstep]
    by_cases hii : i = i'
    · subst hii
      obtain ⟨h1, h2⟩ := incl_proj_aux m i.1 p q
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h1 (eq_of_heq (Sigma.mk.inj h).2), id_whiskerRight, Category.id_comp,
          P.inclR_projR i.1 j i.2]
      · rw [h2 (fun hpq => h (by rw [hpq])), MonoidalPreadditive.zero_whiskerRight,
          Limits.zero_comp, Limits.comp_zero]
    · have h0 : P.incl m i.1 p ≫ P.proj m i'.1 q = 0 :=
        P.hom_eq_zero (fun h => hii (Subtype.ext h)) _
      refine ⟨fun h => absurd (Sigma.mk.inj h).1 hii, fun _ => ?_⟩
      rw [h0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- The inclusion along a path followed by the projection along the same path is the
identity. -/
@[simp]
theorem incl_proj_self {m : ℕ} {i : I m} (p : P.Path m i) :
    P.incl m i p ≫ P.proj m i p = 𝟙 (P.T m i) :=
  (P.incl_proj_aux m i p p).1 rfl

/-- The inclusion along a path followed by the projection along another path to the same label
is zero. -/
theorem incl_proj_of_ne {m : ℕ} {i : I m} {p q : P.Path m i} (h : p ≠ q) :
    P.incl m i p ≫ P.proj m i q = 0 :=
  (P.incl_proj_aux m i p q).2 h

/-- The inclusion along a path is not zero. -/
theorem incl_ne_zero {m : ℕ} {i : I m} (p : P.Path m i) : P.incl m i p ≠ 0 := fun h =>
  P.ne_zero m i (by rw [← P.incl_proj_self p, h, Limits.zero_comp])

/-- The tensor power is the direct sum of the objects of the labels, one copy for each
path. -/
theorem sum_proj_incl : ∀ m : ℕ,
    ∑ i : I m, ∑ p : P.Path m i, P.proj m i p ≫ P.incl m i p = 𝟙 (lpow X m)
  | 0 => by
    rw [Fintype.sum_eq_single P.root fun i hi => absurd (P.root_unique i) hi,
      Fintype.sum_unique]
    show (P.unitIso.inv ≫ eqToHom _) ≫ (eqToHom _ ≫ P.unitIso.hom) = 𝟙 (𝟙_ C)
    simp
  | m + 1 => by
    have key : ∀ j : I (m + 1),
        (∑ q : P.Path (m + 1) j, P.proj (m + 1) j q ≫ P.incl (m + 1) j q :
            lpow X m ⊗ X ⟶ lpow X m ⊗ X) =
          ∑ i : I m, ∑ p : P.Path m i,
            P.proj m i p ▷ X ≫ (P.projR i j ≫ P.inclR i j) ≫ P.incl m i p ▷ X := by
      intro j
      rw [PieriPath.sum_succ]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : edge m i j
      · rw [dif_pos h]
        refine Finset.sum_congr rfl fun p _ => ?_
        show (P.proj m i p ▷ X ≫ P.projR i j) ≫ (P.inclR i j ≫ P.incl m i p ▷ X) = _
        simp only [Category.assoc]
      · rw [dif_neg h]
        refine (Finset.sum_eq_zero fun p _ => ?_).symm
        rw [P.projR_eq_zero i j h, Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]
    calc (∑ j : I (m + 1), ∑ q : P.Path (m + 1) j,
          P.proj (m + 1) j q ≫ P.incl (m + 1) j q : lpow X m ⊗ X ⟶ lpow X m ⊗ X)
        = ∑ j : I (m + 1), ∑ i : I m, ∑ p : P.Path m i,
            P.proj m i p ▷ X ≫ (P.projR i j ≫ P.inclR i j) ≫ P.incl m i p ▷ X :=
          Finset.sum_congr rfl fun j _ => key j
      _ = ∑ i : I m, ∑ p : P.Path m i, ∑ j : I (m + 1),
            P.proj m i p ▷ X ≫ (P.projR i j ≫ P.inclR i j) ≫ P.incl m i p ▷ X := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : I m, ∑ p : P.Path m i, (P.proj m i p ≫ P.incl m i p) ▷ X := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
          rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, P.sum_projR_inclR,
            Category.id_comp, comp_whiskerRight]
      _ = (∑ i : I m, ∑ p : P.Path m i, P.proj m i p ≫ P.incl m i p) ▷ X := by
          rw [sum_whiskerRight]
          exact Finset.sum_congr rfl fun i _ => (sum_whiskerRight _ _ _).symm
      _ = 𝟙 (lpow X m ⊗ X) := by rw [sum_proj_incl m, id_whiskerRight]

/-- Morphisms out of a tensor power are equal when they agree on the inclusions along all
paths. -/
theorem hom_ext_incl {m : ℕ} {Y : C} {f g : lpow X m ⟶ Y}
    (h : ∀ (i : I m) (p : P.Path m i), P.incl m i p ≫ f = P.incl m i p ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← P.sum_proj_incl m, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Category.assoc, Category.assoc, h i p]

/-- Morphisms into a tensor power are equal when they agree after the projections along all
paths. -/
theorem hom_ext_proj {m : ℕ} {Y : C} {f g : Y ⟶ lpow X m}
    (h : ∀ (i : I m) (p : P.Path m i), f ≫ P.proj m i p = g ≫ P.proj m i p) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← P.sum_proj_incl m, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Category.assoc, ← Category.assoc, h i p]

/-- A morphism from the object of a label to the tensor power is a combination of the
inclusions along the paths. -/
theorem eq_sum_smul_incl {m : ℕ} {i : I m} (f : P.T m i ⟶ lpow X m) :
    f = ∑ p : P.Path m i, P.coeff (f ≫ P.proj m i p) • P.incl m i p := by
  refine P.hom_ext_proj fun i' r => ?_
  rw [Preadditive.sum_comp]
  by_cases hi : i = i'
  · subst hi
    rw [Finset.sum_eq_single r]
    · rw [Linear.smul_comp, incl_proj_self, coeff_smul_id]
    · intro q _ hq
      rw [Linear.smul_comp, P.incl_proj_of_ne hq, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ r) h
  · rw [P.hom_eq_zero hi (f ≫ P.proj m i' r)]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    rw [Linear.smul_comp, P.incl_proj_of_label_ne hi, smul_zero]

end Splitting

end PieriSystem

end KazhdanWenzl
