import Canon.Lemmas.KazhdanWenzl.PieriPower
import Canon.Lemmas.KazhdanWenzl.PieriTransfer
import Canon.Lemmas.KazhdanWenzl.YoungChains

/-!
# Pieri systems of the type of `SL_n`

Let `P` be a Pieri system for an object `X` (`Canon/Lemmas/KazhdanWenzl/PieriSystem.lean`).

* `KazhdanWenzl.PieriSystem.isoOfLabelChain`: along a chain of labels that reaches the level
  `1`, the object `X` is isomorphic to the object of the chain at the level `1`; so `X` is
  simple when the objects of the system are (`KazhdanWenzl.PieriSystem.simple_of_labelChain`).
* `KazhdanWenzl.PieriSystem.detIncl`, `KazhdanWenzl.PieriSystem.detProj`: if the object of a
  chain of labels at the level `n` is isomorphic to the unit object, the unit object is a direct
  summand of the `n`-th tensor power of `X`, with idempotent the idempotent `z n` of the ladder
  of the chain.
* `KazhdanWenzl.IsSLnType`: a Pieri system with the labels of `SL_n` whose objects exhaust the
  simple objects, whose object at a label `c` of the level `n` is the unit object, and whose
  objects at levels that are not congruent modulo `n` have no nonzero morphisms between them.
* `KazhdanWenzl.IsSLnType.exists_retract_lpow`, `KazhdanWenzl.IsSLnType.hom_lpow_eq_zero`,
  `KazhdanWenzl.IsSLnType.simple`, `KazhdanWenzl.IsSLnType.exists_det`: every simple object is
  a retract of a tensor power of `X`; tensor powers whose exponents are not congruent modulo `n`
  have no nonzero morphisms between them; `X` is simple; the unit object is a direct summand of
  the `n`-th tensor power, cut out by the idempotent of the column chain.
* `KazhdanWenzl.IsSLnType.exists_of_ringEquiv`: the property passes along an isomorphism of
  Grothendieck rings that matches the classes of the simple objects.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat TensorCat.GrothendieckRing

universe w v u v₁ u₁ v₂ u₂

namespace PieriSystem

section Chain

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C} {I : ℕ → Type} [∀ m, Fintype (I m)]
  {edge : ∀ m, I m → I (m + 1) → Prop}

/-- Along a chain of labels that reaches the level `1`, the object `X` is isomorphic to the
object of the chain at the level `1`: the unit object is the object of the level `0`, and the
label of the chain is its only successor. -/
def isoOfLabelChain (P : PieriSystem k X I edge) {M : ℕ∞} (lc : LabelChain edge M)
    (hM : 1 ≤ M) : X ≅ P.T 1 (lc.c 1) where
  hom := (λ_ X).inv ≫ (P.ladder lc).unitIso.inv ▷ X ≫ (P.ladder lc).b 0
  inv := (P.ladder lc).a 0 ≫ (P.ladder lc).unitIso.hom ▷ X ≫ (λ_ X).hom
  hom_inv_id := by
    have h := (P.ladder lc).sum_zero
    simp only [Category.assoc]
    rw [reassoc_of% h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    have h := (P.ladder lc).a_b 0 (by exact_mod_cast hM)
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    exact h

/-- The morphism from the unit object to the `n`-th tensor power of `X` given by an
isomorphism from the object of a chain of labels at the level `n` to the unit object. -/
def detIncl (P : PieriSystem k X I edge) {M : ℕ∞} (lc : LabelChain edge M) {n : ℕ}
    (e : P.T n (lc.c n) ≅ 𝟙_ C) : 𝟙_ C ⟶ lpow X n :=
  e.inv ≫ (P.ladder lc).incl n

/-- The morphism from the `n`-th tensor power of `X` to the unit object given by an
isomorphism from the object of a chain of labels at the level `n` to the unit object. -/
def detProj (P : PieriSystem k X I edge) {M : ℕ∞} (lc : LabelChain edge M) {n : ℕ}
    (e : P.T n (lc.c n) ≅ 𝟙_ C) : lpow X n ⟶ 𝟙_ C :=
  (P.ladder lc).proj n ≫ e.hom

/-- Up to the level of the chain, the unit object is a retract of the `n`-th tensor power. -/
theorem detIncl_detProj (P : PieriSystem k X I edge) {M : ℕ∞} (lc : LabelChain edge M) {n : ℕ}
    (hn : (n : ℕ∞) ≤ M) (e : P.T n (lc.c n) ≅ 𝟙_ C) :
    P.detIncl lc e ≫ P.detProj lc e = 𝟙 (𝟙_ C) := by
  have h := (P.ladder lc).incl_proj n hn
  simp only [detIncl, detProj, Category.assoc]
  rw [reassoc_of% h, Iso.inv_hom_id]

/-- Up to the level of the chain, the idempotent of the `n`-th tensor power that factors
through the unit object is the idempotent `z n` of the ladder of the chain. -/
theorem detProj_detIncl (P : PieriSystem k X I edge) {M : ℕ∞} (lc : LabelChain edge M) {n : ℕ}
    (hn : (n : ℕ∞) ≤ M) (e : P.T n (lc.c n) ≅ 𝟙_ C) :
    P.detProj lc e ≫ P.detIncl lc e = (P.ladder lc).z n := by
  simp only [detIncl, detProj, Category.assoc]
  rw [Iso.hom_inv_id_assoc, Ladder.z_of_le _ hn]

end Chain

section Simple

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsLocallyFinite k C] [IsSemisimple C] {X : C}
  {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}

/-- In a locally finite semisimple category over an algebraically closed field, the object `X`
of a Pieri system with a chain of labels that reaches the level `1` is simple. -/
theorem simple_of_labelChain (P : PieriSystem k X I edge) {M : ℕ∞} (lc : LabelChain edge M)
    (hM : 1 ≤ M) : Simple X :=
  have := P.simple_T 1 (lc.c 1)
  Simple.of_iso (P.isoOfLabelChain lc hM)

end Simple

end PieriSystem

section SLn

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A Pieri system with the labels of `SL_n` is of the type of `SL_n`, with determinant label
`c`, when its objects exhaust the simple objects up to isomorphism, its object at the label `c`
of the level `n` is isomorphic to the unit object, and there are nonzero morphisms between its
objects only at levels that are congruent modulo `n`. -/
structure IsSLnType (n : ℕ) (c : YDn n n) {X : C}
    (P : PieriSystem k X (YDn n) (YDn.edge n)) : Prop where
  exhaust : ∀ Z : C, Simple Z → ∃ (m : ℕ) (μ : YDn n m), Nonempty (Z ≅ P.T m μ)
  det : Nonempty (P.T n c ≅ 𝟙_ C)
  level : ∀ (m m' : ℕ) (μ : YDn n m) (μ' : YDn n m') (f : P.T m μ ⟶ P.T m' μ'), f ≠ 0 →
    m ≡ m' [MOD n]

namespace IsSLnType

variable {n : ℕ} {c : YDn n n} {X : C} {P : PieriSystem k X (YDn n) (YDn.edge n)}

/-- Every simple object is a retract of a tensor power of `X`. -/
theorem exists_retract_lpow [MonoidalPreadditive C] (h : IsSLnType n c P) (S : C)
    (hS : Simple S) : ∃ m, Nonempty (Retract S (lpow X m)) :=
  P.exists_retract_lpow (YDn.nonempty_pieriPath n) h.exhaust S hS

/-- Tensor powers of `X` whose exponents are not congruent modulo `n` have no nonzero morphisms
between them. -/
theorem hom_lpow_eq_zero [MonoidalPreadditive C] (h : IsSLnType n c P) {m m' : ℕ}
    (f : lpow X m ⟶ lpow X m') (hm : ¬ m ≡ m' [MOD n]) : f = 0 :=
  P.hom_lpow_eq_zero_of_not_modEq n
    (fun {a a'} i i' g hne => by_contra fun hg => hne (h.level a a' i i' g hg)) f hm

/-- The object `X` is simple. -/
theorem simple [IsAlgClosed k] [IsLocallyFinite k C] [IsSemisimple C] (_h : IsSLnType n c P)
    (hn : 2 ≤ n) : Simple X :=
  P.simple_of_labelChain (YDn.colChain n hn) (by exact_mod_cast (by omega : 1 ≤ n))

/-- The unit object is a direct summand of the `n`-th tensor power of `X`: there are morphisms
`ν : 𝟙 ⟶ lpow X n` and `ν' : lpow X n ⟶ 𝟙` with `ν ≫ ν' = 𝟙`, and `ν' ≫ ν` is the idempotent
of the column chain at the level `n`. -/
theorem exists_det {hn : 2 ≤ n} (h : IsSLnType n ((YDn.colChain n hn).c n) P) :
    ∃ (ν : 𝟙_ C ⟶ lpow X n) (ν' : lpow X n ⟶ 𝟙_ C),
      ν ≫ ν' = 𝟙 (𝟙_ C) ∧ ν' ≫ ν = (P.ladder (YDn.colChain n hn)).z n := by
  obtain ⟨e⟩ := h.det
  exact ⟨P.detIncl (YDn.colChain n hn) e, P.detProj (YDn.colChain n hn) e,
    P.detIncl_detProj _ le_rfl e, P.detProj_detIncl _ le_rfl e⟩

end IsSLnType

end SLn

section Transfer

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultitensor k C] [IsSemisimple C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultitensor k D] [IsSemisimple D]

/-- **Transfer of the type of `SL_n` along an isomorphism of based rings.** Let `C` and `D` be
semisimple multitensor categories over an algebraically closed field, and let `i` be an
isomorphism from the Grothendieck ring of `D` onto that of `C` that maps the set of classes of
simple objects onto the set of classes of simple objects. A Pieri system of `D` of the type of
`SL_n` gives one of `C`, for an object whose class is the image of the class of the object of
`D`, with objects whose classes are the images of the classes of the objects of `D`. -/
theorem IsSLnType.exists_of_ringEquiv {n : ℕ} {c : YDn n n} {X' : D}
    {P : PieriSystem k X' (YDn n) (YDn.edge n)} (h : IsSLnType n c P)
    (i : GrothendieckRing D ≃+* GrothendieckRing C)
    (hi : i '' simpleClasses D = simpleClasses C) :
    ∃ (X : C) (Q : PieriSystem k X (YDn n) (YDn.edge n)), IsSLnType n c Q ∧
      (GrothendieckRing.mk X : GrothendieckRing C) = i (GrothendieckRing.mk X') ∧
      ∀ m μ, (GrothendieckRing.mk (Q.T m μ) : GrothendieckRing C) =
        i (GrothendieckRing.mk (P.T m μ)) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨X, Q, hX, hmk, hex, hiso⟩ := P.exists_of_ringEquiv h.exhaust i hi
  refine ⟨X, Q, ⟨hex, ?_, fun m m' μ μ' f hf => ?_⟩, hX, hmk⟩
  · obtain ⟨e⟩ := h.det
    exact nonempty_iso_of_mk_eq k (by rw [hmk, mk_eq_of_iso e, mk_unit, map_one, mk_unit])
  · have := Q.simple_T m μ
    have := Q.simple_T m' μ'
    have := isIso_of_hom_simple hf
    obtain ⟨e⟩ := (hiso m μ m' μ').mpr ⟨asIso f⟩
    refine h.level m m' μ μ' e.hom fun h0 => P.ne_zero m μ ?_
    rw [← e.hom_inv_id, h0, Limits.zero_comp]

end Transfer

end KazhdanWenzl
