/-
Pieri systems of cyclic type.
-/
import Canon.Lemmas.KazhdanWenzl.PieriSLnType

/-!
# Pieri systems of cyclic type

A Pieri system on any labels is of *cyclic type* `n` when its objects exhaust the simple
objects, its object at a chosen label of the level `n` is the unit object, and its objects at
levels that are not congruent modulo `n` have no nonzero morphisms between them. For the labels
of `SL_n` this is `KazhdanWenzl.IsSLnType`.

* `KazhdanWenzl.PieriSystem.IsCyclicType`: the property.
* `KazhdanWenzl.PieriSystem.IsCyclicType.exists_of_ringEquiv`: it passes along an isomorphism
  of Grothendieck rings that matches the classes of the simple objects.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v₂ u₂

section CyclicType

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {I : ℕ → Type} [∀ m, Fintype (I m)]
  {edge : ∀ m, I m → I (m + 1) → Prop}

/-- A Pieri system is of cyclic type `n`, with determinant label `c` of level `n`, when its
objects exhaust the simple objects up to isomorphism, its object at the label `c` is isomorphic
to the unit object, and there are nonzero morphisms between its objects only at levels that are
congruent modulo `n`. -/
structure PieriSystem.IsCyclicType {X : C} (P : PieriSystem k X I edge) (n : ℕ) (c : I n) :
    Prop where
  exhaust : ∀ Z : C, Simple Z → ∃ (m : ℕ) (μ : I m), Nonempty (Z ≅ P.T m μ)
  det : Nonempty (P.T n c ≅ 𝟙_ C)
  level : ∀ (m m' : ℕ) (μ : I m) (μ' : I m') (f : P.T m μ ⟶ P.T m' μ'), f ≠ 0 →
    m ≡ m' [MOD n]

end CyclicType

section Transfer

open TensorCat TensorCat.GrothendieckRing

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultitensor k C] [IsSemisimple C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultitensor k D] [IsSemisimple D] {I : ℕ → Type} [∀ m, Fintype (I m)]
  {edge : ∀ m, I m → I (m + 1) → Prop}

/-- **Transfer of a Pieri system of cyclic type along an isomorphism of based rings.** -/
theorem PieriSystem.IsCyclicType.exists_of_ringEquiv {n : ℕ} {c : I n} {X' : D}
    {P : PieriSystem k X' I edge} (h : P.IsCyclicType n c)
    (i : GrothendieckRing D ≃+* GrothendieckRing C)
    (hi : i '' simpleClasses D = simpleClasses C) :
    ∃ (X : C) (Q : PieriSystem k X I edge), Q.IsCyclicType n c ∧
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
