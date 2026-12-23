/-
Composition and units of pairs of maps.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Submodule.Bilinear

/-!
# Composition and units in sets of pairs

Pairs of maps of two linear categories compose, bilinearly.  Let `P` be a set of pairs of
endomorphisms of two objects with finite-dimensional spaces of endomorphisms, one of them with an
identity as its second map.  If all pairs of `P` have one first factor `(e, u)`, then `P` has a pair
`(q, 𝟙)` for which `q` is an identity before all maps with the first factor `e`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.comp_mem_span`: composites of combinations of pairs.
* `FurtherTheorems.GeneralisedOrbifolds.exists_id_mem`: a pair with an invertible second map gives one
  with an identity.
* `FurtherTheorems.GeneralisedOrbifolds.exists_unit_of_factor`: the pair `(q, 𝟙)`.
-/

open CategoryTheory

namespace FurtherTheorems.GeneralisedOrbifolds

section Comp

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C] {D : Type*}
  [Category* D] [Preadditive D] [Linear k D] {X Y Z : C} {X' Y' Z' : D}

/-- Composites of linear combinations of pairs are combinations of the composites. -/
theorem comp_mem_span {S : Set ((X ⟶ Y) × (X' ⟶ Y'))} {T : Set ((Y ⟶ Z) × (Y' ⟶ Z'))}
    {U : Set ((X ⟶ Z) × (X' ⟶ Z'))} (h : ∀ p ∈ S, ∀ q ∈ T, (p.1 ≫ q.1, p.2 ≫ q.2) ∈ U) {p q}
    (hp : p ∈ Submodule.span k S) (hq : q ∈ Submodule.span k T) :
    (p.1 ≫ q.1, p.2 ≫ q.2) ∈ Submodule.span k U := by
  let l : (X ⟶ Y) × (X' ⟶ Y') →ₗ[k] (Y ⟶ Z) × (Y' ⟶ Z') →ₗ[k] (X ⟶ Z) × (X' ⟶ Z') :=
    LinearMap.mk₂ k (fun p q => (p.1 ≫ q.1, p.2 ≫ q.2)) (by simp) (by simp) (by simp) (by simp)
  have hl := Submodule.apply_mem_map₂ l hp hq
  rw [Submodule.map₂_span_span] at hl
  refine Submodule.span_mono ?_ hl
  rintro _ ⟨p, hp, q, hq, rfl⟩
  exact h p hp q hq

/-- In a space of pairs that is closed under composition, a pair with an invertible second map gives
one with an identity. -/
theorem exists_id_mem [Module.Finite k (X' ⟶ X')] {P : Submodule k ((X ⟶ X) × (X' ⟶ X'))}
    (hP : ∀ p ∈ P, ∀ q ∈ P, (p.1 ≫ q.1, p.2 ≫ q.2) ∈ P) {p} (hp : p ∈ P) [IsIso p.2] :
    ∃ f, (f, 𝟙 X') ∈ P := by
  let Q := P.map (LinearMap.snd k (X ⟶ X) (X' ⟶ X'))
  have hQ : ∀ g ∈ Q, Linear.leftComp k X' p.2 g ∈ Q := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hP p hp q hq, rfl⟩
  obtain ⟨⟨_, q, hq, rfl⟩, h⟩ := LinearMap.surjective_of_injective
    (f := (Linear.leftComp k X' p.2).restrict hQ)
    (fun x y h => Subtype.ext ((cancel_epi p.2).1 (congrArg Subtype.val h))) ⟨p.2, p, hp, rfl⟩
  have : q.2 = 𝟙 X' := (cancel_epi p.2).1 ((congrArg Subtype.val h).trans (Category.comp_id _).symm)
  exact ⟨q.1, this ▸ hq⟩

end Comp

section Cancel

variable (k : Type*) [Field k]

/-- A linear map with the range of its square has the kernel of its square, in finite dimension. -/
private theorem apply_eq_of_range_le {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {R : V →ₗ[k] V} (hR : R.range ≤ (R ∘ₗ R).range) {x y : V} (h : R (R x) = R (R y)) :
    R x = R y := by
  have hker : R.ker = (R ∘ₗ R).ker :=
    Submodule.eq_of_le_of_finrank_eq (LinearMap.ker_le_ker_comp R R) <| by
      have h₁ := R.finrank_range_add_finrank_ker
      have h₂ := (R ∘ₗ R).finrank_range_add_finrank_ker
      rw [le_antisymm (LinearMap.range_comp_le_range R R) hR] at h₂
      omega
  have : x - y ∈ R.ker := hker ▸ LinearMap.mem_ker.2 (by simp [h])
  exact sub_eq_zero.1 (by simpa using this)

variable {C : Type*} [Category* C] [Preadditive C] [Linear k C] {X : C} [Module.Finite k (X ⟶ X)]
  {e w y z : X ⟶ X}

include k in
/-- A first factor `e` that has the first factor `e ≫ e` can be cancelled before itself. -/
private theorem eq_comp_of_comp_comp_eq (he : e ≫ e ≫ w = e) (h : e ≫ e ≫ y = e ≫ e ≫ z) :
    e ≫ y = e ≫ z := by
  refine apply_eq_of_range_le k (R := Linear.leftComp k X e) ?_ (by simpa using h)
  rintro _ ⟨g, rfl⟩
  exact ⟨w ≫ g, by simp [reassoc_of% he]⟩

end Cancel

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C] {D : Type*}
  [Category* D] [Preadditive D] [Linear k D] {X : C} {Y : D} [Module.Finite k (X ⟶ X)]
  [Module.Finite k (Y ⟶ Y)] {P : Set ((X ⟶ X) × (Y ⟶ Y))} {f e : X ⟶ X} {u : Y ⟶ Y}

include k in
/-- **The unit of the pairs.** -/
theorem exists_unit_of_factor (hf : (f, 𝟙 Y) ∈ P) (he : (e, u) ∈ P)
    (h : ∀ p ∈ P, ∃ q ∈ P, (e ≫ q.1, u ≫ q.2) = p) : ∃ q, (q, 𝟙 Y) ∈ P ∧ q ≫ e = e := by
  simp only [Prod.forall, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨-, b, -, -, hb⟩ := h _ _ hf
  obtain ⟨q, v, hq, hqe, hv⟩ := h _ _ he
  obtain rfl : v = 𝟙 Y := by
    have := eq_comp_of_comp_comp_eq k (e := u) (w := b) (y := b ≫ v) (z := b)
      (by rw [hb, Category.comp_id]) (by simp [reassoc_of% hb, hv, hb])
    simpa [hb, reassoc_of% hb] using this
  obtain ⟨s, -, -, hs, -⟩ := h _ _ hq
  have h₂ : q ≫ e = e := by
    have := eq_comp_of_comp_comp_eq k (e := e) (w := s) (y := s ≫ e) (z := 𝟙 X)
      (by rw [hs, hqe]) (by simp [reassoc_of% hs, reassoc_of% hqe])
    simpa [reassoc_of% hs] using this
  exact ⟨q, hq, h₂⟩

end FurtherTheorems.GeneralisedOrbifolds
