/-
Images and composites of relations commute with localisation.
-/
import Canon.Lemmas.LanglandsSatake.GraphComposition.Submodule

/-!
# Relations and localisation

Extending to the localisation at one element commutes with the image of a subspace under a
relation and with the composite of two relations.

## Main results

* `LanglandsSatake.extendSubmodule_relationImage`, `LanglandsSatake.extendSubmodule_relationComp`.
-/

open Grassmannian

universe u

namespace LanglandsSatake

variable {A : Type u} [CommRing A] {ι κ ν : Type u} {B : Type u} [CommRing B] [Algebra A B]

/-- The entrywise map respects the two blocks. -/
theorem vectorMap_elim (a : ι → A) (b : κ → A) :
    vectorMap B (Sum.elim a b) = Sum.elim (vectorMap B a) (vectorMap B b) :=
  funext fun x => by cases x <;> rfl

/-- The entrywise map commutes with restriction to some coordinates. -/
theorem vectorMap_comp (v : κ → A) (f : ι → κ) : vectorMap B (v ∘ f) = vectorMap B v ∘ f :=
  rfl

/-- Vectors with equal images in a localisation agree after a power of the element. -/
theorem exists_pow_smul_eq [Finite ι] (f : A) [IsLocalization.Away f B] {u v : ι → A}
    (h : vectorMap B u = vectorMap B v) : ∃ s : ℕ, f ^ s • u = f ^ s • v := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hi : ∀ i, ∃ s : ℕ, f ^ s * u i = f ^ s * v i := fun i => by
    obtain ⟨⟨_, s, rfl⟩, hs⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers f) B).1 (congrFun h i)
    exact ⟨s, hs⟩
  choose s hs using hi
  refine ⟨Finset.univ.sup s, funext fun i => ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := s) (Finset.mem_univ i))
  simp only [Pi.smul_apply, smul_eq_mul, ht, pow_add]
  linear_combination f ^ t * hs i

/-- A vector lies in an extended submodule if a power of the element moves it there. -/
theorem mem_extendSubmodule_of_pow (f : A) [IsLocalization.Away f B] {N : Submodule A (ι → A)}
    {x : ι → B} (r : ℕ) (h : algebraMap A B (f ^ r) • x ∈ extendSubmodule B N) :
    x ∈ extendSubmodule B N := by
  have hu : IsUnit (algebraMap A B (f ^ r)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow r
  exact (Submodule.smul_mem_iff_of_isUnit _ hu).1 h

/-- The image of a subspace under a relation commutes with localisation. -/
theorem extendSubmodule_relationImage [Finite ι] (f : A) [IsLocalization.Away f B]
    (N : Submodule A (ι ⊕ κ → A)) (V : Submodule A (ι → A)) :
    extendSubmodule B (relationImage N V) =
      relationImage (extendSubmodule B N) (extendSubmodule B V) := by
  apply le_antisymm
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨η, hη, rfl⟩
    obtain ⟨ζ, hζ, h⟩ := mem_relationImage.1 hη
    refine mem_relationImage.2 ⟨vectorMap B ζ, vectorMap_mem_extendSubmodule hζ, ?_⟩
    rw [← vectorMap_elim]
    exact vectorMap_mem_extendSubmodule h
  · intro η hη
    obtain ⟨ζ, hζ, h⟩ := mem_relationImage.1 hη
    obtain ⟨r, y, hy, ey⟩ := exists_smul_eq_of_mem_extendSubmodule f h
    obtain ⟨r', z, hz, ez⟩ := exists_smul_eq_of_mem_extendSubmodule f hζ
    have he : vectorMap B ((f ^ r' • y) ∘ Sum.inl) = vectorMap B (f ^ r • z) := by
      rw [vectorMap_comp, map_smul, ← ey, map_smul, ← ez, ← algebraMap_smul B (f ^ r'),
        ← algebraMap_smul B (f ^ r), smul_smul, smul_smul, mul_comm]
      funext i
      rfl
    obtain ⟨s, hs⟩ := exists_pow_smul_eq f he
    refine mem_extendSubmodule_of_pow f (s + r' + r) ?_
    have hmem : (f ^ (s + r') • y) ∘ Sum.inr ∈ relationImage N V := by
      refine mem_relationImage.2 ⟨f ^ s • f ^ r • z, V.smul_mem _ (V.smul_mem _ hz), ?_⟩
      rw [← hs]
      convert N.smul_mem (f ^ (s + r')) hy using 1
      ext (i | i) <;> simp [pow_add, mul_assoc]
    convert vectorMap_mem_extendSubmodule (B := B) hmem using 1
    rw [vectorMap_comp, map_smul, ← ey, ← algebraMap_smul B (f ^ (s + r')), smul_smul, ← map_mul,
      ← pow_add]
    funext i
    rfl

/-- The composite of two relations commutes with localisation. -/
theorem extendSubmodule_relationComp [Finite ι] [Finite κ] (f : A) [IsLocalization.Away f B]
    (N' : Submodule A (κ ⊕ ν → A)) (N : Submodule A (ι ⊕ κ → A)) :
    extendSubmodule B (relationComp N' N) =
      relationComp (extendSubmodule B N') (extendSubmodule B N) := by
  apply le_antisymm
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨x, ⟨β, h, h'⟩, rfl⟩
    refine ⟨vectorMap B β, ?_, ?_⟩
    · rw [← vectorMap_comp, ← vectorMap_elim]
      exact vectorMap_mem_extendSubmodule h
    · rw [← map_neg, ← vectorMap_comp, ← vectorMap_elim]
      exact vectorMap_mem_extendSubmodule h'
  · rintro x ⟨β, h, h'⟩
    obtain ⟨r, y, hy, ey⟩ := exists_smul_eq_of_mem_extendSubmodule f h
    obtain ⟨r', y', hy', ey'⟩ := exists_smul_eq_of_mem_extendSubmodule f h'
    have he : vectorMap B ((f ^ r' • y) ∘ Sum.inr) =
        vectorMap B (-((f ^ r • y') ∘ Sum.inl)) := by
      rw [map_neg, vectorMap_comp, vectorMap_comp, map_smul, ← ey, map_smul, ← ey',
        ← algebraMap_smul B (f ^ r'), ← algebraMap_smul B (f ^ r), smul_smul, smul_smul, mul_comm]
      funext i
      simp
    obtain ⟨s, hs⟩ := exists_pow_smul_eq f he
    refine mem_extendSubmodule_of_pow f (s + r' + r) ?_
    have hmem : Sum.elim ((f ^ (s + r') • y) ∘ Sum.inl) ((f ^ (s + r) • y') ∘ Sum.inr) ∈
        relationComp N' N := by
      refine mem_relationComp.2 ⟨(f ^ (s + r') • y) ∘ Sum.inr, ?_, ?_⟩
      · rw [Sum.elim_comp_inl_inr]
        exact N.smul_mem _ hy
      · have e : -((f ^ (s + r') • y) ∘ Sum.inr) = (f ^ (s + r) • y') ∘ Sum.inl := by
          have := congrArg Neg.neg hs
          simp only [smul_neg, neg_neg] at this
          rw [pow_add, pow_add, mul_smul, mul_smul]
          exact this
        rw [e, Sum.elim_comp_inl_inr]
        exact N'.smul_mem _ hy'
    convert vectorMap_mem_extendSubmodule (B := B) hmem using 1
    rw [vectorMap_elim, vectorMap_comp, vectorMap_comp, map_smul, map_smul, ← ey, ← ey',
      ← algebraMap_smul B (f ^ (s + r')), ← algebraMap_smul B (f ^ (s + r)), smul_smul, smul_smul,
      ← map_mul, ← map_mul, ← pow_add, ← pow_add, add_right_comm s r r']
    funext i
    cases i <;> simp

end LanglandsSatake
