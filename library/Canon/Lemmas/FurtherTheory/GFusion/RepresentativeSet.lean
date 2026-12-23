import Canon.TensorCat.GFusion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simple objects and morphisms in the presence of a representative set

Consequences of a representative set of simple objects of a graded category that do not need
direct sums of objects.

* `FurtherTheory.existsUnique_iso_of_isRepresentativeSet`: an object with scalar endomorphisms is
  isomorphic to exactly one member.
* `FurtherTheory.finite_hom_of_isRepresentativeSet`: the morphism spaces are finite dimensional.
-/

universe w w' v u

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits TensorCat TensorCat.Grading

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {γ : Grading G C} {n : G → ℕ}
  {I : ∀ g, Fin (n g) → C}

omit [MonoidalCategory C] [Linear k C] in
/-- The identity of an object that is a finite direct sum is the sum of the projections to the
summands, each followed by the inclusion. -/
theorem sum_comp_eq_id_of_isBilimit {m : ℕ} {X : C} {Y : Fin m → C} {b : Bicone Y}
    (hb : b.IsBilimit) (e : X ≅ b.pt) : ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = 𝟙 X := by
  rw [show ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv by
    simp [Preadditive.sum_comp, Preadditive.comp_sum], IsBilimit.total hb]
  simp

/-- An object with scalar endomorphisms is isomorphic to exactly one member of a representative
set. -/
theorem existsUnique_iso_of_isRepresentativeSet (h : γ.IsRepresentativeSet k n I) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) :
    ∃! p : Σ g, Fin (n g), Nonempty (I p.1 p.2 ≅ X) := by
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_decomposition X
  have hsum := sum_comp_eq_id_of_isBilimit hb e
  obtain ⟨a, ha⟩ : ∃ a, e.hom ≫ b.π a ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact id_ne_zero_of_end_bijective hX (by rw [← hsum]; simp [hall])
  obtain ⟨c, hc⟩ := hX.2 ((e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hc1 : c = 1 := by
    refine smul_left_injective k ha (Eq.trans ?_ (one_smul k _).symm)
    calc c • (e.hom ≫ b.π a) = (c • 𝟙 X) ≫ e.hom ≫ b.π a := by simp
      _ = ((e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv) ≫ e.hom ≫ b.π a := by rw [← hc]; rfl
      _ = _ := by simp
  have hid : (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = 𝟙 X := by rw [← hc, hc1, one_smul]; rfl
  refine ⟨s a, ⟨⟨b.ι a ≫ e.inv, e.hom ≫ b.π a, by simp, hid⟩⟩, ?_⟩
  rintro q ⟨f⟩
  by_contra hne
  refine id_ne_zero_of_end_bijective (h.end_scalar q.1 q.2) ?_
  calc 𝟙 (I q.1 q.2) = f.hom ≫ ((e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv) ≫ f.inv := by rw [hid]; simp
    _ = (f.hom ≫ e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv ≫ f.inv := by simp only [Category.assoc]
    _ = 0 := by rw [h.eq_zero q (s a) hne (f.hom ≫ e.hom ≫ b.π a), zero_comp]

/-- Where there is a representative set, the morphism spaces are finite dimensional. -/
theorem finite_hom_of_isRepresentativeSet (h : γ.IsRepresentativeSet k n I) (X Y : C) :
    Module.Finite k (X ⟶ Y) := by
  have hfin : ∀ p q : Σ g, Fin (n g), Module.Finite k (I p.1 p.2 ⟶ I q.1 q.2) := fun p q => by
    by_cases hpq : p = q
    · subst hpq
      exact Module.Finite.of_surjective (Algebra.linearMap k (End (I p.1 p.2)))
        (h.end_scalar p.1 p.2).2
    · have : Subsingleton (I p.1 p.2 ⟶ I q.1 q.2) :=
        ⟨fun f f' => (h.eq_zero p q hpq f).trans (h.eq_zero p q hpq f').symm⟩
      infer_instance
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_decomposition X
  obtain ⟨m', s', b', ⟨hb'⟩, ⟨e'⟩⟩ := h.exists_decomposition Y
  have := fun (a : Fin m) (a' : Fin m') => hfin (s a) (s' a')
  let φ : (X ⟶ Y) →ₗ[k] ∀ a a', I (s a).1 (s a).2 ⟶ I (s' a').1 (s' a').2 :=
    LinearMap.pi fun a => LinearMap.pi fun a' =>
      Linear.leftComp k _ (b.ι a ≫ e.inv) ∘ₗ Linear.rightComp k _ (e'.hom ≫ b'.π a')
  refine Module.Finite.of_injective φ fun f f' hf => ?_
  have key : ∀ f : X ⟶ Y, f = ∑ a, ∑ a', (e.hom ≫ b.π a) ≫ φ f a a' ≫ b'.ι a' ≫ e'.inv := by
    intro f
    calc f = 𝟙 X ≫ f ≫ 𝟙 Y := by simp
      _ = _ := by
        rw [← sum_comp_eq_id_of_isBilimit hb e, ← sum_comp_eq_id_of_isBilimit hb' e',
          Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        simp [φ]
  rw [key f, key f', hf]

end FurtherTheory
