import Canon.Published2.SimpleBasis
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Bases of simple objects

* `Published2.FiniteSemisimple.IsSimpleBasis.finite`: a basis of simple objects is finite.
* `Published2.FiniteSemisimple.IsSimpleBasis.exists_bicone`: every object is a direct sum of
  members.
* `Published2.FiniteSemisimple.isSimpleBasis_iff`: in an abelian category the bases of simple
  objects are the finite families of nonzero objects without morphisms between different ones that
  generate the category under finite direct sums.
-/

namespace Published2.FiniteSemisimple

open CategoryTheory Limits

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type*} {S : ι → C}

/-- A basis of simple objects is a finite family. -/
theorem IsSimpleBasis.finite (h : IsSimpleBasis k S) : Finite ι := by
  obtain ⟨s, hs⟩ := h.isFiniteSemisimple.2.2
  choose F hF e using fun i => hs (S i) (h.simple i)
  refine Finite.of_injective (fun i => (⟨F i, hF i⟩ : s)) fun i j hij => ?_
  have hij' : F i = F j := congrArg Subtype.val hij
  exact h.eq_of_iso ((e i).some ≪≫ eqToIso hij' ≪≫ (e j).some.symm)

/-- Every object is a direct sum of finitely many members of a basis of simple objects. -/
theorem IsSimpleBasis.exists_bicone (h : IsSimpleBasis k S) (X : C) :
    ∃ (n : ℕ) (a : Fin n → ι) (b : Bicone fun m => S (a m)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X) := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, e⟩ := h.isFiniteSemisimple.1.isSemisimpleObject X
  choose a f using fun m => have := hT m; h.exists_iso (T m)
  refine ⟨n, a, { pt := b.pt
                  π := fun m => b.π m ≫ (f m).some.hom
                  ι := fun m => (f m).some.inv ≫ b.ι m
                  ι_π := fun m m' => ?_ }, ⟨isBilimitOfTotal _ ?_⟩, e⟩
  · by_cases hm : m = m'
    · subst hm
      simp
    · simp [hm]
  · simpa using IsBilimit.total hb

end General

section Abelian

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  {ι : Type*} {S : ι → C}

/-- In an abelian category a basis of simple objects is the same as a finite family of nonzero
objects, without nonzero morphisms between different ones, such that every object is a direct sum
of finitely many of them, if the spaces of morphisms are finite-dimensional. -/
theorem isSimpleBasis_iff :
    IsSimpleBasis k S ↔ Finite ι ∧ (∀ X Y : C, Module.Finite k (X ⟶ Y)) ∧ (∀ i, ¬ IsZero (S i)) ∧
      (∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0) ∧
      ∀ X : C, ∃ (n : ℕ) (a : Fin n → ι) (b : Bicone fun m => S (a m)),
        Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X) := by
  constructor
  · intro h
    refine ⟨h.finite, h.isFiniteSemisimple.2.1, fun i hi => ?_, fun i j hij f => ?_,
      h.exists_bicone⟩
    · have := h.simple i
      exact Simple.not_isZero _ hi
    · have := h.simple i
      have := h.simple j
      by_contra hf
      have := isIso_of_hom_simple hf
      exact hij (h.eq_of_iso (asIso f))
  · rintro ⟨_, hfin, hne, hort, hsum⟩
    have hcomp : ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 →
        ∃ (n : ℕ) (a : Fin n → ι) (b : Bicone fun m => S (a m)) (_ : Nonempty b.IsBilimit)
          (e : b.pt ≅ X) (m : Fin n), b.ι m ≫ e.hom ≫ f ≠ 0 := by
      intro X Y f hf
      obtain ⟨n, a, b, ⟨hb⟩, ⟨e⟩⟩ := hsum X
      refine ⟨n, a, b, ⟨hb⟩, e, ?_⟩
      by_contra h
      push Not at h
      refine hf ((cancel_epi e.hom).1 ?_)
      rw [comp_zero, ← Category.id_comp (e.hom ≫ f), ← IsBilimit.total hb, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun m _ => by rw [Category.assoc, h m, comp_zero]
    have hsimple : ∀ i, Simple (S i) := by
      intro i
      refine ⟨fun {Y} f _ => ⟨fun _ hf => hne i ?_, fun hf => ?_⟩⟩
      · subst hf
        exact (IsZero.iff_id_eq_zero _).2 (by rw [← IsIso.inv_hom_id (0 : Y ⟶ S i), comp_zero])
      · obtain ⟨n, a, b, -, e, m, hm⟩ := hcomp f hf
        have ham : a m = i := by
          by_contra h
          exact hm (hort _ _ h _)
        subst ham
        have hmono : Mono (b.ι m) := mono_of_mono_fac (bicone_ι_π_self b m)
        have := hfin (S (a m)) (S (a m))
        obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective
          (f := Linear.rightComp k (S (a m)) (b.ι m ≫ e.hom ≫ f))).1
            (fun g g' h => (cancel_mono (b.ι m ≫ e.hom ≫ f)).1 h) (𝟙 _)
        have hg' : (g ≫ b.ι m ≫ e.hom) ≫ f = 𝟙 _ := by simpa using hg
        have : IsSplitEpi f := ⟨⟨_, hg'⟩⟩
        exact isIso_of_mono_of_isSplitEpi f
    have hiso : ∀ T : C, Simple T → ∃ i, Nonempty (T ≅ S i) := by
      intro T hT
      obtain ⟨n, a, b, -, e, m, hm⟩ := hcomp (𝟙 T) (id_nonzero T)
      have := hsimple (a m)
      have := isIso_of_hom_simple hm
      exact ⟨a m, ⟨(asIso (b.ι m ≫ e.hom ≫ 𝟙 T)).symm⟩⟩
    refine ⟨⟨?_, hfin, ?_⟩, hsimple, fun {i j} e => ?_, fun T hT => hiso T hT⟩
    · exact
        { isSemisimpleObject := fun X => by
            obtain ⟨n, a, b, hb, e⟩ := hsum X
            exact ⟨n, fun m => S (a m), b, fun m => hsimple (a m), hb, e⟩
          comp_ne_zero := fun {X Y Z} _ _ _ f g hf hg h => by
            have := isIso_of_hom_simple hf
            exact hg ((cancel_epi f).1 (h.trans comp_zero.symm))
          toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
          toIsIdempotentComplete := inferInstance }
    · classical
      have := Fintype.ofFinite ι
      exact ⟨Finset.univ.image S, fun T hT => (hiso T hT).imp' S fun i e =>
        ⟨Finset.mem_image_of_mem S (Finset.mem_univ i), e⟩⟩
    · by_contra h
      exact hne i ((IsZero.iff_id_eq_zero _).2 (by
        rw [← e.hom_inv_id, hort i j h e.hom, zero_comp]))

end Abelian

end Published2.FiniteSemisimple
