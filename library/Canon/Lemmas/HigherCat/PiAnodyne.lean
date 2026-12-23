import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# Finite products of weak homotopy equivalences into Kan complexes

A finite product of anodyne extensions is anodyne, since a product with a fixed simplicial set
keeps anodyne extensions. So a finite product of weak homotopy equivalences is one as soon as
their targets are Kan complexes, whatever their sources are: each extends to a Kan replacement
of its source.

## Main results

* `HigherCat.anodyneExtensions_pi_map`: finite products of anodyne extensions are anodyne.
* `HigherCat.isWeakEquivalence_pi_map_of_kanComplex_target`: finite products of weak homotopy
  equivalences into Kan complexes are weak homotopy equivalences.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-- A product over `Fin (m + 1)` is the product of its first factor and of the product of the
others. -/
noncomputable def piFinSuccIso {m : ℕ} (X : Fin (m + 1) → SSet.{u}) :
    ∏ᶜ X ≅ X 0 ⊗ ∏ᶜ fun i : Fin m => X i.succ where
  hom := lift (Pi.π X 0) (Pi.lift fun i => Pi.π X i.succ)
  inv := Pi.lift (Fin.cases (fst _ _) fun i => snd _ _ ≫ Pi.π (fun i : Fin m => X i.succ) i)
  hom_inv_id := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    induction i using Fin.cases <;> simp
  inv_hom_id := by
    ext : 1
    · simp
    · refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp

/-- A finite product of anodyne extensions is an anodyne extension. -/
theorem anodyneExtensions_pi_map : ∀ {m : ℕ} {X Y : Fin m → SSet.{u}} (f : ∀ i, X i ⟶ Y i),
    (∀ i, SSet.anodyneExtensions (f i)) → SSet.anodyneExtensions (Limits.Pi.map f)
  | 0, X, Y, f, _ => by
    have : IsIso (Limits.Pi.map f) := ⟨Pi.lift fun i => i.elim0,
      Limits.Pi.hom_ext _ _ fun i => i.elim0, Limits.Pi.hom_ext _ _ fun i => i.elim0⟩
    exact MorphismProperty.of_isIso _ _
  | m + 1, X, Y, f, hf => by
    have h : SSet.anodyneExtensions (f 0 ⊗ₘ Limits.Pi.map fun i : Fin m => f i.succ) := by
      rw [tensorHom_def]
      exact SSet.anodyneExtensions.comp_mem _ _ ((hf 0).whiskerRight _)
        ((anodyneExtensions_pi_map _ fun i => hf i.succ).whiskerLeft _)
    refine (SSet.anodyneExtensions.arrow_mk_iso_iff
      (Arrow.isoMk (piFinSuccIso X) (piFinSuccIso Y) ?_)).2 h
    simp only [piFinSuccIso, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
    ext : 1
    · simp
    · refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp

/-- A finite product of weak homotopy equivalences into Kan complexes is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_pi_map_of_kanComplex_target {m : ℕ} {X Y : Fin m → SSet.{u}}
    [∀ i, SSet.KanComplex (Y i)] {f : ∀ i, X i ⟶ Y i} (hf : ∀ i, IsWeakEquivalence (f i)) :
    IsWeakEquivalence (Limits.Pi.map f) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_kanComplex.{u}
  have := fun i => hR (X i)
  choose g hg using fun i => exists_extension_of_anodyneExtensions (hη (X i)) (f i)
  have hg' : ∀ i, IsWeakEquivalence (g i) := fun i =>
    (IsWeakEquivalence.of_anodyneExtensions (hη (X i))).of_comp_left (hg i ▸ hf i)
  rw [show Limits.Pi.map f =
      Limits.Pi.map (fun i => η.app (X i)) ≫ Limits.Pi.map g by
    rw [Limits.Pi.map_comp_map]; simp [hg]]
  exact (IsWeakEquivalence.of_anodyneExtensions
    (anodyneExtensions_pi_map _ fun i => hη (X i))).comp (isWeakEquivalence_pi_map hg')

end HigherCat
