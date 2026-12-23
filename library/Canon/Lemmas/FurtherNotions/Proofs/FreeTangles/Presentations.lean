import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Adjoints
import Canon.HigherCat.DwyerKan.Proofs.CompletionExtension
import Canon.HigherCat.FreeWithDuals
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LiftDwyerKan
import Canon.Lemmas.FurtherNotions.FreeTangles.CellUlift
import Canon.Lemmas.FurtherNotions.FreeTangles.PointedSquares

/-!
# Freeness does not depend on the presentation

A Dwyer–Kan equivalence of Segal spaces restricts maps into complete targets by a weak equivalence,
so it carries a presentation of the free `k`-monoidal `n`-category with duals to another one.

## Main results

* `HigherCat.IsFreeKMonoidalWithDualsOn.comp_of_isDwyerKanEquivalence`
* `HigherCat.isFreeKMonoidalWithDualsOn_comp_iff`
-/

universe u

open CategoryTheory Simplicial Opposite FurtherNotions.FreeTangles

namespace HigherCat

/-- A weak homotopy equivalence at every level from a diagram of Kan complexes, followed by a
completion, is a completion. -/
theorem IsCompletion.comp_of_levelwise {N : ℕ} {A B Y : NUpleSimplicialSpace.{u} N} {f : A ⟶ B}
    {c : B ⟶ Y} (hc : IsCompletion c) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (hf : ∀ K, IsWeakEquivalence (f.app K)) : IsCompletion (f ≫ c) := by
  cases N with
  | zero =>
    obtain ⟨h, h'⟩ := (isCompletion_zero_iff c).1 hc
    exact (isCompletion_zero_iff _).2 ⟨h, (hf _).comp h'⟩
  | succ N => exact hc.levelwise_comp kA hc.1.kanComplex_level hf

/-- A Dwyer–Kan equivalence of small n-fold Segal spaces restricts the maps into a complete one of
any universe by a weak equivalence. -/
theorem IsDwyerKanEquivalence.isWeakEquivalence_precomp_uliftFunctor {N : ℕ}
    {A B : NUpleSimplicialSpace.{0} N} {f : A ⟶ B} (hf : IsDwyerKanEquivalence f)
    (hA : IsNFoldSegal A) (hB : IsNFoldSegal B) {X : NUpleSimplicialSpace.{u} N}
    (hX : IsCompleteNFoldSegal X) :
    IsWeakEquivalence (coherentNat.precomp (Functor.whiskerRight f SSet.uliftFunctor.{u, 0}) X) :=
  (FurtherProofs.CatC.isDwyerKanEquivalence_uliftFunctor hf).isWeakEquivalence_precomp
    (CobordismLurie.AnyUniverse.isNFoldSegal_uliftFunctor hA)
    (CobordismLurie.AnyUniverse.isNFoldSegal_uliftFunctor hB) hX

variable {n k : ℕ} {A₀ A B : NUpleSimplicialSpace.{0} (k + n)} {j : A₀ ⟶ A}
  {a : A.obj (op (cellIndex (k + n) k)) _⦋0⦌} {f : A ⟶ B}

/-- **Freeness passes to equivalent presentations.** A Dwyer–Kan equivalence carries a Segal space
that presents the free `k`-monoidal `n`-category with duals on one object to another one. -/
theorem IsFreeKMonoidalWithDualsOn.comp_of_isDwyerKanEquivalence
    (h : IsFreeKMonoidalWithDualsOn.{u} j a) (hf : IsDwyerKanEquivalence f) (hA : IsNFoldSegal A)
    (hB : IsNFoldSegal B) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) :
    IsFreeKMonoidalWithDualsOn.{u} (j ≫ f) ((f.app _).app _ a) := by
  obtain ⟨h₀, ⟨A', T, Y, i, c, d, hi, hc, hd, hT, hT'⟩, b, hb, h⟩ := h
  obtain ⟨Y', e, c', he, hc', -⟩ := IsCompletion.exists_extension hf
    (hc.comp_of_levelwise kA hi) hB kB
  have ej := Functor.whiskerRight_comp j f SSet.uliftFunctor.{u, 0}
  have ea := desc_comp (Functor.whiskerRight f SSet.uliftFunctor.{u, 0}) (ULift.up a)
  refine ⟨h₀, ⟨B, T, Y', 𝟙 B, c', d ≫ e, fun _ => isWeakEquivalence_id _, hc',
    ⟨hd.1, hc'.2.1, hd.2.2.comp_of_isNFoldSegal
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence e (fun _ => hc.2.1.2.1 _)
        (fun _ => hc'.2.1.2.1 _) he) hc'.2.1.1⟩, hT, hT'⟩, b, ?_, fun X hX hX' x => ?_⟩
  · rw [ej, ← reassoc_of% hb]
    exact congrArg (representableBoundaryι _ ≫ ·) ea.symm
  · exact (isWeakEquivalence_map_comp_iff hb (fun _ => hX.2.1 _)
      (hf.isWeakEquivalence_precomp_uliftFunctor hA hB hX) ej.symm ea _ x).2 (h X hX hX' x)

/-- **Freeness does not depend on the presentation.** A Segal space presents the free `k`-monoidal
`n`-category with duals on one object exactly when an equivalent one that contains it does. -/
theorem isFreeKMonoidalWithDualsOn_comp_iff [Mono f] (hf : IsDwyerKanEquivalence f)
    (hA : IsNFoldSegal A) (hB : IsNFoldSegal B) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) :
    IsFreeKMonoidalWithDualsOn.{u} (j ≫ f) ((f.app _).app _ a) ↔
      IsFreeKMonoidalWithDualsOn.{u} j a := by
  refine ⟨fun h => ?_, fun h => h.comp_of_isDwyerKanEquivalence hf hA hB kA kB⟩
  obtain ⟨h₀, ⟨B', T, Y, i, c, d, hi, hc, hd, hT, hT'⟩, b, hb, h⟩ := h
  have hc' := hc.comp_of_levelwise kB hi
  have ej := Functor.whiskerRight_comp j f SSet.uliftFunctor.{u, 0}
  have ea := desc_comp (Functor.whiskerRight f SSet.uliftFunctor.{u, 0}) (ULift.up a)
  have := mono_whiskerRight_uliftFunctor.{u} f
  have hb' : representableBoundaryι _ ≫
      representable.desc (C := A ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up a) =
        b ≫ Functor.whiskerRight j SSet.uliftFunctor.{u, 0} := by
    rw [← cancel_mono (Functor.whiskerRight f SSet.uliftFunctor.{u, 0}), Category.assoc,
      Category.assoc, ← ej]
    exact (congrArg (representableBoundaryι _ ≫ ·) ea).trans hb
  refine ⟨h₀, ⟨A, T, Y, 𝟙 A, f ≫ i ≫ c, d, fun _ => isWeakEquivalence_id _,
    ⟨hA, hc.2.1, hf.comp_of_isNFoldSegal hc'.2.2 hc.2.1.1⟩, hd, hT, hT'⟩, b, hb',
    fun X hX hX' x => ?_⟩
  exact (isWeakEquivalence_map_comp_iff hb' (fun _ => hX.2.1 _)
    (hf.isWeakEquivalence_precomp_uliftFunctor hA hB hX) ej.symm ea _ x).1 (h X hX hX' x)

end HigherCat
