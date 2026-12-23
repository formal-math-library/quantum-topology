/-
The Floer cohomology with dots of two classes of graded submanifolds.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.MappedMarks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.SamePairs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Classes

/-!
# Cohomology with dots of classes

Two graded submanifolds of the fibre over the symmetric points have a Floer cohomology with a dot
for every point, and it depends only on their classes up to isotopy.  Half twists of both classes
and snakes keep it and move the dots.

## Main definitions

* `SeidelSmith.dottedClass`: the cohomology with dots of two classes.

## Main results

* `SeidelSmith.isSame_dottedClass`: every regular pair gives the cohomology.
* `SeidelSmith.SameMarked.isSame_dottedClass`: pairs with connected regular pairs.
-/

open EmbeddedKahler HeegaardFloer Set SymplecticKhovanov Braid
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff Manifold Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

attribute [local instance] MarkedPair.topologicalSpace MarkedPair.chartedSpace
  MarkedPair.isManifold

variable {n n' : ℕ} {A B : GradedSubmanifold n} {A' B' : GradedSubmanifold n'} {F : Type} [Field F]

/-- The marks of a regular pair are values of `v`, and its structures are almost complex. -/
theorem GradedSubmanifold.IsRegular.isAlmostComplexPath_and {T : Type} {v : Slice n → T}
    {P : MarkedPair T} {S : Set T} (h : A.IsRegular B v P)
    (hv : ∀ y ∈ fibre n (fun k => (symmetricPoints n k : ℂ)), v y ∈ S) :
    IsAlmostComplexPath 𝓘(ℝ, Fin P.dim → ℂ) P.path ∧ ∀ x, P.mark x ∈ S := by
  obtain ⟨hY, -, h⟩ := h
  exact ⟨h.isTamedPath.1, fun x => hv _ (hY ▸ mem_range_self x)⟩

/-- Regular pairs of isotopic submanifolds are connected. -/
theorem isSame_of_carries_one (hn : 1 ≤ n) {C D : GradedSubmanifold n} (hA : Carries 1 A C)
    (hB : Carries 1 B D) {P Q : MarkedPair (Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ)}
    (hP : A.IsRegular B (rootValue fun k => (symmetricPoints n k : ℂ)) P)
    (hQ : C.IsRegular D (rootValue fun k => (symmetricPoints n k : ℂ)) Q) :
    Q.IsSame (singularTuples _) P 0 :=
  sameMarked_of_carries hn hA hB P Q (by rw [map_one]; exact hP) hQ

/-- The space `V` is the cohomology with dots of two classes, in degrees moved by half the number of
the points. -/
def IsClassValue (F : Type) [Field F] (X Y : Quotient isotopy) (V : DottedSpace F) : Prop :=
  ∀ ⦃n⦄ (hn : 1 ≤ n) ⦃A B : GradedSubmanifold n⦄ ⦃P W⦄, A.toClass hn = X → B.toClass hn = Y →
    A.IsRegular B (rootValue fun k => (symmetricPoints n k : ℂ)) P → P.HasDots F W → V.IsSame W n

/-- The cohomology with dots of two classes exists. -/
theorem exists_isClassValue (F : Type) [Field F] (X Y : Quotient isotopy) :
    ∃ V, IsClassValue F X Y V := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨m, hm, B, rfl⟩ := exists_toClass_eq Y
  by_cases h : n = m
  · subst h
    obtain ⟨P, hP⟩ := A.exists_isRegular hn B (rootValue fun k => (symmetricPoints n k : ℂ))
    obtain ⟨V, -, hV, -⟩ := (isSame_of_carries_one hn (carries_one A) (carries_one B) hP
      hP).exists_hasDots F
    refine ⟨V.shift (-n), fun l hl A' B' P' W hA hB hP' hW => ?_⟩
    obtain rfl : l = n := congrArg sizeClass hA
    have h := (isSame_of_carries_one hl ((toClass_eq_iff hl).1 hA) ((toClass_eq_iff hl).1 hB) hP'
      hP).isSame_of_hasDots hV hW
    simpa using (V.isSame_shift (-l)).symm.trans h.symm
  · obtain ⟨P, hP⟩ := A.exists_isRegular hn A (rootValue fun k => (symmetricPoints n k : ℂ))
    obtain ⟨V, -, hV, -⟩ := (isSame_of_carries_one hn (carries_one A) (carries_one A) hP
      hP).exists_hasDots F
    refine ⟨V, fun l hl A' B' P' W hA hB => absurd ?_ h⟩
    obtain rfl : l = n := congrArg sizeClass hA
    exact congrArg sizeClass hB

/-- The Floer cohomology with dots of two classes, in degrees moved by half the number of the
points. -/
def dottedClass (F : Type) [Field F] (X Y : Quotient isotopy) : DottedSpace F :=
  (exists_isClassValue F X Y).choose

/-- **Every regular pair** gives the cohomology with dots of its classes. -/
theorem isSame_dottedClass (hn : 1 ≤ n)
    {P : MarkedPair (Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ)} {W : DottedSpace F}
    (hP : A.IsRegular B (rootValue fun k => (symmetricPoints n k : ℂ)) P) (hW : P.HasDots F W) :
    (dottedClass F (A.toClass hn) (B.toClass hn)).IsSame W n :=
  (exists_isClassValue F _ _).choose_spec hn rfl rfl hP hW

variable {f : (Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ) → Fin (2 * n') → Matrix (Fin 2) (Fin 2) ℂ}
  {s : ℤ} {g : ℕ → ℕ} {ε : ℕ → F}

/-- **Pairs with connected regular pairs** have the same cohomology with dots. -/
theorem SameMarked.isSame_dottedClass (h : SameMarked A B A' B' f s) (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hf : MovesMarks f g ε) :
    (dottedClass F (A'.toClass hn') (B'.toClass hn')).IsSame
      ((dottedClass F (A.toClass hn) (B.toClass hn)).relabel g ε) (n' - n - s) := by
  obtain ⟨P, hP⟩ := A.exists_isRegular hn B (rootValue fun k => (symmetricPoints n k : ℂ))
  obtain ⟨P', hP'⟩ := A'.exists_isRegular hn' B' (rootValue fun k => (symmetricPoints n' k : ℂ))
  have key := h _ _ (hP.map f) hP'
  obtain ⟨V, -, hV, -⟩ := (isSame_of_carries_one hn (carries_one A) (carries_one B) hP
    hP).exists_hasDots F
  obtain ⟨V', -, hV', -⟩ := key.exists_hasDots F
  obtain ⟨hJ, hS⟩ := hP.isAlmostComplexPath_and (S := singularTuples _)
    fun y hy => rootValue_mem (injective_symmetricPoints n) hy
  have h1 := key.isSame_of_hasDots hV' (hV.map hf hJ hS)
  have h2 := (SeidelSmith.isSame_dottedClass hn hP hV).relabel g ε
  convert ((SeidelSmith.isSame_dottedClass hn' hP' hV').trans h1.symm).trans h2.symm using 1
  ring

end SeidelSmith
