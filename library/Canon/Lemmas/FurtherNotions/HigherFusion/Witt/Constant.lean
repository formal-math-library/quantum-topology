/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Loops
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.SuperModels
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Model
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.SimpleObjects
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Path
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.InvertibleObjects
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NonzeroNerves
import Canon.Lemmas.ShortProofs.WittVertices.Extension

/-!
# Strings of Witt equivalences between copies of super vector spaces

Simple Witt equivalences between super vector spaces are invertible objects.  So a context all of
whose objects are super vector spaces is constant, up to weak equivalence, and for each number of
objects there is one component of such contexts.

* `BimoduleContext.zigzag_reindex`: contexts of super vector spaces are constant.
* `HigherFusion.WittContext.zigzag_of_isEquivalence`: they are connected.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

variable {k : Type u} [Field k] {n : ℕ}

namespace FurtherProofs.MultifusionClassification.BimoduleContext

open ShortProofs.HigherFusion.WittInvertible (generates_unit)

/-- A context is constant, up to weak equivalence, if its objects have morphisms to one of them with
which tensoring is an equivalence. -/
theorem zigzag_reindex_of_isEquivalence (X : BimoduleContext k n) {t : Fin (n + 1)}
    (p : ∀ i, (gray X).hom i t) (hl : ∀ i, ((gray X).left (l := t) (p i)).IsEquivalence)
    (hr : ∀ i j, ((gray X).right (i := i) (p j)).IsEquivalence) :
    Zigzag X ((reindex fun _ => t).obj X) := by
  let hl' i := (hl i).1
  have h₁ i j : Function.Surjective ((pathCatFst X.toCentralCat p).functor.obj i j) :=
    fst_surjective (hl i)
  have h₂ i j : Function.Surjective ((pathCatSnd X.toCentralCat p hl').functor.obj i j) :=
    snd_surjective (hr i j)
  have h₃ := isWeakEquivalence_of_surjective h₁ fun i _ => isEquivalence_fstFun (hl' i)
  have h₄ := isWeakEquivalence_of_surjective h₂ fun i j => isEquivalence_sndFun hl' (hr i j).1
  let P : BimoduleContext k n := ⟨_, InvertibleContext.of_isWeakEquivalence X.isInvertible
    (pathCatFst X.toCentralCat p) h₃ (hasDuals_of_surjective _ h₁ h₃.isEquivalence
      X.isInvertible.hasDuals)⟩
  let a : P ⟶ X := ⟨_, h₃⟩
  let b : P ⟶ (reindex fun _ => t).obj X := ⟨_, h₄⟩
  exact (Zigzag.of_inv a).trans (.of_hom b)

/-- Weakly equivalent contexts have super vector spaces at the same objects. -/
theorem isEquivalence_central_iff {X Y : BimoduleContext k n} (h : Zigzag X Y) (i : Fin (n + 1)) :
    (X.toCentralCat.central.fn i).IsEquivalence ↔ (Y.toCentralCat.central.fn i).IsEquivalence := by
  have key {X Y : BimoduleContext k n} (Φ : X ⟶ Y) : (X.toCentralCat.central.fn i).IsEquivalence ↔
      (Y.toCentralCat.central.fn i).IsEquivalence := by
    have := isEquivalence_endMap Φ.2 i
    let e : X.toCentralCat.central.fn i ⋙ Φ.1.functor.endMap i ≅ Y.toCentralCat.central.fn i :=
      Φ.1.compat.iso i
    exact ⟨fun _ => Functor.isEquivalence_of_iso e, fun _ =>
      have := Functor.isEquivalence_of_iso e.symm
      Functor.isEquivalence_of_comp_right _ (Φ.1.functor.endMap i)⟩
  induction h with
  | refl => exact Iff.rfl
  | tail _ h ih => exact ih.trans (h.elim (fun ⟨Φ⟩ => key Φ) fun ⟨Φ⟩ => (key Φ).symm)

variable [IsAlgClosed k] [CharZero k]

/-- Simple morphisms between super vector spaces are invertible. -/
theorem isEquivalence_left_of_simple (X : BimoduleContext k n) {i j : Fin (n + 1)}
    (x : (gray X).hom i j) [Simple (𝟙 x)] (hi : (X.toCentralCat.central.fn i).IsEquivalence)
    (hj : (X.toCentralCat.central.fn j).IsEquivalence) (l : Fin (n + 1)) :
    ((gray X).left (l := l) x).IsEquivalence ∧ ((gray X).right (i := l) x).IsEquivalence := by
  have hX := X.isInvertible
  have hs {i j} (a b : (gray X).hom i j) :
      Limits.HasFiniteBiproducts (a ⟶ b) ∧ IsIdempotentComplete (a ⟶ b) :=
    have := (hX.isFiniteSemisimple i j a b).1
    ⟨this.toHasFiniteBiproducts, this.toIsIdempotentComplete⟩
  have hc {a b : (gray X).hom i j} (h : a = b) : (LinearTwoCat.castEnd h).IsEquivalence := by
    subst h
    exact inferInstanceAs (𝟭 _).IsEquivalence
  obtain ⟨h₁, h₂⟩ := hX.isEquivalence_actLeft x hi hj
  have h₃ : (((gray X).left x).map ((gray X).unit j) ((gray X).unit j)).IsEquivalence :=
    have := hc ((gray X).tensor_unit x)
    have : (((gray X).left x).map _ _ ⋙ LinearTwoCat.castEnd _).IsEquivalence := h₁
    Functor.isEquivalence_of_comp_right _ (LinearTwoCat.castEnd ((gray X).tensor_unit x))
  have h₄ : (((gray X).right x).map ((gray X).unit i) ((gray X).unit i)).IsEquivalence :=
    have := hc ((gray X).unit_tensor x)
    have : (((gray X).right x).map _ _ ⋙ LinearTwoCat.castEnd _).IsEquivalence := h₂
    Functor.isEquivalence_of_comp_right _ (LinearTwoCat.castEnd ((gray X).unit_tensor x))
  obtain ⟨⟨y, hy⟩, -⟩ := hX.hasDuals x
  obtain ⟨ev, coev, h⟩ := ArrowClasses.isDualPair_iff.1 hy
  have h₅ := h.isEquivalence_ev
    (isEquivalence_map_of_generates _ (generates_unit hX j) hs fun _ _ => h₃)
  have h₆ := h.isEquivalence_coev
    (isEquivalence_map_of_generates _ (generates_unit hX i) hs fun _ _ => h₄)
  exact ⟨isEquivalence_left_of_invertible h₅ h₆, isEquivalence_right_of_invertible h₅ h₆⟩

/-- Every context is weakly equivalent to one with simple morphisms between any two objects. -/
theorem exists_simple (X : BimoduleContext k n) :
    ∃ Y : BimoduleContext k n, Zigzag Y X ∧ ∀ i j, ∃ x : (gray Y).hom i j, Simple (𝟙 x) := by
  obtain ⟨S, hS⟩ := exists_isRegular n
  obtain ⟨K, η, -, hη⟩ := exists_multifusion_completion k (SuperVec k).1
  exact ⟨_, zigzag_obj_of_zigzag ((evaluation _ _).obj X)
    (SplitMultifusion.zigzag_ofContext_context hS hη),
      ((SplitMultifusion.ofContext hS hη).obj X).isSplit.exists_simple⟩

/-- **Contexts of super vector spaces are constant**, up to weak equivalence. -/
theorem zigzag_reindex (X : BimoduleContext k n)
    (hX : ∀ i, (X.toCentralCat.central.fn i).IsEquivalence) (t : Fin (n + 1)) :
    Zigzag X ((reindex fun _ => t).obj X) := by
  obtain ⟨Y, h, hY⟩ := X.exists_simple
  choose p hp using fun i => hY i t
  have h' i := (isEquivalence_central_iff h i).2 (hX i)
  exact h.symm.trans ((Y.zigzag_reindex_of_isEquivalence p
    (fun i => (Y.isEquivalence_left_of_simple (p i) (h' i) (h' t) t).1)
    fun i j => (Y.isEquivalence_left_of_simple (p j) (h' j) (h' t) i).2).trans
      (zigzag_obj_of_zigzag (reindex fun _ => t) h))

end FurtherProofs.MultifusionClassification.BimoduleContext

namespace HigherFusion.WittContext

open FurtherProofs.MultifusionClassification
open ShortProofs.HigherFusion.WittVertices (extendHom)

variable [IsAlgClosed k] [CharZero k]

/-- **There is one string of Witt equivalences between copies of super vector spaces.**  Any two
contexts with as many objects are joined by weak equivalences if all their objects are super vector
spaces. -/
theorem zigzag_of_isEquivalence (X Y : WittContext.{u, u} k n)
    (hX : ∀ i, (X.1.central.fn i).IsEquivalence) (hY : ∀ i, (Y.1.central.fn i).IsEquivalence) :
    Zigzag X Y := by
  have key (X : WittContext.{u, u} k n) (hX : ∀ i, (X.1.central.fn i).IsEquivalence) :
      Zigzag X ((reindex fun _ => 0).obj X) := by
    have h (X : WittContext.{u, u} k n) :
        Zigzag ((BimoduleContext.toWitt k n).obj ((BimoduleContext.ofWitt k n).obj X)) X :=
      .of_hom ⟨_, isEquivalence_endMap
        ((BimoduleContext.ofWitt k n).obj X).isWeakEquivalence_nonzero⟩
    exact (h X).symm.trans ((zigzag_obj_of_zigzag (BimoduleContext.toWitt k n)
      (((BimoduleContext.ofWitt k n).obj X).zigzag_reindex hX 0)).trans
        (h ((reindex fun _ => 0).obj X)))
  let A := endUnit ((reindex fun _ : Fin 1 => 0).obj X)
  let B := endUnit ((reindex fun _ : Fin 1 => 0).obj Y)
  have : A.embedding.IsEquivalence := hX 0
  have : B.embedding.IsEquivalence := hY 0
  let f : A ⟶ B := superHom (A.embedding.inv ⋙ B.embedding) ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight A.embedding.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _)
  have h := (Zigzag.of_inv (extendHom (𝟙 A))).trans (.of_hom (extendHom f))
  exact (key X hX).trans
    ((zigzag_obj_of_zigzag (reindex fun _ : Fin (n + 1) => (0 : Fin 1)) h).trans (key Y hY).symm)

end HigherFusion.WittContext
