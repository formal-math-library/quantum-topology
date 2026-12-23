/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.WordFamilies

/-!
# Characters of free words

A character of the words without pole at a point depends only on the element of the free group on
the letters.

## Main definitions

* `HopfAlgebra.CellDatum.freePoint`: the product of the root elements of a free word.
* `HopfAlgebra.CellDatum.freeRegular`: the free words without pole.

## Main results

* `HopfAlgebra.CellDatum.IsWordCharacter.exists_free`: a character of words as one of free words.
-/

noncomputable section

open HopfAlgebra TensorProduct Polynomial
open AlgebraicGeometry (ArcGroup LoopGroup)
open LaurentSeries

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum ℂ H ι X Y)

section Words

variable {A B : Type} [AddCommGroup A] [CommRing B] [Algebra ℂ B]

/-- The product of the root elements of a free word, under a map of its letters. -/
def freePoint (f : A →+ B) : FreeGroup (ι × A) →* Points ℂ H B :=
  FreeGroup.lift fun p => D.x p.1 (f p.2)

/-- The value at a letter. -/
@[simp]
theorem freePoint_of (f : A →+ B) (p : ι × A) : D.freePoint f (.of p) = D.x p.1 (f p.2) :=
  FreeGroup.lift_apply_of ..

/-- The letters of a free word. -/
def freeWord (x : FreeGroup (ι × A)) : List (ι × A) :=
  x.out.map fun q => (q.1.1, cond q.2 q.1.2 (-q.1.2))

/-- Homomorphisms that are odd in the letters see only the letters of a free word. -/
theorem map_freeWord {G : Type*} [Group G] {Φ : FreeGroup (ι × A) →* G}
    (h : ∀ i a, Φ (.of (i, -a)) = (Φ (.of (i, a)))⁻¹) (x : FreeGroup (ι × A)) :
    Φ ((freeWord x).map FreeGroup.of).prod = Φ x := by
  have h1 : Φ x = FreeGroup.lift (fun p => Φ (.of p)) (FreeGroup.mk x.out) :=
    (DFunLike.congr_fun (FreeGroup.lift.apply_symm_apply Φ) _).symm.trans
      (congrArg _ (Quot.out_eq x).symm)
  rw [h1, FreeGroup.lift_mk, map_list_prod, freeWord, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  obtain ⟨⟨i, a⟩, _ | _⟩ := q
  · exact h i a
  · rfl

/-- The product of the letters of a word. -/
theorem word_map_eq_freePoint (f : A →+ B) (w : List (ι × A)) :
    D.word (w.map (Prod.map id f)) = D.freePoint f (w.map FreeGroup.of).prod := by
  rw [word, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => (D.freePoint_of f p).symm

/-- The letters of a free word have the same product. -/
theorem word_map_freeWord (f : A →+ B) (x : FreeGroup (ι × A)) :
    D.word ((freeWord x).map (Prod.map id f)) = D.freePoint f x := by
  rw [word_map_eq_freePoint]
  exact map_freeWord (fun i a => by simp [x_inv]) x

end Words

section Families

variable {A : Type} [CommRing A] [Algebra ℂ A] {e : A →ₐ[ℂ] LaurentSeries ℂ}

variable {D} {φ : List (ι × A) → ℂˣ} (hφ : D.IsWordCharacter (fun _ : Unit => e) φ)
include hφ

/-- A character is constant in polynomial families. -/
theorem IsWordCharacter.eq_of_family {w : List (ι × ℂ[X] ⊗[ℂ] A)}
    (h : ∀ y : ℂ, D.IsRegularWord (fun _ : Unit => e) (w.map (Prod.map id (evalParam A (aeval y)))))
    (y y' : ℂ) : φ (w.map (Prod.map id (evalParam A (aeval y)))) =
      φ (w.map (Prod.map id (evalParam A (aeval y')))) := by
  obtain ⟨u, hu⟩ := hφ.exists_unit (isRegularWord_of_forall (D := D) (ε := fun _ : Unit => e)
    (fun r hr => Polynomial.funext fun y => by simpa using hr (aeval y)) fun y => by
      rw [show y = aeval (y Polynomial.X) from algHom_ext (by simp)]
      exact h _)
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
  exact Units.ext (by rw [hu, hu, ← hr, aeval_C, aeval_C])

/-- A character depends only on the products of the letters under all maps. -/
theorem IsWordCharacter.eq_of_forall_word_eq {w w' : List (ι × A)}
    (hw : D.IsRegularWord (fun _ : Unit => e) w) (hw' : D.IsRegularWord (fun _ : Unit => e) w')
    (h : ∀ f : A →+ LaurentSeries ℂ,
      D.word (w.map (Prod.map id f)) = D.word (w'.map (Prod.map id f))) : φ w = φ w' := by
  have key {v v' : List (ι × A)} (h : ∀ f : A →+ LaurentSeries ℂ,
      D.word (v.map (Prod.map id f)) = D.word (v'.map (Prod.map id f))) :
      φ (v ++ inverseWord v') = 1 := by
    set u := v ++ inverseWord v'
    have hy (y : ℂ) : (u.map (Prod.map id ((Polynomial.X : ℂ[X]) ⊗ₜ[ℂ] ·))).map
        (Prod.map id (evalParam A (aeval y))) = u.map (Prod.map id (y • ·)) := by
      rw [List.map_map]
      exact List.map_congr_left fun p _ => Prod.ext rfl (by simp [evalParam])
    have h1 := hφ.eq_of_family (w := u.map (Prod.map id ((Polynomial.X : ℂ[X]) ⊗ₜ[ℂ] ·)))
      (fun y s => ?_) 1 0
    · rw [hy, hy, hφ.map_zero (w := u.map (Prod.map id ((0 : ℂ) • ·)))] at h1
      · have h2 : u.map (Prod.map id ((1 : ℂ) • ·)) = u.map id :=
          List.map_congr_left fun p _ => Prod.ext rfl (one_smul ℂ p.2)
        rwa [h2, List.map_id] at h1
      · intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        exact zero_smul ℂ q.2
    · let f : A →+ LaurentSeries ℂ :=
        (e : A →+ LaurentSeries ℂ).comp (DistribSMul.toAddMonoidHom A y)
      have h2 : D.word (v.map (Prod.map id f)) * D.word ((inverseWord v').map (Prod.map id f)) =
          1 := by
        rw [map_inverseWord (map_neg f), word_inverseWord, h, mul_inv_cancel]
      rw [hy, map_word, List.map_map]
      rw [← word_append, ← List.map_append] at h2
      exact h2 ▸ one_mem _
  have hi : D.IsRegularWord (fun _ : Unit => e) (inverseWord w') := fun s => by
    rw [word_inverseWord, map_inv]
    exact inv_mem (hw' s)
  have h1 := (hφ.map_append hw hi).symm.trans (key h)
  have h2 := (hφ.map_append hw' hi).symm.trans (key fun _ => rfl)
  exact mul_right_cancel (h1.trans h2.symm)

omit hφ

variable (D e) in
/-- The free words whose product has no pole. -/
def freeRegular : Subgroup (FreeGroup (ι × A)) :=
  (ArcGroup.toLoopGroup ℂ H ℂ).range.comap (D.freePoint (e : A →+ LaurentSeries ℂ))

/-- The value of a family of free words at a number. -/
def evalFree (y : ℂ) : FreeGroup (ι × ℂ[X] ⊗[ℂ] A) →* FreeGroup (ι × A) :=
  FreeGroup.map (Prod.map id (evalParam A (aeval y)))

variable (D e) in
/-- A **character** of the free words without pole: it is multiplicative, one at the letters zero
and constant in polynomial families. -/
structure IsFreeCharacter (ψ : FreeGroup (ι × A) → ℂˣ) : Prop where
  map_mul {x y : FreeGroup (ι × A)} (hx : x ∈ D.freeRegular e) (hy : y ∈ D.freeRegular e) :
    ψ (x * y) = ψ x * ψ y
  map_zero (i : ι) : ψ (.of (i, 0)) = 1
  eq_of_family {W : FreeGroup (ι × ℂ[X] ⊗[ℂ] A)} (h : ∀ y, evalFree y W ∈ D.freeRegular e)
    (y y' : ℂ) : ψ (evalFree y W) = ψ (evalFree y' W)

/-- The letters of a free word without pole. -/
theorem isRegularWord_iff {w : List (ι × A)} {x : FreeGroup (ι × A)}
    (h : ∀ f : A →+ LaurentSeries ℂ, D.word (w.map (Prod.map id f)) = D.freePoint f x) :
    D.IsRegularWord (fun _ : Unit => e) w ↔ x ∈ D.freeRegular e := by
  have h1 : pointsMap ℂ H e (D.word w) = D.freePoint (e : A →+ LaurentSeries ℂ) x :=
    (D.map_word _ w).trans (h e)
  exact ⟨fun h => (h1 ▸ h () : D.freePoint _ x ∈ _), fun h _ => h1 ▸ h⟩

include hφ in
/-- **A character of words is one of free words.** -/
theorem IsWordCharacter.exists_free : ∃ ψ : FreeGroup (ι × A) → ℂˣ, D.IsFreeCharacter e ψ ∧
    ∀ w, D.IsRegularWord (fun _ : Unit => e) w →
      (w.map FreeGroup.of).prod ∈ D.freeRegular e ∧ φ w = ψ (w.map FreeGroup.of).prod := by
  have key {w : List (ι × A)} {x : FreeGroup (ι × A)}
      (h : ∀ f : A →+ LaurentSeries ℂ, D.word (w.map (Prod.map id f)) = D.freePoint f x)
      (hx : x ∈ D.freeRegular e) : φ (freeWord x) = φ w :=
    hφ.eq_of_forall_word_eq ((isRegularWord_iff fun f => D.word_map_freeWord f x).2 hx)
      ((isRegularWord_iff h).2 hx) fun f => (D.word_map_freeWord f x).trans (h f).symm
  refine ⟨fun x => φ (freeWord x), ⟨fun {x y} hx hy => ?_, fun i => ?_, fun {W} h y y' => ?_⟩,
    fun w h => ?_⟩
  · refine (key (w := freeWord x ++ freeWord y) (fun f => ?_) (mul_mem hx hy)).trans
      (hφ.map_append ((isRegularWord_iff fun f => D.word_map_freeWord f x).2 hx)
        ((isRegularWord_iff fun f => D.word_map_freeWord f y).2 hy))
    rw [List.map_append, word_append, word_map_freeWord, word_map_freeWord, map_mul]
  · refine (key (w := [(i, 0)]) (fun f => ?_) ?_).trans (hφ.map_zero (by simp))
    · exact List.prod_singleton.trans (D.freePoint_of f (i, 0)).symm
    · refine Subgroup.mem_comap.2 ?_
      rw [freePoint_of, _root_.map_zero, x_zero]
      exact one_mem _
  · have h1 (y : ℂ) (f : A →+ LaurentSeries ℂ) :
        D.word (((freeWord W).map (Prod.map id (evalParam A (aeval y)))).map (Prod.map id f)) =
          D.freePoint f (evalFree y W) := by
      let g : ℂ[X] ⊗[ℂ] A →+ A := evalParam A (aeval y)
      have h2 : (D.freePoint f).comp (evalFree y) = D.freePoint (f.comp g) :=
        FreeGroup.ext_hom _ _ fun p => by
          rw [MonoidHom.comp_apply, evalFree, FreeGroup.map.of, freePoint_of, freePoint_of]
          rfl
      rw [List.map_map]
      exact (D.word_map_freeWord (f.comp g) W).trans (DFunLike.congr_fun h2 W).symm
    exact (key (h1 y) (h y)).trans ((hφ.eq_of_family (fun y => (isRegularWord_iff (h1 y)).2 (h y))
      y y').trans (key (h1 y') (h y')).symm)
  · have h1 := (isRegularWord_iff fun f => D.word_map_eq_freePoint f w).1 h
    exact ⟨h1, (key (fun f => D.word_map_eq_freePoint f w) h1).symm⟩

end Families

end HopfAlgebra.CellDatum
