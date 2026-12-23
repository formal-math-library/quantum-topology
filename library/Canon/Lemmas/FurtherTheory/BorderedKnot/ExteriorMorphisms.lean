/-
Homotopy equivalence of modules over the exterior algebra in one generator.
-/
import Canon.FurtherTheory.BimoduleHomotopy
import Canon.Lemmas.FurtherTheory.BorderedKnot.ExteriorMaps

/-!
# Homotopy equivalence over an exterior algebra

The morphisms of the modules of `FurtherTheory.ExteriorModules` are families of matrices too, so
homotopy equivalence becomes a question about matrices over the field with two elements.

## Main definitions

* `FurtherTheory.ExteriorModules.hom`: the morphism with given matrices.

## Main results

* `FurtherTheory.ExteriorModules.homotopyEquivalent_iff`: homotopy equivalence in terms of matrices.
* `FurtherTheory.ExteriorModules.homotopyEquivalent_of_powers`: a criterion with at most one input.
* `FurtherTheory.ExteriorModules.exists_inverse`: equivalences of modules without differential.
-/

namespace FurtherTheory.ExteriorModules

open BorderedKnot SliceAlgebra

variable {n n' n'' : ℕ} {M : Fin n → ℤ} {A : Fin n → ℚ} {M' : Fin n' → ℤ} {A' : Fin n' → ℚ}
  {M'' : Fin n'' → ℤ} {A'' : Fin n'' → ℚ} {F : Words n n} {F' : Words n' n'} {F'' : Words n'' n''}

/-- The morphism with the given matrices. -/
noncomputable def hom (P : Words n n') : DAMaps (module M A F) (module M' A' F') := maps P

/-- Different matrices give different morphisms. -/
theorem hom_injective :
    Function.Injective (hom : Words n n' → DAMaps (module M A F) (module M' A' F')) :=
  maps_injective

/-- All morphisms are given by matrices. -/
theorem exists_hom (f : DAMaps (module M A F) (module M' A' F')) : ∃ P, f = hom P :=
  exists_maps f

/-- The morphism of the zero matrices. -/
theorem hom_zero : (hom 0 : DAMaps (module M A F) (module M' A' F')) = 0 := maps_zero

/-- Differences of morphisms. -/
theorem hom_sub (P Q : Words n n') :
    (hom P : DAMaps (module M A F) (module M' A' F')) - hom Q = hom (P - Q) :=
  maps_sub P Q

/-- The composite of morphisms. -/
theorem hom_comp (P : Words n n') (Q : Words n' n'') :
    (hom P : DAMaps (module M A F) (module M' A' F')).comp
      (hom Q : DAMaps (module M' A' F') (module M'' A'' F'')) = hom (conv P Q) :=
  funext fun x => funext fun as => funext fun y => sum_maps P Q x as y

/-- The differential of morphisms. -/
theorem hom_differential (P : Words n n') :
    (hom P : DAMaps (module M A F) (module M' A' F')).differential =
      hom (contract P + (conv F P + conv P F')) := by
  refine funext fun x => funext fun as => funext fun y => ?_
  refine (congrArg₂ (· + ·) (differential_maps P x as y)
    (congrArg₂ (· + ·) (sum_maps F P x as y) (sum_maps P F' x as y))).trans ?_
  exact ((congrArg₂ (· + ·) rfl (add_smul _ _ _).symm).trans (add_smul _ _ _).symm)

/-- The identity is given by its matrices. -/
theorem id_eq : DAMaps.id (module M A F) = hom (one n) := by
  refine funext fun x => funext fun as => funext fun y => ?_
  by_cases h : as = [] ∧ x = y
  · obtain ⟨rfl, rfl⟩ := h
    exact (if_pos ⟨rfl, rfl⟩).trans (maps_one_self x _).symm
  · exact (if_neg h).trans (maps_one_of_ne h).symm

/-- The degree of morphisms in terms of their matrices. -/
theorem hom_isMorphism_iff (P : Words n n') (e : ℤ) :
    (hom P : DAMaps (module M A F) (module M' A' F')).IsMorphism e ↔
      ∀ w x y, P w x y ≠ 0 → M' y = M x - w.count true + w.length + e ∧
        A' y = A x - w.count true := by
  rw [← graded_maps_iff]
  exact ⟨fun h x as y b hb => (h x as y b hb).2.2, fun h x as y b hb =>
    ⟨⟨EmptyLine.state_eq _ _, EmptyLine.state_eq _ _⟩, composable _ _ _, h x as y b hb⟩⟩

/-- Homotopy equivalence in terms of matrices. -/
theorem homotopyEquivalent_iff : DAHomotopyEquivalent (module M A F) (module M' A' F') ↔
    (module M A F).IsDABimodule ∧ (module M' A' F').IsDABimodule ∧
      ∃ (P : Words n n') (Q : Words n' n) (H : Words n n) (H' : Words n' n'),
        ((∀ w x y, P w x y ≠ 0 → M' y = M x - w.count true + w.length + 0 ∧
            A' y = A x - w.count true) ∧ contract P + (conv F P + conv P F') = 0) ∧
        ((∀ w x y, Q w x y ≠ 0 → M y = M' x - w.count true + w.length + 0 ∧
            A y = A' x - w.count true) ∧ contract Q + (conv F' Q + conv Q F) = 0) ∧
        ((∀ w x y, H w x y ≠ 0 → M y = M x - w.count true + w.length + 1 ∧
            A y = A x - w.count true) ∧
          conv P Q - one n = contract H + (conv F H + conv H F)) ∧
        (∀ w x y, H' w x y ≠ 0 → M' y = M' x - w.count true + w.length + 1 ∧
            A' y = A' x - w.count true) ∧
          conv Q P - one n' = contract H' + (conv F' H' + conv H' F') := by
  refine and_congr_right' (and_congr_right' ?_)
  simp only [← hom_isMorphism_iff (M := M) (A := A) (M' := M') (A' := A') (F := F) (F' := F'),
    ← hom_isMorphism_iff (M := M') (A := A') (M' := M) (A' := A) (F := F') (F' := F),
    ← hom_isMorphism_iff (M := M) (A := A) (M' := M) (A' := A) (F := F) (F' := F),
    ← hom_isMorphism_iff (M := M') (A := A') (M' := M') (A' := A') (F := F') (F' := F')]
  constructor
  · rintro ⟨f, g, h, h', hf, hg, hh, hh'⟩
    obtain ⟨P, rfl⟩ := exists_hom f
    obtain ⟨Q, rfl⟩ := exists_hom g
    obtain ⟨H, rfl⟩ := exists_hom h
    obtain ⟨H', rfl⟩ := exists_hom h'
    rw [hom_differential, ← hom_zero, hom_injective.eq_iff] at hf hg
    rw [hom_differential, hom_comp, id_eq, hom_sub, hom_injective.eq_iff] at hh hh'
    exact ⟨P, Q, H, H', hf, hg, hh, hh'⟩
  · rintro ⟨P, Q, H, H', hf, hg, hh, hh'⟩
    refine ⟨hom P, hom Q, hom H, hom H', ⟨hf.1, ?_⟩, ⟨hg.1, ?_⟩, ⟨hh.1, ?_⟩, hh'.1, ?_⟩
    · rw [hom_differential, hf.2, hom_zero]
    · rw [hom_differential, hg.2, hom_zero]
    · rw [hom_comp, id_eq, hom_sub, hom_differential, hh.2]
    · rw [hom_comp, id_eq, hom_sub, hom_differential, hh'.2]

/-- A homotopy equivalence that is given by maps `p + q`, `p' + q'` with at most one input and
homotopies `h`, `h'` without input. -/
theorem homotopyEquivalent_of_powers {d c : Matrix (Fin n) (Fin n) (ZMod 2)}
    {d' c' : Matrix (Fin n') (Fin n') (ZMod 2)} (hX : (module M A (ops d c 0)).IsDABimodule)
    (hY : (module M' A' (ops d' c' 0)).IsDABimodule) (p q : Matrix (Fin n) (Fin n') (ZMod 2))
    (p' q' : Matrix (Fin n') (Fin n) (ZMod 2)) (h : Matrix (Fin n) (Fin n) (ZMod 2))
    (h' : Matrix (Fin n') (Fin n') (ZMod 2))
    (gp : ∀ x y, p x y ≠ 0 → M' y = M x + 0 ∧ A' y = A x)
    (gq : ∀ x y, q x y ≠ 0 → M' y = M x + 0 ∧ A' y = A x - 1)
    (gp' : ∀ x y, p' x y ≠ 0 → M y = M' x + 0 ∧ A y = A' x)
    (gq' : ∀ x y, q' x y ≠ 0 → M y = M' x + 0 ∧ A y = A' x - 1)
    (gh : ∀ x y, h x y ≠ 0 → M y = M x + 1 ∧ A y = A x)
    (gh' : ∀ x y, h' x y ≠ 0 → M' y = M' x + 1 ∧ A' y = A' x)
    (e₁ : d * p + p * d' = 0 ∧ c * p + p * c' + (d * q + q * d') = 0 ∧ c * q + q * c' = 0)
    (e₂ : d' * p' + p' * d = 0 ∧ c' * p' + p' * c + (d' * q' + q' * d) = 0 ∧ c' * q' + q' * c = 0)
    (e₃ : p * p' - 1 = d * h + h * d ∧ p * q' + q * p' = c * h + h * c ∧ q * q' = 0)
    (e₄ : p' * p - 1 = d' * h' + h' * d' ∧ p' * q + q' * p = c' * h' + h' * c' ∧ q' * q = 0) :
    DAHomotopyEquivalent (module M A (ops d c 0)) (module M' A' (ops d' c' 0)) := by
  have h0 : ∀ {m m' : ℕ} (P : Fin m → ℤ) (P' : Fin m' → ℤ) (B : Fin m → ℚ) (B' : Fin m' → ℚ) (e : ℤ)
      (x : Fin m) (y : Fin m'), (0 : Matrix (Fin m) (Fin m') (ZMod 2)) x y ≠ 0 →
        P' y = P x + e ∧ B' y = B x - 1 := fun _ _ _ _ _ _ _ h => absurd rfl h
  refine homotopyEquivalent_iff.2 ⟨hX, hY, powers p q 0, powers p' q' 0, powers h 0 0,
    powers h' 0 0, ⟨graded_powers gp gq, ?_⟩, ⟨graded_powers gp' gq', ?_⟩,
    ⟨graded_powers gh (h0 _ _ _ _ _), ?_⟩, graded_powers gh' (h0 _ _ _ _ _), ?_⟩
  · rw [differential_powers, e₁.1, e₁.2.1, e₁.2.2, powers_zero]
  · rw [differential_powers, e₂.1, e₂.2.1, e₂.2.2, powers_zero]
  · rw [differential_powers, conv_powers, one, powers_sub, e₃.1, e₃.2.1, e₃.2.2]
    simp
  · rw [differential_powers, conv_powers, one, powers_sub, e₄.1, e₄.2.1, e₄.2.2]
    simp

/-- Without differentials the maps without input of a homotopy equivalence are inverse to one
another, and there are equally many generators in each bidegree. -/
theorem exists_inverse (hF : F [] = 0) (hF' : F' [] = 0)
    (h : DAHomotopyEquivalent (module M A F) (module M' A' F')) :
    ∃ (P : Words n n') (Q : Words n' n), P [] * Q [] = 1 ∧ Q [] * P [] = 1 ∧
      (∀ x y, P [] x y ≠ 0 → M' y = M x ∧ A' y = A x) ∧
      contract P + (conv F P + conv P F') = 0 := by
  obtain ⟨-, -, P, Q, H, H', ⟨hP, hPd⟩, -, ⟨-, hH⟩, -, hH'⟩ := homotopyEquivalent_iff.1 h
  refine ⟨P, Q, ?_, ?_, fun x y hxy => by simpa using hP [] x y hxy, hPd⟩
  · have := congrFun hH []
    simpa [conv, contract, one, powers, hF, sub_eq_zero] using this
  · have := congrFun hH' []
    simpa [conv, contract, one, powers, hF', sub_eq_zero] using this

end FurtherTheory.ExteriorModules
