/-
Averaging makes a category over a finite semisimple one finite semisimple.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Semisimplicity by averaging

Let a linear faithful functor `U : A ⥤ B` to a finite semisimple category come with linear maps
`avg : (U X ⟶ U Y) → (X ⟶ Y)` that are natural in both arguments and send identities to
identities, as averages over a finite group do.  Then every morphism of `A` has a generalised
inverse.  If moreover the average of a composite through an object `T` of `B` is a finite sum of
composites through fixed objects, only boundedly many objects of `A` without morphisms between
them meet `T`, so `A` is finite semisimple when it has biproducts and split idempotents.

* `CategoryTheory.Linear.IsFiniteSemisimple.card_le_of_orthogonal`: the bound.
* `CategoryTheory.Linear.IsFiniteSemisimple.of_averaging`: the criterion.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory.Linear.IsFiniteSemisimple

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]
  (U : A ⥤ B) [U.Additive] [U.Linear k] [U.Faithful]
  (avg : ∀ {X Y : A}, (U.obj X ⟶ U.obj Y) →ₗ[k] (X ⟶ Y))
  (hleft : ∀ {X Y Z : A} (a : X ⟶ Y) (x : U.obj Y ⟶ U.obj Z), avg (U.map a ≫ x) = a ≫ avg x)
  (hright : ∀ {X Y Z : A} (x : U.obj X ⟶ U.obj Y) (a : Y ⟶ Z), avg (x ≫ U.map a) = avg x ≫ a)
  (hid : ∀ X : A, avg (𝟙 (U.obj X)) = 𝟙 X)

include hleft hid in
omit [U.Additive] [U.Linear k] [U.Faithful] in
/-- The average of an image is the morphism. -/
theorem avg_map {X Y : A} (a : X ⟶ Y) : avg (U.map a) = a := by
  simpa [hid] using hleft a (𝟙 (U.obj Y))

include hleft hright hid in
omit [U.Additive] [U.Linear k] [U.Faithful] in
/-- Averaging a generalised inverse gives one. -/
theorem exists_regular_of_averaging (h : IsFiniteSemisimple k B) {X Y : A} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := exists_regular h (U.map f)
  refine ⟨avg g, ?_⟩
  rw [← hright, ← hleft, hg, avg_map U avg hleft hid]

include hleft hright hid in
omit [U.Linear k] in
/-- **Boundedly many objects without morphisms between them meet a given object.** -/
theorem card_le_of_orthogonal (h : IsFiniteSemisimple k B) (T : B) {m : ℕ} {S : Fin m → B}
    (R : ∀ {X : A}, (U.obj X ⟶ T) → ∀ a, U.obj X ⟶ S a)
    (L : ∀ {Y : A}, (T ⟶ U.obj Y) → ∀ a, S a ⟶ U.obj Y)
    (hRL : ∀ {X Y : A} (v : U.obj X ⟶ T) (u : T ⟶ U.obj Y),
      U.map (avg (v ≫ u)) = ∑ a, R v a ≫ L u a)
    {n : ℕ} {X : Fin n → A} {v : ∀ i, U.obj (X i) ⟶ T} {u : ∀ i, T ⟶ U.obj (X i)}
    (hne : ∀ i, avg (v i ≫ u i) ≠ 0) (horth : ∀ i j, i ≠ j → ∀ f : X i ⟶ X j, f = 0) :
    n ≤ Module.finrank k (∀ a b : Fin m, S a ⟶ S b) := by
  choose r hr using fun i => exists_regular_of_averaging U avg hleft hright hid h (avg (v i ≫ u i))
  let v' (i : Fin n) := U.map (r i) ≫ v i
  let e (i : Fin n) := avg (v' i ≫ u i)
  have he (i : Fin n) : e i = r i ≫ avg (v i ≫ u i) := by
    simp only [e, v', Category.assoc, hleft]
  have hidem (i : Fin n) : e i ≫ e i = e i := by
    simp only [he, Category.assoc, hr]
  have he0 (i : Fin n) : U.map (e i) ≠ 0 := fun h0 => hne i <| by
    have h1 : e i = 0 := U.map_injective (h0.trans (U.map_zero _ _).symm)
    rw [← hr i, ← he, h1, comp_zero]
  have := h.2.1
  let E (i : Fin n) : ∀ a b : Fin m, S a ⟶ S b := fun a b => L (u i) a ≫ R (v' i) b
  have hkey (i j : Fin n) :
      ∑ a, ∑ b, R (v' j) a ≫ E i a b ≫ L (u j) b =
        U.map (avg (v' j ≫ u i) ≫ avg (v' i ≫ u j)) := by
    rw [U.map_comp, hRL, hRL]
    simp only [E, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    exact Finset.sum_comm
  have hli : LinearIndependent k E := Fintype.linearIndependent_iff.2 fun c hc j => by
    have h1 : ∑ i, c i • U.map (avg (v' j ≫ u i) ≫ avg (v' i ≫ u j)) = 0 := by
      simp only [← hkey, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hab : ∑ i, c i • E i a b = 0 := by
        simpa [Finset.sum_apply] using congrFun (congrFun hc a) b
      have hsmul (i : Fin n) : c i • (R (v' j) a ≫ E i a b ≫ L (u j) b) =
          R (v' j) a ≫ (c i • E i a b) ≫ L (u j) b := by simp
      simp only [hsmul, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
      rw [hab, zero_comp, comp_zero]
    rw [Finset.sum_eq_single j] at h1
    · change c j • U.map (e j ≫ e j) = 0 at h1
      rw [hidem] at h1
      exact (smul_eq_zero.1 h1).resolve_right (he0 j)
    · intro i _ hij
      rw [horth j i hij.symm (avg (v' j ≫ u i)), zero_comp, Functor.map_zero, smul_zero]
    · simp
  simpa using hli.fintype_card_le_finrank

include hleft hright hid in
/-- **A category that averages over a finite semisimple one is finite semisimple.** -/
theorem of_averaging [HasFiniteBiproducts A] [IsIdempotentComplete A]
    (h : IsFiniteSemisimple k B)
    (hfac : ∀ T : B, ∃ (m : ℕ) (S : Fin m → B)
      (R : ∀ {X : A}, (U.obj X ⟶ T) → ∀ a, U.obj X ⟶ S a)
      (L : ∀ {Y : A}, (T ⟶ U.obj Y) → ∀ a, S a ⟶ U.obj Y),
      ∀ {X Y : A} (v : U.obj X ⟶ T) (u : T ⟶ U.obj Y),
        U.map (avg (v ≫ u)) = ∑ a, R v a ≫ L u a) :
    IsFiniteSemisimple k A := by
  classical
  have hfin (X Y : A) : Module.Finite k (X ⟶ Y) := by
    have := h.2.1 (U.obj X) (U.obj Y)
    exact Module.Finite.of_injective (U.mapLinearMap k : (X ⟶ Y) →ₗ[k] _) fun f g hfg =>
      U.map_injective hfg
  have hreg {X Y : A} (f : X ⟶ Y) := exists_regular_of_averaging U avg hleft hright hid h f
  obtain ⟨s, hs⟩ := h.2.2
  -- families without morphisms between them that meet `T`
  let P (T : B) (n : ℕ) : Prop :=
    ∃ (X : Fin n → A) (v : ∀ i, U.obj (X i) ⟶ T) (u : ∀ i, T ⟶ U.obj (X i)),
      (∀ i, avg (v i ≫ u i) ≠ 0) ∧ ∀ i j, i ≠ j → ∀ f : X i ⟶ X j, f = 0
  have hmax (T : B) : ∃ n, P T n ∧ ¬ P T (n + 1) := by
    obtain ⟨m, S, R, L, hRL⟩ := hfac T
    by_contra! hall
    have hP : ∀ n, P T n := by
      intro n
      induction n with
      | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0⟩
      | succ n ih => exact hall n ih
    obtain ⟨X, v, u, hne, horth⟩ := hP (Module.finrank k (∀ a b : Fin m, S a ⟶ S b) + 1)
    exact (Nat.lt_succ_self _).not_ge
      (card_le_of_orthogonal U avg hleft hright hid h T R L hRL hne horth)
  choose nT hP hnP using hmax
  choose G v u hne horth using hP
  have hG : ∀ X : A, 𝟙 X ≠ 0 →
      ∃ (j : Σ T : s, Fin (nT T.1)) (f : G j.1.1 j.2 ⟶ X), f ≠ 0 := by
    intro X hX
    obtain ⟨n, S, ι, π, hS, hsum⟩ := exists_cover h (U.obj X)
    obtain ⟨a, ha⟩ : ∃ a, avg (π a ≫ ι a) ≠ 0 := by
      by_contra! h0
      refine hX ?_
      rw [← hid, ← hsum, map_sum]
      exact Finset.sum_eq_zero fun a _ => h0 a
    obtain ⟨T, hT, ⟨e⟩⟩ := hs (S a) (hS a)
    by_contra! hcon
    have hGX (j : Fin (nT T)) (f : G T j ⟶ X) : f = 0 := hcon ⟨⟨T, hT⟩, j⟩ f
    have hXG (j : Fin (nT T)) (f : X ⟶ G T j) : f = 0 := by
      obtain ⟨g, hg⟩ := hreg f
      rw [← hg, hGX j g, zero_comp, comp_zero]
    refine hnP T ⟨Fin.cons X (G T), Fin.cons (π a ≫ e.hom) (v T), Fin.cons (e.inv ≫ ι a) (u T),
      ?_, ?_⟩
    · refine Fin.cases ?_ fun i => hne T i
      change avg ((π a ≫ e.hom) ≫ e.inv ≫ ι a) ≠ 0
      simpa using ha
    · exact Fin.cases (Fin.cases (fun hh => absurd rfl hh) fun j _ f => hXG j f)
        fun i => Fin.cases (fun _ f => hGX i f)
          fun j hh f => horth T i j (fun hij => hh (hij ▸ rfl)) f
  have := SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin
    (fun j : Σ T : s, Fin (nT T.1) => G j.1.1 j.2) hG
  have := SemisimpleAbelian.isSemisimple_of_regular k hreg fun X : A => hfin X X
  exact TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian k A

end CategoryTheory.Linear.IsFiniteSemisimple
