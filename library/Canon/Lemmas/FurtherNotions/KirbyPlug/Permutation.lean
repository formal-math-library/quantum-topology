/-
Permutations of 1-handles in the category of morphisms with feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Exchange
import Mathlib.GroupTheory.Perm.Sign

/-!
# The order of the handles makes no difference

The category of morphisms with the feet of `N` handles (`FurtherNotions.KirbyPlug.handles`) is built
handle by handle, and the contraction puts the handles in one after the other.  Every permutation of
the handles comes from a functor that does not change the contraction.

## Main definitions

* `FurtherNotions.KirbyPlug.FeetSystem`: feet of handles in an enlargement.
* `FurtherNotions.KirbyPlug.FeetSystem.Permutes`: functors that permute the handles.

## Main results

* `FurtherNotions.KirbyPlug.exists_map_permutation`: every permutation of the handles comes from a
  functor.
-/

open CategoryTheory MonoidalCategory Equiv

universe w w' v u

noncomputable section

namespace FurtherNotions.KirbyPlug

open Enlargement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ}

/-- The feet of `N` handles in an enlargement, and the operation that puts the handles in. -/
structure FeetSystem (E : Enlargement.{w} R) (N : ℕ) (A : C → C → Type w') where
  /-- The first feet. -/
  one (P : C) (j : Fin N) : E.Hom (𝟙_ C) P
  /-- The second feet. -/
  two (P : C) (j : Fin N) : E.Hom (𝟙_ C) Pᘁ
  /-- The handles put in. -/
  put {X Y : C} (f : E.Hom X Y) : A X Y

namespace FeetSystem

variable {E : Enlargement.{w} R} {N : ℕ} {A : C → C → Type w'} (T : FeetSystem E N A)

/-- The functor `S` permutes the handles by `σ`, and it changes nothing when they are put in. -/
structure Permutes (S : Map E E) (σ : Perm (Fin N)) : Prop where
  map_one (P : C) (j : Fin N) : S.map (T.one P j) = T.one P (σ j)
  map_two (P : C) (j : Fin N) : S.map (T.two P j) = T.two P (σ j)
  put_map {X Y : C} (f : E.Hom X Y) : T.put (S.map f) = T.put f

/-- The identity functor permutes no handles. -/
theorem permutes_id : T.Permutes (Map.id E) 1 where
  map_one _ _ := rfl
  map_two _ _ := rfl
  put_map _ := rfl

variable (hθ : TensorCat.IsRibbon θ)

/-- The feet of one more handle. -/
def footed : FeetSystem (E.footed hθ) (N + 1) A where
  one P := Fin.lastCases (E.firstLast hθ P) fun j => (toFooted hθ E).map (T.one P j)
  two P := Fin.lastCases (E.secondLast hθ P) fun j => (toFooted hθ E).map (T.two P j)
  put f := T.put (topHom hθ E f)

/-- The first foot of an additional handle is that of the last one. -/
theorem footed_one_last (P : C) : (T.footed hθ).one P (Fin.last N) = E.firstLast hθ P :=
  Fin.lastCases_last (motive := fun _ => (E.footed hθ).Hom (𝟙_ C) P)

/-- The second foot of an additional handle is that of the last one. -/
theorem footed_two_last (P : C) : (T.footed hθ).two P (Fin.last N) = E.secondLast hθ P :=
  Fin.lastCases_last (motive := fun _ => (E.footed hθ).Hom (𝟙_ C) Pᘁ)

/-- The first feet of the other handles are the images of the given ones. -/
theorem footed_one_castSucc (P : C) (j : Fin N) :
    (T.footed hθ).one P j.castSucc = (toFooted hθ E).map (T.one P j) :=
  Fin.lastCases_castSucc (motive := fun _ => (E.footed hθ).Hom (𝟙_ C) P) _

/-- The second feet of the other handles are the images of the given ones. -/
theorem footed_two_castSucc (P : C) (j : Fin N) :
    (T.footed hθ).two P j.castSucc = (toFooted hθ E).map (T.two P j) :=
  Fin.lastCases_castSucc (motive := fun _ => (E.footed hθ).Hom (𝟙_ C) Pᘁ) _

/-- The exchange of the last two handles permutes the feet by their transposition. -/
theorem permutes_exchange : ((T.footed hθ).footed hθ).Permutes (exchange hθ E)
    (swap (Fin.last N).castSucc (Fin.last (N + 1))) where
  map_one P j := by
    induction j using Fin.lastCases with
    | last =>
      rw [swap_apply_right, footed_one_castSucc, footed_one_last, footed_one_last,
        exchange_firstLast]
    | cast j =>
      rw [footed_one_castSucc, exchange_toFooted]
      induction j using Fin.lastCases with
      | last => rw [swap_apply_left, footed_one_last, footed_one_last, Map.footed_firstLast]
      | cast j =>
        rw [swap_apply_of_ne_of_ne, footed_one_castSucc, footed_one_castSucc, Map.footed_toFooted,
          footed_one_castSucc]
        · exact fun h => j.castSucc_ne_last (Fin.castSucc_injective _ h)
        · exact j.castSucc.castSucc_ne_last
  map_two P j := by
    induction j using Fin.lastCases with
    | last =>
      rw [swap_apply_right, footed_two_castSucc, footed_two_last, footed_two_last,
        exchange_secondLast]
    | cast j =>
      rw [footed_two_castSucc, exchange_toFooted]
      induction j using Fin.lastCases with
      | last => rw [swap_apply_left, footed_two_last, footed_two_last, Map.footed_secondLast]
      | cast j =>
        rw [swap_apply_of_ne_of_ne, footed_two_castSucc, footed_two_castSucc, Map.footed_toFooted,
          footed_two_castSucc]
        · exact fun h => j.castSucc_ne_last (Fin.castSucc_injective _ h)
        · exact j.castSucc.castSucc_ne_last
  put_map f := congrArg T.put (topHom_exchange hθ E f)

variable {T} {S S' : Map E E} {σ τ : Perm (Fin N)}

/-- The composite of two functors that permute the handles permutes them by the product. -/
theorem Permutes.comp (h : T.Permutes S σ) (h' : T.Permutes S' τ) :
    T.Permutes (S.comp S') (τ * σ) where
  map_one P j := (congrArg S'.map (h.map_one P j)).trans (h'.map_one P (σ j))
  map_two P j := (congrArg S'.map (h.map_two P j)).trans (h'.map_two P (σ j))
  put_map f := (h'.put_map (S.map f)).trans (h.put_map f)

/-- The extension to one more handle permutes the handles and fixes the last one. -/
theorem Permutes.footed (h : T.Permutes S σ) {τ : Perm (Fin (N + 1))}
    (hl : τ (Fin.last N) = Fin.last N) (hc : ∀ j : Fin N, τ j.castSucc = (σ j).castSucc) :
    (T.footed hθ).Permutes (S.footed hθ) τ where
  map_one P j := by
    induction j using Fin.lastCases with
    | last => rw [hl, footed_one_last, Map.footed_firstLast]
    | cast j => rw [hc, footed_one_castSucc, footed_one_castSucc, Map.footed_toFooted, h.map_one]
  map_two P j := by
    induction j using Fin.lastCases with
    | last => rw [hl, footed_two_last, Map.footed_secondLast]
    | cast j => rw [hc, footed_two_castSucc, footed_two_castSucc, Map.footed_toFooted, h.map_two]
  put_map f := (congrArg T.put (S.topHom_footed hθ f)).trans (h.put_map _)

end FeetSystem

variable {hθ : TensorCat.IsRibbon θ} {N : ℕ}

/-- The feet of `N` handles, one after the other. -/
def standardFeet : (N : ℕ) → FeetSystem (handles hθ R N) N (linear R (ULift.{u} ℤ)).Hom
  | 0 => ⟨fun _ => Fin.elim0, fun _ => Fin.elim0, fun f => f⟩
  | N + 1 => (standardFeet N).footed hθ

/-- The standard first feet are those of the category with the feet of `N` handles. -/
theorem standardFeet_one (P : C) (j : Fin N) :
    (standardFeet (hθ := hθ) (R := R) N).one P j = firstFoot P j := by
  induction N with
  | zero => exact j.elim0
  | succ N ih =>
    induction j using Fin.lastCases with
    | last => exact ((standardFeet N).footed_one_last hθ P).trans (firstFoot_last P).symm
    | cast j =>
      exact ((standardFeet N).footed_one_castSucc hθ P j).trans
        ((congrArg (toFooted hθ (handles hθ R N)).map (ih j)).trans (firstFoot_castSucc P j).symm)

/-- The standard second feet are those of the category with the feet of `N` handles. -/
theorem standardFeet_two (P : C) (j : Fin N) :
    (standardFeet (hθ := hθ) (R := R) N).two P j = secondFoot P j := by
  induction N with
  | zero => exact j.elim0
  | succ N ih =>
    induction j using Fin.lastCases with
    | last => exact ((standardFeet N).footed_two_last hθ P).trans (secondFoot_last P).symm
    | cast j =>
      exact ((standardFeet N).footed_two_castSucc hθ P j).trans
        ((congrArg (toFooted hθ (handles hθ R N)).map (ih j)).trans (secondFoot_castSucc P j).symm)

/-- To put the standard handles in is the contraction. -/
theorem standardFeet_put {X Y : C} (f : (handles hθ R N).Hom X Y) :
    (standardFeet N).put f = contract f := by
  induction N with
  | zero => rfl
  | succ N ih => exact ih _

/-- The transposition of two neighbouring handles comes from a functor. -/
theorem exists_permutes_swap (i : Fin N) :
    ∃ S, (standardFeet (hθ := hθ) (R := R) (N + 1)).Permutes S (swap i.castSucc i.succ) := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    induction i using Fin.lastCases with
    | last => exact ⟨_, (standardFeet N).permutes_exchange hθ⟩
    | cast i =>
      obtain ⟨S, hS⟩ := ih i
      rw [Fin.succ_castSucc]
      exact ⟨_, hS.footed hθ (swap_apply_of_ne_of_ne i.castSucc.castSucc_ne_last.symm
        i.succ.castSucc_ne_last.symm) fun j => (Fin.castSucc_injective _).swap_apply _ _ j⟩

/-- Every permutation of the handles comes from a functor. -/
theorem exists_permutes (σ : Perm (Fin N)) :
    ∃ S, (standardFeet (hθ := hθ) (R := R) N).Permutes S σ := by
  cases N with
  | zero =>
    rw [Subsingleton.elim σ 1]
    exact ⟨_, FeetSystem.permutes_id _⟩
  | succ N =>
    have h := Perm.mclosure_swap_castSucc_succ N ▸ Submonoid.mem_top σ
    induction h using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      exact exists_permutes_swap i
    | one => exact ⟨_, FeetSystem.permutes_id _⟩
    | mul σ τ _ _ hσ hτ =>
      obtain ⟨S, hS⟩ := hσ
      obtain ⟨S', hS'⟩ := hτ
      exact ⟨_, hS'.comp hS⟩

/-- **The order of the handles makes no difference**: every permutation of the handles comes from a
functor, which changes nothing when all handles are put in. -/
theorem exists_map_permutation (σ : Perm (Fin N)) :
    ∃ S : Map (handles hθ R N) (handles hθ R N),
      (∀ P j, S.functor.map (firstFoot P j) = firstFoot P (σ j)) ∧
      (∀ P j, S.functor.map (secondFoot P j) = secondFoot P (σ j)) ∧
      ∀ {X Y : C} (f : (handles hθ R N).Hom X Y), contract (S.map f) = contract f := by
  obtain ⟨S, hS⟩ := exists_permutes (hθ := hθ) (R := R) σ
  refine ⟨S, fun P j => ?_, fun P j => ?_, fun f => ?_⟩
  · rw [← standardFeet_one, ← standardFeet_one]
    exact hS.map_one P j
  · rw [← standardFeet_two, ← standardFeet_two]
    exact hS.map_two P j
  · rw [← standardFeet_put, ← standardFeet_put]
    exact hS.put_map f

end FurtherNotions.KirbyPlug

end
