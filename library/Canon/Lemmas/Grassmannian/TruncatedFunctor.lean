/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Regular

/-!
# Truncated semi-simplicial varieties as functors

The face maps of a truncated semi-simplicial variety over `Z` extend in one way to a contravariant
functor on the increasing injections between the ordered sets `{0, …, p}` with `p < r`.

## Main definition

* `Module.Grassmannian.FaceAction`: the composites of face maps that belong to an injection.

## Main result

* `Module.Grassmannian.SmoothTruncation.existsUnique_functor`: the functor with the given faces.
-/

open Set

namespace Module.Grassmannian

universe u

section Faces

/-- The pairs `(x, y)` such that some composite of face maps that belongs to the map `θ` of indices
takes `x` to `y`. -/
inductive FaceAction {r : ℕ} {X : Fin r → Type u}
    (d : ∀ (p : ℕ) (hp : p + 1 < r), Fin (p + 2) → X ⟨p + 1, hp⟩ → X ⟨p, Nat.lt_of_succ_lt hp⟩) :
    ∀ p q : Fin r, (Fin (q + 1) → Fin (p + 1)) → X p → X q → Prop
  | refl (p : Fin r) (x : X p) : FaceAction d p p id x x
  | face (p : ℕ) (hp : p + 1 < r) (i : Fin (p + 2)) (q : Fin r) (θ : Fin (q + 1) → Fin (p + 1))
      (x : X ⟨p + 1, hp⟩) (y : X q)
      (h : FaceAction d ⟨p, Nat.lt_of_succ_lt hp⟩ q θ (d p hp i x) y) :
      FaceAction d ⟨p + 1, hp⟩ q (i.succAbove ∘ θ) x y

variable {r : ℕ} {X : Fin r → Type u}
  {d : ∀ (p : ℕ) (hp : p + 1 < r), Fin (p + 2) → X ⟨p + 1, hp⟩ → X ⟨p, Nat.lt_of_succ_lt hp⟩}

/-- An increasing map that misses `i` factors through the face opposite to `i`. -/
theorem exists_succAbove_comp_eq {m n : ℕ} {θ : Fin m → Fin (n + 1)} (hθ : StrictMono θ)
    {i : Fin (n + 1)} (hi : ∀ k, θ k ≠ i) :
    ∃ θ' : Fin m → Fin n, StrictMono θ' ∧ i.succAbove ∘ θ' = θ := by
  choose θ' h using fun k => Fin.exists_succAbove_eq (hi k)
  refine ⟨θ', fun a b hab => ?_, funext h⟩
  rw [← (Fin.strictMono_succAbove i).lt_iff_lt, h, h]
  exact hθ hab

/-- The increasing maps of an ordered set `{0, …, n - 1}` to itself. -/
theorem eq_id_of_strictMono {n : ℕ} {θ : Fin n → Fin n} (hθ : StrictMono θ) : θ = id :=
  (hθ.range_inj strictMono_id).1 <| by
    rw [(Finite.surjective_of_injective hθ.injective).range_eq, range_id]

/-- Every increasing map acts, by a map of any class that contains the identities and the composites
with face maps. -/
theorem exists_faceAction (P : ∀ p q : Fin r, (X p → X q) → Prop) (hid : ∀ p, P p p id)
    (hface : ∀ p hp i q g, P ⟨p, Nat.lt_of_succ_lt hp⟩ q g → P ⟨p + 1, hp⟩ q (g ∘ d p hp i))
    (p : ℕ) : ∀ (hp : p < r) (q : Fin r) (θ : Fin (q + 1) → Fin (p + 1)), StrictMono θ →
      ∃ f : X ⟨p, hp⟩ → X q, P _ _ f ∧ ∀ x, FaceAction d ⟨p, hp⟩ q θ x (f x) := by
  have hle : ∀ {q p : ℕ} {θ : Fin (q + 1) → Fin (p + 1)}, StrictMono θ → q ≤ p := fun h => by
    simpa using Fintype.card_le_of_injective _ h.injective
  have hrefl : ∀ (p : Fin r) (θ : Fin (p + 1) → Fin (p + 1)), StrictMono θ →
      ∃ f : X p → X p, P _ _ f ∧ ∀ x, FaceAction d p p θ x (f x) := fun p θ hθ => by
    obtain rfl := eq_id_of_strictMono hθ
    exact ⟨id, hid p, fun x => .refl p x⟩
  induction p with
  | zero =>
    intro hp q θ hθ
    obtain rfl : q = ⟨0, hp⟩ := Fin.ext (Nat.le_zero.1 (hle hθ))
    exact hrefl _ θ hθ
  | succ p ih =>
    intro hp q θ hθ
    by_cases hq : q = ⟨p + 1, hp⟩
    · subst hq
      exact hrefl _ θ hθ
    · obtain ⟨i, hi⟩ : ∃ i, ∀ k, θ k ≠ i := by
        by_contra! h
        have h1 := Fintype.card_le_of_surjective θ h
        have h2 := hle hθ
        simp only [Fintype.card_fin] at h1
        exact hq (Fin.ext (by simp only; omega))
      obtain ⟨θ', hθ', rfl⟩ := exists_succAbove_comp_eq hθ hi
      obtain ⟨f, hf, h⟩ := ih (Nat.lt_of_succ_lt hp) q θ' hθ'
      exact ⟨f ∘ d p hp i, hface p hp i q f hf, fun x => .face p hp i q θ' x _ (h _)⟩

namespace FaceAction

variable {p q : Fin r} {x : X p} {y : X q}

/-- Composites of face maps do not raise the level. -/
theorem le {θ : Fin (q + 1) → Fin (p + 1)} (h : FaceAction d p q θ x y) : q ≤ p := by
  induction h with
  | refl => exact le_rfl
  | face p hp i q θ x y _ ih => exact ih.trans (Nat.le_succ p)

/-- The only composite that stays on a level is the empty one. -/
theorem eq {θ : Fin (p + 1) → Fin (p + 1)} {y : X p} (h : FaceAction d p p θ x y) : x = y := by
  cases h with
  | refl => rfl
  | face p hp i q θ _ _ h => exact absurd h.le (Nat.not_succ_le_self p)

/-- A composite that leaves the level begins with a face map. -/
theorem exists_face {p : ℕ} {hp : p + 1 < r} {θ : Fin (q + 1) → Fin (p + 2)} {x : X ⟨p + 1, hp⟩}
    (hq : q ≠ ⟨p + 1, hp⟩) (h : FaceAction d ⟨p + 1, hp⟩ q θ x y) :
    ∃ (i : Fin (p + 2)) (θ' : Fin (q + 1) → Fin (p + 1)), i.succAbove ∘ θ' = θ ∧
      FaceAction d ⟨p, Nat.lt_of_succ_lt hp⟩ q θ' (d p hp i x) y := by
  cases h with
  | refl => exact absurd rfl hq
  | face p hp i q θ _ _ h => exact ⟨i, θ, rfl, h⟩

/-- Composites of face maps can be composed. -/
theorem trans {s : Fin r} {z : X s} {θ : Fin (q + 1) → Fin (p + 1)} {η : Fin (s + 1) → Fin (q + 1)}
    (h : FaceAction d p q θ x y) (h' : FaceAction d q s η y z) : FaceAction d p s (θ ∘ η) x z := by
  induction h with
  | refl => exact h'
  | face p hp i q θ x y _ ih => exact .face p hp i s (θ ∘ η) x z (ih h')

end FaceAction

/-- The relation between faces of faces, for the maps of indices. -/
theorem succAbove_comp_succAbove {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove := by
  funext k
  rcases i with ⟨i, _⟩
  rcases j with ⟨j, _⟩
  rcases k with ⟨k, _⟩
  simp only [Function.comp_apply, Fin.succAbove]
  split_ifs <;> · simp at * <;> lia

/-- If the face maps satisfy the semi-simplicial identities, all composites of them that belong to
one increasing map agree. -/
theorem FaceAction.unique
    (hd : ∀ (p : ℕ) (hp : p + 2 < r) (i j : Fin (p + 2)), i ≤ j → ∀ x,
      d p (Nat.lt_of_succ_lt hp) i (d (p + 1) hp j.succ x) =
        d p (Nat.lt_of_succ_lt hp) j (d (p + 1) hp i.castSucc x)) (p : ℕ) :
    ∀ (hp : p < r) (q : Fin r) (θ : Fin (q + 1) → Fin (p + 1)) (x : X ⟨p, hp⟩) (y y' : X q),
      StrictMono θ → FaceAction d ⟨p, hp⟩ q θ x y → FaceAction d ⟨p, hp⟩ q θ x y' → y = y' := by
  induction p with
  | zero =>
    intro hp q θ x y y' hθ h h'
    obtain rfl : q = ⟨0, hp⟩ := Fin.ext (Nat.le_zero.1 h.le)
    exact h.eq.symm.trans h'.eq
  | succ p ih =>
    intro hp q θ x
    suffices h : ∀ (i j : Fin (p + 2)) (θ₁ θ₂ : Fin (q + 1) → Fin (p + 1)) (y y' : X q), i ≤ j →
        i.succAbove ∘ θ₁ = θ → j.succAbove ∘ θ₂ = θ → StrictMono θ →
        FaceAction d ⟨p, Nat.lt_of_succ_lt hp⟩ q θ₁ (d p hp i x) y →
        FaceAction d ⟨p, Nat.lt_of_succ_lt hp⟩ q θ₂ (d p hp j x) y' → y = y' by
      intro y y' hθ h₁ h₂
      by_cases hq : q = ⟨p + 1, hp⟩
      · subst hq
        exact h₁.eq.symm.trans h₂.eq
      · obtain ⟨i, θ₁, e₁, h₁⟩ := h₁.exists_face hq
        obtain ⟨j, θ₂, e₂, h₂⟩ := h₂.exists_face hq
        obtain hij | hij := le_total i j
        · exact h i j θ₁ θ₂ y y' hij e₁ e₂ hθ h₁ h₂
        · exact (h j i θ₂ θ₁ y' y hij e₂ e₁ hθ h₂ h₁).symm
    intro i j θ₁ θ₂ y y' hij e₁ e₂ hθ h₁ h₂
    have hmono : ∀ {m : ℕ} {i : Fin (m + 1)} {θ' : Fin (q + 1) → Fin m},
        StrictMono (i.succAbove ∘ θ') → StrictMono θ' := fun h a b hab =>
      (Fin.strictMono_succAbove _).lt_iff_lt.1 (h hab)
    obtain rfl | hij := hij.eq_or_lt
    · obtain rfl : θ₁ = θ₂ := Fin.succAbove_right_injective.comp_left (e₁.trans e₂.symm)
      exact ih _ q θ₁ _ y y' (hmono (e₁ ▸ hθ)) h₁ h₂
    · obtain _ | p := p
      · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
        have h := congrFun (e₁.trans e₂.symm) 0
        rw [Function.comp_apply, Function.comp_apply, Subsingleton.elim (θ₁ 0) (θ₂ 0)] at h
        exact absurd (Fin.succAbove_left_injective (funext fun k => Subsingleton.elim k (θ₂ 0) ▸ h))
          hij.ne
      · obtain ⟨i, rfl⟩ : ∃ i' : Fin (p + 2), i'.castSucc = i :=
          ⟨i.castPred (Fin.ne_last_of_lt hij), Fin.castSucc_castPred ..⟩
        obtain ⟨j, rfl⟩ : ∃ j' : Fin (p + 2), j'.succ = j :=
          ⟨j.pred (Fin.ne_zero_of_lt hij), Fin.succ_pred ..⟩
        have hij' : i ≤ j := Fin.castSucc_lt_succ_iff.1 hij
        obtain ⟨θ₃, h₃, rfl⟩ := exists_succAbove_comp_eq (i := j) (hmono (e₁ ▸ hθ)) fun k hk => by
          have h := congrFun (e₁.trans e₂.symm) k
          rw [Function.comp_apply, hk, Fin.succAbove_of_le_castSucc _ _ (by simpa using hij')] at h
          exact Fin.succAbove_ne _ _ h.symm
        obtain rfl : θ₂ = i.succAbove ∘ θ₃ :=
          (Fin.succAbove_right_injective (p := j.succ)).comp_left <| e₂.trans <| e₁.symm.trans <| by
            rw [← Function.comp_assoc, ← succAbove_comp_succAbove hij', Function.comp_assoc]
        obtain ⟨f, -, hf⟩ := exists_faceAction (d := d) (fun _ _ _ => True) (fun _ => trivial)
          (fun _ _ _ _ _ _ => trivial) p (by omega) q θ₃ h₃
        rw [ih _ q _ _ y _ (hmono (e₁ ▸ hθ)) h₁ (.face p _ j q θ₃ _ _ (hf _)),
          ih _ q _ _ y' _ (hmono (e₂ ▸ hθ)) h₂ (.face p _ i q θ₃ _ _ (hf _)), hd p hp i j hij']

/-- Face maps with the semi-simplicial identities extend in one way to a contravariant functor on
the increasing injections.  Its maps belong to every class that contains the identities and the
composites with face maps. -/
theorem existsUnique_faceFunctor
    (hd : ∀ (p : ℕ) (hp : p + 2 < r) (i j : Fin (p + 2)), i ≤ j → ∀ x,
      d p (Nat.lt_of_succ_lt hp) i (d (p + 1) hp j.succ x) =
        d p (Nat.lt_of_succ_lt hp) j (d (p + 1) hp i.castSucc x))
    (P : ∀ p q : Fin r, (X p → X q) → Prop) (hid : ∀ p, P p p id)
    (hface : ∀ p hp i q g, P ⟨p, Nat.lt_of_succ_lt hp⟩ q g → P ⟨p + 1, hp⟩ q (g ∘ d p hp i)) :
    ∃! F : ∀ p q : Fin r, (Fin (q + 1) ↪o Fin (p + 1)) → X p → X q,
      (∀ p q θ, P p q (F p q θ)) ∧ (∀ p x, F p p (RelEmbedding.refl _) x = x) ∧
      (∀ p q s θ η x, F p s (η.trans θ) x = F q s η (F p q θ x)) ∧
      ∀ p hp i x, F ⟨p + 1, hp⟩ ⟨p, Nat.lt_of_succ_lt hp⟩ (Fin.succAboveOrderEmb i) x =
        d p hp i x := by
  choose F hF h using fun (p q : Fin r) (θ : Fin (q + 1) ↪o Fin (p + 1)) =>
    exists_faceAction (d := d) P hid hface p.1 p.2 q θ θ.strictMono
  refine ⟨F, ⟨hF, fun p x => ?_, fun p q s θ η x => ?_, fun p hp i x => ?_⟩, ?_⟩
  · exact (h p p (RelEmbedding.refl _) x).eq.symm
  · exact FaceAction.unique hd p.1 p.2 s _ x _ _ (θ.strictMono.comp η.strictMono)
      (h p s (η.trans θ) x) ((h p q θ x).trans (h q s η _))
  · have h' : FaceAction d ⟨p + 1, hp⟩ ⟨p, _⟩ i.succAbove x (d p hp i x) :=
      .face p hp i ⟨p, _⟩ id x _ (.refl _ _)
    exact FaceAction.unique hd (p + 1) hp _ _ x _ _ (Fin.strictMono_succAbove i)
      (h ⟨p + 1, hp⟩ ⟨p, Nat.lt_of_succ_lt hp⟩ (Fin.succAboveOrderEmb i) x) h'
  · rintro G ⟨-, hid, hcomp, hface⟩
    have key : ∀ {p q : Fin r} {θ : Fin (q + 1) → Fin (p + 1)} {x : X p} {y : X q},
        FaceAction d p q θ x y → ∀ θ' : Fin (q + 1) ↪o Fin (p + 1), ⇑θ' = θ → G p q θ' x = y :=
      fun h => by
      induction h with
      | refl p x =>
        intro θ' hθ'
        obtain rfl : θ' = RelEmbedding.refl _ := DFunLike.coe_injective hθ'
        exact hid p x
      | face p hp i q θ x y _ ih =>
        intro θ' hθ'
        have hθ : StrictMono θ := fun a b hab => (Fin.strictMono_succAbove i).lt_iff_lt.1 <| by
          have h := θ'.strictMono hab
          rwa [hθ'] at h
        obtain rfl : θ' = (OrderEmbedding.ofStrictMono θ hθ).trans (Fin.succAboveOrderEmb i) :=
          DFunLike.coe_injective hθ'
        exact (hcomp ⟨p + 1, hp⟩ ⟨p, Nat.lt_of_succ_lt hp⟩ q (Fin.succAboveOrderEmb i) _ x).trans <|
          (congrArg _ (hface p hp i x)).trans (ih (OrderEmbedding.ofStrictMono θ hθ) rfl)
    funext p q θ x
    exact key (h p q θ x) θ rfl

end Faces

namespace SmoothTruncation

open FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {r : ℕ}

/-- **The levels of a truncated semi-simplicial variety are a functor.**  There is exactly one
contravariant functor from the ordered sets `{0, …, p}` with `p < r` and their increasing injections
to the varieties over `Z`, with regular maps over `Z`, that takes the inclusions of the faces to the
face maps. -/
theorem existsUnique_functor (D : SmoothTruncation Z r) :
    ∃! F : ∀ p q : Fin r, (Fin (q + 1) ↪o Fin (p + 1)) → (D.obj p).points → (D.obj q).points,
      (∀ p q θ, IsRegularPairMap _ _ (F p q θ) ∧ ∀ x, D.toBase q (F p q θ x) = D.toBase p x) ∧
      (∀ p x, F p p (RelEmbedding.refl _) x = x) ∧
      (∀ p q s θ η x, F p s (η.trans θ) x = F q s η (F p q θ x)) ∧
      ∀ p hp i x, F ⟨p + 1, hp⟩ ⟨p, Nat.lt_of_succ_lt hp⟩ (Fin.succAboveOrderEmb i) x =
        D.face p hp i x :=
  existsUnique_faceFunctor (X := fun p => (D.obj p).points) D.face_face
    (fun p q f => IsRegularPairMap _ _ f ∧ ∀ x, D.toBase q (f x) = D.toBase p x)
    (fun _ => ⟨isRegularPairMap_inclusion subset_rfl, fun _ => rfl⟩)
    fun p hp i _ _ hg => ⟨isRegularPairMap_comp (g := D.face p hp i) hg.1 (D.isRegular_face p hp i),
      fun x => (hg.2 _).trans (D.toBase_face p hp i x)⟩

end SmoothTruncation

end Module.Grassmannian
