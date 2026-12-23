import Canon.Lemmas.InfinityCat.TruthValuesPairs

/-!
# Families of truth values in several components

A functor `Φ` to pointed finite sets splits into `k` copies of a functor `Ψ` when the points of
`Φ b` are the pairs of an index and a point of `Ψ b`, compatibly with the maps.  The smash
product of `⟨k⟩` and the cells of an object is the example.  A family of truth values over `Φ b`
is then the same as `k` families over `Ψ b`.

## Main definitions

* `InfinityCat.PropFam.Split`: the splitting.
* `InfinityCat.PropFam.Split.restr`, `InfinityCat.PropFam.Split.join`: the two directions of the
  correspondence of families.
-/

universe w

open CategoryTheory

namespace InfinityCat.PropFam

variable {B : Type w} [Category.{0} B]

/-- A splitting of `Φ` into `k` copies of `Ψ`. -/
structure Split (Φ Ψ : B ⥤ FinPtd.{w}) (k : ℕ) where
  /-- The points of `Φ b` are the pairs of an index and a point of `Ψ b`. -/
  equiv : ∀ b, Fin k × Fin (Ψ.obj b).card ≃ Fin (Φ.obj b).card
  map_equiv : ∀ {b b' : B} (f : b ⟶ b') (β : Fin k) (c : Fin (Ψ.obj b).card),
    Φ.map f (equiv b (β, c)) = Option.map (fun c' => equiv b' (β, c')) (Ψ.map f c)

namespace Split

variable {Φ Ψ : B ⥤ FinPtd.{w}} {k : ℕ} (S : Split Φ Ψ k)

/-- A splitting restricts along a functor to `B`. -/
def whiskerLeft {B' : Type w} [Category.{0} B'] (G : B' ⥤ B) : Split (G ⋙ Φ) (G ⋙ Ψ) k where
  equiv b := S.equiv (G.obj b)
  map_equiv f := S.map_equiv (G.map f)

/-- The component at `β` of a family of truth values over `Φ b`. -/
def restr {b : B} (p : Fin (Φ.obj b).card → Prop) (β : Fin k) (c : Fin (Ψ.obj b).card) : Prop :=
  p (S.equiv b (β, c))

/-- The family over `Φ b` with given components. -/
def join {b : B} (q : Fin k → Fin (Ψ.obj b).card → Prop) (a : Fin (Φ.obj b).card) : Prop :=
  q ((S.equiv b).symm a).1 ((S.equiv b).symm a).2

/-- The components of a joined family are the given ones. -/
@[simp]
theorem restr_join {b : B} (q : Fin k → Fin (Ψ.obj b).card → Prop) : S.restr (S.join q) = q := by
  funext β c
  simp [restr, join]

/-- A family is the join of its components. -/
@[simp]
theorem join_restr {b : B} (p : Fin (Φ.obj b).card → Prop) : S.join (S.restr p) = p := by
  funext a
  simp [restr, join]

/-- A family is carried into another along a morphism exactly when each component is. -/
theorem forall_imp_iff {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) :
    (∀ a a', Φ.map f a = some a' → p a → p' a') ↔
      ∀ β c c', Ψ.map f c = some c' → S.restr p β c → S.restr p' β c' := by
  constructor
  · intro h β c c' hc hp
    exact h _ _ ((S.map_equiv f β c).trans (congrArg (Option.map _) hc)) hp
  · intro h a a' ha hp
    obtain ⟨⟨β, c⟩, rfl⟩ := (S.equiv b).surjective a
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 ((S.map_equiv f β c).symm.trans ha)
    exact h β c c' hc hp

/-- A family is the pushforward of another along a morphism exactly when each component is. -/
theorem forall_push_iff {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) :
    (∀ a', p' a' ↔ ∃ a, Φ.map f a = some a' ∧ p a) ↔
      ∀ β c', S.restr p' β c' ↔ ∃ c, Ψ.map f c = some c' ∧ S.restr p β c := by
  have key (β : Fin k) (c' : Fin (Ψ.obj b').card) :
      (∃ a, Φ.map f a = some (S.equiv b' (β, c')) ∧ p a) ↔
        ∃ c, Ψ.map f c = some c' ∧ S.restr p β c := by
    constructor
    · rintro ⟨a, ha, hp⟩
      obtain ⟨⟨β₀, c⟩, rfl⟩ := (S.equiv b).surjective a
      obtain ⟨c'', hc, h⟩ := Option.map_eq_some_iff.1 ((S.map_equiv f β₀ c).symm.trans ha)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((S.equiv b').injective h)
      exact ⟨c, hc, hp⟩
    · rintro ⟨c, hc, hp⟩
      exact ⟨_, (S.map_equiv f β c).trans (congrArg (Option.map _) hc), hp⟩
  constructor
  · exact fun h β c' => (h _).trans (key β c')
  · intro h a'
    obtain ⟨⟨β, c'⟩, rfl⟩ := (S.equiv b').surjective a'
    exact (h β c').trans (key β c').symm

/-- Joined families are carried into each other along a morphism exactly when the given
components are. -/
theorem forall_imp_join_iff {b b' : B} (f : b ⟶ b') (q : Fin k → Fin (Ψ.obj b).card → Prop)
    (q' : Fin k → Fin (Ψ.obj b').card → Prop) :
    (∀ a a', Φ.map f a = some a' → S.join q a → S.join q' a') ↔
      ∀ β c c', Ψ.map f c = some c' → q β c → q' β c' := by
  rw [S.forall_imp_iff, restr_join, restr_join]

/-- A joined family is the pushforward of another exactly when each component is. -/
theorem forall_push_join_iff {b b' : B} (f : b ⟶ b') (q : Fin k → Fin (Ψ.obj b).card → Prop)
    (q' : Fin k → Fin (Ψ.obj b').card → Prop) :
    (∀ a', S.join q' a' ↔ ∃ a, Φ.map f a = some a' ∧ S.join q a) ↔
      ∀ β c', q' β c' ↔ ∃ c, Ψ.map f c = some c' ∧ q β c := by
  rw [S.forall_push_iff, restr_join, restr_join]

end Split

end InfinityCat.PropFam
