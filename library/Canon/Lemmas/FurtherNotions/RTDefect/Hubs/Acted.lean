/-
Hubs on which the algebras of walls act.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Nets

/-!
# Hubs with actions

The algebras of the walls act on the object of a hub, and those at different ends commute up to the
braiding, in the order of the ends.  This remains true when hubs are joined.

## Main definitions

* `FurtherNotions.RTDefect.Hub.IsActed`: the walls act on a hub.

## Main results

* `FurtherNotions.RTDefect.Hub.isActed_of_joinSteps`: the walls act on the hubs that arise in a net.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

section Actions

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {X Y M M' : B}

/-- What acts on an object acts on isomorphic ones. -/
theorem isAction_conjAct {A : Mon B} {a : A.X ⊗ M ⟶ M} (h : IsAction A a) (e : M ≅ M') :
    IsAction A (conjAct e a) := by
  refine ⟨?_, ?_⟩
  · rw [← whisker_exchange_assoc, reassoc_of% h.1]
    simp
  · rw [← whisker_exchange_assoc, reassoc_of% h.2]
    simp

variable [BraidedCategory B]

/-- Commuting actions on isomorphic objects. -/
theorem braidCommute_conjAct {a : X ⊗ M ⟶ M} {b : Y ⊗ M ⟶ M} (h : BraidCommute a b) (e : M ≅ M') :
    BraidCommute (conjAct e a) (conjAct e b) := by
  rw [BraidCommute] at h ⊢
  calc _ = 𝟙 _ ⊗≫ Y ◁ X ◁ e.inv ⊗≫ (Y ◁ a ≫ b) ≫ e.hom := by simp [conjAct]; monoidal
    _ = 𝟙 _ ⊗≫ ((Y ⊗ X) ◁ e.inv ≫ (β_ Y X).hom ▷ M) ⊗≫ X ◁ b ≫ a ≫ e.hom := by rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; simp [conjAct]; monoidal

/-- Commuting actions, one of them after a full turn. -/
theorem braidCommute_turn {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ) {a : X ⊗ M ⟶ M} {b : Y ⊗ M ⟶ M}
    (h : BraidCommute a b) : BraidCommute b (conjAct (turnIso θ M) a) := by
  have ht : conjAct (turnIso θ M) a =
      (β_ X M).hom ≫ (β_ M X).hom ≫ (turnIso θ X).hom ▷ M ≫ a := by
    have h₁ : a ≫ (turnIso θ M).hom = (turnIso θ (X ⊗ M)).hom ≫ a := θ.hom.naturality a
    have h₂ : (turnIso θ (X ⊗ M)).hom = (β_ X M).hom ≫ (β_ M X).hom ≫ (turnIso θ X).hom ▷ M ≫
      X ◁ (turnIso θ M).hom := by simpa [tensorHom_def] using hθ X M
    simp only [conjAct, h₁, h₂, Category.assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc, whisker_exchange_assoc,
      whiskerLeft_inv_hom_assoc]
  rw [BraidCommute] at h ⊢
  rw [ht, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, h,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right]
  monoidal

/-- Signed actions on isomorphic objects. -/
theorem isSignedAction_conjAct {A : Mon B} {s : ℤˣ} {a : A.X ⊗ M ⟶ M} (h : IsSignedAction A s a)
    (e : M ≅ M') : IsSignedAction A s (conjAct e a) :=
  ⟨fun hs => isAction_conjAct (h.1 hs) e,
    fun hs => isAction_conjAct (A := Mon.braidedOpposite A) (h.2 hs) e⟩

end Actions

namespace Hub

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {D V : Type*}
  {W : Type w} {A : W → B} [∀ i, MonObj (A i)]

/-- At an end `x` in the wall `i` the algebra of `i` acts, or its opposite if the sign `σ x` is
negative, and any two of the actions commute up to the braiding. -/
def IsActed (σ : D → ℤˣ) (m : D → W → Prop) (F : Hub D A) : Prop :=
  (∀ x ∈ F.ends, ∀ i, m x i → IsSignedAction ⟨A i⟩ (σ x) (F.act x i)) ∧
    F.ends.Pairwise fun x y => ∀ i j, BraidCommute (F.act x i) (F.act y j)

variable {θ : 𝟭 B ≅ 𝟭 B}

/-- This does not depend on the place where one starts to read. -/
theorem IsActed.of_isTurned (hθ : IsTwist θ) {σ : D → ℤˣ} {m : D → W → Prop} {F G : Hub D A}
    (h : F.IsActed σ m) (h' : F.IsTurned θ G) : G.IsActed σ m := by
  obtain ⟨l, l', hF, hG, e, he, he'⟩ := h'
  obtain ⟨h₁, h₂⟩ := h
  rw [hF, List.pairwise_append] at h₂
  rw [IsActed, hG, List.pairwise_append]
  refine ⟨fun x hx i hi => ?_, h₂.2.1.imp_of_mem fun hx hy h i j => ?_,
    h₂.1.imp_of_mem fun hx hy h i j => ?_, fun x hx y hy i j => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact he x hx i ▸ isSignedAction_conjAct (h₁ x (by simp [hF, hx]) i hi) e
    · exact he' x hx i ▸ isSignedAction_conjAct
        (isSignedAction_conjAct (h₁ x (by simp [hF, hx]) i hi) _) e
  · rw [he _ hx, he _ hy]
    exact braidCommute_conjAct (h i j) e
  · rw [he' _ hx, he' _ hy]
    exact braidCommute_conjAct (braidCommute_conjAct (h i j) _) e
  · rw [he _ hx, he' _ hy]
    exact braidCommute_conjAct (braidCommute_turn hθ (h₂.2.2 y hy x hx j i)) e

/-- The walls act on two hubs that are joined. -/
theorem IsActed.join {σ : D → ℤˣ} {m : D → W → Prop} {F G : Hub D A} (hF : F.IsActed σ m)
    (hG : G.IsActed σ m) (hd : F.ends.Disjoint G.ends) : (F.join G).IsActed σ m := by
  have h₁ {x : D} (hx : x ∈ F.ends) (i : W) : (F.join G).act x i = actFirst G.obj (F.act x i) :=
    if_pos hx
  have h₂ {x : D} (hx : x ∈ G.ends) (i : W) :
      (F.join G).act x i = passOne false F.obj (G.act x i) := if_neg fun h => hd h hx
  refine ⟨fun x hx i hi => ?_, List.pairwise_append.2 ⟨hF.2.imp_of_mem fun hx hy h i j => ?_,
    hG.2.imp_of_mem fun hx hy h i j => ?_, fun x hx y hy i j => ?_⟩⟩
  · rcases List.mem_append.1 hx with hx | hx
    · rw [h₁ hx]
      have h := hF.1 x hx i hi
      exact ⟨fun hs => isAction_whiskerRight (h.1 hs) _,
        fun hs => isAction_whiskerRight (M := Mon.braidedOpposite _) (h.2 hs) _⟩
    · rw [h₂ hx]
      have h := hG.1 x hx i hi
      exact ⟨fun hs => isAction_passOne (h.1 hs) _,
        fun hs => isAction_passOne (M := Mon.braidedOpposite _) (h.2 hs) _⟩
  · rw [h₁ hx, h₁ hy]
    exact braidCommute_whiskerRight (h i j) _
  · rw [h₂ hx, h₂ hy]
    exact braidCommute_passOne (h i j) (.inr rfl)
  · rw [h₁ hx, h₂ hy]
    exact braidCommute_whiskerRight_passOne _ _

/-- So they act on all hubs that arise in a net. -/
theorem isActed_of_joinSteps (hθ : IsTwist θ) {σ : V × V → ℤˣ} {m : V × V → W → Prop}
    {N N' : Multiset (Quotient (turnedSetoid θ (V × V) A))}
    (hn : (N.bind fun c => (cycle c).toMultiset).Nodup)
    (h : ∀ F : Hub (V × V) A, Quotient.mk _ F ∈ N → F.IsActed σ m)
    (hN : Relation.ReflTransGen (JoinStep θ) N N') {F : Hub (V × V) A}
    (hF : Quotient.mk _ F ∈ N') : F.IsActed σ m := by
  suffices key : (N'.bind fun c => (cycle c).toMultiset).Nodup ∧
      ∀ F : Hub (V × V) A, Quotient.mk _ F ∈ N' → F.IsActed σ m from key.2 F hF
  clear hF
  induction hN with
  | refl => exact ⟨hn, h⟩
  | tail _ h ih =>
    obtain ⟨F, G, x, R, -, -⟩ := h
    obtain ⟨h₁, h₂⟩ := ih
    rw [Multiset.cons_bind, Multiset.cons_bind, ← add_assoc] at h₁
    rw [Multiset.cons_bind]
    have hd : (F.ends ++ G.ends).Nodup := (Multiset.nodup_add.1 h₁).1
    refine ⟨h₁, fun H hH => ?_⟩
    rcases Multiset.mem_cons.1 hH with hH | hH
    · exact ((h₂ F (by simp)).join (h₂ G (by simp)) (List.disjoint_of_nodup_append hd)).of_isTurned
        hθ (IsTurned.symm (Quotient.exact hH))
    · exact h₂ H (by simp [hH])

end Hub

end FurtherNotions.RTDefect

end
