/-
Points of walls beside a hub.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.PairingStrands
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.States

/-!
# Points of walls beside a hub

A point of a wall next to a hub can be added to it.  The algebra of the wall stands beside the
object of the hub, and its strand does the same at both ends of the edge between them.  So the
states are those of the hub before, with the further end of the wall at the place of this edge.

## Main definitions

* `FurtherNotions.RTDefect.besideMap`: from an object to the same object with an algebra beside it.
* `FurtherNotions.RTDefect.Hub.beside`: one hub beside another one, between two of its ends.

## Main results

* `FurtherNotions.RTDefect.Hub.nonempty_linearEquiv_beside`: the states with a point of a wall.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat DefectTQFT.RTDefect
  FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

section Pairs

variable {D : Type*} {W : Type*} {i : W} {m m' : W → D → D → Prop} {l e l' : List D} {x x' y : D}

open Classical in
/-- The edges at two hubs that are joined at the edge between `x` and `y` are this one and those of
the second hub, with `x'` in place of `y`. -/
theorem pair_beside (hn : (l ++ e ++ y :: l').Nodup) (hx : [x', x].Sublist e)
    (hm : ∀ j z z', (m j z z' ↔ m j z' z) ∧ (m' j z z' ↔ m' j z' z))
    (hm₁ : ∀ j, ∀ z ∈ l ++ l', ∀ z' ∈ l ++ l', (m' j z z' ↔ m j z z'))
    (hm₂ : ∀ j, ∀ z ∈ l ++ l', (m' j x' z ↔ m j y z))
    (hm₄ : ∀ j z, (m' j x z ↔ j = i ∧ z = y) ∧ (m' j y z ↔ j = i ∧ z = x))
    (hm₅ : ∀ j, ∀ z ∈ e, z ≠ x → z ≠ x' → ∀ z', ¬ m' j z z') {j : W} {u v : D} :
    let r : D → D := Function.update id y x'
    (m j u v → [u, v].Sublist (l ++ y :: l') →
      m' j (r u) (r v) ∧ [r u, r v].Sublist (l ++ e ++ y :: l')) ∧
    (m' j u v → [u, v].Sublist (l ++ e ++ y :: l') → (j = i ∧ u = x ∧ v = y) ∨
      ∃ u' v', m j u' v' ∧ [u', v'].Sublist (l ++ y :: l') ∧ r u' = u ∧ r v' = v) := by
  have hd := List.disjoint_of_nodup_append hn
  have hd' := List.disjoint_of_nodup_append hn.of_append_left
  have hyl' : y ∉ l' := (List.nodup_cons.1 hn.of_append_right).1
  have hyl : y ∉ l := fun h => hd (List.mem_append_left _ h) List.mem_cons_self
  have hye : y ∉ e := fun h => hd (List.mem_append_right _ h) List.mem_cons_self
  have hx'e : x' ∈ e := hx.subset (by simp)
  have hxe : x ∈ e := hx.subset (by simp)
  have hle {z : D} (h : z ∈ l) : z ∉ e := fun h' => hd' h h'
  have hle' {z : D} (h : z ∈ l') : z ∉ e := fun h' =>
    hd (List.mem_append_right _ h') (List.mem_cons_of_mem _ h)
  have mem {l : List D} (h : [u, v].Sublist l) : u ∈ l ∧ v ∈ l := by simpa using h.subset
  intro r
  have hr {z : D} (h : z ∈ l) : r z = z := Function.update_of_ne (by rintro rfl; exact hyl h) _ _
  have hr' {z : D} (h : z ∈ l') : r z = z := Function.update_of_ne (by rintro rfl; exact hyl' h) _ _
  have hry : r y = x' := Function.update_self ..
  change (_ → [u, v].Sublist (l ++ ([y] ++ l')) → _ ∧ [r u, r v].Sublist (l ++ e ++ ([y] ++ l'))) ∧
    (_ → [u, v].Sublist (l ++ e ++ ([y] ++ l')) → _ ∨ ∃ u' v', _ ∧
      [u', v'].Sublist (l ++ ([y] ++ l')) ∧ _)
  simp only [pair_sublist_append, List.mem_append, List.mem_singleton]
  constructor
  · rintro h (h' | ⟨hu, rfl | hv⟩ | h' | ⟨rfl, hv⟩ | h')
    · have hu := mem h'
      rw [hr hu.1, hr hu.2]
      exact ⟨(hm₁ _ _ (by simp [hu]) _ (by simp [hu])).2 h, by simp [h']⟩
    · rw [hr hu, hry]
      exact ⟨(hm _ _ _).2.1 ((hm₂ _ _ (by simp [hu])).2 ((hm _ _ _).1.1 h)), by simp [hu, hx'e]⟩
    · rw [hr hu, hr' hv]
      exact ⟨(hm₁ _ _ (by simp [hu]) _ (by simp [hv])).2 h, by simp [hu, hv]⟩
    · exact absurd h'.length_le (by simp)
    · rw [hr' hv, hry]
      exact ⟨(hm₂ _ _ (by simp [hv])).2 h, by simp [hv, hx'e]⟩
    · have hu := mem h'
      rw [hr' hu.1, hr' hu.2]
      exact ⟨(hm₁ _ _ (by simp [hu]) _ (by simp [hu])).2 h, by simp [h']⟩
  · intro h h'
    have hs {z z' : D} (h : m' j z z') : m' j z' z := (hm _ _ _).2.1 h
    have he {z z' : D} (hz : z ∈ e) (h : m' j z z') : (z = x ∧ j = i ∧ z' = y) ∨ z = x' := by
      by_cases h₁ : z = x
      · exact .inl ⟨h₁, (hm₄ _ _).1.1 (h₁ ▸ h)⟩
      · by_contra h₂
        exact hm₅ _ _ hz h₁ (fun h => h₂ (.inr h)) _ h
    have hm₁' (hu : u ∈ l ∨ u ∈ l') (hv : v ∈ l ∨ v ∈ l') : m j u v ∧ r u = u ∧ r v = v :=
      ⟨(hm₁ _ _ (List.mem_append.2 hu) _ (List.mem_append.2 hv)).1 h, hu.elim hr hr',
        hv.elim hr hr'⟩
    rcases h' with (h' | ⟨hu, hv⟩ | h') | ⟨hu | hu, rfl | hv⟩ | h' | ⟨rfl, hv⟩ | h'
    · obtain ⟨h₁, h₂⟩ := hm₁' (.inl (mem h').1) (.inl (mem h').2)
      exact .inr ⟨u, v, h₁, .inl h', h₂⟩
    · obtain ⟨-, -, rfl⟩ | rfl := he hv (hs h)
      · exact absurd hu hyl
      · exact .inr ⟨u, y, (hm _ _ _).1.1 ((hm₂ _ _ (by simp [hu])).1 (hs h)),
          .inr (.inl ⟨hu, .inl rfl⟩), hr hu, hry⟩
    · obtain ⟨-, -, rfl⟩ | rfl := he (mem h').1 h
      · exact absurd (mem h').2 hye
      · obtain ⟨-, -, rfl⟩ | rfl := he (mem h').2 (hs h)
        · exact absurd (mem h').1 hye
        · exact absurd (hn.of_append_left.of_append_right.sublist h') (by simp)
    · obtain ⟨-, rfl⟩ := (hm₄ _ _).2.1 (hs h)
      exact absurd hxe (hle hu)
    · obtain ⟨h₁, h₂⟩ := hm₁' (.inl hu) (.inr hv)
      exact .inr ⟨u, v, h₁, .inr (.inl ⟨hu, .inr hv⟩), h₂⟩
    · obtain ⟨rfl, rfl⟩ := (hm₄ _ _).2.1 (hs h)
      exact .inl ⟨rfl, rfl, rfl⟩
    · obtain ⟨-, -, rfl⟩ | rfl := he hu h
      · exact absurd hv hyl'
      · exact .inr ⟨y, v, (hm₂ _ _ (by simp [hv])).1 h, .inr (.inr (.inr (.inl ⟨rfl, hv⟩))), hry,
          hr' hv⟩
    · exact absurd h'.length_le (by simp)
    · obtain ⟨-, rfl⟩ := (hm₄ _ _).2.1 h
      exact absurd hxe (hle' hv)
    · obtain ⟨h₁, h₂⟩ := hm₁' (.inr (mem h').1) (.inr (mem h').2)
      exact .inr ⟨u, v, h₁, .inr (.inr (.inr (.inr h'))), h₂⟩

end Pairs

section Beside

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {A : B} [FrobeniusObj A] {M : B}

/-- The algebra `A` beside an object on which it acts: the copairing of `A`, whose second factor is
joined to the object. -/
def besideMap (a : A ⊗ M ⟶ M) : M ⟶ A ⊗ M :=
  (λ_ M).inv ≫ (η[A] ≫ Δ[A]) ▷ M ≫ (α_ A A M).hom ≫ A ◁ a

/-- The counit takes the algebra away. -/
theorem besideMap_counit {a : A ⊗ M ⟶ M} (h : η[A] ▷ M ≫ a = (λ_ M).hom) :
    besideMap a ≫ ε[A] ▷ M ≫ (λ_ M).hom = 𝟙 M := by
  calc _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ M ⊗≫ (A ◁ a ≫ ε[A] ▷ M) ⊗≫ 𝟙 _ := by
        rw [besideMap]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A] ≫ ε[A] ▷ A) ▷ M ⊗≫ a := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ▷ M ≫ a) := by rw [ComonObj.counit_comul]; monoidal
    _ = _ := by rw [h]; monoidal

/-- A morphism to the object, before the algebra is put beside it. -/
theorem comp_besideMap {X : B} (g : X ⟶ M) (a : A ⊗ M ⟶ M) :
    g ≫ besideMap a = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X ⊗≫ A ◁ (A ◁ g ≫ a) := by
  calc _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ g ≫ (η[A] ≫ Δ[A]) ▷ M) ⊗≫ A ◁ a := by rw [besideMap]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A strand that is joined to the algebra. -/
theorem whiskerLeft_besideMap_actFirst (a : A ⊗ M ⟶ M) (u : A ⊗ A ⟶ A) :
    A ◁ besideMap a ≫ actFirst M u =
      𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ u ▷ A) ▷ M ⊗≫ A ◁ a := by
  calc _ = 𝟙 _ ⊗≫ A ◁ (η[A] ≫ Δ[A]) ▷ M ⊗≫ ((A ⊗ A) ◁ a ≫ u ▷ M) := by
        rw [besideMap]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable [BraidedCategory B]

/-- A strand that passes the algebra. -/
theorem whiskerLeft_besideMap_passOne {Z : B} (b : Bool) (a : A ⊗ M ⟶ M) (d : Z ⊗ M ⟶ M) :
    Z ◁ besideMap a ≫ passOne b A d =
      𝟙 _ ⊗≫ (Z ◁ (η[A] ≫ Δ[A]) ≫ (α_ Z A A).inv ≫ strandCrossing b Z A ▷ A ≫
        (α_ A Z A).hom) ▷ M ⊗≫ A ◁ (Z ◁ a ≫ d) := by
  calc _ = 𝟙 _ ⊗≫ Z ◁ (η[A] ≫ Δ[A]) ▷ M ⊗≫ ((Z ⊗ A) ◁ a ≫ strandCrossing b Z A ▷ M) ⊗≫
        A ◁ d := by rw [besideMap]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A strand passes the copairing. -/
theorem strandCrossing_copairing (b : Bool) (Z : B) :
    Z ◁ (η[A] ≫ Δ[A]) ≫ (α_ Z A A).inv ≫ strandCrossing b Z A ▷ A ≫ (α_ A Z A).hom ≫
        A ◁ strandCrossing b Z A =
      (ρ_ Z).hom ≫ (λ_ Z).inv ≫ (η[A] ≫ Δ[A]) ▷ Z ≫ (α_ A A Z).hom := by
  have hu : strandCrossing b Z (𝟙_ B) = (ρ_ Z).hom ≫ (λ_ Z).inv := by
    cases b
    · exact braiding_tensorUnit_right Z
    · exact braiding_inv_tensorUnit_left Z
  have h := strandCrossing_naturality_right b Z (η[A] ≫ Δ[A])
  rw [strandCrossing_tensor_right, hu] at h
  rw [← cancel_mono (α_ A A Z).inv]
  simpa using h

/-- A strand passes the algebra and is joined to the object if it commutes with the action. -/
theorem besideMap_passOne {Z : B} {b : Bool} {a : A ⊗ M ⟶ M} {d : Z ⊗ M ⟶ M}
    (h : Z ◁ a ≫ d = 𝟙 _ ⊗≫ strandCrossing b Z A ▷ M ⊗≫ A ◁ d ≫ a) :
    Z ◁ besideMap a ≫ passOne b A d = d ≫ besideMap a := by
  rw [whiskerLeft_besideMap_passOne, h, comp_besideMap]
  calc _ = 𝟙 _ ⊗≫ (Z ◁ (η[A] ≫ Δ[A]) ≫ (α_ Z A A).inv ≫ strandCrossing b Z A ▷ A ≫
        (α_ A Z A).hom ≫ A ◁ strandCrossing b Z A) ▷ M ⊗≫ A ◁ (A ◁ d ≫ a) := by monoidal
    _ = _ := by rw [strandCrossing_copairing]; monoidal

omit [BraidedCategory B] [FrobeniusObj A] in
/-- A strand is turned before or after it is joined to a state. -/
theorem endTurn_strandOn_actFirst {θ : 𝟭 B ≅ 𝟭 B} {s : ℤˣ} {Z : B} (f : 𝟙_ B ⟶ A ⊗ M)
    (b : Z ⊗ A ⟶ A) : endTurn θ s Z ≫ strandOn f (actFirst M b) =
      strandOn f (actFirst M (endTurn θ s Z ▷ A ≫ b)) := by
  rw [strandOn, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp [strandOn, actFirst]

variable {θ : 𝟭 B ≅ 𝟭 B} {s : ℤˣ} {a : A ⊗ M ⟶ M}

/-- What the turned strand of a wall does at a point of it. -/
theorem endTurn_regularAct : endTurn θ s A ▷ A ≫ regularAct θ false s ⟨A⟩ =
    if s = 1 then μ[A] else sideTurn θ false A ▷ A ≫ strandCrossing false A A ≫ μ[A] := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [endTurn, regularAct, sideTurn]

/-- Two strands that are joined to the object are joined to each other. -/
theorem whiskerLeft_act_act (h : IsSignedAction ⟨A⟩ s a) :
    A ◁ a ≫ a = (α_ A A M).inv ≫
      (if s = 1 then μ[A] else (β_ A A).hom ≫ μ[A]) ▷ M ≫ a := by
  rw [Iso.eq_inv_comp]
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact (h.1 rfl).2.symm
  · exact (h.2 rfl).2.symm

variable (hA : ∀ b, sideTurn θ b A ▷ A ≫ strandCrossing b A A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A])
include hA

/-- At the end of the edge between the algebra and the object, the strand of the wall may be joined
to either of them. -/
theorem besideMap_second (ha : IsSignedAction ⟨A⟩ (-s) a) (g : 𝟙_ B ⟶ M) :
    endTurn θ s A ≫ strandOn (g ≫ besideMap a) (actFirst M (regularAct θ false s ⟨A⟩)) =
      strandOn (g ≫ besideMap a) (passOne false A a) := by
  have h₂ := copairing_rotate (hA false)
  have h₃ := copairing_slide (A := A)
  suffices h : A ◁ besideMap a ≫ actFirst M (endTurn θ s A ▷ A ≫ regularAct θ false s ⟨A⟩) =
      A ◁ besideMap a ≫ passOne false A a by
    rw [endTurn_strandOn_actFirst, strandOn, strandOn, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, h, Category.assoc]
  rw [whiskerLeft_besideMap_passOne, whiskerLeft_besideMap_actFirst, endTurn_regularAct,
    whiskerLeft_act_act ha]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [if_pos rfl, h₃, if_neg (by decide)]
    change _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
      (α_ A A A).hom) ▷ M ⊗≫ _
    monoidal
  · rw [if_neg (by decide), if_pos (by decide)]
    change 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (sideTurn θ false A ▷ A ≫ (β_ A A).hom ≫
      μ[A]) ▷ A) ▷ M ⊗≫ _ = _
    rw [h₂]
    change _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
      (α_ A A A).hom) ▷ M ⊗≫ _
    monoidal

/-- At the other end of the wall at the algebra, its strand does what it did at the object. -/
theorem besideMap_first (ha : IsSignedAction ⟨A⟩ s a) :
    A ◁ besideMap a ≫ actFirst M (regularAct θ true s ⟨A⟩) = a ≫ besideMap a := by
  have h₁ : regularAct θ true s ⟨A⟩ =
      if s = 1 then μ[A] else sideTurn θ true A ▷ A ≫ strandCrossing true A A ≫ μ[A] := by
    simp [regularAct, sideTurn]
  have h₂ := @copairing_rotate _ _ _ _ _ (reverseBraiding B) _ (hA true)
  rw [whiskerLeft_besideMap_actFirst, comp_besideMap, h₁, whiskerLeft_act_act ha]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [if_pos rfl, if_pos rfl, copairing_mul_left]
    calc _ = 𝟙 _ ⊗≫ ((λ_ A).hom ≫ Δ[A]) ▷ M ⊗≫ A ◁ a := by monoidal
      _ = _ := by rw [← copairing_mul_right]; monoidal
  · rw [if_neg (by decide), if_neg (by decide)]
    have h : strandCrossing true A A ≫ (β_ A A).hom = 𝟙 (A ⊗ A) := (β_ A A).inv_hom_id
    calc _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ strandCrossing true A A ▷ A ≫
          (α_ A A A).hom ≫ A ◁ μ[A]) ▷ M ⊗≫ A ◁ a := congrArg (fun t => 𝟙 _ ⊗≫ t ▷ M ⊗≫ A ◁ a) h₂
      _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ strandCrossing true A A ▷ A ≫
          (α_ A A A).hom ≫ A ◁ (strandCrossing true A A ≫ (β_ A A).hom) ≫ A ◁ μ[A]) ▷ M ⊗≫
            A ◁ a := by rw [h]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ strandCrossing true A A ▷ A ≫
          (α_ A A A).hom ≫ A ◁ strandCrossing true A A) ▷ M ⊗≫
            A ◁ (((β_ A A).hom ≫ μ[A]) ▷ M ≫ a) := by monoidal
      _ = _ := by rw [strandCrossing_copairing]; monoidal

/-- A state comes from the object if the strand of the wall may be joined to the algebra or to the
object. -/
theorem comp_counit_besideMap {f : 𝟙_ B ⟶ A ⊗ M}
    (hf : endTurn θ s A ≫ strandOn f (actFirst M (regularAct θ false s ⟨A⟩)) =
      strandOn f (passOne false A a)) : (f ≫ ε[A] ▷ M ≫ (λ_ M).hom) ≫ besideMap a = f := by
  have hu : (endTurn θ s A ▷ A ≫ regularAct θ false s ⟨A⟩) ≫ ε[A] = μ[A] ≫ ε[A] := by
    have h := hA false
    rw [endTurn_regularAct]
    split_ifs
    · rfl
    · simpa using h
  rw [endTurn_strandOn_actFirst] at hf
  have hε : strandOn f (passOne false A a) ≫ ε[A] ▷ M =
      𝟙 _ ⊗≫ A ◁ (f ≫ ε[A] ▷ M) ⊗≫ a ⊗≫ 𝟙 _ := by
    have h : strandCrossing false A A ≫ ε[A] ▷ A = A ◁ ε[A] ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
      rw [← strandCrossing_naturality_right]
      exact congrArg (A ◁ ε[A] ≫ ·) (braiding_tensorUnit_right A)
    calc _ = 𝟙 _ ⊗≫ A ◁ f ⊗≫ strandCrossing false A A ▷ M ⊗≫ (A ◁ a ≫ ε[A] ▷ M) := by
          simp only [strandOn, passOne]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ f ⊗≫ (strandCrossing false A A ≫ ε[A] ▷ A) ▷ M ⊗≫ a ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [h]; monoidal
  symm
  calc f = 𝟙 _ ⊗≫ f ⊗≫ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A])) ▷ M ⊗≫
        𝟙 _ := by rw [copairing_pairing']; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ f ≫ (η[A] ≫ Δ[A]) ▷ (A ⊗ M)) ⊗≫
        A ◁ ((endTurn θ s A ▷ A ≫ regularAct θ false s ⟨A⟩) ≫ ε[A]) ▷ M ⊗≫ 𝟙 _ := by
        rw [hu]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ⊗≫ A ◁ (strandOn f (actFirst M
        (endTurn θ s A ▷ A ≫ regularAct θ false s ⟨A⟩)) ≫ ε[A] ▷ M) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ⊗≫ A ◁ (A ◁ (f ≫ ε[A] ▷ M) ⊗≫ a) := by
        rw [hf, hε]; monoidal
    _ = _ := by
        rw [comp_besideMap]; monoidal

end Beside

namespace Hub

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {D : Type*}
  {W : Type w} {A : W → B}

open Classical in
/-- The hub `F` beside `G`, between the ends `l` and `l'` of it.  Strands from the ends `l` to `G`
pass `F` behind it, those from `l'` in front of it. -/
def beside (l l' : List D) (F G : Hub D A) : Hub D A where
  obj := F.obj ⊗ G.obj
  ends := l ++ F.ends ++ l'
  act x i := if x ∈ F.ends then actFirst G.obj (F.act x i)
    else passOne (decide (x ∈ l)) F.obj (G.act x i)

variable (k : Type*) [CommRing k] [Preadditive B] [Linear k B] [MonoidalPreadditive B]
  [MonoidalLinear k B] {θ : 𝟭 B ≅ 𝟭 B}

/-- A point of the wall `i`, between whose ends `x'` and `x` there are edges in regions, is put
beside a hub where the wall leaves this at the end `y`. -/
theorem nonempty_linearEquiv_beside {i : W} [FrobeniusObj (A i)]
    (hA : ∀ b, sideTurn θ b (A i) ▷ A i ≫ strandCrossing b (A i) (A i) ≫ μ[A i] ≫ ε[A i] =
      μ[A i] ≫ ε[A i])
    {σ : D → ℤˣ} {m m' : W → D → D → Prop} {F G : Hub D A} {l l' : List D} {x x' y : D}
    (e : F.obj = A i) (hn : (l ++ F.ends ++ y :: l').Nodup) (hx : [x', x].Sublist F.ends)
    (hG : G.ends = l ++ y :: l') (hσ : σ x' = -σ x) (hσ' : σ y = -σ x)
    (hx₁ : F.act x' i = A i ◁ eqToHom e ≫ regularAct θ true (σ x') ⟨A i⟩ ≫ eqToHom e.symm)
    (hx₂ : F.act x i = A i ◁ eqToHom e ≫ regularAct θ false (σ x) ⟨A i⟩ ≫ eqToHom e.symm)
    (hy : IsSignedAction ⟨A i⟩ (σ y) (G.act y i))
    (hl : ∀ z ∈ l, ∀ j, BraidCommute (G.act z j) (G.act y i))
    (hl' : ∀ z ∈ l', ∀ j, BraidCommute (G.act y i) (G.act z j))
    (hm : ∀ j z z', (m j z z' ↔ m j z' z) ∧ (m' j z z' ↔ m' j z' z))
    (hm₁ : ∀ j, ∀ z ∈ l ++ l', ∀ z' ∈ l ++ l', (m' j z z' ↔ m j z z'))
    (hm₂ : ∀ j, ∀ z ∈ l ++ l', (m' j x' z ↔ m j y z)) (hm₃ : ∀ j z, m j y z → j = i)
    (hm₄ : ∀ j z, (m' j x z ↔ j = i ∧ z = y) ∧ (m' j y z ↔ j = i ∧ z = x))
    (hm₅ : ∀ j, ∀ z ∈ F.ends, z ≠ x → z ≠ x' → ∀ z', ¬ m' j z z') :
    Nonempty (states k θ σ m' (beside l (y :: l') F G) ≃ₗ[k] states k θ σ m G) := by
  obtain ⟨X, ends, act⟩ := F
  dsimp only at e hn hx hx₁ hx₂ hm₅
  subst e
  simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    at hx₁ hx₂
  let a := G.act y i
  let H : Hub D A := beside l (y :: l') ⟨A i, ends, act⟩ G
  let ψ : G.obj ⟶ H.obj := besideMap a
  let π : H.obj ⟶ G.obj := ε[A i] ▷ G.obj ≫ (λ_ G.obj).hom
  have hψ : ψ ≫ π = 𝟙 _ := besideMap_counit
    ((Int.units_eq_one_or (σ y)).elim (fun h => (hy.1 h).1) fun h => (hy.2 h).1)
  have : Mono ψ := SplitMono.mono ⟨π, hψ⟩
  -- what acts at the ends of the new hub
  have hd := List.disjoint_of_nodup_append hn
  have hle {z : D} (h : z ∈ l) : z ∉ ends := List.disjoint_of_nodup_append hn.of_append_left h
  have hye : y ∉ ends := fun h => hd (List.mem_append_right _ h) List.mem_cons_self
  have hyl : y ∉ l := fun h => hd (List.mem_append_left _ h) List.mem_cons_self
  have hyl' : y ∉ l' := (List.nodup_cons.1 hn.of_append_right).1
  have hxe : x' ∈ ends ∧ x ∈ ends := by simpa using hx.subset
  have hx₃ : H.act x i = actFirst G.obj (regularAct θ false (σ x) ⟨A i⟩) := by
    simp [H, beside, hxe, hx₂]
  have hy₃ : H.act y i = passOne false (A i) a := by simp [H, beside, hye, hyl, a]
  classical
  let r : D → D := Function.update id y x'
  have hr {z : D} (h : z ≠ y) : r z = z := Function.update_of_ne h _ _
  have hry : r y = x' := Function.update_self ..
  have hσr (u : D) : σ (r u) = σ u := by
    by_cases h : u = y
    · rw [h, hry, hσ, hσ']
    · rw [hr h]
  have act_r {u : D} (hu : u ∈ G.ends) {j : W} (hj : u = y → j = i) :
      A j ◁ ψ ≫ H.act (r u) j = G.act u j ≫ ψ := by
    rw [hG, List.mem_append, List.mem_cons] at hu
    rcases hu with hu | rfl | hu
    · have h : H.act u j = passOne true (A i) (G.act u j) := by simp [H, beside, hle hu, hu]
      rw [hr (by rintro rfl; exact hyl hu), h]
      refine besideMap_passOne ?_
      have h' := hl u hu j
      have h'' : (β_ (A i) (A j)).hom ≫ strandCrossing true (A j) (A i) = 𝟙 _ :=
        (β_ (A i) (A j)).hom_inv_id
      rw [BraidCommute] at h'
      rw [← cancel_epi ((α_ (A i) (A j) G.obj).inv ≫ (β_ (A i) (A j)).hom ▷ G.obj ≫
        (α_ (A j) (A i) G.obj).hom)]
      simp only [Category.assoc]
      rw [← h']
      symm
      calc _ = 𝟙 _ ⊗≫ ((β_ (A i) (A j)).hom ≫ strandCrossing true (A j) (A i)) ▷ G.obj ⊗≫
            A i ◁ G.act u j ≫ a := by monoidal
        _ = _ := by rw [h'']; monoidal
    · obtain rfl := hj rfl
      have h : H.act x' j = actFirst G.obj (act x' j) := by simp [H, beside, hxe]
      rw [hry, h, hx₁, hσ, ← hσ']
      exact besideMap_first hA hy
    · have h : H.act u j = passOne false (A i) (G.act u j) := by
        have h₁ : u ∉ ends := fun h => hd (List.mem_append_right _ h) (List.mem_cons_of_mem _ hu)
        have h₂ : u ∉ l := fun h => hd (List.mem_append_left _ h) (List.mem_cons_of_mem _ hu)
        simp [H, beside, h₁, h₂]
      rw [hr (by rintro rfl; exact hyl' hu), h]
      refine besideMap_passOne ((hl' u hu j).trans ?_)
      change _ = 𝟙 _ ⊗≫ (β_ (A j) (A i)).hom ▷ G.obj ⊗≫ A i ◁ G.act u j ≫ a
      monoidal
  -- the edges at `G` and at the new hub
  have strand {u : D} (hu : u ∈ G.ends) {j : W} (hj : u = y → j = i) (g : 𝟙_ B ⟶ G.obj) :
      strandOn (g ≫ ψ) (H.act (r u) j) = strandOn g (G.act u j) ≫ ψ := by
    simp only [strandOn, MonoidalCategory.whiskerLeft_comp, Category.assoc, act_r hu hj]
  have edge {u v : D} {j : W} (h : m j u v) (h' : [u, v].Sublist G.ends) (g : 𝟙_ B ⟶ G.obj) :
      endTurn θ (σ (r u)) (A j) ≫ strandOn (g ≫ ψ) (H.act (r u) j) =
          strandOn (g ≫ ψ) (H.act (r v) j) ↔
        endTurn θ (σ u) (A j) ≫ strandOn g (G.act u j) = strandOn g (G.act v j) := by
    have hu : u ∈ G.ends ∧ v ∈ G.ends := by simpa using h'.subset
    rw [strand hu.1 fun e => hm₃ _ _ (e ▸ h), strand hu.2 fun e => hm₃ _ _ ((hm _ _ _).1.1 (e ▸ h)),
      hσr, ← Category.assoc, cancel_mono]
  have hpair {j : W} {u v : D} := pair_beside (i := i) hn hx hm hm₁ hm₂ hm₄ hm₅ (j := j) (u := u)
    (v := v)
  rw [← hG] at hpair
  have key (g : 𝟙_ B ⟶ G.obj) : g ≫ ψ ∈ states k θ σ m' H ↔ g ∈ states k θ σ m G := by
    constructor
    · exact fun hg j u v h h' => (edge h h' g).1 (hg _ _ _ (hpair.1 h h').1 (hpair.1 h h').2)
    · intro hg j u v h h'
      obtain ⟨rfl, rfl, rfl⟩ | ⟨u, v, h₁, h₂, rfl, rfl⟩ := hpair.2 h h'
      · rw [hx₃, hy₃]
        exact besideMap_second hA (hσ' ▸ hy) g
      · exact (edge h₁ h₂ g).2 (hg _ _ _ h₁ h₂)
  have hf {f : 𝟙_ B ⟶ H.obj} (hf : f ∈ states k θ σ m' H) : (f ≫ π) ≫ ψ = f := by
    have h := hf i x y ((hm₄ _ _).1.2 ⟨rfl, rfl⟩) (by
      change [x, y].Sublist (l ++ ends ++ y :: l')
      simp [pair_sublist_append, hxe])
    rw [hx₃, hy₃] at h
    exact comp_counit_besideMap hA h
  let φ : (𝟙_ B ⟶ G.obj) →ₗ[k] (𝟙_ B ⟶ H.obj) := Linear.rightComp k _ ψ
  have h : states k θ σ m' H = (states k θ σ m G).map φ := Submodule.ext fun f =>
    ⟨fun h => ⟨f ≫ π, (key _).1 ((hf h).symm ▸ h), hf h⟩, fun ⟨g, hg, h⟩ => h ▸ (key g).2 hg⟩
  exact ⟨(LinearEquiv.ofEq _ _ h).trans
    (Submodule.equivMapOfInjective φ (fun _ _ => (cancel_mono ψ).1) _).symm⟩

end Hub

end FurtherNotions.RTDefect

end
