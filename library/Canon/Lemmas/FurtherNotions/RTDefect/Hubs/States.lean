/-
The states of hubs.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Basic
import Canon.Lemmas.TensorCat.Shadow.Transpositions
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# States of hubs

If the ends of the edges at a hub are joined in pairs, the hub covers a sphere.  A state of it is a
morphism from the unit to the object for which the algebra of a wall does the same at both ends of
an edge in this wall.  At the negative end it makes a full turn if this end comes first.

## Main definitions

* `FurtherNotions.RTDefect.Hub.states`: the space of states.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

/-- A strand that is joined to a state. -/
abbrev strandOn {Z M : B} (f : 𝟙_ B ⟶ M) (a : Z ⊗ M ⟶ M) : Z ⟶ M :=
  (ρ_ Z).inv ≫ Z ◁ f ≫ a

/-- The full turn of a strand at a negative end. -/
abbrev endTurn (θ : 𝟭 B ≅ 𝟭 B) (s : ℤˣ) (Z : B) : Z ⟶ Z :=
  if s = -1 then θ.hom.app Z else 𝟙 Z

/-- States of isomorphic objects. -/
theorem strandOn_conjAct {M M' Z : B} (e : M ≅ M') (f : 𝟙_ B ⟶ M) (a : Z ⊗ M ⟶ M) :
    strandOn (f ≫ e.hom) (conjAct e a) = strandOn f a ≫ e.hom := by
  simp [strandOn, conjAct, ← MonoidalCategory.whiskerLeft_comp_assoc]

omit [MonoidalCategory B] in
/-- The turn of a strand may be carried along morphisms. -/
theorem endTurn_comp (θ : 𝟭 B ≅ 𝟭 B) (s : ℤˣ) {Z M : B} (f : Z ⟶ M) :
    endTurn θ s Z ≫ f = f ≫ endTurn θ s M := by
  unfold endTurn
  split_ifs
  · exact (θ.hom.naturality f).symm
  · rw [Category.id_comp, Category.comp_id]

/-- After a full turn of the object the strand makes a full turn. -/
theorem strandOn_turn [BraidedCategory B] {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ) {M Z : B}
    (f : 𝟙_ B ⟶ M) (a : Z ⊗ M ⟶ M) :
    strandOn f (conjAct (turnIso θ M) a) = θ.hom.app Z ≫ strandOn f a := by
  have hf : f ≫ (turnIso θ M).hom = f :=
    (θ.hom.naturality f).trans (by rw [hθ.app_unit]; exact Category.id_comp f)
  have h := strandOn_conjAct (turnIso θ M) f a
  rw [hf] at h
  exact h.trans (θ.hom.naturality _)

/-- A pair in the order of a list. -/
theorem pair_sublist_append {D : Type*} {x y : D} {l l' : List D} : [x, y].Sublist (l ++ l') ↔
    [x, y].Sublist l ∨ x ∈ l ∧ y ∈ l' ∨ [x, y].Sublist l' := by
  rw [List.sublist_append_iff]
  constructor
  · rintro ⟨_ | ⟨a, _ | ⟨b, t⟩⟩, l₂, h, h₁, h₂⟩
    · exact .inr (.inr (h ▸ h₂))
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr (.inl ⟨List.singleton_sublist.1 h₁, List.singleton_sublist.1 h₂⟩)
    · simp only [List.cons_append, List.cons.injEq, List.nil_eq_append_iff] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .inl h₁
  · rintro (h | ⟨h, h'⟩ | h)
    · exact ⟨_, [], (List.append_nil _).symm, h, List.nil_sublist _⟩
    · exact ⟨[x], [y], rfl, List.singleton_sublist.2 h, List.singleton_sublist.2 h'⟩
    · exact ⟨[], _, rfl, List.nil_sublist _, h⟩

/-- The order of a pair does not depend on other parts of a list. -/
theorem pair_sublist_left {D : Type*} {x y : D} {a b c d : List D} (hx : x ∉ b ++ c)
    (hy : y ∉ b ++ c) : [x, y].Sublist (a ++ b ++ (c ++ d)) ↔ [x, y].Sublist (a ++ d) := by
  have h (l : List D) (hl : x ∉ l) : ¬ [x, y].Sublist l := fun h => hl (h.subset (by simp))
  rw [List.mem_append, not_or] at hx hy
  simp [pair_sublist_append, h b hx.1, h c hx.2, hx, hy]

theorem pair_sublist_right {D : Type*} {x y : D} {a b c d : List D} (hx : x ∉ a ++ d)
    (hy : y ∉ a ++ d) : [x, y].Sublist (a ++ b ++ (c ++ d)) ↔ [x, y].Sublist (b ++ c) := by
  have h (l : List D) (hl : x ∉ l) : ¬ [x, y].Sublist l := fun h => hl (h.subset (by simp))
  rw [List.mem_append, not_or] at hx hy
  simp [pair_sublist_append, h a hx.1, h d hx.2, hx, hy]

namespace Hub

variable {D : Type*} {W : Type w} {A : W → B} (k : Type*) [CommRing k] [Preadditive B] [Linear k B]
  [MonoidalPreadditive B] [MonoidalLinear k B]

/-- The states of a hub whose ends have the signs `σ`, if the pairs `m` are joined by edges in
walls: the strand of a wall does the same at both ends of an edge. -/
def states (θ : 𝟭 B ≅ 𝟭 B) (σ : D → ℤˣ) (m : W → D → D → Prop) (F : Hub D A) :
    Submodule k (𝟙_ B ⟶ F.obj) where
  carrier := {f | ∀ i x y, m i x y → [x, y].Sublist F.ends →
    endTurn θ (σ x) (A i) ≫ strandOn f (F.act x i) = strandOn f (F.act y i)}
  add_mem' {f g} hf hg i x y h h' := by
    have hf := hf i x y h h'
    have hg := hg i x y h h'
    simp only [strandOn, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add] at hf hg ⊢
    rw [hf, hg]
  zero_mem' i x y _ _ := by simp [strandOn]
  smul_mem' c f hf i x y h h' := by
    have hf := hf i x y h h'
    simp only [strandOn, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
      at hf ⊢
    rw [hf]

variable {k} {θ : 𝟭 B ≅ 𝟭 B} {σ : D → ℤˣ} {m : W → D → D → Prop} {F G F' G' : Hub D A}

theorem mem_states {f : 𝟙_ B ⟶ F.obj} : f ∈ states k θ σ m F ↔
    ∀ i x y, m i x y → [x, y].Sublist F.ends →
      endTurn θ (σ x) (A i) ≫ strandOn f (F.act x i) = strandOn f (F.act y i) :=
  Iff.rfl

/-- Isomorphic objects with the same states. -/
theorem nonempty_linearEquiv_of_iff {m' : W → D → D → Prop} (e : F.obj ≅ G.obj)
    (h : ∀ f, f ≫ e.hom ∈ states k θ σ m' G ↔ f ∈ states k θ σ m F) :
    Nonempty (states k θ σ m F ≃ₗ[k] states k θ σ m' G) := by
  let φ : (𝟙_ B ⟶ F.obj) ≃ₗ[k] (𝟙_ B ⟶ G.obj) := Linear.homCongr k (Iso.refl _) e
  refine ⟨φ.ofSubmodules _ _ (Submodule.ext fun g => ?_)⟩
  rw [Submodule.mem_map_equiv, ← h, Linear.homCongr_symm_apply]
  simp

/-- The states do not depend on the place where one starts to read the ends. -/
theorem nonempty_linearEquiv_of_isTurned [BraidedCategory B] (hθ : IsTwist θ)
    (hm : ∀ i x y, m i x y → m i y x ∧ σ y = -σ x) (h : F.IsTurned θ G) :
    Nonempty (states k θ σ m F ≃ₗ[k] states k θ σ m G) := by
  obtain ⟨l, l', hF, hG, e, he, he'⟩ := h
  refine nonempty_linearEquiv_of_iff e fun f => ?_
  have h₁ {x : D} (hx : x ∈ l') (i : W) :
      strandOn (f ≫ e.hom) (G.act x i) = strandOn f (F.act x i) ≫ e.hom := by
    rw [he x hx, strandOn_conjAct]
  have h₂ {x : D} (hx : x ∈ l) (i : W) : strandOn (f ≫ e.hom) (G.act x i) =
      θ.hom.app (A i) ≫ strandOn f (F.act x i) ≫ e.hom := by
    rw [he' x hx, strandOn_conjAct, strandOn_turn hθ, Category.assoc]
  have key₁ {x y : D} (hx : x ∈ l' ∧ y ∈ l' ∨ x ∈ l ∧ y ∈ l) (i : W) :
      endTurn θ (σ x) (A i) ≫ strandOn (f ≫ e.hom) (G.act x i) = strandOn (f ≫ e.hom) (G.act y i) ↔
        endTurn θ (σ x) (A i) ≫ strandOn f (F.act x i) = strandOn f (F.act y i) := by
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [h₁ hx, h₁ hy, ← Category.assoc, cancel_mono]
    · rw [h₂ hx, h₂ hy, ← Category.assoc, endTurn_comp]
      dsimp only [Functor.id_obj]
      rw [Category.assoc, cancel_epi, ← Category.assoc, cancel_mono]
  have key₂ {x y : D} (hx : x ∈ l') (hy : y ∈ l) (h : σ y = -σ x) (i : W) :
      endTurn θ (σ x) (A i) ≫ strandOn (f ≫ e.hom) (G.act x i) = strandOn (f ≫ e.hom) (G.act y i) ↔
        endTurn θ (σ y) (A i) ≫ strandOn f (F.act y i) = strandOn f (F.act x i) := by
    rw [h₁ hx, h₂ hy, h]
    have key (a b : A i ⟶ F.obj) : endTurn θ (σ x) (A i) ≫ a ≫ e.hom =
        θ.hom.app (A i) ≫ b ≫ e.hom ↔ endTurn θ (-σ x) (A i) ≫ b = a := by
      rw [← Category.assoc, ← Category.assoc, cancel_mono]
      rcases Int.units_eq_one_or (σ x) with hσ | hσ
      · rw [hσ, endTurn, if_neg (by decide), endTurn, if_pos rfl, Category.id_comp, eq_comm]
      · rw [hσ, endTurn, if_pos rfl, endTurn, if_neg (by decide), Category.id_comp]
        exact (cancel_epi (θ.hom.app (A i))).trans eq_comm
    exact key _ _
  simp only [mem_states, hF, hG, pair_sublist_append]
  have mem {x y : D} {l : List D} (h : [x, y].Sublist l) : x ∈ l ∧ y ∈ l := by
    simpa using h.subset
  constructor
  · rintro h i x y hxy (hl | ⟨hx, hy⟩ | hl)
    · exact (key₁ (.inr (mem hl)) i).1 (h i x y hxy (.inr (.inr hl)))
    · exact (key₂ hy hx (hm i y x (hm i x y hxy).1).2 i).1
        (h i y x (hm i x y hxy).1 (.inr (.inl ⟨hy, hx⟩)))
    · exact (key₁ (.inl (mem hl)) i).1 (h i x y hxy (.inl hl))
  · rintro h i x y hxy (hl | ⟨hx, hy⟩ | hl)
    · exact (key₁ (.inl (mem hl)) i).2 (h i x y hxy (.inr (.inr hl)))
    · exact (key₂ hx hy (hm i x y hxy).2 i).2 (h i y x (hm i x y hxy).1 (.inr (.inl ⟨hy, hx⟩)))
    · exact (key₁ (.inr (mem hl)) i).2 (h i x y hxy (.inl hl))

/-- Two hubs with two common edges.  If each of the other edges is on one side of these two, it does
not matter at which of them the hubs are joined. -/
theorem nonempty_linearEquiv_join [BraidedCategory B] [RightRigidCategory B] (hθ : IsRibbon θ)
    {p q r u : List D} (h : F.IsTurnedBy θ q p F') (h' : G.IsTurnedBy θ r u G')
    (hn : (F.ends ++ G.ends).Nodup)
    (hm : ∀ i x y, m i x y → y ∈ F.ends ++ G.ends → (x ∈ q ++ u → y ∈ q ++ u) ∧
      (x ∈ p ++ r → y ∈ p ++ r)) :
    Nonempty (states k θ σ m (F.join G) ≃ₗ[k] states k θ σ m (F'.join G')) := by
  obtain ⟨hF, hF', e, he₁, he₂⟩ := h
  obtain ⟨hG, hG', e', he₃, he₄⟩ := h'
  let φ : F.obj ⊗ G.obj ≅ F'.obj ⊗ G'.obj :=
    whiskerRightIso (turnIso θ F.obj ≪≫ e) G.obj ≪≫ whiskerLeftIso F'.obj e'
  let ψ : F.obj ⊗ G.obj ≅ F'.obj ⊗ G'.obj :=
    whiskerLeftIso F.obj (turnIso θ G.obj ≪≫ e') ≪≫ whiskerRightIso e G'.obj
  have hφψ (f : 𝟙_ B ⟶ F.obj ⊗ G.obj) : f ≫ φ.hom = f ≫ ψ.hom := by
    have h := TensorCat.Shadow.comp_twist_slide hθ f
    change f ≫ (θ.hom.app F.obj ≫ e.hom) ▷ G.obj ≫ F'.obj ◁ e'.hom =
      f ≫ F.obj ◁ (θ.hom.app G.obj ≫ e'.hom) ≫ e.hom ▷ G'.obj
    rw [comp_whiskerRight, Category.assoc, reassoc_of% h, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, whisker_exchange]
    rfl
  refine nonempty_linearEquiv_of_iff (F := F.join G) (G := F'.join G') φ fun f => ?_
  have hd := List.disjoint_of_nodup_append hn
  have hl {x : D} (hx : x ∈ F.ends) (i : W) :
      (F.join G).act x i = actFirst G.obj (F.act x i) ∧
        (F'.join G').act x i = actFirst G'.obj (F'.act x i) :=
    ⟨if_pos hx, if_pos (by rw [hF'] ; rw [hF] at hx; simpa [or_comm] using hx)⟩
  have hr {x : D} (hx : x ∈ G.ends) (i : W) :
      (F.join G).act x i = passOne false F.obj (G.act x i) ∧
        (F'.join G').act x i = passOne false F'.obj (G'.act x i) :=
    ⟨if_neg fun h => hd h hx, if_neg fun h => hd (by
      rw [hF]; rw [hF'] at h; simpa [or_comm] using h) hx⟩
  have h₁ {x : D} (hx : x ∈ q ++ u) (i : W) : strandOn (f ≫ φ.hom) ((F'.join G').act x i) =
      strandOn f ((F.join G).act x i) ≫ φ.hom := by
    refine .trans (congrArg (strandOn _) ?_) (strandOn_conjAct φ f _)
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨ha, hb⟩ := hl (hF ▸ List.mem_append_left _ hx) i
      rw [ha, hb, conjAct_trans, conjAct_actFirst, conjAct_actFirst_right, conjAct_trans,
        he₂ x hx i]
    · obtain ⟨ha, hb⟩ := hr (hG ▸ List.mem_append_right _ hx) i
      rw [ha, hb, conjAct_trans, conjAct_passOne_left, conjAct_passOne, he₃ x hx i]
  have h₂ {x : D} (hx : x ∈ p ++ r) (i : W) : strandOn (f ≫ φ.hom) ((F'.join G').act x i) =
      strandOn f ((F.join G).act x i) ≫ ψ.hom := by
    refine (congrArg (fun f => strandOn f ((F'.join G').act x i)) (hφψ f)).trans
      (.trans (congrArg (strandOn _) ?_) (strandOn_conjAct ψ f _))
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨ha, hb⟩ := hl (hF ▸ List.mem_append_right _ hx) i
      rw [ha, hb, conjAct_trans, conjAct_actFirst_right, conjAct_actFirst, he₁ x hx i]
    · obtain ⟨ha, hb⟩ := hr (hG ▸ List.mem_append_left _ hx) i
      rw [ha, hb, conjAct_trans, conjAct_passOne, conjAct_passOne_left, conjAct_trans, he₄ x hx i]
  have hj : (F.join G).ends = q ++ p ++ (r ++ u) := congrArg₂ (· ++ ·) hF hG
  have hj' : (F'.join G').ends = p ++ q ++ (u ++ r) := congrArg₂ (· ++ ·) hF' hG'
  have hd' : (q ++ u).Disjoint (p ++ r) := by
    refine List.disjoint_of_nodup_append ((List.Perm.nodup_iff ?_).1 hn)
    rw [hF, hG, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  have key {x y : D} (i : W) (hxy : x ∈ q ++ u ∧ y ∈ q ++ u ∨ x ∈ p ++ r ∧ y ∈ p ++ r) :
      ([x, y].Sublist (F'.join G').ends ↔ [x, y].Sublist (F.join G).ends) ∧
        (endTurn θ (σ x) (A i) ≫ strandOn (f ≫ φ.hom) ((F'.join G').act x i) =
          strandOn (f ≫ φ.hom) ((F'.join G').act y i) ↔
        endTurn θ (σ x) (A i) ≫ strandOn f ((F.join G).act x i) =
          strandOn f ((F.join G).act y i)) := by
    rw [hj, hj']
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [h₁ hx, h₁ hy]
      exact ⟨(pair_sublist_right (hd' hx) (hd' hy)).trans
        (pair_sublist_left (hd' hx) (hd' hy)).symm,
        (iff_of_eq (congrArg (· = _) (Category.assoc _ _ _).symm)).trans (cancel_mono φ.hom)⟩
    · rw [h₂ hx, h₂ hy]
      exact ⟨(pair_sublist_left (hd'.symm hx) (hd'.symm hy)).trans
        (pair_sublist_right (hd'.symm hx) (hd'.symm hy)).symm,
        (iff_of_eq (congrArg (· = _) (Category.assoc _ _ _).symm)).trans (cancel_mono ψ.hom)⟩
  have key' {x y : D} {i : W} (h : m i x y) (hl : ∀ z ∈ [x, y], z ∈ F.ends ++ G.ends) :
      x ∈ q ++ u ∧ y ∈ q ++ u ∨ x ∈ p ++ r ∧ y ∈ p ++ r := by
    have hm := hm i x y h (hl y (by simp))
    have hx : x ∈ q ++ u ∨ x ∈ p ++ r := by
      have := hl x (by simp)
      rw [hF, hG] at this
      simp only [List.mem_append] at this ⊢
      tauto
    exact hx.imp (fun hx => ⟨hx, hm.1 hx⟩) fun hx => ⟨hx, hm.2 hx⟩
  have hp : (F'.join G').ends.Perm (F.ends ++ G.ends) := by
    rw [hj', hF, hG, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  exact ⟨fun H i x y h hl => ((key i (key' h hl.subset)).2).1
      (H i x y h ((key i (key' h hl.subset)).1.2 hl)),
    fun H i x y h hl =>
      have hk := key' h fun z hz => hp.mem_iff.1 (hl.subset hz)
      ((key i hk).2).2 (H i x y h ((key i hk).1.1 hl))⟩

end Hub

end FurtherNotions.RTDefect

end
