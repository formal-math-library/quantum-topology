/-
The hubs of the punctures of a drawn sphere.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Duals
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Rotation
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureUnique

/-!
# The hubs of punctures

A puncture of a decorated sphere is a hub: its object with the walls around it.  A line or a wall
and the orientation of the puncture determine it, wherever the tangent vector points.  Negative
punctures have the dual hubs.

## Main definitions

* `FurtherNotions.RTDefect.Hub.dual`: the dual of a hub.
* `FurtherNotions.RTDefect.actionHub`: the hub of an object on which walls act.
* `FurtherNotions.RTDefect.strandHub`: the hub of a puncture.

## Main results

* `FurtherNotions.RTDefect.isTurned_strandHub`: independence of the tangent vector.
* `FurtherNotions.RTDefect.isTurned_dual_wall`: independence of the orientation of a point of a wall.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.RTDefect
  FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

section Dual

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {D : Type*} {W : Type w} {A : W → B}

/-- The dual of a hub whose ends have the signs `σ` after dualising: the dual object with the same
ends in the reverse order. -/
def Hub.dual [LeftRigidCategory B] (θ : 𝟭 B ≅ 𝟭 B) (σ : D → ℤˣ) (F : Hub D A) : Hub D A where
  obj := (ᘁF.obj : B)
  ends := F.ends.reverse
  act x i := dualAct θ (-σ x) (F.act x i)

/-- Duals of turned hubs. -/
theorem Hub.IsTurned.dual [LeftRigidCategory B] [RightRigidCategory B] {θ : 𝟭 B ≅ 𝟭 B}
    (hθ : IsRibbon θ) (σ : D → ℤˣ) {F G : Hub D A} (h : F.IsTurned θ G) :
    (F.dual θ σ).IsTurned θ (G.dual θ σ) := by
  obtain ⟨l, l', h₁, h₂, e, he, he'⟩ := h
  obtain ⟨f, hf⟩ := exists_conjAct_dualAct (θ := θ) (Y := (ᘁF.obj : B)) (Y' := (ᘁG.obj : B)) e
  have hθ' (s : ℤˣ) {Z : B} (a : Z ⊗ F.obj ⟶ F.obj) :
      dualAct θ s (conjAct (turnIso θ F.obj) a) =
        conjAct (turnIso θ (ᘁF.obj : B)).symm (dualAct θ s a) := by
    rw [← conjAct_dualAct_turn hθ a, conjAct_symm]
  let e' := (turnIso θ (ᘁF.obj : B)).symm ≪≫ f
  have h (x : D) (hx : x ∈ l) (i : W) :
      dualAct θ (-σ x) (G.act x i) = conjAct e' (dualAct θ (-σ x) (F.act x i)) := by
    rw [he' x hx, hf, hθ', conjAct_trans]
  have h' (x : D) (hx : x ∈ l') (i : W) : dualAct θ (-σ x) (G.act x i) =
      conjAct e' (conjAct (turnIso θ (ᘁF.obj : B)) (dualAct θ (-σ x) (F.act x i))) := by
    rw [he x hx, hf, conjAct_trans, conjAct_symm]
  exact ⟨l'.reverse, l.reverse, (congrArg _ h₁).trans List.reverse_append,
    (congrArg _ h₂).trans List.reverse_append, e', fun x hx => h x (List.mem_reverse.1 hx),
    fun x hx => h' x (List.mem_reverse.1 hx)⟩

open ComonObj in
/-- The algebra of a wall at a point of it is dual to itself, with the walls in the reverse
order. -/
theorem exists_dualAct_regularAct [LeftRigidCategory B] [RightRigidCategory B] {θ : 𝟭 B ≅ 𝟭 B}
    (hθ : IsRibbon θ) {A : B} [FrobeniusObj A]
    (hA : θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]) (s : ℤˣ) :
    ∃ g : A ≅ (ᘁA : B),
      dualAct θ s (regularAct θ false s ⟨A⟩) = conjAct g (regularAct θ true (-s) ⟨A⟩) ∧
      dualAct θ (-s) (regularAct θ true (-s) ⟨A⟩) = conjAct g (regularAct θ false s ⟨A⟩) := by
  let m : A ⊗ A ⟶ A := μ[A]
  let m' : A ⊗ A ⟶ A := (β_ A A).hom ≫ μ[A]
  have h₁ : regularAct θ false (-1) ⟨A⟩ = m' := by simp [regularAct, strandCrossing, m']
  have h₂ : regularAct θ true (-1) ⟨A⟩ = conjAct (turnIso θ A).symm m' :=
    (regularAct_true hθ.1 ⟨A⟩).trans (congrArg (conjAct _) h₁)
  let _ := selfPairing A
  obtain ⟨f, hf⟩ := exists_conjAct_dualAct (θ := θ) (Y := (ᘁA : B)) (Y' := A) (Iso.refl A)
  have hf' (s : ℤˣ) (a : A ⊗ A ⟶ A) : dualAct (Y := (ᘁA : B)) θ s a =
      conjAct f.symm (dualAct (Y := A) θ s a) := by
    rw [← conjAct_refl a, hf, conjAct_symm, conjAct_refl]
  have hm : dualAct (Y := (ᘁA : B)) θ 1 m = conjAct f.symm m' :=
    (hf' _ _).trans (congrArg (conjAct _) (dualAct_mul hA))
  have hm' : dualAct (Y := (ᘁA : B)) θ (-1) m' = conjAct f.symm m :=
    (hf' _ _).trans (congrArg (conjAct _) dualAct_regularAct)
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨turnIso θ A ≪≫ f.symm, ?_, ?_⟩
    · rw [h₂, conjAct_trans, ← conjAct_trans (turnIso θ A).symm, Iso.symm_self_id, conjAct_refl]
      exact hm
    · rw [h₂, ← conjAct_dualAct_turn hθ, ← conjAct_trans, Iso.symm_self_id, conjAct_refl, hm',
        conjAct_turnIso, ← conjAct_trans]
      rfl
  · refine ⟨f.symm, ?_, ?_⟩
    · rw [h₁, hm']
      rfl
    · rw [h₁]
      exact hm

end Dual

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}

section Actions

/-- The members of the second list are found by those of the first. -/
theorem eq_of_mem_zip {α β : Type*} {l : List α} {m : List β} (hl : l.Nodup) {a : α} {b b' : β}
    (h : (a, b) ∈ l.zip m) (h' : (a, b') ∈ l.zip m) : b = b' := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h'
  obtain ⟨hi, hb⟩ := List.getElem?_zip_eq_some.1 hi
  obtain ⟨hj, hb'⟩ := List.getElem?_zip_eq_some.1 hj
  obtain rfl : i = j :=
    (List.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1 hl).1 (hi.trans hj.symm)
  exact Option.some.inj (hb.symm.trans hb')

open Classical in
/-- The hub at a vertex `p` with the neighbours `star` of an object on which walls act, in this
order on the edges to `ends`. -/
def actionHub {M : (regionProduct E I).carrier} (A : List (WallAction P E M)) (p : ℕ)
    (ends star : List ℕ) : Hub (ℕ × ℕ) fun w : WallAmong P I => (w.mon E).X where
  obj := M
  ends := star.map fun u => (p, u)
  act x w := if h : ∃ s a, (x.2, (⟨w, s, a⟩ : WallAction P E M)) ∈ ends.zip A then
    h.choose_spec.choose else 0

variable {M N : (regionProduct E I).carrier} {A : List (WallAction P E M)}
  {B : List (WallAction P E N)} {p q u : ℕ} {ends ends' star star' : List ℕ} {w : WallAmong P I}

/-- The wall on an edge acts. -/
theorem actionHub_act (hn : ends.Nodup) {s : ℤˣ} {a : (w.mon E).X ⊗ M ⟶ M}
    (h : (u, (⟨w, s, a⟩ : WallAction P E M)) ∈ ends.zip A) :
    (actionHub A p ends star).act (q, u) w = a := by
  have h' : ∃ s a, (u, (⟨w, s, a⟩ : WallAction P E M)) ∈ ends.zip A := ⟨s, a, h⟩
  exact (dif_pos h').trans (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj
    (eq_of_mem_zip hn h'.choose_spec.choose_spec h)).2))

/-- Other walls do not act. -/
theorem actionHub_act_zero (h : ∀ s a, (u, (⟨w, s, a⟩ : WallAction P E M)) ∉ ends.zip A) :
    (actionHub A p ends star).act (q, u) w = 0 :=
  dif_neg fun ⟨s, a, h'⟩ => h s a h'

/-- Comparison of the walls on one edge at two hubs. -/
theorem actionHub_act_eq (hn : ends.Nodup) (hn' : ends'.Nodup)
    (f : WallAction P E M → WallAction P E N)
    (F : ∀ w : WallAmong P I, ((w.mon E).X ⊗ M ⟶ M) → ((w.mon E).X ⊗ N ⟶ N)) (hF : ∀ w, F w 0 = 0)
    (h : (u ∉ ends ∧ u ∉ ends') ∨ ∃ a, (u, a) ∈ ends.zip A ∧ (u, f a) ∈ ends'.zip B ∧
      ∃ s, f a = ⟨a.1, s, F a.1 a.2.2⟩) (w : WallAmong P I) :
    (actionHub B q ends' star').act (p, u) w = F w ((actionHub A p ends star).act (p, u) w) := by
  by_cases hw : ∃ s a, (u, (⟨w, s, a⟩ : WallAction P E M)) ∈ ends.zip A
  · obtain ⟨s, a, ha⟩ := hw
    obtain h | ⟨b, hb, hb', t, ht⟩ := h
    · exact absurd (List.of_mem_zip ha).1 h.1
    · obtain rfl := eq_of_mem_zip hn hb ha
      exact (actionHub_act hn' (ht ▸ hb')).trans (congrArg (F w) (actionHub_act hn ha)).symm
  · refine (actionHub_act_zero fun s a ha => ?_).trans ((hF w).symm.trans
      (congrArg (F w) (actionHub_act_zero fun s a h => hw ⟨s, a, h⟩)).symm)
    obtain h | ⟨b, hb, hb', t, ht⟩ := h
    · exact absurd (List.of_mem_zip ha).1 h.2
    · obtain ⟨rfl, -⟩ := Sigma.mk.inj (ht.symm.trans (eq_of_mem_zip hn' hb' ha))
      exact hw ⟨_, _, hb⟩

/-- Two lists side by side. -/
theorem exists_mem_zip_map {α β δ : Type*} {L : List α} {A : List β} (f : β → δ)
    (h : L.length = A.length) {u : α} (hu : u ∈ L) :
    ∃ a, (u, a) ∈ L.zip A ∧ (u, f a) ∈ L.zip (A.map f) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  exact ⟨A[i], List.mem_iff_getElem.2 ⟨i, by simp [hi, ← h], by simp⟩,
    List.mem_iff_getElem.2 ⟨i, by simp [hi, ← h], by simp⟩⟩

/-- Hubs are turned if the lists of their walls are. -/
theorem isTurned_actionHub {l₁ l₂ L₁ L₂ : List ℕ} {A₁ A₂ : List (WallAction P E M)}
    (h₁ : L₁.Sublist l₁) (h₂ : L₂.Sublist l₂) (hn : (l₁ ++ l₂).Nodup) (hA₁ : L₁.length = A₁.length)
    (hA₂ : L₂.length = A₂.length) (e : M ≅ N) :
    (actionHub (A₁ ++ A₂) p (L₁ ++ L₂) (l₁ ++ l₂)).IsTurned (regionProduct E I).twist
      (actionHub (A₂.map (mapAction e) ++
        A₁.map (mapAction (turnIso (regionProduct E I).twist M ≪≫ e))) p (L₂ ++ L₁)
          (l₂ ++ l₁)) := by
  have hn' := List.nodup_append_comm.1 hn
  have hd := List.disjoint_of_nodup_append hn
  have h₀ (e : M ≅ N) (w : WallAmong P I) : conjAct e (0 : (w.mon E).X ⊗ M ⟶ M) = 0 := by
    simp [conjAct]
  refine ⟨l₁.map fun u => (p, u), l₂.map fun u => (p, u), List.map_append, List.map_append, e,
    fun x hx w => ?_, fun x hx w => ?_⟩ <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  · refine actionHub_act_eq (hn.sublist (h₁.append h₂)) (hn'.sublist (h₂.append h₁)) (mapAction e)
      (fun _ => conjAct e) (h₀ e) ?_ w
    rw [List.zip_append hA₁, List.zip_append (by simp [hA₂])]
    by_cases hu' : u ∈ L₂
    · obtain ⟨a, ha, ha'⟩ := exists_mem_zip_map (mapAction e) hA₂ hu'
      exact .inr ⟨a, List.mem_append_right _ ha, List.mem_append_left _ ha', _, rfl⟩
    · exact .inl (by simpa [hu'] using fun h => hd (h₁.subset h) hu)
  · refine (actionHub_act_eq (hn.sublist (h₁.append h₂)) (hn'.sublist (h₂.append h₁))
      (mapAction (turnIso (regionProduct E I).twist M ≪≫ e)) (fun _ => conjAct _) (h₀ _) ?_
        w).trans (conjAct_trans _ _ _)
    rw [List.zip_append hA₁, List.zip_append (by simp [hA₂])]
    by_cases hu' : u ∈ L₁
    · obtain ⟨a, ha, ha'⟩ := exists_mem_zip_map (mapAction (turnIso _ _ ≪≫ e)) hA₁ hu'
      exact .inr ⟨a, List.mem_append_left _ ha, List.mem_append_right _ ha', _, rfl⟩
    · exact .inl (by simpa [hu'] using fun h => hd hu (h₂.subset h))

/-- Hubs of isomorphic objects. -/
theorem isTurned_map (hs : ends.Sublist star) (hn : star.Nodup) (hA : ends.length = A.length)
    (e : M ≅ N) : (actionHub A p ends star).IsTurned (regionProduct E I).twist
      (actionHub (A.map (mapAction e)) p ends star) := by
  simpa using isTurned_actionHub (L₁ := []) (l₁ := []) (A₁ := []) (p := p) .slnil hs
    (by simpa using hn) rfl hA e

section Dual

variable [LeftRigidCategory (regionProduct E I).carrier]

/-- A wall that acts on the dual object. -/
def dualAction (x : WallAction P E M) : WallAction P E (ᘁM : (regionProduct E I).carrier) :=
  ⟨x.1, -x.2.1, dualAct (regionProduct E I).twist x.2.1 x.2.2⟩

/-- The dual of the hub of an object on which walls act. -/
theorem isTurned_dual_actionHub {σ : ℕ × ℕ → ℤˣ} (hn : ends.Nodup) (hA : ends.length = A.length)
    (hσ : ∀ u a, (u, a) ∈ ends.zip A → σ (p, u) = -a.2.1) :
    ((actionHub A p ends star).dual (regionProduct E I).twist σ).IsTurned (regionProduct E I).twist
      (actionHub (A.map dualAction).reverse p ends.reverse star.reverse) := by
  refine ⟨[], (star.map fun u => (p, u)).reverse, rfl, ?_, Iso.refl _, fun x hx w => ?_,
    fun x hx => absurd hx List.not_mem_nil⟩
  · exact List.map_reverse.trans (List.append_nil _).symm
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
    refine (actionHub_act_eq hn (List.nodup_reverse.2 hn) dualAction
      (fun w => dualAct (regionProduct E I).twist (-σ (p, u))) (fun w => ?_) ?_ w).trans
        (conjAct_refl _).symm
    · exact dualAct_zero
    · by_cases hu' : u ∈ ends
      · obtain ⟨a, ha, ha'⟩ := exists_mem_zip_map dualAction hA hu'
        refine .inr ⟨a, ha, ?_, -a.2.1, ?_⟩
        · exact (congrArg (_ ∈ ·) (List.reverse_zipWith (f := Prod.mk) (by simp [hA]))).mp
            (List.mem_reverse.2 ha')
        · rw [hσ u a ha, neg_neg]
          rfl
      · exact .inl ⟨hu', fun h => hu' (List.mem_reverse.1 h)⟩

end Dual

end Actions

section Strands

/-- The hub of a puncture `p` with the strand `X`, whose neighbours are `star`.  The walls of `X`
are on the edges to `ends`. -/
abbrev strandHub (X : StrandLabel P E I) (p : ℕ) (ends star : List ℕ) :
    Hub (ℕ × ℕ) fun w : WallAmong P I => (w.mon E).X :=
  actionHub X.actions p ends star

variable {X X' : StrandLabel P E I} {p : ℕ} {ends ends' star star' : List ℕ}

/-- The walls of a strand act. -/
theorem walls_eq_map (X : StrandLabel P E I) : X.walls = X.actions.map fun a => (a.1.1, a.2.1) := by
  match X with
  | .inl x =>
    simp only [StrandLabel.actions, StrandLabel.walls, List.map_ofFn]
    rfl
  | .inr w => rfl

/-- Two strands with the same walls from different places on. -/
theorem isTurned_of_walls {q : ℕ → Bool} {R : ℕ → WallLabel P × ℤˣ → Prop}
    (hR : Relator.RightUnique R) (hn : star.Nodup) (hr : star.IsRotated star')
    (h : List.Forall₂ R (star.filter q) X.walls) (h' : List.Forall₂ R (star'.filter q) X'.walls)
    (hX : ∀ j ≤ X.walls.length, X'.walls = X.walls.drop j ++ X.walls.take j →
      ∃ e : X.obj ≅ X'.obj, X'.actions = (X.actions.drop j).map (mapAction e) ++
        (X.actions.take j).map (mapAction (turnIso (regionProduct E I).twist X.obj ≪≫ e))) :
    (strandHub X p (star.filter q) star).IsTurned (regionProduct E I).twist
      (strandHub X' p (star'.filter q) star') := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ : ∃ l₁ l₂, star = l₁ ++ l₂ ∧ star' = l₂ ++ l₁ := by
    obtain ⟨n, rfl⟩ := hr
    exact ⟨_, _, (List.take_append_drop _ _).symm, List.rotate_eq_drop_append_take_mod⟩
  rw [List.filter_append] at h h' ⊢
  rw [List.filter_append]
  have hl := h.length_eq
  rw [List.length_append] at hl
  have h₁ := List.forall₂_take (l₁.filter q).length h
  have h₂ := List.forall₂_drop (l₁.filter q).length h
  rw [List.take_left] at h₁
  rw [List.drop_left] at h₂
  obtain ⟨e, he⟩ := hX (l₁.filter q).length (by omega)
    (List.right_unique_forall₂' hR h' (List.rel_append h₂ h₁))
  have hA : X.walls.length = X.actions.length := by rw [walls_eq_map, List.length_map]
  have key := isTurned_actionHub (p := p) (A₁ := X.actions.take (l₁.filter q).length)
    (A₂ := X.actions.drop (l₁.filter q).length) (l₁.filter_sublist (p := q))
    (l₂.filter_sublist (p := q)) hn (by simp; omega) (by simp; omega) e
  rw [List.take_append_drop, ← he] at key
  exact key

section Point

variable {S : StratifiedComplex (HigherLabel P E) 1} {ε : ℤˣ}

variable (S p ε) in
/-- `w` is the wall on the edge to `u`, with its sign at a puncture with the orientation `ε`. -/
def IsWallOn (u : ℕ) (w : WallLabel P × ℤˣ) : Prop :=
  S.label {p, u} = some ⟨2, w.1⟩ ∧ (IsInward S p u ↔ w.2 = ε)

/-- There is at most one. -/
theorem rightUnique_isWallOn : Relator.RightUnique (IsWallOn p S ε) := by
  intro u w w' h h'
  have h₁ := eq_of_heq (Sigma.mk.inj (Option.some.inj (h.1.symm.trans h'.1))).2
  have h₂ := h.2.symm.trans h'.2
  refine Prod.ext h₁ ?_
  rcases Int.units_eq_one_or w.2 with h | h <;> rcases Int.units_eq_one_or w'.2 with h' | h' <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp_all

open Classical in
/-- The neighbours of `p` in `star` on the edges in walls. -/
abbrev onWalls {L : Fin 4 → Type*} (S : StratifiedComplex L 1) (p : ℕ) (star : List ℕ) : List ℕ :=
  star.filter fun u => IsWallEdge S p u

theorem mem_onWalls {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {u : ℕ} :
    u ∈ onWalls S p star ↔ u ∈ star ∧ IsWallEdge S p u := by
  simp

/-- `X` is the strand at the point `p` with the orientation `ε`: the line or the wall of `p`, with
its walls in the order of the neighbours `star`. -/
structure IsStrandAt (S : StratifiedComplex (HigherLabel P E) 1) (p : ℕ) (X : StrandLabel P E I)
    (ε : ℤˣ) (star : List ℕ) : Prop where
  /-- The point lies on the line or in the wall. -/
  label_point : match X with
    | .inl x => S.label {p} = some ⟨1, x.1⟩ ∧ S.orient {p} = ε
    | .inr w => S.label {p} = some ⟨2, w.1.1⟩
  /-- From the first neighbour on, the walls are met in their order. -/
  label_ends : List.Forall₂ (IsWallOn p S ε) (onWalls S p star) X.walls

/-- The order around a puncture determines that of its walls. -/
theorem onWalls_eq_ends {τ : Set (ℕ × ℤˣ)} {v : ℕ} (h : IsPuncture S τ p X v ε ends)
    (hs : ends.Sublist star) (hn : star.Nodup) : onWalls S p star = ends := by
  have h₁ : (onWalls S p ends).Sublist (onWalls S p star) := hs.filter _
  rw [onWalls, List.filter_eq_self.2 fun u hu => by simpa using (mem_ends_iff h u).1 hu] at h₁
  exact (h₁.eq_of_length_le (List.subperm_of_subset (hn.filter _) fun u hu =>
    (mem_ends_iff h u).2 (mem_onWalls.1 hu).2).length_le).symm

/-- A puncture is the end of its strand. -/
theorem isStrandAt_of_isPuncture {τ : Set (ℕ × ℤˣ)} {v : ℕ} (h : IsPuncture S τ p X v ε ends)
    (hs : ends.Sublist star) (hn : star.Nodup) : IsStrandAt S p X ε star := by
  refine ⟨?_, onWalls_eq_ends h hs hn ▸ h.label_ends⟩
  have hp := h.label_point
  match X with
  | .inl x => exact hp
  | .inr w => exact hp.1

/-- The hub of a point does not depend on the first neighbour. -/
theorem isTurned_strandHub (h : IsStrandAt S p X ε star) (h' : IsStrandAt S p X' ε star')
    (hn : star.Nodup) (hr : star.IsRotated star') :
    (strandHub X p (onWalls S p star) star).IsTurned (regionProduct E I).twist
      (strandHub X' p (onWalls S p star') star') := by
  refine isTurned_of_walls rightUnique_isWallOn hn hr h.label_ends h'.label_ends fun j hj hw => ?_
  have hp := h.label_point
  have hp' := h'.label_point
  rcases X with x | ⟨w, s⟩ <;> rcases X' with x' | ⟨w', s'⟩
  · obtain rfl : x = x' := Subtype.ext
      (eq_of_heq (Sigma.mk.inj (Option.some.inj (hp.1.symm.trans hp'.1))).2)
    exact exists_actions_line x (hj.trans_eq List.length_ofFn) hw
  · simpa using congrArg (Option.map Sigma.fst) (hp.1.symm.trans hp')
  · simpa using congrArg (Option.map Sigma.fst) (hp.symm.trans hp'.1)
  · obtain rfl : w = w' := Subtype.ext
      (eq_of_heq (Sigma.mk.inj (Option.some.inj (hp.symm.trans hp'))).2)
    exact exists_actions_wall w hj hw

/-- The hub of a point of a wall does not depend on its orientation. -/
theorem isTurned_dual_wall [LeftRigidCategory (regionProduct E I).carrier]
    (hθ : IsRibbon (regionProduct E I).twist) {w w' : WallAmong P I × ℤˣ}
    (h : IsStrandAt S p (.inr w) (-1) star) (h' : IsStrandAt S p (.inr w') 1 star')
    (hn : star.Nodup) (hr : star.reverse.IsRotated star') :
    ((strandHub (.inr w) p (onWalls S p star) star).dual (regionProduct E I).twist
      fun x => S.orient {x.1, x.2} * shuffleSign {x.2} {x.1}).IsTurned (regionProduct E I).twist
        (strandHub (.inr w') p (onWalls S p star') star') := by
  obtain ⟨w, s⟩ := w
  obtain ⟨w', s'⟩ := w'
  obtain rfl : w = w' := Subtype.ext
    (eq_of_heq (Sigma.mk.inj (Option.some.inj (h.label_point.symm.trans h'.label_point))).2)
  let X : StrandLabel P E I := .inr (w, s)
  have hl : (onWalls S p star).length = X.actions.length := h.label_ends.length_eq
  have hs : (onWalls S p star).Sublist star := List.filter_sublist
  have hd : ∃ g : X.obj ≅ (ᘁX.obj : (regionProduct E I).carrier),
      (X.actions.map dualAction).reverse = X.actions.map (mapAction g) := by
    let _ := regionPivotal E I
    let A := w.algebra E hθ
    have hA := (isDeltaSeparableSymmetric_iff_pairing (regionProduct E I).isTwist A.obj).1
      A.isDeltaSeparableSymmetric
    obtain ⟨g, hg, hg'⟩ := exists_dualAct_regularAct hθ hA.2 s
    exact ⟨g, congrArg₂ (fun a b => [a, b])
      (congrArg (fun f => (⟨w, -s, f⟩ : WallAction P E (ᘁX.obj : (regionProduct E I).carrier))) hg)
      (congrArg₂ (fun t f => (⟨w, t, f⟩ : WallAction P E (ᘁX.obj : (regionProduct E I).carrier)))
        (neg_neg s) hg')⟩
  obtain ⟨g, hg⟩ := hd
  have hσ (u) (a) (ha : (u, a) ∈ (onWalls S p star).zip X.actions) :
      S.orient {p, u} * shuffleSign {u} {p} = -a.2.1 := by
    have h₃ : (u, ((a.1.1, a.2.1) : WallLabel P × ℤˣ)) ∈ (onWalls S p star).zip X.walls := by
      rw [walls_eq_map, List.zip_map_right]
      exact List.mem_map_of_mem (f := Prod.map id fun a : WallAction P E X.obj => (a.1.1, a.2.1)) ha
    have h₄ : IsInward S p u ↔ a.2.1 = -1 := ((List.forall₂_iff_zip.1 h.label_ends).2 h₃).2
    obtain h₅ | h₅ := Int.units_eq_one_or a.2.1
    · have h₆ := Int.units_ne_iff_eq_neg.1 fun e => absurd (h₅.symm.trans (h₄.1 e)) (by decide)
      rw [h₆, h₅, neg_mul, Int.units_mul_self]
    · rw [h₅, h₄.2 h₅, Int.units_mul_self, neg_neg]
  have hw : List.Forall₂ (IsWallOn p S 1) (onWalls S p star.reverse) X.walls := by
    have h₃ : X.walls = X.walls.reverse.map fun x => (x.1, -x.2) :=
      congrArg (fun t => [(w.1, -s), (w.1, t)]) (neg_neg s).symm
    rw [h₃, onWalls, List.filter_reverse]
    exact List.forall₂_map_right_iff.2 ((List.forall₂_reverse_iff.2 h.label_ends).imp
      fun u x hx => ⟨hx.1, hx.2.trans neg_eq_iff_eq_neg.symm⟩)
  refine (isTurned_dual_actionHub (hn.sublist hs) hl hσ).trans ?_
  rw [hg]
  refine (isTurned_map (List.reverse_sublist.2 hs) (List.nodup_reverse.2 hn)
    (by simp [hl]) g).symm.trans ?_
  rw [← List.filter_reverse]
  exact isTurned_of_walls rightUnique_isWallOn (List.nodup_reverse.2 hn) hr hw h'.label_ends
    fun j hj => exists_actions_wall w hj

end Point

end Strands

end FurtherNotions.RTDefect

end
