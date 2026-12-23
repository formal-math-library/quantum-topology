/-
The labels of points whose spheres are drawn with few marks.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.BimoduleEnds
import Canon.Lemmas.FurtherTheory.RTDefect.BulkDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.CupDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.LineDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.LineStrands
import Canon.Lemmas.FurtherTheory.RTDefect.PairingStrands
import Canon.Lemmas.FurtherNotions.RTDefect.LabelStrands

/-!
# Labels of points in regions, in walls and on lines

## Main results

* `FurtherTheory.RTDefect.exists_bulkPoint`: in a region they are the endomorphisms of the unit.
* `FurtherTheory.RTDefect.exists_wallPoint_iff`,
  `FurtherTheory.RTDefect.exists_cupPoint_iff_bimodule`: in a wall they are the endomorphisms of its
  algebra as a bimodule, for every drawing.
* `FurtherTheory.RTDefect.exists_linePoint_iff`: on a line they are the morphisms of multimodules.
  -/

open CategoryTheory MonoidalCategory TensorCat MonObj ComonObj Finset DefectTQFT.StratifiedComplex

noncomputable section

universe v

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.RTDefect FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

/-- A morphism between rows with one mark each is one between the objects of the marks. -/
def rowEquiv (k : Type*) [Semiring k] {B : Type*} [Category* B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] (X Y : B) : (X ⟶ Y) ≃ₗ[k] (X ⊗ 𝟙_ B ⟶ Y ⊗ 𝟙_ B) :=
  Linear.homCongr k (ρ_ X).symm (ρ_ Y).symm

theorem rowEquiv_apply (k : Type*) [Semiring k] {B : Type*} [Category* B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] {X Y : B} (f : X ⟶ Y) : rowEquiv k X Y f = f ▷ 𝟙_ B :=
  (Linear.homCongr_apply k _ _ f).trans (by simp)

/-- The pairing and the copairing of an algebra depend linearly on the endomorphism. -/
theorem exists_linearEquiv_pairing (k : Type*) [CommRing k] {B : Type*} [Category* B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
    {A : B} [FrobeniusObj A] :
    (∃ F : (A ⟶ A) ≃ₗ[k] (A ⊗ A ⊗ 𝟙_ B ⟶ 𝟙_ B), ∀ g, F g = pairingWith g) ∧
      ∃ F : (A ⟶ A) ≃ₗ[k] (𝟙_ B ⟶ A ⊗ A ⊗ 𝟙_ B), ∀ g, F g = copairingWith g := by
  let F (X Y : B) (u : X ⟶ A ⊗ A) (w : A ⊗ A ⟶ Y) : (A ⟶ A) →ₗ[k] (X ⟶ Y) :=
    { toFun g := u ≫ g ▷ A ≫ w
      map_add' := by simp [MonoidalPreadditive.add_whiskerRight]
      map_smul' := by simp [MonoidalLinear.smul_whiskerRight] }
  have h : ⇑(F _ _ (η ≫ Δ) (A ◁ (ρ_ A).inv)) = copairingWith := funext fun g => by simp [F]
  exact ⟨⟨.ofBijective (F _ _ (A ◁ (ρ_ A).hom) (μ ≫ ε)) bijective_pairingWith, fun _ => rfl⟩,
    .ofBijective (F _ _ (η ≫ Δ) (A ◁ (ρ_ A).inv)) (h ▸ bijective_copairingWith), congrFun h⟩

section Region

variable (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The labels of points in the region `r` are the endomorphisms of the unit. -/
theorem exists_bulkPoint (r : ι)
    (f : 𝟙_ (regionProduct E {r}).carrier ⟶ 𝟙_ (regionProduct E {r}).carrier) :
    ∃ x : (bulkDrawing P E r).Label, x.hom = f :=
  (exists_label_iff (hasArcs_bulkDrawing P E r)).2 fun _ _ i => i.elim0

end Region

section Wall

variable {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The labels of points in the wall `w` are the endomorphisms of its algebra as a bimodule. -/
theorem exists_wallPoint_iff (w : WallLabel P) (g : ((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X) :
    (∃ x : (wallDrawing E w).Label, x.hom = g ▷ 𝟙_ _) ↔
      IsBimoduleEnd ((ownWall w).mon E) g := by
  have key (behind : Bool) {b b' : Bool} (hb : b ≠ b') (s : ℤˣ) :=
    withStrand_eq_iff (regionProduct E _).twist (X := fun _ => ((ownWall w).mon E).X) g behind s s
      hb 0 0 fun _ =>
        if behind then regularAct (regionProduct E _).twist true (-1) ((ownWall w).mon E)
        else regularAct (regionProduct E _).twist false 1 ((ownWall w).mon E)
  have h₁ := regularAct_comm_iff (A := (ownWall w).mon E) (regionProduct E _).twist true g
  refine (exists_label_iff (hasArcs_wallDrawing E w)).trans ⟨?_, ?_⟩
  · intro h
    have hl (behind : Bool) : IsArc (wallSphere E w) {v | ∃ b : Bool, v ∈ [if b then 0 else 2]}
        (if behind then [2, 0] else [2, 4, 0]) := by
      refine isArc_of_table _ mem_wallMarks ?_
      revert behind
      decide +kernel
    exact ⟨(key false Bool.false_ne_true 1).1 (h false false (0 : Fin 1) 4 true (0 : Fin 1) 4 _ 1 1
        _ _ (List.mem_singleton_self _) (List.mem_singleton_self _)
          ⟨_, hl false, ⟨_, rfl⟩, ⟨_, rfl⟩⟩),
      h₁.1 ((key true Bool.false_ne_true (-1)).1 (h true false (0 : Fin 1) 0 true (0 : Fin 1) 2 _
        (-1) (-1) _ _ (List.mem_singleton_self _) (List.mem_singleton_self _)
          ⟨_, hl true, ⟨_, rfl⟩, ⟨_, rfl⟩⟩))⟩
  · rintro ⟨hl, hr⟩ behind b (i : Fin 1) u b' (i' : Fin 1) u' w' s s' a a' he he' ⟨l, hp, h₂, h₃⟩
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim i' 0
    have hb : b ≠ b' := fun e => ne_of_ends hp.1 h₂ h₃ (by rw [e])
    cases behind <;> cases List.mem_singleton.1 he <;> cases List.mem_singleton.1 he'
    · exact (key false hb 1).2 hl
    · exact (key true hb (-1)).2 (h₁.2 hr)

/-- The action of the algebra at a mark, after the turn that the strand makes. -/
abbrev cupAct (w : WallLabel P) (b row behind : Bool) (i i' : ℕ) :
    ((ownWall w).mon E).X ⊗ ((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X :=
  strandTurn (regionProduct E _).twist behind (cupEndSign b behind i) row row i i' _ ▷ _ ≫
    regularAct (regionProduct E _).twist behind (cupEndSign b behind i) ((ownWall w).mon E)

/-- A morphism between the rows is a label exactly when strands behind and in front of it give the
same at both marks. -/
theorem exists_cupPoint_iff (w : WallLabel P) (b row : Bool)
    (f : orderedTensor ((cupDrawing E w b row).obj false) ⟶
      orderedTensor ((cupDrawing E w b row).obj true)) :
    (∃ x : (cupDrawing E w b row).Label, x.hom = f) ↔
      ∀ behind r (i i' : Fin (cupMarks row r).length), i < i' →
        withStrand f behind r i (cupAct E w b r behind i i') =
          withStrand f behind r i' (cupAct E w b r behind i' i) := by
  refine (exists_label_iff (hasArcs_cupDrawing E w b row)).trans ⟨?_, ?_⟩
  · intro H behind r i i' hi
    obtain ⟨h, h', -⟩ := cupMarks_getElem hi
    refine H behind r i (if behind = row then 4 else 6) r i'
      (if behind = row then 4 else 6) (ownWall w) _ _ _ _
      (ends_cupDrawing E w b row r i behind ▸ List.mem_singleton_self _)
      (ends_cupDrawing E w b row r i' behind ▸ List.mem_singleton_self _)
      ⟨_, isArc_cupSphere E w b row behind, ?_, ?_⟩
    · exact ⟨[2], congrArg (fun v : ℕ => [v, if behind = row then 4 else 6] ++ [2]) h⟩
    · exact ⟨[0], congrArg (fun v : ℕ => [v, if behind = row then 4 else 6] ++ [0]) h'⟩
  · rintro h behind r (i : Fin (cupMarks row r).length) u r' (i' : Fin (cupMarks row r').length) u'
      w' s s' a a' he he' ⟨l, hl, h₁, h₂⟩
    rw [ends_cupDrawing] at he he'
    cases List.mem_singleton.1 he
    cases List.mem_singleton.1 he'
    obtain rfl : r = r' := (eq_of_cupMarks i).trans (eq_of_cupMarks i').symm
    rcases lt_trichotomy i i' with e | e | e
    · exact h behind r i i' e
    · exact absurd (by rw [e]) (ne_of_ends hl.1 h₁ h₂)
    · exact (h behind r i' i e).symm

attribute [local instance] regionPivotal

/-- With both marks in one row the labels of points in the wall `w` are again the endomorphisms of
its algebra as a bimodule. -/
theorem exists_cupPoint_iff_bimodule (w : WallLabel P)
    (h : IsRibbon (regionProduct E (ownRegions w)).twist) (b row : Bool)
    (g : (ownAlgebra E w h).obj ⟶ (ownAlgebra E w h).obj) :
    (∃ x : (cupDrawing E w b row).Label, x.hom = cupHom E w h b g row) ↔
      IsBimoduleEnd ((ownWall w).mon E) g := by
  have hA := sideTurn_pairing
    ((isDeltaSeparableSymmetric_iff_pairing h.1 _).1
      (ownAlgebra E w h).isDeltaSeparableSymmetric).2
    ((isDeltaSeparableSymmetric_iff h _).1 (ownAlgebra E w h).isDeltaSeparableSymmetric).2
  refine (exists_cupPoint_iff E w b row _).trans ?_
  have key (behind : Bool) : (∀ r (i i' : Fin (cupMarks row r).length), i < i' →
        withStrand (cupHom E w h b g row) behind r i (cupAct E w b r behind i i') =
          withStrand (cupHom E w h b g row) behind r i' (cupAct E w b r behind i' i)) ↔
      if cupEndSign b behind 0 = 1 then (ownAlgebra E w h).obj ◁ g ≫ μ = μ ≫ g
        else g ▷ (ownAlgebra E w h).obj ≫ μ = μ ≫ g := by
    have hs : cupEndSign b behind 1 = -cupEndSign b behind 0 := by
      revert b behind
      decide
    cases row
    · have e := passAlong_pairing_iff hA g behind (cupEndSign b behind 0)
      rw [← hs] at e
      refine Iff.trans
        ⟨fun H => H false (0 : Fin 2) (1 : Fin 2) (by decide), fun H r i i' hi => ?_⟩ e
      obtain rfl := eq_of_cupMarks i
      obtain ⟨-, -, h₁, h₂⟩ := cupMarks_getElem hi
      obtain rfl : i = (0 : Fin 2) := Fin.ext h₁
      obtain rfl : i' = (1 : Fin 2) := Fin.ext h₂
      exact H
    · have e := passAlong_copairing_iff hA g behind (cupEndSign b behind 0)
      rw [← hs] at e
      refine Iff.trans
        ⟨fun H => H true (0 : Fin 2) (1 : Fin 2) (by decide), fun H r i i' hi => ?_⟩ e
      obtain rfl := eq_of_cupMarks i
      obtain ⟨-, -, h₁, h₂⟩ := cupMarks_getElem hi
      obtain rfl : i = (0 : Fin 2) := Fin.ext h₁
      obtain rfl : i' = (1 : Fin 2) := Fin.ext h₂
      exact H
  refine (forall_congr' key).trans (Bool.forall_bool.trans ?_)
  cases b
  · rw [if_pos (by decide), if_neg (by decide)]
    exact Iff.rfl
  · rw [if_neg (by decide), if_pos (by decide)]
    exact and_comm

end Wall

section Line

variable {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

attribute [local instance] regionPivotal

variable (x : LineLabel P E) (M : Bool → LineModule x)

/-- A morphism between the multimodules is one between the rows. -/
def lineEquiv : ((M false).obj ⟶ (M true).obj) ≃ₗ[k]
    (orderedTensor ((lineDrawing x M).obj false) ⟶ orderedTensor ((lineDrawing x M).obj true)) :=
  (LinearEquiv.ofBijective ((regionInclusion E subset_rfl).mapLinearMap k)
    ⟨Functor.map_injective _, Functor.map_surjective _⟩).trans (rowEquiv k _ _)

theorem lineEquiv_apply (f : (M false).obj ⟶ (M true).obj) :
    lineEquiv x M f = (regionInclusion E subset_rfl).map f ▷ 𝟙_ _ :=
  rowEquiv_apply k _

/-- The labels of a point at which a line arrives and a line over the same walls leaves are the
morphisms between their objects that commute with the actions of all walls. -/
theorem exists_linePoint_iff (f : (M false).obj ⟶ (M true).obj) :
    (∃ y : (lineDrawing x M).Label, y.hom = lineEquiv x M f) ↔
      ∀ i, ((x.wall i).mon E).X ◁ f ≫ (withModule x (M true)).act i =
        (withModule x (M false)).act i ≫ f := by
  rw [lineEquiv_apply]
  let F := regionInclusion E (subset_refl (loopRegions x.region))
  have key {b b' : Bool} (hb : b ≠ b') (i : Fin x.size) :=
    (withStrand_eq_iff (regionProduct E _).twist (A := ((x.wall i).mon E).X)
      (X := fun b => F.obj (M b).obj) (F.map f) true (x.sign i) (x.sign i) hb 0 0
        fun b => (lineMultimodule (withModule x (M b)) subset_rfl).1.2 i).trans
      (imageAct_comp_map_iff F ((wallInclusionIso P E _ _ _).inv.app _)
        ((withModule x (M false)).act i) ((withModule x (M true)).act i) f)
  refine (exists_label_iff (hasArcs_lineDrawing x M)).trans ⟨?_, ?_⟩
  · intro h i
    exact (key Bool.false_ne_true i).1 (h true false (0 : Fin 1) (6 * i + 1) true (0 : Fin 1)
      (6 * i + 1) (x.wall i) (x.sign i) (x.sign i) _ _
      (ends_lineDrawing x M false 0 ▸ List.mem_ofFn.2 ⟨i, rfl⟩)
      (ends_lineDrawing x M true 0 ▸ List.mem_ofFn.2 ⟨i, rfl⟩)
      ⟨_, (isArc_setLabel (label_lineSuspension x M)
        (withModule x (M true))).2 (isArc_pole _ _ _ two_pos i), ⟨_, rfl⟩, ⟨_, rfl⟩⟩)
  · rintro h behind b (i : Fin 1) u b' (i' : Fin 1) u' w' s s' a a' he he' ⟨l, hl, h₁, h₂⟩
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim i' 0
    cases behind
    · exact absurd he List.not_mem_nil
    rw [ends_lineDrawing] at he he'
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 he
    obtain ⟨j', hj'⟩ := List.mem_ofFn.1 he'
    obtain rfl : 6 * (j : ℕ) + 1 = u := congrArg Prod.fst hj
    obtain rfl : 6 * (j' : ℕ) + 1 = u' := congrArg Prod.fst hj'
    obtain ⟨hb, rfl⟩ := eq_of_isArc x M hl h₁ h₂
    cases hj
    cases hj'
    exact (key hb j).2 (h j)

end Line

end FurtherTheory.RTDefect

end
