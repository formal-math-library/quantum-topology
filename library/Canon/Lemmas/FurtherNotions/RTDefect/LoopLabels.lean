/-
Labels of points with one puncture in a wall.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.BimoduleEnds
import Canon.Lemmas.FurtherNotions.RTDefect.LabelStrands
import Canon.Lemmas.FurtherNotions.RTDefect.ReturningWall

/-!
# Labels where a wall comes back to its puncture

If the sphere around a point in a wall is drawn with one puncture in the upper row, the labels are
the central elements of the algebra of the wall.  If it is in the lower row, they are the traces.

## Main results

* `FurtherNotions.RTDefect.exists_loopPoint_iff`: the labels for the upper row.
* `FurtherNotions.RTDefect.exists_loopTrace_iff`: the labels for the lower row.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.RTDefect
open FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

section Centre

variable {B : Type*} [Category* B] [MonoidalCategory B] {A : Mon B}

/-- The multiplication by a central element is an endomorphism of the algebra as a bimodule. -/
theorem isBimoduleEnd_of_central {f : 𝟙_ B ⟶ A.X}
    (h : (ρ_ A.X).inv ≫ A.X ◁ f ≫ μ = (λ_ A.X).inv ≫ f ▷ A.X ≫ μ) :
    IsBimoduleEnd A ((ρ_ A.X).inv ≫ A.X ◁ f ≫ μ) := by
  constructor
  · have h₁ : μ ≫ (ρ_ A.X).inv ≫ A.X ◁ f = (ρ_ _).inv ≫ (A.X ⊗ A.X) ◁ f ≫ μ ▷ A.X := by
      rw [whisker_exchange, rightUnitor_inv_naturality_assoc]
    rw [reassoc_of% h₁]
    simp
  · rw [h]
    have h₁ : μ ≫ (λ_ A.X).inv ≫ f ▷ A.X = (λ_ _).inv ≫ f ▷ (A.X ⊗ A.X) ≫ A.X ◁ μ := by
      rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
    rw [reassoc_of% h₁]
    simp

/-- It gives the element back. -/
theorem one_comp_mul (f : 𝟙_ B ⟶ A.X) : η ≫ (ρ_ A.X).inv ≫ A.X ◁ f ≫ μ = f := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp [unitors_equal]

/-- Every endomorphism of the algebra as a bimodule is of this kind. -/
theorem eq_of_isBimoduleEnd {g : A.X ⟶ A.X} (h : IsBimoduleEnd A g) :
    (ρ_ A.X).inv ≫ A.X ◁ (η ≫ g) ≫ μ = g ∧ (λ_ A.X).inv ≫ (η ≫ g) ▷ A.X ≫ μ = g := by
  simp [h.1, h.2]

end Centre

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The two ends of the wall. -/
theorem ends_loop (w : WallLabel P) (row behind : Bool) {b : Bool}
    (i : Fin (loopMarks row b).length) (behind' : Bool) :
    (loopDrawing E w row behind).ends b i behind' = if behind' = behind then
      [(if row then 4 else 2, ⟨ownWall w, 1, regularAct (regionProduct E _).twist true 1 _⟩),
        (if row then 2 else 4, ⟨ownWall w, -1, regularAct (regionProduct E _).twist false (-1) _⟩)]
      else [] := by
  cases row <;> cases behind <;> cases behind' <;> rfl

/-- They have different signs. -/
theorem eq_of_mem_ends_loop {w : WallLabel P} {row behind : Bool}
    {i : Fin (loopMarks row row).length} {behind₁ behind₂ : Bool}
    {x y : ℕ × WallAction P E ((loopDrawing E w row behind).obj row i)}
    (hx : x ∈ (loopDrawing E w row behind).ends row i behind₁)
    (hy : y ∈ (loopDrawing E w row behind).ends row i behind₂) (h : x.2.2.1 = y.2.2.1) :
    behind₁ = behind₂ ∧ x = y := by
  have h₁ : (1 : ℤˣ) ≠ -1 := by decide
  have hb {b : Bool} {x : ℕ × WallAction P E ((loopDrawing E w row behind).obj row i)}
      (hx : x ∈ (loopDrawing E w row behind).ends row i b) : b = behind := by
    by_contra e
    rw [ends_loop, if_neg e] at hx
    exact List.not_mem_nil hx
  obtain rfl := hb hx
  obtain rfl := hb hy
  rw [ends_loop, if_pos rfl] at hx hy
  refine ⟨rfl, ?_⟩
  rcases List.mem_pair.1 hx with rfl | rfl <;> rcases List.mem_pair.1 hy with rfl | rfl
  exacts [rfl, (h₁ h).elim, (h₁ h.symm).elim, rfl]

/-- So there is one strand along the wall, and the labels are its image. -/
theorem exists_loop_iff_mem {w : WallLabel P} {row behind : Bool}
    {f : orderedTensor ((loopDrawing E w row behind).obj false) ⟶
      orderedTensor ((loopDrawing E w row behind).obj true)} {p : Module.End k _}
    (hp : IsPieceStrand (loopDrawing E w row behind) p) {L : Submodule k _}
    (hL : LinearMap.IsProj L p) :
    (∃ x : (loopDrawing E w row behind).Label, x.hom = f) ↔ f ∈ L := by
  refine exists_label_iff_strand.trans ⟨fun hf => hf p hp ▸ hL.map_mem f, fun hf q hq => ?_⟩
  suffices h : q = p from h ▸ hL.map_id f hf
  have hb : ∀ row b : Bool, Fin (loopMarks row b).length → b = row := by decide
  have hi : ∀ row : Bool, ∀ i i' : Fin (loopMarks row row).length, i = i' := by decide
  obtain @⟨_, _, _, i, _, _, j, _, _, _, _, _, _, hi₁, hj₁, hs, rfl, _, hl, h₁, h₂⟩ := hq
  obtain @⟨_, _, _, i', _, _, j', _, _, _, _, _, _, hi₂, hj₂, hs', rfl, _, hl', h₁', h₂'⟩ := hp
  have hz := sign_of_isPiece hi₁ hj₁ hs hl h₁ h₂
  have hz' := sign_of_isPiece hi₂ hj₂ hs' hl' h₁' h₂'
  obtain rfl := hb _ _ i
  obtain rfl := hb _ _ i'
  obtain rfl := hb _ _ j
  obtain rfl := hb _ _ j'
  obtain rfl : i = i' := hi _ _ _
  obtain rfl : i = j := hi _ _ _
  obtain rfl : i = j' := hi _ _ _
  obtain ⟨rfl, e⟩ := eq_of_mem_ends_loop hi₁ hi₂ (hs.trans hs'.symm)
  cases e
  cases (eq_of_mem_ends_loop hj₁ hj₂ (hz.trans hz'.symm)).2
  rfl

/-- If the puncture is in the upper row, the labels are the central elements of the algebra. -/
theorem exists_loopPoint_iff (w : WallLabel P) (behind : Bool)
    (g : 𝟙_ (regionProduct E (ownRegions w)).carrier ⟶ ((ownWall w).mon E).X) :
    (∃ x : (loopDrawing E w true behind).Label, x.hom = g ≫ (ρ_ _).inv) ↔
      (ρ_ _).inv ≫ _ ◁ g ≫ μ = (λ_ _).inv ≫ g ▷ _ ≫ μ[((ownWall w).mon E).X] := by
  have he : (loopDrawing E w true behind).ends true (0 : Fin 1) behind = _ :=
    (ends_loop (E := E) w true behind (b := true) (0 : Fin 1) behind).trans (if_pos rfl)
  have hi := he ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hj := he ▸ List.mem_cons_self ..
  have hl := isPiece_loop E w true
  refine (exists_loop_iff_mem ⟨hi, hj, rfl, rfl, _, hl, ⟨[4, 0], rfl⟩, ⟨[2, 0], rfl⟩⟩
    (isProj_of_ends hi hj rfl hl ⟨[4, 0], rfl⟩ ⟨[2, 0], rfl⟩ rfl)).trans ?_
  have key (a : ((ownWall w).mon E).X ⊗ ((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X) :
      withStrand (X := (loopDrawing E w true behind).obj) (g ≫ (ρ_ _).inv) behind true (0 : Fin 1)
        a = (((ownWall w).mon E).X ◁ g ≫ a) ≫ (ρ_ _).inv := by
    change _ ◁ (g ≫ (ρ_ _).inv) ≫ (α_ _ _ (𝟙_ _)).inv ≫ a ▷ 𝟙_ _ = _
    simp
  refine (Eq.congr ((strandMap_apply ..).trans (key _)) ((strandMap_apply ..).trans (key _))).trans
    ?_
  have h : (_ ◁ g ≫ 𝟙 _ ▷ _ ≫ 𝟙 _ ▷ _ ≫ (β_ _ _).hom ≫ μ) ≫ (ρ_ _).inv =
      (_ ◁ g ≫ 𝟙 _ ▷ _ ≫ μ[((ownWall w).mon E).X]) ≫ (ρ_ _).inv ↔
      (ρ_ _).inv ≫ _ ◁ g ≫ μ = (λ_ _).inv ≫ g ▷ _ ≫ μ[((ownWall w).mon E).X] := by
    rw [cancel_mono, Iso.inv_comp_eq, eq_comm]
    simp [BraidedCategory.braiding_naturality_right_assoc]
  cases behind <;> exact h

/-- If it is in the lower row, they are the traces on the algebra. -/
theorem exists_loopTrace_iff (w : WallLabel P) (behind : Bool)
    (g : ((ownWall w).mon E).X ⟶ 𝟙_ (regionProduct E (ownRegions w)).carrier) :
    (∃ x : (loopDrawing E w false behind).Label, x.hom = (ρ_ _).hom ≫ g) ↔ μ ≫ g =
      (regionProduct E (ownRegions w)).twist.hom.app _ ▷ _ ≫ (β_ _ _).hom ≫
        μ[((ownWall w).mon E).X] ≫ g := by
  have he : (loopDrawing E w false behind).ends false (0 : Fin 1) behind = _ :=
    (ends_loop (E := E) w false behind (b := false) (0 : Fin 1) behind).trans (if_pos rfl)
  have hi := he ▸ List.mem_cons_self ..
  have hj := he ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hl := isPiece_loop E w false
  refine (exists_loop_iff_mem ⟨hi, hj, rfl, rfl, _, hl, ⟨[4, 0], rfl⟩, ⟨[2, 0], rfl⟩⟩
    (isProj_of_ends hi hj rfl hl ⟨[4, 0], rfl⟩ ⟨[2, 0], rfl⟩ rfl)).trans ?_
  have key (a : ((ownWall w).mon E).X ⊗ ((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X) :
      withStrand (X := (loopDrawing E w false behind).obj) ((ρ_ _).hom ≫ g) behind false (0 : Fin 1)
        a = ((α_ _ _ _).inv ≫ (ρ_ _).hom) ≫ a ≫ g := by
    change ((α_ _ _ (𝟙_ _)).inv ≫ a ▷ 𝟙_ _) ≫ (ρ_ _).hom ≫ g = _
    simp
  refine (Eq.congr ((strandMap_apply ..).trans (key _)) ((strandMap_apply ..).trans (key _))).trans
    ?_
  refine (cancel_epi _).trans ?_
  let t := (regionProduct E (ownRegions w)).twist.hom.app ((ownWall w).mon E).X
  have h : (𝟙 _ ▷ _ ≫ μ) ≫ g = (t ▷ _ ≫ 𝟙 _ ▷ _ ≫ (β_ _ _).hom ≫ μ[((ownWall w).mon E).X]) ≫ g ↔
      μ ≫ g = t ▷ _ ≫ (β_ _ _).hom ≫ μ[((ownWall w).mon E).X] ≫ g := by
    simp
  cases behind <;> exact h

end FurtherNotions.RTDefect

end
