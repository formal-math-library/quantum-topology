/-
Pieces of foam made of sheets, and their stacks.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces

/-!
# Sheets of a piece of foam

A piece of foam in a disc is made of sheets if each of its triangles is in as many sheets as its
thickness.  Pieces whose sheets fit at the height where they meet have stacks made of sheets, and
what two sheets of a stack have in common is the stack of what they have in common in the parts.

* `FoamCat.IsSheeted`: sets of points that are sheets of a piece.
* `FoamCat.IsSheeted.stack`: stacks.
* `FoamCat.Reaches`: every point of a set is joined in it to one at a height.
* `FoamCat.HasRun`: a piece made of sheets between two families of roads.
* `FoamCat.HasRun.stack`, `FoamCat.HasRun.exists_sheets`: their stacks, and the sheets as sets of
  triangles.
-/

namespace FoamCat

open GlFoam FloerLinks

/-- What the triangles of the piece that lie in the set cover. -/
def tiledPart (P : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)) (A : Set ((ℝ × ℝ) × ℝ)) :
    Set ((ℝ × ℝ) × ℝ) :=
  ⋃ p ∈ {p ∈ P | convexHull ℝ (Set.range p.1) ⊆ A}, convexHull ℝ (Set.range p.1)

/-- The sets `Z i` are sheets of the piece: its triangles, all between the heights `0` and `1`, are
each in as many of them as their thickness; what two sheets have in common is covered by the
triangles in both, and each sheet is at every height connected and not empty. -/
structure IsSheeted {n : ℕ} (P : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ))
    (Z : Fin n → Set ((ℝ × ℝ) × ℝ)) : Prop where
  /-- The triangles are between the heights `0` and `1`. -/
  slab : ∀ p ∈ P, convexHull ℝ (Set.range p.1) ⊆ {x | x.2 ∈ Set.Icc (0 : ℝ) 1}
  /-- A triangle is in as many sheets as its thickness. -/
  thickness : ∀ p ∈ P, p.2 = {i | convexHull ℝ (Set.range p.1) ⊆ Z i}.ncard
  /-- What two sheets have in common is covered by the triangles in both. -/
  tiled : ∀ i j, Z i ∩ Z j ⊆ tiledPart P (Z i ∩ Z j)
  /-- A sheet is connected at every height. -/
  connected : ∀ i, ∀ h ∈ Set.Icc (0 : ℝ) 1, IsConnected {x | (x, h) ∈ Z i}

/-- The set `A` squeezed into the lower half of the slab and `B` into the upper half. -/
def stackSet (A B : Set ((ℝ × ℝ) × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {x | (x.1, 2 * x.2) ∈ A ∨ (x.1, 2 * x.2 - 1) ∈ B}

variable {n : ℕ} {P P' : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)} {A B C D : Set ((ℝ × ℝ) × ℝ)}

/-- The two halves. -/
theorem stackSet_eq (A B : Set ((ℝ × ℝ) × ℝ)) :
    stackSet A B = lowerHalf '' A ∪ upperHalf '' B := by
  ext x
  constructor
  · rintro (h | h)
    · exact .inl ⟨_, h, Prod.ext rfl (by simp [lowerHalf])⟩
    · exact .inr ⟨_, h, Prod.ext rfl (by simp [upperHalf])⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · left
      simpa [lowerHalf, mul_div_cancel₀] using hy
    · right
      have : 2 * ((y.2 + 1) / 2) - 1 = y.2 := by ring
      simpa [upperHalf, this] using hy

/-- The points between the heights `0` and `1`. -/
abbrev unitSlab : Set ((ℝ × ℝ) × ℝ) := {x | x.2 ∈ Set.Icc (0 : ℝ) 1}

/-- Two sets in the slab fit if the top of the first is the bottom of the second. -/
structure IsStackable (A B : Set ((ℝ × ℝ) × ℝ)) : Prop where
  /-- The first set is in the slab. -/
  left : A ⊆ unitSlab
  /-- The second set is in the slab. -/
  right : B ⊆ unitSlab
  /-- The top of the first set is the bottom of the second. -/
  joint : ∀ x, (x, 1) ∈ A ↔ (x, 0) ∈ B

namespace IsStackable

/-- A point below is in the stack if it is in the first set. -/
theorem lowerHalf_mem (h : IsStackable A B) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ unitSlab) :
    lowerHalf x ∈ stackSet A B ↔ x ∈ A := by
  have e : 2 * (x.2 / 2) = x.2 := by ring
  have key : lowerHalf x ∈ stackSet A B ↔ x ∈ A ∨ (x.1, x.2 - 1) ∈ B := by
    simp [stackSet, lowerHalf, e]
  refine key.trans ⟨fun q => q.elim id fun q => ?_, .inl⟩
  have h₀ : 0 ≤ x.2 - 1 := (h.right q).1
  have h₁ : x.2 = 1 := le_antisymm hx.2 (by linarith)
  rw [h₁, sub_self] at q
  have := (h.joint _).2 q
  rwa [← h₁] at this

/-- A point above is in the stack if it is in the second set. -/
theorem upperHalf_mem (h : IsStackable A B) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ unitSlab) :
    upperHalf x ∈ stackSet A B ↔ x ∈ B := by
  have e : 2 * ((x.2 + 1) / 2) = x.2 + 1 := by ring
  have key : upperHalf x ∈ stackSet A B ↔ (x.1, x.2 + 1) ∈ A ∨ x ∈ B := by
    simp [stackSet, upperHalf, e]
  refine key.trans ⟨fun q => q.elim (fun q => ?_) id, .inr⟩
  have h₀ : x.2 + 1 ≤ 1 := (h.left q).2
  have h₁ : x.2 = 0 := le_antisymm (by linarith) hx.1
  rw [h₁, zero_add] at q
  have := (h.joint _).1 q
  rwa [← h₁] at this

/-- A squeezed set is in the stack if the set is in the part it comes from. -/
theorem image_subset (h : IsStackable A B) (hC : C ⊆ unitSlab) :
    (lowerHalf '' C ⊆ stackSet A B ↔ C ⊆ A) ∧ (upperHalf '' C ⊆ stackSet A B ↔ C ⊆ B) :=
  ⟨Set.image_subset_iff.trans
      ⟨fun q _ hx => (h.lowerHalf_mem (hC hx)).1 (q hx),
        fun q _ hx => (h.lowerHalf_mem (hC hx)).2 (q hx)⟩,
    Set.image_subset_iff.trans
      ⟨fun q _ hx => (h.upperHalf_mem (hC hx)).1 (q hx),
        fun q _ hx => (h.upperHalf_mem (hC hx)).2 (q hx)⟩⟩

/-- Common parts of stacks are stacks of the common parts. -/
theorem inter {A' B' : Set ((ℝ × ℝ) × ℝ)} (h : IsStackable A B) (h' : IsStackable A' B') :
    stackSet A B ∩ stackSet A' B' = stackSet (A ∩ A') (B ∩ B') ∧ IsStackable (A ∩ A') (B ∩ B') := by
  refine ⟨?_, fun _ hx => h.left hx.1, fun _ hx => h.right hx.1,
    fun x => and_congr (h.joint x) (h'.joint x)⟩
  ext x
  have e₁ : x = lowerHalf (x.1, 2 * x.2) := Prod.ext rfl (by simp [lowerHalf])
  have e₂ : x = upperHalf (x.1, 2 * x.2 - 1) := Prod.ext rfl (by simp [upperHalf])
  constructor
  · rintro ⟨q | q, q'⟩
    · rw [e₁] at q'
      exact .inl ⟨q, (h'.lowerHalf_mem (h.left q)).1 q'⟩
    · rw [e₂] at q'
      exact .inr ⟨q, (h'.upperHalf_mem (h.right q)).1 q'⟩
  · rintro (q | q)
    exacts [⟨.inl q.1, .inl q.2⟩, ⟨.inr q.1, .inr q.2⟩]

end IsStackable

/-- The triangles of `P` squeezed into the lower half of the slab and those of `P'` into the upper
half. -/
def stackTiles (P P' : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)) : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) :=
  (fun p => (fun i => lowerHalf (p.1 i), p.2)) '' P ∪
    (fun p => (fun i => upperHalf (p.1 i), p.2)) '' P'

/-- The points of the squeezed triangles. -/
theorem hull_halves (v : Fin 3 → Space) :
    convexHull ℝ (Set.range fun i => lowerHalf (v i)) = lowerHalf '' convexHull ℝ (Set.range v) ∧
      convexHull ℝ (Set.range fun i => upperHalf (v i)) =
        upperHalf '' convexHull ℝ (Set.range v) := by
  constructor
  · simp only [← lowerHalfMap_apply]
    rw [Set.range_comp' lowerHalfMap v, ← AffineMap.image_convexHull]
  · simp only [← upperHalfMap_apply]
    rw [Set.range_comp' upperHalfMap v, ← AffineMap.image_convexHull]

/-- What the triangles of a stack in a stack of fitting sets cover. -/
theorem tiledPart_stackTiles (hP : ∀ p ∈ P, convexHull ℝ (Set.range p.1) ⊆ unitSlab)
    (hP' : ∀ p ∈ P', convexHull ℝ (Set.range p.1) ⊆ unitSlab) (h : IsStackable A B) :
    tiledPart (stackTiles P P') (stackSet A B) = stackSet (tiledPart P A) (tiledPart P' B) := by
  have low := fun p hp => (h.image_subset (hP p hp)).1
  have high := fun p hp => (h.image_subset (hP' p hp)).2
  rw [stackSet_eq (tiledPart P A)]
  refine subset_antisymm (Set.iUnion₂_subset ?_) (Set.union_subset ?_ ?_)
  · rintro _ ⟨⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, hsub⟩
    · simp only [(hull_halves p.1).1] at hsub ⊢
      exact (Set.image_mono (Set.subset_biUnion_of_mem
        (u := fun p : (Fin 3 → Space) × ℕ => convexHull ℝ (Set.range p.1))
        (show p ∈ {p ∈ P | convexHull ℝ (Set.range p.1) ⊆ A} from ⟨hp, (low p hp).1 hsub⟩))).trans
          Set.subset_union_left
    · simp only [(hull_halves p.1).2] at hsub ⊢
      exact (Set.image_mono (Set.subset_biUnion_of_mem
        (u := fun p : (Fin 3 → Space) × ℕ => convexHull ℝ (Set.range p.1))
        (show p ∈ {p ∈ P' | convexHull ℝ (Set.range p.1) ⊆ B} from
          ⟨hp, (high p hp).1 hsub⟩))).trans Set.subset_union_right
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, ⟨hp, hsub⟩, hx⟩ := Set.mem_iUnion₂.1 hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨.inl ⟨p, hp, rfl⟩, ?_⟩, ?_⟩
    · simp only [(hull_halves p.1).1]
      exact (low p hp).2 hsub
    · simp only [(hull_halves p.1).1]
      exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, ⟨hp, hsub⟩, hx⟩ := Set.mem_iUnion₂.1 hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨.inr ⟨p, hp, rfl⟩, ?_⟩, ?_⟩
    · simp only [(hull_halves p.1).2]
      exact (high p hp).2 hsub
    · simp only [(hull_halves p.1).2]
      exact ⟨x, hx, rfl⟩

namespace IsSheeted

variable {Z Z' : Fin n → Set Space}

/-- The sheets are in the slab. -/
theorem subset_slab (h : IsSheeted P Z) (i : Fin n) : Z i ⊆ unitSlab := fun _ hx => by
  obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 (h.tiled i i ⟨hx, hx⟩)
  exact h.slab p hp.1 hx

/-- **Stacks of fitting sheets are sheets of the stack.** -/
theorem stack (h : IsSheeted P Z) (h' : IsSheeted P' Z')
    (hj : ∀ i x, (x, 1) ∈ Z i ↔ (x, 0) ∈ Z' i) :
    IsSheeted (stackTiles P P') (fun i => stackSet (Z i) (Z' i)) ∧
      ∀ i j, stackSet (Z i) (Z' i) ∩ stackSet (Z j) (Z' j) =
        stackSet (Z i ∩ Z j) (Z' i ∩ Z' j) := by
  have hfit : ∀ i, IsStackable (Z i) (Z' i) := fun i => ⟨h.subset_slab i, h'.subset_slab i, hj i⟩
  refine ⟨⟨?_, ?_, fun i j => ?_, fun i t ht => ?_⟩, fun i j => ((hfit i).inter (hfit j)).1⟩
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · simp only [(hull_halves p.1).1]
      rintro _ ⟨x, hx, rfl⟩
      have := h.slab p hp hx
      exact ⟨by show 0 ≤ x.2 / 2; linarith [this.1], by show x.2 / 2 ≤ 1; linarith [this.2]⟩
    · simp only [(hull_halves p.1).2]
      rintro _ ⟨x, hx, rfl⟩
      have := h'.slab p hp hx
      exact ⟨by show 0 ≤ (x.2 + 1) / 2; linarith [this.1],
        by show (x.2 + 1) / 2 ≤ 1; linarith [this.2]⟩
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · simp only [(hull_halves p.1).1, h.thickness p hp]
      congr 1
      ext i
      exact ((hfit i).image_subset (h.slab p hp)).1.symm
    · simp only [(hull_halves p.1).2, h'.thickness p hp]
      congr 1
      ext i
      exact ((hfit i).image_subset (h'.slab p hp)).2.symm
  · obtain ⟨e, hfit'⟩ := (hfit i).inter (hfit j)
    rw [e, tiledPart_stackTiles h.slab h'.slab hfit']
    exact fun x hx => hx.imp (fun q => h.tiled i j q) fun q => h'.tiled i j q
  · rcases le_total t (1 / 2) with hle | hle
    · convert h.connected i (2 * t) ⟨by linarith [ht.1], by linarith⟩ using 1
      ext x
      have := (hfit i).lowerHalf_mem (x := (x, 2 * t)) ⟨by show 0 ≤ 2 * t; linarith [ht.1],
        by show 2 * t ≤ 1; linarith⟩
      simpa [lowerHalf] using this
    · convert h'.connected i (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩ using 1
      ext x
      have := (hfit i).upperHalf_mem (x := (x, 2 * t - 1)) ⟨by show 0 ≤ 2 * t - 1; linarith,
        by show 2 * t - 1 ≤ 1; linarith [ht.2]⟩
      simpa [upperHalf] using this

end IsSheeted

/-- Every point of the set is joined in it to a point at the height `h`. -/
def Reaches (h : ℝ) (C : Set Space) : Prop :=
  ∀ x ∈ C, ∃ K ⊆ C, IsPreconnected K ∧ x ∈ K ∧ ∃ y ∈ K, y.2 = h

/-- A set whose points are joined in it to a connected set is connected with it. -/
theorem isPreconnected_union_of_joined {X : Type*} [TopologicalSpace X] {E F : Set X}
    (hF : IsPreconnected F)
    (h : ∀ x ∈ E, ∃ K ⊆ E, IsPreconnected K ∧ x ∈ K ∧ (K ∩ F).Nonempty) :
    IsPreconnected (E ∪ F) := by
  have key : ∀ x ∈ E, ∃ K ⊆ E ∪ F, IsPreconnected K ∧ x ∈ K ∧ F ⊆ K ∧ F.Nonempty := fun x hx => by
    obtain ⟨K, hKE, hK, hxK, y, hyK, hyF⟩ := h x hx
    exact ⟨K ∪ F, Set.union_subset_union_left _ hKE, hK.union y hyK hyF hF, .inl hxK,
      Set.subset_union_right, y, hyF⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨K, hK, cK, hxK, hFK, z, hz⟩ := key x hx
    obtain ⟨L, hL, cL, hyL, hFL, -⟩ := key y hy
    exact ⟨K ∪ L, Set.union_subset hK hL, .inl hxK, .inr hyL, cK.union z (hFK hz) (hFL hz) cL⟩
  · obtain ⟨K, hK, cK, hxK, hFK, -⟩ := key x hx
    exact ⟨K, hK, hxK, hFK hy, cK⟩
  · obtain ⟨K, hK, cK, hyK, hFK, -⟩ := key y hy
    exact ⟨K, hK, hFK hx, hyK, cK⟩
  · exact ⟨F, Set.subset_union_right, hx, hy, hF⟩

/-- The squeezes are continuous. -/
theorem continuous_halves : Continuous lowerHalf ∧ Continuous upperHalf := by
  exact ⟨by unfold lowerHalf; fun_prop, by unfold upperHalf; fun_prop⟩

/-- The top of the lower half is the bottom of the upper one. -/
theorem lowerHalf_eq_upperHalf (x : ℝ × ℝ) : lowerHalf (x, 1) = upperHalf (x, 0) := by
  simp [lowerHalf, upperHalf]

/-- A point of the lower set is joined in the stack to one where the sets meet. -/
theorem Reaches.lower {C : Set Space} (hC : Reaches 1 C) {x : Space} (hx : x ∈ lowerHalf '' C) :
    ∃ K ⊆ lowerHalf '' C, IsPreconnected K ∧ x ∈ K ∧ ∃ y, (y, (1 : ℝ)) ∈ C ∧
      lowerHalf (y, 1) ∈ K := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨K, hKC, hK, hxK, ⟨y, _⟩, hy, rfl⟩ := hC x hx
  exact ⟨lowerHalf '' K, Set.image_mono hKC, hK.image _ continuous_halves.1.continuousOn,
    ⟨x, hxK, rfl⟩, y, hKC hy, ⟨_, hy, rfl⟩⟩

/-- A point of the upper set is joined in the stack to one where the sets meet. -/
theorem Reaches.upper {D : Set Space} (hD : Reaches 0 D) {x : Space} (hx : x ∈ upperHalf '' D) :
    ∃ K ⊆ upperHalf '' D, IsPreconnected K ∧ x ∈ K ∧ ∃ y, (y, (0 : ℝ)) ∈ D ∧
      upperHalf (y, 0) ∈ K := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨K, hKD, hK, hxK, ⟨y, _⟩, hy, rfl⟩ := hD x hx
  exact ⟨upperHalf '' K, Set.image_mono hKD, hK.image _ continuous_halves.2.continuousOn,
    ⟨x, hxK, rfl⟩, y, hKD hy, ⟨_, hy, rfl⟩⟩

/-- A connected set on top of one that reaches up. -/
theorem Reaches.isPreconnected_stack_up {C D : Set Space} (hC : Reaches 1 C)
    (hD : IsPreconnected D) (hj : ∀ x, (x, 1) ∈ C → (x, 0) ∈ D) :
    IsPreconnected (stackSet C D) := by
  rw [stackSet_eq]
  refine isPreconnected_union_of_joined (hD.image _ continuous_halves.2.continuousOn) fun x hx => ?_
  obtain ⟨K, hKC, hK, hxK, y, hy, hyK⟩ := hC.lower hx
  exact ⟨K, hKC, hK, hxK, _, hyK, _, hj y hy, (lowerHalf_eq_upperHalf y).symm⟩

/-- A connected set below one that reaches down. -/
theorem Reaches.isPreconnected_stack_down {C D : Set Space} (hC : IsPreconnected C)
    (hD : Reaches 0 D) (hj : ∀ x, (x, 0) ∈ D → (x, 1) ∈ C) :
    IsPreconnected (stackSet C D) := by
  rw [stackSet_eq, Set.union_comm]
  refine isPreconnected_union_of_joined (hC.image _ continuous_halves.1.continuousOn) fun x hx => ?_
  obtain ⟨K, hKD, hK, hxK, y, hy, hyK⟩ := hD.upper hx
  exact ⟨K, hKD, hK, hxK, _, hyK, _, hj y hy, lowerHalf_eq_upperHalf y⟩

/-- Stacks of sets that reach up reach up. -/
theorem Reaches.stack_up {C D : Set Space} (hC : Reaches 1 C) (hD : Reaches 1 D)
    (hj : ∀ x, (x, 1) ∈ C → (x, 0) ∈ D) : Reaches 1 (stackSet C D) := by
  have top : ∀ x ∈ D, ∃ K ⊆ upperHalf '' D, IsPreconnected K ∧ upperHalf x ∈ K ∧
      ∃ y ∈ K, y.2 = 1 := fun x hx => by
    obtain ⟨K, hKD, hK, hxK, y, hy, hy₁⟩ := hD x hx
    exact ⟨upperHalf '' K, Set.image_mono hKD, hK.image _ continuous_halves.2.continuousOn,
      ⟨x, hxK, rfl⟩, _, ⟨y, hy, rfl⟩, by simp [upperHalf, hy₁]⟩
  rw [stackSet_eq]
  rintro x (hx | ⟨x, hx, rfl⟩)
  · obtain ⟨K, hKC, hK, hxK, y, hy, hyK⟩ := hC.lower hx
    obtain ⟨L, hLD, hL, hyL, htop⟩ := top _ (hj y hy)
    refine ⟨K ∪ L, Set.union_subset_union hKC hLD,
      hK.union _ hyK (by rw [lowerHalf_eq_upperHalf]; exact hyL) hL, .inl hxK, ?_⟩
    exact htop.imp fun _ q => ⟨.inr q.1, q.2⟩
  · obtain ⟨K, hKD, hK⟩ := top x hx
    exact ⟨K, hKD.trans Set.subset_union_right, hK⟩

/-- Stacks of sets that reach down reach down. -/
theorem Reaches.stack_down {C D : Set Space} (hC : Reaches 0 C) (hD : Reaches 0 D)
    (hj : ∀ x, (x, 0) ∈ D → (x, 1) ∈ C) : Reaches 0 (stackSet C D) := by
  have bottom : ∀ x ∈ C, ∃ K ⊆ lowerHalf '' C, IsPreconnected K ∧ lowerHalf x ∈ K ∧
      ∃ y ∈ K, y.2 = 0 := fun x hx => by
    obtain ⟨K, hKC, hK, hxK, y, hy, hy₀⟩ := hC x hx
    exact ⟨lowerHalf '' K, Set.image_mono hKC, hK.image _ continuous_halves.1.continuousOn,
      ⟨x, hxK, rfl⟩, _, ⟨y, hy, rfl⟩, by simp [lowerHalf, hy₀]⟩
  rw [stackSet_eq]
  rintro x (⟨x, hx, rfl⟩ | hx)
  · obtain ⟨K, hKC, hK⟩ := bottom x hx
    exact ⟨K, hKC.trans Set.subset_union_left, hK⟩
  · obtain ⟨K, hKD, hK, hxK, y, hy, hyK⟩ := hD.upper hx
    obtain ⟨L, hLC, hL, hyL, hbot⟩ := bottom _ (hj y hy)
    refine ⟨K ∪ L, Set.union_subset (hKD.trans Set.subset_union_right)
      (hLC.trans Set.subset_union_left),
      hK.union _ hyK (by rw [← lowerHalf_eq_upperHalf]; exact hyL) hL, .inl hxK, ?_⟩
    exact hbot.imp fun _ q => ⟨.inr q.1, q.2⟩

/-- The points of a set of segments. -/
def road (t : Set ((ℝ × ℝ) × (ℝ × ℝ))) : Set (ℝ × ℝ) :=
  ⋃ s ∈ t, segment ℝ s.1 s.2

/-- The piece is made of sheets whose bottoms run along the segments `t` and whose tops run along
`t'`, and what two of them have in common has the property `q`. -/
def HasRun (P : Set ((Fin 3 → Space) × ℕ)) (t t' : Fin n → Set ((ℝ × ℝ) × (ℝ × ℝ)))
    (q : Set Space → Prop) : Prop :=
  ∃ Z : Fin n → Set Space, IsSheeted P Z ∧
    ∀ i j, (∀ x, (x, 0) ∈ Z i ∩ Z j ↔ x ∈ road (t i ∩ t j)) ∧
      (∀ x, (x, 1) ∈ Z i ∩ Z j ↔ x ∈ road (t' i ∩ t' j)) ∧ q (Z i ∩ Z j)

namespace HasRun

variable {t t' t'' : Fin n → Set ((ℝ × ℝ) × (ℝ × ℝ))} {q q' q'' : Set Space → Prop}

/-- **Stacks of pieces made of fitting sheets.** -/
theorem stack (h : HasRun P t t' q) (h' : HasRun P' t' t'' q')
    (hq : ∀ C D, q C → q' D → (∀ x, (x, 1) ∈ C ↔ (x, 0) ∈ D) → q'' (stackSet C D)) :
    HasRun (stackTiles P P') t t'' q'' := by
  obtain ⟨Z, hZ, hc⟩ := h
  obtain ⟨Z', hZ', hc'⟩ := h'
  have hj : ∀ i x, (x, 1) ∈ Z i ↔ (x, 0) ∈ Z' i := fun i x => by
    have := ((hc i i).2.1 x).trans ((hc' i i).1 x).symm
    rwa [Set.inter_self, Set.inter_self] at this
  obtain ⟨hs, hinter⟩ := hZ.stack hZ' hj
  refine ⟨_, hs, fun i j => ?_⟩
  rw [hinter]
  refine ⟨fun x => ?_, fun x => ?_, hq _ _ (hc i j).2.2 (hc' i j).2.2 fun x => by
    rw [(hc i j).2.1, (hc' i j).1]⟩
  · rw [← (hc i j).1]
    refine ⟨fun k => k.elim (fun k => by simpa using k) fun k => ?_,
      fun k => .inl (by simpa using k)⟩
    have := (hZ'.subset_slab i k.1).1
    norm_num at this
  · rw [← (hc' i j).2.1]
    have e : (2 - 1 : ℝ) = 1 := by norm_num
    refine ⟨fun k => k.elim (fun k => ?_) fun k => by simpa [e] using k,
      fun k => .inr (by simpa [e] using k)⟩
    have := (hZ.subset_slab i k.1).2
    norm_num at this

/-- Connected common parts with a point at the top reach up. -/
theorem up (h : HasRun P t t' IsPreconnected) (hne : ∀ i j, (road (t' i ∩ t' j)).Nonempty) :
    HasRun P t t' (Reaches 1) := by
  obtain ⟨Z, hZ, hc⟩ := h
  refine ⟨Z, hZ, fun i j => ⟨(hc i j).1, (hc i j).2.1, fun x hx => ?_⟩⟩
  obtain ⟨y, hy⟩ := hne i j
  exact ⟨_, subset_rfl, (hc i j).2.2, hx, (y, 1), ((hc i j).2.1 y).2 hy, rfl⟩

/-- Connected common parts with a point at the bottom reach down. -/
theorem down (h : HasRun P t t' IsPreconnected) (hne : ∀ i j, (road (t i ∩ t j)).Nonempty) :
    HasRun P t t' (Reaches 0) := by
  obtain ⟨Z, hZ, hc⟩ := h
  refine ⟨Z, hZ, fun i j => ⟨(hc i j).1, (hc i j).2.1, fun x hx => ?_⟩⟩
  obtain ⟨y, hy⟩ := hne i j
  exact ⟨_, subset_rfl, (hc i j).2.2, hx, (y, 0), ((hc i j).1 y).2 hy, rfl⟩

/-- **The sheets as sets of triangles**: any two meet only in the triangles that they share, which
make a connected set. -/
theorem exists_sheets (h : HasRun P t t' IsPreconnected) : ∃ S : Fin n → Set (Set Space),
    (∀ i, S i ⊆ (fun p => convexHull ℝ (Set.range p.1)) '' P) ∧
    (∀ p ∈ P, p.2 = {i | convexHull ℝ (Set.range p.1) ∈ S i}.ncard) ∧
    (∀ i, ∀ z ∈ Set.Icc (0 : ℝ) 1, IsConnected {x | (x, z) ∈ ⋃₀ S i}) ∧
    ∀ i j, ⋃₀ S i ∩ ⋃₀ S j = ⋃₀ (S i ∩ S j) ∧ IsPreconnected (⋃₀ (S i ∩ S j)) := by
  obtain ⟨Z, hZ, hc⟩ := h
  let S : Set Space → Set (Set Space) := fun A => (fun p : (Fin 3 → Space) × ℕ =>
    convexHull ℝ (Set.range p.1)) '' {p ∈ P | convexHull ℝ (Set.range p.1) ⊆ A}
  have common : ∀ i j, ⋃₀ (S (Z i) ∩ S (Z j)) = Z i ∩ Z j := fun i j => by
    refine subset_antisymm (Set.sUnion_subset ?_) ((hZ.tiled i j).trans
      (Set.iUnion₂_subset fun p hp => ?_))
    · rintro _ ⟨⟨p, hp, rfl⟩, p', hp', e⟩
      exact Set.subset_inter hp.2 (Eq.ge e |>.trans hp'.2)
    · exact Set.subset_sUnion_of_mem ⟨⟨p, ⟨hp.1, hp.2.trans Set.inter_subset_left⟩, rfl⟩,
        p, ⟨hp.1, hp.2.trans Set.inter_subset_right⟩, rfl⟩
  have self : ∀ i, ⋃₀ S (Z i) = Z i := fun i => by
    simpa only [Set.inter_self] using common i i
  refine ⟨fun i => S (Z i), fun i => Set.image_mono fun _ hp => hp.1,
    fun p hp => (hZ.thickness p hp).trans ?_, fun i z hz => ?_, fun i j => ?_⟩
  · congr 1
    ext i
    exact ⟨fun q => ⟨p, ⟨hp, q⟩, rfl⟩, fun ⟨p', hp', e⟩ => (Eq.ge e).trans hp'.2⟩
  · rw [self]
    exact hZ.connected i z hz
  · rw [common, self, self]
    exact ⟨rfl, (hc i j).2.2⟩

end HasRun

end FoamCat
