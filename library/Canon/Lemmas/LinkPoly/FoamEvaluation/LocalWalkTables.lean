/-
Programs of local walks on tables of thicknesses and pigments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkSurfaces

/-!
# Programs of local walks

A program is a list of local walks, each with the side on which it bounds and the crossings that
have a thick edge after it.  It acts on the tables of thicknesses and, with a pigment for each
walk, on the tables of pigments at the crossings.  The surfaces of the steps and the parting of
two pigments at the inner points and along the walks are read off these tables, so all of this is
decided by computation, and it is unchanged by an injective renaming of the pigments.

* `GlFoam.ChainStep.IsProgram`: a program that gives steps between webs.
* `GlFoam.ChainStep.colourAt`, `GlFoam.ChainStep.CanShiftAll`: the pigments after some walks.
* `GlFoam.ChainStep.monoSum`, `GlFoam.ChainStep.biSum`: twice the Euler characteristics.
* `GlFoam.LocalStep.IsPartedAnchor`, `GlFoam.LocalStep.IsJoinedAnchors`: the contracted arcs.
-/

namespace GlFoam

open LocalStep

/-- Among the listed sets one has the first pigment and not the second, one the other way
round. -/
def PartedList {C : Type*} (l : List (Finset C)) (i j : C) : Prop :=
  (∃ s ∈ l, i ∈ s ∧ j ∉ s) ∧ ∃ s ∈ l, j ∈ s ∧ i ∉ s

instance {C : Type*} [DecidableEq C] (l : List (Finset C)) (i j : C) :
    Decidable (PartedList l i j) := by
  unfold PartedList
  infer_instance

/-- Sets part as their list does, the empty set not counting. -/
theorem parted_iff_partedList {N : ℕ} {S : Set (Finset (Fin N))} {l : List (Finset (Fin N))}
    (h₁ : ∀ s ∈ S, s.Nonempty → s ∈ l) (h₂ : ∀ s ∈ l, s.Nonempty → s ∈ S) (i j : Fin N) :
    Parted S i j ↔ PartedList l i j := by
  constructor <;> rintro ⟨⟨s, hs, hi, hj⟩, t, ht, tj, ti⟩
  exacts [⟨⟨s, h₁ s hs ⟨i, hi⟩, hi, hj⟩, t, h₁ t ht ⟨j, tj⟩, tj, ti⟩,
    ⟨⟨s, h₂ s hs ⟨i, hi⟩, hi, hj⟩, t, h₂ t ht ⟨j, tj⟩, tj, ti⟩]

/-- Renamed lists part alike. -/
theorem partedList_image {C C' : Type*} [DecidableEq C'] {f : C → C'}
    (hf : Function.Injective f) (l : List (Finset C)) (i j : C) :
    PartedList (l.map (Finset.image f)) (f i) (f j) ↔ PartedList l i j := by
  simp [PartedList, hf.eq_iff]

/-- The pigments that part among renamed sets are renamed pigments. -/
theorem mem_range_of_partedList {C C' : Type*} [DecidableEq C'] {f : C → C'}
    {l : List (Finset C)} {i j : C'} (h : PartedList (l.map (Finset.image f)) i j) :
    i ∈ Set.range f ∧ j ∈ Set.range f := by
  obtain ⟨⟨s, hs, hi, -⟩, t, ht, tj, -⟩ := h
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hi
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 tj
  exact ⟨⟨a, ha⟩, b, hb⟩

/-- A walk of a program, the side on which it bounds, and the crossings with a thick edge after
it. -/
structure ChainStep (ι : Type*) where
  /-- The steps of the walk. -/
  walk : List (LocalStep ι)
  /-- The walk bounds on its left. -/
  left : Bool
  /-- The crossings that have a thick edge afterwards. -/
  state : ι → Bool

namespace LocalStep

variable {ι : Type*}

/-- The inner points of some crossings and their corners where arcs come in. -/
abbrev Anchor (ι : Type*) :=
  {v : ι × Fin 8 // v.2 ≠ 2 ∧ v.2 ≠ 3}

/-- A step starts and ends at anchors. -/
theorem startNode_mem (next : ι × Bool → ι × Bool) (s : LocalStep ι) :
    (startNode next s).2 ≠ 2 ∧ (startNode next s).2 ≠ 3 := by
  obtain ⟨i, k, b⟩ := s
  cases b
  · rcases hl : exitSide k with _ | l
    · revert hl
      fin_cases k <;> simp [startNode, exitSide, ladderTarget]
    · rcases hy : next (i, l) with ⟨i', b'⟩
      cases b' <;> simp [startNode, hl, hy]
  · fin_cases k <;> simp [startNode, ladderSource]

variable {C : Type*}

/-- Two pigments part at an inner point of a table. -/
def IsPartedAnchor (T : ι → Fin 8 → Finset C) (i j : C) (v : Anchor ι) : Prop :=
  4 ≤ v.1.2 ∧ PartedList ((List.ofFn (innerPieces v.1.2)).map (T v.1.1)) i j

instance [DecidableEq C] (T : ι → Fin 8 → Finset C) (i j : C) (v : Anchor ι) :
    Decidable (IsPartedAnchor T i j v) := by
  unfold IsPartedAnchor
  infer_instance

/-- Two pigments part along a step of a walk with the pigment `a`, from one anchor to another. -/
def IsJoinedAnchors (next : ι × Bool → ι × Bool) (L : List (LocalStep ι)) (a : C)
    (T T' : ι → Fin 8 → Finset C) (i j : C) (v w : Anchor ι) : Prop :=
  ∃ s ∈ L, PartedList [T s.crossing s.piece, T' s.crossing s.piece, {a}] i j ∧
    startNode next s = v.1 ∧ startNode next s.flip = w.1

instance [DecidableEq ι] [DecidableEq C] (next : ι × Bool → ι × Bool) (L : List (LocalStep ι))
    (a : C) (T T' : ι → Fin 8 → Finset C) (i j : C) (v w : Anchor ι) :
    Decidable (IsJoinedAnchors next L a T T' i j v w) := by
  unfold IsJoinedAnchors
  infer_instance

end LocalStep

namespace ChainStep

variable {ι : Type*}

/-- The thicknesses at a crossing with a thick edge or without. -/
def stateTable (b : Bool) : Fin 8 → ℕ :=
  ![1, 1, 1 + b.toNat, 1 - b.toNat, b.toNat, b.toNat, 1, 1]

variable [DecidableEq ι]

/-- The thicknesses after one unit round a walk. -/
def nextThickness (L : List (LocalStep ι)) (θ : ι → Fin 8 → ℕ) (i : ι) (k : Fin 8) : ℕ :=
  ((θ i k : ℤ) + flow L i k).toNat

/-- The thicknesses after the first `l` walks. -/
def thicknessAt : List (ChainStep ι) → (ι → Fin 8 → ℕ) → ℕ → ι → Fin 8 → ℕ
  | _, θ, 0 => θ
  | [], θ, _ + 1 => θ
  | s :: P, θ, l + 1 => thicknessAt P (nextThickness s.walk θ) l

/-- The walks are local walks that leave the crossings by the listed arcs only, and after each
the pieces with positive thickness are those of its crossings. -/
def IsProgram (next : ι × Bool → ι × Bool) (inner : List (ι × Bool)) :
    List (ChainStep ι) → (ι → Fin 8 → ℕ) → Prop
  | [], _ => True
  | s :: P, θ => (IsLocalWalk next θ 1 s.left s.walk ∧ s.walk ≠ [] ∧
      (∀ t ∈ s.walk, ∀ l ∈ exitSide t.piece, (t.crossing, l) ∈ inner) ∧
      ∀ i k, nextThickness s.walk θ i k ≠ 0 → stateTable (s.state i) k ≠ 0) ∧
    IsProgram next inner P (nextThickness s.walk θ)

/-- Programs are decided. -/
def decidableIsProgram [Fintype ι] (next : ι × Bool → ι × Bool) (inner : List (ι × Bool)) :
    ∀ P θ, Decidable (IsProgram next inner P θ)
  | [], _ => .isTrue trivial
  | s :: P, θ =>
    have := decidableIsProgram next inner P (nextThickness s.walk θ)
    inferInstanceAs (Decidable (_ ∧ _))

instance [Fintype ι] (next : ι × Bool → ι × Bool) (inner : List (ι × Bool))
    (P : List (ChainStep ι)) (θ : ι → Fin 8 → ℕ) : Decidable (IsProgram next inner P θ) :=
  decidableIsProgram next inner P θ

section Pigments

variable {C C' : Type*} [DecidableEq C] [DecidableEq C']

/-- The pigments after the first `l` walks, each moving one pigment. -/
def colourAt : List (ChainStep ι) → List C → (ι → Fin 8 → Finset C) → ℕ → ι → Fin 8 → Finset C
  | s :: P, a :: A, T, l + 1 => colourAt P A (shiftTable s.walk a T) l
  | _, _, T, _ => T

/-- Each pigment can be moved round its walk. -/
def CanShiftAll : List (ChainStep ι) → List C → (ι → Fin 8 → Finset C) → Prop
  | [], [], _ => True
  | s :: P, a :: A, T => CanShift s.walk a T ∧ CanShiftAll P A (shiftTable s.walk a T)
  | _, _, _ => False

/-- Moving pigments round a program is decided. -/
def decidableCanShiftAll [Fintype ι] :
    ∀ (P : List (ChainStep ι)) (A : List C) T, Decidable (CanShiftAll P A T)
  | [], [], _ => .isTrue trivial
  | [], _ :: _, _ => .isFalse id
  | _ :: _, [], _ => .isFalse id
  | s :: P, a :: A, T =>
    have := decidableCanShiftAll P A (shiftTable s.walk a T)
    inferInstanceAs (Decidable (_ ∧ _))

instance [Fintype ι] (P : List (ChainStep ι)) (A : List C) (T : ι → Fin 8 → Finset C) :
    Decidable (CanShiftAll P A T) :=
  decidableCanShiftAll P A T

/-- Renamed pigments move alike. -/
theorem colourAt_image {f : C → C'} (hf : Function.Injective f) :
    ∀ (P : List (ChainStep ι)) (A : List C) (T : ι → Fin 8 → Finset C) (l : ℕ),
      colourAt P (A.map f) (fun i k => (T i k).image f) l =
        fun i k => (colourAt P A T l i k).image f
  | [], _, _, _ => by simp [colourAt]
  | _ :: _, [], _, _ => by simp [colourAt]
  | _ :: _, _ :: _, _, 0 => by simp [colourAt]
  | s :: P, a :: A, T, l + 1 => by
    have e : shiftTable s.walk (f a) (fun i k => (T i k).image f) =
        fun i k => (shiftTable s.walk a T i k).image f :=
      funext fun i => funext fun k => shiftTable_image s.walk hf a T i k
    simp only [List.map_cons, colourAt, e]
    exact colourAt_image hf P A _ l

/-- Renamed pigments can be moved alike. -/
theorem canShiftAll_image {f : C → C'} (hf : Function.Injective f) :
    ∀ (P : List (ChainStep ι)) (A : List C) (T : ι → Fin 8 → Finset C),
      CanShiftAll P (A.map f) (fun i k => (T i k).image f) ↔ CanShiftAll P A T
  | [], [], _ => Iff.rfl
  | [], _ :: _, _ => Iff.rfl
  | _ :: _, [], _ => Iff.rfl
  | s :: P, a :: A, T => by
    have e : shiftTable s.walk (f a) (fun i k => (T i k).image f) =
        fun i k => (shiftTable s.walk a T i k).image f :=
      funext fun i => funext fun k => shiftTable_image s.walk hf a T i k
    simp only [List.map_cons, CanShiftAll, canShift_image s.walk hf, e,
      canShiftAll_image hf P A]

/-- Pigments moved round walks that run against some pieces are among the renamed ones. -/
theorem exists_map_of_canShiftAll {f : C → C'} (hf : Function.Injective f) :
    ∀ (P : List (ChainStep ι)), (∀ s ∈ P, ∃ i k, flow s.walk i k = -1) →
    ∀ (A : List C') (T : ι → Fin 8 → Finset C),
      CanShiftAll P A (fun i k => (T i k).image f) → ∃ A₀ : List C, A = A₀.map f
  | [], _, [], _, _ => ⟨[], rfl⟩
  | [], _, _ :: _, _, h => h.elim
  | _ :: _, _, [], _, h => h.elim
  | s :: P, hP, a :: A, T, ⟨h, h'⟩ => by
    obtain ⟨i, k, hik⟩ := hP s List.mem_cons_self
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.1 ((h i k).2 hik)
    rw [funext fun i => funext fun k => shiftTable_image s.walk hf a₀ T i k] at h'
    obtain ⟨A₀, rfl⟩ :=
      exists_map_of_canShiftAll hf P (fun t ht => hP t (List.mem_cons_of_mem s ht)) A _ h'
    exact ⟨a₀ :: A₀, rfl⟩

end Pigments

section Surfaces

variable {N N' : ℕ}

/-- Twice the Euler characteristic of the surfaces of a pigment in the steps of a program. -/
def monoSum : List (ChainStep ι) → List (Fin N) → (ι → Fin 8 → Finset (Fin N)) → Fin N → ℤ
  | s :: P, a :: A, T, i =>
    (if i = a then 2 - (cyclicChanges (s.walk.map (pigmentTurn T i)) : ℤ) else 0) +
      monoSum P A (shiftTable s.walk a T) i
  | _, _, _, _ => 0

/-- Twice the Euler characteristic of the surfaces of two pigments in the steps of a program. -/
def biSum : List (ChainStep ι) → List (Fin N) → (ι → Fin 8 → Finset (Fin N)) → Fin N → Fin N → ℤ
  | s :: P, a :: A, T, i, j =>
    (if i = a ↔ j = a then 0 else
      2 - (cyclicChanges (s.walk.map fun t => pigmentTurn T i t - pigmentTurn T j t) : ℤ)) +
      biSum P A (shiftTable s.walk a T) i j
  | _, _, _, _, _ => 0

variable {f : Fin N → Fin N'} (hf : Function.Injective f)

include hf

/-- Renamed pigments have the same surfaces. -/
theorem monoSum_image : ∀ (P : List (ChainStep ι)) (A : List (Fin N))
    (T : ι → Fin 8 → Finset (Fin N)) (i : Fin N),
    monoSum P (A.map f) (fun i k => (T i k).image f) (f i) = monoSum P A T i
  | [], _, _, _ => by simp [monoSum]
  | _ :: _, [], _, _ => rfl
  | s :: P, a :: A, T, i => by
    have e : shiftTable s.walk (f a) (fun i k => (T i k).image f) =
        fun i k => (shiftTable s.walk a T i k).image f :=
      funext fun i => funext fun k => shiftTable_image s.walk hf a T i k
    have ht : pigmentTurn (fun i k => (T i k).image f) (f i) = pigmentTurn T i := funext fun t => by
      simp [pigmentTurn, hf.eq_iff]
    simp only [List.map_cons, monoSum, e, monoSum_image P A, hf.eq_iff, ht]

/-- A pigment that is not renamed has no surfaces. -/
theorem monoSum_of_notMem_range : ∀ (P : List (ChainStep ι)) (A : List (Fin N))
    (T : ι → Fin 8 → Finset (Fin N)) {i : Fin N'}, i ∉ Set.range f →
    monoSum P (A.map f) (fun i k => (T i k).image f) i = 0
  | [], _, _, _, _ => by simp [monoSum]
  | _ :: _, [], _, _, _ => rfl
  | s :: P, a :: A, T, i, hi => by
    have e : shiftTable s.walk (f a) (fun i k => (T i k).image f) =
        fun i k => (shiftTable s.walk a T i k).image f :=
      funext fun i => funext fun k => shiftTable_image s.walk hf a T i k
    simp only [List.map_cons, monoSum, e, monoSum_of_notMem_range P A _ hi,
      if_neg fun h : i = f a => hi ⟨a, h.symm⟩, add_zero]

/-- Renamed pairs have the same surfaces. -/
theorem biSum_image : ∀ (P : List (ChainStep ι)) (A : List (Fin N))
    (T : ι → Fin 8 → Finset (Fin N)) (i j : Fin N),
    biSum P (A.map f) (fun i k => (T i k).image f) (f i) (f j) = biSum P A T i j
  | [], _, _, _, _ => by simp [biSum]
  | _ :: _, [], _, _, _ => rfl
  | s :: P, a :: A, T, i, j => by
    have e : shiftTable s.walk (f a) (fun i k => (T i k).image f) =
        fun i k => (shiftTable s.walk a T i k).image f :=
      funext fun i => funext fun k => shiftTable_image s.walk hf a T i k
    have ht : ∀ i, pigmentTurn (fun i k => (T i k).image f) (f i) = pigmentTurn T i := fun i =>
      funext fun t => by simp [pigmentTurn, hf.eq_iff]
    simp only [List.map_cons, biSum, e, biSum_image P A, hf.eq_iff, ht]

/-- A pigment with one that is not renamed has the surfaces of the one. -/
theorem biSum_of_notMem_range : ∀ (P : List (ChainStep ι)) (A : List (Fin N))
    (T : ι → Fin 8 → Finset (Fin N)) (i : Fin N') {j : Fin N'}, j ∉ Set.range f →
    biSum P (A.map f) (fun i k => (T i k).image f) i j =
      monoSum P (A.map f) (fun i k => (T i k).image f) i
  | [], _, _, _, _, _ => by simp [biSum, monoSum]
  | _ :: _, [], _, _, _, _ => rfl
  | s :: P, a :: A, T, i, j, hj => by
    have e : shiftTable s.walk (f a) (fun i k => (T i k).image f) =
        fun i k => (shiftTable s.walk a T i k).image f :=
      funext fun i => funext fun k => shiftTable_image s.walk hf a T i k
    have hja : ¬ j = f a := fun h => hj ⟨a, h.symm⟩
    have h0 : ∀ t, pigmentTurn (fun i k => (T i k).image f) j t = 0 := fun t => by
      have : j ∉ (T t.crossing t.piece).image f := fun h => hj (by
        obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
        exact ⟨b, hb⟩)
      simp [pigmentTurn, this]
    simp only [List.map_cons, biSum, monoSum, e, biSum_of_notMem_range P A _ i hj, h0, sub_zero,
      iff_false, hja, ite_not]

end Surfaces

end ChainStep

end GlFoam
