import Canon.HigherCat.NFold

/-!
# n-uple and n-fold Segal spaces

* `isCompleteNFoldSegal_succ_iff_atFirstIndex`: the iterative form of completeness.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open HigherCat

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### The diagrams of the tests -/

/-! ### Constant diagrams -/

/-! ### No directions, and the levels -/

/-- With at least one direction, the levels of an n-fold Segal space that satisfies the
completeness condition in every direction are Kan complexes: the clause on the levels only
matters when there is no direction. -/
theorem isCompleteNFoldSegal_succ_iff {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsCompleteNFoldSegal X ↔ IsNFoldSegal X ∧ ∀ i, SatisfiesCSS X i := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun k => ?_, h.2⟩⟩
  have hK := (h.2 (Fin.last n) k).1.1 (k (Fin.last n)).len
  have e : (sliceFunctor (Fin.last n) (zeroAfter (Fin.last n) k)).obj
      ⦋(k (Fin.last n)).len⦌ = k := by
    funext j
    by_cases hj : j = Fin.last n
    · subst hj
      simp [sliceFunctor, Functor.pi']
    · simp [sliceFunctor, Functor.pi', zeroAfter, hj, (Fin.le_last j).not_gt]
  exact e ▸ hK

/-! ### One direction -/

/-! ### Two directions -/

/-! ### The iterative form

An (n+1)-uple simplicial space `X` is a simplicial object `a ↦ (k ↦ X_{a, k})` in n-uple
simplicial spaces. The three conditions for `X` are expressed through the Segal condition in the
first direction and the conditions for the n-uple simplicial spaces `k ↦ X_{a, k}`; together
with the case without directions this determines them for every `n`.
-/

section Iterative

variable {n : ℕ}

/-- The functor putting a fixed simplex `a` in front of a multi-index. -/
def frontIndex (a : SimplexCategory) :
    (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) :=
  Functor.pi' (Fin.cases ((Functor.const _).obj a)
    fun j => Pi.eval (fun _ : Fin n => SimplexCategory) j)

/-- The functor forgetting the first entry of a multi-index. -/
def dropFirstIndex : (Fin (n + 1) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ

/-- The n-uple simplicial space `k ↦ X_{a, k}` of an (n+1)-uple simplicial space `X`. -/
def atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory) :
    NUpleSimplicialSpace.{u} n :=
  (frontIndex a).op ⋙ X

/-- Inserting a simplex at place `j` and then putting `a` in front is inserting it at place
`j + 1` of the multi-index with `a` in front. -/
theorem sliceFunctor_comp_frontIndex (j : Fin n) (k : Fin n → SimplexCategory)
    (a : SimplexCategory) :
    sliceFunctor j k ⋙ frontIndex a = sliceFunctor j.succ (Fin.cons a k) := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · show sliceFunctor j k ⋙ (Functor.const _).obj a =
      if (0 : Fin (n + 1)) = j.succ then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj a
    rw [if_neg (Fin.succ_ne_zero j).symm]
    rfl
  · show (if i = j then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (k i)) =
      if i.succ = j.succ then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k i)
    simp only [Fin.succ_inj]

/-- Freezing at place `j` and then putting `a` in front is putting `a` in front and then
freezing at place `j + 1`. -/
theorem freezeFunctor_comp_frontIndex (j : Fin n) (k : Fin n → SimplexCategory)
    (a : SimplexCategory) :
    freezeFunctor j k ⋙ frontIndex a = frontIndex a ⋙ freezeFunctor j.succ (Fin.cons a k) := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · show freezeFunctor j k ⋙ (Functor.const _).obj a =
      frontIndex a ⋙ (if (0 : Fin (n + 1)) < j.succ then (Functor.const _).obj a
        else if (0 : Fin (n + 1)) = j.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0)
    rw [if_pos (Fin.succ_pos j)]
    rfl
  · show (if i < j then (Functor.const _).obj (k i)
        else if i = j then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin n => SimplexCategory) i) =
      frontIndex a ⋙ (if i.succ < j.succ then (Functor.const _).obj (k i)
        else if i.succ = j.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i.succ)
    simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
    split_ifs <;> rfl

/-- Freezing at the first place forgets the first entry and puts `⦋0⦌` in front. -/
theorem freezeFunctor_zero (k : Fin (n + 1) → SimplexCategory) :
    freezeFunctor 0 k = dropFirstIndex ⋙ frontIndex ⦋0⦌ := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · show (if (0 : Fin (n + 1)) < 0 then (Functor.const _).obj (k 0)
        else if (0 : Fin (n + 1)) = 0 then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0) =
      dropFirstIndex ⋙ (Functor.const _).obj ⦋0⦌
    rw [if_neg (lt_irrefl _), if_pos rfl]
    rfl
  · show (if i.succ < 0 then (Functor.const _).obj (k i.succ)
        else if i.succ = 0 then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i.succ) = _
    rw [if_neg (Fin.not_lt_zero _), if_neg (Fin.succ_ne_zero i)]
    rfl

/-- Freezing at place `j + 1` is forgetting the first entry, freezing at place `j`, and
putting the fixed first entry back in front. -/
theorem freezeFunctor_succ (j : Fin n) (k : Fin (n + 1) → SimplexCategory) :
    freezeFunctor j.succ k =
      dropFirstIndex ⋙ freezeFunctor j (fun i => k i.succ) ⋙ frontIndex (k 0) := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · show (if (0 : Fin (n + 1)) < j.succ then (Functor.const _).obj (k 0)
        else if (0 : Fin (n + 1)) = j.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0) =
      (dropFirstIndex ⋙ freezeFunctor j fun i => k i.succ) ⋙ (Functor.const _).obj (k 0)
    rw [if_pos (Fin.succ_pos j)]
    rfl
  · show (if i.succ < j.succ then (Functor.const _).obj (k i.succ)
        else if i.succ = j.succ then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i.succ) =
      dropFirstIndex ⋙ (if i < j then (Functor.const _).obj (k i.succ)
        else if i = j then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin n => SimplexCategory) i)
    simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
    split_ifs <;> rfl

/-- The slices of `k ↦ X_{a, k}` are the slices of `X` in the later directions. -/
theorem slice_atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory)
    (j : Fin n) (k : Fin n → SimplexCategory) :
    (atFirstIndex X a).slice j k = X.slice j.succ (Fin.cons a k) := by
  show (sliceFunctor j k ⋙ frontIndex a).op ⋙ X = _
  rw [sliceFunctor_comp_frontIndex]
  rfl

/-- Freezing indices of `k ↦ X_{a, k}` is freezing indices of `X` behind the first one. -/
theorem freeze_atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory)
    (j : Fin n) (k : Fin n → SimplexCategory) :
    (freezeFunctor j k).op ⋙ atFirstIndex X a =
      (frontIndex a).op ⋙ (freezeFunctor j.succ (Fin.cons a k)).op ⋙ X := by
  show (freezeFunctor j k ⋙ frontIndex a).op ⋙ X = _
  rw [freezeFunctor_comp_frontIndex]
  rfl

/-- Freezing the first index of `X` at `0` gives `k ↦ X_{0, k}`, the first index ignored. -/
theorem freeze_zero_comp (X : NUpleSimplicialSpace.{u} (n + 1))
    (k : Fin (n + 1) → SimplexCategory) :
    (freezeFunctor 0 k).op ⋙ X = dropFirstIndex.op ⋙ atFirstIndex X ⦋0⦌ := by
  rw [freezeFunctor_zero]
  rfl

/-- Freezing a later index of `X` is freezing an index of `k ↦ X_{a, k}`. -/
theorem freeze_succ_comp (X : NUpleSimplicialSpace.{u} (n + 1)) (j : Fin n)
    (k : Fin (n + 1) → SimplexCategory) :
    (freezeFunctor j.succ k).op ⋙ X =
      dropFirstIndex.op ⋙ (freezeFunctor j fun i => k i.succ).op ⋙ atFirstIndex X (k 0) := by
  rw [freezeFunctor_succ]
  rfl

/-- A diagram is essentially constant exactly when all its structure maps are weak homotopy
equivalences. -/
theorem isEssentiallyConstant_iff_forall_map (Z : NUpleSimplicialSpace.{u} n) :
    IsEssentiallyConstant Z ↔
      ∀ {k l : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ l), IsWeakEquivalence (Z.map f) := by
  refine ⟨fun h k l f => ?_, fun h k => h _⟩
  have e : (toZero k.unop).op ≫ f = (toZero l.unop).op :=
    Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
  have hl := h l.unop
  rw [← e, Z.map_comp] at hl
  exact IsWeakEquivalence.of_comp_left (h k.unop) hl

/-- Reindexing an essentially constant diagram along any functor of multi-indices gives an
essentially constant diagram. -/
theorem IsEssentiallyConstant.comp {m : ℕ} {Z : NUpleSimplicialSpace.{u} n}
    (h : IsEssentiallyConstant Z) (G : (Fin m → SimplexCategory) ⥤ (Fin n → SimplexCategory)) :
    IsEssentiallyConstant (G.op ⋙ Z) :=
  (isEssentiallyConstant_iff_forall_map _).2 fun f =>
    (isEssentiallyConstant_iff_forall_map Z).1 h (G.op.map f)

/-- The iterative form of the n-uple Segal condition: an (n+1)-uple simplicial space `X` is an
(n+1)-uple Segal space exactly when it satisfies the Segal condition in its first direction and
every `k ↦ X_{a, k}` is an n-uple Segal space. -/
theorem isNUpleSegal_succ_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsNUpleSegal X ↔
      (∀ k : Fin (n + 1) → SimplexCategory, IsSegalSpace (X.slice 0 k)) ∧
        ∀ a : SimplexCategory, IsNUpleSegal (atFirstIndex X a) := by
  constructor
  · intro h
    refine ⟨h 0, fun a j k => ?_⟩
    rw [slice_atFirstIndex]
    exact h j.succ (Fin.cons a k)
  · rintro ⟨h0, hs⟩ i k
    refine Fin.cases (h0 k) (fun j => ?_) i
    have := hs (k 0) j (fun i => k i.succ)
    rw [slice_atFirstIndex] at this
    have e : (Fin.cons (k 0) fun i => k i.succ : Fin (n + 1) → SimplexCategory) = k :=
      Fin.cons_self_tail k
    rwa [e] at this

/-- The iterative form of the n-fold Segal condition: an (n+1)-uple simplicial space `X` is an
(n+1)-fold Segal space exactly when it satisfies the Segal condition in its first direction,
every `k ↦ X_{a, k}` is an n-fold Segal space, and `k ↦ X_{0, k}` is essentially constant. -/
theorem isNFoldSegal_succ_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsNFoldSegal X ↔
      (∀ k : Fin (n + 1) → SimplexCategory, IsSegalSpace (X.slice 0 k)) ∧
        (∀ a : SimplexCategory, IsNFoldSegal (atFirstIndex X a)) ∧
        IsEssentiallyConstant (atFirstIndex X ⦋0⦌) := by
  constructor
  · rintro ⟨hS, hG⟩
    have hS' := (isNUpleSegal_succ_iff X).1 hS
    refine ⟨hS'.1, fun a => ⟨hS'.2 a, fun j k => ?_⟩, ?_⟩
    · rw [freeze_atFirstIndex]
      exact (hG j.succ (Fin.cons a k)).comp (frontIndex a)
    · have := (hG 0 (zeroIndex (n + 1))).comp (frontIndex ⦋0⦌)
      rw [freeze_zero_comp] at this
      exact this
  · rintro ⟨h0, hs, hc⟩
    refine ⟨(isNUpleSegal_succ_iff X).2 ⟨h0, fun a => (hs a).1⟩, fun i k => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [freeze_zero_comp]
      exact hc.comp dropFirstIndex
    · rw [freeze_succ_comp]
      exact ((hs (k 0)).2 j fun i => k i.succ).comp dropFirstIndex

/-- Cutting a multi-index off behind a later place does not touch its first entry. -/
theorem zeroAfter_succ_cons (j : Fin n) (a : SimplexCategory) (k : Fin n → SimplexCategory) :
    zeroAfter j.succ (Fin.cons a k : Fin (n + 1) → SimplexCategory) =
      Fin.cons a (zeroAfter j k) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [zeroAfter]
  · simp [zeroAfter, Fin.succ_lt_succ_iff]

/-- The slice in the first direction at a multi-index cut off behind the first place is the
slice at the zero multi-index. -/
theorem slice_zero_zeroAfter (X : NUpleSimplicialSpace.{u} (n + 1))
    (k : Fin (n + 1) → SimplexCategory) :
    X.slice 0 (zeroAfter 0 k) = X.slice 0 (zeroIndex (n + 1)) := by
  have e : sliceFunctor 0 (zeroAfter 0 k) = sliceFunctor 0 (zeroIndex (n + 1)) := by
    refine Functor.pi_ext _ _ fun i => ?_
    refine Fin.cases rfl (fun i => ?_) i
    show (if i.succ = 0 then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (zeroAfter 0 k i.succ)) =
      if i.succ = 0 then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj ⦋0⦌
    rw [if_neg (Fin.succ_ne_zero i), if_neg (Fin.succ_ne_zero i)]
    simp [zeroAfter]
  show (sliceFunctor 0 (zeroAfter 0 k)).op ⋙ X = _
  rw [e]
  rfl

/-- The iterative form of completeness: an (n+1)-fold Segal space `X` is complete exactly when
every `k ↦ X_{a, k}` is a complete n-fold Segal space and the simplicial space
`a ↦ X_{a, 0, …, 0}` is a complete Segal space. -/
theorem isCompleteNFoldSegal_succ_iff_atFirstIndex (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsCompleteNFoldSegal X ↔
      IsNFoldSegal X ∧ (∀ a : SimplexCategory, IsCompleteNFoldSegal (atFirstIndex X a)) ∧
        IsCompleteSegalSpace (X.slice 0 fun _ => ⦋0⦌) := by
  constructor
  · rintro ⟨hF, hK, hC⟩
    refine ⟨hF, fun a => ⟨((isNFoldSegal_succ_iff X).1 hF).2.1 a, fun k => hK _, fun j k => ?_⟩,
      ?_⟩
    · rw [slice_atFirstIndex, ← zeroAfter_succ_cons]
      exact hC j.succ (Fin.cons a k)
    · rw [← slice_zero_zeroAfter X (zeroIndex (n + 1))]
      exact hC 0 _
  · rintro ⟨hF, hA, h0⟩
    refine (isCompleteNFoldSegal_succ_iff X).2 ⟨hF, fun i k => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [slice_zero_zeroAfter]
      exact h0
    · have := (hA (k 0)).2.2 j (fun i => k i.succ)
      rw [slice_atFirstIndex, ← zeroAfter_succ_cons] at this
      have e : (Fin.cons (k 0) fun i => k i.succ : Fin (n + 1) → SimplexCategory) = k :=
        Fin.cons_self_tail k
      rwa [e] at this

end Iterative

end HigherCat

namespace HigherCat

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### Globularity above every earlier index -/

end HigherCat

end FurtherTheory.FusionLoops
