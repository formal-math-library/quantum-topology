import Canon.Lemmas.InfinityCat.NerveChainInsertion
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat

/-!
# Inserting reflections into the chains of a category

Let `Z` be a class of objects of a category `E` such that every object outside `Z` has an arrow
to `Z` through which all its arrows to `Z` factor uniquely.  A chain whose last outside object is
not the last object leaves that object by an arrow to `Z`; inserting the reflection there pairs
the chains in which this arrow is not the reflection with those in which it is.  So the inclusion
of a simplicial subset that contains the chains in `Z` and the chains ending outside, and is
closed under this insertion, is inner anodyne.

## Main definitions and results

* `InfinityCat.Reflective.HasReflections`: the hypothesis on `Z`.
* `InfinityCat.Reflective.IsReflectClosed`: the condition on a pair of simplicial subsets.
* `InfinityCat.Reflective.innerAnodyneExtensions_base`: the inclusion is inner anodyne.
-/

universe v u

open CategoryTheory Simplicial SimplexCategory SSet Opposite
open InfinityCat.NerveChain

namespace InfinityCat.Reflective

variable {E : Type u} [Category.{v} E] {Z : E → Prop} {d : ℕ}

/-- The arrow `f` is a reflection into `Z`: its target lies in `Z`, and every arrow from its source
to an object of `Z` factors uniquely through it. -/
structure IsReflection (Z : E → Prop) {e z : E} (f : e ⟶ z) : Prop where
  /-- the target lies in `Z` -/
  mem : Z z
  /-- arrows to `Z` factor uniquely -/
  existsUnique : ∀ {z' : E}, Z z' → ∀ g : e ⟶ z', ∃! k : z ⟶ z', f ≫ k = g

/-- Every object outside `Z` has a reflection into `Z`. -/
def HasReflections (Z : E → Prop) : Prop :=
  ∀ e : E, ¬ Z e → ∃ (z : E) (f : e ⟶ z), IsReflection Z f

/-- The chosen reflection of an object outside `Z`. -/
noncomputable def HasReflections.arrow (h : HasReflections Z) (e : E) (he : ¬ Z e) :
    e ⟶ (h e he).choose :=
  (h e he).choose_spec.choose

theorem HasReflections.isReflection (h : HasReflections Z) (e : E) (he : ¬ Z e) :
    IsReflection Z (h.arrow e he) :=
  (h e he).choose_spec.choose_spec

/-- The position `b` is the last one with an outside object. -/
def IsLastOutside (Z : E → Prop) (x : ComposableArrows E d) (b : Fin (d + 1)) : Prop :=
  ¬ Z (x.obj b) ∧ ∀ i, b < i → Z (x.obj i)

variable (hZ : HasReflections Z)

/-- The arrow after the last outside object is the chosen reflection. -/
def IsReflected (x : ComposableArrows E d) (b : Fin d) : Prop :=
  ∃ h : IsLastOutside Z x b.castSucc,
    arr x b.castSucc b.succ b.castSucc_le_succ = Arrow.mk (hZ.arrow _ h.1)

variable {hZ}

/-- Equal sources have equal chosen reflections. -/
theorem arrow_congr {e e' : E} (he : e = e') (h : ¬ Z e) (h' : ¬ Z e') :
    Arrow.mk (hZ.arrow e h) = Arrow.mk (hZ.arrow e' h') := by
  subst he; rfl

/-- Two factorisations through the chosen reflection of an arrow to `Z` have the same second
arrow. -/
theorem eq_of_comp_eq {a b c a' b' c' : E} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (ha : ¬ Z a) (ha' : ¬ Z a') (hc : Z c) (hf : Arrow.mk f = Arrow.mk (hZ.arrow a ha))
    (hf' : Arrow.mk f' = Arrow.mk (hZ.arrow a' ha'))
    (h : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g')) : Arrow.mk g = Arrow.mk g' := by
  obtain rfl : a = a' := congrArg Comma.left h
  obtain rfl : c = c' := congrArg Comma.right h
  obtain rfl : b = _ := congrArg Comma.right hf
  obtain rfl : b' = _ := congrArg Comma.right hf'
  obtain rfl := Arrow.mk_injective _ _ hf
  obtain rfl := Arrow.mk_injective _ _ hf'
  exact congrArg Arrow.mk
    (((hZ.isReflection a ha).existsUnique hc _).unique (Arrow.mk_injective _ _ h) rfl)

/-- An arrow that composes with a chosen reflection to that reflection is an identity. -/
theorem eq_id_of_comp_eq {a b c : E} {f : a ⟶ b} {g : b ⟶ c} (ha : ¬ Z a)
    (hf : Arrow.mk f = Arrow.mk (hZ.arrow a ha))
    (h : Arrow.mk (f ≫ g) = Arrow.mk (hZ.arrow a ha)) : Arrow.mk g = Arrow.mk (𝟙 b) := by
  have e : c = _ := congrArg Comma.right h
  refine eq_of_comp_eq ha ha ?_ hf hf (by rw [Category.comp_id, h, hf])
  rw [e]; exact (hZ.isReflection a ha).mem

variable {x : ComposableArrows E d} {b b' : Fin (d + 1)}

/-- The last outside position is unique. -/
theorem IsLastOutside.eq (h : IsLastOutside Z x b) (h' : IsLastOutside Z x b') : b = b' :=
  le_antisymm (le_of_not_gt fun hlt ↦ h.1 (h'.2 _ hlt)) (le_of_not_gt fun hlt ↦ h'.1 (h.2 _ hlt))

/-- A chain with an outside object has a last one. -/
theorem exists_isLastOutside {i : Fin (d + 1)} (hi : ¬ Z (x.obj i)) :
    ∃ b, i ≤ b ∧ IsLastOutside Z x b := by
  classical
  let s := Finset.univ.filter fun j ↦ ¬ Z (x.obj j)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨s.max' hs, s.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
    (Finset.mem_filter.1 (s.max'_mem hs)).2, fun c hc ↦ ?_⟩
  by_contra hY
  exact not_lt.2 (s.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_univ c, hY⟩)) hc

variable (hZ) in
/-- A pair of simplicial subsets `R ≤ T` such that `R` has the chains of `T` in `Z` and the chains
of `T` ending outside, and both are closed under inserting the reflection after the last outside
object. -/
structure IsReflectClosed (R T : (nerve E).Subcomplex) : Prop where
  /-- `R` is contained in `T` -/
  le : R ≤ T
  /-- `R` has the chains of `T` in `Z` -/
  mem_of_forall : ∀ {n : ℕ} (x : ComposableArrows E n),
    (x : (nerve E) _⦋n⦌) ∈ T.obj (op ⦋n⦌) → (∀ i, Z (x.obj i)) →
      (x : (nerve E) _⦋n⦌) ∈ R.obj (op ⦋n⦌)
  /-- `R` has the chains of `T` ending outside -/
  mem_of_last : ∀ {n : ℕ} (x : ComposableArrows E n),
    (x : (nerve E) _⦋n⦌) ∈ T.obj (op ⦋n⦌) → ¬ Z (x.obj (Fin.last n)) →
      (x : (nerve E) _⦋n⦌) ∈ R.obj (op ⦋n⦌)
  /-- `T` is closed under inserting reflections -/
  mem_ambient_of_face : ∀ {n : ℕ} (y : ComposableArrows E (n + 1)) (b : Fin (n + 1)),
    IsReflected hZ y b → (nerve E).δ b.succ y ∈ T.obj (op ⦋n⦌) →
      (y : (nerve E) _⦋n + 1⦌) ∈ T.obj (op ⦋n + 1⦌)
  /-- `R` is closed under inserting reflections -/
  mem_of_face : ∀ {n : ℕ} (y : ComposableArrows E (n + 1)) (b : Fin (n + 1)),
    IsReflected hZ y b → (nerve E).δ b.succ y ∈ R.obj (op ⦋n⦌) →
      (y : (nerve E) _⦋n + 1⦌) ∈ R.obj (op ⦋n + 1⦌)

variable {R T : (nerve E).Subcomplex}

/-- `R` as a simplicial subset of `T`. -/
abbrev base (R T : (nerve E).Subcomplex) : (T : SSet.{max u v}).Subcomplex := R.preimage T.ι

variable (hZ) in
/-- A nondegenerate chain of `T` outside `R` whose arrow after the last outside object is the
reflection. -/
structure Cell (R T : (nerve E).Subcomplex) where
  /-- the dimension less two -/
  n : ℕ
  /-- the chain -/
  chain : (T : SSet.{max u v}) _⦋n + 2⦌
  /-- the last outside position -/
  b : Fin (n + 1)
  nonDegenerate : chain.1 ∈ (nerve E).nonDegenerate (n + 2)
  notMem : chain.1 ∉ R.obj (op ⦋n + 2⦌)
  isReflected : IsReflected hZ (chain.1 : ComposableArrows E (n + 2)) b.castSucc

namespace Cell

variable (s : Cell hZ R T)

/-- The chain as composable arrows. -/
abbrev arrows : ComposableArrows E (s.n + 2) := s.chain.1

/-- The face without the reflection. -/
abbrev faceArrows : ComposableArrows E (s.n + 1) :=
  (nerve E).δ s.b.succ.castSucc s.chain.1

theorem succAbove_castSucc : s.b.succ.castSucc.succAbove s.b.castSucc = s.b.castSucc.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])

theorem succAbove_succ : s.b.succ.castSucc.succAbove s.b.succ = s.b.succ.succ :=
  Fin.succAbove_of_le_castSucc _ _ le_rfl

/-- The last outside position of the face. -/
theorem faceArrows_isLastOutside : IsLastOutside Z s.faceArrows s.b.castSucc := by
  obtain ⟨h, -⟩ := s.isReflected
  refine ⟨?_, fun i hi ↦ h.2 _ ?_⟩
  · change ¬ Z (s.arrows.obj (s.b.succ.castSucc.succAbove s.b.castSucc))
    rw [s.succAbove_castSucc]; exact h.1
  · rw [← s.succAbove_castSucc]
    exact Fin.succAbove_lt_succAbove_iff.2 hi

/-- The two arrows around the reflection compose to the arrow of the face. -/
theorem arr_faceArrows :
    arr s.faceArrows s.b.castSucc s.b.succ s.b.castSucc_le_succ =
      Arrow.mk (s.arrows.map (homOfLE (Fin.castSucc_le_succ s.b.castSucc)) ≫
        eqToHom (congrArg s.arrows.obj (Fin.succ_castSucc s.b)) ≫
          s.arrows.map (homOfLE (Fin.castSucc_le_succ s.b.succ))) := by
  refine ((arr_δ s.arrows _ _ _ s.b.castSucc_le_succ).trans
    ((arr_congr s.arrows s.succAbove_castSucc s.succAbove_succ _ ?_).trans
      (arr_eq_comp s.arrows (Fin.castSucc_le_succ s.b.castSucc)
        ((Fin.succ_castSucc s.b).le.trans (Fin.castSucc_le_succ s.b.succ))))).trans ?_
  · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
  · refine congrArg (fun k ↦ Arrow.mk (_ ≫ k)) ?_
    rw [← eqToHom_map s.arrows (Fin.succ_castSucc s.b), ← Functor.map_comp]
    exact congrArg s.arrows.map (Subsingleton.elim _ _)

/-- The object two after the last outside one lies in `Z`. -/
theorem mem_succ_succ : Z (s.arrows.obj s.b.succ.succ) :=
  s.isReflected.fst.2 _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)

/-- The face is not reflected. -/
theorem not_isReflected_faceArrows : ¬ IsReflected hZ s.faceArrows s.b := fun ⟨h', e'⟩ ↦ by
  obtain ⟨h, e⟩ := s.isReflected
  have hobj : s.faceArrows.obj s.b.castSucc = s.arrows.obj s.b.castSucc.castSucc :=
    congrArg s.arrows.obj s.succAbove_castSucc
  have key := (s.arr_faceArrows.symm.trans e').trans (arrow_congr hobj h'.1 h.1)
  rw [← Category.assoc] at key
  have hu : Arrow.mk (s.arrows.map (homOfLE (Fin.castSucc_le_succ s.b.castSucc)) ≫
      eqToHom (congrArg s.arrows.obj (Fin.succ_castSucc s.b))) = Arrow.mk (hZ.arrow _ h.1) :=
    (Arrow.arrow_mk_comp_eqToHom _ _).trans e
  have hid := eq_id_of_comp_eq h.1 hu key
  exact (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 s.nonDegenerate
    ((NerveChain.mem_degenerate_iff _).2 ⟨s.b.succ, hid⟩)

/-- The face is nondegenerate. -/
theorem faceArrows_nonDegenerate :
    (s.faceArrows : (nerve E) _⦋s.n + 1⦌) ∈ (nerve E).nonDegenerate (s.n + 1) := by
  refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 fun h ↦ ?_
  obtain ⟨k, hk⟩ := (NerveChain.mem_degenerate_iff _).1 h
  have hlast := s.faceArrows_isLastOutside
  by_cases hkb : k = s.b
  · subst hkb
    have e : s.faceArrows.obj s.b.succ = s.faceArrows.obj s.b.castSucc := congrArg Comma.right hk
    exact hlast.1 (e ▸ hlast.2 _ Fin.castSucc_lt_succ)
  obtain ⟨k', e₁, e₂⟩ : ∃ k' : Fin (s.n + 2),
      s.b.succ.castSucc.succAbove k.castSucc = k'.castSucc ∧
        s.b.succ.castSucc.succAbove k.succ = k'.succ := by
    rcases lt_or_gt_of_ne hkb with hlt | hgt
    · refine ⟨k.castSucc, Fin.succAbove_of_castSucc_lt _ _ ?_, ?_⟩
      · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega)]
        exact (Fin.succ_castSucc k).symm
    · refine ⟨k.succ, ?_, Fin.succAbove_of_le_castSucc _ _ ?_⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ (by
          simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega)]
        exact Fin.succ_castSucc k
      · simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega
  refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 s.nonDegenerate
    ((NerveChain.mem_degenerate_iff _).2 ⟨k', ?_⟩)
  refine ((arr_congr s.arrows e₁ e₂ _ _).symm.trans hk).trans ?_
  exact congrArg (fun i ↦ Arrow.mk (𝟙 (s.arrows.obj i))) e₁

/-- A cell is determined by its chain. -/
theorem eq_of_chain {s s' : Cell hZ R T}
    (h : (S.mk s.chain : (T : SSet.{max u v}).S) = S.mk s'.chain) : s = s' := by
  obtain ⟨n, x, b, h₁, h₂, h₃⟩ := s
  obtain ⟨n', x', b', h₁', h₂', h₃'⟩ := s'
  obtain rfl : n = n' := by simpa using congrArg S.dim h
  obtain rfl : x = x' := eq_of_heq (congr_arg_heq S.simplex h)
  obtain rfl : b = b' := Fin.castSucc_injective _ (Fin.castSucc_injective _ (h₃.fst.eq h₃'.fst))
  rfl

/-- A cell is determined by its face. -/
theorem eq_of_face {s s' : Cell hZ R T}
    (h : (S.mk ((T : SSet.{max u v}).δ s.b.succ.castSucc s.chain) : (T : SSet.{max u v}).S) =
      S.mk ((T : SSet.{max u v}).δ s'.b.succ.castSucc s'.chain)) : s = s' := by
  refine eq_of_chain ?_
  have hl := s.faceArrows_isLastOutside
  obtain ⟨n, x, b, h₁, h₂, h₃⟩ := s
  obtain ⟨n', x', b', h₁', h₂', h₃'⟩ := s'
  obtain rfl : n = n' := by simpa using congrArg S.dim h
  let s : Cell hZ R T := ⟨n, x, b, h₁, h₂, h₃⟩
  let s' : Cell hZ R T := ⟨n, x', b', h₁', h₂', h₃'⟩
  have hface : s.faceArrows = s'.faceArrows :=
    congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))
  obtain rfl : b = b' := Fin.castSucc_injective _
    ((hface ▸ hl : IsLastOutside Z s'.faceArrows b.castSucc).eq s'.faceArrows_isLastOutside)
  obtain ⟨g, e⟩ := h₃
  obtain ⟨g', e'⟩ := h₃'
  have hobj : s.arrows.obj b.castSucc.castSucc = s'.arrows.obj b.castSucc.castSucc := by
    rw [← s.succAbove_castSucc]
    exact congrArg (fun z : ComposableArrows E (n + 1) ↦ z.obj b.castSucc) hface
  refine congrArg S.mk (Subtype.ext (eq_of_face_eq b hface
    (e.trans ((arrow_congr hobj g.1 g'.1).trans e'.symm)) ?_))
  have key := (s.arr_faceArrows.symm.trans
    (congrArg (fun z : ComposableArrows E (n + 1) ↦ arr z b.castSucc b.succ b.castSucc_le_succ)
      hface)).trans s'.arr_faceArrows
  rw [← Category.assoc, ← Category.assoc] at key
  exact eq_of_comp_eq g.1 g'.1 s.mem_succ_succ ((Arrow.arrow_mk_comp_eqToHom _ _).trans e)
    ((Arrow.arrow_mk_comp_eqToHom _ _).trans e') key

/-- A cell is not the face of a cell. -/
theorem ne_face (s s' : Cell hZ R T) :
    (S.mk s.chain : (T : SSet.{max u v}).S) ≠
      S.mk ((T : SSet.{max u v}).δ s'.b.succ.castSucc s'.chain) := fun h ↦ by
  have hl := s'.faceArrows_isLastOutside
  have hf := s'.not_isReflected_faceArrows
  obtain ⟨n, x, b, h₁, h₂, h₃⟩ := s
  obtain ⟨n', x', b', h₁', h₂', h₃'⟩ := s'
  obtain rfl : n' = n + 1 := by
    have := congrArg S.dim h
    simp at this
    omega
  have hface : x.1 = (nerve E).δ b'.succ.castSucc x'.1 :=
    congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))
  dsimp only [faceArrows, arrows] at hl hf
  rw [← hface] at hl hf
  obtain rfl : b.castSucc = b' := Fin.castSucc_injective _ (h₃.fst.eq hl)
  exact hf h₃

/-- The face at the removed position is the only face equal to the face. -/
theorem eq_index (j : Fin (s.n + 3)) (h : (nerve E).δ j s.chain.1 = s.faceArrows) :
    j = s.b.succ.castSucc := by
  obtain ⟨hl, e⟩ := s.isReflected
  have hne : (j : ℕ) ≠ s.b + 1 → False := fun hne ↦ by
    have hv : ∀ i, s.arrows.obj (j.succAbove i) = s.faceArrows.obj i :=
      fun i => congrArg (fun z : ComposableArrows E (s.n + 1) => z.obj i) h
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h' := hv s.b.castSucc
      rw [Fin.succAbove_of_le_castSucc _ _ (by
        simp only [Fin.le_def, Fin.val_castSucc]; omega)] at h'
      exact s.faceArrows_isLastOutside.1 (h' ▸ hl.2 _ Fin.castSucc_lt_succ)
    · refine s.not_isReflected_faceArrows ⟨s.faceArrows_isLastOutside, ?_⟩
      refine ((congrArg (fun z : ComposableArrows E (s.n + 1) ↦
        arr z s.b.castSucc s.b.succ s.b.castSucc_le_succ) h).symm.trans ?_)
      refine (arr_δ s.arrows j _ _ s.b.castSucc_le_succ).trans
        ((arr_congr s.arrows (a' := s.b.castSucc.castSucc) (b' := s.b.castSucc.succ)
          (Fin.succAbove_of_castSucc_lt _ _ (by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega))
          ((Fin.succAbove_of_castSucc_lt _ _ (by
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).trans
              (Fin.succ_castSucc s.b).symm) _ (Fin.castSucc_le_succ _)).trans (e.trans ?_))
      exact arrow_congr (congrArg s.arrows.obj s.succAbove_castSucc).symm hl.1 _
  by_contra hj
  exact hne fun e' ↦ hj (Fin.ext (by simpa using e'))

end Cell

/-- A chain that is not reflected is the face of a cell. -/
theorem exists_cell (hR : IsReflectClosed hZ R T) {n : ℕ}
    (x : (T : SSet.{max u v}) _⦋n + 1⦌) (hnd : x.1 ∈ (nerve E).nonDegenerate (n + 1))
    (hx : x.1 ∉ R.obj (op ⦋n + 1⦌)) {a : Fin (n + 1)}
    (hl : IsLastOutside Z (x.1 : ComposableArrows E (n + 1)) a.castSucc)
    (hf : ¬ IsReflected hZ (x.1 : ComposableArrows E (n + 1)) a) :
    ∃ s : Cell hZ R T, S.mk x =
      (S.mk ((T : SSet.{max u v}).δ s.b.succ.castSucc s.chain) : (T : SSet.{max u v}).S) := by
  let c : ComposableArrows E (n + 1) := x.1
  have hr := hZ.isReflection _ hl.1
  have hca : Z (c.obj a.succ) := hl.2 _ Fin.castSucc_lt_succ
  obtain ⟨w, hw, -⟩ := hr.existsUnique hca (c.map (homOfLE a.castSucc_le_succ))
  obtain ⟨y, hy, hu, hw'⟩ := exists_insert c a (hZ.arrow _ hl.1) w hw
  have hy' : ∀ i, y.obj (a.succ.castSucc.succAbove i) = c.obj i := fun i =>
    congrArg (fun z : ComposableArrows _ (n + 1) => z.obj i) hy
  have hmid : Z (y.obj a.succ.castSucc) := by
    have e : y.obj a.succ.castSucc = _ := congrArg Comma.left hw'
    rw [e]; exact hr.mem
  have hsrc : y.obj a.castSucc.castSucc = c.obj a.castSucc := congrArg Comma.left hu
  have hlast : IsLastOutside Z y a.castSucc.castSucc := by
    refine ⟨hsrc.symm ▸ hl.1, fun i hi ↦ ?_⟩
    rcases Fin.eq_self_or_eq_succAbove a.succ.castSucc i with rfl | ⟨i, rfl⟩
    · exact hmid
    · rw [hy']
      refine hl.2 i ?_
      rwa [show a.castSucc.castSucc = a.succ.castSucc.succAbove a.castSucc from
        (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])).symm,
        Fin.succAbove_lt_succAbove_iff] at hi
  have hyr : IsReflected hZ y a.castSucc := ⟨hlast, hu.trans (arrow_congr hsrc.symm hl.1 _)⟩
  have hidx : a.castSucc.succ = a.succ.castSucc := Fin.succ_castSucc a
  have hyT : (y : (nerve E) _⦋n + 2⦌) ∈ T.obj (op ⦋n + 2⦌) := by
    refine hR.mem_ambient_of_face y a.castSucc hyr ?_
    rw [hidx, hy]
    exact x.2
  have hyR : (y : (nerve E) _⦋n + 2⦌) ∉ R.obj (op ⦋n + 2⦌) := fun h => hx
    ((congrArg (fun z : (nerve E) _⦋n + 1⦌ => z ∈ R.obj (op ⦋n + 1⦌)) hy).mp
      (R.map (SimplexCategory.δ a.succ.castSucc).op h))
  have hndy : (y : (nerve E) _⦋n + 2⦌) ∈ (nerve E).nonDegenerate (n + 2) := by
    refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 fun h => ?_
    obtain ⟨j, hj⟩ := (NerveChain.mem_degenerate_iff _).1 h
    have hndc := (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 hnd
    rcases lt_trichotomy (j : ℕ) a with h | h | h
    · refine hndc ((NerveChain.mem_degenerate_iff _).2 ⟨⟨j, by omega⟩, ?_⟩)
      let j' : Fin (n + 1) := ⟨j, by omega⟩
      have e₁ : a.succ.castSucc.succAbove j'.castSucc = j.castSucc :=
        (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, j']; omega)).trans (Fin.ext rfl)
      have e₂ : a.succ.castSucc.succAbove j'.succ = j.succ :=
        (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, j']; omega)).trans (Fin.ext rfl)
      refine ((congrArg (fun z : ComposableArrows _ (n + 1) =>
        arr z j'.castSucc j'.succ j'.castSucc_le_succ) hy).symm.trans
          ((arr_congr y e₁ e₂ _ _).trans hj)).trans ?_
      exact congrArg (fun X => Arrow.mk (𝟙 X)) ((congrArg y.obj e₁).symm.trans (hy' _))
    · obtain rfl : j = a.castSucc := Fin.ext h
      have e : y.obj a.castSucc.succ = y.obj a.castSucc.castSucc := congrArg Comma.right hj
      exact hlast.1 (e ▸ hlast.2 _ Fin.castSucc_lt_succ)
    · by_cases h' : (j : ℕ) = a + 1
      · obtain rfl : j = a.succ := Fin.ext (by simpa using h')
        refine hf ⟨hl, ?_⟩
        have hid : Arrow.mk w = Arrow.mk (𝟙 (y.obj a.succ.castSucc)) := hw'.symm.trans hj
        have e₁ : c.obj a.succ = _ :=
          (congrArg Comma.right hid :).trans (congrArg Comma.left hid :).symm
        change Arrow.mk (c.map (homOfLE a.castSucc_le_succ)) = _
        rw [← hw]
        refine (arrow_comp_congr (f' := hZ.arrow _ hl.1) (g' := 𝟙 _) rfl ?_).trans
          (congrArg Arrow.mk (Category.comp_id _))
        exact hid.trans (congrArg (fun X => Arrow.mk (𝟙 X)) (congrArg Comma.left hid :).symm)
      · refine hndc ((NerveChain.mem_degenerate_iff _).2 ⟨⟨j - 1, by omega⟩, ?_⟩)
        let j' : Fin (n + 1) := ⟨j - 1, by omega⟩
        have e₁ : a.succ.castSucc.succAbove j'.castSucc = j.castSucc :=
          (Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, j']; omega)).trans
            (Fin.ext (by simp [j']; omega))
        have e₂ : a.succ.castSucc.succAbove j'.succ = j.succ :=
          (Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, j']; omega)).trans
            (Fin.ext (by simp [j']; omega))
        refine ((congrArg (fun z : ComposableArrows _ (n + 1) =>
          arr z j'.castSucc j'.succ j'.castSucc_le_succ) hy).symm.trans
            ((arr_congr y e₁ e₂ _ _).trans hj)).trans ?_
        exact congrArg (fun X => Arrow.mk (𝟙 X)) ((congrArg y.obj e₁).symm.trans (hy' _))
  exact ⟨⟨n, ⟨y, hyT⟩, a, hndy, hyR, hyr⟩, congrArg S.mk (Subtype.ext hy.symm)⟩

/-- The pairing of the chains of `T` outside `R`. -/
noncomputable def pairingCore (hR : IsReflectClosed hZ R T) : (base R T).PairingCore where
  ι := Cell hZ R T
  dim s := s.n + 1
  simplex s := s.chain
  index s := s.b.succ.castSucc
  nonDegenerate₁ s := (Subcomplex.mem_nonDegenerate_iff _ s.chain).2 s.nonDegenerate
  nonDegenerate₂ s := (Subcomplex.mem_nonDegenerate_iff _ _).2 s.faceArrows_nonDegenerate
  notMem₁ s := s.notMem
  notMem₂ s := fun h ↦ s.notMem <| hR.mem_of_face s.arrows s.b.castSucc s.isReflected <| by
    rw [Fin.succ_castSucc]; exact h
  injective_type₁' h := Cell.eq_of_chain h
  injective_type₂' h := Cell.eq_of_face h
  type₁_ne_type₂' s t := Cell.ne_face s t
  surjective' z := by
    obtain ⟨d, x, hnd, hx, rfl⟩ := z.mk_surjective
    have hnd' := (Subcomplex.mem_nonDegenerate_iff _ x).1 hnd
    obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hx (hR.mem_of_forall _ x.2 h)
    obtain ⟨b, -, hb⟩ := exists_isLastOutside hi
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2
      (fun e ↦ hx (hR.mem_of_last _ x.2 (e ▸ hb.1)) : b ≠ Fin.last d)
    obtain _ | n := d
    · exact a.elim0
    by_cases hf : IsReflected hZ (x.1 : ComposableArrows E (n + 1)) a
    · have ha : a ≠ Fin.last n := fun e => by
        subst e
        refine hx (hR.mem_of_face _ _ hf (hR.mem_of_last _ (T.map _ x.2) ?_))
        have := hb.1
        change ¬ Z ((x.1 : ComposableArrows E (n + 1)).obj
          ((Fin.last n).succ.succAbove (Fin.last n)))
        rwa [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ)]
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ha
      obtain _ | n := n
      · exact a.elim0
      exact ⟨⟨n, x, a, hnd', hx, hf⟩, Or.inl rfl⟩
    · obtain ⟨s, hs⟩ := exists_cell hR x hnd' hx hb hf
      exact ⟨s, Or.inr hs⟩

instance (hR : IsReflectClosed hZ R T) : (pairingCore hR).IsInner where
  ne_zero s := fun h => by simpa [pairingCore] using congrArg Fin.val h
  ne_last s := fun h => by
    have := congrArg Fin.val h
    simp [pairingCore] at this
    omega

instance (hR : IsReflectClosed hZ R T) : (pairingCore hR).IsProper where
  isUniquelyCodimOneFace s := by
    refine (S.IsUniquelyCodimOneFace.iff _ _).2 ⟨s.b.succ.castSucc, rfl, fun j hj => ?_⟩
    exact s.eq_index j (congrArg Subtype.val hj)

/-- A face of a cell that is not reflected at its last outside position has that position
before the one of the cell. -/
theorem Cell.lt_of_face (s : Cell hZ R T) (j : Fin (s.n + 3)) (hj : j ≠ s.b.succ.castSucc)
    {z : ComposableArrows E (s.n + 1)} (hz : (nerve E).δ j s.chain.1 = z) {b : Fin (s.n + 1)}
    (hl : IsLastOutside Z z b.castSucc) (hf : ¬ IsReflected hZ z b) : (b : ℕ) < s.b := by
  subst hz
  obtain ⟨h, e⟩ := s.isReflected
  have hb : j.succAbove b.castSucc ≤ s.b.castSucc.castSucc :=
    le_of_not_gt fun hlt ↦ hl.1 (h.2 _ hlt)
  have hj' : (j : ℕ) ≠ s.b + 1 := fun e' ↦ hj (Fin.ext (by simpa using e'))
  simp only [Fin.le_def, Fin.val_castSucc] at hb
  rcases Nat.lt_or_gt_of_ne hj' with hlt | hgt
  · by_cases hbj : (b : ℕ) < j
    · omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc]; omega),
        Fin.val_succ, Fin.val_castSucc] at hb
      omega
  · exfalso
    have e₁ : j.succAbove s.b.castSucc = s.b.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)
    have e₂ : j.succAbove s.b.succ = s.b.castSucc.succ :=
      (Fin.succAbove_of_castSucc_lt _ _ (by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).trans
          (Fin.succ_castSucc s.b).symm
    have hl' : IsLastOutside Z ((nerve E).δ j s.chain.1 : ComposableArrows E (s.n + 1))
        s.b.castSucc := by
      refine ⟨?_, fun i hi ↦ h.2 _ ?_⟩
      · change ¬ Z (s.arrows.obj (j.succAbove _)); rw [e₁]; exact h.1
      · rw [← e₁]; exact Fin.succAbove_lt_succAbove_iff.2 hi
    obtain rfl : b = s.b := Fin.castSucc_injective _ (hl.eq hl')
    refine hf ⟨hl, (arr_δ s.arrows j _ _ s.b.castSucc_le_succ).trans ?_⟩
    exact (arr_congr s.arrows e₁ e₂ _ (Fin.castSucc_le_succ _)).trans
      (e.trans (arrow_congr (congrArg s.arrows.obj e₁).symm h.1 _))

/-- The last outside position drops along ancestors. -/
noncomputable def weakRankFunction (hR : IsReflectClosed hZ R T) :
    (pairingCore hR).WeakRankFunction ℕ where
  rank := fun (s : Cell hZ R T) => (s.b : ℕ)
  lt := fun {s s' : Cell hZ R T} hss hdim => by
    obtain ⟨f, hfm, hfe⟩ := SSet.N.le_iff_exists_mono.1 hss.2.le
    have hne := hss.1
    have hl := s.faceArrows_isLastOutside
    have hf := s.not_isReflected_faceArrows
    obtain ⟨n, x, b, h₁, h₂, h₃⟩ := s
    obtain rfl : n = s'.n := Nat.succ_injective hdim
    let f' : ⦋s'.n + 1⦌ ⟶ ⦋s'.n + 2⦌ := f
    have : Mono f' := hfm
    obtain ⟨j, hjf⟩ := SimplexCategory.eq_δ_of_mono f'
    change (T : SSet.{max u v}).map f'.op s'.chain =
      (T : SSet.{max u v}).δ b.succ.castSucc x at hfe
    rw [hjf] at hfe
    refine s'.lt_of_face j (fun e ↦ hne (Cell.eq_of_face ?_)) (congrArg Subtype.val hfe) hl hf
    subst e
    exact congrArg S.mk hfe.symm

/-- **Reflections give inner anodyne extensions.**  If `R ≤ T` are closed under inserting
reflections after the last outside object and `R` has the chains of `T` that lie in `Z` or end
outside, then the inclusion of `R` in `T` is inner anodyne. -/
theorem innerAnodyneExtensions_base (hR : IsReflectClosed hZ R T) :
    innerAnodyneExtensions (base R T).ι := by
  have := (weakRankFunction hR).isRegular
  exact (pairingCore hR).pairing.innerAnodyneExtensions

end InfinityCat.Reflective
