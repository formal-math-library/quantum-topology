import Canon.Lemmas.InfinityCat.NerveChainInsertion
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.CategoryTheory.Products.Basic

/-!
# Stairs in the product of a category and a simplex

Let `Y` be a class of objects of a category `Q`, and call the others outside.  A chain in
`Q × [k]` is late if its outside objects have time other than `0`.  If such a chain has an
outside object, of time `t` at the first one, then, unless it misses the time `0`, one of its
arrows before that object climbs to `t`.  The stair over this arrow, from `(y, s)` through
`(y, t)`, pairs the chain with another one.  So, for a simplicial subset `R` with the chains
missing a time and the chains in `Y` that is closed under stairs, the inclusion of `R` in the
late chains and `R` is inner anodyne.  This is the step that moves simplices of a family of
maps to the time `0` in Lurie, *Higher topos theory*, Proposition 4.3.2.15.

## Main definitions and results

* `InfinityCat.Stair.late`: the late chains.
* `InfinityCat.Stair.IsStairClosed`: the condition on `R`.
* `InfinityCat.Stair.innerAnodyneExtensions_base`: the inclusion is inner anodyne.
-/

universe v u

open CategoryTheory Simplicial SimplexCategory SSet Opposite
open InfinityCat.NerveChain

namespace InfinityCat.Stair

variable {Q : Type u} [Category.{v} Q] {Y : Q → Prop} {k d : ℕ}

/-- The times of a chain increase. -/
theorem time_mono (x : ComposableArrows (Q × Fin (k + 1)) d) {a b : Fin (d + 1)} (h : a ≤ b) :
    (x.obj a).2 ≤ (x.obj b).2 :=
  leOfHom (x.map (homOfLE h)).2

/-- The component in `Q` of an arrow of a chain. -/
def fstArr (x : ComposableArrows (Q × Fin (k + 1)) d) (a b : Fin (d + 1)) (h : a ≤ b) : Arrow Q :=
  Arrow.mk (x.map (homOfLE h)).1

/-- The component depends only on the two positions. -/
theorem fstArr_congr (x : ComposableArrows (Q × Fin (k + 1)) d) {a b a' b' : Fin (d + 1)}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    fstArr x a b h = fstArr x a' b' h' := by
  subst ha hb; rfl

/-- The components of the arrows of a face. -/
theorem fstArr_δ (x : ComposableArrows (Q × Fin (k + 1)) (d + 1)) (i : Fin (d + 2))
    (a b : Fin (d + 1)) (h : a ≤ b) :
    fstArr ((nerve (Q × Fin (k + 1))).δ i x : ComposableArrows _ d) a b h =
      fstArr x (i.succAbove a) (i.succAbove b) (i.strictMono_succAbove.monotone h) :=
  rfl

/-- Arrows of `Q × [k]` with equal components and equal times are equal. -/
theorem arrow_ext {X Z X' Z' : Q × Fin (k + 1)} {f : X ⟶ Z} {g : X' ⟶ Z'}
    (h : Arrow.mk f.1 = Arrow.mk g.1) (hX : X.2 = X'.2) (hZ : Z.2 = Z'.2) :
    Arrow.mk f = Arrow.mk g := by
  obtain rfl : X = X' := Prod.ext (congrArg Comma.left h) hX
  obtain rfl : Z = Z' := Prod.ext (congrArg Comma.right h) hZ
  exact congrArg Arrow.mk (Prod.ext (Arrow.mk_injective _ _ h) (Subsingleton.elim _ _))

/-- The position `b` is the first one with an outside object. -/
def IsFirstOutside (Y : Q → Prop) (x : ComposableArrows (Q × Fin (k + 1)) d)
    (b : Fin (d + 1)) : Prop :=
  ¬ Y (x.obj b).1 ∧ ∀ i < b, Y (x.obj i).1

/-- The arrow `a` climbs to the time of the first outside object, at the position `b`. -/
def IsStair (Y : Q → Prop) (x : ComposableArrows (Q × Fin (k + 1)) d) (a : Fin d)
    (b : Fin (d + 1)) : Prop :=
  IsFirstOutside Y x b ∧ (x.obj a.castSucc).2 < (x.obj b).2 ∧ (x.obj a.succ).2 = (x.obj b).2

/-- The component in `Q` of the arrow `a` is an identity. -/
def IsFlat (x : ComposableArrows (Q × Fin (k + 1)) d) (a : Fin d) : Prop :=
  fstArr x a.castSucc a.succ a.castSucc_le_succ = Arrow.mk (𝟙 (x.obj a.castSucc).1)

variable {x : ComposableArrows (Q × Fin (k + 1)) d} {a a' : Fin d} {b b' : Fin (d + 1)}

/-- The first outside position is unique. -/
theorem IsFirstOutside.eq (h : IsFirstOutside Y x b) (h' : IsFirstOutside Y x b') : b = b' :=
  le_antisymm (le_of_not_gt fun hlt ↦ h'.1 (h.2 _ hlt)) (le_of_not_gt fun hlt ↦ h.1 (h'.2 _ hlt))

/-- The stair arrow lies before the first outside position. -/
theorem IsStair.succ_le (h : IsStair Y x a b) : a.succ ≤ b := by
  by_contra hlt
  exact not_lt.2 (time_mono x (show b ≤ a.castSucc by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega)) h.2.1

/-- The stair is unique. -/
theorem IsStair.eq (h : IsStair Y x a b) (h' : IsStair Y x a' b') : a = a' ∧ b = b' := by
  obtain rfl := h.1.eq h'.1
  refine ⟨?_, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := time_mono x (Fin.succ_le_castSucc_iff.2 hlt)
    rw [h.2.2] at this
    exact absurd h'.2.1 (not_lt.2 this)
  · have := time_mono x (Fin.succ_le_castSucc_iff.2 hlt)
    rw [h'.2.2] at this
    exact absurd h.2.1 (not_lt.2 this)

/-- A flat stair stops before the first outside position. -/
theorem IsStair.succ_lt (h : IsStair Y x a b) (hf : IsFlat x a) : a.succ < b := by
  refine lt_of_le_of_ne h.succ_le fun e ↦ h.1.1 ?_
  have h₁ : (x.obj a.succ).1 = (x.obj a.castSucc).1 := congrArg Comma.right hf
  rw [← e, h₁]
  exact h.1.2 _ (Fin.castSucc_lt_succ.trans_le h.succ_le)

variable (Q Y k) in
/-- The late chains: their outside objects have time other than `0`. -/
def late : (nerve (Q × Fin (k + 1))).Subcomplex where
  obj _ := {x | ∀ i, ¬ Y ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).1 →
    ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).2 ≠ 0}
  map _ _ hx _ := hx _

/-- A simplicial subset with the chains in `Y` and the chains missing a time, closed under
stairs: it contains a chain with a flat stair as soon as it contains the face that removes the
upper end of the stair. -/
structure IsStairClosed (Y : Q → Prop) (R : (nerve (Q × Fin (k + 1))).Subcomplex) : Prop where
  /-- It has the chains in `Y`. -/
  mem_of_forall : ∀ {d : ℕ} (x : ComposableArrows (Q × Fin (k + 1)) d),
    (∀ i, Y (x.obj i).1) → (x : (nerve (Q × Fin (k + 1))) _⦋d⦌) ∈ R.obj (op ⦋d⦌)
  /-- It has the chains missing a time. -/
  mem_of_missing : ∀ {d : ℕ} (x : ComposableArrows (Q × Fin (k + 1)) d) (l : Fin (k + 1)),
    (∀ i, (x.obj i).2 ≠ l) → (x : (nerve (Q × Fin (k + 1))) _⦋d⦌) ∈ R.obj (op ⦋d⦌)
  /-- It is closed under stairs. -/
  mem_of_face : ∀ {n : ℕ} (y : ComposableArrows (Q × Fin (k + 1)) (n + 2)) (a : Fin (n + 1))
    (b : Fin (n + 3)), IsStair Y y a.castSucc b → IsFlat y a.castSucc →
    ((nerve (Q × Fin (k + 1))).δ a.succ.castSucc y) ∈ R.obj (op ⦋n + 1⦌) →
      (y : (nerve (Q × Fin (k + 1))) _⦋n + 2⦌) ∈ R.obj (op ⦋n + 2⦌)

variable {R : (nerve (Q × Fin (k + 1))).Subcomplex}

/-- A late chain outside `R` has a stair. -/
theorem exists_isStair (hR : IsStairClosed Y R) (x : ComposableArrows (Q × Fin (k + 1)) d)
    (hx : (x : (nerve (Q × Fin (k + 1))) _⦋d⦌) ∈ (late Q Y k).obj (op ⦋d⦌))
    (hx' : (x : (nerve (Q × Fin (k + 1))) _⦋d⦌) ∉ R.obj (op ⦋d⦌)) : ∃ a b, IsStair Y x a b := by
  classical
  obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hx' (hR.mem_of_forall x h)
  let s := Finset.univ.filter fun i ↦ ¬ Y (x.obj i).1
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  let b := s.min' hs
  have hb : IsFirstOutside Y x b := ⟨(Finset.mem_filter.1 (s.min'_mem hs)).2, fun c hc ↦ by
    by_contra hY
    exact not_lt.2 (s.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ c, hY⟩)) hc⟩
  have hb₀ : (x.obj b).2 ≠ 0 := hx b hb.1
  obtain ⟨z, hz⟩ : ∃ z, (x.obj z).2 = 0 := by
    by_contra h
    exact hx' (hR.mem_of_missing x 0 fun i hi ↦ h ⟨i, hi⟩)
  let s' := Finset.univ.filter fun i ↦ (x.obj i).2 < (x.obj b).2
  have hs' : s'.Nonempty := ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rw [hz]; exact Fin.pos_iff_ne_zero.2 hb₀⟩⟩
  have hmax := (Finset.mem_filter.1 (s'.max'_mem hs')).2
  have hlt : s'.max' hs' < b := lt_of_not_ge fun h ↦ absurd hmax (not_lt.2 (time_mono x h))
  obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hlt)
  rw [← ha] at hmax hlt
  refine ⟨a, b, hb, hmax, le_antisymm (time_mono x (Fin.castSucc_lt_iff_succ_le.1 hlt)) ?_⟩
  refine not_lt.1 fun h ↦ ?_
  have := s'.le_max' a.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rw [← ha] at this
  exact absurd this (not_le.2 a.castSucc_lt_succ)

variable (Q Y) in
/-- `R` as a simplicial subset of the union of itself and the late chains. -/
abbrev base (R : (nerve (Q × Fin (k + 1))).Subcomplex) :
    ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}).Subcomplex :=
  R.preimage (late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex).ι

variable (Q Y) in
/-- A late chain outside `R` with a flat stair. -/
structure Cell (R : (nerve (Q × Fin (k + 1))).Subcomplex) where
  /-- the dimension less two -/
  n : ℕ
  /-- the chain -/
  chain : ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}) _⦋n + 2⦌
  /-- the arrow of the stair -/
  a : Fin (n + 1)
  /-- the first outside position -/
  b : Fin (n + 3)
  nonDegenerate : chain.1 ∈ (nerve (Q × Fin (k + 1))).nonDegenerate (n + 2)
  notMem : chain.1 ∉ R.obj (op ⦋n + 2⦌)
  isStair : IsStair Y (chain.1 : ComposableArrows _ _) a.castSucc b
  isFlat : IsFlat (chain.1 : ComposableArrows _ _) a.castSucc

namespace Cell

variable (s : Cell Q Y R)

/-- The chain as composable arrows. -/
abbrev arrows : ComposableArrows (Q × Fin (k + 1)) (s.n + 2) := s.chain.1

/-- The face without the upper end of the stair. -/
abbrev faceArrows : ComposableArrows (Q × Fin (k + 1)) (s.n + 1) :=
  (nerve (Q × Fin (k + 1))).δ s.a.succ.castSucc s.chain.1

/-- The upper end of the stair is before the first outside position. -/
theorem succ_lt : s.a.succ.castSucc < s.b := by
  rw [← Fin.succ_castSucc]
  exact s.isStair.succ_lt s.isFlat

/-- The first outside position of the face. -/
def faceB : Fin (s.n + 2) :=
  ⟨s.b - 1, by have := s.b.isLt; have := Fin.lt_def.1 s.succ_lt; simp at this; omega⟩

/-- The position before the removed one. -/
theorem succAbove_castSucc : s.a.succ.castSucc.succAbove s.a.castSucc = s.a.castSucc.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])

/-- The position after the removed one. -/
theorem succAbove_succ : s.a.succ.castSucc.succAbove s.a.succ = s.a.succ.succ :=
  Fin.succAbove_of_le_castSucc _ _ le_rfl

/-- The first outside position, seen in the chain. -/
theorem succAbove_faceB : s.a.succ.castSucc.succAbove s.faceB = s.b := by
  have := Fin.lt_def.1 s.succ_lt
  simp only [Fin.val_castSucc, Fin.val_succ] at this
  rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, faceB]; omega)]
  exact Fin.ext (by simp [faceB]; omega)

/-- The time of the upper end of the stair. -/
theorem time_succ : (s.arrows.obj s.a.succ.castSucc).2 = (s.arrows.obj s.b).2 := by
  rw [← Fin.succ_castSucc]
  exact s.isStair.2.2

/-- The time after the upper end of the stair. -/
theorem time_succ_succ : (s.arrows.obj s.a.succ.succ).2 = (s.arrows.obj s.b).2 := by
  refine le_antisymm (time_mono _ (Fin.le_def.2 ?_)) ?_
  · have := Fin.lt_def.1 s.succ_lt
    simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢
    omega
  · exact s.time_succ.symm.le.trans (time_mono _ (Fin.castSucc_le_succ _))

/-- The face has a stair at the same place. -/
theorem faceArrows_isStair : IsStair Y s.faceArrows s.a s.faceB := by
  refine ⟨⟨?_, fun i hi ↦ ?_⟩, ?_, ?_⟩
  · change ¬ Y (s.arrows.obj (s.a.succ.castSucc.succAbove s.faceB)).1
    rw [s.succAbove_faceB]; exact s.isStair.1.1
  · refine s.isStair.1.2 _ ?_
    rw [← s.succAbove_faceB]
    exact Fin.succAbove_lt_succAbove_iff.2 hi
  · change (s.arrows.obj (s.a.succ.castSucc.succAbove s.a.castSucc)).2 <
      (s.arrows.obj (s.a.succ.castSucc.succAbove s.faceB)).2
    rw [s.succAbove_faceB, s.succAbove_castSucc]; exact s.isStair.2.1
  · change (s.arrows.obj (s.a.succ.castSucc.succAbove s.a.succ)).2 =
      (s.arrows.obj (s.a.succ.castSucc.succAbove s.faceB)).2
    rw [s.succAbove_faceB, s.succAbove_succ]
    exact s.time_succ_succ

/-- The component of the stair arrow of the face is that of the arrow after the stair. -/
theorem fstArr_faceArrows :
    fstArr s.faceArrows s.a.castSucc s.a.succ s.a.castSucc_le_succ =
      fstArr s.arrows s.a.succ.castSucc s.a.succ.succ (Fin.castSucc_le_succ _) := by
  refine (fstArr_congr s.arrows s.succAbove_castSucc s.succAbove_succ _
    (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)).trans ?_
  have hab : s.a.castSucc.castSucc ≤ s.a.succ.castSucc := by simp [Fin.le_def]
  have hbc : s.a.succ.castSucc ≤ s.a.succ.succ := Fin.castSucc_le_succ _
  have key : fstArr s.arrows _ _ (hab.trans hbc) =
      Arrow.mk ((s.arrows.map (homOfLE hab)).1 ≫ (s.arrows.map (homOfLE hbc)).1) :=
    congrArg (fun f : Arrow (Q × Fin (k + 1)) => Arrow.mk f.hom.1) (arr_eq_comp s.arrows hab hbc)
  refine key.trans ?_
  have hq : (s.arrows.obj s.a.succ.castSucc).1 = (s.arrows.obj s.a.castSucc.castSucc).1 :=
    congrArg Comma.right s.isFlat
  rw [arrow_comp_congr (f' := 𝟙 (s.arrows.obj s.a.castSucc.castSucc).1)
    (g' := eqToHom hq.symm ≫ (s.arrows.map (homOfLE hbc)).1) s.isFlat, Category.id_comp]
  · exact (arrow_mk_eqToHom_comp_eq hq.symm _)
  · exact (arrow_mk_eqToHom_comp_eq hq.symm _).symm
where
  /-- Composing with an identification does not change an arrow. -/
  arrow_mk_eqToHom_comp_eq {p q r : Q} (e : p = q) (f : q ⟶ r) :
      Arrow.mk (eqToHom e ≫ f) = Arrow.mk f := by
    subst e; rw [eqToHom_refl, Category.id_comp]

/-- The face is not flat. -/
theorem not_isFlat_faceArrows : ¬ IsFlat s.faceArrows s.a := fun h ↦ by
  refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 s.nonDegenerate
    ((NerveChain.mem_degenerate_iff _).2 ⟨s.a.succ, arrow_ext ?_ rfl ?_⟩)
  · refine s.fstArr_faceArrows.symm.trans (h.trans (congrArg (fun q ↦ Arrow.mk (𝟙 q)) ?_))
    exact (congrArg (fun i ↦ (s.arrows.obj i).1) s.succAbove_castSucc).trans
      (congrArg Comma.right s.isFlat).symm
  · exact s.time_succ_succ.trans s.time_succ.symm

/-- The face is nondegenerate. -/
theorem faceArrows_nonDegenerate :
    (s.faceArrows : (nerve (Q × Fin (k + 1))) _⦋s.n + 1⦌) ∈
      (nerve (Q × Fin (k + 1))).nonDegenerate (s.n + 1) := by
  refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 fun h ↦ ?_
  obtain ⟨j, hj⟩ := (NerveChain.mem_degenerate_iff _).1 h
  by_cases hja : j = s.a
  · subst hja
    exact s.not_isFlat_faceArrows
      (congrArg (fun f : Arrow (Q × Fin (k + 1)) => Arrow.mk f.hom.1) hj)
  · refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 s.nonDegenerate
      ((NerveChain.mem_degenerate_iff _).2 ?_)
    have hja' : (j : ℕ) ≠ s.a := fun e ↦ hja (Fin.ext e)
    rcases lt_or_gt_of_ne hja' with hlt | hgt
    · have e₁ : s.a.succ.castSucc.succAbove j.castSucc = j.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
      have e₂ : s.a.succ.castSucc.succAbove j.succ = j.castSucc.succ :=
        (Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).trans
          (Fin.succ_castSucc j).symm
      exact ⟨j.castSucc, ((arr_congr s.arrows e₁ e₂ _ _).symm.trans hj).trans
        (congrArg (fun i => Arrow.mk (𝟙 (s.arrows.obj i))) e₁)⟩
    · have e₁ : s.a.succ.castSucc.succAbove j.castSucc = j.succ.castSucc :=
        (Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)).trans
          (Fin.succ_castSucc j)
      have e₂ : s.a.succ.castSucc.succAbove j.succ = j.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
      exact ⟨j.succ, ((arr_congr s.arrows e₁ e₂ _ _).symm.trans hj).trans
        (congrArg (fun i => Arrow.mk (𝟙 (s.arrows.obj i))) e₁)⟩

/-- A cell with the same chain is the same cell. -/
theorem eq_of_chain {s s' : Cell Q Y R}
    (h : (S.mk s.chain : ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
      SSet.{max u v}).S) = S.mk s'.chain) : s = s' := by
  obtain ⟨n, x, a, b, h₁, h₂, h₃, h₄⟩ := s
  obtain ⟨n', x', a', b', h₁', h₂', h₃', h₄'⟩ := s'
  obtain rfl : n = n' := by simpa using congrArg S.dim h
  obtain rfl : x = x' := by simpa using h
  obtain ⟨ha, rfl⟩ := h₃.eq h₃'
  obtain rfl := Fin.castSucc_injective _ ha
  rfl

/-- A cell with the same face is the same cell. -/
theorem eq_of_face {s s' : Cell Q Y R}
    (h : (S.mk (((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
      SSet.{max u v}).δ s.a.succ.castSucc s.chain) :
      ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}).S) =
        S.mk (((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
          SSet.{max u v}).δ s'.a.succ.castSucc s'.chain)) : s = s' := by
  refine eq_of_chain ?_
  have ht := s.faceArrows_isStair
  have hf := s.fstArr_faceArrows
  have hs := s.succAbove_succ
  have hbt := s.succAbove_faceB
  have htm := s.time_succ
  obtain ⟨n, x, a, b, h₁, h₂, h₃, h₄⟩ := s
  obtain ⟨n', x', a', b', h₁', h₂', h₃', h₄'⟩ := s'
  let s' : Cell Q Y R := ⟨n', x', a', b', h₁', h₂', h₃', h₄'⟩
  obtain rfl : n = n' := by simpa using congrArg S.dim h
  have hface : (nerve (Q × Fin (k + 1))).δ a.succ.castSucc x.1 =
      (nerve (Q × Fin (k + 1))).δ a'.succ.castSucc x'.1 :=
    congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))
  dsimp only [faceArrows, arrows] at ht hf
  rw [hface] at ht
  obtain ⟨rfl, hB⟩ := ht.eq s'.faceArrows_isStair
  obtain rfl : b = b' := hbt.symm.trans ((congrArg _ hB).trans s'.succAbove_faceB)
  refine congrArg S.mk (Subtype.ext (eq_of_face_eq a hface ?_ ?_))
  · have hobj : ∀ i, ((x.1 : ComposableArrows _ _).obj (a.succ.castSucc.succAbove i)) =
        (x'.1 : ComposableArrows _ _).obj (a.succ.castSucc.succAbove i) := fun i ↦
      congrArg (fun z : ComposableArrows _ (n + 1) => z.obj i) hface
    have e₀ := hobj a.castSucc
    rw [show a.succ.castSucc.succAbove a.castSucc = a.castSucc.castSucc from
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])] at e₀
    refine arrow_ext ((h₄.trans (congrArg (fun X : Q × Fin (k + 1) => Arrow.mk (𝟙 X.1)) e₀)).trans
      h₄'.symm) (congrArg Prod.snd e₀) ?_
    refine h₃.2.2.trans (Eq.trans ?_ h₃'.2.2.symm)
    have e₁ := congrArg Prod.snd (hobj (Cell.faceB ⟨n, x, a, b, h₁, h₂, h₃, h₄⟩))
    rw [hbt] at e₁
    exact e₁
  · have hobj : (x.1 : ComposableArrows _ _).obj (a.succ.castSucc.succAbove a.succ) =
        (x'.1 : ComposableArrows _ _).obj (a.succ.castSucc.succAbove a.succ) :=
      congrArg (fun z : ComposableArrows _ (n + 1) => z.obj a.succ) hface
    rw [hs] at hobj
    refine arrow_ext ?_ ?_ (congrArg Prod.snd hobj)
    · refine hf.symm.trans (Eq.trans ?_ s'.fstArr_faceArrows)
      exact congrArg (fun z : ComposableArrows _ (n + 1) =>
        fstArr z a.castSucc a.succ a.castSucc_le_succ) hface
    · refine htm.trans (Eq.trans ?_ s'.time_succ.symm)
      have e₁ := congrArg (fun z : ComposableArrows (Q × Fin (k + 1)) (n + 1) =>
        (z.obj (Cell.faceB ⟨n, x, a, b, h₁, h₂, h₃, h₄⟩)).2) hface
      change ((x.1 : ComposableArrows _ _).obj (a.succ.castSucc.succAbove _)).2 =
        ((x'.1 : ComposableArrows _ _).obj (a.succ.castSucc.succAbove _)).2 at e₁
      rw [hbt] at e₁
      exact e₁

/-- A cell is not the face of a cell. -/
theorem ne_face (s s' : Cell Q Y R) :
    (S.mk s.chain : ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
      SSet.{max u v}).S) ≠
      S.mk (((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
        SSet.{max u v}).δ s'.a.succ.castSucc s'.chain) := fun h ↦ by
  have ht := s'.faceArrows_isStair
  have hf := s'.not_isFlat_faceArrows
  obtain ⟨n, x, a, b, h₁, h₂, h₃, h₄⟩ := s
  obtain ⟨n', x', a', b', h₁', h₂', h₃', h₄'⟩ := s'
  obtain rfl : n' = n + 1 := by
    have := congrArg S.dim h
    simp at this
    omega
  have hface : x.1 = (nerve (Q × Fin (k + 1))).δ a'.succ.castSucc x'.1 :=
    congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))
  dsimp only [faceArrows, arrows] at ht hf
  rw [← hface] at ht hf
  obtain ⟨rfl, -⟩ := h₃.eq ht
  exact hf h₄

end Cell

/-- A chain with a stair that is not flat is the face of a cell. -/
theorem exists_cell {n : ℕ}
    (x : ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}) _⦋n + 1⦌)
    (hnd : x.1 ∈ (nerve (Q × Fin (k + 1))).nonDegenerate (n + 1))
    (hx : x.1 ∉ R.obj (op ⦋n + 1⦌)) {a : Fin (n + 1)} {b : Fin (n + 2)}
    (ht : IsStair Y (x.1 : ComposableArrows _ _) a b)
    (hf : ¬ IsFlat (x.1 : ComposableArrows _ _) a) :
    ∃ s : Cell Q Y R, S.mk x =
      (S.mk (((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
        SSet.{max u v}).δ s.a.succ.castSucc s.chain) :
        ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}).S) := by
  let c : ComposableArrows (Q × Fin (k + 1)) (n + 1) := x.1
  have hlate : x.1 ∈ (late Q Y k).obj (op ⦋n + 1⦌) := x.2.resolve_right hx
  let e : c.obj a.castSucc ⟶ c.obj a.succ := c.map (homOfLE a.castSucc_le_succ)
  let u : c.obj a.castSucc ⟶ ((c.obj a.castSucc).1, (c.obj b).2) := (𝟙 _, homOfLE ht.2.1.le)
  let w : ((c.obj a.castSucc).1, (c.obj b).2) ⟶ c.obj a.succ := (e.1, homOfLE ht.2.2.ge)
  obtain ⟨y, hy, hu, hw⟩ := exists_insert c a u w
    (Prod.ext (Category.id_comp _) (Subsingleton.elim _ _))
  have hy' : ∀ i, y.obj (a.succ.castSucc.succAbove i) = c.obj i := fun i =>
    congrArg (fun z : ComposableArrows _ (n + 1) => z.obj i) hy
  have hmid : y.obj a.succ.castSucc = ((c.obj a.castSucc).1, (c.obj b).2) :=
    congrArg Comma.left hw
  have hab : a.succ ≤ b := ht.succ_le
  have hba : a.succ.castSucc.succAbove b = b.succ :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hab)
  have hstair : IsStair Y y a.castSucc b.succ := by
    refine ⟨⟨?_, fun i hi ↦ ?_⟩, ?_, ?_⟩
    · rw [← hba, hy']; exact ht.1.1
    · by_cases hi' : i = a.succ.castSucc
      · subst hi'; rw [hmid]
        exact ht.1.2 _ (Fin.castSucc_lt_succ.trans_le hab)
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi'
        rw [hy']
        refine ht.1.2 _ ?_
        rwa [← hba, Fin.succAbove_lt_succAbove_iff] at hi
    · rw [← hba, hy', show a.castSucc.castSucc = a.succ.castSucc.succAbove a.castSucc from
        (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])).symm, hy']
      exact ht.2.1
    · rw [Fin.succ_castSucc, hmid, ← hba, hy']
  have hflat : IsFlat y a.castSucc := by
    refine (fstArr_congr y rfl (Fin.succ_castSucc a) _ (by simp [Fin.le_def])).trans ?_
    refine ((congrArg (fun f : Arrow (Q × Fin (k + 1)) => Arrow.mk f.hom.1)
      ((arr_congr y rfl (Fin.succ_castSucc a) _ _).symm.trans hu))).trans ?_
    exact congrArg (fun X : Q × Fin (k + 1) => Arrow.mk (𝟙 X.1)) (congrArg Comma.left hu).symm
  have hmem : y ∈ (late Q Y k).obj (op ⦋n + 2⦌) := fun i hi ↦ by
    by_cases hi' : i = a.succ.castSucc
    · subst hi'
      refine absurd ?_ hi
      rw [hmid]; exact ht.1.2 _ (Fin.castSucc_lt_succ.trans_le hab)
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi'
      rw [hy'] at hi ⊢
      exact hlate i' hi
  have hnot : y ∉ R.obj (op ⦋n + 2⦌) := fun h => hx (by
    exact (congrArg (fun z : (nerve (Q × Fin (k + 1))) _⦋n + 1⦌ =>
      z ∈ R.obj (op ⦋n + 1⦌)) hy).mp (R.map (SimplexCategory.δ a.succ.castSucc).op h))
  have hndy : (y : (nerve (Q × Fin (k + 1))) _⦋n + 2⦌) ∈
      (nerve (Q × Fin (k + 1))).nonDegenerate (n + 2) := by
    refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 fun h => ?_
    obtain ⟨j, hj⟩ := (NerveChain.mem_degenerate_iff _).1 h
    rcases lt_trichotomy (j : ℕ) a with h | h | h
    · refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 hnd
        ((NerveChain.mem_degenerate_iff _).2 ⟨⟨j, by omega⟩, ?_⟩)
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
      have := congrArg (fun f : Arrow (Q × Fin (k + 1)) => f.right.2) hj
      exact absurd (this.symm.trans hstair.2.2) hstair.2.1.ne
    · by_cases h' : (j : ℕ) = a + 1
      · obtain rfl : j = a.succ := Fin.ext (by simpa using h')
        exact hf ((congrArg (fun f : Arrow (Q × Fin (k + 1)) => Arrow.mk f.hom.1)
          (hw.symm.trans hj)).trans
            ((congrArg (fun X : Q × Fin (k + 1) => Arrow.mk (𝟙 X.1)) hmid).trans rfl))
      · refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 hnd
          ((NerveChain.mem_degenerate_iff _).2 ⟨⟨j - 1, by omega⟩, ?_⟩)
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
  exact ⟨⟨n, ⟨y, Or.inl hmem⟩, a, b.succ, hndy, hnot, hstair, hflat⟩,
    congrArg S.mk (Subtype.ext hy.symm)⟩

/-- The pairing of the late chains outside `R`. -/
noncomputable def pairingCore (hR : IsStairClosed Y R) : (base Q Y R).PairingCore where
  ι := Cell Q Y R
  dim s := s.n + 1
  simplex s := s.chain
  index s := s.a.succ.castSucc
  nonDegenerate₁ s := (Subcomplex.mem_nonDegenerate_iff _ s.chain).2 s.nonDegenerate
  nonDegenerate₂ s := (Subcomplex.mem_nonDegenerate_iff _ _).2 s.faceArrows_nonDegenerate
  notMem₁ s := s.notMem
  notMem₂ s := fun h ↦ s.notMem (hR.mem_of_face _ s.a s.b s.isStair s.isFlat h)
  injective_type₁' h := Cell.eq_of_chain h
  injective_type₂' h := Cell.eq_of_face h
  type₁_ne_type₂' s t := Cell.ne_face s t
  surjective' z := by
    obtain ⟨d, x, hnd, hx, rfl⟩ := z.mk_surjective
    obtain ⟨a, b, ht⟩ := exists_isStair hR x.1 (x.2.resolve_right hx) hx
    obtain _ | n := d
    · exact a.elim0
    by_cases hf : IsFlat (x.1 : ComposableArrows _ _) a
    · have ha : a ≠ Fin.last n := fun h => by
        have h' := Fin.lt_def.1 (ht.succ_lt hf)
        have := b.isLt
        subst h
        simp only [Fin.val_succ, Fin.val_last, SimplexCategory.len_mk] at h' this
        omega
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ha
      obtain _ | n := n
      · exact a.elim0
      exact ⟨⟨n, x, a, b, (Subcomplex.mem_nonDegenerate_iff _ x).1 hnd, hx, ht, hf⟩, Or.inl rfl⟩
    · obtain ⟨s, hs⟩ := exists_cell x ((Subcomplex.mem_nonDegenerate_iff _ x).1 hnd) hx ht hf
      exact ⟨s, Or.inr hs⟩

instance (hR : IsStairClosed Y R) : (pairingCore hR).IsInner where
  ne_zero s := fun h => by simpa [pairingCore] using congrArg Fin.val h
  ne_last s := fun h => by
    have := congrArg Fin.val h
    simp [pairingCore] at this
    omega

/-- A face of a cell that is the distinguished one is the face at the removed position. -/
theorem Cell.eq_index (s : Cell Q Y R) (j : Fin (s.n + 3))
    (h : (nerve (Q × Fin (k + 1))).δ j s.chain.1 = s.faceArrows) : j = s.a.succ.castSucc := by
  by_contra hne
  have hv : ∀ i, s.arrows.obj (j.succAbove i) = s.arrows.obj (s.a.succ.castSucc.succAbove i) :=
    fun i => congrArg (fun z : ComposableArrows _ (s.n + 1) => z.obj i) h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have e := hv s.a.castSucc
    rw [Fin.succAbove_of_le_castSucc _ _ (by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega),
      s.succAbove_castSucc] at e
    exact s.isStair.2.1.ne ((congrArg Prod.snd e).symm.trans
      ((congrArg (fun i => (s.arrows.obj i).2) (Fin.succ_castSucc s.a)).trans s.time_succ))
  · have e : fstArr s.faceArrows s.a.castSucc s.a.succ s.a.castSucc_le_succ =
        fstArr s.arrows s.a.castSucc.castSucc s.a.castSucc.succ (Fin.castSucc_le_succ _) := by
      rw [← h]
      exact fstArr_congr s.arrows
        (Fin.succAbove_of_castSucc_lt _ _ (by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega))
        ((Fin.succAbove_of_castSucc_lt _ _ (by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega)).trans
            (Fin.succ_castSucc s.a).symm) _ _
    exact s.not_isFlat_faceArrows ((e.trans s.isFlat).trans
      (congrArg (fun i => Arrow.mk (𝟙 (s.arrows.obj i).1)) s.succAbove_castSucc.symm))

instance (hR : IsStairClosed Y R) : (pairingCore hR).IsProper where
  isUniquelyCodimOneFace s := by
    refine (S.IsUniquelyCodimOneFace.iff _ _).2 ⟨s.a.succ.castSucc, rfl, fun j hj => ?_⟩
    exact s.eq_index j (congrArg Subtype.val hj)

/-- A face of a cell outside `R`, other than the distinguished one, with a stair that is not
flat: it climbs to a later time, or to the same time from an earlier position. -/
theorem Cell.lt_of_face (hR : IsStairClosed Y R) (s : Cell Q Y R) (j : Fin (s.n + 3))
    (hj : j ≠ s.a.succ.castSucc) {z : ComposableArrows (Q × Fin (k + 1)) (s.n + 1)}
    (hz : (nerve (Q × Fin (k + 1))).δ j s.chain.1 = z)
    (hzR : (z : (nerve (Q × Fin (k + 1))) _⦋s.n + 1⦌) ∉ R.obj (op ⦋s.n + 1⦌))
    {a : Fin (s.n + 1)} {b : Fin (s.n + 2)} (hst : IsStair Y z a b) (hf : ¬ IsFlat z a) :
    (s.arrows.obj s.b).2 < (z.obj b).2 ∨
      (z.obj b).2 = (s.arrows.obj s.b).2 ∧ (a : ℕ) < s.a := by
  subst hz
  have hle : s.b ≤ j.succAbove b := le_of_not_gt fun hlt ↦ hst.1.1 (s.isStair.1.2 _ hlt)
  have htime : (s.arrows.obj s.b).2 ≤ (s.arrows.obj (j.succAbove b)).2 := time_mono _ hle
  refine htime.lt_or_eq.imp_right fun heq ↦ ⟨heq.symm, ?_⟩
  have hlt := s.isStair.2.1.trans_eq heq
  have hsucc : (s.arrows.obj s.a.succ.castSucc).2 = (s.arrows.obj (j.succAbove b)).2 :=
    s.time_succ.trans heq
  by_cases hja : j = s.a.castSucc.castSucc
  · subst hja
    have ha0 : (s.a : ℕ) ≠ 0 := fun e => by
      refine hzR (hR.mem_of_missing _ 0 fun i hi => ?_)
      have h0 : (s.arrows.obj s.b).2 ≤ 0 := by
        refine s.time_succ.symm.le.trans ((time_mono s.arrows
          (b := s.a.castSucc.castSucc.succAbove i) ?_).trans_eq hi)
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, e])]
        simp [Fin.le_def, e]
      exact Fin.not_lt_zero _ (s.isStair.2.1.trans_le h0)
    obtain ⟨q, hq⟩ : ∃ q : Fin (s.n + 1), (q : ℕ) + 1 = s.a :=
      ⟨⟨s.a - 1, by omega⟩, by simp only; omega⟩
    have e₁ : s.a.castSucc.castSucc.succAbove q.castSucc = q.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)
    have e₂ : s.a.castSucc.castSucc.succAbove q.succ = s.a.succ.castSucc :=
      (Fin.succAbove_of_le_castSucc _ _
        (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)).trans
        (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
    obtain rfl : q = a := by
      refine (IsStair.eq (Y := Y) ⟨hst.1, ?_, ?_⟩ hst).1
      · change (s.arrows.obj (_ : Fin (s.n + 3))).2 < (s.arrows.obj (_ : Fin (s.n + 3))).2
        refine lt_of_le_of_lt (time_mono _ (?_ : _ ≤ s.a.castSucc.castSucc)) hlt
        exact e₁.le.trans (by simp only [Fin.le_def, Fin.val_castSucc]; omega)
      · exact (congrArg (fun i => (s.arrows.obj i).2) e₂).trans hsucc
    omega
  -- otherwise the face keeps the flat stair
  exfalso
  obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq (Ne.symm hja)
  obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
  have hp₁₂ : p₁ < p₂ := by
    rw [← Fin.succAbove_lt_succAbove_iff (p := j), hp₁, hp₂]
    simp [Fin.lt_def]
  obtain ⟨p, rfl⟩ : ∃ p : Fin (s.n + 1), p.castSucc = p₁ :=
    ⟨⟨p₁, by have := Fin.lt_def.1 hp₁₂; have := p₂.isLt; omega⟩, rfl⟩
  obtain rfl : p₂ = p.succ := by
    refine le_antisymm (not_lt.1 fun h => ?_) (Fin.castSucc_lt_iff_succ_le.1 hp₁₂)
    have h₁ := (Fin.succAbove_lt_succAbove_iff (p := j)).2 (Fin.castSucc_lt_succ (i := p))
    have h₂ := (Fin.succAbove_lt_succAbove_iff (p := j)).2 h
    rw [hp₁] at h₁
    rw [hp₂] at h₂
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega
  obtain rfl : p = a := by
    refine (IsStair.eq (Y := Y) ⟨hst.1, ?_, ?_⟩ hst).1
    · exact ((congrArg (fun i => (s.arrows.obj i).2) hp₁).trans_lt hlt :)
    · exact ((congrArg (fun i => (s.arrows.obj i).2) hp₂).trans hsucc :)
  refine hf ?_
  refine (fstArr_δ _ j _ _ p.castSucc_le_succ).trans ((fstArr_congr _ hp₁ (hp₂.trans (Fin.succ_castSucc _).symm) _
    (Fin.castSucc_le_succ _)).trans (s.isFlat.trans ?_))
  exact congrArg (fun i => Arrow.mk (𝟙 (s.arrows.obj i).1)) hp₁.symm

/-- An ancestor climbs to a later time, or to the same time at an earlier position. -/
theorem Cell.rank_lt (hR : IsStairClosed Y R) {s s' : Cell Q Y R} (hn : s.n = s'.n) (hne : s ≠ s')
    (j : Fin (s'.n + 3))
    (h : (S.mk (((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
        SSet.{max u v}).δ j s'.chain) :
      ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}).S) =
        S.mk (((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
          SSet.{max u v}).δ s.a.succ.castSucc s.chain)) :
    (s'.arrows.obj s'.b).2 < (s.arrows.obj s.b).2 ∨
      (s.arrows.obj s.b).2 = (s'.arrows.obj s'.b).2 ∧ (s.a : ℕ) < s'.a := by
  have hj : j ≠ s'.a.succ.castSucc := fun e => hne (Cell.eq_of_face (e ▸ h).symm)
  have hst := s.faceArrows_isStair
  have hf := s.not_isFlat_faceArrows
  have hR' : (s.faceArrows : (nerve (Q × Fin (k + 1))) _⦋s.n + 1⦌) ∉ R.obj (op ⦋s.n + 1⦌) :=
    fun h ↦ s.notMem (hR.mem_of_face _ s.a s.b s.isStair s.isFlat h)
  rw [← show (s.faceArrows.obj s.faceB).2 = (s.arrows.obj s.b).2 from
    congrArg (fun i => (s.arrows.obj i).2) s.succAbove_faceB]
  obtain ⟨n, x, a, b, h₁, h₂, h₃, h₄⟩ := s
  obtain rfl : n = s'.n := hn
  exact s'.lt_of_face hR j hj (congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h)))
    hR' hst hf

/-- The face of an ancestor is a face of codimension one of the cell. -/
theorem exists_face (hR : IsStairClosed Y R) {s s' : Cell Q Y R} (hn : s.n = s'.n)
    (h : (pairingCore hR).AncestralRel s s') :
    ∃ j : Fin (s'.n + 3), (S.mk (((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
        SSet.{max u v}).δ j s'.chain) :
      ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}).S) =
        S.mk (((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) :
          SSet.{max u v}).δ s.a.succ.castSucc s.chain) := by
  obtain ⟨f, hf, hfe⟩ := SSet.N.le_iff_exists_mono.1 h.2.le
  obtain ⟨n, x, a, b, h₁, h₂, h₃, h₄⟩ := s
  obtain rfl : n = s'.n := hn
  let f' : ⦋s'.n + 1⦌ ⟶ ⦋s'.n + 2⦌ := f
  have : Mono f' := hf
  obtain ⟨j, hj⟩ := SimplexCategory.eq_δ_of_mono f'
  refine ⟨j, congrArg S.mk ?_⟩
  change ((late Q Y k ⊔ R : (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}).map f'.op
    s'.chain = _ at hfe
  rwa [hj] at hfe

/-- Ancestors climb to a later time, or to the same time at an earlier position. -/
noncomputable def weakRankFunction (hR : IsStairClosed Y R) :
    (pairingCore hR).WeakRankFunction (ℕ ×ₗ ℕ) where
  rank := fun (s : Cell Q Y R) => toLex (k - ((s.arrows.obj s.b).2 : ℕ), (s.a : ℕ))
  lt := fun {s s' : Cell Q Y R} hss hdim => by
    have hn : s.n = s'.n := Nat.succ_injective hdim
    obtain ⟨j, hj⟩ := exists_face hR hn hss
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases Cell.rank_lt hR hn hss.1 j hj with hb | ⟨hb, ha⟩
    · left
      have := (s.arrows.obj s.b).2.isLt
      rw [Fin.lt_def] at hb
      simp only
      omega
    · exact Or.inr ⟨by simp only [hb], ha⟩

/-- For `R` closed under stairs, its inclusion in its union with the late chains is inner
anodyne. -/
theorem innerAnodyneExtensions_base (hR : IsStairClosed Y R) :
    innerAnodyneExtensions (base Q Y R).ι := by
  have := (weakRankFunction hR).isRegular
  exact (pairingCore hR).pairing.innerAnodyneExtensions

end InfinityCat.Stair
