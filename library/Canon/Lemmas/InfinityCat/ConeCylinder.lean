import Canon.Lemmas.InfinityCat.NerveChainInsertion
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.Data.Prod.Lex

/-!
# The cylinder on a cone

For a category `P` let `P◁` be `P` with an initial object, the cone point, adjoined.  In the
nerve of `P◁ × [m]` the base is made of the chains that avoid the cone point or miss a level of
`[m]`; it is the union of `P × [m]` and `P◁ × ∂[m]`.  The punctured cylinder is made of the
chains that miss some level at the cone point.  The inclusion of the base in the punctured
cylinder is inner anodyne.

A chain outside the base meets the cone point exactly at the levels `0, …, b` with `b < m`, and
has one arrow that leaves the level `b`.  Chains on which the component in `P◁` of this arrow is
an identity are paired with their faces opposite to its source, which is an inner vertex.

## Main result

* `InfinityCat.ConeCylinder.innerAnodyne_base`
-/

universe v u

open CategoryTheory Simplicial SimplexCategory SSet Opposite
open InfinityCat.NerveChain

namespace InfinityCat.ConeCylinder

variable {P : Type u} [Category.{v} P] {m : ℕ} {d : ℕ}

/-- A morphism out of an object of `P` does not end at the cone point. -/
theorem eq_star_of_hom {X Y : WithInitial P} (f : X ⟶ Y) (hY : Y = .star) : X = .star := by
  subst hY
  cases X with
  | star => rfl
  | of X => exact (WithInitial.false_of_to_star f).elim

/-- Arrows of `P◁ × [m]` with the same component in `P◁` and the same levels are equal. -/
theorem arrow_ext {X Y X' Y' : WithInitial P × Fin (m + 1)} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : Arrow.mk f.1 = Arrow.mk g.1) (hX : X.2 = X'.2) (hY : Y.2 = Y'.2) :
    Arrow.mk f = Arrow.mk g := by
  obtain rfl : X = X' := Prod.ext (congrArg Comma.left h) hX
  obtain rfl : Y = Y' := Prod.ext (congrArg Comma.right h) hY
  exact congrArg Arrow.mk (Prod.ext (Arrow.mk_injective _ _ h) (Subsingleton.elim _ _))

/-- The component in `P◁` of an arrow of a chain. -/
def fstArr (x : ComposableArrows (WithInitial P × Fin (m + 1)) d) (a b : Fin (d + 1))
    (h : a ≤ b) : Arrow (WithInitial P) :=
  Arrow.mk (x.map (homOfLE h)).1

/-- Equal arrows of two chains have equal components. -/
theorem fstArr_eq_of_arr_eq {e : ℕ} {x : ComposableArrows (WithInitial P × Fin (m + 1)) d}
    {y : ComposableArrows (WithInitial P × Fin (m + 1)) e} {a b : Fin (d + 1)}
    {a' b' : Fin (e + 1)} {h : a ≤ b} {h' : a' ≤ b'} (H : arr x a b h = arr y a' b' h') :
    fstArr x a b h = fstArr y a' b' h' :=
  congrArg (fun f : Arrow (WithInitial P × Fin (m + 1)) => Arrow.mk f.hom.1) H

/-- The component of an arrow depends only on the two positions. -/
theorem fstArr_congr (x : ComposableArrows (WithInitial P × Fin (m + 1)) d)
    {a b a' b' : Fin (d + 1)} (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    fstArr x a b h = fstArr x a' b' h' := by
  subst ha hb; rfl

/-- The levels of a chain increase. -/
theorem level_mono (x : ComposableArrows (WithInitial P × Fin (m + 1)) d) {a b : Fin (d + 1)}
    (h : a ≤ b) : (x.obj a).2 ≤ (x.obj b).2 :=
  leOfHom (x.map (homOfLE h)).2

/-- Before the cone point a chain only meets the cone point. -/
theorem fst_eq_star (x : ComposableArrows (WithInitial P × Fin (m + 1)) d) {a b : Fin (d + 1)}
    (h : a ≤ b) (hb : (x.obj b).1 = .star) : (x.obj a).1 = .star :=
  eq_star_of_hom (x.map (homOfLE h)).1 hb

variable (P m) in
/-- The chains that avoid the cone point or miss a level. -/
def base : (nerve (WithInitial P × Fin (m + 1))).Subcomplex where
  obj n := {x | (∀ i, ((x : ComposableArrows _ _).obj i).1 ≠ .star) ∨
    ∃ l, ∀ i, ((x : ComposableArrows _ _).obj i).2 ≠ l}
  map θ x hx := hx.imp (fun h i => h _) fun ⟨l, h⟩ => ⟨l, fun i => h _⟩

variable (P m) in
/-- The chains that miss some level at the cone point. -/
def punctured : (nerve (WithInitial P × Fin (m + 1))).Subcomplex where
  obj n := {x | ∃ l, ∀ i, (x : ComposableArrows _ _).obj i ≠ (.star, l)}
  map θ x hx := hx.imp fun l h i => h _

/-- The base lies in the punctured cylinder. -/
theorem base_le_punctured : base P m ≤ punctured P m := by
  rintro n x (h | ⟨l, h⟩)
  · exact ⟨0, fun i hi => h i (congrArg Prod.fst hi)⟩
  · exact ⟨l, fun i hi => h i (congrArg Prod.snd hi)⟩

/-- `b` is the highest level of the chain `x` at the cone point. -/
def IsTop (x : ComposableArrows (WithInitial P × Fin (m + 1)) d) (b : Fin (m + 1)) : Prop :=
  (∃ i, x.obj i = (.star, b)) ∧ ∀ i, (x.obj i).1 = .star → (x.obj i).2 ≤ b

/-- The arrow `k` of the chain `x` leaves the level `b`. -/
def IsCross (x : ComposableArrows (WithInitial P × Fin (m + 1)) d) (b : Fin (m + 1))
    (k : Fin d) : Prop :=
  (x.obj k.castSucc).2 = b ∧ b < (x.obj k.succ).2

/-- The component of the arrow `k` of the chain `x` is an identity. -/
def IsFlat (x : ComposableArrows (WithInitial P × Fin (m + 1)) d) (k : Fin d) : Prop :=
  fstArr x k.castSucc k.succ k.castSucc_le_succ = Arrow.mk (𝟙 (x.obj k.castSucc).1)

variable {x : ComposableArrows (WithInitial P × Fin (m + 1)) d} {b b' : Fin (m + 1)} {k k' : Fin d}

/-- The highest level at the cone point is unique. -/
theorem IsTop.eq (h : IsTop x b) (h' : IsTop x b') : b = b' := by
  obtain ⟨⟨i, hi⟩, hmax⟩ := h
  obtain ⟨⟨j, hj⟩, hmax'⟩ := h'
  have h₁ := hmax' i (congrArg Prod.fst hi)
  have h₂ := hmax j (congrArg Prod.fst hj)
  rw [hi] at h₁
  rw [hj] at h₂
  exact le_antisymm h₁ h₂

/-- A chain leaves a level once. -/
theorem IsCross.eq (h : IsCross x b k) (h' : IsCross x b k') : k = k' := by
  have : ∀ {i j : Fin d}, IsCross x b i → IsCross x b j → ¬ i < j := fun {i j} hi hj hij => by
    have := level_mono x (show i.succ ≤ j.castSucc by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
    rw [hj.1] at this
    exact absurd (hi.2.trans_le this) (lt_irrefl _)
  exact le_antisymm (not_lt.1 (this h' h)) (not_lt.1 (this h h'))

/-- The source of a flat arrow that leaves the top level is not the cone point. -/
theorem fst_ne_star_of_flat (ht : IsTop x b) (hc : IsCross x b k) (hf : IsFlat x k) :
    (x.obj k.castSucc).1 ≠ .star := fun h => by
  have : (x.obj k.succ).1 = .star := (congrArg Comma.right hf).trans h
  exact absurd (hc.2.trans_le (ht.2 _ this)) (lt_irrefl _)

/-- A chain outside the base has a top level at the cone point. -/
theorem exists_isTop (hx : x ∉ (base P m).obj (op ⦋d⦌)) : ∃ b, IsTop x b := by
  classical
  change ¬ (_ ∨ _) at hx
  rw [not_or, not_forall] at hx
  obtain ⟨i, hi⟩ := hx.1
  let s := (Finset.univ.filter fun i => (x.obj i).1 = WithInitial.star).image fun i => (x.obj i).2
  have hs : s.Nonempty := ⟨_, Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, not_not.1 hi⟩)⟩
  obtain ⟨j, hj, hjs⟩ := Finset.mem_image.1 (s.max'_mem hs)
  refine ⟨s.max' hs, ⟨j, Prod.ext (Finset.mem_filter.1 hj).2 hjs⟩, fun a ha => ?_⟩
  exact s.le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩))

/-- A chain outside the base and inside the punctured cylinder leaves its top level. -/
theorem exists_isCross (hx : x ∉ (base P m).obj (op ⦋d⦌))
    (hx' : x ∈ (punctured P m).obj (op ⦋d⦌)) (ht : IsTop x b) : ∃ k, IsCross x b k := by
  classical
  obtain ⟨⟨c, hc⟩, hmax⟩ := ht
  have hc₁ : (x.obj c).1 = .star := congrArg Prod.fst hc
  have hc₂ : (x.obj c).2 = b := congrArg Prod.snd hc
  change ¬ (_ ∨ _) at hx
  rw [not_or] at hx
  have hlevel : ∀ l, ∃ i, (x.obj i).2 = l := fun l => by
    by_contra h
    exact hx.2 ⟨l, fun i hi => h ⟨i, hi⟩⟩
  obtain ⟨l, hl⟩ := hx'
  have hbl : b < l := by
    refine lt_of_not_ge fun hlb => ?_
    obtain ⟨i, hi⟩ := hlevel l
    by_cases hs : (x.obj i).1 = .star
    · exact hl i (Prod.ext hs hi)
    · rcases le_total c i with hci | hic
      · have := level_mono x hci
        rw [hc₂, hi] at this
        exact hl c (Prod.ext hc₁ (hc₂.trans (le_antisymm this hlb)))
      · exact hs (fst_eq_star x hic hc₁)
  obtain ⟨i₀, hi₀⟩ := hlevel l
  let s := Finset.univ.filter fun i => b < (x.obj i).2
  have hs : s.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀.symm ▸ hbl⟩⟩
  have hmin := (Finset.mem_filter.1 (s.min'_mem hs)).2
  have hc0 : c < s.min' hs := lt_of_not_ge fun h => by
    have := level_mono x h
    rw [hc₂] at this
    exact absurd (hmin.trans_le this) (lt_irrefl _)
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hc0)
  rw [← hk] at hmin hc0
  refine ⟨k, le_antisymm (not_lt.1 fun h => ?_) ?_, hmin⟩
  · have := s.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ k.castSucc, h⟩)
    rw [← hk] at this
    exact absurd this (not_le.2 k.castSucc_lt_succ)
  · exact hc₂.symm.le.trans (level_mono x (Fin.le_castSucc_iff.2 hc0))

variable (P m) in
/-- The base as a subcomplex of the punctured cylinder. -/
abbrev relBase : (punctured P m : SSet.{max u v}).Subcomplex :=
  (base P m).preimage (punctured P m).ι

variable (P m) in
/-- A chain of the punctured cylinder outside the base whose arrow out of the top level is
flat, with the position of that arrow. -/
structure Cell where
  /-- the dimension less two -/
  n : ℕ
  /-- the chain -/
  chain : (punctured P m : SSet.{max u v}) _⦋n + 2⦌
  /-- the arrow out of the top level is the one after this position -/
  t : Fin (n + 1)
  /-- the top level -/
  top : Fin (m + 1)
  nonDegenerate : chain.1 ∈ (nerve (WithInitial P × Fin (m + 1))).nonDegenerate (n + 2)
  notMem : chain.1 ∉ (base P m).obj (op ⦋n + 2⦌)
  isTop : IsTop (chain.1 : ComposableArrows _ _) top
  isCross : IsCross (chain.1 : ComposableArrows _ _) top t.succ
  isFlat : IsFlat (chain.1 : ComposableArrows _ _) t.succ

namespace Cell

variable (s : Cell P m)

/-- The chain as composable arrows. -/
abbrev arrows : ComposableArrows (WithInitial P × Fin (m + 1)) (s.n + 2) := s.chain.1

/-- The face opposite to the source of the flat arrow. -/
abbrev faceArrows : ComposableArrows (WithInitial P × Fin (m + 1)) (s.n + 1) :=
  (nerve (WithInitial P × Fin (m + 1))).δ s.t.succ.castSucc s.chain.1

/-- The source of the flat arrow is not the cone point. -/
theorem fst_ne_star : (s.arrows.obj s.t.succ.castSucc).1 ≠ .star :=
  fst_ne_star_of_flat s.isTop s.isCross s.isFlat

/-- The position of the cone point at the top level precedes the flat arrow. -/
theorem exists_top_lt :
    ∃ c, s.arrows.obj c = (.star, s.top) ∧ c < s.t.succ.castSucc := by
  obtain ⟨c, hc⟩ := s.isTop.1
  exact ⟨c, hc, lt_of_not_ge fun h => s.fst_ne_star (fst_eq_star _ h (congrArg Prod.fst hc))⟩

/-- The face has the same top level. -/
theorem faceArrows_isTop : IsTop s.faceArrows s.top := by
  obtain ⟨c, hc, hct⟩ := s.exists_top_lt
  obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hct.ne
  exact ⟨⟨c', hc⟩, fun i hi => s.isTop.2 _ hi⟩

/-- The level before the flat arrow is the top level. -/
theorem level_pred : (s.arrows.obj s.t.castSucc.castSucc).2 = s.top := by
  obtain ⟨c, hc, hct⟩ := s.exists_top_lt
  refine le_antisymm ((level_mono _ (by simp [Fin.le_def])).trans s.isCross.1.le) ?_
  have := level_mono s.arrows (show c ≤ s.t.castSucc.castSucc by
    simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hct ⊢; omega)
  rwa [hc] at this

/-- The position before the removed one. -/
theorem succAbove_castSucc :
    s.t.succ.castSucc.succAbove s.t.castSucc = s.t.castSucc.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])

/-- The position after the removed one. -/
theorem succAbove_succ : s.t.succ.castSucc.succAbove s.t.succ = s.t.succ.succ :=
  Fin.succAbove_of_le_castSucc _ _ le_rfl

/-- The face leaves the top level at the position before the removed one. -/
theorem faceArrows_isCross : IsCross s.faceArrows s.top s.t := by
  constructor
  · change (s.arrows.obj (s.t.succ.castSucc.succAbove s.t.castSucc)).2 = _
    rw [s.succAbove_castSucc]; exact s.level_pred
  · change _ < (s.arrows.obj (s.t.succ.castSucc.succAbove s.t.succ)).2
    rw [s.succAbove_succ]; exact s.isCross.2

/-- The component of the crossing arrow of the face is that of the arrow before the removed
position. -/
theorem fstArr_faceArrows :
    fstArr s.faceArrows s.t.castSucc s.t.succ s.t.castSucc_le_succ =
      fstArr s.arrows s.t.castSucc.castSucc s.t.succ.castSucc (by simp [Fin.le_def]) := by
  refine Eq.trans (fstArr_congr s.arrows s.succAbove_castSucc s.succAbove_succ _
    (by simp [Fin.le_def]; omega)) ?_
  have hab : s.t.castSucc.castSucc ≤ s.t.succ.castSucc := by simp [Fin.le_def]
  have hbc : s.t.succ.castSucc ≤ s.t.succ.succ := s.t.succ.castSucc_le_succ
  have key : fstArr s.arrows _ _ (hab.trans hbc) =
      Arrow.mk ((s.arrows.map (homOfLE hab)).1 ≫ (s.arrows.map (homOfLE hbc)).1) :=
    congrArg (fun f : Arrow (WithInitial P × Fin (m + 1)) => Arrow.mk f.hom.1)
      (arr_eq_comp s.arrows hab hbc)
  refine key.trans ?_
  rw [arrow_comp_congr (f' := (s.arrows.map (homOfLE hab)).1) rfl s.isFlat, Category.comp_id]
  rfl

/-- The face is not flat. -/
theorem not_isFlat_faceArrows : ¬ IsFlat s.faceArrows s.t := fun h => by
  rw [IsFlat, s.fstArr_faceArrows] at h
  refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 s.nonDegenerate
    ((NerveChain.mem_degenerate_iff _).2 ⟨s.t.castSucc, ?_⟩)
  refine arrow_ext ?_ rfl ?_
  · refine Eq.trans (fstArr_congr s.arrows rfl (Fin.succ_castSucc s.t) _ _) (h.trans ?_)
    exact congrArg (fun i => Arrow.mk (𝟙 (s.arrows.obj i).1)) s.succAbove_castSucc
  · change (s.arrows.obj s.t.castSucc.succ).2 = _
    rw [Fin.succ_castSucc]
    exact s.isCross.1.trans s.level_pred.symm

/-- The face is nondegenerate. -/
theorem faceArrows_nonDegenerate :
    (s.faceArrows : (nerve (WithInitial P × Fin (m + 1))) _⦋s.n + 1⦌) ∈
      (nerve (WithInitial P × Fin (m + 1))).nonDegenerate (s.n + 1) := by
  refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 fun h => ?_
  obtain ⟨j, hj⟩ := (NerveChain.mem_degenerate_iff _).1 h
  by_cases hjt : j = s.t
  · subst hjt
    have h₂ : (s.faceArrows.obj s.t.succ).2 = (s.faceArrows.obj s.t.castSucc).2 :=
      congrArg (fun f : Arrow (WithInitial P × Fin (m + 1)) => f.right.2) hj
    exact absurd (h₂.trans s.faceArrows_isCross.1).symm s.faceArrows_isCross.2.ne
  · refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 s.nonDegenerate
      ((NerveChain.mem_degenerate_iff _).2 ?_)
    rcases lt_or_gt_of_ne hjt with hlt | hgt
    · have e₁ : s.t.succ.castSucc.succAbove j.castSucc = j.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega)
      have e₂ : s.t.succ.castSucc.succAbove j.succ = j.castSucc.succ :=
        (Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega)).trans
          (Fin.succ_castSucc j).symm
      exact ⟨j.castSucc, ((arr_congr s.arrows e₁ e₂ _ _).symm.trans hj).trans
        (congrArg (fun i => Arrow.mk (𝟙 (s.arrows.obj i))) e₁)⟩
    · have e₁ : s.t.succ.castSucc.succAbove j.castSucc = j.succ.castSucc :=
        (Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega)).trans
          (Fin.succ_castSucc j)
      have e₂ : s.t.succ.castSucc.succAbove j.succ = j.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega)
      exact ⟨j.succ, ((arr_congr s.arrows e₁ e₂ _ _).symm.trans hj).trans
        (congrArg (fun i => Arrow.mk (𝟙 (s.arrows.obj i))) e₁)⟩

/-- The face is outside the base. -/
theorem faceArrows_notMem :
    (s.faceArrows : (nerve (WithInitial P × Fin (m + 1))) _⦋s.n + 1⦌) ∉
      (base P m).obj (op ⦋s.n + 1⦌) := by
  refine fun h => s.notMem ?_
  rcases h with h | ⟨l, h⟩
  · obtain ⟨c, hc, hct⟩ := s.exists_top_lt
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hct.ne
    exact absurd (congrArg Prod.fst hc) (h c')
  · refine Or.inr ⟨l, fun i => ?_⟩
    by_cases hi : i = s.t.succ.castSucc
    · subst hi
      obtain ⟨c, hc, hct⟩ := s.exists_top_lt
      obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hct.ne
      exact (s.isCross.1.trans (congrArg Prod.snd hc).symm).trans_ne (h c')
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      exact h i'

/-- A cell with the same chain is the same cell. -/
theorem eq_of_chain {s s' : Cell P m}
    (h : (S.mk s.chain : (punctured P m : SSet.{max u v}).S) = S.mk s'.chain) : s = s' := by
  obtain ⟨n, x, t, b, h₁, h₂, h₃, h₄, h₅⟩ := s
  obtain ⟨n', x', t', b', h₁', h₂', h₃', h₄', h₅'⟩ := s'
  obtain rfl : n = n' := by simpa using congrArg S.dim h
  obtain rfl : x = x' := by simpa using h
  obtain rfl := h₃.eq h₃'
  obtain rfl := Fin.succ_injective _ (h₄.eq h₄')
  rfl

/-- A cell with the same face is the same cell. -/
theorem eq_of_face {s s' : Cell P m}
    (h : (S.mk ((punctured P m : SSet.{max u v}).δ s.t.succ.castSucc s.chain) :
      (punctured P m : SSet.{max u v}).S) =
        S.mk ((punctured P m : SSet.{max u v}).δ s'.t.succ.castSucc s'.chain)) : s = s' := by
  refine eq_of_chain ?_
  have ht := s.faceArrows_isTop
  have hc := s.faceArrows_isCross
  have hf := s.fstArr_faceArrows
  obtain ⟨n, x, t, b, h₁, h₂, h₃, h₄, h₅⟩ := s
  obtain ⟨n', x', t', b', h₁', h₂', h₃', h₄', h₅'⟩ := s'
  let s' : Cell P m := ⟨n', x', t', b', h₁', h₂', h₃', h₄', h₅'⟩
  obtain rfl : n = n' := by simpa using congrArg S.dim h
  have hface : (nerve (WithInitial P × Fin (m + 1))).δ t.succ.castSucc x.1 =
      (nerve (WithInitial P × Fin (m + 1))).δ t'.succ.castSucc x'.1 :=
    congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))
  dsimp only [faceArrows, arrows] at ht hc hf
  rw [hface] at ht hc
  obtain rfl : b = b' := ht.eq s'.faceArrows_isTop
  obtain rfl : t = t' := hc.eq s'.faceArrows_isCross
  have hff : fstArr (x.1 : ComposableArrows _ _) t.castSucc.castSucc t.succ.castSucc
      (by simp [Fin.le_def]) = fstArr (x'.1 : ComposableArrows _ _) t.castSucc.castSucc
        t.succ.castSucc (by simp [Fin.le_def]) :=
    (hf.symm.trans (fstArr_eq_of_arr_eq (congrArg
      (fun z : ComposableArrows _ (n + 1) => arr z t.castSucc t.succ t.castSucc_le_succ)
      hface))).trans s'.fstArr_faceArrows
  refine congrArg S.mk (Subtype.ext (eq_of_face_eq t hface ?_ ?_))
  · refine arrow_ext ?_ ?_ ?_
    · exact (fstArr_congr _ rfl (Fin.succ_castSucc t) _ _).trans
        (hff.trans (fstArr_congr _ rfl (Fin.succ_castSucc t).symm _ _))
    · exact (⟨n, x, t, b, h₁, h₂, h₃, h₄, h₅⟩ : Cell P m).level_pred.trans s'.level_pred.symm
    · rw [Fin.succ_castSucc]; exact h₄.1.trans h₄'.1.symm
  · refine arrow_ext (h₅.trans (Eq.trans ?_ h₅'.symm)) (h₄.1.trans h₄'.1.symm) ?_
    · exact congrArg (fun X => Arrow.mk (𝟙 X)) (congrArg Comma.right hff)
    · have := congrArg (fun z : ComposableArrows _ (n + 1) => (z.obj t.succ).2) hface
      change ((x.1 : ComposableArrows _ _).obj (t.succ.castSucc.succAbove t.succ)).2 =
        ((x'.1 : ComposableArrows _ _).obj (t.succ.castSucc.succAbove t.succ)).2 at this
      rwa [Fin.succAbove_of_le_castSucc _ _ le_rfl] at this

/-- A cell is not the face of a cell. -/
theorem ne_face (s s' : Cell P m) :
    (S.mk s.chain : (punctured P m : SSet.{max u v}).S) ≠
      S.mk ((punctured P m : SSet.{max u v}).δ s'.t.succ.castSucc s'.chain) := fun h => by
  have ht := s'.faceArrows_isTop
  have hc := s'.faceArrows_isCross
  have hf := s'.not_isFlat_faceArrows
  obtain ⟨n, x, t, b, h₁, h₂, h₃, h₄, h₅⟩ := s
  obtain ⟨n', x', t', b', h₁', h₂', h₃', h₄', h₅'⟩ := s'
  obtain rfl : n' = n + 1 := by
    have := congrArg S.dim h
    simp at this
    omega
  have hface : x.1 = (nerve (WithInitial P × Fin (m + 1))).δ t'.succ.castSucc x'.1 :=
    congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))
  dsimp only [faceArrows, arrows] at ht hc hf
  rw [← hface] at ht hc hf
  obtain rfl := h₃.eq ht
  obtain rfl := h₄.eq hc
  exact hf h₅

end Cell

/-- A chain with a cross that is not flat extends to a cell. -/
theorem exists_cell {n : ℕ} (x : (punctured P m : SSet.{max u v}) _⦋n + 1⦌)
    (hnd : x.1 ∈ (nerve (WithInitial P × Fin (m + 1))).nonDegenerate (n + 1))
    (hx : x.1 ∉ (base P m).obj (op ⦋n + 1⦌)) {b : Fin (m + 1)} {k : Fin (n + 1)}
    (ht : IsTop (x.1 : ComposableArrows _ _) b) (hc : IsCross (x.1 : ComposableArrows _ _) b k)
    (hf : ¬ IsFlat (x.1 : ComposableArrows _ _) k) :
    ∃ s : Cell P m, S.mk x =
      (S.mk ((punctured P m : SSet.{max u v}).δ s.t.succ.castSucc s.chain) :
        (punctured P m : SSet.{max u v}).S) := by
  let c : ComposableArrows (WithInitial P × Fin (m + 1)) (n + 1) := x.1
  let e : c.obj k.castSucc ⟶ c.obj k.succ := c.map (homOfLE k.castSucc_le_succ)
  let u : c.obj k.castSucc ⟶ ((c.obj k.succ).1, b) := (e.1, homOfLE hc.1.le)
  let w : ((c.obj k.succ).1, b) ⟶ c.obj k.succ := (𝟙 _, homOfLE hc.2.le)
  obtain ⟨y, hy, hu, hw⟩ := exists_insert c k u w
    (Prod.ext (Category.comp_id _) (Subsingleton.elim _ _))
  have hobj : ∀ i : Fin (n + 3), y.obj i = ((c.obj k.succ).1, b) ∨ ∃ i', y.obj i = c.obj i' := by
    intro i
    by_cases hi : i = k.succ.castSucc
    · subst hi; exact Or.inl (congrArg Comma.left hw)
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      exact Or.inr ⟨i', congrArg (fun z : ComposableArrows _ (n + 1) => z.obj i') hy⟩
  have hy' : ∀ i, y.obj (k.succ.castSucc.succAbove i) = c.obj i := fun i =>
    congrArg (fun z : ComposableArrows _ (n + 1) => z.obj i) hy
  have hns : (c.obj k.succ).1 ≠ .star := fun h =>
    absurd (hc.2.trans_le (ht.2 _ h)) (lt_irrefl _)
  have hmem : y ∈ (punctured P m).obj (op ⦋n + 2⦌) := by
    obtain ⟨l, hl⟩ := x.2
    refine ⟨l, fun i hi => ?_⟩
    rcases hobj i with h | ⟨i', h⟩
    · exact hns (congrArg Prod.fst (h.symm.trans hi))
    · exact hl i' (h.symm.trans hi)
  have hnot : y ∉ (base P m).obj (op ⦋n + 2⦌) := fun h => hx (by
    exact (congrArg (fun z : (nerve (WithInitial P × Fin (m + 1))) _⦋n + 1⦌ =>
      z ∈ (base P m).obj (op ⦋n + 1⦌)) hy).mp
        ((base P m).map (SimplexCategory.δ k.succ.castSucc).op h))
  have htop : IsTop y b := by
    refine ⟨?_, fun i hi => ?_⟩
    · obtain ⟨i, hi⟩ := ht.1
      exact ⟨_, (hy' i).trans hi⟩
    · rcases hobj i with h | ⟨i', h⟩
      · exact absurd (congrArg Prod.fst h ▸ hi) hns
      · rw [h] at hi ⊢; exact ht.2 i' hi
  have hk : y.obj k.succ.castSucc = ((c.obj k.succ).1, b) := congrArg Comma.left hw
  have hk' : y.obj k.succ.succ = c.obj k.succ := congrArg Comma.right hw
  have hcross : IsCross y b k.succ :=
    ⟨congrArg Prod.snd hk, by rw [hk']; exact hc.2⟩
  have hflat : IsFlat y k.succ :=
    (congrArg (fun f : Arrow (WithInitial P × Fin (m + 1)) => Arrow.mk f.hom.1) hw).trans
      (congrArg (fun X : WithInitial P × Fin (m + 1) => Arrow.mk (𝟙 X.1)) hk).symm
  have hndy : (y : (nerve (WithInitial P × Fin (m + 1))) _⦋n + 2⦌) ∈
      (nerve (WithInitial P × Fin (m + 1))).nonDegenerate (n + 2) := by
    refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 fun h => ?_
    obtain ⟨j, hj⟩ := (NerveChain.mem_degenerate_iff _).1 h
    rcases lt_trichotomy (j : ℕ) k with h | h | h
    · refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 hnd
        ((NerveChain.mem_degenerate_iff _).2 ⟨⟨j, by omega⟩, ?_⟩)
      let j' : Fin (n + 1) := ⟨j, by omega⟩
      have e₁ : k.succ.castSucc.succAbove j'.castSucc = j.castSucc :=
        (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, j']; omega)).trans (Fin.ext rfl)
      have e₂ : k.succ.castSucc.succAbove j'.succ = j.succ :=
        (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, j']; omega)).trans (Fin.ext rfl)
      refine ((congrArg (fun z : ComposableArrows _ (n + 1) =>
        arr z j'.castSucc j'.succ j'.castSucc_le_succ) hy).symm.trans
          ((arr_congr y e₁ e₂ _ _).trans hj)).trans ?_
      exact congrArg (fun X => Arrow.mk (𝟙 X)) ((congrArg y.obj e₁).symm.trans (hy' _))
    · obtain rfl : j = k.castSucc := Fin.ext h
      have hj' := hu.symm.trans hj
      have hX : y.obj k.castSucc.castSucc = c.obj k.castSucc := congrArg Comma.left hu
      exact hf ((congrArg (fun f : Arrow (WithInitial P × Fin (m + 1)) => Arrow.mk f.hom.1)
        hj').trans (congrArg (fun X : WithInitial P × Fin (m + 1) => Arrow.mk (𝟙 X.1)) hX))
    · by_cases h' : (j : ℕ) = k + 1
      · obtain rfl : j = k.succ := Fin.ext (by simpa using h')
        have := congrArg (fun f : Arrow (WithInitial P × Fin (m + 1)) => f.right.2) hj
        exact absurd ((hcross.1.symm.trans this.symm)) hcross.2.ne
      · refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 hnd
          ((NerveChain.mem_degenerate_iff _).2 ⟨⟨j - 1, by omega⟩, ?_⟩)
        let j' : Fin (n + 1) := ⟨j - 1, by omega⟩
        have e₁ : k.succ.castSucc.succAbove j'.castSucc = j.castSucc :=
          (Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, j']; omega)).trans
            (Fin.ext (by simp [j']; omega))
        have e₂ : k.succ.castSucc.succAbove j'.succ = j.succ :=
          (Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, j']; omega)).trans
            (Fin.ext (by simp [j']; omega))
        refine ((congrArg (fun z : ComposableArrows _ (n + 1) =>
          arr z j'.castSucc j'.succ j'.castSucc_le_succ) hy).symm.trans
            ((arr_congr y e₁ e₂ _ _).trans hj)).trans ?_
        exact congrArg (fun X => Arrow.mk (𝟙 X)) ((congrArg y.obj e₁).symm.trans (hy' _))
  exact ⟨⟨n, ⟨y, hmem⟩, k, b, hndy, hnot, htop, hcross, hflat⟩,
    congrArg S.mk (Subtype.ext hy.symm)⟩

variable (P m) in
/-- The pairing of the chains of the punctured cylinder outside the base. -/
noncomputable def pairingCore : (relBase P m).PairingCore where
  ι := Cell P m
  dim s := s.n + 1
  simplex s := s.chain
  index s := s.t.succ.castSucc
  nonDegenerate₁ s := (Subcomplex.mem_nonDegenerate_iff _ s.chain).2 s.nonDegenerate
  nonDegenerate₂ s := (Subcomplex.mem_nonDegenerate_iff _ _).2 s.faceArrows_nonDegenerate
  notMem₁ s := s.notMem
  notMem₂ s := s.faceArrows_notMem
  injective_type₁' h := Cell.eq_of_chain h
  injective_type₂' h := Cell.eq_of_face h
  type₁_ne_type₂' s t := Cell.ne_face s t
  surjective' z := by
    obtain ⟨d, x, hnd, hx, rfl⟩ := z.mk_surjective
    obtain ⟨b, ht⟩ := exists_isTop (x := x.1) hx
    obtain ⟨k, hc⟩ := exists_isCross (x := x.1) hx x.2 ht
    obtain _ | n := d
    · exact k.elim0
    by_cases hf : IsFlat (x.1 : ComposableArrows _ _) k
    · have hk : k ≠ 0 := fun h => by
        subst h
        obtain ⟨c, hc'⟩ := ht.1
        exact fst_ne_star_of_flat ht hc hf
          (fst_eq_star _ (Fin.zero_le c) (congrArg Prod.fst hc'))
      obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 hk
      obtain _ | n := n
      · exact t.elim0
      exact ⟨⟨n, x, t, b, (Subcomplex.mem_nonDegenerate_iff _ x).1 hnd, hx, ht, hc, hf⟩,
        Or.inl rfl⟩
    · obtain ⟨s, hs⟩ := exists_cell x ((Subcomplex.mem_nonDegenerate_iff _ x).1 hnd) hx ht hc hf
      exact ⟨s, Or.inr hs⟩

/-- A face of a cell that equals its paired face is that face. -/
theorem Cell.eq_index (s : Cell P m) (j : Fin (s.n + 3))
    (h : (nerve (WithInitial P × Fin (m + 1))).δ j s.chain.1 = s.faceArrows) :
    j = s.t.succ.castSucc := by
  by_contra hne
  have hobj : s.arrows.obj (j.succAbove s.t.succ) = s.arrows.obj s.t.succ.succ :=
    (congrArg (fun z : ComposableArrows _ (s.n + 1) => z.obj s.t.succ) h).trans
      (congrArg s.arrows.obj s.succAbove_succ)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt
    have e₁ : j.succAbove s.t.castSucc = s.t.succ.castSucc :=
      (Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)).trans (Fin.ext rfl)
    have e₂ : j.succAbove s.t.succ = s.t.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)
    refine s.not_isFlat_faceArrows ?_
    refine (fstArr_eq_of_arr_eq (congrArg (fun z : ComposableArrows _ (s.n + 1) =>
      arr z s.t.castSucc s.t.succ s.t.castSucc_le_succ) h.symm)).trans
      ((fstArr_congr s.arrows e₁ e₂ _ s.t.succ.castSucc_le_succ).trans (s.isFlat.trans ?_))
    exact congrArg (fun X : WithInitial P × Fin (m + 1) => Arrow.mk (𝟙 X.1))
      ((congrArg s.arrows.obj e₁).symm.trans
        (congrArg (fun z : ComposableArrows _ (s.n + 1) => z.obj s.t.castSucc) h))
  · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hgt
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)] at hobj
    exact absurd (s.isCross.1.symm.trans (congrArg Prod.snd hobj)) s.isCross.2.ne

instance : (pairingCore P m).IsProper where
  isUniquelyCodimOneFace s := by
    refine (S.IsUniquelyCodimOneFace.iff _ _).2 ⟨s.t.succ.castSucc, rfl, fun j hj => ?_⟩
    exact s.eq_index j (congrArg Subtype.val hj)

instance : (pairingCore P m).IsInner where
  ne_zero s := fun h => by simpa [pairingCore] using congrArg Fin.val h
  ne_last s := fun h => by
    have := congrArg Fin.val h
    simp [pairingCore] at this
    omega

/-- A face of a cell that leaves a top level without being flat has a lower top level, or
leaves it at a later position, unless it is the paired face. -/
theorem Cell.lt_of_face (s : Cell P m) (j : Fin (s.n + 3)) (hj : j ≠ s.t.succ.castSucc)
    {z : ComposableArrows (WithInitial P × Fin (m + 1)) (s.n + 1)}
    (hz : (nerve (WithInitial P × Fin (m + 1))).δ j s.chain.1 = z) {b : Fin (m + 1)}
    {t : Fin (s.n + 1)} (ht : IsTop z b) (hc : IsCross z b t) (hf : ¬ IsFlat z t) :
    b < s.top ∨ b = s.top ∧ s.t < t := by
  subst hz
  obtain ⟨i, hi⟩ := ht.1
  have hb : b ≤ s.top :=
    (congrArg Prod.snd hi).symm.le.trans (s.isTop.2 (j.succAbove i) (congrArg Prod.fst hi))
  refine hb.lt_or_eq.imp_right fun hb => ⟨hb, ?_⟩
  subst hb
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exfalso
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt
    have e₁ : j.succAbove s.t.castSucc = s.t.succ.castSucc :=
      (Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)).trans (Fin.ext rfl)
    have e₂ : j.succAbove s.t.succ = s.t.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)
    obtain rfl : t = s.t := hc.eq ⟨(congrArg (fun i => (s.arrows.obj i).2) e₁).trans
      s.isCross.1, s.isCross.2.trans_le (congrArg (fun i => (s.arrows.obj i).2) e₂).symm.le⟩
    exact hf ((fstArr_congr s.arrows e₁ e₂ _ _).trans (s.isFlat.trans
      (congrArg (fun i => Arrow.mk (𝟙 (s.arrows.obj i).1)) e₁).symm))
  · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hgt
    by_contra hle
    rw [Fin.lt_def] at hle
    have h₁ := level_mono s.arrows (show j.succAbove t.succ ≤ s.t.succ.castSucc by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
    exact absurd (hc.2.trans_le (h₁.trans s.isCross.1.le)) (lt_irrefl _)

/-- Two cells of one dimension, one with its face a face of the other. -/
theorem Cell.rank_lt {s s' : Cell P m} (hn : s.n = s'.n) (hne : s ≠ s') (j : Fin (s'.n + 3))
    (h : (S.mk ((punctured P m : SSet.{max u v}).δ j s'.chain) :
      (punctured P m : SSet.{max u v}).S) =
        S.mk ((punctured P m : SSet.{max u v}).δ s.t.succ.castSucc s.chain)) :
    s.top < s'.top ∨ s.top = s'.top ∧ (s'.t : ℕ) < s.t := by
  have hj : j ≠ s'.t.succ.castSucc := fun e => hne (Cell.eq_of_face (e ▸ h).symm)
  have ht := s.faceArrows_isTop
  have hc := s.faceArrows_isCross
  have hf := s.not_isFlat_faceArrows
  obtain ⟨n, x, t, b, h₁, h₂, h₃, h₄, h₅⟩ := s
  obtain rfl : n = s'.n := hn
  exact s'.lt_of_face j hj (congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))) ht hc hf

/-- The face of the ancestor is a face of codimension one of the cell. -/
theorem exists_face {s s' : Cell P m} (hn : s.n = s'.n)
    (h : (pairingCore P m).AncestralRel s s') :
    ∃ j : Fin (s'.n + 3), (S.mk ((punctured P m : SSet.{max u v}).δ j s'.chain) :
      (punctured P m : SSet.{max u v}).S) =
        S.mk ((punctured P m : SSet.{max u v}).δ s.t.succ.castSucc s.chain) := by
  obtain ⟨f, hf, hfe⟩ := SSet.N.le_iff_exists_mono.1 h.2.le
  obtain ⟨n, x, t, b, h₁, h₂, h₃, h₄, h₅⟩ := s
  obtain rfl : n = s'.n := hn
  let f' : ⦋s'.n + 1⦌ ⟶ ⦋s'.n + 2⦌ := f
  have : Mono f' := hf
  obtain ⟨j, hj⟩ := SimplexCategory.eq_δ_of_mono f'
  refine ⟨j, congrArg S.mk ?_⟩
  change (punctured P m : SSet.{max u v}).map f'.op s'.chain = _ at hfe
  rwa [hj] at hfe

variable (P m) in
/-- Ancestors have a lower top level, or leave it at a later position. -/
noncomputable def weakRankFunction : (pairingCore P m).WeakRankFunction (ℕ ×ₗ ℕ) where
  rank := fun (s : Cell P m) => toLex ((s.top : ℕ), s.n - s.t)
  lt := fun {s s' : Cell P m} hss hdim => by
    have hn : s.n = s'.n := Nat.succ_injective hdim
    obtain ⟨j, hj⟩ := exists_face hn hss
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases Cell.rank_lt hn hss.1 j hj with hb | ⟨hb, ht⟩
    · exact Or.inl hb
    · have := s.t.isLt
      exact Or.inr ⟨congrArg Fin.val hb, by simp only; omega⟩

/-- The inclusion of the base in the punctured cylinder is inner anodyne. -/
theorem innerAnodyne_base : innerAnodyneExtensions (relBase P m).ι := by
  have := (weakRankFunction P m).isRegular
  exact (pairingCore P m).pairing.innerAnodyneExtensions

end InfinityCat.ConeCylinder
