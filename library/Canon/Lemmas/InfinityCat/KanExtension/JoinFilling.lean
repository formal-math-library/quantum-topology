import Canon.Lemmas.InfinityCat.KanExtension.JoinChains
import Canon.Lemmas.InfinityCat.KanExtension.Missing
import Canon.Lemmas.InfinityCat.NerveChainInsertion
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat

/-!
# Filling the base over a join with a simplex

Let `K₀` be a full subcategory of `K`.  In the nerve of `K ⋆ [n]` the chains on the vertex `0`
and the chains in `K₀` generate all chains by inner horns: a chain outside them has objects of
`K` followed by vertices of `[n]`, not all `0`, and is paired with the one that has the vertex
`0` inserted between these.  So a cone on `K` and a map on the nerve of `K₀ ⋆ [n]` in a
quasicategory, which agree, come from a map on the nerve of `K ⋆ [n]` (compare Lurie, *Higher
topos theory*, Lemma 4.3.2.7).

## Main results

* `InfinityCat.JoinFilling.innerAnodyneExtensions_base`
* `InfinityCat.JoinFilling.exists_base_extension`
-/

universe v u

open CategoryTheory Simplicial SimplexCategory SSet Opposite
open InfinityCat.NerveChain InfinityCat.JoinChains

namespace InfinityCat.JoinFilling

/-- Deleting a position that differs from both neighbours, which differ from each other, keeps
degeneracy. -/
theorem mem_degenerate_iff_face {E : Type u} [Category.{v} E] {d : ℕ}
    (y : ComposableArrows E (d + 2)) (t : Fin (d + 1))
    (h₀₁ : y.obj t.castSucc.castSucc ≠ y.obj t.succ.castSucc)
    (h₁₂ : y.obj t.succ.castSucc ≠ y.obj t.succ.succ)
    (h₀₂ : y.obj t.castSucc.castSucc ≠ y.obj t.succ.succ) :
    (y : (nerve E) _⦋d + 2⦌) ∈ (nerve E).degenerate (d + 2) ↔
      (nerve E).δ t.succ.castSucc y ∈ (nerve E).degenerate (d + 1) := by
  have hlo : ∀ j : Fin (d + 1), (j : ℕ) < t →
      t.succ.castSucc.succAbove j.castSucc = j.castSucc.castSucc ∧
        t.succ.castSucc.succAbove j.succ = j.castSucc.succ := fun j hj ↦
    ⟨Fin.succAbove_of_castSucc_lt _ _ (by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega),
      (Fin.succAbove_of_castSucc_lt _ _ (by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).trans
        (Fin.succ_castSucc j).symm⟩
  have hhi : ∀ j : Fin (d + 1), (t : ℕ) < j →
      t.succ.castSucc.succAbove j.castSucc = j.succ.castSucc ∧
        t.succ.castSucc.succAbove j.succ = j.succ.succ := fun j hj ↦
    ⟨(Fin.succAbove_of_le_castSucc _ _ (by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)).trans (Fin.succ_castSucc j),
      Fin.succAbove_of_le_castSucc _ _ (by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)⟩
  refine (NerveChain.mem_degenerate_iff _).trans (Iff.trans ?_
    (NerveChain.mem_degenerate_iff _).symm)
  constructor
  · rintro ⟨k, hk⟩
    rcases lt_trichotomy (k : ℕ) t with h | h | h
    · obtain ⟨e₁, e₂⟩ := hlo ⟨k, by omega⟩ h
      exact ⟨⟨k, by omega⟩, ((arr_congr y e₁ e₂ _ (Fin.castSucc_le_succ _)).trans hk).trans
        (congrArg (fun i ↦ Arrow.mk (𝟙 (y.obj i))) e₁.symm)⟩
    · obtain rfl : k = t.castSucc := Fin.ext h
      exact absurd ((congrArg Comma.right hk).symm.trans
        (congrArg y.obj (Fin.succ_castSucc t))) h₀₁
    · by_cases h' : (k : ℕ) = t + 1
      · obtain rfl : k = t.succ := Fin.ext (by simpa using h')
        exact absurd (congrArg Comma.right hk).symm h₁₂
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show k ≠ 0 from fun e ↦ by simp [e] at h)
        simp only [Fin.val_succ] at h h'
        obtain ⟨e₁, e₂⟩ := hhi j (by omega)
        exact ⟨j, ((arr_congr y e₁ e₂ _ (Fin.castSucc_le_succ _)).trans hk).trans
          (congrArg (fun i ↦ Arrow.mk (𝟙 (y.obj i))) e₁.symm)⟩
  · rintro ⟨j, hj⟩
    rcases lt_trichotomy (j : ℕ) t with h | h | h
    · obtain ⟨e₁, e₂⟩ := hlo j h
      exact ⟨j.castSucc, ((arr_congr y e₁ e₂ _ _).symm.trans hj).trans
        (congrArg (fun i ↦ Arrow.mk (𝟙 (y.obj i))) e₁)⟩
    · obtain rfl : j = t := Fin.ext h
      refine absurd ?_ h₀₂
      have e : y.obj (j.succ.castSucc.succAbove j.succ) =
          y.obj (j.succ.castSucc.succAbove j.castSucc) :=
        congrArg Comma.right hj
      rwa [Fin.succAbove_of_le_castSucc _ _ le_rfl,
        Fin.succAbove_of_castSucc_lt _ _ (by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega), eq_comm] at e
    · obtain ⟨e₁, e₂⟩ := hhi j h
      exact ⟨j.succ, ((arr_congr y e₁ e₂ _ _).symm.trans hj).trans
        (congrArg (fun i ↦ Arrow.mk (𝟙 (y.obj i))) e₁)⟩

variable {K : Type u} [Category.{v} K] {n d : ℕ}

/-- Arrows into `[n]` are determined by their ends. -/
theorem mk_eq_mk_of_right {a b a' b' : Join K (Fin (n + 1))} (f : a ⟶ b) (g : a' ⟶ b')
    (ha : a = a') (hb : b = b') {l : Fin (n + 1)} (hl : b = .right l) :
    Arrow.mk f = Arrow.mk g := by
  subst ha hb hl
  cases a
  · exact congrArg Arrow.mk (Subsingleton.elim f g)
  · exact congrArg Arrow.mk (ULift.ext f g (Subsingleton.elim _ _))

/-- After a vertex of `[n]` a chain stays in `[n]`, weakly increasing. -/
theorem exists_right_of_le (x : ComposableArrows (Join K (Fin (n + 1))) d) {i j : Fin (d + 1)}
    (h : i ≤ j) {l : Fin (n + 1)} (hl : x.obj i = .right l) :
    ∃ l', l ≤ l' ∧ x.obj j = .right l' := by
  have f := x.map (homOfLE h)
  rw [hl] at f
  rcases e : x.obj j with a | l' <;> rw [e] at f
  · exact (Join.false_of_right_to_left f).elim
  · exact ⟨l', leOfHom f.down, rfl⟩

/-- A chain as a simplex of the nerve. -/
abbrev toS (x : ComposableArrows (Join K (Fin (n + 1))) d) :
    (nerve (Join K (Fin (n + 1)))).S :=
  S.mk (X := nerve (Join K (Fin (n + 1)))) (dim := d) x

variable (P : K → Prop) (n) in
/-- The chains on the vertex `0` and the chains in `P`. -/
def base : (nerve (Join K (Fin (n + 1)))).Subcomplex :=
  onRight K {0} ⊔ onPart n P

/-- A cell: a chain outside the base with the vertex `0` right after the last object of `K`. -/
structure Cell (P : K → Prop) (n : ℕ) where
  /-- The dimension of the cell, less two. -/
  d : ℕ
  /-- The chain. -/
  chain : ComposableArrows (Join K (Fin (n + 1))) (d + 2)
  /-- The position before the vertex `0`. -/
  t : Fin (d + 1)
  exists_left : ∃ a, chain.obj t.castSucc.castSucc = .left a
  obj_zero : chain.obj t.succ.castSucc = .right 0
  nonDegenerate : (chain : (nerve (Join K (Fin (n + 1)))) _⦋d + 2⦌) ∈
    (nerve (Join K (Fin (n + 1)))).nonDegenerate (d + 2)
  notMem : (chain : (nerve (Join K (Fin (n + 1)))) _⦋d + 2⦌) ∉ (base n P).obj (op ⦋d + 2⦌)

namespace Cell

variable {P : K → Prop} (s : Cell P n)

/-- The face without the vertex `0`. -/
def face : ComposableArrows (Join K (Fin (n + 1))) (s.d + 1) :=
  (nerve (Join K (Fin (n + 1)))).δ s.t.succ.castSucc s.chain

/-- The face has the objects of the chain. -/
theorem face_obj (i : Fin (s.d + 2)) :
    s.face.obj i = s.chain.obj (s.t.succ.castSucc.succAbove i) :=
  rfl

/-- The vertex `0` occurs once. -/
theorem eq_of_obj_eq_zero {i : Fin (s.d + 3)} (h : s.chain.obj i = .right 0) :
    i = s.t.succ.castSucc := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨a, ha⟩ := s.exists_left
    obtain ⟨l, -, hl⟩ := exists_right_of_le s.chain (j := s.t.castSucc.castSucc)
      (by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega) h
    rw [ha] at hl
    cases hl
  · obtain ⟨l, -, hl⟩ := exists_right_of_le s.chain (Fin.castSucc_le_succ s.t.succ) s.obj_zero
    obtain ⟨l', hl', hi⟩ := exists_right_of_le s.chain (j := i)
      (by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega) hl
    obtain rfl : l' = 0 := Join.right.inj (hi.symm.trans h)
    obtain rfl : l = 0 := le_antisymm hl' (Fin.zero_le _)
    refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 s.nonDegenerate
      ((NerveChain.mem_degenerate_iff _).2 ⟨s.t.succ, mk_eq_mk_of_right _ _ rfl ?_ hl⟩)
    exact hl.trans s.obj_zero.symm

/-- After the vertex `0` comes a later vertex. -/
theorem exists_right_ne : ∃ l, l ≠ 0 ∧ s.chain.obj s.t.succ.succ = .right l := by
  obtain ⟨l, -, hl⟩ := exists_right_of_le s.chain (Fin.castSucc_le_succ s.t.succ) s.obj_zero
  refine ⟨l, fun e ↦ ?_, hl⟩
  exact (Fin.castSucc_lt_succ (i := s.t.succ)).ne' (s.eq_of_obj_eq_zero (e ▸ hl))

/-- The face has no vertex `0`. -/
theorem face_obj_ne (i : Fin (s.d + 2)) : s.face.obj i ≠ .right 0 := fun h ↦
  Fin.succAbove_ne _ _ (s.eq_of_obj_eq_zero h)

/-- The face is nondegenerate. -/
theorem face_nonDegenerate : (s.face : (nerve (Join K (Fin (n + 1)))) _⦋s.d + 1⦌) ∈
    (nerve (Join K (Fin (n + 1)))).nonDegenerate (s.d + 1) := by
  obtain ⟨a, ha⟩ := s.exists_left
  obtain ⟨l, hl0, hl⟩ := s.exists_right_ne
  refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 fun h ↦
    (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 s.nonDegenerate
      ((mem_degenerate_iff_face s.chain s.t ?_ ?_ ?_).2 h)
  · rw [ha, s.obj_zero]; exact fun e ↦ by cases e
  · rw [hl, s.obj_zero]; exact fun e ↦ hl0 (Join.right.inj e).symm
  · rw [ha, hl]; exact fun e ↦ by cases e

/-- The face is outside the base. -/
theorem face_notMem : (s.face : (nerve (Join K (Fin (n + 1)))) _⦋s.d + 1⦌) ∉
    (base n P).obj (op ⦋s.d + 1⦌) := by
  rintro (h | h) <;> refine s.notMem ?_
  · refine Or.inl fun i l hl ↦ ?_
    by_cases hi : i = s.t.succ.castSucc
    · subst hi; exact (Join.right.inj (s.obj_zero.symm.trans hl)).symm
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact h j l hl
  · refine Or.inr fun i ↦ ?_
    by_cases hi : i = s.t.succ.castSucc
    · subst hi
      change InPart P (s.chain.obj s.t.succ.castSucc)
      rw [s.obj_zero]; trivial
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact h j

/-- Cells with the same chain are equal. -/
theorem eq_of_chain {s s' : Cell P n}
    (h : toS s.chain =
      toS s'.chain) :
    s = s' := by
  have hz := s.obj_zero
  have hu := @s'.eq_of_obj_eq_zero
  obtain ⟨d, x, t, h₁, h₂, h₃, h₄⟩ := s
  obtain ⟨d', x', t', h₁', h₂', h₃', h₄'⟩ := s'
  obtain rfl : d = d' := by simpa using congrArg S.dim h
  obtain rfl : x = x' := eq_of_heq (congr_arg_heq S.simplex h)
  obtain rfl : t = t' := Fin.succ_injective _ (Fin.castSucc_injective _ (hu hz))
  rfl

/-- Cells with the same face are equal. -/
theorem eq_of_face {s s' : Cell P n}
    (h : toS s.face =
      toS s'.face) :
    s = s' := by
  refine eq_of_chain ?_
  obtain ⟨d, x, t, ⟨a, ha⟩, hx, h₃, h₄⟩ := s
  obtain ⟨d', x', t', ⟨a', ha'⟩, hx', h₃', h₄'⟩ := s'
  obtain rfl : d = d' := by simpa using congrArg S.dim h
  replace h : (nerve (Join K (Fin (n + 1)))).δ t.succ.castSucc x =
      (nerve (Join K (Fin (n + 1)))).δ t'.succ.castSucc x' := eq_of_heq (congr_arg_heq S.simplex h)
  have hobj : ∀ i, x.obj (t.succ.castSucc.succAbove i) = x'.obj (t'.succ.castSucc.succAbove i) :=
    fun i ↦ congrArg (fun z : ComposableArrows _ (d + 1) ↦ z.obj i) h
  have key : ∀ {y y' : ComposableArrows (Join K (Fin (n + 1))) (d + 2)} {p p' : Fin (d + 1)}
      {b : K}, y.obj p.succ.castSucc = .right 0 → y'.obj p'.castSucc.castSucc = .left b →
      (∀ i, y.obj (p.succ.castSucc.succAbove i) = y'.obj (p'.succ.castSucc.succAbove i)) →
      p' ≤ p := fun {y y' p p' b} hy hy' e ↦ by
    by_contra hlt
    have e' := e p'.castSucc
    rw [Fin.succAbove_of_castSucc_lt _ (p := p'.succ.castSucc) (by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega), hy',
      Fin.succAbove_of_le_castSucc _ _ (by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega)] at e'
    obtain ⟨l, -, hl⟩ := exists_right_of_le y (j := p'.castSucc.succ)
      (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega) hy
    cases hl.symm.trans e'
  obtain rfl : t' = t :=
    le_antisymm (key hx ha' hobj) (key hx' ha fun i ↦ (hobj i).symm)
  have e₀ := hobj t'.castSucc
  rw [Fin.succAbove_of_castSucc_lt _ _ (by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)] at e₀
  have e₂ := hobj t'.succ
  rw [Fin.succAbove_of_le_castSucc _ _ le_rfl] at e₂
  obtain ⟨l, -, hl⟩ := exists_right_of_le x (Fin.castSucc_le_succ t'.succ) hx
  refine congrArg S.mk (NerveChain.eq_of_face_eq t' h ?_ ?_)
  · exact mk_eq_mk_of_right _ _ e₀ (by rw [Fin.succ_castSucc, hx, hx'])
      ((congrArg x.obj (Fin.succ_castSucc t')).trans hx)
  · exact mk_eq_mk_of_right _ _ (hx.trans hx'.symm) e₂ hl

/-- No chain of a cell is the face of a cell. -/
theorem ne_face (s' : Cell P n) :
    toS s.chain ≠
      toS s'.face := fun h ↦ by
  have hz := s.obj_zero
  have hne := s'.face_obj_ne
  obtain ⟨d, x, t, h₁, h₂, h₃, h₄⟩ := s
  obtain ⟨d', x', t', h₁', h₂', h₃', h₄'⟩ := s'
  obtain rfl : d' = d + 1 := by simpa using (congrArg S.dim h).symm
  refine hne t.succ.castSucc ((congrArg (fun z : ComposableArrows _ (d + 2) ↦
    z.obj t.succ.castSucc) (eq_of_heq (congr_arg_heq S.simplex h))).symm.trans hz)

end Cell

variable {P : K → Prop}

/-- A chain outside the base without the vertex `0` after its objects of `K` is the face of a
cell. -/
theorem exists_cell {m : ℕ} (z : ComposableArrows (Join K (Fin (n + 1))) (m + 1))
    (hnd : (z : (nerve (Join K (Fin (n + 1)))) _⦋m + 1⦌) ∈
      (nerve (Join K (Fin (n + 1)))).nonDegenerate (m + 1))
    (hz : (z : (nerve (Join K (Fin (n + 1)))) _⦋m + 1⦌) ∉ (base n P).obj (op ⦋m + 1⦌))
    (t : Fin (m + 1)) {a : K} (ha : z.obj t.castSucc = .left a) {l : Fin (n + 1)}
    (hl : z.obj t.succ = .right l) (hl0 : l ≠ 0) :
    ∃ s : Cell P n, toS z =
      toS s.face := by
  let e₁ : z.obj t.castSucc ⟶ .right 0 := eqToHom ha ≫ Join.edge a 0
  let e₂ : (.right 0 : Join K (Fin (n + 1))) ⟶ z.obj t.succ :=
    (Join.inclRight K _).map (homOfLE (Fin.zero_le l)) ≫ eqToHom hl.symm
  obtain ⟨y, hy, hu, hw⟩ := exists_insert z t e₁ e₂
    (Arrow.mk_injective _ _ (mk_eq_mk_of_right _ _ rfl rfl hl))
  have hy' : ∀ i, y.obj (t.succ.castSucc.succAbove i) = z.obj i := fun i ↦
    congrArg (fun x : ComposableArrows _ (m + 1) ↦ x.obj i) hy
  have h₀ : y.obj t.castSucc.castSucc = .left a :=
    ((congrArg Comma.left hu).trans rfl).trans ha
  have h₁ : y.obj t.succ.castSucc = .right 0 := congrArg Comma.left hw
  have h₂ : y.obj t.succ.succ = .right l := (congrArg Comma.right hw).trans hl
  refine ⟨⟨m, y, t, ⟨a, h₀⟩, h₁, ?_, fun h ↦ hz ?_⟩, congrArg S.mk hy.symm⟩
  · refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 fun h ↦
      (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 hnd ?_
    rw [← hy]
    refine (mem_degenerate_iff_face y t ?_ ?_ ?_).1 h
    · rw [h₀, h₁]; exact fun e ↦ by cases e
    · rw [h₁, h₂]; exact fun e ↦ hl0 (Join.right.inj e).symm
    · rw [h₀, h₂]; exact fun e ↦ by cases e
  · rw [← hy]
    exact (base n P).map (SimplexCategory.δ t.succ.castSucc).op h

variable (P n) in
/-- The pairing of the chains outside the base. -/
noncomputable def pairingCore : (base n P).PairingCore where
  ι := Cell P n
  dim s := s.d + 1
  simplex s := s.chain
  index s := s.t.succ.castSucc
  nonDegenerate₁ s := s.nonDegenerate
  nonDegenerate₂ s := s.face_nonDegenerate
  notMem₁ s := s.notMem
  notMem₂ s := s.face_notMem
  injective_type₁' h := Cell.eq_of_chain h
  injective_type₂' h := Cell.eq_of_face h
  type₁_ne_type₂' s t := s.ne_face t
  surjective' z := by
    classical
    obtain ⟨d, x, hnd, hx, rfl⟩ := z.mk_surjective
    let c : ComposableArrows (Join K (Fin (n + 1))) d := x
    obtain ⟨i₀, l₀, hl₀, hne⟩ : ∃ i l, c.obj i = .right l ∧ l ≠ 0 := by
      by_contra h
      exact hx (Or.inl fun i l hl ↦ by_contra fun e ↦ h ⟨i, l, hl, e⟩)
    let s := Finset.univ.filter fun i ↦ ∃ l, c.obj i = .right l
    have hs : s.Nonempty := ⟨i₀, by simp [s, hl₀]⟩
    obtain ⟨l, hl⟩ : ∃ l, c.obj (s.min' hs) = .right l := (Finset.mem_filter.1 (s.min'_mem hs)).2
    have hmin : ∀ i < s.min' hs, ∃ a, c.obj i = .left a := fun i hi ↦ by
      rcases e : c.obj i with a | l'
      · exact ⟨a, rfl⟩
      · exact absurd (s.min'_le i (by simp [s, e])) (not_le.2 hi)
    have h0 : s.min' hs ≠ 0 := fun e ↦ hx (Or.inr fun i ↦ by
      obtain ⟨l', -, hl'⟩ := exists_right_of_le c (e ▸ Fin.zero_le i) hl
      change InPart P (c.obj i)
      rw [hl']; trivial)
    obtain ⟨t, ht⟩ := Fin.exists_succ_eq.2 h0
    obtain ⟨a, ha⟩ := hmin t.castSucc (ht ▸ Fin.castSucc_lt_succ)
    rw [← ht] at hl
    obtain _ | m := d
    · exact t.elim0
    by_cases hl0 : l = 0
    · subst hl0
      have hlast : t ≠ Fin.last m := fun e ↦ by
        subst e
        obtain rfl : i₀ = Fin.last (m + 1) := by
          by_contra h
          have hlt : i₀ < s.min' hs := by
            rw [← ht, Fin.succ_last]; exact Fin.lt_last_iff_ne_last.2 h
          obtain ⟨a', ha'⟩ := hmin i₀ hlt
          cases ha'.symm.trans hl₀
        exact hne (Join.right.inj ((hl₀.symm.trans rfl).trans hl))
      obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.2 hlast
      obtain _ | m := m
      · exact t.elim0
      rw [Fin.succ_castSucc] at hl
      exact ⟨⟨m, c, t, ⟨a, ha⟩, hl, hnd, hx⟩, Or.inl rfl⟩
    · obtain ⟨s', hs'⟩ := exists_cell c hnd hx t ha hl hl0
      exact ⟨s', Or.inr hs'⟩

instance : (pairingCore n P).IsInner where
  ne_zero s := fun h ↦ by simpa [pairingCore] using congrArg Fin.val h
  ne_last s := fun h ↦ by
    have := congrArg Fin.val h
    simp [pairingCore] at this
    omega

/-- The face of a cell at any other position has the vertex `0`. -/
theorem Cell.eq_index (s : Cell P n) (j : Fin (s.d + 3)) {z : ComposableArrows _ (s.d + 1)}
    (h : (nerve (Join K (Fin (n + 1)))).δ j s.chain = z) (hz : ∀ i, z.obj i ≠ .right 0) :
    j = s.t.succ.castSucc := by
  by_contra hne
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  subst h
  exact hz i ((congrArg s.chain.obj hi).trans s.obj_zero)

instance : (pairingCore n P).IsProper where
  isUniquelyCodimOneFace s :=
    (S.IsUniquelyCodimOneFace.iff _ _).2
      ⟨s.t.succ.castSucc, rfl, fun j hj ↦ s.eq_index j hj s.face_obj_ne⟩

variable (P n) in
/-- No cell has an ancestor of its dimension. -/
noncomputable def weakRankFunction : (pairingCore n P).WeakRankFunction ℕ where
  rank _ := 0
  lt := fun {s s'} h hdim ↦ by
    obtain ⟨f, hf, hfe⟩ := SSet.N.le_iff_exists_mono.1 h.2.le
    have hne := Cell.face_obj_ne s
    obtain ⟨d, x, t, h₁, h₂, h₃, h₄⟩ := s
    obtain rfl : d = s'.d := Nat.succ_injective hdim
    let f' : ⦋s'.d + 1⦌ ⟶ ⦋s'.d + 2⦌ := f
    have : Mono f' := hf
    obtain ⟨j, hj⟩ := SimplexCategory.eq_δ_of_mono f'
    change (nerve (Join K (Fin (n + 1)))).map f'.op s'.chain = _ at hfe
    rw [hj] at hfe
    obtain rfl := Cell.eq_index s' j hfe hne
    exact absurd (Cell.eq_of_face (congrArg S.mk hfe).symm) h.1

/-- The inclusion of the base is inner anodyne. -/
theorem innerAnodyneExtensions_base :
    innerAnodyneExtensions (base n P).ι := by
  have := (weakRankFunction n P).isRegular
  exact (pairingCore n P).pairing.innerAnodyneExtensions

section Extension

variable {K : Type (max u v)} [Category.{v} K] {P : K → Prop} {S : SSet.{max u v}}

/-- The vertices of a chain in `P` are those of the chain of the subcategory. -/
theorem obj_eq_of_comp_part_eq {m : ℕ}
    {y : ComposableArrows (Join (ObjectProperty.FullSubcategory P) (Fin (n + 1))) m}
    {i : Fin (m + 1)} {l : Fin (n + 1)} (h : y.obj i = .right l) :
    (y ⋙ part n P).obj i = .right l :=
  congrArg (part n P).obj h

/-- A cone and a map on the nerve of the subcategory joined with `[n]` that agree come from a
map on the nerve of the whole join, in a quasicategory. -/
theorem exists_base_extension [Quasicategory S] (c : nerve (Join K (Fin 1)) ⟶ S)
    (w₀ : nerve (Join (ObjectProperty.FullSubcategory P) (Fin (n + 1))) ⟶ S)
    (h : nerveMap (NerveCone.inclZero (ObjectProperty.FullSubcategory P) n) ≫ w₀ =
      nerveMap (part 0 P) ≫ c) :
    ∃ w : nerve (Join K (Fin (n + 1))) ⟶ S,
      nerveMap (NerveCone.inclZero K n) ≫ w = c ∧ nerveMap (part n P) ≫ w = w₀ := by
  let A : (nerve (Join K (Fin (n + 1)))).Subcomplex := onRight K {0}
  obtain ⟨F, hFA, hFM, -⟩ := exists_glue_family A (fun _ : Unit ↦ nerveMap (part n P))
    (A.ι ≫ nerveMap (collapse K n) ≫ c) (fun _ ↦ w₀) (Limits.terminal.from S)
    (Limits.terminal.from _) (Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ d y hy ↦ by
      let y' : ComposableArrows _ d.unop.len := y
      have e : (y' ⋙ collapse _ n) ⋙ NerveCone.inclZero _ n = y' :=
        comp_collapse_inclZero y' fun i l hl ↦ hy i l (obj_eq_of_comp_part_eq hl)
      refine (congrArg (w₀.app d) e.symm).trans ?_
      refine (congrArg (fun ψ ↦ ψ.app d (y' ⋙ collapse _ n)) h).trans ?_
      exact congrArg (fun G ↦ c.app d (y' ⋙ G)) (mapPair_comp_collapse (ObjectProperty.ι P)).symm)
    (fun _ _ d y y' _ e ↦ by obtain rfl := nerveMap_part_injective P d e; rfl)
  have hle : base n P ≤ A ⊔ ⨆ _ : Unit, Subcomplex.range (nerveMap (part n P)) :=
    sup_le_sup le_rfl (by rw [iSup_const, range_nerveMap_part])
  obtain ⟨w, hw⟩ := exists_inner_extension innerAnodyneExtensions_base
    (Subcomplex.homOfLE hle ≫ F)
  have hval : ∀ d x (hx : x ∈ (base n P).obj d), w.app d x = F.app d ⟨x, hle d hx⟩ :=
    fun d x hx ↦ congrArg (fun ψ ↦ ψ.app d ⟨x, hx⟩) hw
  refine ⟨w, ?_, ?_⟩
  · ext d x
    let x' : ComposableArrows _ d.unop.len := x
    have hx : x' ⋙ NerveCone.inclZero K n ∈ A.obj d := fun i l hl ↦ by
      change (NerveCone.inclZero K n).obj (x'.obj i) = _ at hl
      rcases e : x'.obj i with a | j <;> rw [e] at hl
      · cases hl
      · exact (Join.right.inj hl).symm
    refine (hval d _ (Or.inl hx)).trans ?_
    refine (congrArg (fun ψ ↦ ψ.app d ⟨_, hx⟩) hFA).trans ?_
    exact congrArg (fun G ↦ c.app d (x' ⋙ G)) inclZero_comp_collapse
  · ext d y
    refine (hval d _ (Or.inr ?_)).trans ((congrArg (fun ψ ↦ ψ.app d y) (hFM ())))
    rw [← range_nerveMap_part]
    exact ⟨y, rfl⟩

end Extension

end InfinityCat.JoinFilling
