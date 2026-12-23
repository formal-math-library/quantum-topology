/-
Saddles between a strand and a turn beside it.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.LeftDot
import Canon.Lemmas.FoamCategories.Sl2.MoveIsos
import Canon.Lemmas.FoamCategories.Sl2.TrivialDegrees
import Canon.Lemmas.FoamCategories.Sl2.WebComplex
import Canon.Lemmas.FoamCategories.Sl2.WebDecompositions

/-!
# Saddles between a strand and a turn

A digon on uprights labelled `0` and `2` is a circle; next to it runs a strand labelled `1`.  The
saddle between the strand and the circle joins them to one strand again.

* `FurtherTheory.LinkValues.ladderIso_joined`: the joined ladder is isomorphic to the strand.
* `FurtherTheory.LinkValues.exists_turn`: the circle as a sum of two shifted strands, on one of
  which the saddle is an isomorphism.
-/

open CategoryTheory Limits PresentedBicategory FoamCat.Sl2

noncomputable section

namespace FurtherTheory.LinkValues

variable {m : ℕ} {a c : Step m} {ℓ : Labels m}

/-- A bubble with a dot on an upright beside it vanishes. -/
theorem dottedDigon_beside (hs : ℓ c.source = 0) (ht : ℓ c.target = 2) {j : Fin m}
    (h₁ : j ≠ c.source) (h₂ : j ≠ c.target) :
    foamCell (some ℓ) [] (.create c) [] *
        foamCell (some ℓ) [.single c] (.dot j) [.single c.reverse] *
        foamCell (some ℓ) [] (.annihilate c) [] ∈ foamIdeal (some ℓ) [] [] := by
  have hact : wordAct Rung.act [.single c, .single c.reverse] (some ℓ) = some ℓ :=
    wordAct_digon (by simp [ht]) (by simp [hs])
  have hC : foamCell (some ℓ) [] (.create c) [] ∈
      foamCells (some ℓ) [] [.single c, .single c.reverse] := foamCell_mem_of_eq rfl rfl
  have hA : foamCell (some ℓ) [] (.annihilate c) [] ∈
      foamCells (some ℓ) [.single c, .single c.reverse] [] := foamCell_mem_of_eq rfl rfl
  have hJ : foamCell (some ℓ) [] (.dot j) [] ∈ foamCells (some ℓ) ([] : List (Rung m)) [] :=
    foamCell_mem_of_eq rfl rfl
  have h₃ := whisk_mem_ideal (R := relations) (a := some ℓ) [] [Rung.single c.reverse]
    (mem_of_isotopy (x := wordAct Rung.act [Rung.single c.reverse] (some ℓ))
      (.dot_past (.single c) j h₁ h₂ ·)
      (sub_mem (foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod]))
        (foamCell_mem_of_eq rfl rfl)))
  rw [map_sub, whisk_foamCell, whisk_foamCell] at h₃
  have h₄ := foamCell_interchange (R := FoamRelations.rel) hA (.dot j)
  rw [show (Piece.dot j : Piece m _ _).dom = [] from rfl,
    show (Piece.dot j : Piece m _ _).cod = [] from rfl, whisk_nil] at h₄
  have h₅ := mem_foamIdeal (Or.inr (Or.inl
    (LocalRelation.bubble_two (x := some ℓ) c ℓ rfl hs ht))) (mul_mem_cells hC hA)
  have h := add_mem (add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC h₃) hA)
    (mul_mem_ideal_of_mem_cells' hC h₄)) (mul_mem_ideal_of_mem_cells h₅ hJ)
  refine (congrArg (· ∈ foamIdeal (some ℓ) [] []) ?_).mp h
  simp only [List.nil_append, List.append_nil, List.singleton_append]
  noncomm_ring

/-- The uprights of a step are its source and its target, in one of the two orders. -/
theorem ends (c : Step m) : (c.1 = 1 ∧ c.source = c.right ∧ c.target = c.left) ∨
    (c.1 = -1 ∧ c.source = c.left ∧ c.target = c.right) := by
  rcases Int.units_eq_one_or c.1 with h | h
  · exact Or.inl ⟨h, by simp [Step.source, h], by simp [Step.target, h]⟩
  · exact Or.inr ⟨h, by simp [Step.source, h, show (-1 : ℤˣ) ≠ 1 by decide],
      by simp [Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide]⟩

/-- Between the rungs of the circle its uprights are labelled `1` and the others keep theirs. -/
theorem exists_middle (hs : ℓ c.source = 0) (ht : ℓ c.target = 2) :
    ∃ μ, wordAct Rung.act [.single c.reverse] (some ℓ) = some μ ∧ μ c.left = 1 ∧ μ c.right = 1 ∧
      ∀ j, j ≠ c.left → j ≠ c.right → μ j = ℓ j := by
  refine ⟨Function.update (Function.update ℓ c.target 1) c.source 1, ?_, ?_⟩
  · simp [Rung.act, Rung.label, Rung.step, Step.source_reverse, Step.target_reverse, hs, ht]
  · have hne := c.source_ne_target
    rcases ends c with ⟨-, e₁, e₂⟩ | ⟨-, e₁, e₂⟩ <;> rw [e₁, e₂] at hne ⊢ <;>
      refine ⟨by simp [hne.symm], by simp [hne.symm], fun j h₁ h₂ => ?_⟩ <;>
      simp [h₁, h₂]

/-- A strand on the right of the circle is not one of its uprights. -/
theorem right_beside (h : a.left = c.right) : a.right ≠ c.left ∧ a.right ≠ c.right := by
  simp [Step.left, Step.right, Fin.ext_iff] at h ⊢
  omega

/-- A strand on the left of the circle is not one of its uprights. -/
theorem left_beside (h : a.right = c.left) : a.left ≠ c.left ∧ a.left ≠ c.right := by
  simp [Step.left, Step.right, Fin.ext_iff] at h ⊢
  omega

/-- Between the rungs of the circle the strand and the upright next to it are labelled `1`. -/
theorem exists_middle_one (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1)) :
    ∃ μ, wordAct Rung.act [.single c.reverse] (some ℓ) = some μ ∧ μ a.left = 1 ∧ μ a.right = 1 := by
  obtain ⟨μ, hμ, hl, hr, hj⟩ := exists_middle hs ht
  refine ⟨μ, hμ, ?_⟩
  rcases hac with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨by rw [h₁, hr], by rw [hj _ (right_beside h₁).1 (right_beside h₁).2, h₂]⟩
  · exact ⟨by rw [hj _ (left_beside h₁).1 (left_beside h₁).2, h₂], by rw [h₁, hl]⟩

/-- The two saddles between a strand and a circle beside it, with the disks of the circle, are
minus the identity. -/
theorem turn_saddles (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1)) :
    foamCell (some ℓ) [] (.create c) [] *
        foamCell (some ℓ) [.single c] (.create a) [.single c.reverse] *
        (foamCell (some ℓ) [.single c] (.annihilate a) [.single c.reverse] *
          foamCell (some ℓ) [] (.annihilate c) []) + 1 ∈ foamIdeal (some ℓ) [] [] := by
  obtain ⟨μ, hμ, hal⟩ := exists_middle_one hs ht hac
  have hd : ∀ j, foamCell (some μ) [] (.dot j) [] ∈ foamCells (some μ) [] [] :=
    fun j => foamCell_mem_cells [] (.dot j) []
  have hC : foamCell (some ℓ) [] (.create c) [] ∈
      foamCells (some ℓ) [] [.single c, .single c.reverse] := foamCell_mem_of_eq rfl rfl
  have hA : foamCell (some ℓ) [] (.annihilate c) [] ∈
      foamCells (some ℓ) [.single c, .single c.reverse] [] := foamCell_mem_of_eq rfl rfl
  have hsa : μ a.source = 1 ∧ μ a.target = 1 := by
    rcases ends a with ⟨-, e₁, e₂⟩ | ⟨-, e₁, e₂⟩ <;> rw [e₁, e₂]
    exacts [hal.symm, hal]
  have h₁ := mem_foamIdeal (Or.inr (Or.inl
    (LocalRelation.saddle (x := some μ) a μ rfl hsa.1 hsa.2)))
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (sub_mem (hd _) (hd _)))
  rw [← hμ] at h₁
  have w₁ := whisk_mem_ideal (R := relations) (a := some ℓ) [Rung.single c]
    [Rung.single c.reverse] h₁
  simp only [map_sub, map_mul, whisk_foamCell, List.nil_append, List.append_nil] at w₁
  have w₂ := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC w₁) hA
  have hout : ∀ j, j ≠ c.left → j ≠ c.right →
      foamCell (some ℓ) [] (.create c) [] *
        foamCell (some ℓ) [.single c] (.dot j) [.single c.reverse] *
        foamCell (some ℓ) [] (.annihilate c) [] ∈ foamIdeal (some ℓ) [] [] := fun j h₁ h₂ => by
    rcases ends c with ⟨-, e₁, e₂⟩ | ⟨-, e₁, e₂⟩
    exacts [dottedDigon_beside hs ht (e₁ ▸ h₂) (e₂ ▸ h₁),
      dottedDigon_beside hs ht (e₁ ▸ h₁) (e₂ ▸ h₂)]
  rcases hac with ⟨h, -⟩ | ⟨h, -⟩
  · have h₂ := hout _ (right_beside h).1 (right_beside h).2
    have h₃ := dottedDigon_right hs ht
    rw [h] at w₂
    refine (congrArg (· ∈ foamIdeal (some ℓ) [] []) ?_).mp (sub_mem (add_mem w₂ h₂) h₃)
    noncomm_ring
  · have h₂ := hout _ (left_beside h).1 (left_beside h).2
    have h₃ := BarNatan.dottedDigon_left hs ht
    rw [h] at w₂
    refine (congrArg (· ∈ foamIdeal (some ℓ) [] []) ?_).mp (add_mem (sub_mem w₂ h₂) h₃)
    noncomm_ring

/-- A rung over labels that differ by `2 - 1` or `1 - 0` moves one unit. -/
theorem exists_step {ν : Labels m} (h : (ν a.target : ℕ) = ν a.source + 1) :
    ∃ μ : Labels m, wordAct Rung.act [.single a.reverse] (some ν) = some μ ∧
      μ a.source = ν a.target ∧ μ a.target = ν a.source ∧
        ∀ j, j ≠ a.source → j ≠ a.target → μ j = ν j := by
  have hne := a.source_ne_target
  refine ⟨Function.update (Function.update ν a.target (ν a.source)) a.source (ν a.target), ?_,
    by simp, by simp [hne.symm], fun j h₁ h₂ => by simp [h₁, h₂]⟩
  have h₁ : (1 : ℕ) ≤ ν a.target := by omega
  have h₂ : (ν a.source : ℕ) + 1 ≤ 2 := by omega
  simp [Rung.act, Rung.label, Rung.step, Step.source_reverse, Step.target_reverse, h₁, h₂]
  congr 1
  · congr 1
    exact Fin.ext (by simp [h])
  · exact Fin.ext (by simp [h])

/-- Rungs in opposite directions beside the circle start or end where those of the circle do. -/
theorem same_end (hd : a.1 ≠ c.1)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1)) :
    (a.target = c.target ∧ ℓ a.source = 1 ∧ c.source ≠ a.source ∧ c.source ≠ a.target) ∨
      (a.source = c.source ∧ ℓ a.target = 1 ∧ c.target ≠ a.source ∧ c.target ≠ a.target) := by
  rcases ends a with ⟨ha, e₁, e₂⟩ | ⟨ha, e₁, e₂⟩ <;>
    rcases ends c with ⟨hc, e₃, e₄⟩ | ⟨hc, e₃, e₄⟩ <;>
      first
        | exact absurd (ha.trans hc.symm) hd
        | (rw [e₁, e₂, e₃, e₄]
           rcases hac with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only [h', true_and]
           all_goals
             simp [Step.left, Step.right, Fin.ext_iff] at h ⊢
             omega)

/-- The joined ladder is isomorphic to the strand, when its two pairs of rungs run in opposite
directions. -/
theorem ladderIso_joined_of_ne (hd : a.1 ≠ c.1) (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1)) :
    LadderIso (some ℓ) [.single c, .single a, .single a.reverse, .single c.reverse] [] := by
  have hn : a.2 ≠ c.2 := fun h => by
    rcases hac with ⟨h', -⟩ | ⟨h', -⟩ <;> simp [Step.left, Step.right, h] at h'
  have hlab : (ℓ a.target : ℕ) = ℓ a.source + 1 := by
    rcases same_end hd hac with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩
    · simp [h₁, h₂, ht]
    · simp [h₁, h₂, hs]
  obtain ⟨ν, hν, h₁, h₂, h₃⟩ := exists_step hlab
  have hlab' : (ν c.target : ℕ) = ν c.source + 1 := by
    rcases same_end hd hac with ⟨h, h', k, k'⟩ | ⟨h, h', k, k'⟩
    · rw [← h, h₂, h', h₃ _ k k', hs]
      rfl
    · rw [← h, h₁, h', h₃ _ k k', ht]
      rfl
  have e₁ : LadderIso (wordAct Rung.act [.single a.reverse, .single c.reverse] (some ℓ))
      [.single c, .single a] [.single a, .single c] :=
    ladderIso_exchange c a (Ne.symm hn) fun h => hd h.1.symm
  have e₂ : LadderIso (some ℓ) [.single a.reverse, .single c.reverse]
      [.single c.reverse, .single a.reverse] :=
    ladderIso_exchange a.reverse c.reverse hn fun h => hd (neg_injective h.1)
  have e₃ : LadderIso (wordAct Rung.act [.single a.reverse] (some ℓ))
      [.single c, .single c.reverse] [] := by
    rw [hν]
    exact ladderIso_tube hlab'
  exact ((((e₁.whisk [] [.single a.reverse, .single c.reverse]).trans
    (e₂.whisk_left [.single a, .single c])).trans
      (e₃.whisk [.single a] [.single a.reverse]))).trans (ladderIso_tube hlab)

/-- **Joining the strand and the circle leaves a strand.** -/
theorem ladderIso_joined (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1)) :
    LadderIso (some ℓ) [.single c, .single a, .single a.reverse, .single c.reverse] [] := by
  by_cases hd : a.1 = c.1
  · obtain ⟨μ, hμ, hal⟩ := exists_middle_one hs ht hac
    have hsa : μ a.source = 1 ∧ μ a.target = 1 := by
      rcases ends a with ⟨-, e₁, e₂⟩ | ⟨-, e₁, e₂⟩ <;> rw [e₁, e₂]
      exacts [hal.symm, hal]
    have e : LadderIso (wordAct Rung.act [.single c.reverse] (some ℓ))
        [.single a, .single a.reverse] [.single a.reverse, .single a] := by
      rw [hμ]
      exact ladderIso_square a hsa.1 hsa.2
    have h := ladderIso_joined_of_ne (a := a.reverse) (fun h => by
      rw [← hd] at h
      exact absurd h (by rcases Int.units_eq_one_or a.1 with h | h <;>
        simp [Step.reverse, h])) hs ht hac
    rw [Step.reverse_reverse] at h
    exact (e.whisk [.single c] [.single c.reverse]).trans h
  · exact ladderIso_joined_of_ne hd hs ht hac

/-- A one-sided inverse up to sign between isomorphic objects with commuting endomorphisms is
two-sided. -/
theorem isIso_of_comp_eq_neg_id {V : Type*} [Category V] [Preadditive V] {T X : V} (φ : X ≅ T)
    (hT : ∀ f g : T ⟶ T, f ≫ g = g ≫ f) {s : T ⟶ X} {p : X ⟶ T} (h : s ≫ p = -𝟙 T) :
    IsIso s ∧ IsIso p := by
  have h₁ : φ.inv ≫ p ≫ s ≫ φ.hom = -𝟙 T := by
    have e := hT (φ.inv ≫ p) (s ≫ φ.hom)
    simp only [Category.assoc] at e
    rw [e, Iso.hom_inv_id_assoc, h]
  have h₂ : p ≫ s = -𝟙 X := by
    have e := congrArg (fun z => φ.hom ≫ z ≫ φ.inv) h₁
    simpa using e
  exact ⟨⟨-p, by simp [h], by simp [h₂]⟩, ⟨-s, by simp [h₂], by simp [h]⟩⟩

/-- The foams of degree zero from an identity web to itself commute. -/
theorem comp_comm {x : Option (Labels m)} {t : ℤ}
    (f g : (FoamZero.web [] t (wordAct_nil _) : FoamZero.obj m x ⟶ FoamZero.obj m x) ⟶
      FoamZero.web [] t (wordAct_nil _)) : f ≫ g = g ≫ f := by
  obtain ⟨c, hc, rfl⟩ := exists_webHom f
  obtain ⟨r, hr⟩ := exists_smul_one_of_degree_zero hc.1 (by rw [← sub_self t]; exact hc.2)
  have hmem : r • (1 : Cell m) ∈ cellsDeg x [] [] (t - t) :=
    Submodule.smul_mem _ r (cellsDeg_of_eq (one_mem_cellsDeg _ _) (sub_self t).symm)
  have e : (webHom hc : (FoamZero.web [] t (wordAct_nil _) : FoamZero.obj m x ⟶ FoamZero.obj m x) ⟶
      FoamZero.web [] t (wordAct_nil _)) = r • 𝟙 _ := by
    rw [← webHom_one, webHom_zsmul]
    exact webHom_eq_iff.2 (foamIdeal_le_zeroIdeal hr)
  rw [e]
  simp

/-- The saddle that joins the strand and the circle has degree `1`. -/
theorem join_mem (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1)) :
    foamCell (some ℓ) [.single c] (.create a) [.single c.reverse] ∈ cellsDeg (some ℓ)
      [.single c, .single c.reverse]
      [.single c, .single a, .single a.reverse, .single c.reverse] 1 := by
  obtain ⟨μ, hμ, hl, hr⟩ := exists_middle_one hs ht hac
  refine foamCell_mem_cellsDeg rfl rfl fun ν hν => ?_
  obtain rfl : μ = ν := Option.some.inj (hμ.symm.trans hν)
  simp [Piece.degree, Step.gap, hl, hr]

/-- The saddle that cuts the circle off the strand has degree `1`. -/
theorem cut_mem (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1)) :
    foamCell (some ℓ) [.single c] (.annihilate a) [.single c.reverse] ∈ cellsDeg (some ℓ)
      [.single c, .single a, .single a.reverse, .single c.reverse]
      [.single c, .single c.reverse] 1 := by
  obtain ⟨μ, hμ, hl, hr⟩ := exists_middle_one hs ht hac
  refine foamCell_mem_cellsDeg rfl rfl fun ν hν => ?_
  obtain rfl : μ = ν := Option.some.inj (hμ.symm.trans hν)
  simp [Piece.degree, Step.gap, hl, hr]

/-- The disk from below followed by the saddle that joins, and the saddle that cuts followed by the
disk from above, are isomorphisms. -/
theorem isIso_saddles (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1)) {r : ℤ}
    (hV : wordAct Rung.act [.single c, .single a, .single a.reverse, .single c.reverse]
      (some ℓ) = some ℓ)
    (h : foamCell (some ℓ) [] (.create c) [] *
      foamCell (some ℓ) [.single c] (.create a) [.single c.reverse] ∈ cellsDeg (some ℓ) []
        [.single c, .single a, .single a.reverse, .single c.reverse] (r - r))
    (h' : foamCell (some ℓ) [.single c] (.annihilate a) [.single c.reverse] *
      foamCell (some ℓ) [] (.annihilate c) [] ∈ cellsDeg (some ℓ)
        [.single c, .single a, .single a.reverse, .single c.reverse] [] (r - r)) :
    IsIso (webHom h : FoamZero.web [] r (wordAct_nil (some ℓ)) ⟶ FoamZero.web _ r hV) ∧
      IsIso (webHom h' : FoamZero.web _ r hV ⟶ FoamZero.web [] r (wordAct_nil (some ℓ))) := by
  obtain ⟨φ⟩ := (ladderIso_joined hs ht hac).nonempty_webIso (hu := hV)
    (hv := wordAct_nil (some ℓ)) r
  refine isIso_of_comp_eq_neg_id φ comp_comm (eq_neg_of_add_eq_zero_left ?_)
  rw [webHom_comp, ← webHom_one, ← webHom_add, ← webHom_zero]
  refine webHom_eq_iff.2 (foamIdeal_le_zeroIdeal ?_)
  rw [sub_zero]
  exact turn_saddles hs ht hac

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- **The circle beside the strand** is the sum of two shifted strands: one is the undotted disk
from below, the other the undotted disk from above. The saddle that joins circle and strand is an
isomorphism on the first, the saddle that cuts the circle off is one onto the second. -/
theorem exists_turn (hs : ℓ c.source = 0) (ht : ℓ c.target = 2)
    (hac : (a.left = c.right ∧ ℓ a.right = 1) ∨ (a.right = c.left ∧ ℓ a.left = 1)) {t t₁ t₂ : ℤ}
    (h₁ : t₁ = t - 1) (h₂ : t₂ = t + 1)
    {hW : wordAct Rung.act [.single c, .single c.reverse] (some ℓ) = some ℓ}
    {hV : wordAct Rung.act [.single c, .single a, .single a.reverse, .single c.reverse]
      (some ℓ) = some ℓ}
    (hz : foamCell (some ℓ) [.single c] (.create a) [.single c.reverse] ∈ cellsDeg (some ℓ)
      [.single c, .single c.reverse]
      [.single c, .single a, .single a.reverse, .single c.reverse] (t - t₁))
    (hz' : foamCell (some ℓ) [.single c] (.annihilate a) [.single c.reverse] ∈ cellsDeg (some ℓ)
      [.single c, .single a, .single a.reverse, .single c.reverse]
      [.single c, .single c.reverse] (t₂ - t)) :
    ∃ φ : FoamZero.web [.single c, .single c.reverse] t hW ≅
        FoamZero.web [] t₂ (wordAct_nil (some ℓ)) ⊞ FoamZero.web [] t₁ (wordAct_nil (some ℓ)),
      IsIso (biprod.inr ≫ φ.inv ≫ (webHom hz : _ ⟶ FoamZero.web _ t₁ hV)) ∧
        IsIso ((webHom hz' : FoamZero.web _ t₂ hV ⟶ _) ≫ φ.hom ≫ biprod.fst) := by
  subst h₁ h₂
  have hd : 1 - ((ℓ c.target : ℤ) - ℓ c.source) = -1 := by rw [hs, ht]; rfl
  have hA := annihilate_mem_cellsDeg (a := c) (ℓ := ℓ) hd
  have hC := create_mem_cellsDeg (a := c) (ℓ := ℓ) hd
  have hR : foamCell (some ℓ) [.single c] (.dot c.right) [.single c.reverse] ∈ cellsDeg (some ℓ)
      [.single c, .single c.reverse] [.single c, .single c.reverse] 2 :=
    foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
  have hC' := cellsDeg_of_eq hC (show (-1 : ℤ) = t - 1 - t by ring)
  have hA' := cellsDeg_of_eq hA (show (-1 : ℤ) = t - (t + 1) by ring)
  have hU := cellsDeg_of_eq (mul_mem_cellsDeg hC hR) (show (-1 + 2 : ℤ) = t + 1 - t by ring)
  have hE := cellsDeg_of_eq (mul_mem_cellsDeg hR hA) (show (2 + -1 : ℤ) = t - (t - 1) by ring)
  let C : FoamZero.web [] (t - 1) (wordAct_nil (some ℓ)) ⟶ FoamZero.web _ t hW := webHom hC'
  let A : FoamZero.web _ t hW ⟶ FoamZero.web [] (t + 1) (wordAct_nil (some ℓ)) := webHom hA'
  let U : FoamZero.web [] (t + 1) (wordAct_nil (some ℓ)) ⟶ FoamZero.web _ t hW := webHom hU
  let E : FoamZero.web _ t hW ⟶ FoamZero.web [] (t - 1) (wordAct_nil (some ℓ)) := webHom hE
  have hCA : C ≫ A = 0 := (webHom_comp_eq hC' hA' (zero_mem _) (by
    rw [sub_zero]
    exact (digon_two_bubbles hs ht).1)).trans webHom_zero
  have hUA : U ≫ A = 𝟙 _ := (webHom_comp_eq hU hA' _ (dottedDigon_right hs ht)).trans webHom_one
  have hCE : C ≫ E = 𝟙 _ := (webHom_comp_eq hC' hE _ (by
    rw [← mul_assoc]
    exact dottedDigon_right hs ht)).trans webHom_one
  have hsum : A ≫ U + E ≫ C = 𝟙 _ := by
    rw [webHom_comp, webHom_comp, ← webHom_add, ← webHom_one]
    refine webHom_eq_iff.2 (foamIdeal_le_zeroIdeal ?_)
    rw [← mul_assoc]
    exact neck_right hs ht
  have hUE : U ≫ E = 0 := by
    have h := congrArg (U ≫ · ≫ E) hsum
    simpa [reassoc_of% hUA, hCE] using h
  refine ⟨⟨biprod.lift A E, biprod.desc U C, ?_, ?_⟩, ?_, ?_⟩
  · rw [biprod.lift_desc, hsum]
  · ext <;> simp [hCE, hCA, hUE, hUA]
  · rw [biprod.inr_desc_assoc, webHom_comp]
    exact (isIso_saddles hs ht hac hV _ (cellsDeg_of_eq (mul_mem_cellsDeg (cut_mem hs ht hac) hA)
      (by ring))).1
  · rw [biprod.lift_fst, webHom_comp]
    exact (isIso_saddles hs ht hac hV (cellsDeg_of_eq (mul_mem_cellsDeg hC (join_mem hs ht hac))
      (by ring)) _).2

end FurtherTheory.LinkValues

end
