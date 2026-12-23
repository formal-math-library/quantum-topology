import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClassSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelMaps

/-!
# The maps of the letters on products of Schur classes

Let all letters of a web have the sign `1`: the pieces of the weight filtration are direct images of
the constant sheaf on closed parts. Products of Schur classes of the first columns of the letters
give maps to the pieces. The map of a letter makes all parts of its partition smaller by one, and
adds a part that is zero. If a part is zero already, then the product is zero.

## Main definitions

* `FurtherNotions.WebsterWilliamson.schurSection c hκ hσ hA b h`: the map to a piece.
* `FurtherNotions.WebsterWilliamson.lowerParts t B b`: the parts for the next level of a letter.

## Main results

* `FurtherNotions.WebsterWilliamson.schurSection_comp_stepArrow`,
  `FurtherNotions.WebsterWilliamson.schurSection_comp_stepArrow_eq_zero`: the map of a letter.
-/

universe w

open CategoryTheory Finset WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Levels

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {A : ι → ℕ}

include hκ in
/-- The first columns of a square block are a union of strands. -/
theorem isUnion_firstColumns (hA : ∀ t, A t ≤ m t) (t : ι) : (kernelWeb κ A).IsUnion
    (W.right (κ t).vertex) ((Fin.castLEEmb (hA t)).trans (κ t).col) := by
  intro i q hq
  obtain ⟨j, hj, rfl⟩ := (mem_kernelColumns_iff hκ).1 ((kernelWeb_edge_eq_iff.1 hq).2.1
    ((mem_kernelColumns_iff hκ).2 ⟨_, i.isLt, rfl⟩))
  exact ⟨⟨j, hj⟩, rfl⟩

/-- If all letters have the sign `1`, then the sections have no condition on the support. -/
theorem hasFullSupport_kernelOver {k : Type} [Field k] {σ : ι → ℤˣ} (hσ : ∀ t, σ t = 1) :
    (kernelOver k hκ σ A).HasFullSupport := by
  intro R _ _ x hx
  refine not_nontrivial_iff_subsingleton.1 fun _ ↦
    bot_ne_top (α := Ideal R) ((Ideal.span_eq_bot.2 fun c hc ↦ ?_).symm.trans hx)
  obtain ⟨a, p, ⟨t, -, -, j, hj, -⟩, -⟩ := hc
  simp [hσ] at hj

end Levels

section Parts

variable {ι : Type} [DecidableEq ι] {l : ι → ℕ} {t : ι}

/-- The sum of the parts, if some parts become smaller by one. -/
theorem sum_update_add_card [Fintype ι] (b : ∀ t, Fin (l t) → ℕ) {s : Finset (Fin (l t))}
    (hs : ∀ i ∈ s, b t i ≠ 0) :
    ∑ r, ∑ i, Function.update b t (fun i ↦ b t i - if i ∈ s then 1 else 0) r i + s.card =
      ∑ r, ∑ i, b r i := by
  rw [← add_sum_erase univ _ (mem_univ t), ← add_sum_erase univ _ (mem_univ t),
    Function.update_self, add_right_comm]
  refine congrArg₂ _ ?_ (sum_congr rfl fun r hr ↦ by
    rw [Function.update_of_ne (ne_of_mem_erase hr)])
  rw [show s.card = ∑ i, if i ∈ s then 1 else 0 by simp, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  exacts [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hs i hi)), rfl]

variable {A B : ι → ℕ}

variable (t B) in
/-- The parts for the next level of the letter `t`: they are one smaller, and there is a new part
zero. -/
def lowerParts (b : ∀ s, Fin (A s) → ℕ) (s : ι) (i : Fin (B s)) : ℕ :=
  if h : (i : ℕ) < A s then b s ⟨i, h⟩ - if s = t then 1 else 0 else 0

/-- The parts that are not new. -/
theorem lowerParts_castLE (b : ∀ s, Fin (A s) → ℕ) (h : ∀ s, A s ≤ B s) (s : ι) (i : Fin (A s)) :
    lowerParts t B b s (i.castLE (h s)) =
      Function.update b t (fun i ↦ b t i - if i ∈ univ then 1 else 0) s i := by
  refine (dif_pos i.isLt).trans ?_
  obtain rfl | hs := eq_or_ne s t
  · rw [Function.update_self, if_pos rfl]
    exact congrArg (b s i - ·) (if_pos (mem_univ i)).symm
  · rw [Function.update_of_ne hs, if_neg hs]
    rfl

/-- The sum of the parts for the next level. -/
theorem sum_lowerParts_add [Fintype ι] (h : ∀ s, A s ≤ B s) {b : ∀ s, Fin (A s) → ℕ}
    (hb : ∀ i, b t i ≠ 0) : ∑ s, ∑ i, lowerParts t B b s i + A t = ∑ s, ∑ i, b s i := by
  rw [← sum_update_add_card b (s := univ) fun i _ ↦ hb i, card_univ, Fintype.card_fin]
  refine congrArg (· + _) (sum_congr rfl fun s _ ↦ (Fintype.sum_of_injective _
    (Fin.castLE_injective (h s)) _ _ (fun i hi ↦ dif_neg fun hi' ↦ hi ⟨⟨i, hi'⟩, rfl⟩)
      fun i ↦ (lowerParts_castLE b h s i).symm).symm)

end Parts

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] {W : Web N} {ι : Type} [Fintype ι] {m l : ι → ℕ}
  {κ : ∀ t, W.Corner (m t)} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {σ : ι → ℤˣ}
  (hσ : ∀ t, σ t = 1) {A B : ι → ℕ}

/-- The map to a piece that a product of Schur classes gives. -/
def schurSection (hA : ∀ t, A t ≤ m t) (b : ∀ t, Fin (l t) → ℕ) {β β' : ℤ}
    (h : β + (∑ t, ∑ i, b t i : ℕ) = β') :
    constantTwist F ℓ (W.stack k) β ⟶ (kernelOver k hκ σ A).image F ℓ β' :=
  ClosedOver.classSection (hasFullSupport_kernelOver hκ hσ)
    (schurClasses c (isUnion_firstColumns hκ hA) b) h

variable (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)
  {t : ι} {n : Fin (m t)} [DecidableEq ι] (h : IsStep σ t n A B) (hA : ∀ t, A t ≤ m t)
  (hB : ∀ t, B t ≤ m t)

/-- The inverse image of a product of Schur classes on the correspondence of two levels. -/
theorem isPullSum_levelCorrespondence (hσ : ∀ t, σ t = 1) {b : ∀ t, Fin (l t) → ℕ}
    (hb : Antitone (b t)) : c.IsPullSum (levelCorrespondence (k := k) hκ h).character
      (levelCorrespondence (k := k) hκ h).left.isSmooth
      (levelCorrespondence (k := k) hκ h).right.isSmooth
      (schurClasses c (isUnion_firstColumns hκ hA) b)
      (fun s : {s : Finset (Fin (l t)) // ∀ i ∈ s, b t i ≠ 0} ↦ s.1.card) fun s ↦
        schurClasses c (isUnion_firstColumns hκ hB)
          (Function.update b t fun i ↦ b t i - if i ∈ s.1 then 1 else 0) := by
  have hAB (s) : A s ≤ B s := by
    have := h.mul_le s
    simpa [hσ] using this
  have ht : A t = n ∧ B t = n + 1 := (h.eq_or.resolve_right fun h ↦ by simp [hσ] at h).2
  exact isPullSum_schurClasses hAB (ht.2.trans (by rw [ht.1]))
    (fun s hs ↦ (h.eq_of_ne s hs).symm) hb c
    (fromMiddleWeb.isSmooth_map k Function.injective_id fun _ _ _ ↦ id)
    ((kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k)
    (x₁ := fun t ↦ W.right (κ t).vertex) (x₂ := fun t ↦ W.right (κ t).vertex) (fun _ ↦ rfl)
    (isUnion_firstColumns hκ hA) (isUnion_firstColumns hκ hB) (fun _ _ ↦ rfl)
    (isSplit_fromMiddleWeb hκ h.neighbours h.eq_of_ne) (congrArg (κ t).col (Fin.ext ht.1))

variable [Finite W.Vertex] [Finite W.Edge] {b : ∀ t, Fin (A t) → ℕ} (hb : Antitone (b t))
  {β β' β'' : ℤ}
  (h₁ : β + (∑ t, ∑ i, b t i : ℕ) = β') (h₂ : β'' + stepDegree σ n = β')

include hb

/-- The map of a letter on products of Schur classes. -/
theorem schurSection_comp_stepArrow (hb' : ∀ i, b t i ≠ 0)
    (h₃ : β + (∑ s, ∑ i, lowerParts t B b s i : ℕ) = β'') :
    schurSection c hκ hσ hA b h₁ ≫ stepArrow c hκ hs hN h h₂ =
      (-1 : ℤ) ^ (n : ℕ) • schurSection c hκ hσ hB (lowerParts t B b) h₃ := by
  have hn : stepDegree σ n = n := if_pos (hσ t)
  have ht : A t = n ∧ B t = n + 1 := (h.eq_or.resolve_right fun h ↦ by simp [hσ] at h).2
  have hq (s : {s : Finset (Fin (A t)) // ∀ i ∈ s, b t i ≠ 0}) : s.1.card ≤ stepDegree σ n :=
    (card_le_univ _).trans_eq ((Fintype.card_fin _).trans (ht.1.trans hn.symm))
  have hq' (s : {s : Finset (Fin (A t)) // ∀ i ∈ s, b t i ≠ 0}) :
      s.1.card = stepDegree σ n ↔ s.1 = univ := by
    rw [← card_eq_iff_eq_univ, Fintype.card_fin]
    exact ⟨fun h ↦ h.trans (hn.trans ht.1.symm), fun h ↦ h.trans (ht.1.trans hn.symm)⟩
  have hy (s : {s : Finset (Fin (A t)) // ∀ i ∈ s, b t i ≠ 0}) (hs : s.1.card = stepDegree σ n) :
      β + (∑ r, ∑ i, Function.update b t (fun i ↦ b t i - if i ∈ s.1 then 1 else 0) r i : ℕ) =
        β'' := by
    have := sum_update_add_card b s.2
    omega
  refine (Correspondence.classSection_comp_arrow
    (isSplit_right_levelCorrespondence c hκ (stepDegree_eq n) (hs t) hN h)
    (hasFullSupport_kernelOver hκ hσ) (hasFullSupport_kernelOver hκ hσ) hq
    (fun s ↦ sum_update_add_card b s.2)
    (isPullSum_levelCorrespondence c hκ h hA hB hσ hb) h₁ h₂ hy).trans ?_
  let : Unique {s : {s : Finset (Fin (A t)) // ∀ i ∈ s, b t i ≠ 0} // s.1.card = stepDegree σ n} :=
    ⟨⟨⟨⟨univ, fun i _ ↦ hb' i⟩, (hq' _).2 rfl⟩⟩, fun s ↦ Subtype.ext (Subtype.ext ((hq' _).1 s.2))⟩
  refine congrArg₂ (fun (i : ℕ) f ↦ (-1 : ℤ) ^ i • f) hn ((Fintype.sum_unique _).trans ?_)
  have hAB (s) : A s ≤ B s := by
    have := h.mul_le s
    simpa [hσ] using this
  refine ClosedOver.classSection_congr _ _ _ (equal_schurClasses c (isUnion_firstColumns hκ hB) hAB
    (lowerParts_castLE b hAB) fun s i hi ↦ dif_neg hi.not_gt)

/-- The map of a letter is zero on products of Schur classes of partitions with a part zero. -/
theorem schurSection_comp_stepArrow_eq_zero (hA : ∀ t, A t ≤ m t) (hB : ∀ t, B t ≤ m t)
    {i : Fin (A t)} (hi : b t i = 0) :
    schurSection c hκ hσ hA b h₁ ≫ stepArrow c hκ hs hN h h₂ = 0 := by
  have hn : stepDegree σ n = n := if_pos (hσ t)
  have ht : A t = n ∧ B t = n + 1 := (h.eq_or.resolve_right fun h ↦ by simp [hσ] at h).2
  have hq (s : {s : Finset (Fin (A t)) // ∀ i ∈ s, b t i ≠ 0}) : s.1.card ≤ stepDegree σ n :=
    (card_le_univ _).trans_eq ((Fintype.card_fin _).trans (ht.1.trans hn.symm))
  have hq' (s : {s : Finset (Fin (A t)) // ∀ i ∈ s, b t i ≠ 0}) : s.1.card ≠ stepDegree σ n := by
    intro h
    have h' := (card_eq_iff_eq_univ s.1).1 (h.trans (hn.trans (ht.1.symm.trans
      (Fintype.card_fin _).symm)))
    exact s.2 i (h' ▸ mem_univ i) hi
  refine (Correspondence.classSection_comp_arrow
    (isSplit_right_levelCorrespondence c hκ (stepDegree_eq n) (hs t) hN h)
    (hasFullSupport_kernelOver hκ hσ) (hasFullSupport_kernelOver hκ hσ) hq
    (fun s ↦ sum_update_add_card b s.2)
    (isPullSum_levelCorrespondence c hκ h hA hB hσ hb) h₁ h₂ fun s hs ↦ (hq' s hs).elim).trans ?_
  have : IsEmpty
      {s : {s : Finset (Fin (A t)) // ∀ i ∈ s, b t i ≠ 0} // s.1.card = stepDegree σ n} :=
    ⟨fun s ↦ hq' s.1 s.2⟩
  rw [Fintype.sum_empty, smul_zero]

end FurtherNotions.WebsterWilliamson
