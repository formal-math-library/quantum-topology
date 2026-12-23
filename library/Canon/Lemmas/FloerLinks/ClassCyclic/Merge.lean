/-
Cyclic lattices on classes pass from digons to their merges.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.BrickTransfer
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsDigonFamilies

/-!
# Merges

A family of the merged height has one partner in a class of the digon: the pigment that makes the
second change is fixed on the class, or is the one of `a` and `b` that changes, or, if both change,
is chosen to be `a` by decorating the foam with `X - x_b`.

## Main results

* `FloerLinks.ClassCyclic.hasGeneratorOn_merged`: the classes of a merge.
-/

open GlFoam GlFoam.FoamBetween GlFoam.Brick LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {a b : Fin N} {𝓐 : FunctionRing N} {H : ℤ × ℤ →₀ ℤ} {i j δ : ℤ} {m : ℕ}

/-- Where a pigment of a merged family changes at the digon, it changes by `δ`. -/
theorem merged_sub_eq (hc : CanMerge H i j δ m) (h : HeightFamily (merged H i j) N) (x : Fin N) :
    h.1 x (i, j + 1) - h.1 x (i, j) = if x ∈ changing h.1 (i, j + 1) (i, j) then δ else 0 := by
  have hsum : H (i, j + 2) - H (i, j) = δ * ((m : ℤ) + 1) := by linarith [hc.first, hc.second]
  have := h.2.2 x ((i, j + 1), 0)
  simp only [jump, leftBrick, rightBrick, copyValue_apply, show j + 1 - 1 = j by ring,
    Prod.mk.injEq, show j ≠ j + 1 by omega, and_false, if_true, if_false, hsum,
    sign_mul_succ hc.sign] at this
  split_ifs with hb <;> simp [sub_eq_zero] at hb this ⊢
  exacts [this.resolve_left hb, hb]

/-- The Euler characteristic of the pair of a changing pigment and another at a digon. -/
theorem stepEuler_merged (hc : CanMerge H i j δ m) (h : HeightFamily (merged H i j) N)
    {c x : Fin N} (hcS : c ∈ changing h.1 (i, j + 1) (i, j)) (hxc : x ≠ c) :
    stepEuler (i, j + 1) h.1 (mergeEquiv hc ⟨h, c, hcS⟩).1 c x =
      if x ∈ changing h.1 (i, j + 1) (i, j) then 1 else 0 := by
  have hlev := h.merged_level
  have hL : ∀ y, h.1 y (i - 1, j + 2) = h.1 y (i - 1, j + 1) := fun y => by
    have := h.2.jump_eq_zero y (s := ((i - 1, j + 2), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply, hc.left,
        show j + 2 - 1 = j + 1 by ring])
    simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring] at this
    linarith
  have hR : ∀ y, h.1 y (i + 1, j + 1) = h.1 y (i + 1, j) := fun y => by
    have := h.2.jump_eq_zero y (s := ((i + 1, j + 1), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply, hc.right])
    simp only [jump, leftBrick, rightBrick, add_sub_cancel_right] at this
    linarith
  have hne : δ ≠ 0 := by rcases hc.sign with rfl | rfl <;> simp
  have hmoved : ∀ y, (mergeEquiv hc ⟨h, c, hcS⟩).1 y (i, j + 1) = h.1 y (i, j + 1) ↔ y ≠ c :=
    fun y => by simpa using mergeEquiv_middle_eq_iff hc ⟨h, c, hcS⟩ y
  obtain ⟨⟨⟨a₁, a₂⟩, a₃, a₄⟩, ⟨a₅, a₆⟩, a₇, a₈⟩ := h.merged_bounds hc c
  obtain ⟨⟨⟨b₁, b₂⟩, b₃, b₄⟩, ⟨b₅, b₆⟩, b₇, b₈⟩ := h.merged_bounds hc x
  have dc := merged_sub_eq hc h c
  have dx := merged_sub_eq hc h x
  rw [if_pos hcS] at dc
  have lc := hlev c
  have lx := hlev x
  have e₁ := hL c
  have e₂ := hL x
  have e₃ := hR c
  have e₄ := hR x
  rw [stepEuler, if_neg (by rw [hmoved, hmoved]; simp [hxc])]
  simp only [legCount_eq, hexNeighbour, Fin.sum_univ_six, show (0 : Fin 6) - 1 = 5 by decide,
    show (1 : Fin 6) - 1 = 0 by decide, show (2 : Fin 6) - 1 = 1 by decide,
    show (3 : Fin 6) - 1 = 2 by decide, show (4 : Fin 6) - 1 = 3 by decide,
    show (5 : Fin 6) - 1 = 4 by decide, Matrix.cons_val, Finsupp.sub_apply,
    add_sub_cancel_right, show j + 1 + 1 = j + 2 by ring]
  by_cases hxS : x ∈ changing h.1 (i, j + 1) (i, j) <;>
    simp only [hxS, if_true, if_false] at dx ⊢ <;>
    rcases hc.sign with rfl | rfl <;> push_cast <;> omega

/-- **The classes of a merge have generators if those of the digon have.** -/
theorem hasGeneratorOn_merged [IsClassRing a b 𝓐] (hS : HasStepFoams N) (hc : CanMerge H i j δ m)
    (fz : ∀ g : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H g.1))
    (hab : a ≠ b) (hH : ∀ h : HeightFamily H N, HasGeneratorOn 𝓐 a b (brickClass a b h))
    (h₀ : HeightFamily (merged H i j) N) : HasGeneratorOn 𝓐 a b (brickClass a b h₀) := by
  classical
  have hne : δ ≠ 0 := by rcases hc.sign with rfl | rfl <;> simp
  have hsplit : H = merged H i j + Finsupp.single (i, j + 1) ((1 : ℕ) : ℤ) ∨
      merged H i j = H + Finsupp.single (i, j + 1) ((1 : ℕ) : ℤ) := by
    rw [merged, copyValue, hc.second, Nat.cast_one]
    rcases hc.sign with rfl | rfl
    · exact Or.inr rfl
    · left
      rw [add_assoc, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, add_zero]
  obtain ⟨W, hW⟩ := hS (merged H i j) H (i, j + 1) 1 one_pos hsplit
  obtain ⟨W', hW'⟩ := hS H (merged H i j) (i, j + 1) 1 one_pos hsplit.symm
  set K := fun g : HeightFamily (merged H i j) N => changing g.1 (i, j + 1) (i, j)
  set fam : brickClass a b h₀ → HeightFamily (merged H i j) N := classFamily
  have hKx : ∀ γ x, x ≠ a → x ≠ b → (x ∈ K (fam γ) ↔ x ∈ K h₀) := fun γ x hxa hxb => by
    simp only [K, mem_changing, fam, classFamily_eq γ hxa hxb]
  have hKab : ∀ γ, (a ∈ K (fam γ) ∧ b ∈ K (fam γ) ↔ a ∈ K h₀ ∧ b ∈ K h₀) ∧
      (a ∈ K (fam γ) ∨ b ∈ K (fam γ) ↔ a ∈ K h₀ ∨ b ∈ K h₀) := fun γ => by
    have h1 := merged_sub_eq hc (fam γ) a
    have h2 := merged_sub_eq hc (fam γ) b
    have h3 := merged_sub_eq hc h₀ a
    have h4 := merged_sub_eq hc h₀ b
    have e := fun q => congrArg (fun g : ℤ × ℤ →₀ ℤ => g q) (classFamily_add_eq hab γ)
    simp only [Finsupp.add_apply] at e
    have e1 := e (i, j)
    have e2 := e (i, j + 1)
    have key : (if a ∈ K (fam γ) then δ else 0) + (if b ∈ K (fam γ) then δ else 0) =
        (if a ∈ K h₀ then δ else 0) + if b ∈ K h₀ then δ else 0 := by
      simp only [K, fam]
      linarith
    clear h1 h2 h3 h4 e e1 e2
    by_cases p1 : a ∈ K (fam γ) <;> by_cases p2 : b ∈ K (fam γ) <;>
      by_cases p3 : a ∈ K h₀ <;> by_cases p4 : b ∈ K h₀ <;>
      simp only [p1, p2, p3, p4, if_true, if_false] at key ⊢ <;>
      first | omega | simp
  -- the child of a colouring and the others in its class
  set child := fun (g : HeightFamily (merged H i j) N) (c : Fin N) (hcK : c ∈ K g) =>
    mergeEquiv hc ⟨g, c, hcK⟩
  have parent : ∀ (g : HeightFamily (merged H i j) N) (h' : HeightFamily H N),
      (IsStep (i, j + 1) g.1 h'.1 ∨ IsStep (i, j + 1) h'.1 g.1) →
        ∃ c hcK, h' = child g c hcK := fun g h' hs => by
    obtain ⟨⟨g', c, hcK⟩, rfl⟩ := (mergeEquiv hc).surjective h'
    obtain rfl : g' = g := eq_of_isStep_mergeEquiv hc ⟨g', c, hcK⟩ hs
    exact ⟨c, hcK, rfl⟩
  have hoff : ∀ g c hcK x, ∀ q, q ≠ (i, j + 1) → (child g c hcK).1 x q = g.1 x q :=
    fun g c hcK x q hq => by
      simp [child, Finsupp.single_eq_of_ne hq]
  have hmid : ∀ g c hcK x, (child g c hcK).1 x (i, j + 1) =
      g.1 x (i, j + 1) + if x = c then -δ else 0 := fun g c hcK x => by simp [child]
  by_cases hboth : a ∈ K h₀ ∧ b ∈ K h₀
  · have hbothγ : ∀ γ, a ∈ K (fam γ) ∧ b ∈ K (fam γ) := fun γ => (hKab γ).1.2 hboth
    set h₁ := child h₀ a hboth.1
    refine (hH h₁).of_pairs (π := fun γ => child (fam γ) a (hbothγ γ).1) (p := (i, j + 1))
      (fun γ x hxa hxb => ?_) (fun γ q hq => hoff _ _ _ a q hq) ?_
      ((carriesSpan_colourMatrix (W' 1)).sub_smul (carriesSpan_colourMatrix (W' 0))
        (𝓐.algebraMap_mem (X b)))
      (carriesSpan_colourMatrix (W 0)) (fun γ h' hcl hne' => ?_) (fun γ γ' hne' => ?_)
      fun γ => ?_
    · refine Finsupp.ext fun q => ?_
      rcases eq_or_ne q (i, j + 1) with rfl | hq
      · simp only [h₁, hmid, if_neg hxa, fam, classFamily_eq γ hxa hxb]
      · simp only [h₁, hoff _ _ _ _ q hq, fam, classFamily_eq γ hxa hxb]
    · exact ((isCoordinate_height _).add (IsCoordinate.const (-δ))).congr fun γ => by
        rw [hmid, if_pos rfl]
    · show colourMatrix N (W' 1) _ _ - _ * colourMatrix N (W' 0) _ _ = 0
      by_cases hs : IsStep (i, j + 1) h'.1 (fam γ).1 ∨ IsStep (i, j + 1) (fam γ).1 h'.1
      · obtain ⟨c, hcK, rfl⟩ := parent _ _ hs.symm
        have hcb : c = b := by
          by_contra hcb
          by_cases hca : c = a
          · exact hne' (by subst hca; rfl)
          · have := congrArg (fun g : ℤ × ℤ →₀ ℤ => g (i, j + 1)) (hcl c hca hcb)
            simp only [h₁, hmid, if_neg hca, if_true, fam, classFamily_eq γ hca hcb] at this
            omega
        subst hcb
        obtain ⟨w, w', hw, -, -⟩ := stepRoundTrip 𝓐 hab hW hW'
          (isStep_mergeEquiv hc ⟨fam γ, c, hcK⟩) (Or.inr (fz _))
        rw [(hw 1).2, (hw 0).2, stepPower_zero, stepPower_mergeEquiv, pow_one]
        ring
      · rw [hW'.colourMatrix_eq_zero 1 _ _ hs, hW'.colourMatrix_eq_zero 0 _ _ hs]
        simp
    · refine hW.colourMatrix_eq_zero 0 _ _ fun hs => hne' ?_
      exact (eq_of_isStep_mergeEquiv hc ⟨fam γ, a, (hbothγ γ).1⟩ hs).symm
    · obtain ⟨w, w', hw, hne', hu⟩ := stepRoundTrip 𝓐 hab hW hW'
        (isStep_mergeEquiv hc ⟨fam γ, a, (hbothγ γ).1⟩) (Or.inr (fz _))
      have he : stepEuler (i, j + 1) (fam γ).1 (child (fam γ) a (hbothγ γ).1).1 a b = 1 :=
        (stepEuler_merged hc (fam γ) (hbothγ γ).1 hab.symm).trans (if_pos (hbothγ γ).2)
      rw [he, zpow_one] at hu
      refine ⟨diagonal ℤ a b * (w * w'), ?_, mul_ne_zero (diagonal_ne_zero hab) hne', hu⟩
      show (colourMatrix N (W' 1) _ _ - _ * colourMatrix N (W' 0) _ _) * _ = _
      simp only [fam, child] at hw ⊢
      have hX := stepPower_mergeEquiv hc ⟨fam γ, a, (hbothγ γ).1⟩ 1
      simp only [fam, pow_one] at hX
      rw [(hw 1).2, (hw 0).2, (hw 0).1, stepPower_zero, hX]
      simp only [diagonal, map_sub]
      ring
  · -- the moved pigment: fixed, or the one of `a` and `b` that changes
    obtain ⟨c₀, hc₀⟩ : (K h₀).Nonempty := Finset.card_pos.1 (by
      show 0 < (changing h₀.1 (i, j + 1) (i, j)).card
      rw [h₀.2.card_changing hc]; omega)
    set sel : HeightFamily (merged H i j) N → Fin N := fun g =>
      if a ∈ K g then a else if b ∈ K g then b else c₀
    have hsel : ∀ γ, sel (fam γ) ∈ K (fam γ) := fun γ => by
      simp only [sel]
      split_ifs with ha hb
      · exact ha
      · exact hb
      · have hnot := (hKab γ).2.not.1 (by tauto)
        exact (hKx γ c₀ (fun e => hnot (Or.inl (e ▸ hc₀))) fun e => hnot (Or.inr (e ▸ hc₀))).2 hc₀
    have hsel₀ : sel h₀ ∈ K h₀ := by
      simp only [sel]
      split_ifs with ha hb
      exacts [ha, hb, hc₀]
    have hselx : ∀ γ x, x ≠ a → x ≠ b → (x = sel (fam γ) ↔ x = sel h₀) := fun γ x hxa hxb => by
      have := (hKab γ).2
      simp only [sel]
      split_ifs <;> simp_all
    set h₁ := child h₀ _ hsel₀
    refine (hH h₁).of_step hab hW' hW (Or.inr fz) (π := fun γ => child (fam γ) _ (hsel γ))
      (fun γ x hxa hxb => ?_) (fun γ => (isStep_mergeEquiv hc ⟨fam γ, _, hsel γ⟩).symm) ?_
      (fun γ h' hcl hs => ?_) (fun γ γ' hs => ?_) fun γ => ?_
    · refine Finsupp.ext fun q => ?_
      rcases eq_or_ne q (i, j + 1) with rfl | hq
      · simp only [h₁, hmid, hselx γ x hxa hxb, fam, classFamily_eq γ hxa hxb]
      · simp only [h₁, hoff _ _ _ _ q hq, fam, classFamily_eq γ hxa hxb]
    · refine (isCoordinate_height _).add (f := fun γ => (classFamily γ).1 a (i, j + 1)) ?_ |>.congr
        fun γ => hmid _ _ _ a
      by_cases hone : a ∈ K h₀ ∨ b ∈ K h₀
      · refine (((isCoordinate_height (i, j + 1)).sub (isCoordinate_height (i, j))).smul
          (-1)).congr fun γ => ?_
        rw [merged_sub_eq hc]
        have := (hKab γ).2.2 hone
        by_cases ha : a ∈ K (fam γ)
        · simp [sel, fam, K] at ha ⊢
          simp [ha]
        · simp only [sel, fam, K] at ha this ⊢
          rw [if_neg ha, if_pos (this.resolve_left ha), if_neg hab, if_neg ha]
          ring
      · refine (IsCoordinate.const 0).congr fun γ => if_neg fun e => hone ?_
        exact (hKab γ).2.1 (Or.inl (e ▸ hsel γ))
    · obtain ⟨c, hcK, rfl⟩ := parent _ _ hs.symm
      suffices c = sel (fam γ) by subst this; rfl
      by_contra hne'
      rcases em (c ≠ a ∧ c ≠ b) with hc' | hc'
      · have := congrArg (fun g : ℤ × ℤ →₀ ℤ => g (i, j + 1)) (hcl c hc'.1 hc'.2)
        simp only [h₁, hmid, if_true, classFamily_eq γ hc'.1 hc'.2] at this
        rw [if_neg (fun e => hne' ((hselx γ c hc'.1 hc'.2).2 e))] at this
        omega
      · have h1 := (hKab γ).1.not.2 hboth
        simp only [sel] at hne'
        obtain rfl | rfl : c = a ∨ c = b := by tauto
        · exact hne' (if_pos hcK).symm
        · exact hne' (by rw [if_neg (fun ha => h1 ⟨ha, hcK⟩), if_pos hcK])
    · exact (eq_of_isStep_mergeEquiv hc ⟨fam γ, _, hsel γ⟩ hs.symm).symm
    · rw [stepEuler_comm (hoff (fam γ) _ (hsel γ))]
      suffices key : ∀ g c hcK, ¬ (a ∈ K g ∧ b ∈ K g) →
          stepEuler (i, j + 1) g.1 (child g c hcK).1 a b = 0 from
        key _ _ (hsel γ) ((hKab γ).1.not.2 hboth)
      intro g c hcK hn
      by_cases ha : a = c
      · subst ha
        exact (stepEuler_merged hc g hcK hab.symm).trans (if_neg fun hb => hn ⟨hcK, hb⟩)
      · by_cases hb : b = c
        · subst hb
          refine Eq.trans ?_ ((stepEuler_merged hc g hcK hab).trans
            (if_neg fun ha' => hn ⟨ha', hcK⟩))
          simp only [stepEuler, legCount_sub_comm (g.1 b) (g.1 a), iff_comm
            (a := (child g b hcK).1 b (i, j + 1) = g.1 b (i, j + 1)), child]
        · have hmoved : ∀ y, (child g c hcK).1 y (i, j + 1) = g.1 y (i, j + 1) ↔ y ≠ c :=
              fun y => by
            simpa [child] using mergeEquiv_middle_eq_iff hc ⟨g, c, hcK⟩ y
          rw [stepEuler, if_pos]
          rw [hmoved, hmoved]
          simp [ha, hb]

end FloerLinks.ClassCyclic
