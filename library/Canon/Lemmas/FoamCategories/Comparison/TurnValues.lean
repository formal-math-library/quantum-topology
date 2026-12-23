/-
The cups and caps of rungs on coloured paths.
-/
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams
import Canon.Lemmas.FoamCategories.SymModel.ColouredWord
import Canon.Lemmas.FoamCategories.SymModel.FoamPieces
import Canon.Lemmas.FoamCategories.SymModel.PlacedValue
import Canon.Lemmas.FoamCategories.SymModel.WebLattice

/-!
# The values of the cups and caps of two rungs

At every colouring by disjoint sets of pigments the cup between the identity and two rungs and
the cap back are not zero, and every such colouring is passed on by every web.

* `FoamCat.SymModel.exists_isPath_of_disjointOk`: they pass every web.
* `FoamCat.SymModel.exists_stateOp_capEFFoam_ne_zero`,
  `FoamCat.SymModel.exists_stateOp_capFEFoam_ne_zero`,
  `FoamCat.SymModel.stateOp_cupEFFoam_ne_zero`, `FoamCat.SymModel.stateOp_cupFEFoam_ne_zero`:
  the values.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ}

/-- A merge that the labels pass has a colouring beyond it. -/
theorem exists_mem_mergeSucc : ∀ {p : ℕ} {c : List (Finset (Fin n))}, c.Pairwise Disjoint →
    WebStep.mergeLabels n p (c.map Finset.card) ≠ none → ∃ c', c' ∈ mergeSucc p c
  | 0, A :: B :: r, hd, h => by
    simp only [List.map_cons, WebStep.mergeLabels] at h
    split_ifs at h with hpos
    · refine ⟨(A ∪ B) :: r, ?_⟩
      rw [mergeSucc, if_pos ⟨(List.pairwise_cons.1 hd).1 B List.mem_cons_self, hpos.1, hpos.2.1⟩]
      exact Finset.mem_singleton_self _
    · exact absurd rfl h
  | p + 1, A :: r, hd, h => by
    obtain ⟨c', hc'⟩ := exists_mem_mergeSucc (p := p) (List.pairwise_cons.1 hd).2 fun e => h (by
      rw [List.map_cons, WebStep.mergeLabels, e]; rfl)
    exact ⟨A :: c', Finset.mem_image.2 ⟨c', hc', rfl⟩⟩
  | 0, [], _, h => absurd (by simp [WebStep.mergeLabels]) h
  | 0, [A], _, h => absurd (by simp [WebStep.mergeLabels]) h
  | _ + 1, [], _, h => absurd (by simp [WebStep.mergeLabels]) h

/-- A split that the labels pass has a colouring beyond it. -/
theorem exists_mem_splitSucc : ∀ {p a : ℕ} {c : List (Finset (Fin n))},
    WebStep.splitLabels a p (c.map Finset.card) ≠ none → ∃ c', c' ∈ splitSucc p a c
  | 0, a, S :: r, h => by
    simp only [List.map_cons, WebStep.splitLabels] at h
    split_ifs at h with hpos
    · obtain ⟨B, hB, hB'⟩ := Finset.exists_subset_card_eq (show a ≤ S.card by omega)
      refine ⟨B :: (S \ B) :: r, ?_⟩
      rw [splitSucc, if_pos hpos]
      exact Finset.mem_image.2 ⟨B, Finset.mem_powersetCard.2 ⟨hB, hB'⟩, rfl⟩
    · exact absurd rfl h
  | p + 1, a, A :: r, h => by
    obtain ⟨c', hc'⟩ := exists_mem_splitSucc (p := p) (a := a) (c := r) fun e => h (by
      rw [List.map_cons, WebStep.splitLabels, e]; rfl)
    exact ⟨A :: c', Finset.mem_image.2 ⟨c', hc', rfl⟩⟩
  | 0, a, [], h => absurd (by simp [WebStep.splitLabels]) h
  | _ + 1, a, [], h => absurd (by simp [WebStep.splitLabels]) h

/-- **A colouring by disjoint sets passes every web.** -/
theorem exists_isPath_of_disjointOk {o : Option (List ℕ)} {c : List (Finset (Fin n))}
    (hc : disjointOk o c) : ∀ {w : List WebStep}, wordAct (webAct n) w o ≠ none →
      ∃ c' s, IsPath (succStep webSucc) w c c' s
  | [], _ => ⟨c, [c], rfl, rfl⟩
  | v :: w, h => by
    obtain ⟨c₁, s, hs⟩ := exists_isPath_of_disjointOk hc (w := w) fun e => h (by
      rw [wordAct_cons, e]; rfl)
    obtain ⟨⟨l, hl, hcl⟩, hd⟩ := stepsAllowed_disjointOk.ok_of_isPath hc hs
    rw [wordAct_cons, hl] at h
    rw [← hcl] at h
    obtain ⟨c', hc'⟩ : ∃ c', c' ∈ webSucc v c₁ := by
      cases v with
      | merge p => exact exists_mem_mergeSucc hd h
      | split p a => exact exists_mem_splitSucc h
    exact ⟨c', c' :: s, c₁, s, hs, hc', rfl⟩

/-- Two neighbouring facets of a colouring by disjoint sets are disjoint. -/
theorem disjoint_of_visible {CL CR : List (Finset (Fin n))} {A B : Finset (Fin n)}
    (h : (visible (CL ++ [A, B] ++ CR)).Pairwise Disjoint) : Disjoint A B := by
  by_cases hA : A = ∅
  · exact hA ▸ Finset.disjoint_empty_left B
  by_cases hB : B = ∅
  · exact hB ▸ Finset.disjoint_empty_right A
  simp only [visible_append, visible_cons, hA, hB, if_false, visible_nil, List.pairwise_append,
    List.pairwise_cons] at h
  exact h.1.2.1.1 B List.mem_cons_self

variable {K : Type*} [Field K] {x : Fin n → K} {L R : List ℕ} {a b : ℕ}
  {c : List (Finset (Fin n))}

/-- A path of a word with one more vertex in front and one behind. -/
theorem fits_of_isPath {w : List WebStep} {U : List (List (Finset (Fin n)))}
    {c c' : List (Finset (Fin n))} (h : IsPath (succStep webSucc) w c c' (pathOf U)) : Fits w U :=
  h.length_eq

variable {CL CR : List (Finset (Fin n))}

/-- The paths of the four vertices around a rung of one pigment. -/
theorem isPath_rungVertices (hL : CL.map Finset.card = L) {A B : Finset (Fin n)} {p : Fin n}
    (hA : A.card = a) (hB : B.card = b) (hAp : Disjoint A {p}) (hpB : Disjoint {p} B) :
    IsPath (succStep webSucc) (mergeWord L a 1) (visible (CL ++ [A, {p}, B] ++ CR))
        (visible (CL ++ [A ∪ {p}, B] ++ CR))
        (pathOf [CL ++ [A ∪ {p}, B] ++ CR, CL ++ [A, {p}, B] ++ CR]) ∧
      IsPath (succStep webSucc) (splitWord L a 1) (visible (CL ++ [A ∪ {p}, B] ++ CR))
        (visible (CL ++ [A, {p}, B] ++ CR))
        (pathOf [CL ++ [A, {p}, B] ++ CR, CL ++ [A ∪ {p}, B] ++ CR]) ∧
      IsPath (succStep webSucc) (mergeWord (L ++ [a]) 1 b) (visible (CL ++ [A, {p}, B] ++ CR))
        (visible (CL ++ [A, {p} ∪ B] ++ CR))
        (pathOf [CL ++ [A, {p} ∪ B] ++ CR, CL ++ [A, {p}, B] ++ CR]) ∧
      IsPath (succStep webSucc) (splitWord (L ++ [a]) 1 b) (visible (CL ++ [A, {p} ∪ B] ++ CR))
        (visible (CL ++ [A, {p}, B] ++ CR))
        (pathOf [CL ++ [A, {p}, B] ++ CR, CL ++ [A, {p} ∪ B] ++ CR]) := by
  subst hA hB
  have hL' : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  have d₁ := Finset.union_sdiff_cancel_left hAp
  have d₂ := Finset.union_sdiff_cancel_left hpB
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc] using
      (isPath_mergeWord (CR := B :: CR) L hL A {p} (visible (CL ++ [A ∪ {p}, B] ++ CR))
        (pathOf [CL ++ [A ∪ {p}, B] ++ CR, CL ++ [A, {p}, B] ++ CR])).2
        ⟨hAp, by simp [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc],
          by simp [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc]⟩
  · have := (isPath_splitWord (CR := B :: CR) L hL (S := A ∪ {p}) (a := A.card) (b := 1) (by
      rw [Finset.card_union_of_disjoint hAp, Finset.card_singleton])
        (visible (CL ++ [A, {p}, B] ++ CR))
        (pathOf [CL ++ [A, {p}, B] ++ CR, CL ++ [A ∪ {p}, B] ++ CR])).2
      ⟨A, Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, rfl⟩,
        by rw [d₁]; simp [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc],
        by rw [d₁]; simp [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc]⟩
    simpa [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc] using this
  · simpa [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc] using
      (isPath_mergeWord (CR := CR) (L ++ [A.card]) hL' {p} B
        (visible (CL ++ [A, {p} ∪ B] ++ CR))
        (pathOf [CL ++ [A, {p} ∪ B] ++ CR, CL ++ [A, {p}, B] ++ CR])).2
        ⟨hpB, by simp [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc],
          by simp [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc]⟩
  · have := (isPath_splitWord (CR := CR) (L ++ [A.card]) hL' (S := {p} ∪ B) (a := 1) (b := B.card)
      (by rw [Finset.card_union_of_disjoint hpB, Finset.card_singleton])
        (visible (CL ++ [A, {p}, B] ++ CR))
        (pathOf [CL ++ [A, {p}, B] ++ CR, CL ++ [A, {p} ∪ B] ++ CR])).2
      ⟨{p}, Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, by simp⟩,
        by rw [d₂]; simp [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc],
        by rw [d₂]; simp [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc]⟩
    simpa [-Finset.union_singleton, -Finset.singleton_union, List.append_assoc] using this

/-- The two sides of a pigment of the left upright. -/
theorem exists_eq_union_singleton_left
    (hc : disjointOk (some (eraseZeros (L ++ [a + 1, b] ++ R))) c) :
    ∃ CL CR A B, ∃ p : Fin n, CL.map Finset.card = L ∧ A.card = a ∧ B.card = b ∧
      Disjoint A {p} ∧ Disjoint {p} B ∧ c = visible (CL ++ [A ∪ {p}, B] ++ CR) := by
  obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc.1
  obtain ⟨S, B, rfl, hS, hB⟩ := exists_of_map_card_pair hM
  have hSB := disjoint_of_visible hc.2
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  refine ⟨CL, CR, S.erase p, B, p, hL, by rw [Finset.card_erase_of_mem hp]; omega, hB, by simp,
    hSB.mono_left (Finset.singleton_subset_iff.2 hp), ?_⟩
  rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hp]

/-- The two sides of a pigment of the right upright. -/
theorem exists_eq_union_singleton_right
    (hc : disjointOk (some (eraseZeros (L ++ [a, b + 1] ++ R))) c) :
    ∃ CL CR A B, ∃ p : Fin n, CL.map Finset.card = L ∧ A.card = a ∧ B.card = b ∧
      Disjoint A {p} ∧ Disjoint {p} B ∧ c = visible (CL ++ [A, {p} ∪ B] ++ CR) := by
  obtain ⟨CL, CM, CR, hL, hM, -, rfl⟩ := exists_of_webOk hc.1
  obtain ⟨A, S, rfl, hA, hS⟩ := exists_of_map_card_pair hM
  have hAS := disjoint_of_visible hc.2
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  refine ⟨CL, CR, A, S.erase p, p, hL, hA, by rw [Finset.card_erase_of_mem hp]; omega,
    hAS.mono_right (Finset.singleton_subset_iff.2 hp), by simp, ?_⟩
  rw [← Finset.insert_eq, Finset.insert_erase hp]

/-- The cap from `E F` is not zero at a colouring. -/
theorem exists_stateOp_capEFFoam_ne_zero (hx : Function.Injective x)
    (hc : disjointOk (some (eraseZeros (L ++ [a + 1, b] ++ R))) c) :
    ∃ t, IsPath (succStep webSucc) (eRung L a b 1 ++ fRung L a b 1) c c t ∧
      stateOp (foamLoc x) (capEFFoam K L a b R) (single t 1) ≠ 0 := by
  obtain ⟨CL, CR, A, B, p, hL, rfl, rfl, hAp, hpB, rfl⟩ := exists_eq_union_singleton_left hc
  have hL' : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  obtain ⟨m₁, s₁, m₂, s₂⟩ := isPath_rungVertices (CR := CR) hL rfl rfl hAp hpB
  set T₁ := CL ++ [A ∪ {p}, B] ++ CR with hT₁
  set T₂ := CL ++ [A, {p}, B] ++ CR with hT₂
  set T₃ := CL ++ [A, {p} ∪ B] ++ CR with hT₃
  refine ⟨pathOf [T₁, T₂, T₃, T₂, T₁], isPath_pathOf_append (U := [T₁, T₂]) (V := [T₂, T₁])
    (isPath_pathOf_append (U := [T₁]) (V := [T₃]) m₁ s₂)
    (isPath_pathOf_append (U := [T₃]) (V := [T₁]) m₂ s₁), ?_⟩
  have hu := stateOp_unzip x (R := R) (CR := CR) hL' hpB hpB rfl rfl
  rw [if_pos rfl, Finset.card_singleton] at hu
  have e₁ := stateOp_whisk_single x (U := [T₁]) (V := [T₁]) (a := T₂) (b := T₂)
    (fits_of_isPath m₁) (fits_of_isPath s₁) (T := [T₂, T₃, T₂]) rfl rfl (T' := [T₂]) rfl rfl
    (by simpa [hT₂, hT₃, -Finset.singleton_union, List.append_assoc] using hu)
  simp only [List.cons_append, List.nil_append] at e₁
  rw [capEFFoam, placed, placed, stateOp_mul, LinearMap.comp_apply, e₁, whisk_nil]
  have hcap := stateOp_cap x (R := B.card :: R) (CR := B :: CR) hL hAp
  rw [Finset.card_singleton] at hcap
  rw [show pathOf [T₁, T₂, T₁] = pathOf [CL ++ [A ∪ {p}] ++ B :: CR,
      CL ++ [A, {p}] ++ B :: CR, CL ++ [A ∪ {p}] ++ B :: CR] by
    simp [hT₁, hT₂, -Finset.union_singleton, List.append_assoc], hcap]
  exact smul_ne_zero (inv_ne_zero (discriminant_ne_zero x hx hAp.symm)) (by simp)

/-- The cap from `F E` is not zero at a colouring. -/
theorem exists_stateOp_capFEFoam_ne_zero (hx : Function.Injective x)
    (hc : disjointOk (some (eraseZeros (L ++ [a, b + 1] ++ R))) c) :
    ∃ t, IsPath (succStep webSucc) (fRung L a b 1 ++ eRung L a b 1) c c t ∧
      stateOp (foamLoc x) (capFEFoam K L a b R) (single t 1) ≠ 0 := by
  obtain ⟨CL, CR, A, B, p, hL, rfl, rfl, hAp, hpB, rfl⟩ := exists_eq_union_singleton_right hc
  have hL' : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  obtain ⟨m₁, s₁, m₂, s₂⟩ := isPath_rungVertices (CR := CR) hL rfl rfl hAp hpB
  set T₁ := CL ++ [A ∪ {p}, B] ++ CR with hT₁
  set T₂ := CL ++ [A, {p}, B] ++ CR with hT₂
  set T₃ := CL ++ [A, {p} ∪ B] ++ CR with hT₃
  refine ⟨pathOf [T₃, T₂, T₁, T₂, T₃], isPath_pathOf_append (U := [T₃, T₂]) (V := [T₂, T₃])
    (isPath_pathOf_append (U := [T₃]) (V := [T₁]) m₂ s₁)
    (isPath_pathOf_append (U := [T₁]) (V := [T₃]) m₁ s₂), ?_⟩
  have hu := stateOp_unzip x (R := B.card :: R) (CR := B :: CR) hL hAp hAp rfl rfl
  rw [if_pos rfl, Finset.card_singleton] at hu
  have e₁ := stateOp_whisk_single x (U := [T₃]) (V := [T₃]) (a := T₂) (b := T₂)
    (fits_of_isPath m₂) (fits_of_isPath s₂) (T := [T₂, T₁, T₂]) rfl rfl (T' := [T₂]) rfl rfl
    (by simpa [hT₁, hT₂, -Finset.union_singleton, List.append_assoc] using hu)
  simp only [List.cons_append, List.nil_append] at e₁
  rw [capFEFoam, placed, placed, stateOp_mul, LinearMap.comp_apply, e₁, whisk_nil]
  have hcap := stateOp_cap x (R := R) (CR := CR) hL' hpB
  rw [Finset.card_singleton] at hcap
  rw [show pathOf [T₃, T₂, T₃] = pathOf [(CL ++ [A]) ++ [{p} ∪ B] ++ CR,
      (CL ++ [A]) ++ [{p}, B] ++ CR, (CL ++ [A]) ++ [{p} ∪ B] ++ CR] by
    simp [hT₂, hT₃, -Finset.singleton_union, List.append_assoc], hcap]
  exact smul_ne_zero (inv_ne_zero (discriminant_ne_zero x hx hpB.symm)) (by simp)

/-- A path of five colourings that vary in the middle determines their facets. -/
theorem eq_of_pathOf_eq {A A' B B' : Finset (Fin n)} {P : List (Finset (Fin n))}
    {CR' CR'' : List (Finset (Fin n))} (hA : A.card = a) (hA' : A'.card = a) (ha : 0 < a)
    (hP : (visible (CL ++ P)).length + 1 ≤ (visible (CL ++ [A, B] ++ CR')).length)
    (hP' : (visible (CL ++ P)).length + 1 ≤ (visible (CL ++ [A', B'] ++ CR'')).length)
    {r r' : List (List (Finset (Fin n)))}
    (e : pathOf ((CL ++ P) :: (CL ++ [A, B] ++ CR') :: r) =
      pathOf ((CL ++ P) :: (CL ++ [A', B'] ++ CR'') :: r')) : A = A' := by
  have h₁ : visible (CL ++ P) ≠ visible (CL ++ [A, B] ++ CR') := fun h => by
    rw [h] at hP; omega
  have h₂ : visible (CL ++ P) ≠ visible (CL ++ [A', B'] ++ CR'') := fun h => by
    rw [h] at hP'; omega
  rw [pathOf, pathOf, if_neg h₁, if_neg h₂, List.cons.injEq] at e
  obtain ⟨t, ht⟩ := exists_pathOf_cons (CL ++ [A, B] ++ CR') r
  obtain ⟨t', ht'⟩ := exists_pathOf_cons (CL ++ [A', B'] ++ CR'') r'
  rw [ht, ht'] at e
  have h := (List.cons.inj e.2).1
  have hA₀ : A ≠ ∅ := fun h => by simp [h] at hA; omega
  have hA₀' : A' ≠ ∅ := fun h => by simp [h] at hA'; omega
  simp only [visible_append, List.append_assoc, visible_cons, hA₀, hA₀', if_false,
    List.cons_append] at h
  exact (List.cons.inj (List.append_cancel_left h)).1

/-- The cup to `E F` is not zero at any colouring. -/
theorem stateOp_cupEFFoam_ne_zero (hx : Function.Injective x)
    (hc : disjointOk (some (eraseZeros (L ++ [a + 1, b] ++ R))) c) :
    stateOp (foamLoc x) (cupEFFoam K L a b R) (single [c] 1) ≠ 0 := by
  classical
  obtain ⟨CL, CR, A, B, p, hL, rfl, rfl, hAp, hpB, rfl⟩ := exists_eq_union_singleton_left hc
  have hSB : Disjoint (A ∪ {p}) B := disjoint_of_visible hc.2
  have hS : (A ∪ {p}).card = A.card + 1 := by
    rw [Finset.card_union_of_disjoint hAp, Finset.card_singleton]
  set S := A ∪ {p} with hSdef
  let T₁ := CL ++ [S, B] ++ CR
  let T₂ : Finset (Fin n) → List (Finset (Fin n)) := fun F => CL ++ [F, S \ F, B] ++ CR
  let T₃ : Finset (Fin n) → List (Finset (Fin n)) := fun F => CL ++ [F, (S \ F) ∪ B] ++ CR
  let Q : Finset (Fin n) → List (List (Finset (Fin n))) := fun F =>
    pathOf [T₁, T₂ F, T₃ F, T₂ F, T₁]
  rw [show ([visible (CL ++ [S, B] ++ CR)] : List _) = pathOf [T₁] from rfl, cupEFFoam, placed,
    placed, stateOp_mul, LinearMap.comp_apply, whisk_nil]
  have e₁ := stateOp_cup x (R := B.card :: R) (CR := B :: CR) (a := A.card) (b := 1) hL hS
  rw [show pathOf [T₁] = pathOf [CL ++ [S] ++ B :: CR] by simp [T₁, List.append_assoc], e₁, map_sum]
  have e₂ : ∀ F ∈ S.powersetCard A.card, stateOp (foamLoc x) (whisk K (mergeWord L A.card 1)
      (splitWord L A.card 1) (pieceCell K (L ++ [A.card]) (.zip 1 B.card) R))
        (single (pathOf [CL ++ [S] ++ B :: CR, CL ++ [F, S \ F] ++ B :: CR,
          CL ++ [S] ++ B :: CR]) 1) = discriminant x B (S \ F) • single (Q F) (1 : K) := by
    intro F hF
    obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
    have hq : (S \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFS, hS, hFc]; omega
    obtain ⟨q, hqe⟩ := Finset.card_eq_one.1 hq
    have hFq : Disjoint F {q} := hqe ▸ Finset.disjoint_sdiff
    have hu : F ∪ {q} = S := hqe ▸ Finset.union_sdiff_of_subset hFS
    have hqB : Disjoint {q} B := hqe ▸ hSB.mono_left Finset.sdiff_subset
    obtain ⟨m₁, s₁, -, -⟩ := isPath_rungVertices (CR := CR) hL hFc rfl hFq hqB
    rw [hu] at m₁ s₁
    have hz := stateOp_zip x (L := L ++ [A.card]) (R := R) (CL := CL ++ [F]) (CR := CR)
      (A := {q}) (B := B) (by simp [hL, hFc])
    rw [Finset.card_singleton] at hz
    have e := stateOp_whisk_smul x (U := [T₁]) (V := [T₁]) (a := T₂ F) (b := T₂ F)
      (m := pieceCell K (L ++ [A.card]) (.zip 1 B.card) R)
      (u := mergeWord L A.card 1) (v := splitWord L A.card 1)
      (fits_of_isPath (by simpa [T₁, T₂, hqe] using m₁))
      (fits_of_isPath (by simpa [T₁, T₂, hqe] using s₁)) (T := [T₂ F]) rfl rfl
      (T' := [T₂ F, T₃ F, T₂ F]) rfl rfl (r := discriminant x B (S \ F))
      (by simpa [T₂, T₃, hqe, -Finset.singleton_union, List.append_assoc] using hz)
    simpa [T₁, T₂, Q, List.append_assoc] using e
  rw [Finset.sum_congr rfl e₂]
  intro h0
  have hA : A ∈ S.powersetCard A.card :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, rfl⟩
  have h := congrArg (fun v => v (Q A)) h0
  simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem A hA fun F hF hne => ?_, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
  · exact discriminant_ne_zero x hx (hSB.mono_left Finset.sdiff_subset).symm h
  · obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
    by_cases ha : A.card = 0
    · exact absurd ((Finset.card_eq_zero.1 (hFc.trans ha)).trans
        (Finset.card_eq_zero.1 ha).symm) hne
    have hSne : S ≠ ∅ := fun h => by simp [h] at hS
    have hlen : ∀ G ∈ S.powersetCard A.card, (visible (CL ++ ([S, B] ++ CR))).length + 1 ≤
        (visible (CL ++ [G, S \ G] ++ B :: CR)).length := fun G hG => by
      obtain ⟨hGS, hGc⟩ := Finset.mem_powersetCard.1 hG
      have h₁ : G ≠ ∅ := fun h => by simp [h] at hGc; omega
      have h₂ : S \ G ≠ ∅ := fun h => by
        have := Finset.card_sdiff_of_subset hGS
        rw [h, hS, hGc] at this
        simp at this
      simp [h₁, h₂, hSne]
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    intro e
    refine hne (eq_of_pathOf_eq (CL := CL) (B := S \ F) (B' := S \ A) (CR' := B :: CR)
      (CR'' := B :: CR) (P := [S, B] ++ CR) hFc rfl (Nat.pos_of_ne_zero ha) (hlen F hF) (hlen A hA)
      (r := [T₃ F, T₂ F, T₁]) (r' := [T₃ A, T₂ A, T₁]) ?_)
    simpa [Q, T₁, T₂, List.append_assoc] using e.symm

/-- The cup to `F E` is not zero at any colouring. -/
theorem stateOp_cupFEFoam_ne_zero (hx : Function.Injective x)
    (hc : disjointOk (some (eraseZeros (L ++ [a, b + 1] ++ R))) c) :
    stateOp (foamLoc x) (cupFEFoam K L a b R) (single [c] 1) ≠ 0 := by
  classical
  obtain ⟨CL, CR, A, B, p, hL, rfl, rfl, hAp, hpB, rfl⟩ := exists_eq_union_singleton_right hc
  have hAS : Disjoint A ({p} ∪ B) := disjoint_of_visible hc.2
  have hS : ({p} ∪ B).card = 1 + B.card := by
    rw [Finset.card_union_of_disjoint hpB, Finset.card_singleton]
  have hL' : (CL ++ [A]).map Finset.card = L ++ [A.card] := by simp [hL]
  set S := {p} ∪ B with hSdef
  let T₃ := CL ++ [A, S] ++ CR
  let T₂ : Finset (Fin n) → List (Finset (Fin n)) := fun F => CL ++ [A, F, S \ F] ++ CR
  let T₁ : Finset (Fin n) → List (Finset (Fin n)) := fun F => CL ++ [A ∪ F, S \ F] ++ CR
  let Q : Finset (Fin n) → List (List (Finset (Fin n))) := fun F =>
    pathOf [T₃, T₂ F, T₁ F, T₂ F, T₃]
  rw [show ([visible (CL ++ [A, S] ++ CR)] : List _) = pathOf [T₃] from rfl, cupFEFoam, placed,
    placed, stateOp_mul, LinearMap.comp_apply, whisk_nil]
  have e₁ := stateOp_cup x (R := R) (CR := CR) (a := 1) (b := B.card) hL' hS
  rw [show pathOf [T₃] = pathOf [(CL ++ [A]) ++ [S] ++ CR] by simp [T₃, List.append_assoc], e₁,
    map_sum]
  have e₂ : ∀ F ∈ S.powersetCard 1, stateOp (foamLoc x)
      (whisk K (mergeWord (L ++ [A.card]) 1 B.card) (splitWord (L ++ [A.card]) 1 B.card)
        (pieceCell K L (.zip A.card 1) (B.card :: R)))
      (single (pathOf [(CL ++ [A]) ++ [S] ++ CR, (CL ++ [A]) ++ [F, S \ F] ++ CR,
        (CL ++ [A]) ++ [S] ++ CR]) 1) = discriminant x F A • single (Q F) (1 : K) := by
    intro F hF
    obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hFc
    have hq : (S \ {q}).card = B.card := by
      rw [Finset.card_sdiff_of_subset hFS, hS, Finset.card_singleton]
      omega
    have hAq : Disjoint A {q} := hAS.mono_right hFS
    have hu : {q} ∪ S \ {q} = S := Finset.union_sdiff_of_subset hFS
    obtain ⟨-, -, m₂, s₂⟩ := isPath_rungVertices (CR := CR) hL (A := A) (B := S \ {q}) rfl hq hAq
      Finset.disjoint_sdiff
    rw [hu] at m₂ s₂
    have hz := stateOp_zip x (R := B.card :: R) (CR := (S \ {q}) :: CR) (A := A) (B := {q}) hL
    rw [Finset.card_singleton] at hz
    have e := stateOp_whisk_smul x (U := [T₃]) (V := [T₃]) (a := T₂ {q}) (b := T₂ {q})
      (m := pieceCell K L (.zip A.card 1) (B.card :: R))
      (u := mergeWord (L ++ [A.card]) 1 B.card) (v := splitWord (L ++ [A.card]) 1 B.card)
      (fits_of_isPath m₂) (fits_of_isPath s₂) (T := [T₂ {q}]) rfl rfl
      (T' := [T₂ {q}, T₁ {q}, T₂ {q}]) rfl rfl (r := discriminant x {q} A)
      (by simpa [T₂, T₁, -Finset.union_singleton, List.append_assoc] using hz)
    simpa [T₂, T₃, Q, List.append_assoc] using e
  rw [Finset.sum_congr rfl e₂]
  intro h0
  have hP : {p} ∈ S.powersetCard 1 :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, Finset.card_singleton p⟩
  have h := congrArg (fun v => v (Q {p})) h0
  simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem {p} hP fun F hF hne => ?_, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
  · exact discriminant_ne_zero x hx hAp.symm h
  · by_cases hb : B.card = 0
    · obtain rfl := Finset.card_eq_zero.1 hb
      obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.1 hF
      exact absurd (Finset.eq_of_subset_of_card_le (by simpa [hSdef] using hFS)
        (by simp [hFc])) hne
    have hSne : S ≠ ∅ := fun h => by simp [h] at hS; omega
    have hlen : ∀ G ∈ S.powersetCard 1, (visible ((CL ++ [A]) ++ ([S] ++ CR))).length + 1 ≤
        (visible ((CL ++ [A]) ++ [G, S \ G] ++ CR)).length := fun G hG => by
      obtain ⟨hGS, hGc⟩ := Finset.mem_powersetCard.1 hG
      have h₁ : G ≠ ∅ := fun h => by simp [h] at hGc
      have h₂ : S \ G ≠ ∅ := fun h => by
        have := Finset.card_sdiff_of_subset hGS
        rw [h, hS, hGc] at this
        simp at this
        omega
      by_cases hA₀ : A = ∅ <;> simp [h₁, h₂, hSne, hA₀]
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    intro e
    refine hne (eq_of_pathOf_eq (CL := CL ++ [A]) (B := S \ F) (B' := S \ {p}) (CR' := CR)
      (CR'' := CR) (P := [S] ++ CR) (Finset.mem_powersetCard.1 hF).2 (Finset.card_singleton p)
      Nat.one_pos (hlen F hF) (hlen {p} hP)
      (r := [T₁ F, T₂ F, T₃]) (r' := [T₁ {p}, T₂ {p}, T₃]) ?_)
    simpa [Q, T₂, T₃, List.append_assoc] using e.symm

end FoamCat.SymModel
