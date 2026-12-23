/-
Squares between windows of a diagram and the refined windows.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.PassWindows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RefinedTowers

/-!
# Squares of refined windows

A map of a window with one block and a map of the refined window, neither of them zero, make a
square with the refinements up to a scalar when the classes of the window are free on one.  Local moves through a refined window are
one map of it, so the moves along the chain of one segment are a scalar times the map of the
segment, read through the refinements.

## Main results

* `FoamCat.hasFreeHom_of_spanned`: spanned classes with a map that is not zero are free.
* `FoamCat.IsRefinement.exists_eq_smul_window`: the square up to a scalar.
* `FoamCat.IsRefinement.exists_eq_smul_moves`: **moves through a refined window**.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [Field k]

/-- Classes that are multiples of one, with one that is not zero, are free. -/
theorem hasFreeHom_of_spanned {a b : ℕ} {X Y : (⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩}
    (h : ∃ D : X ⟶ Y, ∀ f, ∃ c : k, f = c • D) {g : X ⟶ Y} (hg : g ≠ 0) :
    HasFreeHom (k := k) X Y := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨c₀, hc₀⟩ := hD g
  refine ⟨D, hD, fun c hc => ?_⟩
  by_contra hne
  refine hg (hc₀.trans ?_)
  have := congrArg ((c₀ / c) • ·) hc
  simp only [smul_zero] at this
  erw [smul_smul, div_mul_cancel₀ c₀ hne] at this
  exact this

variable {n b p q m e m' e' : ℕ} {s : TowerStage} {A B : List RefinedItem}
  {X Y L Bk X' Y' L' Bk' : List TowerStage}

/-- The two refinements of the windows. -/
structure IsWindowPair (n b p q m e m' e' : ℕ) (s : TowerStage) (A B : List RefinedItem)
    (X Y L Bk X' Y' L' Bk' : List TowerStage) : Prop where
  /-- The stages below the block. -/
  below : towerAfter p X = m ∧ towerAfter p X' = m'
  /-- The blocks. -/
  blocks : IsStageBlock m e L Bk ∧ IsStageBlock m' e' L' Bk'
  /-- The stages above the block. -/
  above : towerAfter e Y = q ∧ towerAfter e' Y' = q
  /-- The blocks shift alike. -/
  shift : blockShift L Bk = blockShift L' Bk'
  /-- The items below the window. -/
  prefix_fits : IsRefinable (towerAfter n [s]) A p
  /-- The items above the window. -/
  suffix_fits : IsRefinable q B b

variable (h : IsWindowPair n b p q m e m' e' s A B X Y L Bk X' Y' L' Bk')
  {hD : towerAfter p (X ++ (L ++ Y)) = q} {hE : towerAfter p (X ++ (Bk ++ Y)) = q}
  {hD' : towerAfter p (X' ++ (L' ++ Y')) = q} {hE' : towerAfter p (X' ++ (Bk' ++ Y')) = q}
  {g : towerArrow k p (X ++ (L ++ Y)) hD ⟶ towerArrow k p (X' ++ (L' ++ Y')) hD'}
  {g₁ : towerArrow k p (X ++ (Bk ++ Y)) hE ⟶ towerArrow k p (X' ++ (Bk' ++ Y')) hE'}
  {S T S' T' : List TowerStage} {hS : towerAfter n S = b} {hT : towerAfter n T = b}
  {hS' : towerAfter n S' = b} {hT' : towerAfter n T' = b}
  {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}
  {θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
  {F : towerArrow k n T hT ⟶ towerArrow k n T' hT'}

include h

/-- **A map of a refined window** is a scalar times a nonzero map of the window read through the
refinements, and the scalar is not zero when the map is not. -/
theorem IsRefinement.exists_eq_smul_window
    (hfree : HasFreeHom (k := k) (towerArrow k p (X ++ (L ++ Y)) hD)
      (towerArrow k p (X' ++ (L' ++ Y')) hD'))
    (hg : g ≠ 0)
    (hθ : IsRefinement n s [] (A ++ (X.map Sum.inl ++ .inr (L, Bk) :: (Y.map Sum.inl ++ B))) θ)
    (hθ' : IsRefinement n s []
      (A ++ (X'.map Sum.inl ++ .inr (L', Bk') :: (Y'.map Sum.inl ++ B))) θ')
    (hf : IsLift (1 + (itemsCoarse A).length) g f)
    (hF : IsLift (1 + (itemsFine A).length) g₁ F) :
    ∃ c : k, θ ≫ F = c • (f ≫ θ') ∧ (g₁ ≠ 0 → c ≠ 0) := by
  obtain ⟨g', hg', -, hsq⟩ := exists_refinedWindow h.below.1 h.blocks.1 h.above.1 h.below.2
    h.blocks.2 h.above.2 h.shift (hE := hE) (hE' := hE') g
  obtain ⟨D, hspan, hzero⟩ := HasFreeHom.refinedWindow h.below.1 h.blocks.1 h.above.1 h.below.2
    h.blocks.2 h.above.2 h.shift (hE := hE) (hE' := hE') hfree
  obtain ⟨r, rfl⟩ := hspan g₁
  obtain ⟨t, rfl⟩ := hspan g'
  have ht : t ≠ 0 := fun e => hg' hg (by erw [e, zero_smul])
  choose a ha using fun d => exists_hopsPast hfree hg d
  obtain ⟨F', hF'⟩ := hF.exists_lift (t • D)
  have key := hsq (a := fun d => (a d : k)) ha h.prefix_fits h.suffix_fits hθ hθ' hf hF'
  have hu : hopScalar (fun d => (a d : k)) B ≠ 0 :=
    (isUnit_hopScalar (fun d => Units.isUnit _) B).ne_zero
  have hFF' : F = (r / t) • F' := by
    refine hF.eq ?_
    have e := hF'.smul (r / t)
    erw [smul_smul, div_mul_cancel₀ r ht] at e
    exact e
  refine ⟨r / t / hopScalar (fun d => (a d : k)) B, ?_, fun hr => ?_⟩
  · rw [key, smul_smul, div_mul_cancel₀ _ hu, hFF', Linear.comp_smul]
  · have : r ≠ 0 := fun e => hr (by erw [e, zero_smul])
    exact div_ne_zero (div_ne_zero this ht) hu

omit hE hE' g₁ T' hT' θ' F in
/-- **Moves through a refined window** are a scalar times a nonzero map of the window read through
the refinements, and a unit if every move is an isomorphism of its stages. -/
theorem IsRefinement.exists_eq_smul_moves
    (hlen : Bk.length = Bk'.length ∧ X.length = X'.length ∧ Y.length = Y'.length)
    (hfree : HasFreeHom (k := k) (towerArrow k p (X ++ (L ++ Y)) hD)
      (towerArrow k p (X' ++ (L' ++ Y')) hD'))
    (hg : g ≠ 0) (hf : IsLift (1 + (itemsCoarse A).length) g f)
    (hθ : IsRefinement n s [] (A ++ (X.map Sum.inl ++ .inr (L, Bk) :: (Y.map Sum.inl ++ B))) θ)
    {P : ℕ → List TowerStage} {hP : ∀ x, towerAfter n (P x) = b}
    {F : ∀ x, towerArrow k n (P x) (hP x) ⟶ towerArrow k n (P (x + 1)) (hP (x + 1))}
    {pos : ℕ → ℕ} {Q : ℕ → Prop} {t : ℕ} (e₀ : P 0 = T)
    {θ' : towerArrow k n S' hS' ⟶ towerArrow k n (P t) (hP t)}
    (hθ' : IsRefinement n s []
      (A ++ (X'.map Sum.inl ++ .inr (L', Bk') :: (Y'.map Sum.inl ++ B))) θ')
    (hF : ∀ x < t, 1 + (itemsFine A).length ≤ pos x ∧
      pos x + 3 ≤ 1 + (itemsFine A).length + (X.length + Bk.length + Y.length) ∧
      ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l l' : ℕ) (hl : towerAfter l [x₁, x₂, x₃] = l')
        (hl' : towerAfter l [y₁, y₂, y₃] = l')
        (G : towerArrow k l [x₁, x₂, x₃] hl ⟶ towerArrow k l [y₁, y₂, y₃] hl'),
        IsLift (pos x) G (F x) ∧ (Q x → IsIso G)) :
    ∃ c : k, θ ≫ eqToHom (towerArrow_congr e₀.symm hT (hP 0)) ≫
        seqComp (X := fun x => towerArrow k n (P x) (hP x)) F t = c • (f ≫ θ') ∧
      ((∀ x < t, Q x) → c ≠ 0) := by
  subst e₀
  obtain ⟨-, eT⟩ := hθ.shape
  obtain ⟨-, eT'⟩ := hθ'.shape
  rw [itemsFine_append, itemsFine_blockWindow, List.nil_append] at eT eT'
  set pre := loweredStage s (itemsShift (A ++ (X.map Sum.inl ++ .inr (L, Bk) ::
    (Y.map Sum.inl ++ B)))) :: itemsFine A with hpre
  have hshift : itemsShift (A ++ (X'.map Sum.inl ++ .inr (L', Bk') :: (Y'.map Sum.inl ++ B))) =
      itemsShift (A ++ (X.map Sum.inl ++ .inr (L, Bk) :: (Y.map Sum.inl ++ B))) := by
    simp [itemsShift, h.shift]
  rw [hshift] at eT'
  have hm : towerAfter n pre = p :=
    (towerAfter_stage_cons n _ _).trans h.prefix_fits.towerAfter_eq.2
  have hE : towerAfter p (X ++ (Bk ++ Y)) = q :=
    towerAfter_window h.below.1 (towerAfter_window h.blocks.1.fine h.above.1)
  have hl : 1 + (itemsFine A).length = pre.length := by simp [hpre, Nat.add_comm]
  rw [hl] at hF
  obtain ⟨W', hW', G, hlen', eW, hG, hiso⟩ := exists_passWindow (W := X ++ (Bk ++ Y))
    (post := itemsFine B) (pre := pre) (f := F) (Q := Q) (pos := pos)
    (by rw [eT, hpre]; simp) hm hE t fun x hx => by
      obtain ⟨h₁, h₂, h₃⟩ := hF x hx
      exact ⟨h₁, by simp only [List.length_append]; omega, h₃⟩
  obtain rfl : W' = X' ++ (Bk' ++ Y') := by
    refine (List.append_inj (List.append_cancel_left (eW.symm.trans
      (eT'.trans (show _ = pre ++ ((X' ++ (Bk' ++ Y')) ++ itemsFine B) by simp [hpre])))) ?_).1
    rw [hlen']
    simp [hlen]
  have hF' : IsLift (1 + (itemsFine A).length) G
      (seqComp (X := fun x => towerArrow k n (P x) (hP x)) F t) := by
    rw [hl]
    exact hG
  obtain ⟨c, e, hc⟩ := IsRefinement.exists_eq_smul_window h hfree hg hθ hθ' hf hF'
  refine ⟨c, by simpa using e, fun hQ => hc ?_⟩
  have := hiso hQ
  have hfree' := HasFreeHom.refinedWindow h.below.1 h.blocks.1 h.above.1 h.below.2
    h.blocks.2 h.above.2 h.shift (hE := hE) (hE' := hW') hfree
  exact hfree'.ne_zero_of_retraction (IsIso.hom_inv_id G)

end FoamCat

end
