/-
Circles slid over one another, for integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Families
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Factors
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Lists

/-!
# Circles slid over one another, for integrals of any type

A lower circle of index `m` carries the coproducts of the twisted cointegral `e_m`. If another lower
circle with the vector `E` has copies of its crossings, then the factors of the crossings and of
their copies multiply to the coproducts of `e_m E₂`, which is `e_m` times `α^(-m)(E₂)`. So the first
circle stays as it is, and the other one loses the copies and changes its index. The upper circles
are the lower circles in the opposite category.

## Main results

* `AdditionalLemmas.Hennings.lowerHom_slide`: the morphism of all lower circles.
* `AdditionalLemmas.Hennings.contraction_ofFn_slide_upper`: an upper circle slides over another one.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open Kuperberg.TypedIntegrals (lowerHom upperHom)
open Supplements.TypedSystem (opSystem)
open FurtherProofs.KuperbergFramed (tensorMap_id tensorMap_congr onFront behind reorder
  reorder_trans reorder_trans_assoc reorder_refl behind_reorder value join join_tensorMap comp_join
  join_assoc join_assoc_inv_assoc join_behind_assoc join_onFront_assoc join_block comulPow_append
  comulPow_tensorMap comulPow_pairs blockMul blockMul_append blockMul_mulPow reorder_blockMul
  tensorMap_blockMul flatMap_blocks tensorMap_reorder_assoc tensorMap_mulPow join_onFront_tensorMap
  reorder_swap mulPow_singleton perm_pairs reorder_blockMul_append onFront_reorder onFront_comp
  withCopies withCopies_perm perm_withCopies_iff mem_withCopies tensorMap_comp)
open scoped MonObj ComonObj HopfObj

universe w v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] {L : C} (P : TypedIntegrals H L) {X : Type w}

section Vectors

/-- The vector of the second of two lower circles slid over the first one, before the coproducts:
`e₁ E₂ ⊗ E₁ ⊗ φ E₃`. -/
@[reassoc]
theorem cointegral_slide (m k : ℤ) {φ : H ⟶ H}
    (hφ : leftSlice (dualPhasePow P (-m)) ≫ φ = rightSlice (dualPhasePow P (-m))) :
    (cointegral P m ⊗ₘ (cointegral P k ≫ Δ ≫ H ◁ Δ)) ≫
        H ◁ ((α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv ≫
        (μ ⊗ₘ (𝟙 H ⊗ₘ φ)) = (cointegral P m ⊗ₘ (cointegral P (-m + k) ≫ Δ)) := by
  have hf (f : H ⟶ 𝟙_ C) : H ◁ Δ ≫ ((α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom) ≫
      f ▷ (H ⊗ H) = H ◁ leftSlice f ≫ (λ_ (H ⊗ H)).inv := by
    have hb : (β_ H H).hom ≫ f ▷ H = H ◁ f ≫ (ρ_ H).hom ≫ (λ_ H).inv := by
      rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    simp only [Category.assoc]
    rw [← associator_naturality_left, ← comp_whiskerRight_assoc, hb, leftSlice]
    monoidal
  have hm {Z : C} (w : Z ⟶ H ⊗ (H ⊗ H)) (f : H ⟶ 𝟙_ C) :
      L ◁ w ≫ (α_ L H (H ⊗ H)).inv ≫ (L ◁ f ≫ (ρ_ L).hom ≫ cointegral P m) ▷ (H ⊗ H) =
        L ◁ (w ≫ f ▷ (H ⊗ H) ≫ (λ_ _).hom) ≫ cointegral P m ▷ (H ⊗ H) := by
    monoidal
  have h₁ : (μ ⊗ₘ (𝟙 H ⊗ₘ φ) : (H ⊗ H) ⊗ (H ⊗ H) ⟶ H ⊗ (H ⊗ H)) =
      μ ▷ (H ⊗ H) ≫ H ◁ H ◁ φ := by
    rw [id_tensorHom, tensorHom_def]
  have h₂ := hf (dualPhasePow P (-m))
  generalize (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom = σ at h₂ ⊢
  rw [tensorHom_def', Category.assoc, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, h₁,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, cointegral_mul,
    reassoc_of% hm]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, Iso.inv_hom_id, Category.comp_id, ← whisker_exchange,
    ← whiskerLeft_comp_assoc, Category.assoc, Category.assoc, ← whiskerLeft_comp, hφ,
    ← rightSlice_comp_comul, cointegral_rightSlice_assoc, add_comm, tensorHom_def']

variable [DecidableEq X]

/-- The vectors of two lower circles `c` and `d₁ ++ c' ++ d₂`, where `c'` are copies of the
crossings `c`. The factors of the crossings are multiplied with those of their copies, and the
factors of `d₂` carry an endomorphism. -/
theorem join_slide (m k : ℤ) {φ : H ⟶ H} [IsComonHom φ] (s : X → X) {c d₁ d₂ : List X}
    {f : X → (H ⟶ H)} (hφ : leftSlice (dualPhasePow P (-m)) ≫ φ = rightSlice (dualPhasePow P (-m)))
    (hc : ∀ x ∈ c ++ d₁, f x = 𝟙 H)
    (hd : ∀ x ∈ d₂, f x = φ) (hn : (c ++ (d₁ ++ (c.map s ++ d₂))).Nodup)
    (h : (c ++ (d₁ ++ (c.map s ++ d₂))).Perm ((c ++ c.map s) ++ (d₁ ++ d₂)))
    (p : (c ++ c.map s).Perm (c.flatMap fun x => [x, s x])) :
    join H (cointegral P m ≫ comulPow H c.length)
        (cointegral P k ≫ comulPow H (d₁ ++ (c.map s ++ d₂)).length) ≫ reorder H h ≫
        onFront H (reorder H p ≫ blockMul H (fun x => [x, s x]) c) (d₁ ++ d₂) ≫
        tensorMap H f (c ++ (d₁ ++ d₂)) =
      join H (cointegral P m ≫ comulPow H c.length)
        (cointegral P (-m + k) ≫ comulPow H (d₁ ++ d₂).length) := by
  have h₁ : (d₁ ++ (c.map s ++ d₂)).Perm (c.map s ++ (d₁ ++ d₂)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right d₂
  have h₂ : ((c ++ c.map s) ++ (d₁ ++ d₂)).Perm (c ++ (c.map s ++ (d₁ ++ d₂))) :=
    .of_eq (List.append_assoc _ _ _)
  have hn' := h.nodup_iff.1 hn
  have hn'' := h₂.nodup_iff.1 hn'
  have e : reorder H h = behind H c (reorder H h₁) ≫ reorder H h₂.symm := by
    rw [behind_reorder H c h₁ hn, reorder_trans H _ _ hn]
  have e₁ : cointegral P k ≫ comulPow H (d₁ ++ (c.map s ++ d₂)).length =
      (cointegral P k ≫ Δ ≫ H ◁ Δ) ≫ join H (comulPow H d₁.length)
        (join H (comulPow H (c.map s).length) (comulPow H d₂.length)) := by
    rw [comulPow_append, comulPow_append, ← id_tensorHom, Category.assoc, Category.assoc, comp_join,
      Category.id_comp]
    rfl
  have e₂ : ∀ {l : List X}, (∀ x ∈ l, f x = 𝟙 H) →
      comulPow H l.length ≫ tensorMap H f l = comulPow H l.length := fun hl => by
    rw [tensorMap_congr H hl, tensorMap_id, Category.comp_id]
  have e₃ : ∀ {Z W : C} (g : Z ⟶ W) (w : W ⟶ tensorPow H (c.map s ++ (d₁ ++ d₂)).length),
      join H (comulPow H c.length) (g ≫ w) = H ◁ g ≫ join H (comulPow H c.length) w :=
    fun g w => by rw [← id_tensorHom, comp_join, Category.id_comp]
  have e₄ : join H (μ ≫ comulPow H c.length)
      (join H (comulPow H d₁.length) (φ ≫ comulPow H d₂.length)) =
      (μ ⊗ₘ (𝟙 H ⊗ₘ φ)) ≫ join H (comulPow H c.length)
        (join H (comulPow H d₁.length) (comulPow H d₂.length)) := by
    rw [comp_join, comp_join, Category.id_comp]
  have e₅ : join H (comulPow H d₁.length) (join H (comulPow H (c.map s).length)
        (comulPow H d₂.length)) ≫ reorder H h₁ =
      ((α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom) ≫ join H (comulPow H (c.map s).length)
        (join H (comulPow H d₁.length) (comulPow H d₂.length)) := by
    simp only [Category.assoc]
    exact join_block H _ _ _ h₁ hn.of_append_right
  rw [e₁, ← comp_join, e, Category.assoc, Category.assoc, join_behind_assoc, e₅, e₃,
    Category.assoc, join_assoc_inv_assoc H _ _ _ h₂.symm hn'', join_onFront_assoc,
    comulPow_pairs H s c p hn'.of_append_left, join_tensorMap, join_tensorMap, Category.assoc,
    e₂ fun x hx => hc x (List.mem_append_left _ hx),
    e₂ fun x hx => hc x (List.mem_append_right _ hx), tensorMap_congr H hd, comulPow_tensorMap, e₄,
    cointegral_slide_assoc P m k hφ, comp_join, comulPow_append, Category.assoc]
  rfl

/-- The morphism of the lower circles, the first two taken together. -/
theorem lowerHom_two (e : ℤ → (L ⟶ H)) (m k : ℤ) (l r : List X) (cs : List (ℤ × List X))
    (g : ((l ++ r) ++ cs.flatMap Prod.snd).Perm (l ++ (r ++ cs.flatMap Prod.snd)))
    (hn : ((l ++ r) ++ cs.flatMap Prod.snd).Nodup) :
    lowerHom e (fun _ => 𝟙 H) ((m, l) :: (k, r) :: cs) =
      (α_ L L (tensorPow L cs.length)).inv ≫ join H (join H (e m ≫ comulPow H l.length)
        (e k ≫ comulPow H r.length)) (lowerHom e (fun _ => 𝟙 H) cs) ≫ reorder H g := by
  rw [lowerHom_id_cons, lowerHom_id_cons, join_assoc H _ _ _ g hn, Iso.inv_hom_id_assoc]
  rfl

/-- The morphism of the lower circles `c`, `d₁ ++ c' ++ d₂` and others, where `c'` are copies of the
crossings `c`, after the products of the factors of the crossings and of their copies. -/
theorem lowerHom_slide (m k : ℤ) {φ : H ⟶ H} [IsComonHom φ] (s : X → X) {c d₁ d₂ : List X}
    (cs : List (ℤ × List X)) {f : X → (H ⟶ H)}
    (hφ : leftSlice (dualPhasePow P (-m)) ≫ φ = rightSlice (dualPhasePow P (-m)))
    (hc : ∀ x ∈ c ++ d₁, f x = 𝟙 H) (hd : ∀ x ∈ d₂, f x = φ)
    (hr : ∀ x ∈ cs.flatMap Prod.snd, f x = 𝟙 H)
    (hn : (((m, c) :: (k, d₁ ++ (c.map s ++ d₂)) :: cs).flatMap Prod.snd).Nodup)
    (h : (((m, c) :: (k, d₁ ++ (c.map s ++ d₂)) :: cs).flatMap Prod.snd).Perm
      ((c ++ c.map s) ++ ((d₁ ++ d₂) ++ cs.flatMap Prod.snd)))
    (p : (c ++ c.map s).Perm (c.flatMap fun x => [x, s x])) :
    lowerHom (cointegral P) (fun _ => 𝟙 H) ((m, c) :: (k, d₁ ++ (c.map s ++ d₂)) :: cs) ≫
        reorder H h ≫ onFront H (reorder H p ≫ blockMul H (fun x => [x, s x]) c)
          ((d₁ ++ d₂) ++ cs.flatMap Prod.snd) ≫
        tensorMap H f (c ++ ((d₁ ++ d₂) ++ cs.flatMap Prod.snd)) =
      lowerHom (cointegral P) (fun _ => 𝟙 H) ((m, c) :: (-m + k, d₁ ++ d₂) :: cs) := by
  have g : ((c ++ (d₁ ++ (c.map s ++ d₂))) ++ cs.flatMap Prod.snd).Perm
      (c ++ ((d₁ ++ (c.map s ++ d₂)) ++ cs.flatMap Prod.snd)) := .of_eq (List.append_assoc _ _ _)
  have g' : ((c ++ (d₁ ++ d₂)) ++ cs.flatMap Prod.snd).Perm
      (c ++ ((d₁ ++ d₂) ++ cs.flatMap Prod.snd)) := .of_eq (List.append_assoc _ _ _)
  have hn₁ := g.nodup_iff.2 hn
  have h₁ : (c ++ (d₁ ++ (c.map s ++ d₂))).Perm ((c ++ c.map s) ++ (d₁ ++ d₂)) := by
    rw [List.append_assoc c, ← List.append_assoc d₁, ← List.append_assoc (c.map s)]
    exact (List.perm_append_comm.append_right d₂).append_left c
  have hn₂ : ((c ++ (d₁ ++ d₂)) ++ cs.flatMap Prod.snd).Nodup :=
    hn₁.sublist (((List.Sublist.refl c).append ((List.Sublist.refl d₁).append
      (List.sublist_append_right _ _))).append (.refl _))
  have key : ((α_ L L (tensorPow L cs.length)).inv ≫ join H (join H
        (cointegral P m ≫ comulPow H c.length)
        (cointegral P k ≫ comulPow H (d₁ ++ (c.map s ++ d₂)).length))
        (lowerHom (cointegral P) (fun _ => 𝟙 H) cs) ≫ reorder H g) ≫
        reorder H h ≫ onFront H (reorder H p ≫ blockMul H (fun x => [x, s x]) c)
          ((d₁ ++ d₂) ++ cs.flatMap Prod.snd) ≫
        tensorMap H f (c ++ ((d₁ ++ d₂) ++ cs.flatMap Prod.snd)) =
      (α_ L L (tensorPow L cs.length)).inv ≫ join H (join H
        (cointegral P m ≫ comulPow H c.length)
        (cointegral P (-m + k) ≫ comulPow H (d₁ ++ d₂).length))
        (lowerHom (cointegral P) (fun _ => 𝟙 H) cs) ≫ reorder H g' := by
    simp only [Category.assoc]
    rw [reorder_trans_assoc H g h hn₁, join_onFront_tensorMap _ _ _ f h₁ _ g' hn₁ hn₂,
      tensorMap_congr H hr, tensorMap_id, Category.comp_id,
      join_slide P m k s hφ hc hd hn₁.of_append_left h₁ p]
  rw [lowerHom_two _ m k c _ cs g hn₁, lowerHom_two _ m (-m + k) c _ cs g' hn₂]
  exact key

end Vectors

section Blocks

variable [DecidableEq X] (i : ℤ → (H ⟶ L)) {B : X → List X}

/-- The morphism of the upper circles in which every crossing is replaced by a block of
crossings. -/
theorem upperHom_blocks (U : List (ℤ × List X))
    (k : ((U.map fun a => (a.1, a.2.flatMap B)).flatMap Prod.snd).Perm
      ((U.flatMap Prod.snd).flatMap B))
    (hk : ((U.map fun a => (a.1, a.2.flatMap B)).flatMap Prod.snd).Nodup) :
    upperHom i (U.map fun a => (a.1, a.2.flatMap B)) ≫
        eqToHom (congrArg (tensorPow L) (List.length_map _)) =
      reorder H k ≫ blockMul H B (U.flatMap Prod.snd) ≫ upperHom i U := by
  induction U with
  | nil =>
    rw [reorder_refl H _ hk]
    change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)
    simp
  | cons a U ih =>
    obtain ⟨m, l⟩ := a
    have hk' : (l.flatMap B ++ (U.map fun a => (a.1, a.2.flatMap B)).flatMap Prod.snd).Nodup := hk
    have ha : l.flatMap B ++ (U.flatMap Prod.snd).flatMap B = (l ++ U.flatMap Prod.snd).flatMap B :=
      List.flatMap_append.symm
    have k' : ((U.map fun a => (a.1, a.2.flatMap B)).flatMap Prod.snd).Perm
        ((U.flatMap Prod.snd).flatMap B) :=
      (List.perm_append_left_iff (l.flatMap B)).1 (List.Perm.trans k (.of_eq ha.symm))
    have hk'' : (l.flatMap B ++ (U.flatMap Prod.snd).flatMap B).Nodup :=
      (k'.append_left _).nodup_iff.1 hk'
    have e : reorder H k = behind H (l.flatMap B) (reorder H k') ≫ reorder H (.of_eq ha) := by
      rw [behind_reorder H _ k' hk', reorder_trans H _ _ hk']
    have e' := blockMul_append H l (U.flatMap Prod.snd) (.of_eq ha) hk''
    have key {Y : C} {m n : ℕ} (b : Y ⟶ tensorPow L m) {Z : C} (c : Z ⟶ L) (k : m = n) :
        (c ⊗ₘ b) ≫ eqToHom (congrArg (fun n => L ⊗ tensorPow L n) k) =
          (c ⊗ₘ (b ≫ eqToHom (congrArg (tensorPow L) k))) := by
      subst k
      simp
    rw [e, Category.assoc]
    change ((tensorPowAppend H (l.flatMap B) _).inv ≫
        ((mulPow H (l.flatMap B).length ≫ i m) ⊗ₘ upperHom i _)) ≫
          eqToHom (congrArg (fun n => L ⊗ tensorPow L n) (List.length_map _)) =
      _ ≫ reorder H (.of_eq ha) ≫ blockMul H B (l ++ U.flatMap Prod.snd) ≫
        (tensorPowAppend H l _).inv ≫ ((mulPow H l.length ≫ i m) ⊗ₘ upperHom i U)
    rw [reassoc_of% e', Category.assoc, key _ _ (List.length_map _), ih k' hk'.of_append_right,
      ← blockMul_mulPow, behind]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- **Blocks on the upper circles.** The value of a network whose upper circles list a block of
crossings `B' x` for every crossing `x` is the value with the crossings `x`, after the products of
the blocks. -/
theorem value_blocks {B' : X → List X} {f g : X → (H ⟶ H)} {K' K : List X} {Z : C}
    (A : Z ⟶ tensorPow H K'.length) (U : List (ℤ × List X))
    (h' : K'.Perm ((U.map fun a => (a.1, a.2.flatMap B')).flatMap Prod.snd))
    (h : K.Perm (U.flatMap Prod.snd)) (p : K'.Perm (K.flatMap B)) (hK' : K'.Nodup) (hK : K.Nodup)
    (hB : ∀ x ∈ K, ∃ k : (B x).Perm (B' x), reorder H k ≫ tensorMap H f (B' x) ≫
      mulPow H (B' x).length = mulPow H (B x).length ≫ g x) :
    value H f A (upperHom i (U.map fun a => (a.1, a.2.flatMap B'))) h' ≫
        eqToHom (congrArg (tensorPow L) (List.length_map _)) =
      value H g (A ≫ reorder H p ≫ blockMul H B K) (upperHom i U) h := by
  have k : ((U.map fun a => (a.1, a.2.flatMap B')).flatMap Prod.snd).Perm
      ((U.flatMap Prod.snd).flatMap B') := .of_eq (flatMap_blocks B' U)
  have r : (K.flatMap B').Perm ((U.flatMap Prod.snd).flatMap B') := h.flatMap_right B'
  have q : (K.flatMap B).Perm (K.flatMap B') := p.symm.trans (h'.trans (k.trans r.symm))
  have hB₁ := p.nodup_iff.1 hK'
  have hB₂ := q.nodup_iff.1 hB₁
  have e : reorder H h' ≫ reorder H k = reorder H p ≫ reorder H q ≫ reorder H r := by
    rw [reorder_trans H q r hB₁, reorder_trans H h' k hK', reorder_trans H p _ hK']
  rw [value, value, Category.assoc, Category.assoc, Category.assoc,
    upperHom_blocks i U k (h'.nodup_iff.1 hK'), reassoc_of% e,
    ← Category.assoc (reorder H r), reorder_blockMul H h r hK hB₂,
    tensorMap_reorder_assoc H f p hK', tensorMap_reorder_assoc H f q hB₁]
  have e' := tensorMap_blockMul H q hB₁ hB
  simp only [Category.assoc]
  rw [reassoc_of% e']

end Blocks

section Copies

variable [DecidableEq X]

/-- A crossing and its copy on an upper circle: the product of the two factors comes before the
powers of the antipode and of the tilt. -/
theorem crossing_pair (n t : ℤ) (x y : X) (hxy : x ≠ y) {f : X → (H ⟶ H)}
    (hx : f x = crossing P n t) (hy : f y = crossing P n t) :
    ∃ k : [x, y].Perm (if Even n then [x, y] else [y, x]),
      reorder H k ≫ tensorMap H f (if Even n then [x, y] else [y, x]) ≫
        mulPow H (if Even n then [x, y] else [y, x]).length = mulPow H [x, y].length ≫ f x := by
  have hn : [x, y].Nodup := by simpa using hxy
  by_cases h : Even n
  · have := isBimonHom_crossing P h t
    have e : ∀ a ∈ [x, y], f a = crossing P n t := by simp [hx, hy]
    rw [if_pos h]
    exact ⟨.refl _, by
      rw [reorder_refl H _ hn, Category.id_comp, tensorMap_congr H e, tensorMap_mulPow, hx]⟩
  · obtain ⟨-, e₁, -, -⟩ := crossing_odd P (Int.not_even_iff_odd.1 h) t
    have e : ∀ a ∈ [y, x], f a = crossing P n t := by simp [hx, hy]
    have e₂ : mulPow H 2 = H ◁ (ρ_ H).hom ≫ μ := by
      change H ◁ (H ◁ η ≫ μ) ≫ μ = _
      rw [MonObj.mul_one]
    rw [if_neg h]
    refine ⟨.swap y x [], ?_⟩
    rw [reorder_swap H y x [] hn, tensorMap_congr H e, hx]
    generalize (crossing P n t : H ⟶ H) = F at e₁
    have e₃ : (F ⊗ₘ (F ⊗ₘ 𝟙 (𝟙_ C))) ≫ H ◁ (ρ_ H).hom = H ◁ (ρ_ H).hom ≫ (F ⊗ₘ F) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_id,
        rightUnitor_naturality, Category.comp_id, Category.id_comp]
    have e₄ : (α_ H H (𝟙_ C)).inv ≫ (β_ H H).hom ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom ≫
        H ◁ (ρ_ H).hom = H ◁ (ρ_ H).hom ≫ (β_ H H).hom := by monoidal
    have e₅ : ((α_ H H (𝟙_ C)).inv ≫ (β_ H H).hom ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom) ≫
        (F ⊗ₘ (F ⊗ₘ 𝟙 (𝟙_ C))) ≫ H ◁ (ρ_ H).hom ≫ μ = (H ◁ (ρ_ H).hom ≫ μ) ≫ F := by
      simp only [Category.assoc]
      rw [reassoc_of% e₃, reassoc_of% e₄, e₁, BraidedCategory.braiding_naturality_assoc]
    change _ ≫ _ ≫ mulPow H 2 = mulPow H 2 ≫ F
    rw [e₂]
    exact e₅

/-- The value of a network whose upper circles list copies of the crossings `c` is the value without
the copies, after the products of the factors of the crossings and of their copies. -/
theorem value_copies (i : ℤ → (H ⟶ L)) {c r l : List X} {s : X → X} {n t : X → ℤ}
    {f : X → (H ⟶ H)} {Z : C} (A : Z ⟶ tensorPow H l.length) (U : List (ℤ × List X))
    (h' : l.Perm ((U.map fun a => (a.1, withCopies c s n a.2)).flatMap Prod.snd))
    (h : (c ++ r).Perm (U.flatMap Prod.snd)) (q : l.Perm ((c ++ c.map s) ++ r)) (hl : l.Nodup)
    (hf : ∀ x ∈ c, f x = crossing P (n x) (t x) ∧ f (s x) = crossing P (n x) (t x)) :
    value H f A (upperHom i (U.map fun a => (a.1, withCopies c s n a.2))) h' ≫
        eqToHom (congrArg (tensorPow L) (List.length_map _)) =
      value H f (A ≫ reorder H q ≫
        onFront H (reorder H (perm_pairs s c) ≫ blockMul H (fun x => [x, s x]) c) r)
        (upperHom i U) h := by
  have hq := q.nodup_iff.1 hl
  have hc : ∀ x ∈ r, x ∉ c := fun x hx hx' =>
    List.disjoint_of_nodup_append hq (List.mem_append_left _ hx') hx
  have hs : ∀ x ∈ c, x ≠ s x := fun x hx hx' =>
    List.disjoint_of_nodup_append hq.of_append_left hx (hx' ▸ List.mem_map_of_mem hx)
  obtain ⟨B, hB⟩ : ∃ B : X → List X, B = fun x => if x ∈ c then [x, s x] else [x] := ⟨_, rfl⟩
  have h₁ : ∀ x ∈ c, [x, s x] = B x := fun x hx => by rw [hB]; exact (if_pos hx).symm
  have h₂ : ∀ x ∈ r, B x = [x] := fun x hx => by rw [hB]; exact if_neg (hc x hx)
  have k : ((c.flatMap fun x => [x, s x]) ++ r).Perm ((c ++ r).flatMap B) := .of_eq <| by
    rw [List.flatMap_append, List.flatMap_congr h₁, List.flatMap_congr h₂, List.flatMap_singleton']
  have h₃ : ∀ x ∈ c ++ r, ∃ k : (B x).Perm
      (if x ∈ c then (if Even (n x) then [x, s x] else [s x, x]) else [x]),
      reorder H k ≫ tensorMap H f
        (if x ∈ c then (if Even (n x) then [x, s x] else [s x, x]) else [x]) ≫
        mulPow H (if x ∈ c then (if Even (n x) then [x, s x] else [s x, x]) else [x]).length =
      mulPow H (B x).length ≫ f x := fun x hx => by
    by_cases hx' : x ∈ c
    · rw [if_pos hx', ← h₁ x hx']
      exact crossing_pair P (n x) (t x) x (s x) (hs x hx') (hf x hx').1 (hf x hx').2
    · rw [if_neg hx', h₂ x ((List.mem_append.1 hx).resolve_left hx')]
      refine ⟨.refl _, ?_⟩
      rw [reorder_refl H _ (List.nodup_singleton x), Category.id_comp, mulPow_singleton]
      change (f x ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ H).hom = (ρ_ H).hom ≫ f x
      rw [tensorHom_id, rightUnitor_naturality]
  have hU : (c ++ r).Nodup :=
    hq.sublist ((List.sublist_append_left c _).append (.refl r))
  have p := (perm_pairs s c).append_right r
  refine (value_blocks i A U h' h (q.trans (p.trans k)) hl hU h₃).trans ?_
  rw [← reorder_trans H q (p.trans k) hl, ← reorder_trans H p k hq, Category.assoc, Category.assoc,
    reorder_blockMul_append H h₁ h₂ k (p.nodup_iff.1 hq), ← onFront_reorder H (perm_pairs s c) r hq,
    onFront_comp]

end Copies

section Contraction

variable [Preadditive C] [DecidableEq X]

/-- **A lower circle slid over another one.** The lower circle `(j, d₁ ++ d₂)` slides over `(m, c)`;
the copies of the crossings of `c` stand between `d₁` and `d₂`. -/
theorem contraction_slide_lower (L' U : List (ℤ × List X)) (m j : ℤ) (c d₁ d₂ : List X)
    (s : X → X) (n t : X → ℤ)
    (hL : (((m, c) :: (j + m, d₁ ++ c.map s ++ d₂) :: L').flatMap Prod.snd).Nodup)
    (hs : ∀ x ∈ c, n (s x) = n x ∧ t (s x) = t x) :
    contraction P ((m, c) :: (j + m, d₁ ++ c.map s ++ d₂) :: L')
        (U.map fun a => (a.1, withCopies c s n a.2))
        (fun y => if y ∈ d₂ then n y + 2 * m else n y) (fun y => if y ∈ d₂ then t y + m else t y) =
      contraction P ((m, c) :: (j, d₁ ++ d₂) :: L') U n t := by
  rw [List.append_assoc] at hL ⊢
  have hq : (((m, c) :: (j + m, d₁ ++ (c.map s ++ d₂)) :: L').flatMap Prod.snd).Perm
      (c ++ (c.map s ++ ((d₁ ++ d₂) ++ L'.flatMap Prod.snd))) := by
    have h₁ : (d₁ ++ (c.map s ++ d₂)).Perm (c.map s ++ (d₁ ++ d₂)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right d₂
    rw [← List.append_assoc (c.map s)]
    exact (h₁.append_right _).append_left c
  have hr := hq.nodup_iff.1 hL
  have hU : (U.map fun a => (a.1, withCopies c s n a.2)).flatMap Prod.snd =
      withCopies c s n (U.flatMap Prod.snd) := flatMap_blocks _ U
  have hiff : (((m, c) :: (j + m, d₁ ++ (c.map s ++ d₂)) :: L').flatMap Prod.snd).Perm
      ((U.map fun a => (a.1, withCopies c s n a.2)).flatMap Prod.snd) ↔
      (((m, c) :: (j, d₁ ++ d₂) :: L').flatMap Prod.snd).Perm (U.flatMap Prod.snd) := by
    rw [hU, hq.congr_left, perm_withCopies_iff n hr]
    rfl
  refine (contraction_eq_of_network P (s := 𝟙 _) hiff fun h' h => ?_).trans (Category.id_comp _)
  have hd : ∀ x ∈ d₂, x ∉ c ∧ x ∉ c.map s ∧ x ∉ d₁ ∧ x ∉ L'.flatMap Prod.snd := fun x hx => by
    have hr₂ := hr.of_append_right
    have hr₃ := hr₂.of_append_right
    have hx₃ : x ∈ d₁ ++ d₂ := List.mem_append_right _ hx
    have hx₂ : x ∈ (d₁ ++ d₂) ++ L'.flatMap Prod.snd := List.mem_append_left _ hx₃
    exact ⟨fun h => List.disjoint_of_nodup_append hr h (List.mem_append_right _ hx₂),
      fun h => List.disjoint_of_nodup_append hr₂ h hx₂,
      fun h => List.disjoint_of_nodup_append hr₃.of_append_left h hx,
      List.disjoint_of_nodup_append hr₃ hx₃⟩
  have q : (((m, c) :: (j + m, d₁ ++ (c.map s ++ d₂)) :: L').flatMap Prod.snd).Perm
      ((c ++ c.map s) ++ ((d₁ ++ d₂) ++ L'.flatMap Prod.snd)) :=
    hq.trans (.of_eq (List.append_assoc _ _ _).symm)
  have := isBimonHom_crossing P (even_two_mul m) m
  have hφ : leftSlice (dualPhasePow P (-m)) ≫ (crossing P (2 * m) m : H ⟶ H) =
      rightSlice (dualPhasePow P (-m)) := by
    rw [← rightSlice_leftSlice_dualPhasePow, ← Category.assoc, ← rightSlice_comp_leftSlice,
      Category.assoc, leftSlice_dualPhasePow_neg, Category.comp_id]
  have hj : -m + (j + m) = j := by omega
  have hf : (fun x => crossing P (if x ∈ d₂ then n x + 2 * m else n x)
      (if x ∈ d₂ then t x + m else t x) : X → (H ⟶ H)) = fun x =>
      (if x ∈ d₂ then (crossing P (2 * m) m : H ⟶ H) else 𝟙 H) ≫ crossing P (n x) (t x) := by
    funext x
    by_cases hx : x ∈ d₂
    · rw [if_pos hx, if_pos hx, if_pos hx, crossing_comp_crossing, add_comm (n x), add_comm (t x)]
    · rw [if_neg hx, if_neg hx, if_neg hx, Category.id_comp]
  have e := lowerHom_slide P m (j + m) s (c := c) (d₁ := d₁) (d₂ := d₂) L'
    (f := fun y => if y ∈ d₂ then crossing P (2 * m) m else 𝟙 H) hφ
    (fun x hx => if_neg fun h => by
      rcases List.mem_append.1 hx with hx | hx
      exacts [(hd x h).1 hx, (hd x h).2.2.1 hx]) (fun x hx => if_pos hx)
    (fun x hx => if_neg fun h => (hd x h).2.2.2 hx) hL q (perm_pairs s c)
  rw [hj] at e
  have key : network (cointegral P) (integral P)
        (fun x => crossing P (if x ∈ d₂ then n x + 2 * m else n x)
          (if x ∈ d₂ then t x + m else t x)) h' ≫
        eqToHom (congrArg (tensorPow L) (List.length_map _)) =
      network (cointegral P) (integral P) (fun x => crossing P (n x) (t x)) h := by
    refine (value_copies P (r := (d₁ ++ d₂) ++ L'.flatMap Prod.snd) (t := t) (integral P) _ U h' h q
      hL fun x hx => ?_).trans ?_
    · have h₁ : x ∉ d₂ := fun h => (hd x h).1 hx
      have h₂ : s x ∉ d₂ := fun h => (hd _ h).2.1 (List.mem_map_of_mem hx)
      simp only [if_neg h₁, if_neg h₂, (hs x hx).1, (hs x hx).2, and_self]
    · rw [network, value, value, hf, ← tensorMap_comp, ← e]
      simp only [Category.assoc]
      rfl
  rw [Category.id_comp, ← key]
  exact (powScalar_comp_eqToHom (List.length_map _) _).symm

attribute [local instance] opHopfObj

/-- **An upper circle slid over another one.** The upper circle `(j, d₁ ++ d₂)` slides over
`(m, c)`; the copies of the crossings of `c` stand between `d₁` and `d₂`. -/
theorem contraction_slide_upper (L' U : List (ℤ × List X)) (m j : ℤ) (c d₁ d₂ : List X)
    (s : X → X) (n t : X → ℤ)
    (hL : ((L'.map fun a => (a.1, withCopies c s n a.2)).flatMap Prod.snd).Nodup)
    (hs : ∀ x ∈ c, n (s x) = n x ∧ t (s x) = t x) :
    contraction P (L'.map fun a => (a.1, withCopies c s n a.2))
        ((m, c) :: (j + m, d₁ ++ c.map s ++ d₂) :: U)
        (fun y => if y ∈ d₂ then n y + 2 * m else n y) (fun y => if y ∈ d₂ then t y - m else t y) =
      contraction P L' ((m, c) :: (j, d₁ ++ d₂) :: U) n t := by
  have hL' : (L'.map fun a => (a.1, withCopies c s n a.2)).flatMap Prod.snd =
      withCopies c s n (L'.flatMap Prod.snd) := flatMap_blocks _ L'
  have hp := withCopies_perm c s n (L'.flatMap Prod.snd)
  have hn := hp.nodup_iff.1 (hL' ▸ hL)
  by_cases hU : (((m, c) :: (j + m, d₁ ++ c.map s ++ d₂) :: U).flatMap Prod.snd).Nodup
  · refine opEnd_inj.1 (Eq.trans ?_ ((contraction_slide_lower (opSystem P) U L' m j c d₁ d₂ s n
      (fun x => -t x) hU fun x hx => ⟨(hs x hx).1, congrArg Neg.neg (hs x hx).2⟩).trans
      (contraction_op P _ _ n t hn.of_append_left)))
    refine (contraction_op P _ _ _ _ hL).symm.trans ?_
    congr 1
    funext x
    split_ifs
    · ring
    · rfl
  · have hU' : ¬ (L'.flatMap Prod.snd).Perm
        (((m, c) :: (j, d₁ ++ d₂) :: U).flatMap Prod.snd) := fun h => hU <| by
      have hc : ((L'.flatMap Prod.snd).filter (· ∈ c)).Perm c :=
        (List.perm_ext_iff_of_nodup (hn.of_append_left.filter _)
          (h.nodup_iff.1 hn.of_append_left).of_append_left).2 fun x => by
            simpa using fun hx => h.symm.subset (List.mem_append_left _ hx)
      have h₁ : ((d₁ ++ d₂) ++ c.map s).Perm (d₁ ++ c.map s ++ d₂) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.perm_append_comm.append_left d₁
      have h₂ : (((d₁ ++ d₂) ++ U.flatMap Prod.snd) ++ c.map s).Perm
          ((d₁ ++ c.map s ++ d₂) ++ U.flatMap Prod.snd) := by
        refine List.Perm.trans ?_ (h₁.append_right _)
        rw [List.append_assoc, List.append_assoc (d₁ ++ d₂)]
        exact List.perm_append_comm.append_left _
      have h₃ : ((c ++ ((d₁ ++ d₂) ++ U.flatMap Prod.snd)) ++ c.map s).Perm
          (c ++ ((d₁ ++ c.map s ++ d₂) ++ U.flatMap Prod.snd)) := by
        rw [List.append_assoc c]
        exact h₂.append_left c
      exact ((h.append (hc.map s)).trans h₃).nodup_iff.1 hn
    rw [contraction_eq_zero P hU', contraction_eq_zero P fun h => hU (h.nodup_iff.1 hL)]

/-- The labels matter at the crossings only. -/
theorem contraction_congr {lower upper : List (ℤ × List X)} {n t n' t' : X → ℤ}
    (h : ∀ x ∈ lower.flatMap Prod.snd, n x = n' x ∧ t x = t' x) :
    contraction P lower upper n t = contraction P lower upper n' t' := by
  by_cases hp : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)
  · rw [contraction_eq P hp, contraction_eq P hp, network_congr _ _ hp fun x hx => by
      rw [(h x hx).1, (h x hx).2]]
  · rw [contraction_eq_zero P hp, contraction_eq_zero P hp]

omit [DecidableEq X] in
/-- Two of the circles of a family can be led to the front, whatever the second one is. -/
theorem exists_perm_ofFn {g : ℕ} {m j : Fin g} (h : m ≠ j) : ∃ ρ : Equiv.Perm (Fin g),
    ∀ {f f' : Fin g → ℤ × List X}, (∀ i, i ≠ j → f' i = f i) → ∃ r : List (ℤ × List X),
      List.ofFn (f ∘ ρ) = f m :: f j :: r ∧ List.ofFn (f' ∘ ρ) = f m :: f' j :: r := by
  obtain _ | _ | g := g
  · exact m.elim0
  · exact absurd (Subsingleton.elim (α := Fin 1) m j) h
  have hk : Equiv.swap 0 m j ≠ 0 := fun e =>
    h ((Equiv.swap_apply_left 0 m).symm.trans (Equiv.swap_apply_eq_iff.1 e).symm)
  have h₀ : (Equiv.swap 0 m * Equiv.swap 1 (Equiv.swap 0 m j)) 0 = m := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hk.symm,
      Equiv.swap_apply_left]
  have h₁ : (Equiv.swap 0 m * Equiv.swap 1 (Equiv.swap 0 m j)) 1 = j := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  generalize Equiv.swap 0 m * Equiv.swap 1 (Equiv.swap 0 m j) = ρ at h₀ h₁
  refine ⟨ρ, fun {f f'} hf => ⟨List.ofFn fun i => f (ρ i.succ.succ), ?_, ?_⟩⟩
  · rw [List.ofFn_succ, List.ofFn_succ]
    simp only [Function.comp_apply, Fin.succ_zero_eq_one, h₀, h₁]
  · have hr (i : Fin g) : ρ i.succ.succ ≠ j := fun e => by
      have h := ρ.injective (e.trans h₁.symm)
      exact Fin.succ_ne_zero i (Fin.succ_injective _ h)
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [Function.comp_apply, Fin.succ_zero_eq_one, h₀, h₁, hf m h, hf _ (hr _)]

/-- Two families of circles may be compared in any order of the circles. -/
theorem contraction_ofFn_congr {g : ℕ} {lower lower' : List (ℤ × List X)}
    {f f' : Fin g → ℤ × List X} (ρ : Equiv.Perm (Fin g)) {n t n' t' : X → ℤ}
    (hL : (lower.flatMap Prod.snd).Nodup) (hL' : (lower'.flatMap Prod.snd).Nodup)
    (h : contraction P lower' (List.ofFn (f' ∘ ρ)) n' t' =
      contraction P lower (List.ofFn (f ∘ ρ)) n t) :
    contraction P lower' (List.ofFn f') n' t' = contraction P lower (List.ofFn f) n t := by
  rw [contraction_ofFn_comp_perm P hL, contraction_ofFn_comp_perm P hL'] at h
  exact signScalar_left_cancel P h

/-- **The labels of one upper circle** are changed by constants. -/
theorem contraction_shift_mem {lower upper : List (ℤ × List X)}
    (hL : (lower.flatMap Prod.snd).Nodup) {e : ℤ × List X} (he : e ∈ upper) (n t : X → ℤ)
    (a b : ℤ) :
    contraction P lower upper (fun y => if y ∈ e.2 then n y + 2 * a else n y)
        (fun y => if y ∈ e.2 then t y + b else t y) =
      qPow P a ≫ contraction P lower upper n t := by
  obtain _ | ⟨c, cs⟩ := upper
  · exact absurd he List.not_mem_nil
  obtain ⟨p, rfl⟩ := List.mem_iff_get.1 he
  have h (n t : X → ℤ) := contraction_ofFn_update_upper P hL (c :: cs).get p ((c :: cs).get p) n t
  simp only [Function.update_eq_self, List.ofFn_get] at h
  rw [h, h, contraction_shift_upper P lower _ _ _ n t hL, ← Category.assoc, ← Category.assoc,
    unit_comm (qPow P a)]

/-- **An upper circle slid over another one**, with labels of the copies which differ from those of
the crossings by constants. -/
theorem contraction_slide_upper_shift (L' U : List (ℤ × List X)) (m j : ℤ) (c d₁ d₂ : List X)
    (s : X → X) (n t n' t' : X → ℤ) (a b : ℤ)
    (hL : ((L'.map fun e => (e.1, withCopies c s n e.2)).flatMap Prod.snd).Nodup)
    (hs : ∀ x ∈ c, n' (s x) = n x + 2 * a ∧ t' (s x) = t x + b)
    (hd : ∀ x ∈ d₂, n' x = n x + 2 * m ∧ t' x = t x - m)
    (hx : ∀ x ∈ L'.flatMap Prod.snd, x ∉ d₂ → n' x = n x ∧ t' x = t x) :
    contraction P (L'.map fun e => (e.1, withCopies c s n e.2))
        ((m, c) :: (j + m, d₁ ++ c.map s ++ d₂) :: U) n' t' =
      contraction P L' ((m, c) :: (j, d₁ ++ d₂) :: U) n t := by
  have hL' : (L'.map fun e => (e.1, withCopies c s n e.2)).flatMap Prod.snd =
      withCopies c s n (L'.flatMap Prod.snd) := flatMap_blocks _ L'
  have hp := withCopies_perm c s n (L'.flatMap Prod.snd)
  have hn := hp.nodup_iff.1 (hL' ▸ hL)
  have hq : (((m, c) :: (j + m, d₁ ++ c.map s ++ d₂) :: U).flatMap Prod.snd).Perm
      (c ++ (c.map s ++ ((d₁ ++ d₂) ++ U.flatMap Prod.snd))) := by
    have h₁ : (d₁ ++ c.map s ++ d₂).Perm (c.map s ++ (d₁ ++ d₂)) := by
      rw [← List.append_assoc]
      exact List.perm_append_comm.append_right d₂
    rw [← List.append_assoc (c.map s)]
    exact (h₁.append_right _).append_left c
  by_cases h : (L'.flatMap Prod.snd).Perm (((m, c) :: (j, d₁ ++ d₂) :: U).flatMap Prod.snd)
  swap
  · rw [contraction_eq_zero P h, contraction_eq_zero P fun h' => h ?_]
    have h₁ := hq.nodup_iff.1 (h'.nodup_iff.1 hL)
    exact ((perm_withCopies_iff n h₁).1 (hq.symm.trans (h'.symm.trans (.of_eq hL')))).symm
  have hV := hn.of_append_left
  have hr := h.nodup_iff.1 hV
  have hcV (x : X) (hx : x ∈ c) : x ∈ L'.flatMap Prod.snd :=
    h.symm.subset (List.mem_append_left _ hx)
  have hdV (x : X) (hx : x ∈ d₁ ++ d₂) : x ∈ L'.flatMap Prod.snd :=
    h.symm.subset (List.mem_append_right _ (List.mem_append_left _ hx))
  have hsV (x : X) (hx : x ∈ c) : s x ∉ L'.flatMap Prod.snd := fun h' =>
    List.disjoint_of_nodup_append hn h'
      (List.mem_map_of_mem (List.mem_filter.2 ⟨hcV x hx, by simpa using hx⟩))
  have hsV' (x : X) (hx : x ∈ L'.flatMap Prod.snd) : x ∉ c.map s := fun h' => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h'
    exact hsV y hy hx
  have hcd (x : X) (hx : x ∈ c) : x ∉ d₁ ++ d₂ := fun h' =>
    List.disjoint_of_nodup_append hr hx (List.mem_append_left _ h')
  -- the labels without the constants
  let n₀ : X → ℤ := fun y => if y ∈ c.map s then n' y - 2 * a else
    if y ∈ d₁ ++ d₂ then n y + 2 * -a else n y
  let t₀ : X → ℤ := fun y => if y ∈ c.map s then t' y - b else
    if y ∈ d₁ ++ d₂ then t y + -b else t y
  have h₁ : contraction P L' ((m, c) :: (j, d₁ ++ d₂) :: U) n₀ t₀ =
      qPow P (-a) ≫ contraction P L' ((m, c) :: (j, d₁ ++ d₂) :: U) n t := by
    rw [← contraction_shift_mem P hV (List.mem_cons_of_mem _ List.mem_cons_self) n t (-a) (-b)]
    exact contraction_congr P fun x hx => ⟨if_neg (hsV' x hx), if_neg (hsV' x hx)⟩
  have hc₀ (x : X) (hx : x ∈ c) : n₀ x = n x ∧ t₀ x = t x :=
    ⟨(if_neg (hsV' x (hcV x hx))).trans (if_neg (hcd x hx)),
      (if_neg (hsV' x (hcV x hx))).trans (if_neg (hcd x hx))⟩
  have hs₀ (x : X) (hx : x ∈ c) : n₀ (s x) = n x ∧ t₀ (s x) = t x := by
    have h₂ := List.mem_map_of_mem (f := s) hx
    exact ⟨(if_pos h₂).trans (by rw [(hs x hx).1]; ring),
      (if_pos h₂).trans (by rw [(hs x hx).2]; ring)⟩
  have hw (l : List X) : withCopies c s n₀ l = withCopies c s n l :=
    List.flatMap_congr fun x _ => by
      by_cases hx : x ∈ c
      · rw [if_pos hx, if_pos hx, (hc₀ x hx).1]
      · rw [if_neg hx, if_neg hx]
  have h₂ := contraction_slide_upper P L' U m j c d₁ d₂ s n₀ t₀ (by simpa only [hw] using hL)
    fun x hx => ⟨(hs₀ x hx).1.trans (hc₀ x hx).1.symm, (hs₀ x hx).2.trans (hc₀ x hx).2.symm⟩
  simp only [hw] at h₂
  have h₃ : contraction P (L'.map fun e => (e.1, withCopies c s n e.2))
      ((m, c) :: (j + m, d₁ ++ c.map s ++ d₂) :: U) n' t' =
      qPow P a ≫ contraction P L' ((m, c) :: (j, d₁ ++ d₂) :: U) n₀ t₀ := by
    rw [← h₂, ← contraction_shift_mem P hL (List.mem_cons_of_mem _ List.mem_cons_self) _ _ a b]
    refine contraction_congr P fun x hxL => ?_
    rw [hL', mem_withCopies] at hxL
    rcases hxL with hxV | ⟨y, -, hy, rfl⟩
    · have h₄ := hsV' x hxV
      by_cases h₅ : x ∈ d₂
      · have h₆ : x ∈ d₁ ++ d₂ := List.mem_append_right _ h₅
        have h₇ : x ∈ d₁ ++ c.map s ++ d₂ := List.mem_append_right _ h₅
        simp only [n₀, t₀, if_pos h₅, if_pos h₆, if_pos h₇, if_neg h₄, (hd x h₅).1, (hd x h₅).2]
        constructor <;> ring
      · have h₆ := hx x hxV h₅
        by_cases h₇ : x ∈ d₁
        · have h₈ : x ∈ d₁ ++ d₂ := List.mem_append_left _ h₇
          have h₉ : x ∈ d₁ ++ c.map s ++ d₂ := List.mem_append_left _ (List.mem_append_left _ h₇)
          simp only [n₀, t₀, if_neg h₅, if_pos h₈, if_pos h₉, if_neg h₄, h₆.1, h₆.2]
          constructor <;> ring
        · have h₈ : x ∉ d₁ ++ d₂ := by simp [h₅, h₇]
          have h₉ : x ∉ d₁ ++ c.map s ++ d₂ := by
            rw [List.mem_append, List.mem_append]
            tauto
          simp only [n₀, t₀, if_neg h₅, if_neg h₈, if_neg h₉, if_neg h₄, h₆.1, h₆.2, true_and]
    · have h₄ : s y ∈ c.map s := List.mem_map_of_mem hy
      have h₅ : s y ∉ d₂ := fun h' => hsV y hy (hdV _ (List.mem_append_right _ h'))
      have h₆ : s y ∈ d₁ ++ c.map s ++ d₂ := List.mem_append_left _ (List.mem_append_right _ h₄)
      simp only [n₀, t₀, if_pos h₄, if_neg h₅, if_pos h₆, sub_add_cancel, true_and]
  rw [h₃, h₁, ← Category.assoc, qPow_comp, add_neg_cancel, qPow_zero, Category.id_comp]

/-- **An upper circle of a family slid over another one**, with labels of the copies which differ
from those of the crossings by constants. -/
theorem contraction_ofFn_slide_upper {g : ℕ} (L' U : Fin g → ℤ × List X) {m j : Fin g}
    (hmj : m ≠ j) {d₁ d₂ : List X} (hj : (U j).2 = d₁ ++ d₂) (s : X → X) (n t n' t' : X → ℤ)
    (a b : ℤ)
    (hL : ((List.ofFn fun i => ((L' i).1, withCopies (U m).2 s n (L' i).2)).flatMap
      Prod.snd).Nodup)
    (hs : ∀ x ∈ (U m).2, n' (s x) = n x + 2 * a ∧ t' (s x) = t x + b)
    (hd : ∀ x ∈ d₂, n' x = n x + 2 * (U m).1 ∧ t' x = t x - (U m).1)
    (hx : ∀ i, ∀ x ∈ (L' i).2, x ∉ d₂ → n' x = n x ∧ t' x = t x) :
    contraction P (List.ofFn fun i => ((L' i).1, withCopies (U m).2 s n (L' i).2))
        (List.ofFn (Function.update U j ((U j).1 + (U m).1, d₁ ++ (U m).2.map s ++ d₂))) n' t' =
      contraction P (List.ofFn L') (List.ofFn U) n t := by
  have e : (List.ofFn fun i => ((L' i).1, withCopies (U m).2 s n (L' i).2)) =
      (List.ofFn L').map fun e => (e.1, withCopies (U m).2 s n e.2) := by
    rw [List.map_ofFn]
    rfl
  rw [e] at hL ⊢
  have hn : ((List.ofFn L').flatMap Prod.snd).Nodup := by
    have h : ((List.ofFn L').map fun e => (e.1, withCopies (U m).2 s n e.2)).flatMap Prod.snd =
      withCopies (U m).2 s n ((List.ofFn L').flatMap Prod.snd) := flatMap_blocks _ _
    exact ((withCopies_perm _ _ _ _).nodup_iff.1 (h ▸ hL)).of_append_left
  obtain ⟨ρ, hρ⟩ := exists_perm_ofFn hmj
  obtain ⟨r, h₁, h₂⟩ := hρ (f := U)
    (f' := Function.update U j ((U j).1 + (U m).1, d₁ ++ (U m).2.map s ++ d₂))
    fun i hi => Function.update_of_ne hi _ _
  have h₃ : U j = ((U j).1, d₁ ++ d₂) := Prod.ext rfl hj
  refine contraction_ofFn_congr P ρ hn hL ?_
  rw [h₁, h₂, Function.update_self, h₃]
  exact contraction_slide_upper_shift P _ _ _ _ _ _ _ s n t n' t' a b hL hs hd fun x hxL => by
    obtain ⟨_, h, h'⟩ := List.mem_flatMap.1 hxL
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact hx i x h'

end Contraction

end AdditionalLemmas.Hennings
