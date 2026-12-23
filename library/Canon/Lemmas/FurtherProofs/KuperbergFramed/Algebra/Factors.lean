/-
The factors of coproducts and products at the crossings of a circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Blocks
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Duality
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Join
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Lists

/-!
# The factors at the crossings of a circle

A lower circle of a framed diagram carries an iterated coproduct, with one factor for each of its
crossings, and an upper circle an iterated product. These are the rules for endomorphisms of the
factors and for factors in another order.

## Main results

* `FurtherProofs.KuperbergFramed.comulPow_reorder_last`: the last factor of a coproduct.
* `FurtherProofs.KuperbergFramed.comulPow_reverse`: the factors in the opposite order.
* `FurtherProofs.KuperbergFramed.comulPow_pairs`: two coproducts multiplied factor by factor.
* `FurtherProofs.KuperbergFramed.comul_tensorHom_mul`: two crossings which cancel.
-/

open CategoryTheory MonoidalCategory Kuperberg
open scoped MonObj ComonObj HopfObj

universe w v u

namespace FurtherProofs.KuperbergFramed

section Endomorphisms

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {H : C} {X : Type w}

/-- Two endomorphisms at every factor. -/
theorem tensorMap_comp (f g : X → (H ⟶ H)) (l : List X) :
    tensorMap H f l ≫ tensorMap H g l = tensorMap H (fun x => f x ≫ g x) l := by
  induction l with
  | nil => exact Category.comp_id _
  | cons a l ih =>
    change (f a ⊗ₘ tensorMap H f l) ≫ (g a ⊗ₘ tensorMap H g l) = _ ⊗ₘ _
    rw [tensorHom_comp_tensorHom, ih]

/-- A morphism of comonoids at every factor of a coproduct. -/
theorem comulPow_tensorMap [ComonObj H] (g : H ⟶ H) [IsComonHom g] (l : List X) :
    comulPow H l.length ≫ tensorMap H (fun _ => g) l = g ≫ comulPow H l.length := by
  induction l with
  | nil => exact (Category.comp_id _).trans (IsComonHom.hom_counit g).symm
  | cons a l ih =>
    change (Δ ≫ H ◁ comulPow H l.length) ≫ (g ⊗ₘ tensorMap H (fun _ => g) l) =
      g ≫ Δ ≫ H ◁ comulPow H l.length
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, ih, IsComonHom.hom_comul_assoc,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- A morphism of monoids at every factor of a product. -/
theorem tensorMap_mulPow [MonObj H] (g : H ⟶ H) [IsMonHom g] (l : List X) :
    tensorMap H (fun _ => g) l ≫ mulPow H l.length = mulPow H l.length ≫ g := by
  induction l with
  | nil => exact (Category.id_comp _).trans (IsMonHom.one_hom g).symm
  | cons a l ih =>
    change (g ⊗ₘ tensorMap H (fun _ => g) l) ≫ H ◁ mulPow H l.length ≫ μ =
      (H ◁ mulPow H l.length ≫ μ) ≫ g
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, ih, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

/-- The product of two factors. -/
theorem mulPow_two [MonObj H] (a b : X) : mulPow H [a, b].length = H ◁ (ρ_ H).hom ≫ μ := by
  change H ◁ (H ◁ η ≫ μ) ≫ μ = _
  rw [MonObj.mul_one]

/-- The coproduct with two factors. -/
theorem comulPow_two [ComonObj H] (a b : X) :
    comulPow H [a, b].length = Δ ≫ H ◁ (ρ_ H).inv := by
  change Δ ≫ H ◁ (Δ ≫ H ◁ ε) = _
  rw [ComonObj.comul_counit]

/-- Two factors after the coproduct, joined by a morphism. -/
theorem comulPow_tensorMap_two [ComonObj H] (f : X → (H ⟶ H)) (a b c : X) (k : H ⊗ H ⟶ H) :
    ((single H c).hom ≫ comulPow H [a, b].length) ≫ tensorMap H f [a, b] ≫
        (H ◁ (ρ_ H).hom ≫ k) ≫ (single H c).inv = (Δ ≫ (f a ⊗ₘ f b) ≫ k) ▷ 𝟙_ C := by
  have h₃ : tensorMap H f [a, b] = f a ⊗ₘ (f b ▷ 𝟙_ C) := by
    change (f a ⊗ₘ (f b ⊗ₘ 𝟙 (𝟙_ C))) = _
    rw [tensorHom_id]
  have h₄ : H ◁ (ρ_ H).inv ≫ (f a ⊗ₘ (f b ▷ 𝟙_ C)) ≫ H ◁ (ρ_ H).hom = (f a ⊗ₘ f b) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have key : ((ρ_ H).hom ≫ Δ ≫ H ◁ (ρ_ H).inv) ≫ (f a ⊗ₘ (f b ▷ 𝟙_ C)) ≫
      (H ◁ (ρ_ H).hom ≫ k) ≫ (ρ_ H).inv = (Δ ≫ (f a ⊗ₘ f b) ≫ k) ▷ 𝟙_ C := by
    simp only [Category.assoc]
    rw [reassoc_of% h₄, whiskerRight_id]
    simp only [Category.assoc]
  rw [comulPow_two, h₃]
  exact key

/-- An endomorphism at the first factor only. -/
theorem tensorMap_first [DecidableEq X] {x : X} {l : List X} (a : H ⟶ H) (hx : x ∉ l) :
    tensorMap H (fun y => if y = x then a else 𝟙 H) (x :: l) = a ▷ tensorPow H l.length := by
  have h : tensorMap H (fun y => if y = x then a else 𝟙 H) l = 𝟙 _ := by
    rw [tensorMap_congr H (g := fun _ => 𝟙 H) fun y hy =>
      if_neg fun e : y = x => hx (e ▸ hy), tensorMap_id]
  have h' : (if x = x then a else 𝟙 H) = a := if_pos rfl
  change ((if x = x then a else 𝟙 H) ⊗ₘ tensorMap H _ l) = _
  rw [h, h', tensorHom_id]

end Endomorphisms

section TwoFactors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  {X : Type w}

/-- Two factors in the other order. -/
theorem reorder_two [DecidableEq X] {a b : X} (hab : a ≠ b) (h : [a, b].Perm [b, a]) :
    reorder H h ≫ H ◁ (ρ_ H).hom = H ◁ (ρ_ H).hom ≫ (β_ H H).hom := by
  have hs : reorder H h = (α_ H H (𝟙_ C)).inv ≫ (β_ H H).hom ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom := by
    rw [reorder_eq_of_applyWord_eq H h (by simpa using hab) (s := [0]) rfl rfl]
    change (_ ≫ 𝟙 _) ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.comp_id]
    rfl
  have key : ((α_ H H (𝟙_ C)).inv ≫ (β_ H H).hom ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom) ≫
      H ◁ (ρ_ H).hom = H ◁ (ρ_ H).hom ≫ (β_ H H).hom := by
    simp
  rw [hs]
  exact key

/-- An automorphism of the bimonoid after the product of a coproduct with an antipode. -/
theorem comul_tensorHom_mul [HopfObj H] (g : H ⟶ H) [IsBimonHom g] :
    Δ ≫ (g ⊗ₘ (𝒮[H] ≫ g)) ≫ μ = ε ≫ η ∧ Δ ≫ ((𝒮[H] ≫ g) ⊗ₘ g) ≫ μ = ε ≫ η := by
  have h₁ : (g ⊗ₘ (𝒮[H] ≫ g)) = H ◁ 𝒮[H] ≫ (g ⊗ₘ g) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : ((𝒮[H] ≫ g) ⊗ₘ g) = 𝒮[H] ▷ H ≫ (g ⊗ₘ g) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h₁, h₂, Category.assoc, Category.assoc, ← IsMonHom.mul_hom, HopfObj.antipode_right_assoc,
    HopfObj.antipode_left_assoc, IsMonHom.one_hom]
  exact ⟨rfl, rfl⟩

end TwoFactors

section Order

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X : Type w} [DecidableEq X] (H : C)

omit [DecidableEq X] in
/-- The last factor of a coproduct passes one more factor. -/
theorem comul_last_aux [ComonObj H] {T U : C} (c : H ⟶ T) (p : H ⟶ U) (r : U ⟶ H ⊗ T)
    (h : p ≫ r = Δ ≫ (β_ H H).hom ≫ H ◁ c) :
    (Δ ≫ H ◁ p) ≫ H ◁ r ≫ (α_ H H T).inv ≫ (β_ H H).hom ▷ T ≫ (α_ H H T).hom =
      Δ ≫ (β_ H H).hom ≫ H ◁ (Δ ≫ H ◁ c) := by
  have key : Δ ≫ H ◁ Δ ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫
      (α_ H H H).hom = Δ ≫ (β_ H H).hom ≫ H ◁ (Δ : H ⟶ H ⊗ H) := by
    rw [← BraidedCategory.braiding_naturality_left, ComonObj.comul_assoc_flip_assoc,
      BraidedCategory.braiding_tensor_left_hom]
    simp
  rw [Category.assoc, ← whiskerLeft_comp_assoc, h]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [swapFirst_naturality]
  simp only [Category.assoc]
  rw [reassoc_of% key]

/-- The last factor of a coproduct led to the front. -/
theorem comulPow_reorder_last [ComonObj H] (a : X) :
    ∀ (l : List X) (h : (l ++ [a]).Perm (a :: l)), (l ++ [a]).Nodup →
      comulPow H (l ++ [a]).length ≫ reorder H h = Δ ≫ (β_ H H).hom ≫ H ◁ comulPow H l.length
  | [], h, hl => by
    rw [reorder_refl H h hl, Category.comp_id]
    change Δ ≫ H ◁ ε = Δ ≫ (β_ H H).hom ≫ H ◁ ε
    rw [← BraidedCategory.braiding_naturality_left, ComonObj.counit_comul_assoc,
      ComonObj.comul_counit, braiding_tensorUnit_left]
    simp
  | b :: l, h, hl => by
    have hp : (l ++ [a]).Perm (a :: l) := List.perm_append_singleton a l
    have hb : (b :: a :: l).Nodup := (hp.cons b).nodup_iff.1 hl
    have e : reorder H h = H ◁ reorder H hp ≫ swap H (l.length + 2) 0 := by
      rw [← reorder_cons H b hp hl, ← reorder_swap H a b l hb]
      exact (reorder_trans H (hp.cons b) (.swap a b l) hl).symm
    rw [e]
    exact comul_last_aux H _ _ _ (comulPow_reorder_last a l hp (List.nodup_cons.1 hl).2)

omit [DecidableEq X] in
/-- One more factor for an endomorphism which reverses coproducts. -/
theorem comul_reverse_aux [ComonObj H] {σ : H ⟶ H} (hσ : σ ≫ Δ = Δ ≫ (β_ H H).hom ≫ (σ ⊗ₘ σ))
    {T U V : C} (c : H ⟶ T) (c' : H ⟶ U) (p : H ⟶ V) (r : V ⟶ H ⊗ U) (q : U ⟶ T) (t : T ⟶ T)
    (h : p ≫ r = Δ ≫ (β_ H H).hom ≫ H ◁ c') (h' : c' ≫ q ≫ t = σ ≫ c) :
    p ≫ (r ≫ H ◁ q) ≫ (σ ⊗ₘ t) = σ ≫ Δ ≫ H ◁ c := by
  rw [Category.assoc, reassoc_of% h, reassoc_of% hσ, ← id_tensorHom, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h',
    Category.id_comp, Category.id_comp, Category.comp_id]

/-- An endomorphism which reverses coproducts leads to the factors in the opposite order. -/
theorem comulPow_reverse [ComonObj H] {σ : H ⟶ H} (hε : σ ≫ ε = ε)
    (hσ : σ ≫ Δ = Δ ≫ (β_ H H).hom ≫ (σ ⊗ₘ σ)) :
    ∀ (l l' : List X), l' = l.reverse → ∀ h : l'.Perm l, l'.Nodup →
      comulPow H l'.length ≫ reorder H h ≫ tensorMap H (fun _ => σ) l = σ ≫ comulPow H l.length
  | [], l', hl, h, _ => by
    obtain rfl : l' = [] := hl
    rw [reorder_refl H h List.nodup_nil, Category.id_comp]
    exact (Category.comp_id _).trans hε.symm
  | a :: l, l', hl, h, hn => by
    obtain rfl : l' = l.reverse ++ [a] := hl.trans List.reverse_cons
    have hr : l.reverse.Perm l := List.reverse_perm l
    have hp : (l.reverse ++ [a]).Perm (a :: l.reverse) := List.perm_append_singleton a _
    have ha : (a :: l.reverse).Nodup := hp.nodup_iff.1 hn
    have e : reorder H h = reorder H hp ≫ H ◁ reorder H hr := by
      rw [← reorder_cons H a hr ha]
      exact (reorder_trans H hp (hr.cons a) hn).symm
    rw [e]
    exact comul_reverse_aux H hσ _ _ _ _ _ _ (comulPow_reorder_last H a l.reverse hp hn)
      (comulPow_reverse hε hσ l l.reverse rfl hr (List.nodup_cons.1 ha).2)

/-- The coproducts of two vectors multiplied factor by factor are the coproduct of the product. -/
theorem comulPow_pairs [BimonObj H] (s : X → X) (c : List X)
    (h : (c ++ c.map s).Perm (c.flatMap fun x => [x, s x])) (hc : (c ++ c.map s).Nodup) :
    join H (comulPow H c.length) (comulPow H (c.map s).length) ≫ reorder H h ≫
        blockMul H (fun x => [x, s x]) c = μ ≫ comulPow H c.length := by
  induction c with
  | nil =>
    have e : reorder H h = 𝟙 _ := reorder_refl H _ hc
    rw [e]
    change ((ε ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = μ ≫ ε
    rw [Category.comp_id, Category.comp_id, BimonObj.mul_counit, Comon.tensorObj_counit]
  | cons x c ih =>
    have hc' : (([x] ++ c) ++ ([s x] ++ c.map s)).Nodup := hc
    have p₁ : (([x] ++ c) ++ ([s x] ++ c.map s)).Perm (([x] ++ [s x]) ++ (c ++ c.map s)) := by
      simp
    have hc₁ := p₁.nodup_iff.1 hc'
    have p₂ : (c ++ c.map s).Perm (c.flatMap fun x => [x, s x]) :=
      (List.perm_append_left_iff ([x] ++ [s x])).1 (p₁.symm.trans h)
    have e : reorder H h = reorder H p₁ ≫ behind H ([x] ++ [s x]) (reorder H p₂) := by
      rw [behind_reorder H _ p₂ hc₁, reorder_trans H _ _ hc']
    have e₁ : ∀ (a : X) (l : List X), comulPow H (a :: l).length =
        Δ ≫ join H (x := [a]) (single H a).inv (comulPow H l.length) := fun a l => by
      rw [join_single]
      rfl
    have e₂ : join H (x := [x]) (y := [s x]) (single H x).inv (single H (s x)).inv ≫
        mulPow H ([x] ++ [s x]).length = μ := by
      rw [mulPow_append, join_inv_assoc, mulPow_singleton, mulPow_singleton,
        tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
        Category.id_comp]
    have e₃ : join H (comulPow H (x :: c).length) (comulPow H (s x :: c.map s).length) =
        (Δ ⊗ₘ Δ) ≫ join H (join H (x := [x]) (single H x).inv (comulPow H c.length))
          (join H (x := [s x]) (single H (s x)).inv (comulPow H (c.map s).length)) := by
      rw [comp_join, ← e₁, ← e₁]
    rw [e]
    change join H (comulPow H (x :: c).length) (comulPow H (s x :: c.map s).length) ≫
      (reorder H p₁ ≫ _) ≫ (tensorPowAppend H ([x] ++ [s x]) _).inv ≫
        (mulPow H ([x] ++ [s x]).length ⊗ₘ blockMul H _ c) = _
    rw [e₃]
    simp only [Category.assoc]
    rw [join_exchange_assoc H _ _ _ _ p₁ hc', join_behind_assoc,
      join_inv_assoc, tensorHom_comp_tensorHom, Category.assoc, ih p₂ hc₁.of_append_right, e₂]
    change _ = μ ≫ Δ ≫ H ◁ comulPow H c.length
    rw [BimonObj.mul_comul_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

variable {H}

/-- A morphism applied to neighbouring factors of the first circle is applied to factors which are
given by their names. -/
theorem onFront_behind_onFront {x y S : List X} (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (l₁ l₂ s : List X) (h : ((l₁ ++ (x ++ l₂)) ++ s).Perm (x ++ S))
    (h' : (y ++ S).Perm ((l₁ ++ (y ++ l₂)) ++ s)) (hL : ((l₁ ++ (x ++ l₂)) ++ s).Nodup)
    (hL' : ((l₁ ++ (y ++ l₂)) ++ s).Nodup) :
    onFront H (behind H l₁ (onFront H φ l₂)) s = act H φ h h' := by
  have p₁ : ∀ z : List X, (l₁ ++ (z ++ l₂)).Perm (z ++ (l₁ ++ l₂)) := fun z => by
    simpa using perm_block l₁ z l₂ []
  have p₂ : ∀ z : List X, ((l₁ ++ (z ++ l₂)) ++ s).Perm (z ++ ((l₁ ++ l₂) ++ s)) := fun z => by
    rw [← List.append_assoc z]
    exact (p₁ z).append_right s
  have hx := hL.of_append_left
  have hy := hL'.of_append_left
  have e : onFront H φ l₂ = act H φ (.refl _) (.refl _) := by
    rw [act, reorder_refl H _ hx.of_append_right, reorder_refl H _ hy.of_append_right,
      Category.id_comp, Category.comp_id]
  rw [e, behind_act H φ _ _ l₁ (p₁ x) (p₁ y).symm hx hy,
    onFront_act H φ _ _ s (p₂ x) (p₂ y).symm hL hL']
  exact act_congr H φ _ _ _ _ hL hL'

/-- A rearrangement, a morphism of the first factors and endomorphisms of all factors, beside
further factors. -/
theorem join_onFront_tensorMap {Z W : C} {x y z d r : List X} (a : Z ⟶ tensorPow H x.length)
    (b : W ⟶ tensorPow H r.length) (φ : tensorPow H y.length ⟶ tensorPow H z.length)
    (f : X → (H ⟶ H)) (h : x.Perm (y ++ d)) (k : (x ++ r).Perm (y ++ (d ++ r)))
    (g : ((z ++ d) ++ r).Perm (z ++ (d ++ r))) (hx : (x ++ r).Nodup) (hz : ((z ++ d) ++ r).Nodup) :
    join H a b ≫ reorder H k ≫ onFront H φ (d ++ r) ≫ tensorMap H f (z ++ (d ++ r)) =
      join H (a ≫ reorder H h ≫ onFront H φ d ≫ tensorMap H f (z ++ d)) (b ≫ tensorMap H f r) ≫
        reorder H g := by
  have hy := (h.append_right r).nodup_iff.1 hx
  have g' : ((y ++ d) ++ r).Perm (y ++ (d ++ r)) := .of_eq (List.append_assoc _ _ _)
  have e : onFront H φ (d ++ r) =
      reorder H g'.symm ≫ onFront H (onFront H φ d) r ≫ reorder H g := by
    have h₁ := reorder_of_eq H (List.append_assoc y d r).symm (g'.nodup_iff.1 hy)
    have h₂ := reorder_of_eq H (List.append_assoc z d r) hz
    rw [onFront_onFront, h₁, h₂]
    simp
  rw [e]
  simp only [Category.assoc]
  rw [reorder_trans_assoc H k _ hx, ← tensorMap_reorder H f g hz,
    ← onFront_reorder H h r hx, join_onFront_assoc, join_onFront_assoc, join_tensorMap_assoc]
  simp only [Category.assoc]

end Order

end FurtherProofs.KuperbergFramed
