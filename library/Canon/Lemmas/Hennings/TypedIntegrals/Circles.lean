/-
The first circle of a code for integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Contraction
import Canon.Lemmas.Hennings.TypedIntegrals.Laws

/-!
# Changes of one circle for integrals of any type

The scalar of a code for a system of integrals `P` of any type stays the same when the base point of
a lower circle passes its first crossing. It is multiplied by the scalar of the exchange when an
upper circle runs backwards, and by a power of `q` when the exponents at all crossings of an upper
circle change by constants.

## Main results

* `AdditionalLemmas.Hennings.contraction_base_lower_even`: the base point of a lower circle.
* `AdditionalLemmas.Hennings.contraction_reverse_upper`: an upper circle run backwards.
* `AdditionalLemmas.Hennings.contraction_shift_upper`: other exponents along an upper circle.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open Supplements.TypedSystem (opSystem)
open FurtherProofs.KuperbergFramed (tensorMap_id tensorMap_congr tensorMap_mulPow mulRight
  whiskerLeft_mulRight_mul mulRight_whiskerRight_mul tensorMap_first comulPow_reorder_last
  perm_base_iff comulPow_reverse)
open scoped MonObj ComonObj HopfObj

universe w v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : C} [HopfObj H] {L : C} (P : TypedIntegrals H L) {X : Type w} [DecidableEq X]

section BasePoint

variable {m k : ℤ} {l u u₁ u₂ : List X} {x : X} {lower upper : List (ℤ × List X)}

omit [DecidableEq X] in
/-- The first factor of a coproduct of a twisted cointegral as its last factor. -/
theorem cointegral_comul_last (m : ℤ) {T V : C} {p : H ⟶ V} {r : V ⟶ H ⊗ T} {c : H ⟶ T}
    (h : p ≫ r = Δ ≫ (β_ H H).hom ≫ H ◁ c) :
    cointegral P m ≫ p ≫ r ≫ (crossing P (2 * m) (m - 1) ≫ mulRight (phase P)) ▷ T =
      cointegral P m ≫ Δ ≫ H ◁ c := by
  have e := cointegral_comul P m
  rw [BraidedCategory.braiding_naturality_right] at e
  rw [reassoc_of% h, whisker_exchange, ← Category.assoc _ Δ (H ◁ c), e]
  simp only [Category.assoc]

omit [DecidableEq X] in
/-- A power of the phase element behind a factor of a product is led to the end of the product. -/
theorem tensorMap_mulPow_phasePow {σ τ : X → (H ⟶ H)} (j : ℤ) (hσ : σ x = mulRight (phasePow P j))
    (hτ : τ x = 𝟙 H) (hσ₂ : ∀ y ∈ u₂, σ y = 𝟙 H) (hτ₂ : ∀ y ∈ u₂, τ y = crossing P (2 * j) (-j)) :
    ∀ u₁ : List X, (∀ y ∈ u₁, σ y = τ y) →
      tensorMap H σ (u₁ ++ x :: u₂) ≫ mulPow H (u₁ ++ x :: u₂).length =
        tensorMap H τ (u₁ ++ x :: u₂) ≫ mulPow H (u₁ ++ x :: u₂).length ≫
          mulRight (phasePow P j)
  | [], _ => by
    have := isBimonHom_crossing P (even_two_mul j) (-j)
    have e := tensorMap_mulPow (crossing P (2 * j) (-j) : H ⟶ H) u₂
    change (σ x ⊗ₘ tensorMap H σ u₂) ≫ H ◁ mulPow H u₂.length ≫ μ =
      (τ x ⊗ₘ tensorMap H τ u₂) ≫ (H ◁ mulPow H u₂.length ≫ μ) ≫ mulRight (phasePow P j)
    rw [hσ, hτ, tensorMap_congr H hσ₂, tensorMap_congr H hτ₂, tensorMap_id, tensorHom_id,
      id_tensorHom, ← whisker_exchange_assoc, mulRight_whiskerRight_mul, mulLeft_phasePow,
      Category.assoc, ← whiskerLeft_mulRight_mul, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, e, Category.assoc]
  | b :: u₁, h => by
    have ih := tensorMap_mulPow_phasePow j hσ hτ hσ₂ hτ₂ u₁ fun y hy =>
      h y (List.mem_cons_of_mem b hy)
    change (σ b ⊗ₘ tensorMap H σ (u₁ ++ x :: u₂)) ≫ H ◁ mulPow H (u₁ ++ x :: u₂).length ≫ μ =
      (τ b ⊗ₘ tensorMap H τ (u₁ ++ x :: u₂)) ≫ (H ◁ mulPow H (u₁ ++ x :: u₂).length ≫ μ) ≫
        mulRight (phasePow P j)
    rw [h b List.mem_cons_self, Category.assoc, ← whiskerLeft_mulRight_mul, ← id_tensorHom,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, ih]
    simp only [Category.assoc, Category.comp_id]

/-- The base point of the first lower circle passes its first crossing. -/
theorem network_base_lower {f g : X → (H ⟶ H)} {j : ℤ}
    (hx : (crossing P (2 * m) (m - 1) ≫ mulRight (phase P)) ≫ f x = g x ≫ mulRight (phasePow P j))
    (hu : ∀ y ∈ u₂, g y = f y ≫ crossing P (2 * j) (-j)) (hy : ∀ y, y ≠ x → y ∉ u₂ → g y = f y)
    (h : (((m, x :: l) :: lower).flatMap Prod.snd).Perm
      (((k, u₁ ++ x :: u₂) :: upper).flatMap Prod.snd))
    (h' : (((m, l ++ [x]) :: lower).flatMap Prod.snd).Perm
      (((k + j, u₁ ++ x :: u₂) :: upper).flatMap Prod.snd))
    (hn : (((m, x :: l) :: lower).flatMap Prod.snd).Nodup) :
    network (cointegral P) (integral P) g h' = network (cointegral P) (integral P) f h := by
  have hl : (l ++ [x]).Perm (x :: l) := List.perm_append_singleton x l
  have hn' : (((m, l ++ [x]) :: lower).flatMap Prod.snd).Nodup := (hl.append_right _).nodup_iff.2 hn
  have hU : (((u₁ ++ x :: u₂) ++ upper.flatMap Prod.snd)).Nodup := h.nodup_iff.1 hn
  have hxl : x ∉ l ++ lower.flatMap Prod.snd := (List.nodup_cons.1 hn).1
  have hx₂ : x ∉ u₂ := (List.nodup_cons.1 hU.of_append_left.of_append_right).1
  have hu₁ : ∀ y ∈ u₁, y ≠ x ∧ y ∉ u₂ := fun y hy₁ => by
    have := List.disjoint_of_nodup_append hU.of_append_left hy₁
    exact ⟨fun e => this (e ▸ List.mem_cons_self), fun hy₂ => this (List.mem_cons_of_mem x hy₂)⟩
  have h₁ : (((m, l ++ [x]) :: lower).flatMap Prod.snd).Perm
      (((k, u₁ ++ x :: u₂) :: upper).flatMap Prod.snd) := h'
  let g₁ : X → (H ⟶ H) := fun y => if y = x then g x ≫ mulRight (phasePow P j) else f y
  have e₁ : network (cointegral P) (integral P) g₁ h₁ =
      network (cointegral P) (integral P) f h := by
    refine (network_lower _ _ (s := 𝟙 _) (σ := fun y => if y = x then
      crossing P (2 * m) (m - 1) ≫ mulRight (phase P) else 𝟙 H) hl ?_ (fun y _ => ?_)
      (fun y hy' => ?_) h h₁ hn').trans (scale_one _)
    · have e := tensorMap_first (x := x) (l := l)
        (crossing P (2 * m) (m - 1) ≫ mulRight (phase P))
        fun hx' => hxl (List.mem_append_left _ hx')
      rw [e, scale_one]
      exact cointegral_comul_last P m (comulPow_reorder_last H x l hl hn'.of_append_left)
    · by_cases hyx : y = x
      · subst hyx
        simp only [g₁, if_true, hx]
      · simp only [g₁, if_neg hyx, Category.id_comp]
    · have hyx : y ≠ x := fun e => hxl (List.mem_append_right l (e ▸ hy'))
      simp only [g₁, if_neg hyx]
  rw [← e₁]
  refine (network_upper _ _ (s := 𝟙 _) (f₀ := fun y => if y = x then g x else f y)
    (σ := fun y => if y = x then mulRight (phasePow P j) else 𝟙 H)
    (τ := fun y => if y ∈ u₂ then crossing P (2 * j) (-j) else 𝟙 H) ?_ (fun y _ => ?_)
    (fun y _ => ?_) (fun y hy' => ?_) h₁ h' hn').trans (scale_one _)
  · have := tensorMap_mulPow_phasePow P (x := x) (u₂ := u₂)
      (σ := fun y => if y = x then mulRight (phasePow P j) else 𝟙 H)
      (τ := fun y => if y ∈ u₂ then crossing P (2 * j) (-j) else 𝟙 H) j (if_pos rfl)
      (if_neg hx₂) (fun y hy' => if_neg fun e : y = x => hx₂ (e ▸ hy')) (fun y hy' => if_pos hy') u₁
      fun y hy' => by rw [if_neg (hu₁ y hy').1, if_neg (hu₁ y hy').2]
    rw [scale_one, reassoc_of% this, mulRight_integral]
  · by_cases hyx : y = x
    · simp only [g₁, if_pos hyx]
    · simp only [g₁, if_neg hyx, Category.comp_id]
  · by_cases hyx : y = x
    · subst hyx
      simp only [if_true, if_neg hx₂, Category.comp_id]
    · by_cases hy₂ : y ∈ u₂
      · simp only [if_neg hyx, if_pos hy₂, hu y hy₂]
      · simp only [if_neg hyx, if_neg hy₂, hy y hyx hy₂, Category.comp_id]
  · have hd := List.disjoint_of_nodup_append hU
    have hyx : y ≠ x := fun e =>
      hd (List.mem_append_right u₁ List.mem_cons_self) (e ▸ hy')
    have hy₂ : y ∉ u₂ := fun h₂ => hd (List.mem_append_right u₁ (List.mem_cons_of_mem x h₂)) hy'
    simp only [g₁, if_neg hyx, hy y hyx hy₂]

end BasePoint

section Reverse

variable {e : ℤ → (L ⟶ H)} {i : ℤ → (H ⟶ L)} {f g : X → (H ⟶ H)} {σ : H ⟶ H} {m m' : ℤ}
  {l : List X} {lower upper : List (ℤ × List X)} {s : 𝟙_ C ⟶ 𝟙_ C}

/-- The first lower circle runs backwards. -/
theorem network_reverse_lower (hε : σ ≫ ε = ε) (hσ : σ ≫ Δ = Δ ≫ (β_ H H).hom ≫ (σ ⊗ₘ σ))
    (hm : e m' ≫ σ = scale s (e m)) (hg : ∀ x ∈ l, g x = σ ≫ f x)
    (hgf : ∀ x ∈ lower.flatMap Prod.snd, g x = f x)
    (h : (((m, l) :: lower).flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (h' : (((m', l.reverse) :: lower).flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (hn : (((m', l.reverse) :: lower).flatMap Prod.snd).Nodup) :
    network e i g h' = scale s (network e i f h) := by
  refine network_lower e i (σ := fun _ => σ) (List.reverse_perm l) ?_ hg hgf h h' hn
  rw [comulPow_reverse H hε hσ l _ rfl _ hn.of_append_left, reassoc_of% hm, scale_comp]

attribute [local instance] opHopfObj

/-- The first upper circle runs backwards. -/
theorem powScalar_network_reverse_upper [Preadditive C] (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C))
    (hη : η ≫ σ = η) (hσ : μ ≫ σ = (σ ⊗ₘ σ) ≫ (β_ H H).hom ≫ μ)
    (hm : σ ≫ i m' = scale s (i m)) (hg : ∀ x ∈ l, g x = f x ≫ σ)
    (hgf : ∀ x ∈ upper.flatMap Prod.snd, g x = f x)
    (h : (lower.flatMap Prod.snd).Perm (((m, l) :: upper).flatMap Prod.snd))
    (h' : (lower.flatMap Prod.snd).Perm (((m', l.reverse) :: upper).flatMap Prod.snd))
    (hn : (lower.flatMap Prod.snd).Nodup) :
    powScalar (network e i g h') = s ≫ powScalar (network e i f h) := by
  refine Quiver.Hom.op_inj ?_
  rw [← powScalar_network_op e i g hL h' h'.symm hn, unit_comm, op_comp,
    ← powScalar_network_op e i f hL h h.symm hn, ← powScalar_scale (exists_inverse_op hL)]
  refine congrArg powScalar (network_reverse_lower (σ := σ.op) (congrArg Quiver.Hom.op hη) ?_ ?_
    (fun x hx => ?_) (fun x hx => ?_) h.symm h'.symm (h'.nodup_iff.1 hn))
  · exact congrArg Quiver.Hom.op (hσ.trans (Category.assoc _ _ _).symm)
  · rw [← scale_op, ← hm, op_comp]
  · rw [hg x hx, op_comp]
  · rw [hgf x hx]

end Reverse

/-- The even powers of the antipode multiply the twisted integrals by the powers of `q`. -/
theorem crossing_two_integral (k a : ℤ) :
    crossing P (2 * a) 0 ≫ integral P k = scale (qPow P a) (integral P k) := by
  let : HopfObj (op H) := opHopfObj H
  have h := cointegral_crossing_two (opSystem P) k a
  rw [cointegral_opSystem, crossing_opSystem, neg_zero, qPow_opSystem] at h
  exact Quiver.Hom.op_inj (h.trans (by rw [scale_op]))

section Contraction

variable [Preadditive C]

/-- **The base point of a lower circle passes its first crossing**, which carries an even power of
the antipode. -/
theorem contraction_base_lower_even (lower upper : List (ℤ × List X)) (m k : ℤ)
    (l u₁ u₂ : List X) {x : X} (n t : X → ℤ)
    (hn : (((m, x :: l) :: lower).flatMap Prod.snd).Nodup) (hx : Even (n x)) :
    contraction P ((m, l ++ [x]) :: lower) ((k + 1, u₁ ++ x :: u₂) :: upper)
        (fun y => if y = x then n y + 2 * m else if y ∈ u₂ then n y + 2 else n y)
        (fun y => if y = x then t y + (m - 1) else if y ∈ u₂ then t y - 1 else t y) =
      contraction P ((m, x :: l) :: lower) ((k, u₁ ++ x :: u₂) :: upper) n t := by
  refine .trans ?_ (Category.id_comp _)
  refine contraction_eq_of_network P perm_base_iff fun h' h => ?_
  have hU : (((u₁ ++ x :: u₂) ++ upper.flatMap Prod.snd)).Nodup := h.nodup_iff.1 hn
  have hx₂ : x ∉ u₂ := (List.nodup_cons.1 hU.of_append_left.of_append_right).1
  refine (congrArg powScalar (network_base_lower P (j := 1) ?_ (fun y hy => ?_)
    (fun y hyx hy => ?_) h h' hn)).trans (Category.id_comp _).symm
  · rw [if_pos rfl, if_pos rfl, Category.assoc, ← phasePow_one, mulRight_crossing_even P 1 hx,
      ← Category.assoc, crossing_comp_crossing, add_comm (n x), add_comm (t x)]
  · have hyx : y ≠ x := fun e => hx₂ (e ▸ hy)
    rw [if_neg hyx, if_neg hyx, if_pos hy, if_pos hy, crossing_comp_crossing, mul_one,
      sub_eq_add_neg]
  · rw [if_neg hyx, if_neg hyx, if_neg hy, if_neg hy]

variable (lower upper : List (ℤ × List X)) (k : ℤ) (u : List X) (n t : X → ℤ)
  (hn : (lower.flatMap Prod.snd).Nodup)

include hn

/-- **An upper circle runs backwards.** -/
theorem contraction_reverse_upper (s : ℤ) :
    contraction P lower ((1 - k, u.reverse) :: upper)
        (fun y => if y ∈ u then n y + (1 - 2 * k) else n y)
        (fun y => if y ∈ u then t y + s else t y) =
      signScalar L (-1) ≫ contraction P lower ((k, u) :: upper) n t := by
  have hp : (((1 - k, u.reverse) :: upper).flatMap Prod.snd).Perm
      (((k, u) :: upper).flatMap Prod.snd) := (List.reverse_perm u).append_right _
  obtain ⟨-, h₁, -, h₂⟩ := crossing_odd P (n := 1 - 2 * k) (odd_one.sub_even (even_two_mul k)) s
  have h₃ : crossing P (1 - 2 * k) s ≫ integral P (1 - k) =
      scale (signScalar L (-1)) (integral P k) := by
    have h : crossing P (1 - 2 * k) s = crossing P (1 - 2 * k) 0 ≫ crossing P 0 s := by
      rw [crossing_comp_crossing, add_zero, zero_add]
    rw [h, Category.assoc, crossing_integral, crossing_odd_integral]
  refine contraction_eq_of_network P (hp.congr_right _) fun h' h =>
    powScalar_network_reverse_upper P.exists_inverse h₂ h₁ h₃ (fun x hx => ?_) (fun x hx => ?_)
      h h' hn
  · rw [if_pos hx, if_pos hx, crossing_comp_crossing]
  · have hx' : x ∉ u := fun hl => List.disjoint_of_nodup_append (h.nodup_iff.1 hn) hl hx
    rw [if_neg hx', if_neg hx']

/-- **The exponents along an upper circle** are changed by constants. -/
theorem contraction_shift_upper (a b : ℤ) :
    contraction P lower ((k, u) :: upper) (fun y => if y ∈ u then n y + 2 * a else n y)
        (fun y => if y ∈ u then t y + b else t y) =
      qPow P a ≫ contraction P lower ((k, u) :: upper) n t := by
  have := isBimonHom_crossing P (even_two_mul a) b
  have h₁ : crossing P (2 * a) b ≫ integral P k = scale (qPow P a) (integral P k) := by
    have h : crossing P (2 * a) b = crossing P (2 * a) 0 ≫ crossing P 0 b := by
      rw [crossing_comp_crossing, add_zero, zero_add]
    rw [h, Category.assoc, crossing_integral, crossing_two_integral]
  refine contraction_eq_of_network P .rfl fun h' h => ?_
  rw [← powScalar_scale P.exists_inverse]
  refine congrArg powScalar (network_upper _ _ (f₀ := fun x => crossing P (n x) (t x))
    (σ := fun _ => 𝟙 H) (τ := fun _ => crossing P (2 * a) b) ?_ (fun x _ => ?_) (fun x hx => ?_)
    (fun x hx => ?_) h h' hn)
  · rw [reassoc_of% tensorMap_mulPow, h₁, comp_scale, tensorMap_id, Category.id_comp]
  · rw [Category.comp_id]
  · rw [if_pos hx, if_pos hx, crossing_comp_crossing]
  · have hx' : x ∉ u := fun hl => List.disjoint_of_nodup_append (h.nodup_iff.1 hn) hl hx
    rw [if_neg hx', if_neg hx']

end Contraction

end AdditionalLemmas.Hennings
