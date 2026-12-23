/-
Two framings of one Heegaard diagram, for integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Contraction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Lists
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Translations

/-!
# Two framings of one diagram, for integrals of any type

The framing of a Heegaard diagram can be twisted along its circles. A twist along a lower circle
changes the exponents at the crossings of the upper circles which meet it: a power of the phase
element `a` stands behind every crossing of the lower circle, and it is led to the end of the upper
circle, where it changes the index of the twisted integral. On its way it changes the exponents by
Radford's formula. On the lower circle these powers of `a` make a scalar. So the scalar of the code
is multiplied by a power of `q = α(a)`; the twists along the upper circles are the same in the
opposite category.

## Main results

* `AdditionalLemmas.Hennings.tensorMap_phaseFactor_mulPow`: powers of the phase element in a product are
  led to its end.
* `AdditionalLemmas.Hennings.contraction_ofFn_lower`, `AdditionalLemmas.Hennings.contraction_ofFn_upper`:
  twists along the lower and the upper circles.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite
open Kuperberg.TypedIntegrals (lowerHom upperHom)
open Supplements.TypedSystem (opSystem)
open FurtherProofs.KuperbergFramed (mulLeft mulRight crossingSign signedSum signedSum_cons
  one_mulLeft mulRight_mulLeft tensorHom_mul_mulLeft tensorMap_append onFront behind reorder
  reorder_trans reorder_of_eq tensorMap_comp tensorMap_reorder_assoc value join_tensorMap)
open scoped MonObj ComonObj HopfObj

universe w v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] {L : C} (P : TypedIntegrals H L) {X : Type w}

/-- The factor `aˢ` behind a vector, after the endomorphism of a crossing with the exponent `n` of
the antipode: it stands behind the vector for even `n`, and its inverse in front of it for
odd `n`. -/
noncomputable def phaseFactor (n s : ℤ) : H ⟶ H :=
  if Odd n then mulLeft (phasePow P (-s)) else mulRight (phasePow P s)

/-- A power of the phase element before the endomorphism of a crossing. -/
theorem mulRight_crossing (n t s : ℤ) :
    mulRight (phasePow P s) ≫ crossing P n t = crossing P n t ≫ phaseFactor P n s := by
  by_cases h : Odd n
  · rw [phaseFactor, if_pos h, mulRight_crossing_odd P s h]
  · rw [phaseFactor, if_neg h, mulRight_crossing_even P s (Int.not_odd_iff_even.1 h)]

/-- **Powers of the phase element in a product** are led to its end. They change the exponents at
the factors which they pass. -/
theorem tensorMap_phaseFactor_mulPow (n s c : X → ℤ) (l : List X) :
    ∀ d : ℤ, (∀ (u₁ : List X) (x : X) (u₂ : List X), l = u₁ ++ x :: u₂ →
      c x = d + signedSum n s u₁ - if Odd (n x) then s x else 0) →
    (tensorMap H (fun x => phaseFactor P (n x) (s x)) l ≫ mulPow H l.length) ≫
        mulLeft (phasePow P d) =
      (tensorMap H (fun x => crossing P (2 * c x) (-c x)) l ≫ mulPow H l.length) ≫
        mulRight (phasePow P (d + signedSum n s l)) := by
  induction l with
  | nil =>
    intro d _
    rw [signedSum, List.map_nil, List.sum_nil, add_zero]
    change (𝟙 (𝟙_ C) ≫ η) ≫ mulLeft _ = (𝟙 (𝟙_ C) ≫ η) ≫ mulRight _
    rw [Category.id_comp, one_mulLeft]
  | cons x l ih =>
    intro d hc
    have h₁ : c x = d - if Odd (n x) then s x else 0 := by
      simpa [signedSum] using hc [] x l rfl
    have h₂ := ih (d + crossingSign (n x) * s x) fun u₁ y u₂ e => by
      rw [hc (x :: u₁) y u₂ (by rw [e]; rfl), signedSum_cons, ← add_assoc]
    have h₃ : phaseFactor P (n x) (s x) ≫ mulLeft (phasePow P d) =
        crossing P (2 * c x) (-c x) ≫ mulRight (phasePow P (d + crossingSign (n x) * s x)) := by
      rw [h₁, phaseFactor, crossingSign]
      split_ifs with h h' h'
      · exact absurd h' (Int.not_even_iff_odd.2 h)
      · rw [mulLeft_phasePow_comp, mulLeft_phasePow, neg_one_mul, sub_eq_add_neg]
      · rw [mulRight_mulLeft, mulLeft_phasePow, Category.assoc, mulRight_phasePow_comp, one_mul,
          sub_zero]
      · exact absurd (Int.not_odd_iff_even.1 h) h'
    rw [signedSum_cons, ← add_assoc]
    have e (f : X → (H ⟶ H)) : tensorMap H f (x :: l) ≫ mulPow H (x :: l).length =
        (f x ⊗ₘ (tensorMap H f l ≫ mulPow H l.length)) ≫ μ := by
      change (f x ⊗ₘ tensorMap H f l) ≫ H ◁ mulPow H l.length ≫ μ = _
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [e, e]
    exact tensorHom_mul_mulLeft h₃ h₂

/-- The upper circles with other indices of the integrals. -/
theorem tensorMap_upperHom (i : ℤ → (H ⟶ L)) {f g : X → (H ⟶ H)} {φ : ℤ × List X → ℤ}
    (U : List (ℤ × List X))
    (h : ∀ a ∈ U, tensorMap H f a.2 ≫ mulPow H a.2.length ≫ i a.1 =
      tensorMap H g a.2 ≫ mulPow H a.2.length ≫ i (φ a))
    (e : U.flatMap Prod.snd = (U.map fun a => (φ a, a.2)).flatMap Prod.snd) :
    tensorMap H f (U.flatMap Prod.snd) ≫ upperHom i U =
      tensorMap H g (U.flatMap Prod.snd) ≫ eqToHom (by rw [← e]) ≫
        upperHom i (U.map fun a => (φ a, a.2)) ≫
          eqToHom (congrArg (tensorPow L) (List.length_map _)) := by
  induction U with
  | nil =>
    change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)
    simp
  | cons c U ih =>
    have e' : U.flatMap Prod.snd = (U.map fun a => (φ a, a.2)).flatMap Prod.snd :=
      List.append_cancel_left e
    have ih := ih (fun a ha => h a (List.mem_cons_of_mem c ha)) e'
    have hi (f : X → (H ⟶ H)) : tensorMap H f (c.2 ++ U.flatMap Prod.snd) ≫
        (tensorPowAppend H c.2 (U.flatMap Prod.snd)).inv =
        (tensorPowAppend H c.2 (U.flatMap Prod.snd)).inv ≫
          (tensorMap H f c.2 ⊗ₘ tensorMap H f (U.flatMap Prod.snd)) := by
      rw [tensorMap_append, onFront, behind, tensorHom_def]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    have key : ∀ (V : List X) (e : U.flatMap Prod.snd = V) {m n : ℕ}
        (B : tensorPow H V.length ⟶ tensorPow L m)
        (A : tensorPow H c.2.length ⟶ L) (k : m = n)
        (e' : tensorPow H (c.2 ++ U.flatMap Prod.snd).length = tensorPow H (c.2 ++ V).length),
        eqToHom e' ≫ ((tensorPowAppend H c.2 V).inv ≫ (A ⊗ₘ B)) ≫
            eqToHom (congrArg (fun n => L ⊗ tensorPow L n) k) =
          (tensorPowAppend H c.2 (U.flatMap Prod.snd)).inv ≫
            (A ⊗ₘ (eqToHom (by rw [e]) ≫ B ≫ eqToHom (congrArg (tensorPow L) k))) := by
      rintro V rfl m _ B A rfl e'
      simp
    have key' := key _ e' (upperHom i (U.map fun a => (φ a, a.2)))
      (mulPow H c.2.length ≫ i (φ c)) (List.length_map _) (by rw [← e'])
    change tensorMap H f (c.2 ++ U.flatMap Prod.snd) ≫
        (tensorPowAppend H c.2 (U.flatMap Prod.snd)).inv ≫ (_ ⊗ₘ upperHom i U) =
      tensorMap H g (c.2 ++ U.flatMap Prod.snd) ≫ eqToHom _ ≫
        ((tensorPowAppend H c.2 ((U.map fun a => (φ a, a.2)).flatMap Prod.snd)).inv ≫
        (_ ⊗ₘ upperHom i (U.map fun a => (φ a, a.2)))) ≫
          eqToHom (congrArg (fun n => L ⊗ tensorPow L n) (List.length_map _))
    rw [key', reassoc_of% hi, reassoc_of% hi, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      h c List.mem_cons_self, ih]

/-- Endomorphisms at the crossings which multiply every lower circle by a scalar. -/
theorem lowerHom_cons_tensorMap {e : ℤ → (L ⟶ H)} {f : X → (H ⟶ H)} {c : ℤ × List X}
    {cs : List (ℤ × List X)} {x y : 𝟙_ C ⟶ 𝟙_ C}
    (hc : e c.1 ≫ comulPow H c.2.length ≫ tensorMap H f c.2 =
      scale x (e c.1 ≫ comulPow H c.2.length))
    (hcs : lowerHom e (fun _ => 𝟙 H) cs ≫ tensorMap H f (cs.flatMap Prod.snd) =
      scale y (lowerHom e (fun _ => 𝟙 H) cs)) :
    lowerHom e (fun _ => 𝟙 H) (c :: cs) ≫ tensorMap H f ((c :: cs).flatMap Prod.snd) =
      scale (x ≫ y) (lowerHom e (fun _ => 𝟙 H) (c :: cs)) := by
  have h := join_tensorMap H f (e c.1 ≫ comulPow H c.2.length) (lowerHom e (fun _ => 𝟙 H) cs)
  rw [Category.assoc, hc, hcs, join_scale_left, join_scale_right, scale_scale] at h
  rw [lowerHom_id_cons e c.1 c.2 cs]
  exact h

section Contraction

variable [Preadditive C] [DecidableEq X]

/-- **Twists along the lower circles.** The framing is twisted `s x` times along the lower circle of
the crossing `x`, and the exponents at the crossings of this circle are changed by `2 * a x` and
`b x`. The integer `c x` counts the twists which the upper circle of `x` passes before `x`, with
signs; a negative crossing counts itself. -/
theorem contraction_twist {lower : List (ℤ × List X)} (U : List (ℤ × List X))
    (n t s a b c : X → ℤ) (z : 𝟙_ C ⟶ 𝟙_ C)
    (hz : lowerHom (cointegral P) (fun _ => 𝟙 H) lower ≫ tensorMap H
        (fun x => mulRight (phasePow P (s x)) ≫ crossing P (2 * a x) (b x))
        (lower.flatMap Prod.snd) =
      scale z (lowerHom (cointegral P) (fun _ => 𝟙 H) lower))
    (hL : (lower.flatMap Prod.snd).Nodup)
    (hc : ∀ e ∈ U, ∀ (u₁ : List X) (x : X) (u₂ : List X), e.2 = u₁ ++ x :: u₂ →
      c x = signedSum n s u₁ - if Odd (n x) then s x else 0) :
    contraction P lower (U.map fun e => (e.1 + signedSum n s e.2, e.2))
      (fun x => n x + 2 * (c x + a x)) (fun x => t x - c x + b x) =
        z ≫ contraction P lower U n t := by
  have e : U.flatMap Prod.snd =
      (U.map fun e => (e.1 + signedSum n s e.2, e.2)).flatMap Prod.snd := by
    rw [List.flatMap_map]
  refine contraction_eq_of_network P (by rw [← e]) fun h' h => ?_
  have hr : reorder H h' = reorder H h ≫ eqToHom (by rw [← e]) := by
    rw [← reorder_trans H h (.of_eq e) hL, reorder_of_eq H e (h.nodup_iff.1 hL)]
  have hU := tensorMap_upperHom (integral P) (f := fun x => phaseFactor P (n x) (s x))
    (g := fun x => crossing P (2 * c x) (-c x)) U (fun e he => by
      have h := tensorMap_phaseFactor_mulPow P n s c e.2 0 fun u₁ x u₂ hu => by
        rw [hc e he u₁ x u₂ hu, zero_add]
      rw [mulLeft_phasePow_zero, Category.comp_id, Category.assoc, zero_add] at h
      rw [← mulRight_integral, reassoc_of% h]) e
  have h₁ : (fun x => crossing P (n x + 2 * (c x + a x)) (t x - c x + b x)) = fun x =>
      (crossing P (2 * a x) (b x) ≫ crossing P (n x) (t x)) ≫ crossing P (2 * c x) (-c x) := by
    funext x
    rw [crossing_comp_crossing, crossing_comp_crossing]
    congr 1 <;> ring
  have h₂ (x : X) : (crossing P (2 * a x) (b x) ≫ crossing P (n x) (t x)) ≫
      phaseFactor P (n x) (s x) =
        (mulRight (phasePow P (s x)) ≫ crossing P (2 * a x) (b x)) ≫ crossing P (n x) (t x) := by
    rw [Category.assoc, ← mulRight_crossing, ← Category.assoc,
      ← mulRight_crossing_even P _ (even_two_mul _)]
  have key : network (cointegral P) (integral P)
        (fun x => crossing P (n x + 2 * (c x + a x)) (t x - c x + b x)) h' ≫
          eqToHom (congrArg (tensorPow L) (List.length_map _)) =
      scale z (network (cointegral P) (integral P) (fun x => crossing P (n x) (t x)) h) := by
    rw [network, network, value, value, h₁, ← tensorMap_comp, hr]
    simp only [Category.assoc]
    rw [tensorMap_reorder_assoc H _ h hL, ← hU, ← tensorMap_reorder_assoc H _ h hL,
      reassoc_of% tensorMap_comp]
    simp only [h₂]
    rw [← tensorMap_comp, Category.assoc, reassoc_of% hz, scale_comp]
  rw [← powScalar_scale P.exists_inverse, ← key, powScalar_comp_eqToHom (List.length_map _)]

variable {g : ℕ} (m : Fin g → ℤ) (l : Fin g → List X)

/-- **Twists along all lower circles.** The framing is twisted `s p` times along the lower circle
`p`, and the exponents at the crossings of this circle are changed by `2 * a p` and `b p`. -/
theorem contraction_ofFn_lower (U : List (ℤ × List X)) (n t c : X → ℤ) (i : X → Fin g)
    (s a b : Fin g → ℤ) (hL : ((List.ofFn fun p => (m p, l p)).flatMap Prod.snd).Nodup)
    (hi : ∀ p, ∀ x ∈ l p, i x = p)
    (hc : ∀ e ∈ U, ∀ (u₁ : List X) (x : X) (u₂ : List X), e.2 = u₁ ++ x :: u₂ →
      c x = signedSum n (fun y => s (i y)) u₁ - if Odd (n x) then s (i x) else 0) :
    contraction P (List.ofFn fun p => (m p, l p))
        (U.map fun e => (e.1 + signedSum n (fun y => s (i y)) e.2, e.2))
        (fun x => n x + 2 * (c x + a (i x))) (fun x => t x - c x + b (i x)) =
      ((qUnit P ^ (∑ p, (a p - s p * m p)) : (End (𝟙_ C))ˣ) : End (𝟙_ C)) ≫
        contraction P (List.ofFn fun p => (m p, l p)) U n t := by
  refine contraction_twist P U n t _ _ _ c _ ?_ hL hc
  have key (ps : List (Fin g)) :
      lowerHom (cointegral P) (fun _ => 𝟙 H) (ps.map fun p => (m p, l p)) ≫
        tensorMap H (fun x => mulRight (phasePow P (s (i x))) ≫
          crossing P (2 * a (i x)) (b (i x))) ((ps.map fun p => (m p, l p)).flatMap Prod.snd) =
      scale (qPow P (ps.map fun p => a p - s p * m p).sum)
        (lowerHom (cointegral P) (fun _ => 𝟙 H) (ps.map fun p => (m p, l p))) := by
    induction ps with
    | nil =>
      rw [List.map_nil, List.map_nil, List.sum_nil, qPow_zero, scale_one]
      exact Category.comp_id _
    | cons p ps ih =>
      have h := lowerHom_cons_tensorMap (c := (m p, l p))
        (cointegral_tensorMap P (m p) (s p) (a p) (b p) (l p) fun x hx => by rw [hi p x hx]) ih
      rw [qPow_comp] at h
      exact h
  have h := key (List.finRange g)
  rwa [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.sum_ofFn, ← coe_qUnit_zpow] at h

attribute [local instance] opHopfObj

/-- **Twists along all upper circles.** -/
theorem contraction_ofFn_upper (L : List (ℤ × List X)) (n t d : X → ℤ) (j : X → Fin g)
    (r a b : Fin g → ℤ) (hL : (L.flatMap Prod.snd).Nodup)
    (hU : ((List.ofFn fun p => (m p, l p)).flatMap Prod.snd).Nodup)
    (hj : ∀ p, ∀ x ∈ l p, j x = p)
    (hd : ∀ e ∈ L, ∀ (l₁ : List X) (x : X) (l₂ : List X), e.2 = l₁ ++ x :: l₂ →
      d x = signedSum n (fun y => r (j y)) l₁ - if Odd (n x) then r (j x) else 0) :
    contraction P (L.map fun e => (e.1 + signedSum n (fun y => r (j y)) e.2, e.2))
        (List.ofFn fun p => (m p, l p)) (fun x => n x + 2 * (d x + a (j x)))
        (fun x => t x + d x + b (j x)) =
      ((qUnit P ^ (∑ p, (a p - r p * m p)) : (End (𝟙_ C))ˣ) : End (𝟙_ C)) ≫
        contraction P L (List.ofFn fun p => (m p, l p)) n t := by
  have e : (L.map fun e => (e.1 + signedSum n (fun y => r (j y)) e.2, e.2)).flatMap Prod.snd =
      L.flatMap Prod.snd := by
    rw [List.flatMap_map]
  have h := contraction_ofFn_lower (opSystem P) m l L n (fun x => -t x) d j r a (fun p => -b p) hU
    hj hd
  rw [contraction_op P L _ n t hL, qUnit_op_zpow] at h
  refine opEnd_inj.1 ((contraction_op P _ _ _ _ (e ▸ hL)).symm.trans ?_)
  simp only [neg_add, ← sub_eq_add_neg] at h ⊢
  refine h.trans ?_
  rw [unit_comm]
  rfl

end Contraction

end AdditionalLemmas.Hennings
