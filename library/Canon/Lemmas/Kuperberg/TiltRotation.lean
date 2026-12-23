/-
Kuperberg's rotation move: the contraction of a framed code does not change when a power of the
tilt is added at all crossings of one circle.
-/
import Canon.Kuperberg.FramedInvariant
import Canon.Lemmas.Kuperberg.Contraction
import Canon.Lemmas.Kuperberg.TiltAutomorphism

/-!
# The rotation move for the contraction of a framed code

In the proof that his invariant does not depend on the framed Heegaard diagram (Theorem 4.1),
Kuperberg treats the move "rotation front spiral": it changes the twist `φ_l(p)` or `φ_u(p)` by
one at all crossings `p` of one lower or upper circle, so that the tensor `e_n Δ` of a lower
circle gets a factor `T` on every leg, and it is the same tensor because the tilt `T` is an
automorphism of all the structure of the Hopf algebra (Lemma 3.11).

This file proves the move for `Kuperberg.framedContraction`: adding an integer `s` to the
exponent of the tilt at all crossings of one circle does not change the contraction.

## Main results

* `Kuperberg.contraction_comp_lower`: a coalgebra endomorphism which fixes the vector of a lower
  circle can be put on all crossings of that circle.
* `Kuperberg.contraction_comp_upper`: an algebra endomorphism under which the linear form of an
  upper circle is invariant can be put on all crossings of that circle.
* `Kuperberg.framedContraction_add_lower`, `Kuperberg.framedContraction_add_upper`: the rotation
  move on a lower and on an upper circle.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The map of a crossing whose tilt exponent is raised by `s` is the old map followed by the
power `T ^ s` of the tilt. -/
theorem crossingMap_add (P : IntegralPair k H) (n t s : ℤ) :
    crossingMap P n (t + s) = tiltPow P s ∘ₗ crossingMap P n t := by
  ext x
  rw [crossingMap, add_comm, tiltPow_add]
  show (antipodeEquiv k H ^ n) (tiltPow P s (tiltPow P t x)) =
    tiltPow P s ((antipodeEquiv k H ^ n) (tiltPow P t x))
  rw [apply_antipodeEquiv_zpow (tiltPow_antipode P s)]

section Contraction

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- In a family of circles in which the crossing `x` occurs exactly once, two circles through
`x` are the same circle. -/
theorem eq_of_mem_of_count_flatten_eq_one {D : Type*} {circles : List (D × List X)} {x : X}
    (h : (circles.map Prod.snd).flatten.count x = 1) {c d : D × List X} (hc : c ∈ circles)
    (hd : d ∈ circles) (hxc : x ∈ c.2) (hxd : x ∈ d.2) : d = c := by
  induction circles with
  | nil => simp at hc
  | cons e es ih =>
    rw [List.map_cons, List.flatten_cons, List.count_append] at h
    have hmem : ∀ {d' : D × List X}, d' ∈ es → x ∈ d'.2 →
        0 < (es.map Prod.snd).flatten.count x := fun {d'} hd' hx =>
      List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨d'.2, List.mem_map.mpr ⟨d', hd', rfl⟩, hx⟩)
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · have h1 := List.count_pos_iff.mpr hxc
      have h2 := hmem hd' hxd
      omega
    · have h1 := List.count_pos_iff.mpr hxd
      have h2 := hmem hc' hxc
      omega
    · have h2 := hmem hc' hxc
      exact ih (by omega) hc' hd'

omit [Fintype X] [DecidableEq X] [Module.Finite k H] in
/-- A linear endomorphism `τ` which respects the convolution of linear forms and the counit
respects ordered convolution products: `∏ (φ x ∘ τ) = (∏ φ x) ∘ τ`. -/
theorem prod_map_toConv_comp {τ : H →ₗ[k] H}
    (hmul : ∀ f g : H →ₗ[k] k,
      (toConv f * toConv g).ofConv ∘ₗ τ = (toConv (f ∘ₗ τ) * toConv (g ∘ₗ τ)).ofConv)
    (hone : (counit : H →ₗ[k] k) ∘ₗ τ = counit) (φ : X → H →ₗ[k] k) (l : List X) :
    (l.map fun x => toConv (φ x ∘ₗ τ)).prod =
      toConv ((l.map fun x => toConv (φ x)).prod.ofConv ∘ₗ τ) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil]
    show (1 : WithConv (H →ₗ[k] k)) = toConv ((Algebra.linearMap k k ∘ₗ counit) ∘ₗ τ)
    rw [LinearMap.comp_assoc, hone]
    rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih,
      ← toConv_ofConv (l.map fun x => toConv (φ x)).prod, hmul, toConv_ofConv, toConv_ofConv]

omit [Module.Finite k H] in
/-- A coalgebra endomorphism on the crossings of one lower circle can be moved to the vector of
that circle: if `τ` respects the convolution of linear forms and the counit, and fixes the
vector of the lower circle `c`, then composing the maps of the crossings of `c` with `τ` does
not change the contraction. -/
theorem contraction_comp_lower (b : Module.Basis ι k H) (lower : List (H × List X))
    (upper : List ((H →ₗ[k] k) × List X)) (f : X → H →ₗ[k] H)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) {c : H × List X} (hc : c ∈ lower)
    {τ : H →ₗ[k] H}
    (hmul : ∀ f g : H →ₗ[k] k,
      (toConv f * toConv g).ofConv ∘ₗ τ = (toConv (f ∘ₗ τ) * toConv (g ∘ₗ τ)).ofConv)
    (hone : (counit : H →ₗ[k] k) ∘ₗ τ = counit) (hv : τ c.1 = c.1) :
    contraction b lower upper (fun x => if x ∈ c.2 then f x ∘ₗ τ else f x) =
      contraction b lower upper f := by
  classical
  rw [contraction_eq_basisContraction b lower upper _ hl hu,
    contraction_eq_basisContraction b lower upper f hl hu]
  set τx : X → H →ₗ[k] H := fun x => if x ∈ c.2 then τ else LinearMap.id with hτx
  have hU : ⇑(upperForm upper hu fun x => if x ∈ c.2 then f x ∘ₗ τ else f x) =
      fun h => upperForm upper hu f fun x => τx x (h x) := by
    funext h
    simp only [upperForm, circleForm_apply]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    congr 2
    refine List.map_congr_left fun x _ => ?_
    simp only [hτx]
    split_ifs <;> rfl
  rw [hU, ← basisContraction_comp b (lowerForm lower hl) (upperForm upper hu f) τx]
  congr 1
  funext φ
  simp only [lowerForm, circleForm_apply]
  congr 1
  refine List.map_congr_left fun d hd => ?_
  simp only [LinearEquiv.coe_coe, WithConv.symm_linearEquiv_apply]
  by_cases hdc : ∃ x ∈ d.2, x ∈ c.2
  · obtain ⟨x, hxd, hxc⟩ := hdc
    obtain rfl := eq_of_mem_of_count_flatten_eq_one (hl x) hc hd hxc hxd
    have h1 : (d.2.map fun x => toConv (φ x ∘ₗ τx x)) = d.2.map fun x => toConv (φ x ∘ₗ τ) :=
      List.map_congr_left fun y hy => by simp only [hτx, if_pos hy]
    rw [h1, prod_map_toConv_comp hmul hone]
    show (d.2.map fun x => toConv (φ x)).prod.ofConv (τ d.1) = _
    rw [hv]
  · have h1 : (d.2.map fun x => toConv (φ x ∘ₗ τx x)) = d.2.map fun x => toConv (φ x) :=
      List.map_congr_left fun y hy => by
        have hy' : y ∉ c.2 := fun h => hdc ⟨y, hy, h⟩
        simp only [hτx, if_neg hy', LinearMap.comp_id]
    rw [h1]

omit [Fintype X] in
/-- Changing the decorations of the circles does not change the number of times a crossing
occurs in the family. -/
theorem count_flatten_map_snd_map {D E : Type*} (g : D → E) (l : List (D × List X)) (x : X) :
    ((l.map fun c => (g c.1, c.2)).map Prod.snd).flatten.count x =
      (l.map Prod.snd).flatten.count x := by
  rw [List.map_map]
  rfl

/-- Kuperberg's rotation move on a lower circle (the front spiral of the proof of Theorem 4.1):
adding the same integer `s` to the exponents of the tilt at all crossings of one lower circle
does not change the contraction, because every power of the tilt is a map of coalgebras which
fixes the twisted co-integrals. Every crossing is to occur exactly once on the lower and once on
the upper circles. -/
theorem framedContraction_add_lower (b : Module.Basis ι k H) (P : IntegralPair k H)
    (lower upper : List (ℤ × List X)) (n t : X → ℤ)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) {c : ℤ × List X} (hc : c ∈ lower)
    (s : ℤ) :
    framedContraction b P lower upper n (fun x => if x ∈ c.2 then t x + s else t x) =
      framedContraction b P lower upper n t := by
  unfold framedContraction
  have hl' : ∀ x, ((lower.map fun c => (twistedCointegral P c.1, c.2)).map
      Prod.snd).flatten.count x = 1 := fun x => by
    rw [count_flatten_map_snd_map]
    exact hl x
  have hu' : ∀ x, ((upper.map fun c => (twistedIntegral P c.1, c.2)).map
      Prod.snd).flatten.count x = 1 := fun x => by
    rw [List.map_map]
    exact hu x
  have hc' : (twistedCointegral P c.1, c.2) ∈
      lower.map fun c => (twistedCointegral P c.1, c.2) :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  rw [← contraction_comp_lower b _ _ (fun p => crossingMap P (n p) (t p)) hl' hu' hc'
    (convMul_comp_tiltPow P s) (counit_comp_tiltPow P s) (tiltPow_twistedCointegral P s c.1)]
  congr 1
  funext x
  dsimp only
  by_cases hx : x ∈ c.2
  · rw [if_pos hx, if_pos hx, crossingMap, tiltPow_add,
      ← LinearMap.comp_assoc]
    rfl
  · rw [if_neg hx, if_neg hx]

omit [Fintype X] [DecidableEq X] [Module.Finite k H] in
/-- A multiplicative linear endomorphism which fixes `1` respects ordered products. -/
theorem prod_map_apply_of_mul {τ : H →ₗ[k] H} (hmul : ∀ x y : H, τ (x * y) = τ x * τ y)
    (hone : τ 1 = 1) (h : X → H) (l : List X) :
    (l.map fun x => τ (h x)).prod = τ (l.map h).prod := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, hone]
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, hmul]

omit [Module.Finite k H] in
/-- An algebra endomorphism on the crossings of one upper circle can be moved to the linear
form of that circle: if `τ` is multiplicative, fixes `1`, and the form of the upper circle `c`
is invariant under `τ`, then following the maps of the crossings of `c` by `τ` does not change
the contraction. -/
theorem contraction_comp_upper (b : Module.Basis ι k H) (lower : List (H × List X))
    (upper : List ((H →ₗ[k] k) × List X)) (f : X → H →ₗ[k] H)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) {c : (H →ₗ[k] k) × List X}
    (hc : c ∈ upper) {τ : H →ₗ[k] H} (hmul : ∀ x y : H, τ (x * y) = τ x * τ y)
    (hone : τ 1 = 1) (hv : c.1 ∘ₗ τ = c.1) :
    contraction b lower upper (fun x => if x ∈ c.2 then τ ∘ₗ f x else f x) =
      contraction b lower upper f := by
  unfold contraction
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold circleWeight
  congr 1
  refine List.map_congr_left fun d hd => ?_
  by_cases hdc : ∃ x ∈ d.2, x ∈ c.2
  · obtain ⟨x, hxd, hxc⟩ := hdc
    obtain rfl := eq_of_mem_of_count_flatten_eq_one (hu x) hc hd hxc hxd
    have h1 : (d.2.map fun x => (if x ∈ d.2 then τ ∘ₗ f x else f x) (b (a x))) =
        d.2.map fun x => τ (f x (b (a x))) :=
      List.map_congr_left fun y hy => by rw [if_pos hy]; rfl
    rw [h1, prod_map_apply_of_mul hmul hone]
    exact LinearMap.congr_fun hv _
  · have h1 : (d.2.map fun x => (if x ∈ c.2 then τ ∘ₗ f x else f x) (b (a x))) =
        d.2.map fun x => f x (b (a x)) :=
      List.map_congr_left fun y hy => by
        have hy' : y ∉ c.2 := fun h => hdc ⟨y, hy, h⟩
        rw [if_neg hy']
    rw [h1]

/-- Kuperberg's rotation move on an upper circle (the front spiral of the proof of Theorem
4.1): adding the same integer `s` to the exponents of the tilt at all crossings of one upper
circle does not change the contraction, because every power of the tilt is a map of algebras
which commutes with the antipode and fixes the twisted integrals. Every crossing is to occur
exactly once on the upper circles. -/
theorem framedContraction_add_upper (b : Module.Basis ι k H) (P : IntegralPair k H)
    (lower upper : List (ℤ × List X)) (n t : X → ℤ)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) {c : ℤ × List X} (hc : c ∈ upper)
    (s : ℤ) :
    framedContraction b P lower upper n (fun x => if x ∈ c.2 then t x + s else t x) =
      framedContraction b P lower upper n t := by
  unfold framedContraction
  have hu' : ∀ x, ((upper.map fun c => (twistedIntegral P c.1, c.2)).map
      Prod.snd).flatten.count x = 1 := fun x => by
    rw [List.map_map]
    exact hu x
  have hc' : (twistedIntegral P c.1, c.2) ∈ upper.map fun c => (twistedIntegral P c.1, c.2) :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  rw [← contraction_comp_upper b _ _ (fun p => crossingMap P (n p) (t p)) hu' hc'
    (tiltPow_mul P s) (tiltPow_apply_one P s) (twistedIntegral_comp_tiltPow P c.1 s)]
  congr 1
  funext x
  dsimp only
  by_cases hx : x ∈ c.2
  · rw [if_pos hx, if_pos hx, crossingMap_add]
  · rw [if_neg hx, if_neg hx]

end Contraction

end Kuperberg
