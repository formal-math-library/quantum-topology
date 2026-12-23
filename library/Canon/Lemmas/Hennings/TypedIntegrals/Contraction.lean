/-
The scalar of a framed code for integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Laws
import Canon.Lemmas.Hennings.TypedIntegrals.Network
import Canon.Lemmas.Kuperberg.TypedUniqueness

/-!
# The scalar of a framed code for integrals of any type

Kuperberg's rule for a system of integrals with values in an invertible object `L` makes from the
code of a framed Heegaard diagram an endomorphism of a tensor power of `L`. This is a scalar, an
endomorphism of the unit object. Here are its first laws: the names of the crossings do not matter,
another order of the circles multiplies it by the scalar of a sign, and the exchange of the two
sides of the diagram leads to the dual system of integrals in the opposite category.

## Main definitions

* `AdditionalLemmas.Hennings.contraction P lower upper n t`: the scalar of a code.

## Main results

* `AdditionalLemmas.Hennings.contraction_map`, `AdditionalLemmas.Hennings.contraction_op`,
  `AdditionalLemmas.Hennings.contraction_stabilise`, `AdditionalLemmas.Hennings.contraction_ofFn_comp_perm`.
* `AdditionalLemmas.Hennings.isCodeValue_iff_contraction`: the scalar of Kuperberg's rule.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite
open Kuperberg.TypedIntegrals (lowerHom upperHom)
open Supplements.TypedSystem (opSystem)
open FurtherProofs.KuperbergFramed (value reorder comulPow_singleton mulPow_singleton
  behind_singleton behind_reorder)
open scoped MonObj ComonObj HopfObj

universe w w' v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H : C} [HopfObj H] {L : C}
  (P : TypedIntegrals H L) {X : Type w} [DecidableEq X] {lower upper : List (ℤ × List X)}
  {n t : X → ℤ}

omit [SymmetricCategory C] in
/-- A cast after a morphism of tensor powers does not change the scalar. -/
theorem powScalar_comp_eqToHom {n m k : ℕ} (h : m = k) (φ : tensorPow L n ⟶ tensorPow L m) :
    powScalar (φ ≫ eqToHom (congrArg (tensorPow L) h)) = powScalar φ := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- One more factor beside a morphism of tensor powers does not change the scalar. -/
theorem powScalar_whiskerLeft (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) {n m : ℕ}
    (φ : tensorPow L n ⟶ tensorPow L m) :
    powScalar (n := n + 1) (m := m + 1) (L ◁ φ) = powScalar φ := by
  by_cases e : n = m
  · subst e
    refine powScalar_eq hL rfl ?_
    conv_lhs => rw [eq_scale_powScalar hL φ rfl, eqToHom_refl, whiskerLeft_scale, whiskerLeft_id]
    rfl
  · exact (powScalar_of_ne (fun h => e (Nat.succ.inj h)) _).trans (powScalar_of_ne e φ).symm

omit [Preadditive C] in
/-- A lower and an upper circle which meet each other in one crossing and no other circle. -/
theorem network_cons_cons (e : ℤ → (L ⟶ H)) (i : ℤ → (H ⟶ L)) (f : X → (H ⟶ H)) (m k : ℤ) (x : X)
    (h : (((m, [x]) :: lower).flatMap Prod.snd).Perm (((k, [x]) :: upper).flatMap Prod.snd))
    (h' : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (hL : (((m, [x]) :: lower).flatMap Prod.snd).Nodup) :
    network e i f h = ((e m ≫ f x ≫ i k) ⊗ₘ network e i f h') := by
  have e₁ {Z B : C} (q : Z ⟶ B) : ((e m ≫ (ρ_ H).inv) ⊗ₘ q) ≫ (α_ H (𝟙_ C) B).hom ≫
      H ◁ (λ_ B).hom = (e m ⊗ₘ q) := by
    rw [triangle, ← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.comp_id]
  have e₂ {Z B : C} (q : B ⟶ Z) : (H ◁ (λ_ B).inv ≫ (α_ H (𝟙_ C) B).inv) ≫
      (((ρ_ H).hom ≫ i k) ⊗ₘ q) = (i k ⊗ₘ q) := by
    rw [triangle_assoc_comp_left_inv, ← tensorHom_id, tensorHom_comp_tensorHom,
      Iso.inv_hom_id_assoc, Category.id_comp]
  have e₃ {Z Y Y' W : C} (a : Z ⟶ Y) (φ : Y ⟶ Y) (r : Y ⟶ Y') (b : Y' ⟶ W) :
      (e m ⊗ₘ a) ≫ (f x ⊗ₘ φ) ≫ H ◁ r ≫ (i k ⊗ₘ b) = (e m ≫ f x ≫ i k) ⊗ₘ (a ≫ φ ≫ r ≫ b) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h₁ : lowerHom e (fun _ => 𝟙 H) ((m, [x]) :: lower) =
      (e m ⊗ₘ lowerHom e (fun _ => 𝟙 H) lower) := by
    rw [lowerHom_id_cons, comulPow_singleton]
    exact e₁ _
  have h₂ : upperHom i ((k, [x]) :: upper) = (i k ⊗ₘ upperHom i upper) := by
    rw [upperHom, mulPow_singleton]
    exact e₂ _
  have h₃ : reorder H h = H ◁ reorder H h' := by
    rw [← behind_singleton H x, behind_reorder H [x] h' hL]
  rw [network, value, h₁, h₂, h₃]
  exact e₃ _ _ _ _

/-- The scalar of a code for integrals of any type: the lower circles carry the twisted cointegrals,
the upper circles the twisted integrals, and the crossing `x` carries `𝒮 ^ (n x) ∘ T ^ (t x)` for
the tilt `T`. It is `0` if the lower and the upper circles do not list the same crossings. -/
noncomputable def contraction (lower upper : List (ℤ × List X)) (n t : X → ℤ) : End (𝟙_ C) :=
  if h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd) then
    powScalar (network (cointegral P) (integral P) (fun x => crossing P (n x) (t x)) h) else 0

/-- The scalar of a code whose lower and upper circles list the same crossings. -/
theorem contraction_eq (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)) :
    contraction P lower upper n t =
      powScalar (network (cointegral P) (integral P) (fun x => crossing P (n x) (t x)) h) :=
  dif_pos h

/-- The scalar of a code whose lower and upper circles list different crossings. -/
theorem contraction_eq_zero (h : ¬ (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)) :
    contraction P lower upper n t = 0 :=
  dif_neg h

/-- The scalars of two codes are compared by the values of the two systems of circles. -/
theorem contraction_eq_of_network {X' : Type w'} [DecidableEq X'] {s : 𝟙_ C ⟶ 𝟙_ C}
    {lower' upper' : List (ℤ × List X')} {n' t' : X' → ℤ}
    (hiff : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd) ↔
      (lower'.flatMap Prod.snd).Perm (upper'.flatMap Prod.snd))
    (hnet : ∀ (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
      (h' : (lower'.flatMap Prod.snd).Perm (upper'.flatMap Prod.snd)),
      powScalar (network (cointegral P) (integral P) (fun x => crossing P (n x) (t x)) h) =
        s ≫ powScalar
          (network (cointegral P) (integral P) (fun x => crossing P (n' x) (t' x)) h')) :
    contraction P lower upper n t = s ≫ contraction P lower' upper' n' t' := by
  by_cases h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)
  · rw [contraction_eq P h, contraction_eq P (hiff.1 h), hnet h (hiff.1 h)]
  · rw [contraction_eq_zero P h, contraction_eq_zero P fun h' => h (hiff.2 h')]
    exact Limits.comp_zero.symm

/-- **The names of the crossings do not matter.** -/
theorem contraction_map {X : Type w} {Y : Type w'} [DecidableEq X] [DecidableEq Y] {e : X → Y}
    (he : Function.Injective e) (lower upper : List (ℤ × List X)) (n t : Y → ℤ) :
    contraction P (lower.map (Prod.map id (List.map e))) (upper.map (Prod.map id (List.map e)))
        n t = contraction P lower upper (fun x => n (e x)) (fun x => t (e x)) := by
  have hiff : ((lower.map (Prod.map id (List.map e))).flatMap Prod.snd).Perm
      ((upper.map (Prod.map id (List.map e))).flatMap Prod.snd) ↔
      (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd) := by
    rw [flatMap_snd_map, flatMap_snd_map, List.map_perm_map_iff he]
  refine (contraction_eq_of_network P (s := 𝟙 _) hiff fun h' h => ?_).trans (Category.id_comp _)
  have key := TypedIntegrals.contraction_map (P := P) (a := phase P) (α := dualPhase P) he
    (fun x => crossing P (n x) (t x)) h h'
  rw [contraction_eq_network, contraction_eq_network] at key
  exact (congrArg powScalar key).trans ((powScalar_eqToHom_comp (List.length_map _) _).trans
    ((powScalar_comp_eqToHom (List.length_map _).symm _).trans (Category.id_comp _).symm))

/-- **The exchange of the two sides.** -/
theorem contraction_op (L U : List (ℤ × List X)) (n t : X → ℤ) (hL : (L.flatMap Prod.snd).Nodup) :
    letI := opHopfObj H
    contraction (opSystem P) U L n (fun x => -t x) = opEnd (contraction P L U n t) := by
  let : HopfObj (op H) := opHopfObj H
  by_cases h : (L.flatMap Prod.snd).Perm (U.flatMap Prod.snd)
  · have h' := powScalar_network_op (cointegral P) (integral P)
      (fun x => crossing P (n x) (t x)) P.exists_inverse h h.symm hL
    have e (x : X) : crossing (opSystem P) (n x) (-t x) = (crossing P (n x) (t x)).op := by
      rw [crossing_opSystem, neg_neg]
    rw [contraction_eq P h, contraction_eq (opSystem P) h.symm]
    simp only [e]
    rw [funext (cointegral_opSystem P), funext (integral_opSystem P)]
    exact h'
  · rw [contraction_eq_zero P h, contraction_eq_zero (opSystem P) fun h' => h h'.symm]
    rfl

/-- **Two more circles which meet in one point.** -/
theorem contraction_stabilise (L U : List (ℤ × List X)) (k : ℤ) (x : X) (n t : X → ℤ)
    (hL : (((0, [x]) :: L).flatMap Prod.snd).Nodup) (hn : n x = 0) :
    contraction P ((0, [x]) :: L) ((k, [x]) :: U) n t = contraction P L U n t := by
  have hp : (((0, [x]) :: L).flatMap Prod.snd).Perm (((k, [x]) :: U).flatMap Prod.snd) ↔
      (L.flatMap Prod.snd).Perm (U.flatMap Prod.snd) := List.perm_cons x
  refine (contraction_eq_of_network P (s := 𝟙 _) hp fun h h' => ?_).trans (Category.id_comp _)
  have e : cointegral P 0 ≫ crossing P (n x) (t x) ≫ integral P k = 𝟙 _ := by
    rw [hn, crossing_integral, cointegral_integral, mul_zero, neg_zero, qPow_zero, scale_one]
  rw [network_cons_cons _ _ _ 0 k x h h' hL, e, id_tensorHom, Category.id_comp]
  exact powScalar_whiskerLeft P.exists_inverse _

/-- **The order of the lower circles**: an odd permutation exchanges the integrals. -/
theorem contraction_ofFn_comp_perm_lower {g : ℕ} (f : Fin g → ℤ × List X) (ρ : Equiv.Perm (Fin g))
    (n t : X → ℤ) (hf : ((List.ofFn f).flatMap Prod.snd).Nodup) :
    contraction P (List.ofFn (f ∘ ρ)) upper n t =
      signScalar L ρ.sign * contraction P (List.ofFn f) upper n t := by
  refine (contraction_eq_of_network P ?_ fun h' h =>
    powScalar_network_comp_perm _ _ _ P.exists_inverse ρ f h h' hf).trans (unit_comm _ _)
  exact ((Equiv.Perm.ofFn_comp_perm ρ f).flatMap_right _).congr_left _

/-- **The order of the upper circles**: an odd permutation exchanges the integrals. -/
theorem contraction_ofFn_comp_perm {g : ℕ} (hL : (lower.flatMap Prod.snd).Nodup)
    (f : Fin g → ℤ × List X) (ρ : Equiv.Perm (Fin g)) (n t : X → ℤ) :
    contraction P lower (List.ofFn (f ∘ ρ)) n t =
      signScalar L ρ.sign * contraction P lower (List.ofFn f) n t := by
  refine (contraction_eq_of_network P ?_ fun h' h =>
    powScalar_network_comp_perm_upper _ _ _ P.exists_inverse ρ f h h' hL).trans (unit_comm _ _)
  exact ((Equiv.Perm.ofFn_comp_perm ρ f).flatMap_right _).congr_right _

section Linear

variable {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [SymmetricCategory C] in
/-- A multiple of a morphism by an element of the field. -/
theorem smul_eq_scale {Y Z : C} (z : k) (f : Y ⟶ Z) : z • f = scale (z • 𝟙 (𝟙_ C)) f := by
  rw [scale, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  simp

/-- **The scalar of Kuperberg's rule** for the numbers of a framed diagram. -/
theorem isCodeValue_iff_contraction {g c : ℕ} {lower upper : Fin g → ℝ × List (Fin c)}
    {n t : Fin c → ℤ} {z : k} :
    Integrals.IsDiagramValue.IsCodeValue P k lower upper n t z ↔
      (List.ofFn fun i => (lower i).2).flatten.Perm (List.ofFn fun j => (upper j).2).flatten ∧
      ∃ el mu : Fin g → ℤ, (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧
        (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
        z • (1 : End (𝟙_ C)) = contraction P (List.ofFn fun i => (el i, (lower i).2))
          (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t := by
  have hp (el mu : Fin g → ℤ) : ((List.ofFn fun i => (el i, (lower i).2)).flatMap Prod.snd).Perm
      ((List.ofFn fun j => (mu j, (upper j).2)).flatMap Prod.snd) ↔
      (List.ofFn fun i => (lower i).2).flatten.Perm (List.ofFn fun j => (upper j).2).flatten := by
    simp only [List.flatMap_def, List.map_ofFn]
    rfl
  rw [TypedIntegrals.isCodeValue_iff (isPhase_phase P) (isDualPhase_dualPhase P)
    (antipodeAut_hom P) (tiltAut_hom P)]
  have key (el mu : Fin g → ℤ) (h) : P.contraction (phase P) (dualPhase P)
        (fun x => (tiltAut P ^ t x).hom ≫ (antipodeAut P ^ (n x + 1)).hom)
        (List.ofFn fun i => (el i, (lower i).2)) (List.ofFn fun j => (mu j, (upper j).2)) h =
          z • eqToHom (by simp) ↔
      z • (1 : End (𝟙_ C)) = contraction P (List.ofFn fun i => (el i, (lower i).2))
          (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t := by
    have hg : (List.ofFn fun i => (el i, (lower i).2)).length =
      (List.ofFn fun j => (mu j, (upper j).2)).length := by simp
    rw [contraction_eq_network, contraction_eq P h, smul_eq_scale]
    exact ⟨fun hz => (powScalar_eq P.exists_inverse hg hz).symm,
      fun hz => (eq_scale_powScalar P.exists_inverse _ hg).trans (congrArg (scale · _) hz.symm)⟩
  constructor
  · rintro ⟨el, mu, hel, hmu, h, hz⟩
    exact ⟨(hp el mu).1 h, el, mu, hel, hmu, (key el mu h).1 hz⟩
  · rintro ⟨h, el, mu, hel, hmu, hz⟩
    exact ⟨el, mu, hel, hmu, (hp el mu).2 h, (key el mu _).2 hz⟩

include P in
/-- The scalar with which two factors `L` change places, as an element of the field. -/
theorem smul_id_eq_exchangeUnit {σ : k} (h : (β_ L L).hom = σ • 𝟙 (L ⊗ L)) :
    σ • (1 : End (𝟙_ C)) = ((exchangeUnit L : (End (𝟙_ C))ˣ) : End (𝟙_ C)) := by
  rw [← signScalar_neg_one]
  refine scale_injective (exists_inverse_tensorObj P.exists_inverse P.exists_inverse) ?_
  rw [← braiding_eq P.exists_inverse, h]
  exact (smul_eq_scale σ _).symm

include P in
/-- Two factors `L` change places with the scalar `σ` if the element `σ` of the field acts on the
unit object as the scalar of the exchange. -/
theorem braiding_eq_smul_id {σ : k}
    (h : σ • (1 : End (𝟙_ C)) = ((exchangeUnit L : (End (𝟙_ C))ˣ) : End (𝟙_ C))) :
    (β_ L L).hom = σ • 𝟙 (L ⊗ L) := by
  rw [smul_eq_scale, braiding_eq P.exists_inverse, signScalar_neg_one, ← h]
  rfl

end Linear

end AdditionalLemmas.Hennings
