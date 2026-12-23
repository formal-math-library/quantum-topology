/-
The identities of the double bracket of a planar surface.
-/
import Canon.Lemmas.GoldmanTuraev.Bialgebra.Surface

/-!
# The double bracket of a planar surface

The two product rules and the values on a standard system determine the double bracket `κ` of a
planar surface.  It changes by four explicit terms when its arguments are interchanged, commutes
with inversion up to interchanging the two factors, and the bracket of free loops is its product
made a free loop.

## Main results

* `FurtherTheory.existsUnique_kappa`: exactly one `κ`.
* `FurtherTheory.kappa_swap`, `FurtherTheory.kappa_inv`, `FurtherTheory.curveBracket_kappa`.
-/

open FreeGroup (of)
open GoldmanTuraev

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory

section Word

open GoldmanTuraev.Gap

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Two maps with the product rules of `κ` and equal values on the generators are equal. -/
theorem eq_of_kappa_rules {κ κ' : FreeGroup (Fin n) → FreeGroup (Fin n) → Pairs K n}
    (hl : ∀ a b c, κ (a * b) c = push K (inR b) (κ a c) + push K (inL a) (κ b c))
    (hr : ∀ a b c, κ a (b * c) = push K (outR c) (κ a b) + push K (outL b) (κ a c))
    (hl' : ∀ a b c, κ' (a * b) c = push K (inR b) (κ' a c) + push K (inL a) (κ' b c))
    (hr' : ∀ a b c, κ' a (b * c) = push K (outR c) (κ' a b) + push K (outL b) (κ' a c))
    (h : ∀ i j, κ (of i) (of j) = κ' (of i) (of j)) (a b : FreeGroup (Fin n)) :
    κ a b = κ' a b := by
  refine sub_eq_zero.1 (eq_zero_of_mul_rule (fun a => κ a b - κ' a b)
    (fun a => (push K (inL a)).toAddMonoidHom) (fun b => (push K (inR b)).toAddMonoidHom)
    (fun x y => ?_) (fun m => push_id K _ (fun z => by simp [inR]) m)
    (fun x => Finsupp.mapDomain_injective fun p q hpq => by
      simpa [inL, Prod.ext_iff] using hpq) (fun i => ?_) a)
  · simp only [LinearMap.toAddMonoidHom_coe, hl, hl', map_sub]
    abel
  · refine eq_zero_of_mul_rule (fun b => κ (of i) b - κ' (of i) b)
      (fun b => (push K (outL b)).toAddMonoidHom) (fun c => (push K (outR c)).toAddMonoidHom)
      (fun x y => ?_) (fun m => push_id K _ (fun z => by simp [outR]) m)
      (fun x => Finsupp.mapDomain_injective fun p q hpq => by
        simpa [outL, Prod.ext_iff] using hpq) (fun j => sub_eq_zero.2 (h i j)) b
    simp only [LinearMap.toAddMonoidHom_coe, hr, hr', map_sub]
    abel

/-- Interchanging the arguments of the double bracket of words. -/
theorem intersectionBracket_swap (a b : FreeGroup (Fin n)) :
    intersectionBracket K b a = -push K Prod.swap (intersectionBracket K a b) +
      Finsupp.single (a * b, 1) 1 + Finsupp.single (1, b * a) 1 -
        Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1 := by
  simp only [intersectionBracket, swappedBracket_swap a b, map_add, map_sub, map_neg, map_smul,
    push_single, Prod.swap]
  module

/-- The double bracket of two inverted generators. -/
theorem intersectionBracket_inv_of (i j : Fin n) :
    intersectionBracket K (of i)⁻¹ (of j)⁻¹ =
      push K (fun z : FreeGroup (Fin n) × FreeGroup (Fin n) =>
        ((of j)⁻¹ * (z.1 * (of i)⁻¹), (of i)⁻¹ * z.2 * (of j)⁻¹))
        (intersectionBracket K (of i) (of j)) := by
  have one_left : ∀ c, intersectionBracket K (1 : FreeGroup (Fin n)) c = 0 := fun c => by
    have h := intersectionBracket_mul_left (K := K) (n := n) 1 1 c
    rwa [mul_one, show push K (inR 1) _ = _ from push_id K _ (fun z => by simp [inR]) _,
      show push K (inL 1) _ = _ from push_id K _ (fun z => by simp [inL]) _, left_eq_add] at h
  have one_right : ∀ c, intersectionBracket K c (1 : FreeGroup (Fin n)) = 0 := fun c => by
    have h := intersectionBracket_mul_right (K := K) (n := n) c 1 1
    rwa [mul_one, show push K (outR 1) _ = _ from push_id K _ (fun z => by simp [outR]) _,
      show push K (outL 1) _ = _ from push_id K _ (fun z => by simp [outL]) _, left_eq_add] at h
  have hl : intersectionBracket K (of i)⁻¹ (of j)⁻¹ =
      -push K (fun z => (z.1 * (of i)⁻¹, (of i)⁻¹ * z.2))
        (intersectionBracket K (of i) (of j)⁻¹) := by
    have h := congrArg (push K (inR (of i)⁻¹))
      (intersectionBracket_mul_left (K := K) (of i)⁻¹ (of i) (of j)⁻¹)
    rw [inv_mul_cancel, one_left, map_zero, map_add, push_push, push_push,
      push_id K (inR (of i)⁻¹ ∘ inR (of i)) fun z => by simp [inR]] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hr : intersectionBracket K (of i) (of j)⁻¹ =
      -push K (fun z => ((of j)⁻¹ * z.1, z.2 * (of j)⁻¹))
        (intersectionBracket K (of i) (of j)) := by
    have h := congrArg (push K (outR (of j)⁻¹))
      (intersectionBracket_mul_right (K := K) (of i) (of j)⁻¹ (of j))
    rw [inv_mul_cancel, one_right, map_zero, map_add, push_push, push_push,
      push_id K (outR (of j)⁻¹ ∘ outR (of j)) fun z => by simp [outR]] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  rw [hl, hr, map_neg, neg_neg, push_push]
  exact congrArg (fun f => push K f (intersectionBracket K (of i) (of j)))
    (funext fun z => by simp [mul_assoc])

/-- The double bracket commutes with inversion, up to interchanging the factors. -/
theorem intersectionBracket_inv (a b : FreeGroup (Fin n)) :
    intersectionBracket K a⁻¹ b⁻¹ =
      push K (fun z => (z.2⁻¹, z.1⁻¹)) (intersectionBracket K a b) := by
  have key := eq_of_kappa_rules (K := K)
    (κ := fun a b => push K (fun z => (z.2⁻¹, z.1⁻¹)) (intersectionBracket K a⁻¹ b⁻¹))
    (κ' := intersectionBracket K) (fun x y z => ?_) (fun x y z => ?_)
    intersectionBracket_mul_left intersectionBracket_mul_right (fun i j => ?_) a b
  · rw [← key, push_push]
    exact (push_id K _ (fun z => by simp) _).symm
  · simp only [mul_inv_rev, intersectionBracket_mul_left, map_add, push_push]
    unfold inR inL
    simp only [Function.comp_def, mul_inv_rev, inv_inv]
    abel
  · simp only [mul_inv_rev, intersectionBracket_mul_right, map_add, push_push]
    unfold outR outL
    simp only [Function.comp_def, mul_inv_rev, inv_inv]
    abel
  · rw [intersectionBracket_inv_of, intersectionBracket_of]
    split_ifs with h h'
    · subst h
      simp only [map_sub, push_single, mul_inv_rev, inv_inv,
        mul_inv_cancel, one_mul, mul_one, mul_assoc, inv_one,
        inv_mul_cancel]
      try abel
    · simp only [map_sub, map_add, push_single, mul_inv_rev, inv_inv, inv_mul_cancel_left,
        mul_inv_cancel, one_mul, mul_one, mul_assoc, inv_one, inv_mul_cancel]
      try abel
    · simp only [map_zero]

end Word

section Surface

open GoldmanTuraev.Gap (push)

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] {P : PlanarSurface n} {γ : Fin n → P.Pi}

/-- A map has the product rules and the standard values of `κ` only if it is the double bracket of
words, carried to the surface. -/
theorem kappa_eq (hγ : P.IsStandardSystem γ) {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
    (hl : ∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
      Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z))
    (hr : ∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
      Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z))
    (hof : ∀ i j, κ (γ i) (γ j) =
      if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
      else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
        Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
      else 0) (a b : FreeGroup (Fin n)) :
    κ (FreeGroup.lift γ a) (FreeGroup.lift γ b) =
      Finsupp.mapDomain (Prod.map (FreeGroup.lift γ) (FreeGroup.lift γ))
        (Gap.intersectionBracket K a b) := by
  set e := MulEquiv.ofBijective (FreeGroup.lift γ) hγ.1 with he
  have key := eq_of_kappa_rules (K := K)
    (κ := fun a b => push K (Prod.map e.symm e.symm) (κ (e a) (e b)))
    (κ' := Gap.intersectionBracket K) (fun x y z => ?_) (fun x y z => ?_)
    Gap.intersectionBracket_mul_left Gap.intersectionBracket_mul_right (fun i j => ?_) a b
  · rw [← key, push, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    refine (Eq.trans ?_ Finsupp.mapDomain_id).symm
    exact congrArg (fun f => Finsupp.mapDomain f _) (funext fun q =>
      Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2))
  · simp only [map_mul, hl, push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_add,
      ← Finsupp.mapDomain_comp]
    unfold Gap.inR Gap.inL
    simp only [Function.comp_def, Prod.map_apply, Prod.map_fst, Prod.map_snd, map_mul,
      MulEquiv.symm_apply_apply]
  · simp only [map_mul, hr, push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_add,
      ← Finsupp.mapDomain_comp]
    unfold Gap.outR Gap.outL
    simp only [Function.comp_def, Prod.map_apply, Prod.map_fst, Prod.map_snd, map_mul,
      MulEquiv.symm_apply_apply]
  · have h : ∀ k, e (of k) = γ k := fun k => FreeGroup.lift_apply_of
    have h' : ∀ k, e.symm (γ k) = of k := fun k => by rw [← h, MulEquiv.symm_apply_apply]
    have h1 : e.symm 1 = 1 := map_one _
    simp only [h, hof, Gap.intersectionBracket_of]
    split_ifs <;> simp only [Gap.push_single, map_add, map_sub, map_zero, Prod.map_apply, map_mul,
      h', h1]

/-- **The double bracket exists and is unique**: exactly one map has the two product rules and the
values of a standard system. -/
theorem existsUnique_kappa (hγ : P.IsStandardSystem γ) :
    ∃! κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K),
      (∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
        Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z)) ∧
      (∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
        Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z)) ∧
      (∀ i j, κ (γ i) (γ j) =
        if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
        else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
          Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
        else 0) := by
  obtain ⟨κ, μ, h1, h2, h3, -⟩ := exists_selfIntersection_formula (K := K) hγ
  refine ⟨κ, ⟨h1, h2, h3⟩, fun κ' h => funext₂ fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hγ.1.2 x
  obtain ⟨b, rfl⟩ := hγ.1.2 y
  rw [kappa_eq hγ h.1 h.2.1 h.2.2, kappa_eq hγ h1 h2 h3]

variable (hγ : P.IsStandardSystem γ) {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
  (hl : ∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
    Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z))
  (hr : ∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
    Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z))
  (hof : ∀ i j, κ (γ i) (γ j) =
    if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
    else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
      Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
    else 0)

include hγ hl hr hof

/-- **Interchanging the arguments**: `κ(y, x)` is `-κ(x, y)°` and the four terms
`xy ⊗ 1 + 1 ⊗ yx - x ⊗ y - y ⊗ x`. -/
theorem kappa_swap (x y : P.Pi) :
    κ y x = -Finsupp.mapDomain Prod.swap (κ x y) + Finsupp.single (x * y, 1) 1 +
      Finsupp.single (1, y * x) 1 - Finsupp.single (x, y) 1 - Finsupp.single (y, x) 1 := by
  obtain ⟨a, rfl⟩ := hγ.1.2 x
  obtain ⟨b, rfl⟩ := hγ.1.2 y
  rw [kappa_eq hγ hl hr hof, kappa_eq hγ hl hr hof, intersectionBracket_swap a b]
  simp only [← Finsupp.lmapDomain_apply K K, map_add, map_sub, map_neg, push]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
  simp [Function.comp_def, Prod.swap, map_mul]

/-- **Inverting the arguments**: `κ(ιx, ιy) = (ι ⊗ ι) κ(x, y)°`. -/
theorem kappa_inv (x y : P.Pi) :
    κ x⁻¹ y⁻¹ = Finsupp.mapDomain (fun q => (q.2⁻¹, q.1⁻¹)) (κ x y) := by
  obtain ⟨a, rfl⟩ := hγ.1.2 x
  obtain ⟨b, rfl⟩ := hγ.1.2 y
  rw [← map_inv, ← map_inv, kappa_eq hγ hl hr hof, kappa_eq hγ hl hr hof,
    intersectionBracket_inv, push, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  exact congrArg (fun f => Finsupp.mapDomain f _) (funext fun q => by simp)

/-- **The bracket of free loops is induced by `κ`**: it is the product of the two entries of
`κ(x, y)` made a free loop. -/
theorem curveBracket_kappa (x y : P.Pi) :
    curveBracket K P (Finsupp.single (P.classOf x) 1) (Finsupp.single (P.classOf y) 1) =
      Finsupp.mapDomain (fun q => P.classOf (q.1 * q.2)) (κ x y) := by
  obtain ⟨a, rfl⟩ := hγ.1.2 x
  obtain ⟨b, rfl⟩ := hγ.1.2 y
  obtain ⟨br, -, hbr, hU, -, -, -, -, -, hval, -⟩ := exists_operations K hγ
  have hg : goldmanBracket K P = br :=
    hU _ (existsUnique_isGoldmanBracket K P).exists.choose_spec
  have hc : ∀ a, P.classOf (FreeGroup.lift γ a) =
      classMap (FreeGroup.lift γ) (ConjClasses.mk a) := fun _ => rfl
  rw [kappa_eq hγ hl hr hof, curveBracket, hg, LinearMap.neg_apply, LinearMap.neg_apply, hc, hc,
    hval, Gap.classBracket_mk, ← Finsupp.mapDomain_comp]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, ← map_mul, hc]
  rw [show (fun q : FreeGroup (Fin n) × FreeGroup (Fin n) =>
        classMap (P := P) (FreeGroup.lift γ) (ConjClasses.mk (q.1 * q.2))) =
      classMap (FreeGroup.lift γ) ∘ fun q => ConjClasses.mk (q.1 * q.2) from rfl,
    Finsupp.mapDomain_comp, ← Finsupp.lmapDomain_apply K K, ← map_neg,
    Finsupp.lmapDomain_apply]
  refine congrArg _ ?_
  show -push K _ _ = push K _ _
  simp only [Gap.intersectionBracket, Gap.swappedBracket, map_add, map_sub, map_neg, map_smul,
    Gap.push_push, Gap.push_single, Function.comp_def, Prod.fst_swap, Prod.snd_swap, one_mul,
    mul_one]
  rw [show (fun q : FreeGroup (Fin n) × FreeGroup (Fin n) => ConjClasses.mk (q.2 * q.1)) =
    fun q => ConjClasses.mk (q.1 * q.2) from funext fun q => Gap.conjClasses_mk_mul_comm _ _,
    Gap.conjClasses_mk_mul_comm b a]
  module

end Surface

end FurtherTheory

end
