/-
The homology of planar unlinks beside a Hopf link and the saddles between them, found from relations
between events.
-/
import Canon.Lemmas.Khovanov.Odd.CircleComparison
import Canon.Lemmas.FurtherProofs.SingularCube.Edges

/-!
# Planar unlinks from events

Beside a Hopf link with its arc, a planar unlink has a tube to every point and a cut along every
circle.  The relations between these events make its group free over the variables of the circles,
and they give the saddles between planar unlinks the degree of Khovanov's maps.  No instanton is
counted here: everything is algebra.

## Main definitions

* `FurtherProofs.SingularCube.PlanarEvents`: the events at a planar unlink.
* `FurtherProofs.SingularCube.IsSaddleEvent`: a saddle between planar unlinks.

## Main results

* `FurtherProofs.SingularCube.PlanarEvents.exists_equiv`: the group of a planar unlink.
* `FurtherProofs.SingularCube.IsSaddleEvent.degree`: the saddles have Khovanov's degree.
* `FurtherProofs.SingularCube.surjective_of_comp`: maps that merge a circle with the Hopf link.
-/

open Diagram SingularInstanton Function

namespace FurtherProofs.SingularCube

/-- Events at a planar unlink beside a Hopf link with its arc, as maps of a group `A`.  The points
`X` lie on the circles `C`.

* `x e`: a tube under the plane from the Hopf link to the point `e`;
* `E k`: the circle `k` is cut along its disc over the plane;
* `τ`: the sign of the degree modulo four;
* `g`: discs on all circles, and `δ`: closing them again with one tube on each. -/
structure PlanarEvents {X C : Type*} (c : X → C) (A : Type*) [AddCommGroup A] where
  x : X → A →+ A
  x_comm (e e' : X) (a : A) : x e (x e' a) = x e' (x e a)
  x_x (e : X) (a : A) : x e (x e a) = 0
  E : C → A →+ A
  E_E (k : C) (a : A) : E k (E k a) = 0
  E_x (k : C) (e : X) (a : A) : c e ≠ k → E k (x e a) = x e (E k a)
  E_x_E (k : C) (e : X) : c e = k → ∃ s : ℤˣ, ∀ a, E k (x e (E k a)) = (s : ℤ) • E k a
  τ : A →+ A
  τ_x (e : X) (a : A) : τ (x e a) = -x e (τ a)
  g : A
  τ_g : ∃ s : ℤˣ, τ g = (s : ℤ) • g
  exists_E_eq (k : C) : ∃ a, E k a = g
  δ : A →+ ℤ
  δ_g : δ g = 1
  /-- A complex with one generator for each labelling computes the group. -/
  exists_surjective : ∃ (K : AddSubgroup ((C → Bool) → ℤ)) (π : K →+ A), Surjective π

/-- Induction on the number of circles with the label `x`. -/
theorem label_induction {C : Type*} [Fintype C] [DecidableEq C] {p : (C → Bool) → Prop}
    (h0 : p fun _ => false) (h1 : ∀ l k, l k = false → p l → p (update l k true))
    (l : C → Bool) : p l := by
  have h : ∀ s : Finset C, p fun k => decide (k ∈ s) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert k s hk ih =>
      convert h1 _ k (by simpa using hk) ih using 1
      funext j
      rcases eq_or_ne j k with rfl | hj
      · simp
      · simp [hj]
  simpa using h (Finset.univ.filter fun k => l k = true)

/-- One more circle has the label `x`. -/
theorem filter_update_true {C : Type*} [Fintype C] [DecidableEq C] (l : C → Bool) (k : C) :
    (Finset.univ.filter fun j => update l k true j = true) =
      insert k (Finset.univ.filter fun j => l j = true) := by
  ext j
  rcases eq_or_ne j k with rfl | hj
  · simp
  · simp [hj]

namespace PlanarEvents

section Generators

variable {X C A : Type*} [AddCommGroup A] {c : X → C}

/-- Values on the labellings that the variables of the circles make from the generator, up to
sign. -/
structure IsLabelled [DecidableEq C] (S : PlanarEvents c A) (μ : (C → Bool) → A) : Prop where
  map_false : μ (fun _ => false) = S.g
  exists_x (k : C) : ∃ e, c e = k ∧ ∀ l : C → Bool, l k = false →
    ∃ s : ℤˣ, μ (update l k true) = (s : ℤ) • S.x e (μ l)

variable [Fintype C] [DecidableEq C] {S : PlanarEvents c A} {μ : (C → Bool) → A}
  (hμ : S.IsLabelled μ)
include hμ

/-- Without the variable of a circle the value is cut along this circle. -/
theorem IsLabelled.exists_E_eq {k : C} (l : C → Bool) (hl : l k = false) : ∃ a, S.E k a = μ l := by
  induction l using label_induction with
  | h0 => exact hμ.map_false ▸ S.exists_E_eq k
  | h1 l j hj ih =>
    rcases eq_or_ne j k with rfl | hjk
    · simp at hl
    · rw [update_of_ne (Ne.symm hjk)] at hl
      obtain ⟨a, ha⟩ := ih hl
      obtain ⟨e, rfl, he⟩ := hμ.exists_x j
      obtain ⟨s, hs⟩ := he l hj
      exact ⟨(s : ℤ) • S.x e a, by rw [map_zsmul, S.E_x k e a hjk, ha, hs]⟩

/-- A cut along a circle kills the values without its variable. -/
theorem IsLabelled.E_of_false {k : C} {l : C → Bool} (hl : l k = false) : S.E k (μ l) = 0 := by
  obtain ⟨a, ha⟩ := hμ.exists_E_eq l hl
  rw [← ha, S.E_E]

/-- A cut along a circle takes its variable away. -/
theorem IsLabelled.exists_E_of_true {k : C} {l : C → Bool} (hl : l k = true) :
    ∃ s : ℤˣ, S.E k (μ l) = (s : ℤ) • μ (update l k false) := by
  obtain ⟨a, ha⟩ := hμ.exists_E_eq (update l k false) (update_self k ..)
  obtain ⟨e, he, he'⟩ := hμ.exists_x k
  obtain ⟨s, hs⟩ := he' (update l k false) (update_self ..)
  obtain ⟨t, ht⟩ := S.E_x_E k e he
  rw [update_idem, ← hl, update_eq_self] at hs
  exact ⟨s * t, by rw [hs, map_zsmul, ← ha, ht, smul_smul, Units.val_mul]⟩

/-- Cuts and variables of the circles in `U` kill the values with one of these variables, and
keep the others. -/
theorem IsLabelled.exists_comp (U : Finset C) : ∃ P : A →+ A, ∀ l : C → Bool,
    ((∀ k ∈ U, l k = false) → ∃ s : ℤˣ, P (μ l) = (s : ℤ) • μ l) ∧
    ∀ k ∈ U, l k = true → P (μ l) = 0 := by
  induction U using Finset.induction_on with
  | empty => exact ⟨AddMonoidHom.id A, fun l => ⟨fun _ => ⟨1, by simp⟩, fun k h => by simp at h⟩⟩
  | insert k U hk ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨e, he, he'⟩ := hμ.exists_x k
    obtain ⟨t, ht⟩ := S.E_x_E k e he
    refine ⟨(S.E k).comp ((S.x e).comp P), fun l => ⟨fun hl => ?_, fun j hj hl => ?_⟩⟩
    · obtain ⟨s, hs⟩ := (hP l).1 fun j hj => hl j (Finset.mem_insert_of_mem hj)
      obtain ⟨a, ha⟩ := hμ.exists_E_eq l (hl k (Finset.mem_insert_self k U))
      refine ⟨s * t, ?_⟩
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hs, map_zsmul, map_zsmul, ← ha, ht,
        smul_smul, Units.val_mul]
    · simp only [AddMonoidHom.comp_apply]
      by_cases h : ∃ j ∈ U, l j = true
      · obtain ⟨j, hj, hl⟩ := h
        rw [(hP l).2 j hj hl, map_zero, map_zero]
      · push Not at h
        obtain rfl : j = k := (Finset.mem_insert.1 hj).resolve_right fun hj => h j hj hl
        obtain ⟨s, hs⟩ := (hP l).1 fun j hj => by simpa using h j hj
        obtain ⟨t, ht⟩ := he' (update l j false) (update_self ..)
        rw [update_idem, ← hl, update_eq_self] at ht
        rw [hs, map_zsmul, map_zsmul, ht, map_zsmul, S.x_x, smul_zero, map_zero, smul_zero]

/-- A cut moves a functional that finds one value to the value with one more variable. -/
theorem IsLabelled.exists_dual_E {k : C} {T : C → Bool} (hT : T k = true) {r : A →+ ℤ}
    (hr : ∀ l, r (μ l) = if l = update T k false then 1 else 0) :
    ∃ s : ℤˣ, ∀ l, r (S.E k (μ l)) = if l = T then (s : ℤ) else 0 := by
  obtain ⟨s, hs⟩ := hμ.exists_E_of_true hT
  refine ⟨s, fun l => ?_⟩
  split_ifs with hl
  · rw [hl, hs, map_zsmul, hr, if_pos rfl, smul_eq_mul, mul_one]
  · rcases Bool.eq_false_or_eq_true (l k) with hk | hk
    · obtain ⟨t, ht⟩ := hμ.exists_E_of_true hk
      rw [ht, map_zsmul, hr, if_neg, smul_zero]
      refine fun h => hl (funext fun j => ?_)
      rcases eq_or_ne j k with rfl | hj
      · rw [hk, hT]
      · simpa [hj] using congrFun h j
    · rw [hμ.E_of_false hk, map_zero]

/-- There is a functional that finds one value among all. -/
theorem IsLabelled.exists_dual (T : C → Bool) :
    ∃ r : A →+ ℤ, ∀ l, r (μ l) = if l = T then 1 else 0 := by
  induction T using label_induction with
  | h0 =>
    obtain ⟨P, hP⟩ := hμ.exists_comp Finset.univ
    obtain ⟨s, hs⟩ := (hP fun _ => false).1 fun k _ => rfl
    refine ⟨(s : ℤ) • S.δ.comp P, fun l => ?_⟩
    rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply]
    split_ifs with hl
    · rw [hl, hs, hμ.map_false, map_zsmul, S.δ_g, smul_smul, Int.units_coe_mul_self, one_smul]
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 hl
      rw [(hP l).2 k (Finset.mem_univ k) (by simpa using hk), map_zero, smul_zero]
  | h1 T k hT ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := hμ.exists_dual_E (update_self k true T) (r := r) fun l => by
      rw [hr, update_idem, ← hT, update_eq_self]
    refine ⟨(s : ℤ) • r.comp (S.E k), fun l => ?_⟩
    rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, hs, smul_eq_mul, mul_ite,
      Int.units_coe_mul_self, mul_zero]

/-- The values are a basis. -/
theorem IsLabelled.exists_equiv :
    ∃ φ : ((C → Bool) → ℤ) ≃+ A, (fun l => φ (Pi.single l 1)) = μ := by
  choose r hr using hμ.exists_dual
  let R : A →+ (C → Bool) → ℤ := AddMonoidHom.pi r
  have hR (l) : R (μ l) = Pi.single l 1 := funext fun T =>
    (hr T l).trans ((if_congr eq_comm rfl rfl).trans (Pi.single_apply l 1 T).symm)
  have hsurj : Surjective R := fun f => ⟨∑ l, f l • μ l, by
    simp only [map_sum, map_zsmul, hR, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single]⟩
  have hinj : Injective R := by
    obtain ⟨K, π, hπ⟩ := S.exists_surjective
    have h : Injective (R.comp π).toIntLinearMap :=
      OrzechProperty.injective_of_surjective_of_injective K.subtype.toIntLinearMap _
        K.subtype_injective (hsurj.comp hπ)
    refine (injective_iff_map_eq_zero R).2 fun a ha => ?_
    obtain ⟨b, rfl⟩ := hπ a
    rw [show b = 0 from h (ha.trans (map_zero _).symm), map_zero]
  refine ⟨(AddEquiv.ofBijective R ⟨hinj, hsurj⟩).symm, funext fun l => ?_⟩
  rw [AddEquiv.symm_apply_eq]
  exact (hR l).symm

end Generators

section Basis

variable {X C A : Type*} [Fintype C] [DecidableEq C] [AddCommGroup A] {c : X → C}

/-- An additive map is given by its values on a basis. -/
theorem map_eq_sum {B : Type*} [AddCommGroup B] (φ : ((C → Bool) → ℤ) ≃+ A) (D : A →+ B) (a : A) :
    D a = ∑ l, φ.symm a l • D (φ (Pi.single l 1)) := by
  conv_lhs => rw [← φ.apply_symm_apply a, ← Finset.univ_sum_single (φ.symm a), map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_zsmul, ← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]

variable {S : PlanarEvents c A} {φ : ((C → Bool) → ℤ) ≃+ A}
  (hφ : S.IsLabelled fun l => φ (Pi.single l 1))
include hφ

/-- What a cut kills does not contain the variable of the circle. -/
theorem IsLabelled.symm_apply_eq_zero {k : C} {a : A} (ha : S.E k a = 0) {l : C → Bool}
    (hl : l k = true) : φ.symm a l = 0 := by
  obtain ⟨r, hr⟩ := hφ.exists_dual (update l k false)
  obtain ⟨s, hs⟩ := hφ.exists_dual_E hl hr
  have h := map_eq_sum φ (r.comp (S.E k)) a
  simpa [ha, hs] using h

/-- A tube to a point makes the variable of its circle from the generator. -/
theorem IsLabelled.exists_x_g (e : X) :
    ∃ s : ℤˣ, S.x e S.g = (s : ℤ) • φ (Pi.single (update (fun _ => false) (c e) true) 1) := by
  let l₁ : C → Bool := update (fun _ => false) (c e) true
  let f := φ.symm (S.x e S.g)
  have hne : (fun _ => false) ≠ l₁ := fun h => by simpa [l₁] using congrFun h (c e)
  have h0 (l : C → Bool) (hl : l ≠ (fun _ => false) ∧ l ≠ l₁) : f l = 0 := by
    obtain ⟨k, hk, hk'⟩ : ∃ k, l k = true ∧ k ≠ c e := by
      by_contra! h
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hl.1
      obtain rfl := h k (by simpa using hk)
      refine hl.2 (funext fun j => ?_)
      rcases eq_or_ne j (c e) with rfl | hj
      · simpa [l₁] using hk
      · simpa [l₁, hj] using mt (h j) hj
    refine hφ.symm_apply_eq_zero ?_ hk
    rw [S.E_x k e _ (Ne.symm hk'), ← hφ.map_false, hφ.E_of_false rfl, map_zero]
  have h1 := map_eq_sum φ (AddMonoidHom.id A) (S.x e S.g)
  rw [Fintype.sum_eq_add _ _ hne fun l hl => by rw [show φ.symm (S.x e S.g) l = 0 from h0 l hl,
    zero_smul], AddMonoidHom.id_apply, AddMonoidHom.id_apply, AddMonoidHom.id_apply,
    hφ.map_false] at h1
  have hg (n : ℤ) (hn : n • S.g = 0) : n = 0 := by simpa [S.δ_g] using congrArg S.δ hn
  have hf : f (fun _ => false) = 0 := by
    obtain ⟨t, ht⟩ := S.τ_g
    obtain ⟨e', -, he'⟩ := hφ.exists_x (c e)
    obtain ⟨s, hs⟩ := he' (fun _ => false) rfl
    have h2 : S.τ (φ (Pi.single l₁ 1)) = -(t : ℤ) • φ (Pi.single l₁ 1) := by
      rw [hs, hφ.map_false, map_zsmul, S.τ_x, ht, map_zsmul]
      module
    have h3 := S.τ_x e S.g
    rw [ht, map_zsmul, h1, map_add, map_zsmul, map_zsmul, h2, ht] at h3
    simpa using hg (2 * t * f fun _ => false) (by linear_combination (norm := module) h3)
  obtain ⟨a, ha⟩ := S.exists_E_eq (c e)
  obtain ⟨s, hs⟩ := S.E_x_E (c e) e rfl
  obtain ⟨t, ht⟩ := hφ.exists_E_of_true (k := c e) (l := l₁) (update_self ..)
  have h2 := hs a
  rw [ha, h1, show φ.symm (S.x e S.g) (fun _ => false) = 0 from hf, zero_smul, zero_add, map_zsmul,
    ht, update_idem, update_eq_self_iff.2 rfl, hφ.map_false] at h2
  have h3 := hg (f l₁ * t - s) (by linear_combination (norm := module) h2)
  refine ⟨s * t, ?_⟩
  rw [h1, show φ.symm (S.x e S.g) (fun _ => false) = 0 from hf, zero_smul, zero_add, Units.val_mul,
    show φ.symm (S.x e S.g) l₁ = s * t by
      linear_combination t * h3 - f l₁ * Int.units_coe_mul_self t]

/-- The generator generates the group over the variables. -/
theorem IsLabelled.mem_of_x_mem (N : AddSubgroup A) (hg : S.g ∈ N)
    (hx : ∀ e, ∀ a ∈ N, S.x e a ∈ N) (a : A) : a ∈ N := by
  rw [← AddMonoidHom.id_apply A a, map_eq_sum φ]
  refine sum_mem fun l _ => zsmul_mem ?_ _
  generalize hl : l = l'
  clear hl
  induction l' using label_induction with
  | h0 => exact hφ.map_false ▸ hg
  | h1 l k hl ih =>
    obtain ⟨e, -, he⟩ := hφ.exists_x k
    obtain ⟨s, hs⟩ := he l hl
    rw [AddMonoidHom.id_apply, hs]
    exact zsmul_mem (hx e _ ih) _

/-- The degree of a labelling modulo two is that of the number of variables in it. -/
theorem IsLabelled.exists_τ : ∃ s : ℤˣ, ∀ a l,
    φ.symm (S.τ a) l = s * (-1) ^ (Finset.univ.filter fun k => l k = true).card * φ.symm a l := by
  obtain ⟨s, hs⟩ := S.τ_g
  have h (l : C → Bool) : S.τ (φ (Pi.single l 1)) =
      ((s : ℤ) * (-1) ^ (Finset.univ.filter fun k => l k = true).card) • φ (Pi.single l 1) := by
    induction l using label_induction with
    | h0 => simpa [hφ.map_false] using hs
    | h1 l k hl ih =>
      obtain ⟨e, -, he⟩ := hφ.exists_x k
      obtain ⟨t, ht⟩ := he l hl
      rw [ht, map_zsmul, S.τ_x, ih, map_zsmul, filter_update_true,
        Finset.card_insert_of_notMem (by simp [hl])]
      module
  refine ⟨s, fun a l => ?_⟩
  have h1 := map_eq_sum φ (φ.symm.toAddMonoidHom.comp S.τ) a
  have h2 := congrFun h1 l
  simp only [AddMonoidHom.comp_apply, h, map_zsmul] at h2
  simpa [Finset.sum_apply, Pi.single_apply, mul_comm] using h2

/-- The parts of a homogeneous element have equal degrees modulo two. -/
theorem IsLabelled.even_card_add {a : A} {t : ℤˣ} (ha : S.τ a = (t : ℤ) • a) {l l' : C → Bool}
    (hl : φ.symm a l ≠ 0) (hl' : φ.symm a l' ≠ 0) :
    Even ((Finset.univ.filter fun k => l k = true).card +
      (Finset.univ.filter fun k => l' k = true).card) := by
  obtain ⟨s, hs⟩ := hφ.exists_τ
  have h (l) (hl : φ.symm a l ≠ 0) :
      (s : ℤ) * (-1) ^ (Finset.univ.filter fun k => l k = true).card = t :=
    mul_right_cancel₀ hl (by rw [← hs, ha, map_zsmul, Pi.smul_apply, smul_eq_mul])
  rw [← neg_one_pow_eq_one_iff_even (R := ℤ) (by decide), pow_add,
    mul_left_cancel₀ s.ne_zero ((h l hl).trans (h l' hl').symm), ← pow_add,
    Even.neg_one_pow ⟨_, rfl⟩]

end Basis

/-- The products of the variables of the points `p k` on the generator. -/
theorem exists_forall_update {X C A : Type*} [Fintype C] [DecidableEq C] [AddCommGroup A]
    {c : X → C} (S : PlanarEvents c A) (p : C → X) : ∃ μ : (C → Bool) → A,
      μ (fun _ => false) = S.g ∧ ∀ l k, l k = false → μ (update l k true) = S.x (p k) (μ l) := by
  let f : C → AddMonoid.End A := fun k => S.x (p k)
  have hf (k k') : Commute (f k) (f k') := AddMonoidHom.ext (S.x_comm (p k) (p k'))
  refine ⟨fun l => (Finset.univ.filter fun k => l k = true).noncommProd f
    (fun k _ k' _ _ => hf k k') S.g, by simp, fun l k hl => ?_⟩
  simp only [filter_update_true]
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [hl])]
  rfl

/-- **The group of a planar unlink** is free over the variables of its circles. -/
theorem exists_equiv {X C A : Type*} [Fintype C] [DecidableEq C] [AddCommGroup A]
    {c : X → C} (hc : Surjective c) (S : PlanarEvents c A) :
    ∃ φ : ((C → Bool) → ℤ) ≃+ A, φ (Pi.single (fun _ => false) 1) = S.g ∧ ∀ e, ∃ s : ℤˣ, ∀ l,
      S.x e (φ (Pi.single l 1)) =
        if l (c e) = false then (s : ℤ) • φ (Pi.single (update l (c e) true) 1) else 0 := by
  choose p hp using hc
  obtain ⟨μ, h0, h1⟩ := S.exists_forall_update p
  have hμ : S.IsLabelled μ :=
    ⟨h0, fun k => ⟨p k, hp k, fun l hl => ⟨1, by rw [h1 l k hl, Units.val_one, one_smul]⟩⟩⟩
  obtain ⟨φ, rfl⟩ := hμ.exists_equiv
  beta_reduce at h0 h1
  refine ⟨φ, h0, fun e => ?_⟩
  obtain ⟨s, hs⟩ := hμ.exists_x_g e
  have h2 (l : C → Bool) : S.x e (φ (Pi.single l 1)) =
      (s : ℤ) • S.x (p (c e)) (φ (Pi.single l 1)) := by
    induction l using label_induction with
    | h0 => rw [h0, hs, h1 _ _ rfl, h0]
    | h1 l k hl ih => rw [h1 l k hl, S.x_comm, ih, map_zsmul, S.x_comm]
  refine ⟨s, fun l => ?_⟩
  rw [h2]
  split_ifs with hl
  · rw [h1 l _ hl]
  · rw [← update_eq_self (c e) l, Bool.eq_true_of_not_eq_false hl, ← update_idem (v := false),
      h1 _ _ (update_self ..), S.x_x, smul_zero]

section Vertex

variable {P : PD} {w : Fin P.numCrossings → Fin 2} {A : Type*} [AddCommGroup A]
  {S : PlanarEvents (P.mirror.circleOf (mirrorState w)) A}
  {φ : ((P.mirror.Circle (mirrorState w) → Bool) → ℤ) ≃+ A} (hg : φ (topLabel w) = S.g)
  (hx : ∀ e, ∃ s : ℤˣ, ∀ a,
    S.x e (φ a) = (s : ℤ) • φ (circleMap w (P.mirror.circleOf _ e) a))
include hx

/-- The variables of the points on the coefficients. -/
theorem exists_symm_x (e : P.mirror.Edge) :
    ∃ s : ℤˣ, ∀ a l, φ.symm (S.x e a) l = s * if l (P.mirror.circleOf _ e) then
      φ.symm a (update l (P.mirror.circleOf _ e) false) else 0 := by
  obtain ⟨s, hs⟩ := hx e
  refine ⟨s, fun a l => ?_⟩
  have h := hs (φ.symm a)
  rw [φ.apply_symm_apply, ← map_zsmul, ← φ.symm_apply_eq] at h
  exact congrFun h l

include hg

/-- The labellings are made from the generator by the variables. -/
theorem isLabelled_single : S.IsLabelled fun l => φ (Pi.single l 1) := by
  refine ⟨hg, fun k => ?_⟩
  obtain ⟨e, rfl⟩ := P.mirror.circleOf_surjective _ k
  obtain ⟨s, hs⟩ := hx e
  exact ⟨e, rfl, fun l hl => ⟨s, by
    rw [hs, circleMap_single, if_pos hl, smul_smul, Int.units_coe_mul_self, one_smul]⟩⟩

/-- The sum of the variables of two circles on the generator is not a multiple. -/
theorem isUnit_of_eq_smul {p q : P.mirror.Edge}
    (hpq : P.mirror.circleOf (mirrorState w) p ≠ P.mirror.circleOf _ q) {s t : ℤˣ} {m : ℤ} {y : A}
    (h : (s : ℤ) • S.x p S.g + (t : ℤ) • S.x q S.g = m • y) : IsUnit m := by
  obtain ⟨s', hs⟩ := exists_symm_x hx p
  obtain ⟨t', ht⟩ := exists_symm_x hx q
  have h1 := congrFun (congrArg φ.symm h) (update (fun _ => false) (P.mirror.circleOf _ p) true)
  simp only [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, hs, ht, ← hg, φ.symm_apply_apply,
    topLabel, smul_eq_mul, update_self, update_idem, update_eq_self, Pi.single_eq_same] at h1
  simp only [update_apply, Ne.symm hpq, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
    add_zero] at h1
  exact isUnit_of_mul_isUnit_left (h1 ▸ s.isUnit.mul s'.isUnit)

/-- The variables of two circles do not kill the generator. -/
theorem x_x_g_ne_zero {p q : P.mirror.Edge}
    (hpq : P.mirror.circleOf (mirrorState w) p ≠ P.mirror.circleOf _ q) :
    S.x p (S.x q S.g) ≠ 0 := by
  obtain ⟨s, hs⟩ := hx p
  obtain ⟨t, ht⟩ := hx q
  rw [← hg, topLabel, ht, circleMap_single, if_pos rfl, map_zsmul, hs, circleMap_single,
    if_pos (update_of_ne hpq ..)]
  simp

end Vertex

end PlanarEvents

variable {P : PD} {M : (Fin P.numCrossings → Fin 2) → Type} [∀ v, AddCommGroup (M v)]

/-- The saddle `F` at the crossing `i` between planar unlinks, with the saddle back `G`. -/
structure IsSaddleEvent (S : ∀ v, PlanarEvents (P.mirror.circleOf (mirrorState v)) (M v))
    (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings)
    (F : M (update u i 1) →+ M u) (G : M u →+ M (update u i 1)) : Prop where
  map_x (e a) : F ((S _).x e a) = (S u).x e (F a)
  map_E (e) : P.mirror.circleOf (mirrorState (update u i 1)) e ≠ circleAt _ (i, 0) →
    P.mirror.circleOf (mirrorState (update u i 1)) e ≠ circleAt _ (i, 2) → ∃ s : ℤˣ, ∀ a,
      F ((S _).E (P.mirror.circleOf _ e) a) = (s : ℤ) • (S u).E (P.mirror.circleOf _ e) (F a)
  map_τ : ∃ s : ℤˣ, ∀ a, F ((S _).τ a) = (s : ℤ) • (S u).τ (F a)
  back_map : ∃ s t : ℤˣ, ∀ a, G (F a) =
    (s : ℤ) • (S _).x (P.mirror.edgeOf (i, 0)) a + (t : ℤ) • (S _).x (P.mirror.edgeOf (i, 2)) a
  map_back : ∃ s t : ℤˣ, ∀ a, F (G a) =
    (s : ℤ) • (S u).x (P.mirror.edgeOf (i, 0)) a + (t : ℤ) • (S u).x (P.mirror.edgeOf (i, 2)) a

section Saddle

variable {S : ∀ v, PlanarEvents (P.mirror.circleOf (mirrorState v)) (M v)}
  {u : Fin P.numCrossings → Fin 2} {i : Fin P.numCrossings} (hi : u i = 0)
  {F : M (update u i 1) →+ M u} {G : M u →+ M (update u i 1)} (h : IsSaddleEvent S u i F G)
  {φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v}
  (hg : ∀ v, φ v (topLabel v) = (S v).g)
  (hx : ∀ v e, ∃ s : ℤˣ, ∀ a,
    (S v).x e (φ v a) = (s : ℤ) • φ v (circleMap v (P.mirror.circleOf _ e) a))
include hi h hg hx

/-- The variable at the crossing does not kill the value of the saddle on the generator. -/
theorem IsSaddleEvent.x_map_g_ne_zero : (S u).x (P.mirror.edgeOf (i, 0)) (F (S _).g) ≠ 0 := by
  intro h0
  by_cases hpq : P.mirror.circleOf (mirrorState (update u i 1)) (P.mirror.edgeOf (i, 0)) =
      P.mirror.circleOf _ (P.mirror.edgeOf (i, 2))
  · have h1 (y) : (S u).x (P.mirror.edgeOf (i, 0)) (F y) = 0 :=
      (PlanarEvents.isLabelled_single (hg _) (hx _)).mem_of_x_mem
        (((S u).x _).comp F).ker h0 (fun e a (ha : (S u).x _ (F a) = 0) => by
          rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, h.map_x, (S u).x_comm, ha, map_zero]) y
    obtain ⟨s, t, hst⟩ := h.map_back
    have h2 := h1 (G (S u).g)
    rw [hst, map_add, map_zsmul, map_zsmul, (S u).x_x, smul_zero, zero_add, ← Units.smul_def,
      smul_eq_zero_iff_eq] at h2
    exact PlanarEvents.x_x_g_ne_zero (hg u) (hx u)
      ((mergeOrSplit_mirrorState hi rfl).split hpq).1 h2
  · obtain ⟨s, t, hst⟩ := h.back_map
    have h2 := hst ((S _).x (P.mirror.edgeOf (i, 0)) (S _).g)
    rw [h.map_x, h0, map_zero, (S _).x_x, smul_zero, zero_add, eq_comm, ← Units.smul_def,
      smul_eq_zero_iff_eq] at h2
    exact PlanarEvents.x_x_g_ne_zero (hg _) (hx _) (Ne.symm hpq) h2

/-- The value of the saddle on the generator has no variables of circles off the crossing. -/
theorem IsSaddleEvent.symm_map_g_eq_zero {e : P.mirror.Edge}
    (h0 : P.mirror.circleOf (mirrorState u) e ≠ P.mirror.circleOf _ (P.mirror.edgeOf (i, 0)))
    (h2 : P.mirror.circleOf (mirrorState u) e ≠ P.mirror.circleOf _ (P.mirror.edgeOf (i, 2)))
    {l : P.mirror.Circle (mirrorState u) → Bool} (hl : l (P.mirror.circleOf _ e) = true) :
    (φ u).symm (F (S _).g) l = 0 := by
  have h1 : P.mirror.circleOf (mirrorState (update u i 1)) e ≠ circleAt _ (i, 0) ∧
      P.mirror.circleOf (mirrorState (update u i 1)) e ≠ circleAt _ (i, 2) := by
    rcases mergeOrSplit_mirrorState hi rfl with h' | h'
    · exact ⟨fun h1 => h0 (h'.of_fine_eq h1), fun h1 => h2 (h'.of_fine_eq h1)⟩
    · have h1 := mt (h'.coarse_eq_iff e).1 (not_or.2 ⟨h0, h2⟩)
      exact ⟨h1, fun h3 => h1 (h3.trans h'.2.1.symm)⟩
  obtain ⟨s, hs⟩ := h.map_E e h1.1 h1.2
  obtain ⟨a, ha⟩ := (S (update u i 1)).exists_E_eq (P.mirror.circleOf _ e)
  have h3 := hs (S _).g
  rw [← ha, (S _).E_E, map_zero, eq_comm, ← Units.smul_def, smul_eq_zero_iff_eq, ha] at h3
  exact (PlanarEvents.isLabelled_single (hg u) (hx u)).symm_apply_eq_zero h3 hl

/-- A split does not take the generator to a multiple of the generator. -/
theorem IsSaddleEvent.symm_map_g_false_eq_zero
    (hpq : P.mirror.circleOf (mirrorState (update u i 1)) (P.mirror.edgeOf (i, 0)) =
      P.mirror.circleOf _ (P.mirror.edgeOf (i, 2))) :
    (φ u).symm (F (S _).g) (fun _ => false) = 0 := by
  obtain ⟨s, hs⟩ := hx (update u i 1) (P.mirror.edgeOf (i, 0))
  obtain ⟨t, ht⟩ := hx (update u i 1) (P.mirror.edgeOf (i, 2))
  obtain ⟨s', hs'⟩ := PlanarEvents.exists_symm_x (hx u) (P.mirror.edgeOf (i, 0))
  obtain ⟨t', ht'⟩ := PlanarEvents.exists_symm_x (hx u) (P.mirror.edgeOf (i, 2))
  have h1 : (t : ℤ) • (S u).x (P.mirror.edgeOf (i, 0)) (F (S _).g) =
      (s : ℤ) • (S u).x (P.mirror.edgeOf (i, 2)) (F (S _).g) := by
    rw [← h.map_x, ← h.map_x, ← hg, hs, ht, hpq, map_zsmul, map_zsmul, smul_comm]
  have h2 := congrFun (congrArg (φ u).symm h1)
    (update (fun _ => false) (P.mirror.circleOf _ (P.mirror.edgeOf (i, 0))) true)
  rw [map_zsmul, map_zsmul, Pi.smul_apply, Pi.smul_apply, hs', ht', if_pos (update_self ..),
    if_neg, update_idem, update_eq_self_iff.2 rfl] at h2
  · simpa using h2
  · rw [update_of_ne (Ne.symm ((mergeOrSplit_mirrorState hi rfl).split hpq).1)]
    simp

/-- **Saddles between planar unlinks** have Khovanov's degree on the generator and a value that is
not a multiple. -/
theorem IsSaddleEvent.degree :
    (∀ l, (φ u).symm (F (φ _ (topLabel _))) l ≠ 0 →
      2 * (Finset.univ.filter fun C => l C = true).card +
        Fintype.card (P.mirror.Circle (mirrorState (update u i 1))) =
          Fintype.card (P.mirror.Circle (mirrorState u)) + 1) ∧
      ∃ z, ∀ (m : ℤ) (y : M u), F z = m • y → IsUnit m := by
  have hms := mergeOrSplit_mirrorState (P := P) hi rfl
  have hF : ∃ t : ℤˣ, (S u).τ (F (S _).g) = (t : ℤ) • F (S _).g := by
    obtain ⟨s, hs⟩ := h.map_τ
    obtain ⟨t, ht⟩ := (S (update u i 1)).τ_g
    have h1 := hs (S _).g
    rw [ht, map_zsmul] at h1
    refine ⟨s * t, ?_⟩
    rw [Units.val_mul, mul_smul, h1, smul_smul, Int.units_coe_mul_self, one_smul]
  obtain ⟨t, ht⟩ := hF
  obtain ⟨l₀, h0, h0'⟩ : ∃ l, (φ u).symm (F (S _).g) l ≠ 0 ∧ l (circleAt _ (i, 0)) = false := by
    by_contra! h'
    obtain ⟨s, hs⟩ := PlanarEvents.exists_symm_x (hx u) (P.mirror.edgeOf (i, 0))
    refine h.x_map_g_ne_zero hi hg hx ((φ u).symm.injective (funext fun l => ?_))
    rw [hs, map_zero, Pi.zero_apply, mul_ite, mul_zero]
    refine ite_eq_right_iff.2 fun hl => mul_eq_zero_of_right _ (by_contra fun h0 => ?_)
    exact h' _ h0 (update_self ..)
  have hsub (l) (hl : (φ u).symm (F (S _).g) l ≠ 0) :
      (Finset.univ.filter fun C => l C = true) ⊆ {P.mirror.circleOf _ (P.mirror.edgeOf (i, 0)),
        P.mirror.circleOf _ (P.mirror.edgeOf (i, 2))} := by
    intro C hC
    obtain ⟨e, rfl⟩ := P.mirror.circleOf_surjective _ C
    by_contra h'
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h'
    exact hl (h.symm_map_g_eq_zero hi hg hx h'.1 h'.2 (Finset.mem_filter.1 hC).2)
  have heven (l) (hl : (φ u).symm (F (S _).g) l ≠ 0) :=
    (PlanarEvents.isLabelled_single (hg u) (hx u)).even_card_add ht h0 hl
  have hsub₀ := (Finset.subset_insert_iff_of_notMem (by
    rw [Finset.mem_filter, not_and, Bool.not_eq_true]; exact fun _ => h0')).1 (hsub l₀ h0)
  rw [hg]
  by_cases hpq : P.mirror.circleOf (mirrorState (update u i 1)) (P.mirror.edgeOf (i, 0)) =
      P.mirror.circleOf _ (P.mirror.edgeOf (i, 2))
  · refine ⟨fun l hl => ?_, G (S u).g, fun m y hm => ?_⟩
    · have h1 := KhovanovOdd.card_circles_of_refines (hms.split hpq)
        (P.mirror.circleOf_surjective _) (P.mirror.circleOf_surjective _)
      have h2 := (Finset.card_le_card (hsub l hl)).trans Finset.card_le_two
      obtain ⟨n, hn⟩ := heven l hl
      rcases Finset.subset_singleton_iff.1 hsub₀ with h3 | h3
      · obtain rfl : l₀ = fun _ => false := funext fun C =>
          Bool.eq_false_of_not_eq_true (Finset.filter_eq_empty_iff.1 h3 (Finset.mem_univ C))
        exact absurd (h.symm_map_g_false_eq_zero hi hg hx hpq) h0
      · rw [h3, Finset.card_singleton] at hn
        omega
    · obtain ⟨s, t, hst⟩ := h.map_back
      exact PlanarEvents.isUnit_of_eq_smul (hg u) (hx u) (hms.split hpq).1 ((hst _).symm.trans hm)
  · refine ⟨fun l hl => ?_, (S _).g, fun m y hm => ?_⟩
    · have h1 := KhovanovOdd.card_circles_of_refines (hms.merge hpq)
        (P.mirror.circleOf_surjective _) (P.mirror.circleOf_surjective _)
      have h2 := Finset.card_le_card (hsub l hl)
      obtain ⟨n, hn⟩ := heven l hl
      have h3 := (hms.merge hpq).2.1
      rw [h3, Finset.pair_eq_singleton, Finset.card_singleton] at h2
      rcases Finset.subset_singleton_iff.1 hsub₀ with h4 | h4
      · rw [h4, Finset.card_empty] at hn
        omega
      · have h5 := Finset.mem_filter.1 (h4.symm ▸ Finset.mem_singleton_self _)
        exact absurd (h0'.symm.trans ((congrArg l₀ h3).trans h5.2)) Bool.false_ne_true
    · obtain ⟨s, t, hst⟩ := h.back_map
      exact PlanarEvents.isUnit_of_eq_smul (hg _) (hx _) hpq (y := G y) (by
        rw [← hst, hm, map_zsmul])

end Saddle

/-- A map with a map back that gives the variable of one circle is onto, and kills the multiples of
this variable, if the ranks fit. -/
theorem surjective_of_comp {C A A' : Type*} [Fintype C] [DecidableEq C] [AddCommGroup A]
    [AddCommGroup A'] (ψ : ((C → Bool) → ℤ) ≃+ A) (k : C) (μ : A →+ A') (μ' : A' →+ A)
    (h : ∃ s : ℤˣ, ∀ l, μ' (μ (ψ (Pi.single l 1))) =
      if l k = false then (s : ℤ) • ψ (Pi.single (update l k true) 1) else 0)
    (φ : ({l : C → Bool // l k = false} → ℤ) ≃+ A') :
    Surjective μ ∧ ∀ l : C → Bool, l k = true → μ (ψ (Pi.single l 1)) = 0 := by
  obtain ⟨s, hs⟩ := h
  let ρ : A' →+ {l : C → Bool // l k = false} → ℤ := (s : ℤ) • AddMonoidHom.pi fun l =>
    ((Pi.evalAddMonoidHom _ (update l.1 k true)).comp ψ.symm.toAddMonoidHom).comp μ'
  have hρ₀ (a) (l) : ρ a l = s * ψ.symm (μ' a) (update l.1 k true) := rfl
  have hρ (l : {l : C → Bool // l k = false}) : ρ (μ (ψ (Pi.single l.1 1))) = Pi.single l 1 := by
    funext l'
    rw [hρ₀, hs, if_pos l.2, map_zsmul, ψ.symm_apply_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      Int.units_coe_mul_self, one_mul, Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun h => Subtype.ext (funext fun j => ?_), fun h => h ▸ rfl⟩ rfl rfl
    rcases eq_or_ne j k with rfl | hj
    · rw [l.2, l'.2]
    · simpa [hj] using congrFun h j
  have hsurj : Surjective fun a => ρ (μ a) := fun f => ⟨∑ l, f l • ψ (Pi.single l.1 1), by
    simp only [map_sum, map_zsmul, hρ, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single]⟩
  have hinj : Injective ρ.toIntLinearMap :=
    OrzechProperty.injective_of_surjective_of_injective φ.symm.toAddMonoidHom.toIntLinearMap _
      φ.symm.injective hsurj.of_comp
  refine ⟨fun y => (hsurj (ρ y)).imp fun a ha => hinj ha, fun l hl => hinj ?_⟩
  refine (funext fun l' => ?_ : ρ _ = 0).trans (map_zero _).symm
  rw [hρ₀, hs, if_neg (by simp [hl]), map_zero, Pi.zero_apply, mul_zero, Pi.zero_apply]

end FurtherProofs.SingularCube
