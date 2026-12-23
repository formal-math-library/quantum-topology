/-
Characters with values `±1` and functions of multisets of group elements.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Characters with values `±1`

An element of a group `G` on which every homomorphism `G →* ℤˣ` is trivial is a product of
squares; more precisely it belongs to every normal subgroup which contains the squares
(`Subgroup.mem_of_forall_monoidHom_units_eq_one`): the quotient by such a subgroup is a vector
space over the field with two elements, and a nonzero vector is detected by a linear form.

A function `F` of multisets of elements of `G` which does not change when two elements are
replaced by their product, when a product `g * h` is replaced by `g * h⁻¹`, and when `1` is
added, therefore takes the same value on two multisets on which all homomorphisms `G →* ℤˣ`
have the same product (`Multiset.apply_eq_of_forall_monoidHom_units`).  This is how a function of
framed links in a three-manifold which is shared by the three links of every skein triple is
seen to depend only on the homology class of the link with coefficients modulo two.
-/

open Function

variable {G : Type*} [Group G]

/-- **Characters with values `±1` detect the elements outside a normal subgroup containing the
squares.**  If `N` is a normal subgroup of `G` which contains the square of every element, and
every homomorphism from `G` to the signs `ℤˣ` is trivial on `q`, then `q` belongs to `N`. -/
theorem Subgroup.mem_of_forall_monoidHom_units_eq_one (N : Subgroup G) [N.Normal]
    (hN : ∀ g : G, g * g ∈ N) {q : G} (hq : ∀ α : G →* ℤˣ, α q = 1) : q ∈ N := by
  by_contra hqN
  have hQ : ∀ a : G ⧸ N, a * a = 1 := fun a => by
    induction a using QuotientGroup.induction_on with
    | H g => exact (QuotientGroup.eq_one_iff (g * g)).2 (hN g)
  have hinv : ∀ a : G ⧸ N, a⁻¹ = a := fun a => inv_eq_of_mul_eq_one_left (hQ a)
  let _ : CommGroup (G ⧸ N) :=
    { (inferInstance : Group (G ⧸ N)) with
      mul_comm := fun a b => by
        have h := hinv (a * b)
        rw [mul_inv_rev, hinv a, hinv b] at h
        exact h.symm }
  have h2 : ∀ a : Additive (G ⧸ N), 2 • a = 0 := fun a => by
    rw [two_nsmul]
    exact congrArg Additive.ofMul (hQ a.toMul)
  have h2' : ∀ a : Additive ℤˣ, 2 • a = 0 := fun a => by
    rw [two_nsmul]
    exact congrArg Additive.ofMul (Int.units_mul_self a.toMul)
  let _ : Module (ZMod 2) (Additive (G ⧸ N)) := AddCommGroup.zmodModule h2
  let _ : Module (ZMod 2) (Additive ℤˣ) := AddCommGroup.zmodModule h2'
  have hne : Additive.ofMul (QuotientGroup.mk q : G ⧸ N) ≠ 0 := fun h =>
    hqN ((QuotientGroup.eq_one_iff q).1 (congrArg Additive.toMul h))
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hne
  let α : G →* ℤˣ :=
    (MonoidHom.toAdditive.symm
      ((LinearMap.toSpanSingleton (ZMod 2) (Additive ℤˣ) (Additive.ofMul (-1))).comp
        f).toAddMonoidHom).comp (QuotientGroup.mk' N)
  have hα : α q = -1 := by
    show ((f (Additive.ofMul (QuotientGroup.mk q : G ⧸ N))) • Additive.ofMul (-1 : ℤˣ)).toMul = -1
    rw [hf]
    exact congrArg Additive.toMul (one_smul (ZMod 2) (Additive.ofMul (-1 : ℤˣ)))
  have h := hq α
  rw [hα] at h
  exact absurd h (by decide)

/-- **Functions of multisets of group elements shared by the states of a crossing.**  Let `F` be
a function of multisets of elements of a group `G` such that `F (g, h, s) = F (g * h, s)`,
`F (g * h, s) = F (g * h⁻¹, s)` and `F (1, s) = F s`.  If every homomorphism from `G` to the
signs `ℤˣ` has the same product over the multisets `s` and `s'`, then `F s = F s'`. -/
theorem Multiset.apply_eq_of_forall_monoidHom_units {X : Type*} (F : Multiset G → X)
    (hmul : ∀ g h s, F (g ::ₘ h ::ₘ s) = F ((g * h) ::ₘ s))
    (hinv : ∀ g h s, F ((g * h) ::ₘ s) = F ((g * h⁻¹) ::ₘ s)) (hone : ∀ s, F (1 ::ₘ s) = F s)
    {s s' : Multiset G} (h : ∀ α : G →* ℤˣ, (s.map α).prod = (s'.map α).prod) : F s = F s' := by
  -- the value on a single element
  have hcons : ∀ (l : List G) (g : G), F (g ::ₘ (l : Multiset G)) = F {g * l.prod} := by
    intro l
    induction l with
    | nil => intro g; simp
    | cons a t ih =>
      intro g
      rw [← Multiset.cons_coe, hmul, ih, List.prod_cons, mul_assoc]
  have hlist : ∀ l : List G, F (l : Multiset G) = F {l.prod} := by
    intro l
    cases l with
    | nil =>
      rw [List.prod_nil, Multiset.coe_nil, ← hone 0]
      rfl
    | cons a t => rw [← Multiset.cons_coe, hcons, List.prod_cons]
  have hcomm : ∀ g k : G, F {g * k} = F {k * g} := fun g k => by
    have h1 := hmul g k 0
    have h2 := hmul k g 0
    rw [Multiset.cons_swap] at h2
    exact h1.symm.trans h2
  have hinv' : ∀ g k : G, F {g * k} = F {g * k⁻¹} := fun g k => hinv g k 0
  -- the elements which do not change the value
  let N : Subgroup G :=
    { carrier := {n | ∀ g, F {g * n} = F {g}}
      mul_mem' := fun {n m} hn hm g => by rw [← mul_assoc, hm, hn]
      one_mem' := fun g => by rw [mul_one]
      inv_mem' := fun {n} hn g => by rw [← hn (g * n⁻¹), inv_mul_cancel_right] }
  have hnormal : N.Normal := ⟨fun n hn k g => by
    show F {g * (k * n * k⁻¹)} = F {g}
    have e : g * (k * n * k⁻¹) = (g * k * n) * k⁻¹ := by group
    rw [e, hcomm, ← mul_assoc, ← mul_assoc, hn, hcomm, mul_inv_cancel_left]⟩
  have hsq : ∀ k : G, k * k ∈ N := fun k g => by
    show F {g * (k * k)} = F {g}
    rw [← mul_assoc, hinv', mul_inv_cancel_right]
  -- the two products differ by an element of `N`
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  obtain ⟨l', rfl⟩ := Quotient.exists_rep s'
  have hmem : l.prod⁻¹ * l'.prod ∈ N := by
    refine N.mem_of_forall_monoidHom_units_eq_one hsq fun α => ?_
    have hα := h α
    simp only [Multiset.quot_mk_to_coe, Multiset.map_coe, Multiset.prod_coe,
      ← map_list_prod] at hα
    rw [map_mul, map_inv, hα, inv_mul_cancel]
  show F (l : Multiset G) = F (l' : Multiset G)
  rw [hlist, hlist, ← hmem l.prod, mul_inv_cancel_left]
