import Canon.Lemmas.DerivedGeometry.Cells.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Extensions by finitely many cells

An extension of a connective commutative dg algebra by cells agrees with it below the degrees of the
cells, and is an algebra of finite type if the given algebra is one and the cells are finitely many.

* `FurtherNotions.LocallyFiniteType.exists_incl_eq`: low degrees.
* `FurtherNotions.LocallyFiniteType.finiteType_total`: finite type.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry DerivedGeometry.CellExtension

noncomputable section

namespace FurtherNotions.LocallyFiniteType

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)

/-- The base of an extension embeds. -/
theorem incl_injective : Function.Injective E.incl.hom.toAlgHom := fun a b h => by
  let e : FreeExtension.Exponent E.degree := ⟨0, fun _ _ => Nat.zero_le _⟩
  exact (FreeExtension.coeff_monomial_self e a).symm.trans
    ((congrArg (FreeExtension.coeff e) h).trans (FreeExtension.coeff_monomial_self e b))

variable (hneg : ∀ i : ℤ, i < 0 → ∀ a ∈ B.obj.deg i, a = 0)

include hneg in
/-- Below the degrees of the cells the extension is the base. -/
theorem exists_incl_eq {m : ℕ} (hE : ∀ p, m ≤ E.degree p) {j : ℤ} (hj : j < m)
    {x : E.total.obj.carrier} (hx : x ∈ E.total.obj.deg j) :
    ∃ b ∈ B.obj.deg j, E.incl.hom.toAlgHom b = x := by
  refine deg_induction E hneg (C := fun x => ∃ b ∈ B.obj.deg j, E.incl.hom.toAlgHom b = x) hx
    ⟨0, zero_mem _, map_zero _⟩ ?_ fun e a ha he => ?_
  · rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨b + c, add_mem hb hc, map_add _ _ _⟩
  · obtain rfl : e = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have := he i hi
      have := hE i
      omega
    exact ⟨a, by simpa using ha, rfl⟩

include hneg in
/-- Finitely many cells keep an algebra of finite type. -/
theorem finiteType_total [Finite E.Index] (h : Algebra.FiniteType k B.obj.carrier) :
    Algebra.FiniteType k E.total.obj.carrier := by
  classical
  obtain ⟨t, ht⟩ := h.out
  let G : Set E.total.obj.carrier :=
    E.incl.hom.toAlgHom '' (t : Set B.obj.carrier) ∪ Set.range E.gen
  refine ⟨Subalgebra.fg_def.2 ⟨G, (t.finite_toSet.image _).union (Set.finite_range _),
    eq_top_iff.2 fun x _ => ?_⟩⟩
  have hB : ∀ a, E.incl.hom.toAlgHom a ∈ Algebra.adjoin k G := fun a => by
    have h := Algebra.adjoin_mono (R := k) (Set.subset_union_left (s := E.incl.hom.toAlgHom ''
      (t : Set B.obj.carrier)) (t := Set.range E.gen))
    rw [← AlgHom.map_adjoin, ht] at h
    exact h ⟨a, trivial, rfl⟩
  rw [← sum_support_decompose E.total.obj.deg x]
  exact sum_mem fun i _ => mem_of_mem_deg E hneg _ hB
    (fun p _ => Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)) (decompose E.total.obj.deg x i).2

end FurtherNotions.LocallyFiniteType
