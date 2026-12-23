/-
The morphisms of a Kauffman quotient are the tangles modulo the negligible combinations.
-/
import Canon.Lemmas.BMW.ClosedTangles
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleClosure

/-!
# Framed tangles modulo negligible combinations

A combination of framed tangles from `m` to `n` points is negligible if its composites with the
tangles from `n` to `m` points have closures whose value by Kauffman's relations is zero.  In a
Kauffman quotient the morphisms between powers of the generator are the combinations of framed
tangles modulo the negligible ones.

## Main definitions

* `FurtherNotions.FramedTangleAlgebra.negligible`: the negligible combinations.

## Main results

* `FurtherNotions.FramedTangleAlgebra.algebraMap_bijective`: the value of a tangle without ends is a
  scalar, and different scalars stay different.
* `TubaWenzl.IsKauffmanQuotient.exists_quotient_negligible_equiv`: the morphisms of a Kauffman
  quotient.
-/

open BraidRep (tensorPow)
open CategoryTheory MonoidalCategory
open FurtherNotions FurtherNotions.UndirectedTangle

noncomputable section

namespace FurtherNotions.FramedTangleAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- The combinations of framed tangles whose composites with the tangles back have closures of the
value zero. -/
def negligible (m n : ℕ) : Submodule R (UndirectedTangle m n →₀ R) :=
  ⨅ y : UndirectedTangle n m, LinearMap.ker
    (Finsupp.linearCombination R fun x => mk lam δ z (closure (comp x y)))

variable {lam δ z} in
/-- Kauffman's relations make each combination of tangles without ends a multiple of the empty
one, in exactly one way. -/
theorem algebraMap_bijective (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1)) :
    Function.Bijective (algebraMap R (FramedTangleAlgebra R lam δ z 0)) := by
  have hb := (diagramEquiv lam δ z).symm.bijective.comp
    (KauffmanTangleAlgebra.algebraMap_bijective h)
  rwa [show ⇑(diagramEquiv lam δ z).symm ∘ algebraMap R _ = algebraMap R _ from
    funext (diagramEquiv lam δ z).symm.commutes] at hb

end FurtherNotions.FramedTangleAlgebra

namespace TubaWenzl

open FurtherNotions.FramedTangleAlgebra (negligible)

universe w v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] {V : D}
  {k : Type w} [Field k] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D]

/-- **The morphisms of a Kauffman quotient** between powers of its generator are the combinations of
framed tangles modulo the negligible ones. -/
theorem IsKauffmanQuotient.exists_quotient_negligible_equiv {z d : k} {r : kˣ}
    (h : IsKauffmanQuotient k V z r d) :
    Function.Bijective (algebraMap k (FramedTangleAlgebra k r d (-z) 0)) ∧
    ∃ p : ExactPairing V V, p.coevaluation' ≫ (β_ V V).hom = (r⁻¹ : k) • p.coevaluation' ∧
      ∀ m n : ℕ, ∃ e : ((UndirectedTangle m n →₀ k) ⧸ negligible r d (-z) m n) ≃ₗ[k]
          (tensorPow V m ⟶ tensorPow V n),
        ∀ x, e (Submodule.Quotient.mk (Finsupp.single x 1)) = framedValue p x := by
  obtain ⟨p, hz, hk, -, hl, hspan⟩ := h.exists_pairing_span
  obtain ⟨Φ, hΦ⟩ := exists_algHom_framedValue hk hz hl 0
  have hb : Function.Bijective (algebraMap k (FramedTangleAlgebra k r d (-z) 0)) :=
    FramedTangleAlgebra.algebraMap_bijective (by
      rw [Units.val_inv_eq_inv_val, neg_mul, ← h.loop_relation, neg_sub])
  have : Nontrivial (End (tensorPow V 0)) :=
    Module.nontrivial_of_finrank_pos (R := k) (h.finrank_unit ▸ one_pos)
  have hi : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := hb.2 x
    rw [AlgHom.commutes, map_eq_zero] at hx
    rw [hx, map_zero]
  refine ⟨hb, p, hk, fun m n => ?_⟩
  let L := Finsupp.linearCombination k (framedValue p : UndirectedTangle m n → _)
  have hL : ∀ (a : UndirectedTangle m n →₀ k) (y : UndirectedTangle n m),
      Φ (Finsupp.linearCombination k
        (fun x => FramedTangleAlgebra.mk r d (-z) (closure (comp x y))) a) =
        powTrace k p m (L a ≫ framedValue p y) := fun a y => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, Preadditive.add_comp]
    | single x c =>
      simp only [Finsupp.linearCombination_single, map_smul, L, hΦ, Linear.smul_comp]
      rw [framedValue_closure hk, framedValue_comp hk]
  have hker : negligible r d (-z) m n = LinearMap.ker L := by
    ext a
    simp only [negligible, Submodule.mem_iInf, LinearMap.mem_ker]
    refine ⟨fun ha => eq_zero_of_powTrace hspan h.nondegenerate _ fun g hg => ?_, fun ha y => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hg.exists_tangleValue_eq
      rw [← framedValue_ofRows hk hw, ← hL, ha, map_zero]
    · exact hi (by rw [hL, ha, Limits.zero_comp, map_zero, map_zero])
  have hsur : LinearMap.range L = ⊤ := by
    rw [Finsupp.range_linearCombination, ← top_le_iff, ← hspan m n]
    refine Submodule.span_mono fun f hf => ?_
    obtain ⟨w, hw, rfl⟩ := hf.exists_tangleValue_eq
    exact ⟨_, framedValue_ofRows hk hw⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans
    (L.quotKerEquivOfSurjective (LinearMap.range_eq_top.1 hsur)), fun x => ?_⟩
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

end TubaWenzl
