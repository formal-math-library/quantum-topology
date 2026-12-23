/-
The complexes of regions of levels are subquotients of the full knot complex.
-/
import Canon.KnotFloer.MappingCone
import Mathlib.Order.UpperLower.Closure

/-!
# The complexes `C{S}` as subquotients

Let `S` be a convex set of levels.  In the full knot complex the basis elements with levels at most
those of `S` span a subcomplex, and so do those of them with levels outside `S`.  The complex `C{S}`
is the quotient.

## Main results

* `KnotFloer.map_levelChains_le`
* `KnotFloer.exists_region_quotient`
-/

open Finsupp Function

noncomputable section

namespace KnotFloer

variable {G : Type*} (C : KnotComplex G)

/-- The chains of the full knot complex on the basis elements with levels in `T`. -/
abbrev levelChains (T : Set (ℤ × ℤ)) : Submodule (ZMod 2) (G × ℤ →₀ ZMod 2) :=
  supported (ZMod 2) (ZMod 2) (regionBasis C.alexander T)

/-- Sets of levels that are closed downwards give subcomplexes over `F₂[U]`. -/
theorem map_levelChains_le {T : Set (ℤ × ℤ)} (hT : IsLowerSet T) :
    (levelChains C T).map (infinityDifferential C.differential) ≤ levelChains C T ∧
      (levelChains C T).map (infinityShift G 1) ≤ levelChains C T := by
  have key (f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (hf : ∀ p q, f (single p 1) q ≠ 0 →
      (q.2, q.2 + C.alexander q.1) ≤ (p.2, p.2 + C.alexander p.1)) :
      (levelChains C T).map f ≤ levelChains C T := by
    rw [levelChains, supported_eq_span_single, Submodule.map_span_le]
    rintro _ ⟨p, hp, rfl⟩
    rw [← supported_eq_span_single, mem_supported']
    exact fun q hq => not_not.1 fun h => hq (hT (hf p q h) hp)
  exact ⟨key _ fun p q h => (C.mem_support_infinityDifferential (mem_support_iff.2 h)).1,
    key _ fun p q h => level_le_of_infinityShift_ne_zero C.alexander h⟩

/-- **The complex `C{S}` is a subquotient of the full complex**: the quotient of the subcomplex of
the levels that are at most those of `S` by the subcomplex of those of them outside `S`, with the
differential and the variable `U` of the full complex. -/
theorem exists_region_quotient {S : Set (ℤ × ℤ)} (hS : S.OrdConnected) :
    IsLowerSet ((lowerClosure S : Set (ℤ × ℤ)) \ S) ∧
    ∃ π : levelChains C (lowerClosure S) →ₗ[ZMod 2] (region C S hS).Chain, Surjective π ∧
      (∀ v, π v = 0 ↔ v.1 ∈ levelChains C (lowerClosure S \ S)) ∧
      (∀ v w, w.1 = infinityDifferential C.differential v.1 →
        π w = (region C S hS).differential (π v)) ∧
      (∀ v w, w.1 = infinityShift G 1 v.1 → π w = (region C S hS).U (π v)) ∧
      ∀ v q, π v q = v.1 q.1 := by
  classical
  set P := regionBasis C.alexander S
  have h0 : IsLowerSet ((lowerClosure S : Set (ℤ × ℤ)) \ S) := fun x y hyx hx =>
    ⟨(lowerClosure S).lower hyx hx.1, fun hy => hx.2 <| by
      obtain ⟨s, hs, hxs⟩ := hx.1
      exact hS.out hy hs ⟨hyx, hxs⟩⟩
  have key (f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (hf : ∀ p q, f (single p 1) q ≠ 0 →
      (q.2, q.2 + C.alexander q.1) ≤ (p.2, p.2 + C.alexander p.1)) (v)
      (hv : v ∈ levelChains C (lowerClosure S)) :
      lsubtypeDomain (R := ZMod 2) P (f v) =
        projection f P P (lsubtypeDomain (R := ZMod 2) P v) := by
    rw [levelChains, supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p, hp, rfl⟩ := hv
      refine Finsupp.ext fun q => ?_
      by_cases hpP : p ∈ P
      · have h1 : lsubtypeDomain (R := ZMod 2) P (single p (1 : ZMod 2)) = single ⟨p, hpP⟩ 1 :=
          Finsupp.ext fun r => single_apply_left Subtype.val_injective ⟨p, hpP⟩ r 1
        rw [h1, projection_apply_single]
        rfl
      · have h1 : lsubtypeDomain (R := ZMod 2) P (single p (1 : ZMod 2)) = 0 :=
          Finsupp.ext fun r => single_eq_of_ne fun h : r.1 = p => hpP (h ▸ r.2)
        rw [h1, map_zero]
        exact not_not.1 fun h => (h0 (hf p q.1 h) ⟨hp, hpP⟩).2 q.2
    | zero => simp
    | add v w _ _ hv hw => simp only [map_add, hv, hw]
    | smul c v _ hv => simp only [map_smul, hv]
  refine ⟨h0, lsubtypeDomain P ∘ₗ Submodule.subtype _, fun v => ?_, fun v => ?_, fun v w hw => ?_,
    fun v w hw => ?_, fun _ _ => rfl⟩
  · refine ⟨⟨v.mapDomain Subtype.val, (mem_supported' _ _).2 fun p hp =>
      mapDomain_of_notMem_range _ _ ?_⟩,
        Finsupp.ext fun q => mapDomain_apply Subtype.val_injective v q⟩
    rintro ⟨q, rfl⟩
    exact hp (subset_lowerClosure q.2)
  · refine Iff.trans ⟨fun h p hp => ?_, fun h => Finsupp.ext fun q => h q.1 fun hq => hq.2 q.2⟩
      (mem_supported' _ _).symm
    by_cases hpP : p ∈ P
    · exact DFunLike.congr_fun h ⟨p, hpP⟩
    · exact (mem_supported' _ _).1 v.2 p fun h' => hp ⟨h', hpP⟩
  · exact (congrArg _ hw).trans (key _ (fun p q h =>
      (C.mem_support_infinityDifferential (mem_support_iff.2 h)).1) v.1 v.2)
  · exact (congrArg _ hw).trans (key _ (fun p q h =>
      level_le_of_infinityShift_ne_zero C.alexander h) v.1 v.2)

end KnotFloer
