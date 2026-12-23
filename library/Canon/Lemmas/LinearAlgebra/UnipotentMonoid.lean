/-
Kolchin's fixed vector theorem for monoids of unipotent endomorphisms.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Monoids of unipotent endomorphisms

A monoid of unipotent endomorphisms of a finite-dimensional vector space over an algebraically
closed field fixes a vector other than zero in every stable subspace other than zero (Kolchin).
On an irreducible stable subspace the monoid spans all endomorphisms, and the trace of
`(s - 1) t` vanishes for all `s` and `t` in it.

## Main results

* `Module.End.exists_ne_zero_forall_eq_self_of_isNilpotent`: the fixed vector.
-/

noncomputable section

namespace Module.End

variable {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

omit [IsAlgClosed k] in
/-- The trace of a unipotent endomorphism is the dimension. -/
theorem trace_eq_finrank_of_isNilpotent_sub_one {f : Module.End k V}
    (h : IsNilpotent (f - 1)) : LinearMap.trace k V f = Module.finrank k V := by
  have h' := (LinearMap.isNilpotent_trace_of_isNilpotent h).eq_zero
  rwa [map_sub, LinearMap.trace_one, sub_eq_zero] at h'

set_option maxSynthPendingDepth 3 in
/-- Kolchin's theorem: a monoid of unipotent endomorphisms fixes a non-zero vector in every
non-zero stable subspace. -/
theorem exists_ne_zero_forall_eq_self_of_isNilpotent (S : Submonoid (Module.End k V))
    (hS : ∀ s ∈ S, IsNilpotent (s - 1)) (W : Submodule k V) (hW : W ≠ ⊥)
    (hWS : ∀ s ∈ S, ∀ w ∈ W, s w ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ s ∈ S, s v = v := by
  classical
  let A := Algebra.adjoin k (S : Set (Module.End k V))
  have hmemA : ∀ s ∈ S, s ∈ A := fun s hs => Algebra.subset_adjoin hs
  have hspan : ∀ a ∈ A, a ∈ Submodule.span k (S : Set (Module.End k V)) := fun a ha => by
    have h : a ∈ Subalgebra.toSubmodule A := ha
    rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
  let W' : Submodule A V :=
    { carrier := W
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      smul_mem' := fun a w hw => by
        change (a : Module.End k V) w ∈ W
        have hle : Submodule.span k (S : Set (Module.End k V)) ≤
            { carrier := {f | ∀ x ∈ W, f x ∈ W}
              add_mem' := fun hf hg x hx => W.add_mem (hf x hx) (hg x hx)
              zero_mem' := fun x _ => W.zero_mem
              smul_mem' := fun c f hf x hx => W.smul_mem c (hf x hx) } :=
          Submodule.span_le.2 fun s hs => hWS s hs
        exact hle (hspan _ a.2) w hw }
  have : IsArtinian A V := isArtinian_of_tower k inferInstance
  obtain ⟨U, hU, hUW⟩ := (IsAtomic.eq_bot_or_exists_atom_le W').resolve_left fun h => hW <| by
    refine eq_bot_iff.2 fun x hx => ?_
    have hx' : x ∈ W' := hx
    rwa [h, Submodule.mem_bot] at hx'
  have : IsSimpleModule A U := isSimpleModule_iff_isAtom.2 hU
  have hUne : Nontrivial U := IsSimpleModule.nontrivial A U
  let ρ : A →ₐ[k] Module.End k U := Algebra.lsmul k k U
  have hfin : Module.Finite k U := FiniteDimensional.finiteDimensional_submodule
    (U.restrictScalars k)
  have : Module.Finite k (Module.End A U) := Module.Finite.of_injective
    ({ toFun := fun f => f.restrictScalars k
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Module.End A U →ₗ[k] Module.End k U)
    fun f g h => LinearMap.ext fun x => LinearMap.congr_fun h x
  have hsurj : ∀ f : Module.End k U, ∃ a : A, ρ a = f := fun f => by
    have hcomm : ∀ (c : Module.End A U) (x : U), f (c x) = c (f x) := fun c x => by
      obtain ⟨r, hr⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral
        (k := k) (K := Module.End A U) |>.2 c
      subst hr
      simp
    let F : Module.End (Module.End A U) U :=
      { toFun := f, map_add' := f.map_add, map_smul' := hcomm }
    let b := Module.finBasis k U
    obtain ⟨a, ha⟩ := jacobson_density F (Finset.univ.image b)
    exact ⟨a, b.ext fun i => (ha (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm⟩
  have hnil : ∀ s (hs : s ∈ S), IsNilpotent (ρ ⟨s, hmemA s hs⟩ - 1) := fun s hs => by
    rw [← map_one ρ, ← map_sub]
    exact IsNilpotent.map ((IsNilpotent.map_iff (f := A.val) Subtype.val_injective).1 (hS s hs)) ρ
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  refine ⟨v, hUW v.2, fun h => hv (Subtype.ext h), fun s hs => ?_⟩
  set d := ρ ⟨s, hmemA s hs⟩ - 1 with hd
  have htr : ∀ a : A, LinearMap.trace k U (d * ρ a) = 0 := by
    rintro ⟨a, ha⟩
    have hle : Submodule.span k (S : Set (Module.End k V)) ≤ Submodule.map
        (Subalgebra.toSubmodule A).subtype
        (LinearMap.ker (LinearMap.trace k U ∘ₗ LinearMap.mulLeft k d ∘ₗ ρ.toLinearMap)) := by
      refine Submodule.span_le.2 fun t ht => ⟨⟨t, hmemA t ht⟩, ?_, rfl⟩
      change LinearMap.trace k U (d * ρ ⟨t, hmemA t ht⟩) = 0
      rw [hd, sub_mul, one_mul, map_sub, ← map_mul,
        show (⟨s, hmemA s hs⟩ : A) * ⟨t, hmemA t ht⟩ =
          ⟨s * t, hmemA _ (mul_mem hs ht)⟩ from rfl,
        trace_eq_finrank_of_isNilpotent_sub_one (hnil _ (mul_mem hs ht)),
        trace_eq_finrank_of_isNilpotent_sub_one (hnil t ht), sub_self]
    obtain ⟨x, hx, hxa⟩ := hle (hspan a ha)
    have hxe : x = (⟨a, ha⟩ : A) := Subtype.ext hxa
    subst hxe
    exact hx
  suffices h0 : d v = 0 by
    rw [hd, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h0
    exact congrArg Subtype.val h0
  by_contra hdv
  obtain ⟨η, hη⟩ := Module.Projective.exists_dual_ne_zero k hdv
  obtain ⟨a, ha⟩ := hsurj (η.smulRight v)
  refine hη ?_
  have h := htr a
  rw [ha, show d * η.smulRight v = η.smulRight (d v) from LinearMap.ext fun x => by simp,
    LinearMap.trace_smulRight] at h
  exact h

end Module.End
