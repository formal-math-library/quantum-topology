/-
Operators given on representatives which factor through a second space.
-/
import Canon.Lemmas.FurtherNotions.PointAction.FactorSpan
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Endomorphisms that factor, on representatives

Let `q : F → V` be a linear map onto `V`.  Linear maps `l : F → H` into a second space are given on
the representatives `F` of the elements of `V`, and a space of endomorphisms of `V` contains one
that sends `q x` to `u (Z (l x))`, for certain maps `u : H → V` and all endomorphisms `Z` of `H`.
Then the maps `l` are well defined on `V`, so the space is everything as soon as `q` is made of the
composites `u ∘ l`.

## Main results

* `FurtherNotions.PointAction.ker_le_ker_of_forall_exists`: the maps are well defined.
* `FurtherNotions.PointAction.eq_top_of_mem_span_comp`: the space is everything.
-/

open Function Set

namespace FurtherNotions.PointAction

variable {K F V H : Type*} [Field K] [AddCommGroup F] [Module K F] [AddCommGroup V] [Module K V]
  [AddCommGroup H] [Module K H] {q : F →ₗ[K] V}

/-- A linear map `l` on representatives is well defined if for every endomorphism `Z` the element
`u (Z (l x))` only depends on the class of `x`, for one linear map `u` which is not zero. -/
theorem ker_le_ker_of_forall_exists {u : H →ₗ[K] V} (hu : u ≠ 0) {l : F →ₗ[K] H}
    (h : ∀ Z : Module.End K H, ∃ T : Module.End K V, T ∘ₗ q = u ∘ₗ Z ∘ₗ l) :
    LinearMap.ker q ≤ LinearMap.ker l := fun x hx => by
  obtain ⟨z, hz⟩ : ∃ z, u z ≠ 0 := by
    by_contra! h0
    exact hu (LinearMap.ext h0)
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun g => ?_
  obtain ⟨T, hT⟩ := h (g.smulRight z)
  have h1 := LinearMap.congr_fun hT x
  rw [LinearMap.comp_apply, hx, map_zero, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, map_smul] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right hz

/-- **Endomorphisms that factor, on representatives.**  A space `R` of endomorphisms of `V` is
everything if it contains, for `u` in a set of maps `H → V`, for `l` in a set of maps `F → H` and
for every endomorphism `Z` of `H`, an operator which sends `q x` to `u (Z (l x))`, and if `q` is a
sum of multiples of composites `u ∘ l`. -/
theorem eq_top_of_mem_span_comp (hq : Surjective q) {R : Submodule K (Module.End K V)}
    {U : Set (H →ₗ[K] V)} {L : Set (F →ₗ[K] H)}
    (h : ∀ u ∈ U, ∀ l ∈ L, ∀ Z : Module.End K H, ∃ T ∈ R, T ∘ₗ q = u ∘ₗ Z ∘ₗ l)
    (hid : q ∈ Submodule.span K (image2 (fun u l => u ∘ₗ l) U L)) : R = ⊤ := by
  by_cases hU : ∃ u ∈ U, u ≠ 0
  · obtain ⟨u₀, hu₀, hu₀0⟩ := hU
    have hlift : ∀ l ∈ L, ∃ l' : V →ₗ[K] H, l' ∘ₗ q = l := fun l hl =>
      ⟨(LinearMap.ker q).liftQ l (ker_le_ker_of_forall_exists hu₀0 fun Z =>
        (h u₀ hu₀ l hl Z).imp fun _ hT => hT.2) ∘ₗ (q.quotKerEquivOfSurjective hq).symm,
        LinearMap.ext fun x => congrArg _ (q.quotKerEquivOfSurjective_symm_apply hq x)⟩
    refine eq_top_of_id_mem_span (U := U) (L := {l' | l' ∘ₗ q ∈ L}) (fun u hu l' hl' Z => ?_) ?_
    · obtain ⟨T, hT, hTq⟩ := h u hu _ hl' Z
      obtain rfl : T = u ∘ₗ Z ∘ₗ l' := (LinearMap.cancel_right hq).1 hTq
      exact hT
    · have h1 : Submodule.span K (image2 (fun u l => u ∘ₗ l) U L) ≤
          (Submodule.span K (image2 (fun u l' => u ∘ₗ l') U {l' | l' ∘ₗ q ∈ L})).map
            (LinearMap.lcomp K V q) := by
        rw [Submodule.span_le]
        rintro _ ⟨u, hu, l, hl, rfl⟩
        obtain ⟨l', rfl⟩ := hlift l hl
        exact ⟨u ∘ₗ l', Submodule.subset_span ⟨u, hu, l', hl, rfl⟩, rfl⟩
      obtain ⟨x, hx, hxq⟩ := h1 hid
      obtain rfl : x = LinearMap.id := (LinearMap.cancel_right hq).1 hxq
      exact hx
  · push Not at hU
    have h0 : q = 0 := by
      refine (Submodule.mem_bot K).1 (Submodule.span_le.2 ?_ hid)
      rintro _ ⟨u, hu, l, -, rfl⟩
      rw [hU u hu]
      exact LinearMap.zero_comp l
    have : Subsingleton V := subsingleton_of_forall_eq 0 fun v => by
      obtain ⟨x, rfl⟩ := hq v
      rw [h0, LinearMap.zero_apply]
    exact eq_top_iff.2 fun E _ => (Subsingleton.elim 0 E) ▸ R.zero_mem

end FurtherNotions.PointAction
