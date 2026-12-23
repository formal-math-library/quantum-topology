/-
Points in the closure of an orbit are limits of points of the orbit in integral families.
-/
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Limits of points of an orbit

A point in the closure of the image of an irreducible affine variety under a morphism is the limit
of an integral family of points of the image, which lift to the variety.

## Main results

* `FurtherProofs.exists_degeneration`: **a point in the closure is a limit.**

The proof takes a valuation ring of the function field centred at the point and divides the
functions by the generator with the largest pole.
-/

universe u

namespace FurtherProofs

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CommRing H] [IsDomain H] [Algebra k H]
  [Algebra.FiniteType k H] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- **A point `z` in the closure of an orbit is a limit of it in an integral family.** Let `o` be
the map of functions of the orbit map. There is a domain `R` with a map `α` to the space and a
point `β` over `z`, such that over a non-empty basic open set the map `α` lifts to the group. -/
theorem exists_degeneration (o : A →ₐ[k] H) (z : A →ₐ[k] k) (h : RingHom.ker o ≤ RingHom.ker z) :
    ∃ (R R' : Type u) (_ : CommRing R) (_ : CommRing R') (_ : Algebra k R) (_ : Algebra k R')
      (_ : Algebra R R') (_ : IsScalarTower k R R') (r : R) (α : A →ₐ[k] R) (β : R →ₐ[k] k)
      (γ : H →ₐ[k] R'), IsDomain R ∧ r ≠ 0 ∧ IsLocalization.Away r R' ∧ β.comp α = z ∧
        γ.comp o = (IsScalarTower.toAlgHom k R R').comp α := by
  classical
  obtain ⟨K, _, _, i, hi⟩ : ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (i : H →ₐ[k] K),
      Function.Injective i :=
    ⟨FractionRing H, inferInstance, inferInstance, IsScalarTower.toAlgHom k H _,
      IsFractionRing.injective H _⟩
  let a := (i.comp o).rangeRestrict
  have ha : Function.Surjective a := (i.comp o).rangeRestrict_surjective
  -- a valuation ring of the functions on the group centred at the point
  have h₁ : (RingHom.ker z).map a ≠ ⊤ := fun h₂ ↦ by
    obtain ⟨x, hx, hx'⟩ := (Ideal.mem_map_iff_of_surjective a ha).1 ((Ideal.eq_top_iff_one _).1 h₂)
    have h₃ : x - 1 ∈ RingHom.ker o := by
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
      exact hi ((congr_arg Subtype.val hx').trans (map_one i).symm)
    have h₄ := h h₃
    rw [RingHom.mem_ker, map_sub, map_one, (RingHom.mem_ker (f := z)).1 hx, zero_sub,
      neg_eq_zero] at h₄
    exact one_ne_zero h₄
  obtain ⟨V, hV, hV'⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (i.comp o).range.toSubring)
    _ h₁
  let V' : Subalgebra k K :=
    { V.toSubring with algebraMap_mem' := fun c ↦ hV (algebraMap_mem (i.comp o).range c) }
  -- the generator of largest value
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  obtain ⟨c, -, hc⟩ := (insert 1 (s.image i)).exists_max_image V.valuation ⟨1, by simp⟩
  have hc₀ : c ≠ 0 := by
    rintro rfl
    simpa using hc 1 (by simp)
  let T := (insert 1 (s.image i)).image (· * c⁻¹)
  let S := (i.comp o).range ⊔ Algebra.adjoin k T
  have hT {x : K} (hx : x ∈ insert 1 (s.image i)) : x * c⁻¹ ∈ S :=
    le_sup_right (a := (i.comp o).range) (Algebra.subset_adjoin (Finset.mem_image_of_mem _ hx))
  have hS : S ≤ V' := sup_le hV (Algebra.adjoin_le fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    change _ ∈ V
    rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (hc y hy) zero_le)
  have : Algebra.FiniteType k S := S.fg_iff_finiteType.1 (.sup
    ((Subalgebra.fg_iff_finiteType _).2 (.of_surjective a ha)) (Subalgebra.fg_adjoin_finset _))
  let α : A →ₐ[k] S := (Subalgebra.inclusion le_sup_left).comp a
  -- the limit
  let ψ : S →+* V := (Subalgebra.inclusion hS : S →+* V')
  have : ((IsLocalRing.maximalIdeal V).comap ψ).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ this.ne_top
  obtain ⟨β, hβ⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  have hα : β.comp α = z := by
    ext x
    have h₃ : x - algebraMap k A (z x) ∈ RingHom.ker z := by simp [RingHom.mem_ker]
    have h₄ : α (x - algebraMap k A (z x)) ∈ RingHom.ker β := hβ.ge (hm' (V.coe_mem_nonunits_iff.1
      (hV' ⟨_, Ideal.mem_map_of_mem a h₃, rfl⟩)))
    rw [RingHom.mem_ker, map_sub, map_sub, α.commutes, β.commutes, sub_eq_zero] at h₄
    exact h₄
  -- the lift
  let r : S := ⟨c⁻¹, by simpa using hT (Finset.mem_insert_self 1 _)⟩
  have hr : r ≠ 0 := fun h₃ ↦ inv_ne_zero hc₀ (congr_arg Subtype.val h₃)
  have hr' := powers_le_nonZeroDivisors_of_noZeroDivisors hr
  have hu (y : Submonoid.powers r) : IsUnit (S.val y) :=
    isUnit_iff_ne_zero.2 fun h₃ ↦ mem_nonZeroDivisors_iff_ne_zero.1 (hr' y.2) (Subtype.ext h₃)
  let f : Localization.Away r →ₐ[k] K := IsLocalization.liftAlgHom hu
  have hf (x : S) : f (algebraMap S _ x) = x := IsLocalization.lift_eq _ _
  have hf' : Function.Injective f := (IsLocalization.lift_injective_iff _).2 fun x y ↦
    ⟨fun h₃ ↦ congr_arg _ (IsLocalization.injective _ hr' h₃),
      fun h₃ ↦ congr_arg _ (Subtype.ext h₃)⟩
  have hi' : ⊤ ≤ f.range.comap i := hs ▸ Algebra.adjoin_le fun x hx ↦ by
    refine ⟨algebraMap S _ ⟨i x * c⁻¹, hT (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem i hx))⟩ * IsLocalization.Away.invSelf r, ?_⟩
    have h₃ := congr_arg f (IsLocalization.Away.mul_invSelf (S := Localization.Away r) r)
    rw [map_mul, map_one, hf] at h₃
    change f _ = _
    rw [map_mul, hf, eq_inv_of_mul_eq_one_right h₃]
    exact mul_inv_cancel_right₀ (inv_ne_zero hc₀) _
  let e := AlgEquiv.ofInjective f hf'
  refine ⟨S, Localization.Away r, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, r, α, β, (e.symm : f.range →ₐ[k] _).comp
      (i.codRestrict f.range fun x ↦ hi' trivial), inferInstance, hr, inferInstance, hα, ?_⟩
  ext x
  exact hf' ((congr_arg Subtype.val (e.apply_symm_apply ⟨i (o x), hi' trivial⟩)).trans
    (hf (α x)).symm)

end FurtherProofs
