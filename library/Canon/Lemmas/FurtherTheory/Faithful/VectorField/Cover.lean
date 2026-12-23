/-
Finite coverings of a closed surface.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface
import Mathlib.GroupTheory.Schreier

/-!
# Finite coverings of a closed surface

A subgroup of finite index of the group of a closed surface is the group of a finite covering of the
surface.  It is finitely generated, and its action on the half-plane is again properly
discontinuous, cocompact and free.

## Main results

* `FurtherTheory.Faithful.isProperCocompact_comp_subtype`: the action of a subgroup of finite index.
* `FurtherTheory.Faithful.isOfFinOrder_relatorGroup`: the group of a surface of genus at least two
  has no torsion.
* `FurtherTheory.Faithful.eq_one_of_moebius_eq_self`: a group without torsion acts freely.
-/

open Complex Set FlatConnection LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {g : ℕ}

/-- A subgroup of finite index acts properly discontinuously and cocompactly. -/
theorem isProperCocompact_comp_subtype (h : IsProperCocompact ι) (H : Subgroup Γ) [H.FiniteIndex] :
    IsProperCocompact (ι.comp H.subtype) := by
  refine ⟨fun K L hK hKU hL hLU => Finite.of_injOn (f := Subtype.val) (fun _ hγ => hγ)
    Subtype.val_injective.injOn (h.1 K L hK hKU hL hLU), ?_⟩
  obtain ⟨K, hK, hKU, hKc⟩ := h.2
  have : Finite (Γ ⧸ H) := H.finite_quotient_of_finiteIndex
  refine ⟨⋃ c : Γ ⧸ H, moebius (ι c.out⁻¹) '' K, isCompact_iUnion fun c =>
    hK.image_of_continuousOn ((contDiffOn_moebius _).continuousOn.mono hKU), iUnion_subset fun c =>
    image_subset_iff.2 fun z hz => moebius_mem _ (hKU hz), fun z hz => ?_⟩
  obtain ⟨γ, hγ⟩ := hKc z hz
  refine ⟨⟨(γ : Γ ⧸ H).out⁻¹ * γ, QuotientGroup.eq.1 (Quotient.out_eq' _)⟩,
    mem_iUnion.2 ⟨γ, moebius (ι γ) z, hγ, ?_⟩⟩
  rw [MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, moebius_mul _ _ hz]

/-- A group without torsion acts freely. -/
theorem eq_one_of_moebius_eq_self (h : IsProperCocompact ι) (hΓ : ∀ γ : Γ, IsOfFinOrder γ → γ = 1)
    {γ : Γ} {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (hγ : moebius (ι γ) z = z) : γ = 1 := by
  refine hΓ γ (finite_powers.1 ((h.1 {z} {z} isCompact_singleton (singleton_subset_iff.2 hz)
    isCompact_singleton (singleton_subset_iff.2 hz)).subset ?_))
  rintro _ ⟨n, rfl⟩
  refine ⟨z, rfl, ?_⟩
  change moebius (ι (γ ^ n)) z = z
  induction n with
  | zero => rw [pow_zero, map_one, moebius_one hz]
  | succ n ih => rw [pow_succ, map_mul, moebius_mul _ _ hz, hγ, ih]

/-- The group of a closed surface is finitely generated. -/
instance fg_relatorGroup : Group.FG (RelatorGroup g) :=
  QuotientGroup.fg _

/-- **The group of a surface** of genus at least two has no torsion. -/
theorem isOfFinOrder_relatorGroup (hg : 2 ≤ g) {γ : RelatorGroup g} (hγ : IsOfFinOrder γ) :
    γ = 1 := by
  obtain ⟨k, hk, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hγ
  obtain ⟨e⟩ : Nonempty (PresentedGroup {Surface.surfaceRelator g} ≃*
      PresentedGroup {FreeGroup.mk (surfaceWord g)}) := by
    rw [← Surface.PunctureMarking.congr_surfaceRelator, ← Set.image_singleton
      (f := FreeGroup.freeGroupCongr (Surface.PunctureMarking.pairIndex g))
      (a := Surface.surfaceRelator g)]
    exact ⟨PresentedGroup.equivPresentedGroup _ _⟩
  exact (map_eq_one_iff e.symm e.symm.injective).1
    (Surface.eq_one_of_pow_eq_one_surfaceRelator hg hk.ne' (by rw [← map_pow, h1, map_one]))

end FurtherTheory.Faithful
