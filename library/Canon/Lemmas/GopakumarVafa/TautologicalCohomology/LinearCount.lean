import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting a first cohomology

Two complexes of three terms agree except in the first term, where one is a subspace of
codimension `d` of the other. If the smaller has no cycles there and the bigger a line of them,
the dimensions of the middle cohomologies differ by `d - 1`.

## Main results

* `CategoryTheory.ShortComplex.finrank_homology_add_one`.
-/

universe u v

noncomputable section

open CategoryTheory Module

namespace CategoryTheory.ShortComplex

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- The image of the first map among the cycles. -/
theorem range_moduleCatToCycles (S : ShortComplex (ModuleCat.{v} R)) :
    LinearMap.range S.moduleCatToCycles =
      (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩

variable {k : Type u} [Field k] {S T : ShortComplex (ModuleCat.{v} k)} {d : ℕ}

/-- Two complexes that agree in the last two terms, the first term of the first being the kernel
of a surjection to `k ^ d`, with no cycles in the first term of the first and a line of them in
the second. -/
theorem finrank_homology_add_one (α : S ⟶ T) (h₂ : Function.Bijective α.τ₂)
    (h₃ : Function.Injective α.τ₃) (Λ : T.X₁ →ₗ[k] Fin d → k) (hΛ : Function.Surjective Λ)
    (hΛ' : ∀ x, Λ x = 0 ↔ x ∈ Set.range α.τ₁)
    (hS : ∀ x, S.f x = 0 → x = 0)
    (e : T.X₁) (he : e ≠ 0) (hTe : T.f e = 0) (hT : ∀ x, T.f x = 0 → ∃ c : k, c • e = x)
    [FiniteDimensional k T.homology] :
    FiniteDimensional k S.homology ∧
      finrank k S.homology + 1 = finrank k T.homology + d := by
  let f : (T.X₁ : Type v) →ₗ[k] T.X₂ := T.f.hom
  let Z : Submodule k T.X₂ := LinearMap.ker T.g.hom
  let a₁ : (S.X₁ : Type v) →ₗ[k] T.X₁ := α.τ₁.hom
  let a₂ : (S.X₂ : Type v) ≃ₗ[k] T.X₂ := LinearEquiv.ofBijective α.τ₂.hom h₂
  let P : Submodule k T.X₂ := LinearMap.range (f ∘ₗ a₁)
  have hcomm : ∀ x, f (a₁ x) = a₂ (S.f x) := fun x => ConcreteCategory.congr_hom α.comm₁₂ x
  have hcomm' : ∀ x, T.g (a₂ x) = α.τ₃ (S.g x) := fun x => ConcreteCategory.congr_hom α.comm₂₃ x
  have hfZ : ∀ x, f x ∈ Z := fun x => ConcreteCategory.congr_hom T.zero x
  have hZ : ∀ x, x ∈ LinearMap.ker S.g.hom ↔ a₂ x ∈ Z := fun x => by
    refine ⟨fun hx => (hcomm' x).trans ((congrArg α.τ₃ hx).trans (map_zero α.τ₃.hom)),
      fun hx => h₃ ?_⟩
    exact ((hcomm' x).symm.trans hx).trans (map_zero α.τ₃.hom).symm
  let cycEquiv : LinearMap.ker S.g.hom ≃ₗ[k] Z :=
    a₂.ofSubmodules _ _ (le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => (hZ x).1 hx)
      fun z hz => ⟨a₂.symm z, (hZ _).2 (by rwa [LinearEquiv.apply_symm_apply]),
        a₂.apply_symm_apply z⟩)
  have hmap : (LinearMap.range S.moduleCatToCycles).map cycEquiv.toLinearMap =
      P.comap Z.subtype := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, (hcomm x).trans (congrArg Subtype.val hyz)⟩
    · rintro ⟨x, hx⟩
      exact ⟨S.moduleCatToCycles x, ⟨x, rfl⟩, Subtype.ext ((hcomm x).symm.trans hx)⟩
  let eS : S.homology ≃ₗ[k] Z ⧸ P.comap Z.subtype :=
    S.moduleCatHomologyIso.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ cycEquiv hmap)
  let eT : T.homology ≃ₗ[k] Z ⧸ LinearMap.range T.moduleCatToCycles :=
    T.moduleCatHomologyIso.toLinearEquiv
  have : FiniteDimensional k (Z ⧸ LinearMap.range T.moduleCatToCycles) := eT.finiteDimensional
  have hPQ : P.comap Z.subtype ≤ LinearMap.range T.moduleCatToCycles := by
    rw [range_moduleCatToCycles]
    exact Submodule.comap_mono (LinearMap.range_comp_le_range a₁ f)
  let π := Submodule.factor hPQ
  have hπ : LinearMap.range π = ⊤ :=
    LinearMap.range_eq_top.2 fun y => Submodule.Quotient.induction_on _ y fun z =>
      ⟨Submodule.Quotient.mk z, rfl⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Λ (LinearMap.range_eq_top.2 hΛ)
  let γ : T.X₁ →ₗ[k] Z ⧸ P.comap Z.subtype :=
    (P.comap Z.subtype).mkQ ∘ₗ f.codRestrict Z hfZ
  let g : (Fin d → k) →ₗ[k] Z ⧸ P.comap Z.subtype := γ ∘ₗ s
  have hγ : ∀ x, g (Λ x) = γ x := fun x => by
    have h0 : Λ (s (Λ x) - x) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
    obtain ⟨y, hy⟩ := (hΛ' _).1 h0
    refine sub_eq_zero.1 ((map_sub γ _ _).symm.trans ?_)
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, congrArg f hy⟩
  have hrange : LinearMap.range g = LinearMap.ker π := by
    refine le_antisymm ?_ fun y => ?_
    · rintro _ ⟨v, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      rw [range_moduleCatToCycles]
      exact ⟨s v, rfl⟩
    · induction y using Submodule.Quotient.induction_on with
      | _ z =>
        intro hz
        have hz' := (Submodule.Quotient.mk_eq_zero _).1 (show Submodule.Quotient.mk z = 0 from hz)
        rw [range_moduleCatToCycles] at hz'
        obtain ⟨x, hx⟩ := hz'
        exact ⟨Λ x, (hγ x).trans (congrArg Submodule.Quotient.mk (Subtype.ext hx))⟩
  have hker : LinearMap.ker g = Submodule.span k {Λ e} := by
    refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · obtain ⟨x, rfl⟩ := hΛ v
      have hx := (Submodule.Quotient.mk_eq_zero _).1 ((hγ x).symm.trans hv)
      obtain ⟨y, hy⟩ := hx
      obtain ⟨c, hc⟩ := hT (x - a₁ y) ((map_sub f x (a₁ y)).trans
        (sub_eq_zero.2 (show f (a₁ y) = f x from hy).symm))
      rw [show x = c • e + a₁ y from (eq_add_of_sub_eq hc.symm), map_add,
        (hΛ' (a₁ y)).2 ⟨y, rfl⟩, add_zero, map_smul]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    · refine (hγ e).trans ((Submodule.Quotient.mk_eq_zero _).2 ?_)
      exact ⟨0, (map_zero _).trans hTe.symm⟩
  have hΛe : Λ e ≠ 0 := fun h => by
    obtain ⟨y, hy⟩ := (hΛ' e).1 h
    have : S.f y = 0 := a₂.injective (by
      rw [← hcomm, show a₁ y = e from hy, map_zero]
      exact hTe)
    exact he (hy.symm.trans ((congrArg α.τ₁ (hS y this)).trans (map_zero α.τ₁.hom)))
  have : FiniteDimensional k (LinearMap.ker π) := hrange ▸ inferInstance
  have : FiniteDimensional k ((Z ⧸ P.comap Z.subtype) ⧸ LinearMap.ker π) :=
    π.quotKerEquivRange.symm.finiteDimensional
  have : FiniteDimensional k (Z ⧸ P.comap Z.subtype) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker π)
  refine ⟨eS.symm.finiteDimensional, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker, finrank_span_singleton hΛe, finrank_fin_fun] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker π
  rw [hπ, finrank_top] at h2
  rw [eS.finrank_eq, eT.finrank_eq]
  omega

end CategoryTheory.ShortComplex
