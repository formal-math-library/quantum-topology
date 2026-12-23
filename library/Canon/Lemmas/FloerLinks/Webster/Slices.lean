/-
The functors of the slices of a diagram: existence, uniqueness, exactness.
-/
import Canon.FoamCategories.Webster.Cups
import Canon.FoamCategories.Webster.Braiding
import Canon.Lemmas.FloerLinks.Webster.ShiftExact
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The functors of crossings, cups and caps

Derived tensor products are unique up to isomorphism. Where those with the bimodules of the slices
exist and are exact and graded, so do the functors of crossings, cups and caps between the
categories `𝒱^λ`, and these are unique up to isomorphism.

## Main results

* `FloerLinks.Webster.nonempty_iso_of_isDerivedTensor`: derived tensor products are unique.
* `FloerLinks.Webster.exists_isPositiveCrossing`,
  `FloerLinks.Webster.exists_isCup`, `FloerLinks.Webster.exists_isCap`: existence.
* `FloerLinks.Webster.isExactGraded_isPositiveCrossing`,
  `FloerLinks.Webster.isExactGraded_isCup`, `FloerLinks.Webster.isExactGraded_isCap`,
  `FloerLinks.Webster.isExactGraded_isNegativeCrossing`: exactness.
* `FloerLinks.Webster.nonempty_iso_of_isPositiveCrossing` and the like: uniqueness.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}

section DerivedTensor

variable {ν ν' : Multiset I}
  {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}

/-- Derived tensor products with the same bimodule are isomorphic. -/
theorem nonempty_iso_of_isDerivedTensor
    {K K' : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (h : IsDerivedTensor P K) (h' : IsDerivedTensor P K') : Nonempty (K ≅ K') := by
  obtain ⟨_, α, hα⟩ := h
  obtain ⟨_, α', hα'⟩ := h'
  exact ⟨Functor.leftDerivedUnique K' K α α' (scaledQuasiIso C Q D ls ν)⟩

/-- If one derived tensor product with a bimodule is exact and graded, all are. -/
theorem isBlockExactGraded_of_exists_isDerivedTensor
    (hex : ∃ K, IsDerivedTensor P K ∧ IsBlockExactGraded C Q D K)
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (h : IsDerivedTensor P K) : IsBlockExactGraded C Q D K := by
  obtain ⟨K₀, h₀, he⟩ := hex
  obtain ⟨i⟩ := nonempty_iso_of_isDerivedTensor h h₀
  exact he.of_iso i

end DerivedTensor

section Glue

variable (f : Multiset I → Multiset I)

/-- Functors of blocks glue along an injective map of the blocks, with zero elsewhere. -/
theorem exists_glue (hf : Function.Injective f)
    (K : ∀ ν, ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' (f ν)) :
    ∃ Φ : Cat C Q D ls ⥤ Cat C Q D ls',
      (∀ ν, Nonempty (Φ ⋙ Pi.eval _ (f ν) ≅ Pi.eval _ ν ⋙ K ν)) ∧
        ∀ μ, (∀ ν, f ν ≠ μ) → ∀ X, IsZero ((Φ.obj X) μ) := by
  classical
  let G : ∀ μ, Cat C Q D ls ⥤ ScaledDerivedCategory C Q D ls' μ := fun μ =>
    if h : ∃ ν, f ν = μ then h.choose_spec ▸ (Pi.eval _ h.choose ⋙ K h.choose)
    else (Functor.const _).obj (zeroObj C Q D ls' μ)
  refine ⟨Functor.pi' G, fun ν => ⟨eqToIso ?_⟩, fun μ hμ X => ?_⟩
  · have key : ∀ (ν' : Multiset I) (e : f ν' = f ν),
        e ▸ (Pi.eval _ ν' ⋙ K ν') = Pi.eval (fun ν => ScaledDerivedCategory C Q D ls ν) ν ⋙ K ν :=
      fun ν' e => by
        obtain rfl := hf e
        rfl
    show G (f ν) = _
    have h : ∃ ν', f ν' = f ν := ⟨ν, rfl⟩
    simp only [G]
    rw [dif_pos h]
    exact key _ _
  · show IsZero ((G μ).obj X)
    simp only [G]
    rw [dif_neg fun h => hμ _ h.choose_spec]
    exact isZero_zeroObj C Q D ls' μ

variable {Φ Φ' : Cat C Q D ls ⥤ Cat C Q D ls'}

/-- Glued functors are isomorphic when their blocks are. -/
theorem nonempty_iso_of_glue
    (h : ∀ ν, Nonempty (Φ ⋙ Pi.eval _ (f ν) ≅ Φ' ⋙ Pi.eval _ (f ν)))
    (hz : ∀ μ, (∀ ν, f ν ≠ μ) → ∀ X, IsZero ((Φ.obj X) μ))
    (hz' : ∀ μ, (∀ ν, f ν ≠ μ) → ∀ X, IsZero ((Φ'.obj X) μ)) : Nonempty (Φ ≅ Φ') := by
  have hμ : ∀ μ, Nonempty (Φ ⋙ Pi.eval _ μ ≅ Φ' ⋙ Pi.eval _ μ) := fun μ => by
    by_cases hμ : ∃ ν, f ν = μ
    · obtain ⟨ν, rfl⟩ := hμ
      exact h ν
    · push Not at hμ
      exact ⟨NatIso.ofComponents (fun X => (hz μ hμ X).iso (hz' μ hμ X))
        fun _ => (hz μ hμ _).eq_of_src _ _⟩
  exact ⟨NatIso.pi' fun μ => (hμ μ).some⟩

/-- A functor glued from exact graded functors of blocks is exact and graded. -/
theorem isExactGraded_of_glue
    (h : ∀ ν, ∃ K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' (f ν),
      IsBlockExactGraded C Q D K ∧ Nonempty (Φ ⋙ Pi.eval _ (f ν) ≅ Pi.eval _ ν ⋙ K))
    (hz : ∀ μ, (∀ ν, f ν ≠ μ) → ∀ X, IsZero ((Φ.obj X) μ)) : IsExactGraded C Q D Φ := by
  have hμ : ∀ μ, ∃ (ν : Multiset I)
      (K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' μ),
      IsBlockExactGraded C Q D K ∧ Nonempty (Φ ⋙ Pi.eval _ μ ≅ Pi.eval _ ν ⋙ K) := fun μ => by
    by_cases hμ : ∃ ν, f ν = μ
    · obtain ⟨ν, rfl⟩ := hμ
      exact ⟨ν, h ν⟩
    · push Not at hμ
      refine ⟨0, (Functor.const _).obj (zeroObj C Q D ls' μ),
        isBlockExactGraded_of_isZero C Q D _ fun _ => isZero_zeroObj C Q D ls' μ, ?_⟩
      exact ⟨NatIso.ofComponents (fun X => (hz μ hμ X).iso (isZero_zeroObj C Q D ls' μ))
        fun _ => (hz μ hμ _).eq_of_src _ _⟩
  choose src K hK hΦ using hμ
  exact isExactGraded_of_blocks C Q D src K hK Φ hΦ

end Glue

section Crossings

variable [Fintype I] [DecidableEq I] [NeZero D] {lam : Fin l → I → ℕ} {i : Fin (l - 1)}

/-- Functors of a positive crossing exist. -/
theorem exists_isPositiveCrossing
    (h : ∀ ν, ∃ K, IsDerivedTensor (crossingBimodule C D Q lam i ν) K) :
    ∃ Φ, IsPositiveCrossing C D Q lam i Φ := by
  choose K hK using h
  exact ⟨Functor.pi K, fun ν => ⟨K ν, hK ν, ⟨Iso.refl _⟩⟩⟩

/-- Functors of a positive crossing are isomorphic. -/
theorem nonempty_iso_of_isPositiveCrossing
    {Φ Φ' : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
    (h : IsPositiveCrossing C D Q lam i Φ) (h' : IsPositiveCrossing C D Q lam i Φ') :
    Nonempty (Φ ≅ Φ') := by
  choose K hK e using h
  choose K' hK' e' using h'
  exact nonempty_iso_of_glue id
    (fun ν => ⟨(e ν).some ≪≫ Functor.isoWhiskerLeft _
      (nonempty_iso_of_isDerivedTensor (hK ν) (hK' ν)).some ≪≫ (e' ν).some.symm⟩)
    (fun μ hμ => absurd rfl (hμ μ)) fun μ hμ => absurd rfl (hμ μ)

/-- A functor of a positive crossing is exact and graded. -/
theorem isExactGraded_isPositiveCrossing
    (h : ∀ ν, ∃ K, IsDerivedTensor (crossingBimodule C D Q lam i ν) K ∧
      IsBlockExactGraded C Q D K)
    {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
    (hΦ : IsPositiveCrossing C D Q lam i Φ) : IsExactGraded C Q D Φ := by
  choose K hK e using hΦ
  exact isExactGraded_of_glue id
    (fun ν => ⟨K ν, isBlockExactGraded_of_exists_isDerivedTensor (h ν) (hK ν), e ν⟩)
    fun μ hμ => absurd rfl (hμ μ)

/-- Functors of a negative crossing are isomorphic. -/
theorem nonempty_iso_of_isNegativeCrossing
    {Ψ Ψ' : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}
    (h : IsNegativeCrossing C D Q lam i Ψ) (h' : IsNegativeCrossing C D Q lam i Ψ') :
    Nonempty (Ψ ≅ Ψ') := by
  obtain ⟨Φ, hΦ, ⟨adj⟩⟩ := h
  obtain ⟨Φ', hΦ', ⟨adj'⟩⟩ := h'
  obtain ⟨e⟩ := nonempty_iso_of_isPositiveCrossing hΦ hΦ'
  exact ⟨Adjunction.rightAdjointUniq (adj.ofNatIsoLeft e) adj'⟩

/-- If one functor of a negative crossing is exact and graded, all are. -/
theorem isExactGraded_isNegativeCrossing
    (h : ∃ Ψ, IsNegativeCrossing C D Q lam i Ψ ∧ IsExactGraded C Q D Ψ)
    {Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}
    (hΨ : IsNegativeCrossing C D Q lam i Ψ) : IsExactGraded C Q D Ψ := by
  obtain ⟨Ψ₀, h₀, he⟩ := h
  obtain ⟨e⟩ := nonempty_iso_of_isNegativeCrossing hΨ h₀
  exact isExactGraded_of_iso he e

end Crossings

section CupsCaps

variable [DecidableEq I] {w : List I} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)}

/-- The blocks below the strands of a cup are those that are not hit. -/
theorem forall_add_capContent_ne {μ : Multiset I} :
    (∀ ν, ν + capContent C w lamPlus j ≠ μ) ↔ ¬capContent C w lamPlus j ≤ μ := by
  refine ⟨fun h hle => h _ (tsub_add_cancel_of_le hle), fun h ν hν => h ?_⟩
  exact hν ▸ Multiset.le_add_left _ _

/-- Functors of a cup exist. -/
theorem exists_isCup (h : ∀ ν, ∃ K, IsDerivedTensor (cupBimodule C Q D w lamPlus j ν) K) :
    ∃ Φ, IsCup C D Q w lamPlus j Φ := by
  choose K hK using h
  obtain ⟨Φ, hΦ, hz⟩ := exists_glue (fun ν => ν + capContent C w lamPlus j)
    (add_left_injective _) fun ν => K ν ⋙
      shift C Q D lamPlus (ν + capContent C w lamPlus j) (D * twoRho C w (lamPlus j.castSucc))
        (-(twoRhoCheck C w (lamPlus j.castSucc) : ℤ))
  exact ⟨Φ, fun ν => ⟨K ν, hK ν, hΦ ν⟩, fun μ hμ => hz μ (forall_add_capContent_ne.2 hμ)⟩

/-- Functors of a cup are isomorphic. -/
theorem nonempty_iso_of_isCup {Φ Φ' : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ) (h' : IsCup C D Q w lamPlus j Φ') : Nonempty (Φ ≅ Φ') := by
  obtain ⟨h₁, hz⟩ := h
  obtain ⟨h₁', hz'⟩ := h'
  choose K hK e using h₁
  choose K' hK' e' using h₁'
  exact nonempty_iso_of_glue (fun ν => ν + capContent C w lamPlus j)
    (fun ν => ⟨(e ν).some ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (nonempty_iso_of_isDerivedTensor (hK ν) (hK' ν)).some _) ≪≫ (e' ν).some.symm⟩)
    (fun μ hμ => hz μ (forall_add_capContent_ne.1 hμ))
    fun μ hμ => hz' μ (forall_add_capContent_ne.1 hμ)

/-- A functor of a cup is exact and graded. -/
theorem isExactGraded_isCup
    (h : ∀ ν, ∃ K, IsDerivedTensor (cupBimodule C Q D w lamPlus j ν) K ∧
      IsBlockExactGraded C Q D K)
    {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (hΦ : IsCup C D Q w lamPlus j Φ) : IsExactGraded C Q D Φ := by
  obtain ⟨h₁, hz⟩ := hΦ
  choose K hK e using h₁
  exact isExactGraded_of_glue (fun ν => ν + capContent C w lamPlus j)
    (fun ν => ⟨_, (isBlockExactGraded_of_exists_isDerivedTensor (h ν) (hK ν)).comp
      (isBlockExactGraded_shift C Q D _ _), e ν⟩)
    fun μ hμ => hz μ (forall_add_capContent_ne.1 hμ)

/-- Functors of a cap exist. -/
theorem exists_isCap (h : ∀ ν, ∃ K, IsDerivedTensor (capBimodule C Q D w lamPlus j ν) K) :
    ∃ Φ, IsCap C D Q w lamPlus j Φ := by
  choose K hK using h
  exact ⟨Functor.pi' fun ν => Pi.eval _ (ν + capContent C w lamPlus j) ⋙ K ν,
    fun ν => ⟨K ν, hK ν, ⟨Iso.refl _⟩⟩⟩

/-- Functors of a cap are isomorphic. -/
theorem nonempty_iso_of_isCap {Φ Φ' : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)}
    (h : IsCap C D Q w lamPlus j Φ) (h' : IsCap C D Q w lamPlus j Φ') : Nonempty (Φ ≅ Φ') := by
  choose K hK e using h
  choose K' hK' e' using h'
  exact ⟨NatIso.pi' fun ν => (e ν).some ≪≫ Functor.isoWhiskerLeft _
    (nonempty_iso_of_isDerivedTensor (hK ν) (hK' ν)).some ≪≫ (e' ν).some.symm⟩

/-- A functor of a cap is exact and graded. -/
theorem isExactGraded_isCap
    (h : ∀ ν, ∃ K, IsDerivedTensor (capBimodule C Q D w lamPlus j ν) K ∧
      IsBlockExactGraded C Q D K)
    {Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)}
    (hΦ : IsCap C D Q w lamPlus j Φ) : IsExactGraded C Q D Φ := by
  choose K hK e using hΦ
  exact isExactGraded_of_blocks C Q D (fun ν => ν + capContent C w lamPlus j) K
    (fun ν => isBlockExactGraded_of_exists_isDerivedTensor (h ν) (hK ν)) Φ e

end CupsCaps

end FloerLinks.Webster
