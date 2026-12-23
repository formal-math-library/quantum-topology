/-
Functors that are on a block a shifted derived tensor product.
-/
import Canon.Lemmas.FloerLinks.Webster.DerivedTensorExact
import Canon.Lemmas.FloerLinks.Webster.Isotopy.MoveDiagrams
import Canon.Lemmas.FloerLinks.Webster.Moves.DerivedComposite
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeBimodules
import Canon.Lemmas.FloerLinks.Webster.Moves.ShiftPast
import Canon.Lemmas.FloerLinks.Webster.ShiftCompose

/-!
# Shifted derived tensor products on a block

A functor of `𝒱^λ` may be, from a block of its source to a block of its target, the derived tensor
product with a bimodule followed by a shift. Crossings, cups and caps are of this kind. So are
composites of two such functors without higher `Tor` between the bimodules, with the tensor product
of the bimodules and the sum of the shifts, and two of them with isomorphic bimodules and equal
shifts agree on the block.

## Main definitions

* `FloerLinks.Webster.IsTensorShift`: the predicate.

## Main results

* `FloerLinks.Webster.IsTensorShift.comp`: composites.
* `FloerLinks.Webster.IsTensorShift.nonempty_iso`: agreement on a block.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- Derived tensor products without higher `Tor` between the bimodules compose to the derived
tensor product with their tensor product. -/
theorem isDerivedTensor_comp {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    {ls'' : Fin l'' → I → ℕ} {ν ν' ν'' : Multiset I}
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {H : RightGradedModuleCat.GradedBimodule (grading C Q D ls' ν') (grading C Q D ls'' ν'') ℤ}
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {K' : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hres : HasUpperResolutions C Q D ls ν) (hres' : HasUpperResolutions C Q D ls' ν')
    (hK : IsDerivedTensor G K) (hK' : IsDerivedTensor H K')
    (hac : IsTorAcyclic (TensorProductAlgebra Q ls' ν') G.carrier H.carrier) :
    IsDerivedTensor (prodBimodule G H) (K ⋙ K') := by
  have := hK.1
  have := hK'.1
  have hfin : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (prodBimodule G H).carrier) := finite_tensorOver G H
  obtain ⟨Θ, hΘ⟩ := exists_isDerivedTensor C Q D hres (prodBimodule G H)
  obtain ⟨γ⟩ :=
    nonempty_derivedTensor_comp_iso (H := H) (G := G) hres hres' hac (Iso.refl _) hK hK' hΘ
  obtain ⟨_, α, hα⟩ := hΘ
  exact ⟨hfin, Functor.whiskerLeft _ γ.hom ≫ α,
    (Functor.isLeftDerivedFunctor_iff_of_iso _ _ α (Functor.whiskerLeft _ γ.hom ≫ α)
      (scaledQuasiIso C Q D ls ν) γ.symm
      (by rw [← Category.assoc, ← Functor.whiskerLeft_comp]; simp)).1 hα⟩

/-- Isomorphic functors of modules give isomorphic termwise applications. -/
def termwiseIso {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
    {F G : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] [G.Additive] (e : F ≅ G)
    (hF : IsDegreeBounded C Q D F) (hG : IsDegreeBounded C Q D G) :
    termwise F hF ≅ termwise G hG :=
  let Θ := NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ (Θ.app K.obj))
    fun f => ObjectProperty.hom_ext _ (Θ.hom.naturality f.hom)

section DerivedTensor

variable {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  {P P' : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  {K K' : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}

/-- Derived tensor products with isomorphic bimodules are isomorphic. -/
theorem nonempty_iso_of_bimoduleIso (e : P ≅ P') (h : IsDerivedTensor P K)
    (h' : IsDerivedTensor P' K') : Nonempty (K ≅ K') := by
  obtain ⟨_, α, hα⟩ := h
  obtain ⟨_, α', hα'⟩ := h'
  let η := termwiseIso (tensorWithIso e) (isDegreeBounded_tensorWith C Q D P)
    (isDegreeBounded_tensorWith C Q D P')
  exact ⟨Functor.leftDerivedNatIso K K' α α' (scaledQuasiIso C Q D ls ν)
    (Functor.isoWhiskerRight η (scaledQuasiIso C Q D ls' ν').Q)⟩

/-- The derived tensor product with a zero bimodule vanishes. -/
theorem isZero_obj_of_subsingleton (hres : HasUpperResolutions C Q D ls ν)
    [Subsingleton P.carrier] (h : IsDerivedTensor P K)
    (A : ScaledDerivedCategory C Q D ls ν) : IsZero (K.obj A) := by
  obtain ⟨_, α, hα⟩ := h
  let W := scaledQuasiIso C Q D ls ν
  have := Localization.essSurj W.Q W
  obtain ⟨L, ⟨e⟩⟩ : ∃ L, Nonempty (A ≅ W.Q.obj L) := ⟨_, ⟨(W.Q.objObjPreimageIso A).symm⟩⟩
  obtain ⟨R, ε, hR, hε⟩ := exists_resolution_cplx C Q D ls ν hres L
  have : IsIso (W.Q.map ε) :=
    Localization.inverts _ W _ ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
  have := isIso_counit_app hres α R hR
  refine IsZero.of_iso ?_ (K.mapIso (e ≪≫ (asIso (W.Q.map ε)).symm) ≪≫ asIso (α.app R))
  refine isZero_of_subsingleton C Q D ls' ν' _ fun i => ?_
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : ((tensorWith P).obj (R.obj.X i)).obj.carrier, z = 0 := fun z => by
    induction z using tmulHom_induction with
    | zero => rfl
    | add a b ha hb => exact (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
    | tmul m p => exact (congrArg _ (Subsingleton.elim p 0)).trans (map_zero _)
  exact (hz x).trans (hz y).symm

end DerivedTensor

variable {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ls'' : Fin l'' → I → ℕ}
  {μ μ' ν : Multiset I}

/-- From the block `ν` to the block `μ` the functor is the derived tensor product with `P`
followed by the shift `(a)[t]`. -/
def IsTensorShift (Φ : Cat C Q D ls ⥤ Cat C Q D ls')
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' μ) ℤ)
    (a t : ℤ) : Prop :=
  ∃ L, IsDerivedTensor P L ∧
    Nonempty (Φ ⋙ Pi.eval _ μ ≅ Pi.eval _ ν ⋙ L ⋙ shift C Q D ls' μ a t)

variable {Φ Φ' : Cat C Q D ls ⥤ Cat C Q D ls'}
  {P P' : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' μ) ℤ}
  {a t a' t' : ℤ}

/-- A functor that is on the block a derived tensor product is one with the shift by nothing. -/
theorem isTensorShift_of_iso
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' μ}
    (hK : IsDerivedTensor P K) (e : Φ ⋙ Pi.eval _ μ ≅ Pi.eval _ ν ⋙ K) :
    IsTensorShift Φ P 0 0 :=
  ⟨K, hK, ⟨e ≪≫ Functor.isoWhiskerLeft _ (K.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft K (derivedShiftZero C Q D ls' μ).symm)⟩⟩

/-- Renaming blocks. -/
theorem IsTensorShift.cast_blocks {ν₁ μ₁ : Multiset I} (h : IsTensorShift Φ P a t) (eν : ν = ν₁)
    (eμ : μ = μ₁) : IsTensorShift Φ (castBimodule rfl eν rfl eμ P) a t := by
  subst eν eμ
  exact h

/-- Renaming the labels of the source, and blocks. -/
theorem IsTensorShift.cast_source {ls₁ : Fin l → I → ℕ} {μ₁ : Multiset I}
    (h : IsTensorShift Φ P a t) (e : ls = ls₁) (eμ : μ = μ₁) :
    IsTensorShift (castFunctor e.symm ⋙ Φ) (castBimodule e rfl rfl eμ P) a t := by
  subst e eμ
  exact h

/-- Renaming the labels of the target, and blocks. -/
theorem IsTensorShift.cast_target {ls₁' : Fin l' → I → ℕ} {ν₁ : Multiset I}
    (h : IsTensorShift Φ P a t) (e' : ls' = ls₁') (eν : ν = ν₁) :
    IsTensorShift (Φ ⋙ castFunctor e') (castBimodule rfl eν e' rfl P) a t := by
  subst e' eν
  exact h

/-- Composites without higher `Tor` between the bimodules. -/
theorem IsTensorShift.comp (hres : HasUpperResolutions C Q D ls ν)
    {Ψ : Cat C Q D ls' ⥤ Cat C Q D ls''}
    {H : RightGradedModuleCat.GradedBimodule (grading C Q D ls' μ) (grading C Q D ls'' μ') ℤ}
    (h : IsTensorShift Φ P a t) (h' : IsTensorShift Ψ H a' t')
    (hres' : HasUpperResolutions C Q D ls' μ)
    (hac : IsTorAcyclic (TensorProductAlgebra Q ls' μ) P.carrier H.carrier) :
    IsTensorShift (Φ ⋙ Ψ) (prodBimodule P H) (a + a') (t + t') := by
  obtain ⟨L, hL, ⟨e⟩⟩ := h
  obtain ⟨L', hL', ⟨e'⟩⟩ := h'
  obtain ⟨γ⟩ := nonempty_shift_comp_derivedTensor_iso hres' hL' a t
  exact ⟨L ⋙ L', isDerivedTensor_comp hres hres' hL hL' hac,
    ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ e' ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e (L' ⋙ shift C Q D ls'' μ' a' t') ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft L ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight γ _ ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft L' (derivedShiftAdd C Q D ls'' μ' a t a' t')) ≪≫
        (Functor.associator _ _ _).symm)⟩⟩

/-- Functors with isomorphic bimodules and equal shifts agree on the block. -/
theorem IsTensorShift.nonempty_iso (h : IsTensorShift Φ P a t) (h' : IsTensorShift Φ' P' a' t')
    (ha : a = a') (ht : t = t') (e : P ≅ P') :
    Nonempty (Φ ⋙ Pi.eval _ μ ≅ Φ' ⋙ Pi.eval _ μ) := by
  subst ha ht
  obtain ⟨L, hL, ⟨i⟩⟩ := h
  obtain ⟨L', hL', ⟨i'⟩⟩ := h'
  obtain ⟨j⟩ := nonempty_iso_of_bimoduleIso e hL hL'
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight j _) ≪≫ i'.symm⟩

/-- Two composites agree on the block when the products of their bimodules do and the total
shifts are equal. -/
theorem nonempty_comp_iso_of_productsAgree [Fintype I] [DecidableEq I] [NeZero D] {l₂ l₂' : ℕ}
    {ls₂ : Fin l₂ → I → ℕ} {ls₂' : Fin l₂' → I → ℕ} {μ₂ μ₂' : Multiset I}
    {Ψ₁ : Cat C Q D ls ⥤ Cat C Q D ls₂} {Ψ₂ : Cat C Q D ls₂ ⥤ Cat C Q D ls'}
    {Ψ₁' : Cat C Q D ls ⥤ Cat C Q D ls₂'} {Ψ₂' : Cat C Q D ls₂' ⥤ Cat C Q D ls'}
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls₂ μ₂) ℤ}
    {H : RightGradedModuleCat.GradedBimodule (grading C Q D ls₂ μ₂) (grading C Q D ls' μ) ℤ}
    {G' : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls₂' μ₂') ℤ}
    {H' : RightGradedModuleCat.GradedBimodule (grading C Q D ls₂' μ₂') (grading C Q D ls' μ) ℤ}
    {a₁ t₁ a₂ t₂ b₁ s₁ b₂ s₂ : ℤ}
    (hres : ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (h₁ : IsTensorShift Ψ₁ G a₁ t₁) (h₂ : IsTensorShift Ψ₂ H a₂ t₂)
    (h₁' : IsTensorShift Ψ₁' G' b₁ s₁) (h₂' : IsTensorShift Ψ₂' H' b₂ s₂)
    (hprod : ProductsAgree G H G' H') (ha : a₁ + a₂ = b₁ + b₂) (ht : t₁ + t₂ = s₁ + s₂) :
    Nonempty ((Ψ₁ ⋙ Ψ₂) ⋙ Pi.eval _ μ ≅ (Ψ₁' ⋙ Ψ₂') ⋙ Pi.eval _ μ) := by
  obtain ⟨hac, hac', ⟨e⟩⟩ := hprod
  exact (h₁.comp (hres _ _) h₂ (hres _ _) hac).nonempty_iso
    (h₁'.comp (hres _ _) h₂' (hres _ _) hac') ha ht e

/-- A zero object in the block of the source gives one in the block of the target. -/
theorem IsTensorShift.isZero_of_isZero (h : IsTensorShift Φ P a t) {X : Cat C Q D ls}
    (hX : IsZero (X ν)) : IsZero ((Φ.obj X) μ) := by
  obtain ⟨L, hL, ⟨i⟩⟩ := h
  exact IsZero.of_iso (isZero_shift C Q D ls' μ a t (isZero_of_isDerivedTensor hL hX)) (i.app X)

/-- A functor with a zero bimodule vanishes on the block. -/
theorem IsTensorShift.isZero (h : IsTensorShift Φ P a t) (hres : HasUpperResolutions C Q D ls ν)
    [Subsingleton P.carrier] (X : Cat C Q D ls) : IsZero ((Φ.obj X) μ) := by
  obtain ⟨L, hL, ⟨i⟩⟩ := h
  exact IsZero.of_iso (isZero_shift C Q D ls' μ a t (isZero_obj_of_subsingleton hres hL (X ν)))
    (i.app X)

section Slices

variable [Fintype I] [DecidableEq I] [NeZero D] {w : List I}

/-- A positive crossing on a block. -/
theorem isTensorShift_crossing {lam : Fin l → I → ℕ} {i : Fin (l - 1)}
    {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
    (h : IsPositiveCrossing C D Q lam i Φ) (ν : Multiset I) :
    IsTensorShift (μ := ν) Φ (crossingBimodule C D Q lam i ν) 0 0 := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h ν
  exact isTensorShift_of_iso hK e

omit [Fintype I] [NeZero D] in
/-- A cup on a block. -/
theorem isTensorShift_cup {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ) (ν : Multiset I) :
    IsTensorShift Φ (cupBimodule C Q D w lamPlus j ν)
      (D * twoRho C w (lamPlus j.castSucc)) (-(twoRhoCheck C w (lamPlus j.castSucc) : ℤ)) := by
  obtain ⟨K, hK, e⟩ := h.1 ν
  exact ⟨K, hK, e⟩

omit [Fintype I] [NeZero D] in
/-- A cap on a block. -/
theorem isTensorShift_cap {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    {Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)}
    (h : IsCap C D Q w lamPlus j Φ) (ν : Multiset I) :
    IsTensorShift Φ (capBimodule C Q D w lamPlus j ν) 0 0 := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h ν
  exact isTensorShift_of_iso hK e

end Slices

end FloerLinks.Webster

end
