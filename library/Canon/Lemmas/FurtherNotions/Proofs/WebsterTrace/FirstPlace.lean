import Canon.FoamCategories.Webster.Proofs.UpperResolutions
import Canon.Lemmas.FurtherTheory.Webster.CupCapAdjoint
import Canon.Lemmas.FloerLinks.Webster.Slices
import Canon.Lemmas.FurtherNotions.Proofs.WebsterTrace.CupForm

/-!
# A cap at the first place is the shifted left adjoint of the cup

Derived tensor products with dual bimodules are adjoint, and so are functors between products of
categories whose factors are. So the functor of a cap at the first place, shifted by
`(-2⟨μ, ρ⟩)[2ρ^∨(μ)]`, is left adjoint to the functor of the cup, for every label `μ` and all outer
strands.

## Main results

* `FurtherNotions.WebsterTrace.nonempty_adjunction_of_factors`: products of adjunctions.
* `FurtherNotions.WebsterTrace.nonempty_adjunction_of_dualPairing`: dual bimodules.
* `FurtherNotions.WebsterTrace.nonempty_adjunction_cap_cup_zero`: cups and caps at the first place.
-/

noncomputable section

universe u v

open CategoryTheory Limits

namespace FurtherNotions.WebsterTrace

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster

section Blocks

section Transpose

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (a : L ⊣ R) {x x' : 𝒞}
  {y y' z z' : 𝒟} {v v' : 𝒞} (e : z ≅ L.obj x) (e' : v ≅ R.obj y)

/-- The transpose of a map between objects isomorphic to values of adjoint functors. -/
def transposeOf (g : x ⟶ v) : z ⟶ y :=
  e.hom ≫ (a.homEquiv x y).symm (g ≫ e'.hom)

/-- It is a bijection. -/
theorem transposeOf_bijective : Function.Bijective (transposeOf a e e') :=
  ⟨fun g g' h => (cancel_mono e'.hom).1 ((a.homEquiv x y).symm.injective
    ((cancel_epi e.hom).1 h)), fun f => ⟨a.homEquiv x y (e.inv ≫ f) ≫ e'.inv, by
      simp [transposeOf]⟩⟩

/-- It is natural on the left. -/
theorem transposeOf_comp_left (e₁ : z' ≅ L.obj x') (u : x' ⟶ x) (u' : z' ⟶ z)
    (h : u' ≫ e.hom = e₁.hom ≫ L.map u) (g : x ⟶ v) :
    transposeOf a e₁ e' (u ≫ g) = u' ≫ transposeOf a e e' g := by
  rw [transposeOf, transposeOf, Category.assoc, a.homEquiv_naturality_left_symm, ← Category.assoc,
    ← h, Category.assoc]

/-- It is natural on the right. -/
theorem transposeOf_comp_right (e₁ : v' ≅ R.obj y') (u : y ⟶ y') (u' : v ⟶ v')
    (h : u' ≫ e₁.hom = e'.hom ≫ R.map u) (g : x ⟶ v) :
    transposeOf a e e₁ (g ≫ u') = transposeOf a e e' g ≫ u := by
  rw [transposeOf, transposeOf, Category.assoc, Category.assoc, h, ← Category.assoc g,
    a.homEquiv_naturality_right_symm]

end Transpose

variable {J J' : Type*} {𝒜 : J → Type*} {ℬ : J' → Type*} [∀ j, Category (𝒜 j)]
  [∀ i, Category (ℬ i)] {c : J' → J}

/-- Functors between products of categories are adjoint if they are so on matching factors and the
right one is zero on the other factors. -/
theorem nonempty_adjunction_of_factors (hc : Function.Injective c) {F : (∀ j, 𝒜 j) ⥤ ∀ i, ℬ i}
    {G : (∀ i, ℬ i) ⥤ ∀ j, 𝒜 j} {L : ∀ i, 𝒜 (c i) ⥤ ℬ i} {R : ∀ i, ℬ i ⥤ 𝒜 (c i)}
    (a : ∀ i, L i ⊣ R i) (eF : ∀ i, F ⋙ Pi.eval ℬ i ≅ Pi.eval 𝒜 (c i) ⋙ L i)
    (eG : ∀ i, G ⋙ Pi.eval 𝒜 (c i) ≅ Pi.eval ℬ i ⋙ R i)
    (hG : ∀ Y j, (∀ i, c i ≠ j) → IsZero (G.obj Y j)) : Nonempty (F ⊣ G) := by
  let Ψ : ∀ X Y, (X ⟶ G.obj Y) → (F.obj X ⟶ Y) := fun X Y g i =>
    transposeOf (a i) ((eF i).app X) ((eG i).app Y) (g (c i))
  have hΨ : ∀ X Y, Function.Bijective (Ψ X Y) := fun X Y => by
    refine ⟨fun g g' h => funext fun j => ?_, fun f => ?_⟩
    · by_cases hj : ∃ i, c i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (transposeOf_bijective (a i) ((eF i).app X) ((eG i).app Y)).1 (congrFun h i)
      · exact (hG Y j fun i hi => hj ⟨i, hi⟩).eq_of_tgt _ _
    · have : ∀ j, ∃ g : X j ⟶ G.obj Y j, ∀ i (h : c i = j),
          transposeOf (a i) ((eF i).app X) ((eG i).app Y)
            (h ▸ g : X (c i) ⟶ G.obj Y (c i)) = f i := fun j => by
        by_cases hj : ∃ i, c i = j
        · obtain ⟨i, rfl⟩ := hj
          obtain ⟨g, hg⟩ := (transposeOf_bijective (a i) ((eF i).app X) ((eG i).app Y)).2 (f i)
          refine ⟨g, fun i' h => ?_⟩
          obtain rfl := hc h
          exact hg
        · exact ⟨(hG Y j fun i hi => hj ⟨i, hi⟩).from_ _, fun i h => (hj ⟨i, h⟩).elim⟩
      choose g hg using this
      exact ⟨g, funext fun i => hg _ i rfl⟩
  have hleft : ∀ {X X' Y} (f : X' ⟶ X) (g : X ⟶ G.obj Y), Ψ X' Y (f ≫ g) = F.map f ≫ Ψ X Y g :=
    fun {X X' Y} f g => funext fun i =>
      transposeOf_comp_left (a i) ((eF i).app X) ((eG i).app Y) ((eF i).app X') (f (c i))
        (F.map f i) ((eF i).hom.naturality f) (g (c i))
  have hright : ∀ {X Y Y'} (g : X ⟶ G.obj Y) (f : Y ⟶ Y'), Ψ X Y' (g ≫ G.map f) = Ψ X Y g ≫ f :=
    fun {X Y Y'} g f => funext fun i =>
      transposeOf_comp_right (a i) ((eF i).app X) ((eG i).app Y) ((eG i).app Y') (f i)
        (G.map f (c i)) ((eG i).hom.naturality f) (g (c i))
  exact ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => (Equiv.ofBijective (Ψ X Y) (hΨ X Y)).symm
      homEquiv_naturality_left_symm := fun f g => hleft f g
      homEquiv_naturality_right := fun {X Y Y'} f g => (hΨ X Y').1 <| by
        rw [hright, ← Equiv.ofBijective_apply (Ψ X Y') (hΨ X Y'), Equiv.apply_symm_apply]
        exact congrArg (· ≫ g) ((Equiv.ofBijective (Ψ X Y) (hΨ X Y)).apply_symm_apply f).symm }⟩

end Blocks

section Exact

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- The counit of a left derived functor of an exact functor is invertible. -/
theorem isIso_counit_of_preservesHomology (h : HasUpperResolutions C Q D ls ν)
    {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] [F.PreservesHomology]
    {hF : IsDegreeBounded C Q D F}
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (α : (scaledQuasiIso C Q D ls ν).Q ⋙ K ⟶ termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q)
    [K.IsLeftDerivedFunctor α (scaledQuasiIso C Q D ls ν)] (X : Cplx C Q D ls ν) :
    IsIso (α.app X) := by
  let W := scaledQuasiIso C Q D ls ν
  obtain ⟨R, π, hR, hπ⟩ := exists_resolution_cplx C Q D ls ν h X
  have := isIso_counit_app h α R hR
  have : IsIso (W.Q.map π) :=
    Localization.inverts W.Q W _ ((scaledQuasiIso_iff C Q D ls ν π).2 hπ)
  have : IsIso ((W.Q ⋙ K).map π) := inferInstanceAs (IsIso (K.map (W.Q.map π)))
  have hq : QuasiIso ((termwise F hF).map π).hom :=
    inferInstanceAs (QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map π.hom))
  have : IsIso ((termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q).map π) :=
    Localization.inverts (scaledQuasiIso C Q D ls' ν').Q (scaledQuasiIso C Q D ls' ν') _
      ((scaledQuasiIso_iff C Q D ls' ν' _).2 hq)
  exact IsIso.of_isIso_fac_left (α.naturality π)

/-- **Derived tensor products with dual bimodules are adjoint.** -/
theorem nonempty_adjunction_of_dualPairing (hres : HasUpperResolutions C Q D ls ν)
    (hres' : HasUpperResolutions C Q D ls' ν')
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {P' : RightGradedModuleCat.GradedBimodule (grading C Q D ls' ν') (grading C Q D ls ν) ℤ}
    (h : DualPairing P P')
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {K' : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls ν}
    (hK : IsDerivedTensor P K) (hK' : IsDerivedTensor P' K') : Nonempty (K ⊣ K') := by
  obtain ⟨hP, hK⟩ := hK
  obtain ⟨hP', α, hα⟩ := hK'
  let adj₀ : tensorWith P ⊣ tensorWith P' := h.adjunction _ _ _ _
    (TensorProductAlgebra.flip_flip Q _) (TensorProductAlgebra.flip_flip Q _)
  let adj₁ := FurtherTheory.WebsterCups.bimoduleAdjunction
    (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D) P'
    (TensorProductAlgebra.flip_flip Q _) (TensorProductAlgebra.flip_flip Q _)
  have : PreservesFiniteLimits (tensorWith P') :=
    ⟨fun _ _ _ => (adj₀.rightAdjoint_preservesLimits).preservesLimitsOfShape⟩
  have : PreservesFiniteColimits (tensorWith P') :=
    ⟨fun _ _ _ => (adj₁.leftAdjoint_preservesColimits).preservesColimitsOfShape⟩
  let adj : termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ⊣
      termwise (tensorWith P') (isDegreeBounded_tensorWith C Q D P') :=
    adj₀.mapComplexes.restrictFullyFaithful (ObjectProperty.fullyFaithfulι _)
      (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)
  have := isIso_counit_of_preservesHomology hres' α
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact FurtherTheory.WebsterCups.nonempty_adjunction_of_isLeftDerived hres adj (asIso α) hK

end Exact

section FirstPlace

open scoped Classical

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- The shift `(-a)[-t]` of `𝒱^λ` is left adjoint to `(a)[t]`. -/
theorem nonempty_adjunction_shiftAll {l : ℕ} (ls : Fin l → I → ℕ) (a t : ℤ) :
    Nonempty (shiftAll C Q D ls (-a) (-t) ⊣ shiftAll C Q D ls a t) :=
  nonempty_adjunction_of_factors Function.injective_id
    (fun ν => FurtherTheory.WebsterCups.shiftAdjunction C Q D ls ν a t)
    (fun _ => Iso.refl _) (fun _ => Iso.refl _) fun _ j h => (h j rfl).elim

variable [NeZero D] {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}

/-- **A cap at the first place, shifted by `(-2⟨μ, ρ⟩)[2ρ^∨(μ)]`, is left adjoint to the cup**, for
all labels and all outer strands. -/
theorem nonempty_adjunction_cap_cup_zero (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hd : lamPlus (0 : Fin (l + 1)).succ =
      dualWeight C w (lamPlus (0 : Fin (l + 1)).castSucc))
    {Φ : Cat C Q D (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ⥤ Cat C Q D lamPlus}
    (hΦ : IsCup C D Q w lamPlus 0 Φ)
    {Ψ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip (0 : Fin (l + 1)))}
    (hΨ : IsCap C D Q w lamPlus 0 Ψ) :
    Nonempty (Ψ ⋙ shiftAll C Q D _ (-(D * twoRho C w (lamPlus (0 : Fin (l + 1)).castSucc)))
      (twoRhoCheck C w (lamPlus (0 : Fin (l + 1)).castSucc)) ⊣ Φ) := by
  have hres := fun {n : ℕ} (ls : Fin n → I → ℕ) ν =>
    hasUpperResolutions_of_isFiniteType (Q := Q) (D := D) hC ls ν
  have hex : IsExactGraded C Q D Φ := isExactGraded_isCup (fun ν => by
    obtain ⟨K, hK, -⟩ := hΦ.1 ν
    exact ⟨K, hK, isBlockExactGraded_of_isDerivedTensor C Q D (hres _ _) _ hK⟩) hΦ
  obtain ⟨hΦ, hz⟩ := hΦ
  choose K hK eΦ using hΦ
  choose K' hK' eΨ using hΨ
  set a : ℤ := D * twoRho C w (lamPlus (0 : Fin (l + 1)).castSucc)
  set t : ℤ := ((twoRhoCheck C w (lamPlus (0 : Fin (l + 1)).castSucc) : ℕ) : ℤ)
  have hadj : ∀ ν, Nonempty (K' ν ⊣ K ν) := fun ν => by
    obtain rfl : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
    obtain ⟨h⟩ := nonempty_dualPairing (Q := Q) (D := D) (ν := ν) hC hw hd
      (hasCapModules_of_isLongestWord C Q D w lamPlus 0 hw hd ν)
    exact nonempty_adjunction_of_dualPairing (hres _ _) (hres _ _) h (hK' ν) (hK ν)
  obtain ⟨h₁⟩ : Nonempty (Ψ ⊣ Φ ⋙ shiftAll C Q D lamPlus (-a) t) :=
    nonempty_adjunction_of_factors (c := fun ν => ν + capContent C w lamPlus 0)
      (add_left_injective _) (fun ν => (hadj ν).some) (fun ν => (eΨ ν).some)
      (fun ν => Functor.isoWhiskerRight (eΦ ν).some (shift C Q D lamPlus _ (-a) t) ≪≫
        Functor.isoWhiskerLeft (Pi.eval _ ν ⋙ K ν) (derivedShiftAdd C Q D lamPlus _ a (-t) (-a) t ≪≫
          eqToIso (by rw [add_neg_cancel, neg_add_cancel]) ≪≫ derivedShiftZero C Q D lamPlus _) ≪≫
        Functor.rightUnitor _)
      fun Y μ hμ => isZero_shift C Q D _ _ _ _ (hz μ (forall_add_capContent_ne.1 hμ) Y)
  obtain ⟨h₂⟩ := nonempty_adjunction_shiftAll (C := C) (Q := Q) (D := D)
    (lamPlus ∘ gapSkip (0 : Fin (l + 1))) a (-t)
  obtain ⟨e⟩ := classOf_eq_iff.1 (classOf_shiftAll_natural hex a (-t))
  rw [neg_neg] at h₂
  exact ⟨(h₁.comp h₂).ofNatIsoRight <|
    Functor.isoWhiskerRight e (shiftAll C Q D lamPlus (-a) t) ≪≫
      Functor.isoWhiskerLeft Φ (shiftAllAdd C Q D lamPlus a (-t) (-a) t ≪≫
        eqToIso (by rw [add_neg_cancel, neg_add_cancel]) ≪≫ shiftAllZero C Q D lamPlus) ≪≫
      Functor.rightUnitor Φ⟩

end FirstPlace

end FurtherNotions.WebsterTrace

end
