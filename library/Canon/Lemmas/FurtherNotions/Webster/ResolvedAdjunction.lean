import Canon.Lemmas.FloerLinks.Webster.Moves.TruncatedComposite
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# The right adjoint of a derived functor out of a block of vector spaces

Let every module of a first block be projective, as over a field, and let the functor `F` from it
to a second block have a finite resolution by functors with exact right adjoints, which form a
finite complex `Φ`. The derived functor of `F` is then left adjoint to the totalisation of `Φ`. If
on projective modules `Φ` has only one cohomology, in one degree, and this is a functor `E`, that
right adjoint is the left derived functor of `E` with a shift.

## Main results

* `FurtherNotions.Webster.nonempty_adjunction_shift_of_resolution`: the adjunction.
-/

universe u v

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace FurtherNotions.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster FloerLinks.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
  {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
  {E : Mod C Q D ls' ν' ⥤ Mod C Q D ls ν} [E.Additive] {hE : IsDegreeBounded C Q D E}
  {Ψ : Mod C Q D ls ν ⥤ CochainComplex (Mod C Q D ls' ν') ℤ} [Ψ.Additive] [HasTotals Ψ]
  {Φ : Mod C Q D ls' ν' ⥤ CochainComplex (Mod C Q D ls ν) ℤ} [Φ.Additive] [HasTotals Φ]
  (ε : Ψ ⟶ F ⋙ HomologicalComplex.single _ (up ℤ) 0) (s : Finset ℤ)
  (e : ∀ (p : ℤ) (M : Mod C Q D ls ν) (N : Mod C Q D ls' ν'),
    ((Ψ.obj M).X p ⟶ N) ≃+ (M ⟶ (Φ.obj N).X (-p)))
  (hleft : ∀ (p : ℤ) {M M' : Mod C Q D ls ν} (N : Mod C Q D ls' ν') (a : M ⟶ M')
    (g : (Ψ.obj M').X p ⟶ N), e p M N ((Ψ.map a).f p ≫ g) = a ≫ e p M' N g)
  (hright : ∀ (p : ℤ) (M : Mod C Q D ls ν) {N N' : Mod C Q D ls' ν'}
    (g : (Ψ.obj M).X p ⟶ N) (b : N ⟶ N'),
    e p M N' (g ≫ b) = e p M N g ≫ (Φ.map b).f (-p))
  (hd : ∀ (p : ℤ) (M : Mod C Q D ls ν) (N : Mod C Q D ls' ν')
    (g : (Ψ.obj M).X (p + 1) ⟶ N),
    e p M N ((Ψ.obj M).d p (p + 1) ≫ g) =
      p.negOnePow • (e (p + 1) M N g ≫ (Φ.obj N).d (-(p + 1)) (-p)))
  (a t : ℤ) (η : Φ ⟶ placedAt (E ⋙ gradingShift C Q D ls ν (-a)) t)

include ε hleft hright hd η in
/-- **The right adjoint of a derived functor out of vector spaces**: if `F` has the finite
resolution `Ψ` by functors with the exact right adjoints `Φ` of bounded degree, and `η` identifies
the cohomology of `Φ N` with the shifted value of `E` in the one degree `-t` for projective `N`,
then the derived functor of `F` is left adjoint to that of `E` followed by the shift `(a)[t]`. -/
theorem nonempty_adjunction_shift_of_resolution
    (hproj : ∀ M : Mod C Q D ls ν, Projective M) (hres : HasUpperResolutions C Q D ls ν)
    (hres' : HasUpperResolutions C Q D ls' ν') (hs : (0 : ℤ) ∈ s)
    (hΨ : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q))
    (hΦ : ∀ (N : Mod C Q D ls' ν') (p : ℤ), p ∉ s → IsZero ((Φ.obj N).X (-p)))
    (hΨb : ∀ q, IsDegreeBounded C Q D (Ψ ⋙ HomologicalComplex.eval _ (up ℤ) q))
    (hΦb : ∀ q, IsDegreeBounded C Q D (Φ ⋙ HomologicalComplex.eval _ (up ℤ) q))
    [∀ q, (Φ ⋙ HomologicalComplex.eval _ (up ℤ) q).PreservesHomology]
    (hε : ∀ M, QuasiIso (ε.app M))
    (hη : ∀ N : Mod C Q D ls' ν', Projective N → QuasiIso (η.app N))
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {K' : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls ν}
    (hK : IsLeftDerived F hF K) (hK' : IsLeftDerived E hE K') :
    Nonempty (K ⊣ K' ⋙ shift C Q D ls ν a t) := by
  classical
  let W₁ := scaledQuasiIso C Q D ls ν
  let W₂ := scaledQuasiIso C Q D ls' ν'
  let G := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν
  have := preservesHomology_forget C Q D ls ν
  have := preservesHomology_forget C Q D ls' ν'
  have hΦ' : ∀ (N : Mod C Q D ls' ν') (q : ℤ), q ∉ s.image (- ·) → IsZero ((Φ.obj N).X q) :=
    fun N q hq => neg_neg q ▸ hΦ N (-q) fun h => hq (Finset.mem_image.2 ⟨-q, h, neg_neg q⟩)
  let L : Cplx C Q D ls ν ⥤ Cplx C Q D ls' ν' :=
    ObjectProperty.lift _ ((scaledComplexes C Q D ls ν).ι ⋙ finTot Ψ) fun X =>
      scaledComplexes_finTot Ψ s hΨ hΨb X.property
  let R : Cplx C Q D ls' ν' ⥤ Cplx C Q D ls ν :=
    ObjectProperty.lift _ ((scaledComplexes C Q D ls' ν').ι ⋙ finTot Φ) fun Y =>
      scaledComplexes_finTot Φ _ hΦ' hΦb Y.property
  let adj : L ⊣ R := (totalAdjunction e hleft hright hd s hΦ).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)
  let τ : L ⟶ termwise F hF :=
    { app := fun X => ObjectProperty.homMk ((augmentation ε).app X.obj)
      naturality := fun X Y f => ObjectProperty.hom_ext _ ((augmentation ε).naturality f.hom) }
  obtain ⟨α, hα⟩ := hK
  obtain ⟨γ, hγ⟩ := hK'
  have hα' : IsIso α := (NatTrans.isIso_iff_isIso_app α).2 fun X =>
    isIso_counit_app hres α X fun i => hproj _
  have hτ : IsIso (Functor.whiskerRight τ W₂.Q) := (NatTrans.isIso_iff_isIso_app _).2 fun X =>
    Localization.inverts W₂.Q W₂ _ ((scaledQuasiIso_iff C Q D ls' ν' _).2
      (quasiIso_augmentation_cplx ε s hs hΨ (fun M _ => hε M) X fun i => hproj _))
  have hRinv : W₂.IsInvertedBy (R ⋙ W₁.Q) := fun Y Y' g hg => by
    have := (scaledQuasiIso_iff C Q D ls' ν' g).1 hg
    exact Localization.inverts W₁.Q _ _ ((scaledQuasiIso_iff C Q D ls ν (R.map g)).2
      (quasiIso_finTot_map G _ hΦ' g.hom))
  let R' := Localization.lift (R ⋙ W₁.Q) hRinv W₂.Q
  let β : W₂.Q ⋙ R' ≅ R ⋙ W₁.Q := Localization.fac _ hRinv W₂.Q
  let : CatCommSq L W₁.Q W₂.Q K := ⟨asIso (Functor.whiskerRight τ W₂.Q) ≪≫ (asIso α).symm⟩
  let : CatCommSq R W₂.Q W₁.Q R' := ⟨β.symm⟩
  let adj' : K ⊣ R' := adj.localization W₁.Q W₁ W₂.Q W₂ K R'
  -- the comparison of the totalisation of `Φ` with `E`
  obtain ⟨ζ₀, hζ₀⟩ := exists_finTot_to_shift G (s.image (- ·)) η hΦ'
  let ζ : R ⟶ termwise E hE ⋙ shiftComplex C Q D ls ν a t :=
    { app := fun X => ObjectProperty.homMk (ζ₀.app X.obj)
      naturality := fun X Y f => ObjectProperty.hom_ext _ (ζ₀.naturality f.hom) }
  have hζ : ∀ X, IsProjectiveCplx X → IsIso (W₁.Q.map (ζ.app X)) := fun X hX => by
    obtain ⟨b, hb⟩ := exists_forall_isZero_X X
    exact Localization.inverts W₁.Q W₁ _ ((scaledQuasiIso_iff C Q D ls ν _).2
      (hζ₀ X.obj b hb fun i => hη _ (hX i)))
  suffices h : Nonempty (R' ≅ K' ⋙ shift C Q D ls ν a t) from ⟨adj'.ofNatIsoRight h.some⟩
  refine nonempty_natIso_of_resolutions (Q₁ := W₂.Q) (P := fun X => IsProjectiveCplx X)
    (fun Y => ?_) (fun X X' hX _ h => exists_map_eq_of_isProjectiveCplx hX h)
    (fun X hX =>
      haveI := hζ X hX
      haveI := isIso_counit_app hres' γ X hX
      β.app X ≪≫ asIso (W₁.Q.map (ζ.app X)) ≪≫
        ((shift C Q D ls ν a t).mapIso (asIso (γ.app X))).symm)
    fun X X' hX hX' g => ?_
  · obtain ⟨S, π, hS, hπ⟩ := exists_resolution_cplx C Q D ls' ν' hres' Y.as.obj
    have : IsIso (W₂.Q.map π) :=
      Localization.inverts W₂.Q W₂ _ ((scaledQuasiIso_iff C Q D ls' ν' π).2 hπ)
    exact ⟨S, hS, ⟨@asIso _ _ _ _ _ this⟩⟩
  · have := hζ X hX
    have := hζ X' hX'
    have := isIso_counit_app hres' γ X hX
    have := isIso_counit_app hres' γ X' hX'
    have h1 : R'.map (W₂.Q.map g) ≫ β.hom.app X' = β.hom.app X ≫ W₁.Q.map (R.map g) :=
      β.hom.naturality g
    have h2 : W₁.Q.map (R.map g) ≫ W₁.Q.map (ζ.app X') = W₁.Q.map (ζ.app X) ≫
        W₁.Q.map ((termwise E hE ⋙ shiftComplex C Q D ls ν a t).map g) := by
      rw [← W₁.Q.map_comp, ← W₁.Q.map_comp, ζ.naturality]
    have h3 : (shift C Q D ls ν a t).map (W₁.Q.map ((termwise E hE).map g)) ≫
          (shift C Q D ls ν a t).map (inv (γ.app X')) =
        (shift C Q D ls ν a t).map (inv (γ.app X)) ≫
          (shift C Q D ls ν a t).map (K'.map (W₂.Q.map g)) := by
      refine ((shift C Q D ls ν a t).map_comp _ _).symm.trans
        ((congrArg (shift C Q D ls ν a t).map ?_).trans (Functor.map_comp _ _ _))
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (γ.naturality g).symm
    exact comp_three_squares h1 h2 h3

end FurtherNotions.Webster
