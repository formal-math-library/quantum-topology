import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.RestrictedTransform
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Colimit
import Canon.Lemmas.InfinityCat.LinearAdjoint.Underlying
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.UnitTransform

/-!
# Transforms of pulled back kernels, for functors out of the base

Let `b : A ⟶ B` and `k : D ⟶ E` be the sides of a commutative square of monoidal functors, with
right adjoints that are linear over `A` and preserve small colimits.  Linear functors out of `A` to
`D` restrict to `B` along the right adjoint of `b`.  If transforms from `E` to the linear functors
out of `B` are an equivalence, this restriction sends the functor of a kernel to that of its image
under `k`: on both sides this is a left adjoint of the right adjoint of `k`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_adjoint_restrictions`: restrictions along adjoint linear
  functors are adjoint.
* `FurtherTheorems.PerfectTransforms.exists_restriction_free`: the transforms.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  fullSubcomplex
open InfinityCat InfinityCat.leftModuleOfFunctor IntegralKernel

namespace FurtherTheorems.PerfectTransforms

/-- **Restrictions along adjoint linear functors are adjoint.** -/
theorem exists_adjoint_restrictions {A E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {s : E ⟶ A}
    [InnerFibration s] {M N : SSet.{u}} {r₀ : M ⟶ A} {r₁ : N ⟶ A} {hM : Quasicategory M}
    {hN : Quasicategory N} {F : M ⟶ N} {G : N ⟶ M}
    {adj : InfinityCat.Adjunction (C := ⟨M, hM⟩) (D := ⟨N, hN⟩) (ObjectProperty.homMk F)
      (ObjectProperty.homMk G)}
    (h : IsLinearAdjunction p (M := ⟨M, hM⟩) (N := ⟨N, hN⟩) r₀ r₁ adj)
    [Quasicategory (tensoredUnderlying p r₀ : SSet.{u})]
    [Quasicategory (tensoredUnderlying p r₁ : SSet.{u})]
    (hG : SSet.PreservesSmallColimits.{w} h.2.1.underlying) :
    ∃ (hL₀ : Quasicategory (cocontinuousLinearFunctors.{w} p r₀ s : SSet.{u}))
      (hL₁ : Quasicategory (cocontinuousLinearFunctors.{w} p r₁ s : SSet.{u}))
      (R : (cocontinuousLinearFunctors.{w} p r₀ s : SSet.{u}) ⟶
        cocontinuousLinearFunctors.{w} p r₁ s)
      (L : (cocontinuousLinearFunctors.{w} p r₁ s : SSet.{u}) ⟶
        cocontinuousLinearFunctors.{w} p r₀ s),
      R ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (MonoidalClosed.pre G).app _ ∧
      L ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (MonoidalClosed.pre F).app _ ∧
      Nonempty (InfinityCat.Adjunction (C := ⟨_, hL₀⟩) (D := ⟨_, hL₁⟩) (ObjectProperty.homMk R)
        (ObjectProperty.homMk L)) := by
  obtain ⟨a⟩ := h.nonempty_underlyingAdjunction
  have hF : SSet.PreservesSmallColimits.{w} h.1.underlying := fun K _ q c hq => a.mapsToColimit hq
  let P₀ : (M ⟶ E) → Prop := fun H =>
    ∃ h : IsLinearFunctor p r₀ s H, SSet.PreservesSmallColimits.{w} h.underlying
  let P₁ : (N ⟶ E) → Prop := fun H =>
    ∃ h : IsLinearFunctor p r₁ s H, SSet.PreservesSmallColimits.{w} h.underlying
  exact ⟨quasicategory_linearFunctorsOn P₀, quasicategory_linearFunctorsOn P₁,
    linearRestriction (P := P₁) (Q := P₀) h.2.1 fun _ _ hH =>
      exists_preservesSmallColimits_comp h.2.1 hG hH,
    linearRestriction (P := P₀) (Q := P₁) h.1 fun _ _ hH =>
      exists_preservesSmallColimits_comp h.1 hF hH, rfl, rfl,
    ⟨h.cocontinuousRestriction (s := s) hF hG⟩⟩

variable {A B D E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qD : D ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {b : A ⟶ B} {h : A ⟶ D} {h' : B ⟶ E} {k : D ⟶ E}

/-- **Kernels pulled back along a square**, for functors out of the base itself: the restriction of
the transform of a kernel along the linear right adjoint of `b` is the transform of its image. -/
theorem exists_restriction_free (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqD : IsDeltaMonoidal 1 qD) (hqE : IsDeltaMonoidal 1 qE) (hb : IsMonoidalFunctor p qB b)
    (hh : IsMonoidalFunctor p qD h) (hk : IsMonoidalFunctor qD qE k) (hsq : b ≫ h' = h ≫ k)
    (hhc : SSet.PreservesSmallColimits.{w} (fibreMap h hh.1 (NDelta.corolla 1)))
    (hkc : SSet.PreservesSmallColimits.{w} (fibreMap k hk.1 (NDelta.corolla 1)))
    [hD₀ : Quasicategory (deltaUnderlying 1 qD : SSet.{u})]
    [hE₀ : Quasicategory (deltaUnderlying 1 qE : SSet.{u})]
    -- the linear right adjoint of `b`
    {φ : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor qB (𝟙 A ≫ b)}
    (hφ : φ ≫ arrow qB (𝟙 A ≫ b) = arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map b)
    {hM : Quasicategory (leftModuleOfFunctor p (𝟙 A))}
    {hN : Quasicategory (leftModuleOfFunctor qB (𝟙 A ≫ b))}
    {R : leftModuleOfFunctor qB (𝟙 A ≫ b) ⟶ leftModuleOfFunctor p (𝟙 A)}
    {a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (ha : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra p (𝟙 A))
      (toAlgebra qB (𝟙 A ≫ b)) a)
    (hR : SSet.PreservesSmallColimits.{w} ha.2.1.underlying)
    -- the linear right adjoint of `k`
    {ψ : leftModuleOfFunctor qD h ⟶ leftModuleOfFunctor qE (h ≫ k)}
    (hψ : ψ ≫ arrow qE (h ≫ k) = arrow qD h ≫ (ihom (Δ[1] : SSet.{u})).map k)
    {hM' : Quasicategory (leftModuleOfFunctor qD h)}
    {hN' : Quasicategory (leftModuleOfFunctor qE (h ≫ k))}
    {R' : leftModuleOfFunctor qE (h ≫ k) ⟶ leftModuleOfFunctor qD h}
    {r : InfinityCat.Adjunction (C := ⟨_, hM'⟩) (D := ⟨_, hN'⟩) (ObjectProperty.homMk ψ)
      (ObjectProperty.homMk R')}
    (hr : IsLinearAdjunction p (M := ⟨_, hM'⟩) (N := ⟨_, hN'⟩) (toAlgebra qD h)
      (toAlgebra qE (h ≫ k)) r)
    (hR' : SSet.PreservesSmallColimits.{w} hr.2.1.underlying)
    -- colimits and tensor products
    (hDK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 qD : SSet.{u}))
    {Q : (deltaUnderlying 1 qD : SSet.{u}) ⊗ (deltaUnderlying 1 qD : SSet.{u}) ⟶
      (deltaUnderlying 1 qD : SSet.{u})} (hQ : IsMonoidalProduct qD Q)
    (hQc : ∀ K, SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const K) ≫ Q))
    (hEK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 qE : SSet.{u}))
    {P : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hP : IsMonoidalProduct qE P)
    (hPc : ∀ K, SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const K) ≫ P))
    {G : (⟨_, hE₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap k hk.1 (NDelta.corolla 1)) :
      (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hE₀⟩) G)
    -- the transform out of `B`
    {Θ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB (𝟙 A ≫ b)) (toAlgebra qD h)}
    (hΘ : IsIntegralTransform p qB (𝟙 A ≫ b) h h' k hk.1 Θ) (hΘe : IsEquivalence Θ) :
    ∃ T, IsIntegralTransform.{w} p p (𝟙 A) h h (𝟙 D) (Category.id_comp _) T ∧
      ∀ Ψ, Ψ ≫ Subcomplex.ι _ = T ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre R).app _ →
        AreNaturallyEquivalent Ψ (fibreMap k hk.1 (NDelta.corolla 1) ≫ Θ) := by
  have hid := IsMonoidalFunctor.id p
  have hhk : IsMonoidalFunctor p qE (h ≫ k) :=
    ⟨hh.comp_proj hk, fun e he => hk.2 _ (hh.2 e he)⟩
  have := quasicategory_nDelta_one.{u}
  have := (isIsofibration_toAlgebra (f := h) hp.isCoCartesianFibration
    hqD.isCoCartesianFibration).2.2.1
  have hbi : IsMonoidalFunctor p qB (𝟙 A ≫ b) := by rwa [Category.id_comp]
  have := (hid.isLeftTensored_module hp hp).isCoCartesianFibration.1
  have := (hbi.isLeftTensored_module hp hqB).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qB (𝟙 A ≫ b)) : SSet.{u}) :=
    quasicategory_fibre _ _
  obtain ⟨hL₀, hL₁, Rr, Rl, hRr, hRl, ⟨ar⟩⟩ := exists_adjoint_restrictions.{w}
    (s := toAlgebra qD h) ha hR
  have hhkc : SSet.PreservesSmallColimits.{w} (fibreMap (h ≫ k) hhk.1 (NDelta.corolla 1)) :=
    have e : fibreMap (h ≫ k) hhk.1 (NDelta.corolla.{u} 1) =
        fibreMap h hh.1 (NDelta.corolla 1) ≫ fibreMap k hk.1 (NDelta.corolla 1) :=
      (cancel_mono (deltaUnderlying 1 qE).ι).1 rfl
    e ▸ PresentableObj.preservesSmallColimits_comp hhc hkc
  obtain ⟨Φ, T, hΦ, hT, hTe, e⟩ := exists_transform_self hp hqD hqE hh hhk hk
    (Category.id_comp _) hhc hhkc hψ hr hR' hDK hQ hQc hEK hP hPc adj
  have hΘl : IsIntegralTransform p p (𝟙 A) h (h ≫ k) k hk.1 (Θ ≫ Rl) :=
    isIntegralTransform_of_restricted (a := 𝟙 A) (R := 𝟙 _) hφ (Category.id_comp _) hid hh hhk rfl
      (Category.id_comp _) hsq hΘ (by
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc, hRl])
  obtain ⟨L, ⟨aL⟩, hL⟩ := exists_leftAdjoint_square G ar (ΦC := ObjectProperty.homMk Θ)
    (ΦD := ObjectProperty.homMk T) hΘe hTe
    (e.symm.trans (hΦ.areNaturallyEquivalent hp hp hqD hqE hΘl))
  refine ⟨T, hT, fun Ψ hΨ => ?_⟩
  obtain rfl : Ψ = T ≫ Rr := (cancel_mono (Subcomplex.ι _)).1 (by rw [hΨ, Category.assoc, hRr])
  exact hL.symm.trans ((aL.areNaturallyEquivalent_of_rightAdjoint adj).comp_right Θ)

end FurtherTheorems.PerfectTransforms
