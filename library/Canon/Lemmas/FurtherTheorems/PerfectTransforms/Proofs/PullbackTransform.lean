import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.FreeRestriction
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.KernelPushforward
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.LinearComposite

/-!
# Integral transforms of pulled back kernels

Let `A ⟶ B ⟶ B'` and `B ⟶ D ⟶ E` be monoidal functors with `B ⟶ B' ⟶ E` equal to `B ⟶ D ⟶ E`, and
let `C ⟶ D` be one under `A`.  Suppose that `B ⟶ B'`, `D ⟶ E` and `C ⟶ D` have linear right
adjoints that preserve small colimits, and that transforms from `E` to the functors `B' ⟶ D` linear
over `B` are an equivalence.  Then the transform of a kernel in `D` for functors `B ⟶ C` linear over
`A`, restricted to `B'` along the right adjoint of `B ⟶ B'`, is the transform of its image in `E`.
Over the base `B` this is the case of functors out of the base; one restricts along `A ⟶ B` and
follows by the right adjoint of `C ⟶ D`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_restriction_pullback`.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  fullSubcomplex
open InfinityCat InfinityCat.leftModuleOfFunctor IntegralKernel

namespace FurtherTheorems.PerfectTransforms

/-- Families of maps into a pullback agree when their composites with the projections do. -/
theorem hom_ihom_ext {M P X Y Z W : SSet.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) {a b : W ⟶ (ihom M).obj P}
    (h₁ : a ≫ (ihom M).map fst = b ≫ (ihom M).map fst)
    (h₂ : a ≫ (ihom M).map snd = b ≫ (ihom M).map snd) : a = b :=
  uncurry_injective (h.hom_ext
    (by rw [← uncurry_natural_right, ← uncurry_natural_right, h₁])
    (by rw [← uncurry_natural_right, ← uncurry_natural_right, h₂]))

/-- Colimit-preserving linear functors lie over the base. -/
@[reassoc]
theorem cocontinuousLinearFunctors_ι_map {A M E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {s : E ⟶ A} : (cocontinuousLinearFunctors.{w} p r s).ι ≫ (ihom M).map s =
      SSet.const (homVertexEquiv M A r) := by
  have hle : cocontinuousLinearFunctors.{w} p r s ≤ sections s r := inf_le_left.trans inf_le_left
  rw [← Subcomplex.homOfLE_ι hle, Category.assoc, fibre_ι_comp, comp_const]

variable {A B B' C D E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qB' : B' ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {qD : D ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {b : B ⟶ B'} {g : A ⟶ C} {hB : B ⟶ D} {hB' : B' ⟶ E}
  {hC : C ⟶ D} {k : D ⟶ E}

/-- **Transforms of pulled back kernels.** The restriction along the linear right adjoint of `b` of
the transform of a kernel in `D` is the transform of its image under `k`. -/
theorem exists_restriction_pullback (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqB' : IsDeltaMonoidal 1 qB') (hqC : IsDeltaMonoidal 1 qC)
    (hqD : IsDeltaMonoidal 1 qD) (hqE : IsDeltaMonoidal 1 qE)
    (hf : IsMonoidalFunctor p qB f) (hb : IsMonoidalFunctor qB qB' b)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB qD hB)
    (hhB' : IsMonoidalFunctor qB' qE hB') (hhC : IsMonoidalFunctor qC qD hC)
    (hk : IsMonoidalFunctor qD qE k) (hfg : f ≫ hB = g ≫ hC) (hsq : b ≫ hB' = hB ≫ k)
    (hBc : SSet.PreservesSmallColimits.{w} (fibreMap hB hhB.1 (NDelta.corolla 1)))
    (hB'c : SSet.PreservesSmallColimits.{w} (fibreMap hB' hhB'.1 (NDelta.corolla 1)))
    (hkc : SSet.PreservesSmallColimits.{w} (fibreMap k hk.1 (NDelta.corolla 1)))
    [hC₀ : Quasicategory (deltaUnderlying 1 qC : SSet.{u})]
    [hD₀ : Quasicategory (deltaUnderlying 1 qD : SSet.{u})]
    [hE₀ : Quasicategory (deltaUnderlying 1 qE : SSet.{u})]
    -- the linear right adjoint of `hC` over `A`
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qD (g ≫ hC)}
    (hφ : φ ≫ arrow qD (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN : Quasicategory (leftModuleOfFunctor qD (g ≫ hC))}
    {R : leftModuleOfFunctor qD (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    {a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (ha : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g)
      (toAlgebra qD (g ≫ hC)) a)
    (hR : SSet.PreservesSmallColimits.{w} ha.2.1.underlying)
    -- the linear right adjoint of `b` over `B`
    {β : leftModuleOfFunctor qB (𝟙 B) ⟶ leftModuleOfFunctor qB' (𝟙 B ≫ b)}
    (hβ : β ≫ arrow qB' (𝟙 B ≫ b) = arrow qB (𝟙 B) ≫ (ihom (Δ[1] : SSet.{u})).map b)
    {hMb : Quasicategory (leftModuleOfFunctor qB (𝟙 B))}
    {hNb : Quasicategory (leftModuleOfFunctor qB' (𝟙 B ≫ b))}
    {Rb : leftModuleOfFunctor qB' (𝟙 B ≫ b) ⟶ leftModuleOfFunctor qB (𝟙 B)}
    {ab : InfinityCat.Adjunction (C := ⟨_, hMb⟩) (D := ⟨_, hNb⟩) (ObjectProperty.homMk β)
      (ObjectProperty.homMk Rb)}
    (hab : IsLinearAdjunction qB (M := ⟨_, hMb⟩) (N := ⟨_, hNb⟩) (toAlgebra qB (𝟙 B))
      (toAlgebra qB' (𝟙 B ≫ b)) ab)
    (hRb : SSet.PreservesSmallColimits.{w} hab.2.1.underlying)
    -- the linear right adjoint of `k` over `B`
    {ψ : leftModuleOfFunctor qD hB ⟶ leftModuleOfFunctor qE (hB ≫ k)}
    (hψ : ψ ≫ arrow qE (hB ≫ k) = arrow qD hB ≫ (ihom (Δ[1] : SSet.{u})).map k)
    {hM' : Quasicategory (leftModuleOfFunctor qD hB)}
    {hN' : Quasicategory (leftModuleOfFunctor qE (hB ≫ k))}
    {R' : leftModuleOfFunctor qE (hB ≫ k) ⟶ leftModuleOfFunctor qD hB}
    {r : InfinityCat.Adjunction (C := ⟨_, hM'⟩) (D := ⟨_, hN'⟩) (ObjectProperty.homMk ψ)
      (ObjectProperty.homMk R')}
    (hr : IsLinearAdjunction qB (M := ⟨_, hM'⟩) (N := ⟨_, hN'⟩) (toAlgebra qD hB)
      (toAlgebra qE (hB ≫ k)) r)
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
    {GC : (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩}
    (adjC : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap hC hhC.1 (NDelta.corolla 1)) :
      (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩) GC)
    {G : (⟨_, hE₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap k hk.1 (NDelta.corolla 1)) :
      (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hE₀⟩) G)
    -- transforms out of `B'` over `B` are equivalences
    (hΘ : ∀ Θ, IsIntegralTransform.{w} qB qB' (𝟙 B ≫ b) hB hB' k hk.1 Θ → IsEquivalence Θ) :
    ∃ (hM₁ : Quasicategory (leftModuleOfFunctor qB f))
      (hN₁ : Quasicategory (leftModuleOfFunctor qB' (f ≫ b)))
      (F : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor qB' (f ≫ b))
      (G₁ : leftModuleOfFunctor qB' (f ≫ b) ⟶ leftModuleOfFunctor qB f)
      (a₁ : InfinityCat.Adjunction (C := ⟨_, hM₁⟩) (D := ⟨_, hN₁⟩) (ObjectProperty.homMk F)
        (ObjectProperty.homMk G₁))
      (ha₁ : IsLinearAdjunction p (M := ⟨_, hM₁⟩) (N := ⟨_, hN₁⟩) (toAlgebra qB f)
        (toAlgebra qB' (f ≫ b)) a₁),
      F ≫ arrow qB' (f ≫ b) = arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map b ∧
      SSet.PreservesSmallColimits.{w} ha₁.2.1.underlying ∧
      ∀ {Φ Φ' Ψ}, IsIntegralTransform.{w} p qB f g hB hC hhC.1 Φ →
        IsIntegralTransform.{w} p qB' (f ≫ b) g hB' (hC ≫ k) (hhC.comp_proj hk) Φ' →
        Ψ ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre G₁).app _ →
          AreNaturallyEquivalent Ψ (fibreMap k hk.1 (NDelta.corolla 1) ≫ Φ') := by
  have := quasicategory_nDelta_one.{u}
  have hid := IsMonoidalFunctor.id qB
  have hbi : IsMonoidalFunctor qB qB' (𝟙 B ≫ b) := by rwa [Category.id_comp]
  have hfb : IsMonoidalFunctor p qB' (f ≫ b) :=
    ⟨hf.comp_proj hb, fun e he => hb.2 _ (hf.2 e he)⟩
  have hgD : IsMonoidalFunctor p qD (g ≫ hC) :=
    ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  have := hp.isCoCartesianFibration.1
  have := (hf.isLeftTensored_module hp hqB).isCoCartesianFibration.1
  have := (hfb.isLeftTensored_module hp hqB').isCoCartesianFibration.1
  have hM₁ : Quasicategory (leftModuleOfFunctor qB f) :=
    quasicategory_of_innerFibration (toAlgebra qB f ≫ p)
  have hN₁ : Quasicategory (leftModuleOfFunctor qB' (f ≫ b)) :=
    quasicategory_of_innerFibration (toAlgebra qB' (f ≫ b) ≫ p)
  obtain ⟨t, ht, hta⟩ := exists_isPullback_module (qC := qB) (Category.comp_id f)
  obtain ⟨s, hs, hsa⟩ := exists_isPullback_module (qC := qB') (a := f) (f := 𝟙 B ≫ b)
    (f' := f ≫ b) (by rw [Category.id_comp])
  obtain ⟨m, hm, hma⟩ := exists_isPullback_module (qC := qD) hfg
  obtain ⟨F, G₁, a₁, ha₁, hF, hG₁⟩ := exists_restrict_isLinearAdjunction hp hqB hqB hqB' hf hid hbi
    (Category.comp_id f) (by rw [Category.id_comp]) ht hta hs hsa hab
  have hta' : t ≫ arrow qB (𝟙 B) = arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map (𝟙 B) := by
    rw [hta, CategoryTheory.Functor.map_id, Category.comp_id]
  have hsa' : s ≫ arrow qB' (𝟙 B ≫ b) =
      arrow qB' (f ≫ b) ≫ (ihom (Δ[1] : SSet.{u})).map (𝟙 B') := by
    rw [hsa, CategoryTheory.Functor.map_id, Category.comp_id]
  have hFa : F.hom ≫ arrow qB' (f ≫ b) = arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map b := by
    rw [← hsa, reassoc_of% hF]
    exact (congrArg (t ≫ ·) hβ).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hta))
  have hts : t ≫ source qB (𝟙 B) = source qB f :=
    (source_of_arrow hta').trans (Category.comp_id _)
  have hG₁c : SSet.PreservesSmallColimits.{w} ha₁.2.1.underlying :=
    preservesSmallColimits_of_source (S := s) (a := f) (u' := 𝟙 B') (Φ := Rb) hqB hp hqB' hqB' hqB
      hbi hfb hid hf (IsMonoidalFunctor.id _) hf hs.w hsa' hab.2.1
      (by rw [← hts, reassoc_of% hG₁]; rfl) ha₁.2.1 (preservesSmallColimits_fibreMap_id _) hRb
  refine ⟨hM₁, hN₁, F.hom, G₁.hom, a₁, ha₁, hFa, hG₁c, fun {Φ Φ' Ψ} hΦ hΦ' hΨ => ?_⟩
  have := (isIsofibration_toAlgebra (f := hB) hqB.isCoCartesianFibration
    hqD.isCoCartesianFibration).2.2.1
  have := (isIsofibration_toAlgebra (f := g) hp.isCoCartesianFibration
    hqC.isCoCartesianFibration).2.2.1
  have := (hid.isLeftTensored_module hqB hqB).isCoCartesianFibration.1
  have := (hbi.isLeftTensored_module hqB hqB').isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qB' (f ≫ b)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying qB (toAlgebra qB (𝟙 B)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying qB (toAlgebra qB' (𝟙 B ≫ b)) : SSet.{u}) :=
    quasicategory_fibre _ _
  -- restriction along `b`, over `B` and over `A`
  obtain ⟨hL₀, hL₁, Rr, -, hRr, -, -⟩ := exists_adjoint_restrictions.{w}
    (s := toAlgebra qD hB) hab hRb
  obtain ⟨hL₂, hL₃, Rr', -, hRr', -, -⟩ := exists_adjoint_restrictions.{w}
    (s := toAlgebra qC g) ha₁ hG₁c
  -- restriction along `f`
  obtain ⟨Res₁, hRes₁⟩ := exists_restriction hqB hp hqB hqB hqD hid hf hhB hf hid hgD ht.w hta'
    hm.w hma hfg (preservesSmallColimits_fibreMap_id.{w} _)
  obtain ⟨Res₂, hRes₂⟩ := exists_restriction hqB hp hqB' hqB' hqD hbi hfb hhB hf
    (IsMonoidalFunctor.id _) hgD hs.w hsa' hm.w hma hfg (preservesSmallColimits_fibreMap_id.{w} _)
  -- following by the linear right adjoint of `hC`
  have hval := IsLinearAdjunction.isRightAdjointValue hp hqC hqD hg hhC hφ ha
  let L₁ := cocontinuousPostcomposition.{w} (r := toAlgebra qB f) ha.2.1 hR
  let L₂ := cocontinuousPostcomposition.{w} (r := toAlgebra qB' (f ≫ b)) ha.2.1 hR
  have hL₁ : L₁ ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map R := rfl
  have hL₂ : L₂ ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map R := rfl
  -- the square of restrictions
  have hsquare : (Res₁ ≫ L₁) ≫ Rr' = Rr ≫ Res₂ ≫ L₂ := by
    have hRes : Res₁ ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre G₁.hom).app _ =
        Rr ≫ Res₂ ≫ Subcomplex.ι _ := by
      refine hom_ihom_ext hm ?_ ?_
      · have h₁ := (MonoidalClosed.pre G₁.hom).naturality m
        simp only [Category.assoc]
        rw [← h₁, reassoc_of% hRes₁, hRes₂, reassoc_of% hRr]
        have h₂ := congrArg (fun x => (MonoidalClosed.pre x).app (leftModuleOfFunctor qD hB)) hG₁
        simp only [MonoidalClosed.pre_map, NatTrans.comp_app] at h₂
        exact congrArg (Subcomplex.ι _ ≫ ·) h₂
      · simp only [Category.assoc]
        have h₁ := (MonoidalClosed.pre G₁.hom).naturality (toAlgebra qD (g ≫ hC))
        rw [← h₁, cocontinuousLinearFunctors_ι_map_assoc, cocontinuousLinearFunctors_ι_map]
        rw [const_comp, comp_const, comp_const, comp_const]
        exact congrArg (fun x => SSet.const (homVertexEquiv _ A x)) ha₁.2.1.1
    refine (cancel_mono (Subcomplex.ι _)).1 ?_
    have h₁ := (MonoidalClosed.pre G₁.hom).naturality R
    simp only [Category.assoc]
    rw [hRr', hL₂, reassoc_of% hL₁, h₁]
    simpa only [Category.assoc] using congrArg (· ≫ (ihom _).map R) hRes
  -- the transforms over `B`
  obtain ⟨Θ, hΘ₁, -, -⟩ := exists_isIntegralTransform_of_linearAdjunction hqB hqB' hqD hqE hbi hhB
    hhB' hk (by rw [Category.id_comp, hsq]) hψ hr hR' hB'c hEK hP hPc
  obtain ⟨T, hT, hTR⟩ := exists_restriction_free hqB hqB' hqD hqE hb hhB hk hsq hBc hkc hβ hab hRb
    hψ hr hR' hDK hQ hQc hEK hP hPc adj hΘ₁ (hΘ Θ hΘ₁)
  have hTΘ := hTR (T ≫ Rr) (by rw [Category.assoc, hRr])
  -- the transforms over `A`
  have hΘ' : IsIntegralTransform p qB' (f ≫ b) g hB' (hC ≫ k) (hhC.comp_proj hk)
      ((Θ ≫ Res₂) ≫ L₂) :=
    isIntegralTransform_comp hp hqC hqD hqE hg hhC hφ a.ι₀_counit a.ι₁_counit ha.2.2.2.1 hval _
      (exists_rightAdjoint_comp _ adjC adj)
      (isIntegralTransform_of_restricted hsa' hma hfb hgD hhB' (by simp) hfg (Category.id_comp _)
        hΘ₁ ((Category.assoc _ _ _).trans (congrArg (Θ ≫ ·) hRes₂)))
      ((Category.assoc _ _ _).trans (congrArg ((Θ ≫ Res₂) ≫ ·) hL₂))
  have hT' : IsIntegralTransform p qB f g hB (hC ≫ 𝟙 _)
      ((congrArg (· ≫ qD) (Category.comp_id hC)).trans hhC.1) ((T ≫ Res₁) ≫ L₁) :=
    isIntegralTransform_comp hp hqC hqD hqD hg hhC hφ a.ι₀_counit a.ι₁_counit ha.2.2.2.1 hval _
      ⟨hC₀, hD₀, GC.hom, by
        have e : fibreMap (hC ≫ 𝟙 _) ((congrArg (· ≫ qD) (Category.comp_id hC)).trans hhC.1)
            (NDelta.corolla.{u} 1) = fibreMap hC hhC.1 (NDelta.corolla 1) :=
          (cancel_mono (fibre qD (NDelta.corolla.{u} 1)).ι).1
            (congrArg ((fibre qC (NDelta.corolla.{u} 1)).ι ≫ ·) (Category.comp_id hC))
        rw [e]
        exact ⟨adjC⟩⟩
      (isIntegralTransform_of_restricted hta' hma hf hgD hhB (by simp) hfg (Category.id_comp _)
        hT ((Category.assoc _ _ _).trans (congrArg (T ≫ ·) hRes₁)))
      ((Category.assoc _ _ _).trans (congrArg ((T ≫ Res₁) ≫ ·) hL₁))
  obtain rfl : Ψ = Φ ≫ Rr' := (cancel_mono (Subcomplex.ι _)).1 (by rw [hΨ, Category.assoc, hRr'])
  have key : ∀ {c : C ⟶ D} (h : c ≫ qD = qC)
      (Ψ : (deltaUnderlying 1 qD : SSet.{u}) ⟶ cocontinuousLinearFunctors.{w} p
        (toAlgebra qB f) (toAlgebra qC g)), c = hC →
      IsIntegralTransform p qB f g hB c h Ψ → AreNaturallyEquivalent Φ Ψ := by
    rintro c h Ψ rfl hΨ
    exact hΦ.areNaturallyEquivalent hp hqB hqC hqD hΨ
  have h₁ := (key _ _ (Category.comp_id hC) hT').comp_right Rr'
  have h₂ := (hΘ'.areNaturallyEquivalent hp hqB' hqC hqE hΦ').comp_left
    (fibreMap k hk.1 (NDelta.corolla 1))
  have h₃ := hTΘ.comp_right (Res₂ ≫ L₂)
  refine h₁.trans ((congrArg₂ AreNaturallyEquivalent ?_ ?_).mp h₃ |>.trans h₂)
  · rw [Category.assoc, ← hsquare]
    simp only [Category.assoc]
  · simp only [Category.assoc]

end FurtherTheorems.PerfectTransforms
