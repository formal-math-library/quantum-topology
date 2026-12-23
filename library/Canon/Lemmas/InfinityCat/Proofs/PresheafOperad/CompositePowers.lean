import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.CompositeAlgebras
import Canon.Lemmas.PointedMorita.Proofs.AlgebraChains

/-!
# Symmetric monoidal functors and composite algebras in powers

A symmetric monoidal functor that keeps the colimits by which composite algebras are defined carries
the composite algebras in the powers of its source to those in the powers of its target, and so it
does with chains of them.

## Main results

* `InfinityCat.DeltaAlg.IsComposite.comp_deltaPowerPush`
* `InfinityCat.range_algLevelIncl_le`
* `InfinityCat.DeltaAlg.IsComposite.comp_presheafPowers`: presheaves on small infinity-categories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

namespace InfinityCat

section

variable {V V₁ : SSet.{u}} {q : V ⟶ NFin.{u}} {q₁ : V₁ ⟶ NFin.{u}} {U : V₁ ⟶ V} {n : ℕ}
  {I : Fin n → SimplexCategory} (hU : U ≫ q = q₁)
  (hUc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q (U.app _ e))

section

variable (hq : IsSymmetricMonoidal q) (hq₁ : IsSymmetricMonoidal q₁)
  (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
  (hd : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, PreservesColimitsOfShape
    (nerve (DeltaN.ActCell ξ)ᵒᵖ) (fibreMap U hU (NFin.pt 1)))

include hq hq₁ hg hd

/-- Symmetric monoidal functors that keep the colimits in question keep the composite algebras in
the first power. -/
theorem DeltaAlg.IsComposite.comp_deltaPowerPush_one
    {M : NDelta.over.{u} I ⟶ (deltaPower q₁ n (1 : ℕ) : SSet.{u})}
    (hM : DeltaAlg.IsComposite (deltaPower.proj q₁ n (1 : ℕ)) I M) :
    DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I
      (M ≫ deltaPowerPush hU hUc n (1 : ℕ)) := by
  obtain ⟨C', t', p', sq⟩ : ∃ (C' : SSet.{u}) (t' : C' ⟶ V₁) (p' : C' ⟶ NDelta.{u} n),
    IsPullback t' p' q₁ (NDelta.cut.{u} n) := ⟨_, _, _, .of_hasPullback _ _⟩
  obtain ⟨C, t, p, sr⟩ : ∃ (C : SSet.{u}) (t : C ⟶ V) (p : C ⟶ NDelta.{u} n),
    IsPullback t p q (NDelta.cut.{u} n) := ⟨_, _, _, .of_hasPullback _ _⟩
  obtain ⟨a, ha, hat, hal⟩ := ComparisonTheorems.TCPresentation.exists_evaluation_deltaPower_one
    hq₁.isCoCartesianFibration sq
  obtain ⟨b, hb, hbt, hbl⟩ := ComparisonTheorems.TCPresentation.exists_evaluation_deltaPower_one
    hq.isCoCartesianFibration sr
  obtain ⟨G, hGt, hGp⟩ : ∃ G : C' ⟶ C, G ≫ t = t' ≫ U ∧ G ≫ p = p' :=
    ⟨sr.lift (t' ≫ U) p' (by rw [Category.assoc, hU, sq.w]), sr.lift_fst _ _ _,
      sr.lift_snd _ _ _⟩
  have key : deltaPowerPush hU hUc n (1 : ℕ) ≫ b = a ≫ G := by
    refine sr.hom_ext ?_ ?_
    · rw [Category.assoc, hbt, Category.assoc, hGt, ← Category.assoc a, hat]
      refine comp_lift_const_uncurry _ _ _ _ U ?_
      rw [deltaPowerPush_ι_assoc, whiskerRight_fst, Category.assoc]
    · rw [Category.assoc, hb, Category.assoc, hGp, ha, deltaPowerPush_proj]
  have : SSet.InnerFibration p :=
    ⟨MorphismProperty.of_isPullback sr hq.isCoCartesianFibration.1.mem⟩
  have : SSet.InnerFibration p' :=
    ⟨MorphismProperty.of_isPullback sq hq₁.isCoCartesianFibration.1.mem⟩
  rw [← ha, DeltaAlg.isComposite_comp_iff_of_rlp hal p' I] at hM
  rw [← hb, DeltaAlg.isComposite_comp_iff_of_rlp hbl p I, Category.assoc, key, ← Category.assoc]
  exact hM.comp_functor hq hq₁.isCoCartesianFibration hg hU hUc hd sr sq hGt hGp

/-- **Symmetric monoidal functors that keep the colimits in question keep the composite algebras in
the powers.** -/
theorem DeltaAlg.IsComposite.comp_deltaPowerPush (hg₁ : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q₁ r → HasGoodRelativeTensorProducts r) (hn : 1 ≤ n) {k : SegalGamma}
    {M : NDelta.over.{u} I ⟶ (deltaPower q₁ n k : SSet.{u})}
    (hM : DeltaAlg.IsComposite (deltaPower.proj q₁ n k) I M) :
    DeltaAlg.IsComposite (deltaPower.proj q n k) I (M ≫ deltaPowerPush hU hUc n k) := by
  refine ComparisonTheorems.TCPresentation.isComposite_deltaPower_of_components (m := k) hq hg hn
    ?_ fun β => ?_
  · rw [Category.assoc, deltaPowerPush_proj]
    exact hM.2.2.1.1
  · rw [Category.assoc, ← deltaPowerMap_comp_deltaPowerPush, ← Category.assoc]
    exact ((Bridge.exists_predStable_deltaPower hq₁ hn hg₁).2 _ I _ hM.2.2.1.1
      hM).comp_deltaPowerPush_one hU hUc hq hq₁ hg hd

end

/-- If a map over the base keeps composite algebras, then so it does for families of them. -/
theorem compositeAlg_le_preimage {C C' : SSet.{u}} {p : C ⟶ NDelta.{u} n} {p' : C' ⟶ NDelta.{u} n}
    {f : C' ⟶ C} (hf : f ≫ p = p') (h : ∀ M : NDelta.over.{u} I ⟶ C',
      DeltaAlg.IsComposite p' I M → DeltaAlg.IsComposite p I (M ≫ f)) :
    compositeAlg p' I ≤ (compositeAlg p I).preimage ((ihom (NDelta.over.{u} I)).map f) := by
  subst hf
  rw [← Bridge.predAlg_isComposite, ← Bridge.predAlg_isComposite]
  refine fun Δ x hx => ⟨(congrArg (· ∈ (Subcomplex.ofSimplex _).obj Δ)
    (Bridge.ihom_map_app_app (NDelta.over.{u} I) f p x).symm).mp hx.1, fun v => ?_⟩
  have e := homVertexEquiv_symm_ihom_map f (((ihom (NDelta.over.{u} I)).obj C').map v.op x)
  rw [NatTrans.naturality_apply] at e
  exact (congrArg (DeltaAlg.IsComposite p I) e.symm).mp (h _ (hx.2 v))

/-- Maps of infinity-categories act on the equivalences between chains. -/
theorem range_core_ihom_le {A A' X X' : SSet.{u}} (D : SSet.{u}) {i : A ⟶ X} {i' : A' ⟶ X'}
    {g : A ⟶ A'} {φ : X ⟶ X'} (e : i ≫ φ = g ≫ i') :
    Subcomplex.range ((core ((ihom D).obj A)).ι ≫ (ihom D).map i) ≤
      (Subcomplex.range ((core ((ihom D).obj A')).ι ≫ (ihom D).map i')).preimage
        ((ihom D).map φ) := by
  have e₁ : (ihom D).map i ≫ (ihom D).map φ = (ihom D).map g ≫ (ihom D).map i' := by
    rw [← Functor.map_comp, e, Functor.map_comp]
  rintro Δ _ ⟨x, rfl⟩
  exact ⟨(coreMap ((ihom D).map g)).app Δ x,
    (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ Δ) x.1).symm⟩

/-- A map that keeps composite algebras keeps chains of them. -/
theorem range_algLevelIncl_le (k : SegalGamma) (D : SSet.{u})
    (h : ∀ M : NDelta.over.{u} I ⟶ (deltaPower q₁ n k : SSet.{u}),
      DeltaAlg.IsComposite (deltaPower.proj q₁ n k) I M →
        DeltaAlg.IsComposite (deltaPower.proj q n k) I (M ≫ deltaPowerPush hU hUc n k)) :
    Subcomplex.range (algLevelIncl q₁ n k I D) ≤
      (Subcomplex.range (algLevelIncl q n k I D)).preimage
      ((ihom D).map ((ihom (NDelta.over.{u} I)).map
        ((ihom (gammaUnder.{u}.obj (op k))).map U ▷ _))) := by
  have hle := compositeAlg_le_preimage (deltaPowerPush_proj hU hUc n k) h
  let g : (compositeAlg (deltaPower.proj q₁ n k) I : SSet.{u}) ⟶
      compositeAlg (deltaPower.proj q n k) I := Subcomplex.lift ((compositeAlg _ I).ι ≫
        (ihom (NDelta.over.{u} I)).map (deltaPowerPush hU hUc n k)) (by
          rintro Δ _ ⟨x, rfl⟩
          exact hle Δ x.2)
  refine range_core_ihom_le D (g := g) ?_
  have hg : g ≫ (compositeAlg (deltaPower.proj q n k) I).ι = (compositeAlg _ I).ι ≫
      (ihom (NDelta.over.{u} I)).map (deltaPowerPush hU hUc n k) := Subcomplex.lift_ι _ _
  rw [Category.assoc, ← Functor.map_comp, ← deltaPowerPush_ι hU hUc n k, Functor.map_comp,
    reassoc_of% hg]

end

variable {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
  {φ : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}} {n : ℕ}

/-- **Presheaves keep the composite algebras of small infinity-categories in all powers.** -/
theorem DeltaAlg.IsComposite.comp_presheafPowers (P : PresheafFunctor q φ)
    (hq : IsSymmetricMonoidal q) (hφ : IsEquivalence φ)
    (h : φ ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift)
    (hg₁ : ∀ (D : SSet.{w + 1}) (r : D ⟶ NDelta.{w + 1} 1),
      IsDeltaOfSymmetric CatInftyTimes.proj.{w} r → HasGoodRelativeTensorProducts r) (hn : 1 ≤ n)
    {I : Fin n → SimplexCategory} {k : SegalGamma}
    {M : NDelta.over.{w + 1} I ⟶ (deltaPower CatInftyTimes.proj.{w} n k : SSet.{w + 1})}
    (hM : DeltaAlg.IsComposite (deltaPower.proj CatInftyTimes.proj.{w} n k) I M) :
    DeltaAlg.IsComposite (deltaPower.proj q n k) I
      (M ≫ deltaPowerPush P.functor_proj P.isCoCartesianEdge n k) :=
  hM.comp_deltaPowerPush P.functor_proj P.isCoCartesianEdge hq inferInstance
    (fun D r hr => hasGoodRelativeTensorProducts_of_prLTensor hq.1 hφ h hr)
    (fun ξ => P.preservesColimitsOfShape hq.1 hφ h fun d => by
      have : Small.{w} (DeltaN.{w + 1} n) := small_of_injective ULift.down_injective
      have : Small.{w} (DeltaN.ActCell ξ) := inferInstanceAs (Small.{w} (Subtype _))
      have : Small.{w} (DeltaN.ActCell ξ)ᵒᵖ := small_of_injective Opposite.unop_injective
      exact small_nerve_obj_of_locallySmall _ d) hg₁ hn

end InfinityCat
