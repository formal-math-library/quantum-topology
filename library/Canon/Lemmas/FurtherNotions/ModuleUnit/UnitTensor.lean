import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitAction
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.EquivalentBars
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.FurtherNotions.ModuleTensor.UnitLaw
import Canon.Lemmas.FurtherNotions.ModuleUnit.ActionBilinear
import Canon.Lemmas.FurtherNotions.SelfModule.Presentable

/-!
# The unit of the tensor product of modules

The action of a symmetric monoidal infinity-category on a module in presentable infinity-categories
exhibits this module as the tensor product of the algebra and itself.  The algebra may be replaced
by a module isomorphic to it.

See more: Lurie, *Higher algebra*, Proposition 4.4.3.16.

## Main results

* `InfinityCat.IsSelfAction.isModuleTensorProduct`
* `FurtherNotions.isModuleTensorProduct_mapFst`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

section Bar

variable {A M N N' E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {l' : N' ⟶ A}

/-- An isomorphism of the last factor of a bar construction. -/
noncomputable def barMap (r : M ⟶ A) (e : N ≅ N') (h : e.hom ≫ l' = l) :
    pullback r l ⟶ pullback r l' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e.hom) (by
    rw [Category.assoc, h, pullback.condition])

/-- The first factor stays. -/
@[reassoc (attr := simp)]
theorem barMap_fst (e : N ≅ N') (h : e.hom ≫ l' = l) :
    barMap r e h ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- The last factor is moved. -/
@[reassoc (attr := simp)]
theorem barMap_snd (e : N ≅ N') (h : e.hom ≫ l' = l) :
    barMap r e h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ e.hom :=
  pullback.lift_snd _ _ _

/-- Inverse isomorphisms give inverse isomorphisms. -/
theorem barMap_barMap {e : N ≅ N'} {e' : N' ≅ N} (h : e.hom ≫ l' = l) (h' : e'.hom ≫ l = l')
    (he : e.hom ≫ e'.hom = 𝟙 N) : barMap r e h ≫ barMap r e' h' = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_ <;> simp [he]

/-- Balanced functors restrict along an isomorphism of the last factor. -/
theorem isBalancedCocontinuous_barMap (e : N ≅ N') (h : e.hom ≫ l' = l) {G : pullback r l' ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p r l' G) :
    IsBalancedCocontinuous.{w} p r l (barMap r e h ≫ G) := by
  obtain ⟨hi, H, hH, hHG⟩ := hG
  have h' : e.symm.hom ≫ l = l' := by rw [← h]; simp
  have hJ : barMap r e h ≫ barToBase p r l' = barToBase p r l := by simp [barToBase]
  have hJ' : barMap r e.symm h' ≫ barToBase p r l = barToBase p r l' := by simp [barToBase]
  let β : (tensoredUnderlying p l : SSet.{u}) ≅ tensoredUnderlying p l' :=
    { hom := fibreMap e.hom (by rw [← Category.assoc, h]) _
      inv := fibreMap e.inv (by rw [← h]; simp) _
      hom_inv_id := (cancel_mono (fibre _ _).ι).1 (by simp [fibreMap])
      inv_hom_id := (cancel_mono (fibre _ _).ι).1 (by simp [fibreMap]) }
  refine ⟨fun x hx => hi _ ?_, (𝟙 _ ⊗ₘ β.hom) ≫ H,
    by simpa using hH.conj (Iso.refl _) β (Iso.refl _), ?_⟩
  · have e₁ := barMap_barMap (r := r) h h' e.hom_inv_id
    have e₂ := barMap_barMap (r := r) h' h e.inv_hom_id
    have : IsIso (barMap r e.symm h') := ⟨barMap r e h, e₂, e₁⟩
    refine IsCoCartesianEdge.of_isPullback (t := barMap r e.symm h') (p := barToBase p r l)
      (g := 𝟙 _) (IsPullback.of_horiz_isIso ⟨by rw [hJ', Category.comp_id]⟩) ?_
    exact (congrArg (fun f => IsCoCartesianEdge (barToBase p r l) (f.app _ x)) e₁).mpr hx
  · have k := hHG.comp_left (fibreMap (barMap r e h) hJ (NDelta.pt fun _ => ⦋0⦌))
    have k₁ : fibreMap (barMap r e h) hJ (NDelta.pt fun _ => ⦋0⦌) ≫
        (fibre (barToBase p r l') (NDelta.pt fun _ => ⦋0⦌)).ι =
          (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ barMap r e h :=
      Subcomplex.lift_ι _ _
    have a := FurtherTheory.UnitBar.barEnds_fst_ι p r l
    have a' := FurtherTheory.UnitBar.barEnds_fst_ι p r l'
    have b := FurtherTheory.UnitBar.barEnds_snd_ι p r l
    have b' := FurtherTheory.UnitBar.barEnds_snd_ι p r l'
    have c : β.hom ≫ (tensoredUnderlying p l').ι = (tensoredUnderlying p l).ι ≫ e.hom := by
      simp [β, fibreMap]
    simp only [Category.assoc] at a a' b b'
    have k₂ : fibreMap (barMap r e h) hJ (NDelta.pt fun _ => ⦋0⦌) ≫ barEnds p r l' =
        barEnds p r l ≫ (𝟙 _ ⊗ₘ β.hom) := by
      refine CartesianMonoidalCategory.hom_ext _ _
        ((cancel_mono (tensoredUnderlying p r).ι).1 ?_)
        ((cancel_mono (tensoredUnderlying p l').ι).1 ?_)
      · simp only [Category.assoc, tensorHom_fst_assoc, Category.id_comp, a, a', reassoc_of% k₁,
          barMap_fst]
      · simp only [Category.assoc, tensorHom_snd_assoc, reassoc_of% b, b', c, reassoc_of% k₁,
          barMap_snd]
    rw [reassoc_of% k₁, reassoc_of% k₂] at k
    exact k

/-- Balanced functors correspond under an isomorphism of the last factor. -/
theorem exists_isEquivalence_pre_barMap [Quasicategory E] (e : N ≅ N') (h : e.hom ≫ l' = l) :
    ∃ R : (balancedFunctors.{w} p r l' E : SSet.{u}) ⟶ balancedFunctors.{w} p r l E,
      R ≫ (balancedFunctors.{w} p r l E).ι =
          (balancedFunctors.{w} p r l' E).ι ≫ (MonoidalClosed.pre (barMap r e h)).app E ∧
        InfinityCat.IsEquivalence R := by
  have h' : e.symm.hom ≫ l = l' := by rw [← h]; simp
  have e₁ := barMap_barMap (r := r) h h' e.hom_inv_id
  have e₂ := barMap_barMap (r := r) h' h e.inv_hom_id
  have : IsIso ((MonoidalClosed.pre (barMap r e h)).app E) :=
    ⟨(MonoidalClosed.pre (barMap r e.symm h')).app E, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e₂, MonoidalClosed.pre_id,
        NatTrans.id_app], by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e₁, MonoidalClosed.pre_id,
        NatTrans.id_app]⟩
  refine exists_isEquivalence_restrict_of_iff (isEquivalence_of_isIso _) (fun x => ?_)
    fun a b h ha => IsBalancedCocontinuous.of_areNaturallyEquivalent ha
      (areNaturallyEquivalent_iff_vertexIso.2 (by simpa using h))
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, homVertexEquiv_symm_pre_app]
  refine ⟨isBalancedCocontinuous_barMap e h, fun hx => ?_⟩
  have := isBalancedCocontinuous_barMap e.symm h' hx
  rwa [← Category.assoc, e₂, Category.id_comp] at this

end Bar

open bilinearDomain InfinityCat.bilinearDomain

variable {V M N N' T : SSet.{u}} {q : V ⟶ NFin.{u}} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}

/-- **The algebra is a unit**: its action on a module exhibits the module as the tensor product of
the algebra and itself. -/
theorem _root_.InfinityCat.IsSelfAction.isModuleTensorProduct
    (hV : IsPresentableCommutativeModule.{w} q (selfModule.toBase q) (selfModule.toAlgebra q))
    (hM : IsPresentableCommutativeModule.{w} q sM rM) {act : selfDomain q sM rM ⟶ M}
    (ha : IsSelfAction hM.1 act) :
    IsModuleTensorProduct.{w} q (selfModule.toBase q) (selfModule.toAlgebra q) sM rM sM rM act := by
  have hact := ha.isBilinearFunctor hM
  have hsw := isBilinearFunctor_swap hV.1 hM.1 hact
  obtain ⟨Q, hQ⟩ := exists_isBalancedValue hM.1.comp_eq hV.1.comp_eq
    hM.1.isCoCartesianFibration hsw.2.choose
  have hb := hQ.isBalancedCocontinuous hM.1 hV.1 hM.1.isCoCartesianFibration hsw
  have hq := hM.1.isSymmetricMonoidal
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := id hQ
  refine ⟨⟨hq, (isPresentableCommutativeModule_selfModule_iff ⟨V, q, hq⟩).1 hV⟩, hV, hM, hM,
    ⟨hact.1.trans (Category.comp_id _), hact.2.choose, hact.2.choose_spec.1⟩, Q,
    ⟨_, G, ⟨?_, ?_, ?_⟩, hG, hG₀.trans (Category.assoc _ _ _).symm, hG₁, hGc⟩, hb,
    fun E _ hE => ⟨balancedRestriction hb E, balancedRestriction_ι hb E,
      isEquivalence_balancedRestriction_of_isSelfAction ha hQ hb fun K hK =>
        hasColimitsOfShape_of_isCocomplete hE hK⟩⟩
  · refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _ (swap_sndVar ..)).trans ?_
    first
      | exact bilinearDomain.lift_fstVar ..
      | (simp; done)
      | refine (Category.assoc _ _ _).symm.trans ?_
        refine (eq_whisker (pullback.lift_fst _ _ _) _).trans ?_
        exact pullback.lift_fst _ _ _
      | exact pullback.lift_fst _ _ _
      | with_reducible rfl
  · refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _ (swap_fstVar ..)).trans ?_
    first
      | exact bilinearDomain.lift_sndVar ..
      | (simp; done)
      | refine (Category.assoc _ _ _).symm.trans ?_
        refine (eq_whisker (pullback.lift_snd _ _ _) _).trans ?_
        exact pullback.lift_fst _ _ _
      | exact pullback.lift_snd _ _ _
      | with_reducible rfl
  · refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _ (swap_toBase ..)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    first
      | refine (eq_whisker (bilinearDomain.lift_toBase ..) _).trans ?_
        first
          | exact Category.assoc _ _ _
          | rfl
      | refine (eq_whisker (Category.assoc _ _ _).symm _).trans ?_
        refine (eq_whisker (eq_whisker (pullback.lift_fst _ _ _) _) _).trans ?_
        refine (eq_whisker (pullback.lift_snd _ _ _) _).trans ?_
        first
          | exact Category.assoc _ _ _
          | rfl
      | (simp; done)
      | (simp; rfl)
      | with_reducible rfl

variable {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sN' : N' ⟶ NMarked.{u} Unit} {rN' : N' ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}

/-- **The first factor of a tensor product may be replaced by an isomorphic module.** -/
theorem isModuleTensorProduct_mapFst {P : modulePairs sN' rN' sM rM ⟶ T}
    (h : IsModuleTensorProduct.{w} q sN' rN' sM rM sT rT P)
    (hN : IsPresentableCommutativeModule.{w} q sN rN) (e : N ≅ N') (hs : e.hom ≫ sN' = sN)
    (hr : e.hom ≫ rN' = rN) :
    IsModuleTensorProduct.{w} q sN rN sM rM sT rT
      (bilinearDomain.mapFst sM rM e.hom hs hr ≫ P) := by
  obtain ⟨hq, hN', hM, hT, ⟨hPr, hPs, hPc⟩, Q, ⟨j, G, ⟨hj₁, hj₂, hj₃⟩, hG, hG₀, hG₁, hGc⟩, hb,
    hQ⟩ := h
  have hs' : e.inv ≫ sN = sN' := (Iso.inv_comp_eq _).2 hs.symm
  have hr' : e.inv ≫ rN = rN' := (Iso.inv_comp_eq _).2 hr.symm
  have hj : mapFst sM rM e.hom hs hr ≫ mapFst sM rM e.inv hs' hr' = 𝟙 _ := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_ <;> simp
  have hj' : mapFst sM rM e.inv hs' hr' ≫ mapFst sM rM e.hom hs hr = 𝟙 _ := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_ <;> simp
  let ε : pullback sN NMarked.cut.{u} ≅ pullback sN' NMarked.cut.{u} :=
    { hom := pullback.lift (pullback.fst _ _ ≫ e.hom) (pullback.snd _ _) (by
        rw [Category.assoc, hs, pullback.condition])
      inv := pullback.lift (pullback.fst _ _ ≫ e.inv) (pullback.snd _ _) (by
        rw [Category.assoc, hs', pullback.condition])
      hom_inv_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          e.hom_inv_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp])
      inv_hom_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          e.inv_hom_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]) }
  have hε : ε.hom ≫ commutativeModuleRestrictionToMonoidal q sN' rN' hN'.1.comp_eq =
      commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, commutativeModuleRestrictionToMonoidal,
        commutativeModuleRestrictionToMonoidal, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.assoc, hr]
    · rw [Category.assoc, commutativeModuleRestrictionToMonoidal,
        commutativeModuleRestrictionToMonoidal, pullback.lift_snd, pullback.lift_snd,
        pullback.lift_snd]
  let J := barMap (rightRestrictionToMonoidal q sM rM hM.1.comp_eq) ε hε
  have hJ : J ≫ barToBase (associativeMonoidal q) _ _ = barToBase (associativeMonoidal q) _ _ := by
    simp [J, barToBase]
  refine ⟨hq, hN, hM, hT, ⟨?_, ?_, fun x hx => ?_⟩, J ≫ Q,
    ⟨J ≫ j ≫ mapFst sM rM e.inv hs' hr', J ▷ Δ[1] ≫ G, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, fun x => ?_⟩,
    isBalancedCocontinuous_barMap ε hε hb, fun E _ hE => ?_⟩
  · rw [Category.assoc, hPr, mapFst_toAlgebra]
  · rw [Category.assoc, hPs, mapFst_toBase_assoc]
  · have : IsIso (mapFst sM rM e.inv hs' hr') := ⟨_, hj', hj⟩
    refine hPc _ (IsCoCartesianEdge.of_isPullback (t := mapFst sM rM e.inv hs' hr')
      (p := bilinearDomain.toBase sN rN sM rM) (g := 𝟙 _)
      (IsPullback.of_horiz_isIso ⟨by rw [mapFst_toBase, Category.comp_id]⟩) ?_)
    exact (congrArg (fun f => IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) (f.app _ x))
      hj).mpr hx
  · rw [Category.assoc, Category.assoc, mapFst_sndVar, hj₁, barMap_fst_assoc]
  · rw [Category.assoc, Category.assoc, mapFst_fstVar, reassoc_of% hj₂, barMap_snd_assoc,
      pullback.lift_fst_assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, Category.assoc, mapFst_toBase, hj₃, reassoc_of% hJ]
  · rw [Category.assoc, hG, ← comp_whiskerRight_assoc, hJ]
  · rw [ι₀_comp_assoc, hG₀, Category.assoc, Category.assoc, reassoc_of% hj']
  · rw [ι₁_comp_assoc, hG₁, Category.assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hGc _
  · obtain ⟨R, hR, hR'⟩ := hQ E inferInstance hE
    obtain ⟨S, hS, hS'⟩ := exists_isEquivalence_pre_barMap.{w} (E := E)
      (p := associativeMonoidal q) (r := rightRestrictionToMonoidal q sM rM hM.1.comp_eq) ε hε
    refine ⟨R ≫ S, ?_, hR'.comp hS'⟩
    rw [Category.assoc, hS, reassoc_of% hR, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]

end FurtherNotions
