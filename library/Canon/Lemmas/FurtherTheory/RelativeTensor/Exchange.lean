import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitLaw
import Canon.Lemmas.InfinityCat.EquivalencePreimage

/-!
# Exchanging the factors of a relative tensor product

The tensor product of `M` and `N` over a monoidal infinity-category `A` is that of `N` and `M` over
the reverse of `A`: the two bar constructions are isomorphic, and the isomorphism keeps balanced
functors.  So the unit law holds on the other side as well.

## Main results

* `FurtherTheory.exists_isEquivalence_restriction_exchange`: restriction to the balanced functors,
  with the factors exchanged.
* `FurtherTheory.IsRelativeTensor.exchange`
* `FurtherTheory.exists_isRelativeTensor_unit_left`: the tensor product of `A` and `N` over `A`
  is `N`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A M N E T : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- An isomorphism over the base keeps coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isIso {X Y S : SSet.{w + 1}} (s : X ≅ Y) {q : Y ⟶ S}
    {q' : X ⟶ S} (h : s.hom ≫ q = q') {e : X _⦋1⦌} (he : IsCoCartesianEdge q' e) :
    IsCoCartesianEdge q (s.hom.app _ e) := by
  subst h
  intro n σ τ w hσ
  obtain ⟨L, h₁, h₂⟩ := he n (σ ≫ s.inv) τ (by simpa using w)
    ((congrArg (s.inv.app _) hσ).trans (by simp))
  exact ⟨L ≫ s.hom, by rw [← Category.assoc, h₁]; simp, by simpa using h₂⟩

/-- The first entry of a pair. -/
theorem barEnds_fst (p : A ⟶ NDelta.{w + 1} 1) (r : M ⟶ A) (l : N ⟶ A) :
    barEnds p r l ≫ fst _ _ ≫ (tensoredUnderlying p r).ι = (fibre _ _).ι ≫ pullback.fst r l :=
  rfl

/-- The second entry of a pair. -/
theorem barEnds_snd (p : A ⟶ NDelta.{w + 1} 1) (r : M ⟶ A) (l : N ⟶ A) :
    barEnds p r l ≫ snd _ _ ≫ (tensoredUnderlying p l).ι = (fibre _ _).ι ≫ pullback.snd r l :=
  rfl

/-- Exchanging the factors is compatible with the reversal of the base. -/
theorem pullbackSymmetry_hom_barToBase (p : A ⟶ NDelta.{w + 1} 1) (r : M ⟶ A) (l : N ⟶ A) :
    (pullbackSymmetry r l).hom ≫ barToBase (reversedMonoidal p) l r =
      reversedMonoidal (barToBase p r l) := by
  simp only [barToBase, reversedMonoidal, pullbackSymmetry_hom_comp_fst_assoc, Category.assoc]
  rw [← pullback.condition_assoc]

/-- Exchanging the factors keeps coCartesian edges. -/
theorem isCoCartesianEdge_pullbackSymmetry {e : (pullback r l) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p r l) e) :
    IsCoCartesianEdge (barToBase (reversedMonoidal p) l r)
      ((pullbackSymmetry r l).hom.app _ e) :=
  isCoCartesianEdge_app_of_isIso _ (pullbackSymmetry_hom_barToBase p r l)
    ((ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff _ _).2 he)

/-- On pairs, exchanging the factors exchanges the two entries. -/
theorem exists_iso_barEnds (p : A ⟶ NDelta.{w + 1} 1) (r : M ⟶ A) (l : N ⟶ A) :
    ∃ (a : (tensoredUnderlying p r : SSet.{w + 1}) ≅ tensoredUnderlying (reversedMonoidal p) r)
      (b : (tensoredUnderlying p l : SSet.{w + 1}) ≅ tensoredUnderlying (reversedMonoidal p) l)
      (c : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{w + 1}) ≅
        fibre (barToBase (reversedMonoidal p) l r) (NDelta.pt fun _ => ⦋0⦌)),
      a.hom ≫ (tensoredUnderlying (reversedMonoidal p) r).ι = (tensoredUnderlying p r).ι ∧
      b.hom ≫ (tensoredUnderlying (reversedMonoidal p) l).ι = (tensoredUnderlying p l).ι ∧
      c.hom ≫ (fibre _ _).ι = (fibre _ _).ι ≫ (pullbackSymmetry r l).hom ∧
      c.hom ≫ barEnds (reversedMonoidal p) l r =
        barEnds p r l ≫ (β_ _ _).hom ≫ (b.hom ⊗ₘ a.hom) := by
  obtain ⟨a, -, ha, -⟩ := RightTensored.exists_fibre_iso p r 0
  obtain ⟨b, -, hb, -⟩ := RightTensored.exists_fibre_iso p l 0
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_horiz_isIso ⟨pullbackSymmetry_hom_barToBase p r l⟩)
    (NDelta.reverse_app_pt fun _ => ⦋0⦌)
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  ext1
  · refine (cancel_mono (tensoredUnderlying (reversedMonoidal p) l).ι).1 ?_
    have e := congrArg (fun t => barEnds p r l ≫ snd _ _ ≫ t) hb
    have e' := congrArg (· ≫ pullback.fst l r) hc
    simp only [Category.assoc, pullbackSymmetry_hom_comp_fst] at e'
    refine Eq.trans ?_ (e'.trans (e.trans (barEnds_snd p r l)).symm |>.trans ?_)
    · simp only [Category.assoc, barEnds_fst]
    · simp
  · refine (cancel_mono (tensoredUnderlying (reversedMonoidal p) r).ι).1 ?_
    have e := congrArg (fun t => barEnds p r l ≫ fst _ _ ≫ t) ha
    have e' := congrArg (· ≫ pullback.snd l r) hc
    simp only [Category.assoc, pullbackSymmetry_hom_comp_snd] at e'
    refine Eq.trans ?_ (e'.trans (e.trans (barEnds_fst p r l)).symm |>.trans ?_)
    · simp only [Category.assoc, barEnds_snd]
    · simp

/-- A functor that is balanced over the reverse is balanced after the factors are exchanged. -/
theorem isBalancedCocontinuous_exchange {G : pullback l r ⟶ E}
    (h : IsBalancedCocontinuous.{w} (reversedMonoidal p) l r G) :
    IsBalancedCocontinuous.{w} p r l ((pullbackSymmetry r l).hom ≫ G) := by
  obtain ⟨h₁, H, hH, hGH⟩ := h
  obtain ⟨a, b, c, -, -, hc, key⟩ := exists_iso_barEnds p r l
  refine ⟨fun e he => h₁ _ (isCoCartesianEdge_pullbackSymmetry he),
    (β_ _ _).hom ≫ (b.hom ⊗ₘ a.hom) ≫ H, ?_, ?_⟩
  · exact RightTensored.preservesColimitsInEachVariable_braiding
      (by simpa using hH.conj b a (Iso.refl E))
  · have := hGH.comp_left c.hom
    rw [← Category.assoc, hc, Category.assoc, reassoc_of% key] at this
    exact this

/-- The functors that are balanced over the reverse and those that are balanced, with the factors
exchanged, are the same. -/
theorem isBalancedCocontinuous_exchange_iff {G : pullback l r ⟶ E} :
    IsBalancedCocontinuous.{w} p r l ((pullbackSymmetry r l).hom ≫ G) ↔
      IsBalancedCocontinuous.{w} (reversedMonoidal p) l r G := by
  refine ⟨fun h => ?_, isBalancedCocontinuous_exchange⟩
  rw [← RightTensored.reversedMonoidal_reversedMonoidal p] at h
  have := isBalancedCocontinuous_exchange h
  rwa [← Category.assoc, show (pullbackSymmetry l r).hom ≫ (pullbackSymmetry r l).hom = 𝟙 _ by
    ext1 <;> simp, Category.id_comp] at this

/-- If restriction along `P` is an equivalence to the functors that are balanced over the reverse,
then it is one to the balanced functors after the factors are exchanged. -/
theorem exists_isEquivalence_restriction_exchange {P : pullback l r ⟶ T}
    (h : ∃ R : (cocontinuousFunctors.{w} T E : SSet.{w + 1}) ⟶
        balancedFunctors.{w} (reversedMonoidal p) l r E,
      R ≫ (balancedFunctors.{w} (reversedMonoidal p) l r E).ι =
          (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre P).app E ∧
        InfinityCat.IsEquivalence R) :
    ∃ R : (cocontinuousFunctors.{w} T E : SSet.{w + 1}) ⟶ balancedFunctors.{w} p r l E,
      R ≫ (balancedFunctors.{w} p r l E).ι = (cocontinuousFunctors.{w} T E).ι ≫
          (MonoidalClosed.pre ((pullbackSymmetry r l).hom ≫ P)).app E ∧
        InfinityCat.IsEquivalence R := by
  obtain ⟨R, hR, hRe⟩ := h
  let s := pullbackSymmetry r l
  have hv : ∀ {X Y : SSet.{w + 1}} (f : X ⟶ Y) (x : ((ihom Y).obj E) _⦋0⦌),
      (homVertexEquiv X E).symm (((MonoidalClosed.pre f).app E).app _ x) =
        f ≫ (homVertexEquiv Y E).symm x := fun f x => by
    rw [Equiv.symm_apply_eq]
    exact congrArg (((MonoidalClosed.pre f).app E).app _)
      ((homVertexEquiv _ E).apply_symm_apply x).symm
  let φ : (balancedFunctors.{w} (reversedMonoidal p) l r E : SSet.{w + 1}) ⟶
      balancedFunctors.{w} p r l E := fullMap ((MonoidalClosed.pre s.hom).app E) fun x hx =>
    show IsBalancedCocontinuous.{w} p r l _ from
      (hv s.hom x).symm ▸ isBalancedCocontinuous_exchange hx
  let ψ : (balancedFunctors.{w} p r l E : SSet.{w + 1}) ⟶
      balancedFunctors.{w} (reversedMonoidal p) l r E :=
    fullMap ((MonoidalClosed.pre s.inv).app E) fun x hx =>
      show IsBalancedCocontinuous.{w} (reversedMonoidal p) l r _ from
        (hv s.inv x).symm ▸ isBalancedCocontinuous_exchange_iff.1 (by
          rw [Iso.hom_inv_id_assoc]
          exact hx)
  have hpre : ∀ {X Y : SSet.{w + 1}} (e : X ≅ Y), (MonoidalClosed.pre e.hom).app E ≫
      (MonoidalClosed.pre e.inv).app E = 𝟙 _ := fun e => by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id]
    rfl
  have : IsIso φ := ⟨ψ, (cancel_mono (balancedFunctors.{w} (reversedMonoidal p) l r E).ι).1
      (congrArg ((balancedFunctors.{w} (reversedMonoidal p) l r E).ι ≫ ·) (hpre s)),
    (cancel_mono (balancedFunctors.{w} p r l E).ι).1
      (congrArg ((balancedFunctors.{w} p r l E).ι ≫ ·) (hpre s.symm))⟩
  have := hRe.2.1
  refine ⟨R ≫ φ, ?_, hRe.comp (isEquivalence_of_isIso φ)⟩
  refine (congrArg (· ≫ (MonoidalClosed.pre s.hom).app E) hR).trans ?_
  rw [MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]

/-- **Exchanging the factors**: the tensor product of `N` and `M` over the reverse of `A` is that of
`M` and `N` over `A`. -/
theorem IsRelativeTensor.exchange {P : pullback l r ⟶ T}
    (h : IsRelativeTensor.{w} (reversedMonoidal p) l r P) :
    IsRelativeTensor.{w} p r l ((pullbackSymmetry r l).hom ≫ P) := by
  have hr := h.right
  rw [RightTensored.reversedMonoidal_reversedMonoidal] at hr
  exact ⟨h.left, hr, h.quasicategory, h.hasSmallColimits,
    isBalancedCocontinuous_exchange h.isBalancedCocontinuous, fun E hE hc =>
      exists_isEquivalence_restriction_exchange (h.universal E hE hc)⟩

/-- **The unit law on the left**: for `N` cocontinuously tensored over `A` from the left, `N` is the
tensor product of `A` and `N` over `A`. -/
theorem exists_isRelativeTensor_unit_left (hl : IsCocontinuouslyTensored.{w} p l) :
    ∃ P : pullback (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) l ⟶
        (tensoredUnderlying p l : SSet.{w + 1}),
      IsRelativeTensor.{w} p (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) l P := by
  rw [← RightTensored.reversedMonoidal_reversedMonoidal p] at hl
  obtain ⟨P, -, hP, -⟩ := exists_isRelativeTensor_unit hl
  obtain ⟨e, -⟩ := RightTensored.exists_fibre_iso p l 0
  have := hP.quasicategory
  exact ⟨_, hP.exchange.comp_isEquivalence (isEquivalence_of_isIso e.inv)⟩

end FurtherTheory
