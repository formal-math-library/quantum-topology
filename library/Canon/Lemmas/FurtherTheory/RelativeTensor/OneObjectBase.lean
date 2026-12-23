import Canon.InfinityCat.StableTensorProduct
import Canon.Lemmas.FurtherTheory.RelativeTensor.LocalizedBar
import Canon.Lemmas.FurtherTheory.RelativeTensor.PointBar
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces

/-!
# Relative tensor products over the point

If the point acts on `M` from the right and on `N` from the left, a balanced functor out of the bar
construction is a functor of two variables that preserves small colimits in each of them.  So the
tensor product of `M` and `N` over the point, in presentable stable infinity-categories, is the
tensor product of the two infinity-categories without actions.  The point is any isomorphism
`p : A ⟶ N(Δᵒᵖ)`.

## Main results

* `FurtherTheory.isBalancedCocontinuous_iff`: balanced functors, with any models of the two
  underlying infinity-categories.
* `FurtherTheory.isStableRelativeTensor_iff_isStableTensorProduct`: the tensor product over the
  point.
* `FurtherTheory.exists_isStableRelativeTensor`: it exists when the tensor product does.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat

namespace FurtherTheory

section Variables

variable {X X' Y Y' Z E : SSet.{u}}

/-- The preservation of colimits in each variable is invariant under natural equivalence. -/
theorem preservesColimitsInEachVariable_iff_of_areNaturallyEquivalent [Quasicategory Z]
    {G H : X ⊗ Y ⟶ Z} (h : AreNaturallyEquivalent G H) :
    PreservesColimitsInEachVariable.{w} G ↔ PreservesColimitsInEachVariable.{w} H :=
  and_congr
    (forall_congr' fun _ =>
      FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent (h.comp_left _))
    (forall_congr' fun _ =>
      FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent (h.comp_left _))

/-- Composition with functors that preserve colimits in front of a functor of two variables. -/
theorem preservesColimitsInEachVariable_tensorHom_comp {F : X ⟶ X'} {G : Y ⟶ Y'}
    (hF : SSet.PreservesSmallColimits.{w} F) (hG : SSet.PreservesSmallColimits.{w} G)
    {H : X' ⊗ Y' ⟶ Z} (hH : PreservesColimitsInEachVariable.{w} H) :
    PreservesColimitsInEachVariable.{w} ((F ⊗ₘ G) ≫ H) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have h := PresentableObj.preservesSmallColimits_comp hF (hH.1 (G.app _ y))
    rwa [← Category.assoc, comp_lift, Category.comp_id, comp_const, ← const_comp,
      ← Category.id_comp F, ← lift_map, Category.assoc] at h
  · have h := PresentableObj.preservesSmallColimits_comp hG (hH.2 (F.app _ x))
    rwa [← Category.assoc, comp_lift, Category.comp_id, comp_const, ← const_comp,
      ← Category.id_comp G, ← lift_map, Category.assoc] at h

/-- Composition with a functor of two variables that preserves colimits in each of them. -/
theorem range_pre_le_biCocontinuousFunctors {H : X ⊗ Y ⟶ Z}
    (hH : PreservesColimitsInEachVariable.{w} H) :
    Subcomplex.range ((cocontinuousFunctors.{w} Z E).ι ≫ (pre H).app E) ≤
      biCocontinuousFunctors.{w} X Y E := by
  refine range_le_fullSubcomplex _ fun x => ?_
  change PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ E).symm
    (((pre H).app E).app _ x.1))
  rw [homVertexEquiv_symm_pre_app]
  exact hH.comp ((mem_cocontinuousFunctors_iff x.1).1 x.2)

end Variables

section Ends

variable {A M N U V E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  {R : (tensoredUnderlying p r : SSet.{u}) ⟶ U} {L : (tensoredUnderlying p l : SSet.{u}) ⟶ V}

/-- **Balanced functors, with any models `U` and `V` of the two underlying infinity-categories.** -/
theorem isBalancedCocontinuous_iff [Quasicategory E] (hR : InfinityCat.IsEquivalence R)
    (hL : InfinityCat.IsEquivalence L) {G : pullback r l ⟶ E} :
    IsBalancedCocontinuous.{w} p r l G ↔
      (∀ e, IsCoCartesianEdge (barToBase p r l) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
      ∃ H : U ⊗ V ⟶ E, PreservesColimitsInEachVariable.{w} H ∧
        AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)
          ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ H) := by
  obtain ⟨hM, hU, R', h₁, h₂⟩ := id hR
  obtain ⟨hN, hV, L', h₁', h₂'⟩ := id hL
  have hR' : InfinityCat.IsEquivalence R' := ⟨hU, hM, R, h₂.symm, h₁.symm⟩
  have hL' : InfinityCat.IsEquivalence L' := ⟨hV, hN, L, h₂'.symm, h₁'.symm⟩
  refine and_congr_right fun _ => ⟨fun ⟨H, hH, h⟩ =>
    ⟨(R' ⊗ₘ L') ≫ H, preservesColimitsInEachVariable_tensorHom_comp hR'.preservesSmallColimits
      hL'.preservesSmallColimits hH, h.trans ?_⟩, fun ⟨H, hH, h⟩ =>
    ⟨(R ⊗ₘ L) ≫ H, preservesColimitsInEachVariable_tensorHom_comp hR.preservesSmallColimits
      hL.preservesSmallColimits hH, by rwa [Category.assoc] at h⟩⟩
  have e := ((h₁.tensorHom h₁').comp_left (barEnds p r l)).comp_right H
  rwa [id_tensorHom_id, Category.comp_id, ← tensorHom_comp_tensorHom,
    ← Category.assoc (barEnds p r l), Category.assoc _ (R' ⊗ₘ L')] at e

end Ends

section Point

variable {A M N U V T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} [IsIso p] {r : M ⟶ A} {l : N ⟶ A}
  {R : (tensoredUnderlying p r : SSet.{u}) ⟶ U} {L : (tensoredUnderlying p l : SSet.{u}) ⟶ V}

/-- **Balanced functors over the point are functors of two variables.**  The bar construction is
localised at its coCartesian edges by a functor `Q` to `U × V`, the pair of the two ends over `[0]`,
and restriction along its section `J` is an equivalence from the balanced functors to the functors
of two variables that preserve small colimits in each of them. -/
theorem exists_isEquivalence_biCocontinuousFunctors
    (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) (hR : InfinityCat.IsEquivalence R)
    (hL : InfinityCat.IsEquivalence L) :
    ∃ (Q : pullback r l ⟶ U ⊗ V) (J : U ⊗ V ⟶ pullback r l),
      (∀ e, IsCoCartesianEdge (barToBase p r l) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (Q.app _ e))) ∧
      AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ Q)
        (barEnds p r l ≫ (R ⊗ₘ L)) ∧
      AreNaturallyEquivalent ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ J)
        (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ∧
      ∀ (E : SSet.{u}) (_ : Quasicategory E),
        ∃ ρ : (balancedFunctors.{w} p r l E : SSet.{u}) ⟶ biCocontinuousFunctors.{w} U V E,
          ρ ≫ (biCocontinuousFunctors.{w} U V E).ι =
              (balancedFunctors.{w} p r l E).ι ≫ (pre J).app E ∧
            InfinityCat.IsEquivalence ρ := by
  obtain ⟨hq, hs⟩ := PointBar.exists_isEquivalence_firstVertex hr hl
  obtain ⟨μ, hμ, hιμ⟩ := PointBar.exists_localization_fibre hq hs
  have hμi := fun e he => isInvertibleEdge_of_isLocalization hμ (e := e) he
  have := hq.1
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_of_innerFibration (barToBase p r l)
  let ι := (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι
  let ε := barEnds p r l ≫ (R ⊗ₘ L)
  have hε : InfinityCat.IsEquivalence ε := (isEquivalence_barEnds_of_isLeftTensored
    (RightTensored.isCoCartesianFibration hr) hl).comp (LanglandsTheory.isEquivalence_tensorHom hR hL)
  obtain ⟨_, _, j, hj₁, hj₂⟩ := hε
  have hιμε : AreNaturallyEquivalent (ι ≫ μ ≫ ε) ε := by
    have h := hιμ.comp_right ε
    rwa [Category.assoc, Category.id_comp] at h
  refine ⟨μ ≫ ε, j ≫ ι, fun e he => isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' (μ.app _ e)).map ε) rfl ((hμi e he).map ε), hιμε, ?_, fun E hE => ?_⟩
  · have h := hj₁.symm.comp_right ι
    rwa [Category.assoc, Category.id_comp] at h
  let B := balancedFunctors.{w} p r l E
  let C := biCocontinuousFunctors.{w} U V E
  have : Quasicategory (C : SSet.{u}) := quasicategory_fullSubcomplex _
  have hB (x : (B : SSet.{u}) _⦋0⦌) :
      IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ _).symm x.1) :=
    (vertex_mem_fullSubcomplex_iff x.1).1 x.2
  have hC (x : (C : SSet.{u}) _⦋0⦌) :
      PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ _).symm x.1) :=
    (vertex_mem_fullSubcomplex_iff x.1).1 x.2
  have hBC : Subcomplex.range (B.ι ≫ (pre (j ≫ ι)).app E) ≤ C := by
    refine range_le_fullSubcomplex _ fun x => ?_
    obtain ⟨-, H, hH, hGH⟩ := (isBalancedCocontinuous_iff hR hL).1 (hB x)
    have h := hj₂.comp_right H
    rw [Category.assoc, Category.id_comp] at h
    change PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ E).symm
      (((pre (j ≫ ι)).app E).app _ x.1))
    rw [homVertexEquiv_symm_pre_app, Category.assoc,
      preservesColimitsInEachVariable_iff_of_areNaturallyEquivalent ((hGH.comp_left j).trans h)]
    exact hH
  have hCB : Subcomplex.range (C.ι ≫ (pre (μ ≫ ε)).app E) ≤ B := by
    refine range_le_fullSubcomplex _ fun x => ?_
    change IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ E).symm
      (((pre (μ ≫ ε)).app E).app _ x.1))
    rw [homVertexEquiv_symm_pre_app, isBalancedCocontinuous_iff hR hL]
    refine ⟨fun e he => isInvertibleEdge_of_edge_eq (f := (Edge.mk' (μ.app _ e)).map
      (ε ≫ (homVertexEquiv _ E).symm x.1)) rfl ((hμi e he).map _), _, hC x, ?_⟩
    rw [← Category.assoc]
    exact hιμε.comp_right _
  refine ⟨Subcomplex.lift _ hBC, Subcomplex.lift_ι _ _, inferInstance, inferInstance,
    Subcomplex.lift _ hCB, areNaturallyEquivalent_of_comp_ι ?_, areNaturallyEquivalent_of_comp_ι ?_⟩
  · -- a functor that inverts the coCartesian edges is determined by its values over `[0]`
    obtain ⟨D, hD, _, _, S, -, hS⟩ := hμ.2 E inferInstance
    let I := InfinityCat.fullSubcomplex ((ihom (pullback r l)).obj E)
      (invertingFunctors {e | IsCoCartesianEdge (barToBase p r l) e} E)
    let k : (B : SSet.{u}) ⟶ (I : SSet.{u}) := Subcomplex.lift B.ι
      (range_le_fullSubcomplex _ fun x => (CatTransfer.mem_invertingFunctors_iff _ _).2 (hB x).1)
    have hk : k ≫ I.ι = B.ι := Subcomplex.lift_ι _ _
    have h₁ : AreNaturallyEquivalent (k ≫ S ≫ (pre μ).app E) B.ι := by
      have h := (hS.comp_right I.ι).comp_left k
      rwa [Category.id_comp, hk, Category.assoc, hD] at h
    have h₂ : AreNaturallyEquivalent (B.ι ≫ (pre (μ ≫ ι)).app E) B.ι := by
      have h := ((hιμ.pre (E := E)).comp_left (k ≫ S)).comp_right ((pre μ).app E)
      rw [pre_id, NatTrans.id_app, Category.comp_id] at h
      refine (h₁.symm.comp_right ((pre (μ ≫ ι)).app E)).trans (AreNaturallyEquivalent.trans ?_ h₁)
      simpa only [pre_map, NatTrans.comp_app, Category.assoc] using h
    have h₃ : AreNaturallyEquivalent ((μ ≫ ε) ≫ j ≫ ι) (μ ≫ ι) := by
      simpa only [Category.assoc, Category.id_comp] using (hj₁.symm.comp_left μ).comp_right ι
    change AreNaturallyEquivalent (𝟙 _ ≫ B.ι)
      ((Subcomplex.lift _ hBC ≫ Subcomplex.lift _ hCB) ≫ B.ι)
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      ← NatTrans.comp_app, ← pre_map, Category.id_comp]
    exact h₂.symm.trans ((h₃.pre (E := E)).symm.comp_left B.ι)
  · have h : AreNaturallyEquivalent ((j ≫ ι) ≫ μ ≫ ε) (𝟙 _) := by
      have h := (hιμε.comp_left j).trans hj₂
      rwa [← Category.assoc] at h
    have h' := (h.pre (E := E)).comp_left C.ι
    rw [pre_id, NatTrans.id_app, Category.comp_id] at h'
    change AreNaturallyEquivalent ((Subcomplex.lift _ hCB ≫ Subcomplex.lift _ hBC) ≫ C.ι)
      (𝟙 _ ≫ C.ι)
    rwa [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      ← NatTrans.comp_app, ← pre_map, Category.id_comp]

/-- **The tensor product over the point is the tensor product.**  A functor `P` out of the bar
construction that is the functor `H` of two variables over `[0]` exhibits the tensor product over
the point exactly when it inverts the coCartesian edges and `H` exhibits the tensor product of the
two infinity-categories. -/
theorem isStableRelativeTensor_iff_isStableTensorProduct
    (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) (hR : InfinityCat.IsEquivalence R)
    (hL : InfinityCat.IsEquivalence L) {P : pullback r l ⟶ T} {H : U ⊗ V ⟶ T}
    (hH : AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
      ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ H)) :
    IsStableRelativeTensor.{w} p r l P ↔
      (∀ e, IsCoCartesianEdge (barToBase p r l) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (P.app _ e))) ∧ IsStableTensorProduct.{w} H := by
  obtain ⟨-, J, -, -, hJ, hρ⟩ := exists_isEquivalence_biCocontinuousFunctors.{w} hr hl hR hL
  obtain ⟨_, _, j, hj₁, hj₂⟩ := (isEquivalence_barEnds_of_isLeftTensored
    (RightTensored.isCoCartesianFibration hr) hl).comp (LanglandsTheory.isEquivalence_tensorHom hR hL)
  have cancel [Quasicategory T] {G G' : U ⊗ V ⟶ T} (h : AreNaturallyEquivalent
      ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ G) ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ G')) :
      AreNaturallyEquivalent G G' := by
    have h₁ := hj₂.comp_right G
    have h₂ := hj₂.comp_right G'
    rw [Category.assoc, Category.id_comp] at h₁ h₂
    exact h₁.symm.trans ((h.comp_left j).trans h₂)
  have hJP [Quasicategory T] : AreNaturallyEquivalent (J ≫ P) H := cancel (by
    have h := hJ.comp_right P
    rw [Category.assoc] at h
    exact h.trans hH)
  have key [Quasicategory T] (hb : IsBalancedCocontinuous.{w} p r l P)
      (hHc : PreservesColimitsInEachVariable.{w} H) (E : SSet.{u}) [Quasicategory E] :
      InfinityCat.IsEquivalence (balancedRestriction hb E) ↔ InfinityCat.IsEquivalence
        (Subcomplex.lift _ (range_pre_le_biCocontinuousFunctors (E := E) hHc)) := by
    obtain ⟨ρ, hρι, hρe⟩ := hρ E inferInstance
    let C := biCocontinuousFunctors.{w} U V E
    have : Quasicategory (C : SSet.{u}) := quasicategory_fullSubcomplex _
    have e : AreNaturallyEquivalent (balancedRestriction hb E ≫ ρ)
        (Subcomplex.lift _ (range_pre_le_biCocontinuousFunctors (E := E) hHc)) := by
      refine areNaturallyEquivalent_of_comp_ι ?_
      change AreNaturallyEquivalent ((balancedRestriction hb E ≫ ρ) ≫ C.ι)
        (Subcomplex.lift _ _ ≫ C.ι)
      rw [Category.assoc, hρι, Subcomplex.lift_ι, ← Category.assoc, balancedRestriction_ι,
        Category.assoc, ← NatTrans.comp_app, ← pre_map]
      exact (hJP.pre (E := E)).comp_left _
    exact ⟨fun h => (h.comp hρe).of_areNaturallyEquivalent e,
      fun h => hρe.of_comp_right (h.of_areNaturallyEquivalent e.symm)⟩
  constructor
  · intro hP
    obtain ⟨⟨hT, hTp⟩, hTs, hb, -⟩ := id hP
    have hHc : PreservesColimitsInEachVariable.{w} H := by
      obtain ⟨-, H', hH', hGH⟩ := (isBalancedCocontinuous_iff hR hL).1 hb
      exact (preservesColimitsInEachVariable_iff_of_areNaturallyEquivalent
        (cancel (hH.symm.trans hGH))).2 hH'
    exact ⟨hb.1, ⟨hT, hTp⟩, hTs, hHc, fun E hE hEp hEs => ⟨_, Subcomplex.lift_ι _ _,
      (key hb hHc E).1 (((isStableRelativeTensor_iff hb).1 hP).2.2 E hE hEp hEs)⟩⟩
  · rintro ⟨hinv, ⟨hT, hTp⟩, hTs, hHc, hu⟩
    have hb := (isBalancedCocontinuous_iff hR hL).2 ⟨hinv, H, hHc, hH⟩
    refine (isStableRelativeTensor_iff hb).2 ⟨⟨hT, hTp⟩, hTs, fun E hE hEp hEs =>
      (key hb hHc E).2 ?_⟩
    obtain ⟨D, hD, hDe⟩ := hu E hE hEp hEs
    rwa [show Subcomplex.lift _ (range_pre_le_biCocontinuousFunctors (E := E) hHc) = D from
      (cancel_mono (biCocontinuousFunctors.{w} U V E).ι).1 ((Subcomplex.lift_ι _ _).trans hD.symm)]

/-- **Existence.**  A tensor product of the two infinity-categories is one over the point. -/
theorem exists_isStableRelativeTensor
    (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) (hR : InfinityCat.IsEquivalence R)
    (hL : InfinityCat.IsEquivalence L) {H : U ⊗ V ⟶ T} (hH : IsStableTensorProduct.{w} H) :
    ∃ P : pullback r l ⟶ T, IsStableRelativeTensor.{w} p r l P ∧
      AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
        ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ H) := by
  obtain ⟨Q, -, hQ, hQε, -⟩ := exists_isEquivalence_biCocontinuousFunctors.{w} hr hl hR hL
  have h := hQε.comp_right H
  rw [Category.assoc] at h
  exact ⟨Q ≫ H, (isStableRelativeTensor_iff_isStableTensorProduct hr hl hR hL h).2
    ⟨fun e he => isInvertibleEdge_of_edge_eq (f := (Edge.mk' (Q.app _ e)).map H) rfl
      ((hQ e he).map H), hH⟩, h⟩

end Point

end FurtherTheory
