import Canon.Lemmas.FurtherTheory.RelativeTensor.OneObjectBase
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.UnitLaw

/-!
# Tensor products of small stable infinity-categories over the point

If the point acts on `M` from the right and on `N` from the left, a balanced functor out of the bar
construction that is exact in each variable is a functor of two variables exact in each of them.  So
the tensor product over the point is the tensor product of the two underlying infinity-categories.
The point is any isomorphism `p : A ⟶ N(Δᵒᵖ)`.

## Main results

* `FurtherTheorems.PerfectStacks.isSmallStableTensor_iff_biexact`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat FurtherTheory

namespace FurtherTheorems.PerfectStacks

/-- A functor of two variables is exact in each of them. -/
def IsExactInEachVariable {U V E : SSet.{u}} (H : U ⊗ V ⟶ E) : Prop :=
  (∀ v, SSet.IsRightExact (lift (𝟙 _) (SSet.const v) ≫ H)) ∧
    ∀ x, SSet.IsRightExact (lift (SSet.const x) (𝟙 _) ≫ H)

/-- The infinity-category of the functors of two variables that are exact in each of them. -/
noncomputable def biexactFunctors (U V E : SSet.{u}) : ((ihom (U ⊗ V)).obj E).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | IsExactInEachVariable ((homVertexEquiv (U ⊗ V) E).symm x)}

section Variables

variable {X X' Y Y' Z E : SSet.{u}} [Quasicategory X] [Quasicategory Y] [Quasicategory Z]

/-- Exactness in each variable is invariant under natural equivalence. -/
theorem IsExactInEachVariable.of_areNaturallyEquivalent {G H : X ⊗ Y ⟶ Z}
    (hG : IsExactInEachVariable G) (h : AreNaturallyEquivalent H G) : IsExactInEachVariable H :=
  ⟨fun y => FoundationalLemmas.isRightExact_of_areNaturallyEquivalent (h.comp_left _) (hG.1 y),
    fun x => FoundationalLemmas.isRightExact_of_areNaturallyEquivalent (h.comp_left _) (hG.2 x)⟩

/-- Composition with exact functors in front of a functor of two variables. -/
theorem IsExactInEachVariable.tensorHom_comp [Quasicategory X'] [Quasicategory Y'] {F : X ⟶ X'}
    {G : Y ⟶ Y'} (hF : SSet.IsRightExact F) (hG : SSet.IsRightExact G) {H : X' ⊗ Y' ⟶ Z}
    (hH : IsExactInEachVariable H) : IsExactInEachVariable ((F ⊗ₘ G) ≫ H) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have h := isRightExact_comp hF (hH.1 (G.app _ y))
    rwa [← Category.assoc, comp_lift, Category.comp_id, comp_const, ← const_comp,
      ← Category.id_comp F, ← lift_map, Category.assoc] at h
  · have h := isRightExact_comp hG (hH.2 (F.app _ x))
    rwa [← Category.assoc, comp_lift, Category.comp_id, comp_const, ← const_comp,
      ← Category.id_comp G, ← lift_map, Category.assoc] at h

/-- Composition with an exact functor after a functor of two variables. -/
theorem IsExactInEachVariable.comp [Quasicategory E] {H : X ⊗ Y ⟶ Z} (hH : IsExactInEachVariable H)
    {F : Z ⟶ E} (hF : SSet.IsRightExact F) : IsExactInEachVariable (H ≫ F) :=
  ⟨fun y => by rw [← Category.assoc]; exact isRightExact_comp (hH.1 y) hF,
    fun x => by rw [← Category.assoc]; exact isRightExact_comp (hH.2 x) hF⟩

/-- Composition with a functor of two variables that is exact in each of them. -/
theorem range_pre_le_biexactFunctors [Quasicategory E] {H : X ⊗ Y ⟶ Z}
    (hH : IsExactInEachVariable H) :
    Subcomplex.range ((SSet.rightExactFunctors Z E).ι ≫ (pre H).app E) ≤
      biexactFunctors X Y E := by
  refine range_le_fullSubcomplex _ fun x => ?_
  change IsExactInEachVariable ((homVertexEquiv _ E).symm (((pre H).app E).app _ x.1))
  rw [homVertexEquiv_symm_pre_app]
  exact hH.comp ((mem_rightExactFunctors_iff x.1).1 x.2)

end Variables

section Ends

variable {A M N U V E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  {R : (tensoredUnderlying p r : SSet.{u}) ⟶ U} {L : (tensoredUnderlying p l : SSet.{u}) ⟶ V}

/-- **Balanced exact functors, with any models `U` and `V` of the two underlying
infinity-categories.** -/
theorem isBalancedExact_iff [Quasicategory E] (hR : InfinityCat.IsEquivalence R)
    (hL : InfinityCat.IsEquivalence L) {G : pullback r l ⟶ E} :
    IsBalancedExact p r l G ↔
      (∀ e, IsCoCartesianEdge (barToBase p r l) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
      ∃ H : U ⊗ V ⟶ E, IsExactInEachVariable H ∧
        AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)
          ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ H) := by
  obtain ⟨hM, hU, R', h₁, h₂⟩ := id hR
  obtain ⟨hN, hV, L', h₁', h₂'⟩ := id hL
  have hR' : InfinityCat.IsEquivalence R' := ⟨hU, hM, R, h₂.symm, h₁.symm⟩
  have hL' : InfinityCat.IsEquivalence L' := ⟨hV, hN, L, h₂'.symm, h₁'.symm⟩
  refine and_congr_right fun _ => ⟨fun ⟨H, hH, hH', h⟩ =>
    ⟨(R' ⊗ₘ L') ≫ H, .tensorHom_comp hR'.isRightExact hL'.isRightExact ⟨hH, hH'⟩, h.trans ?_⟩,
    fun ⟨H, hH, h⟩ => ?_⟩
  · have e := ((h₁.tensorHom h₁').comp_left (barEnds p r l)).comp_right H
    rwa [id_tensorHom_id, Category.comp_id, ← tensorHom_comp_tensorHom,
      ← Category.assoc (barEnds p r l), Category.assoc _ (R' ⊗ₘ L')] at e
  · have h' := hH.tensorHom_comp hR.isRightExact hL.isRightExact
    exact ⟨(R ⊗ₘ L) ≫ H, h'.1, h'.2, by rwa [Category.assoc] at h⟩

end Ends

section Point

variable {A M N U V T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} [IsIso p] {r : M ⟶ A} {l : N ⟶ A}
  {R : (tensoredUnderlying p r : SSet.{u}) ⟶ U} {L : (tensoredUnderlying p l : SSet.{u}) ⟶ V}

/-- **Balanced exact functors over the point are functors of two variables.**  The bar construction
is localised at its coCartesian edges by a functor to `U × V`, the pair of the two ends over `[0]`,
and restriction along its section `J` is an equivalence from the balanced exact functors to the
functors of two variables that are exact in each of them. -/
theorem exists_isEquivalence_biexactFunctors
    (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) (hR : InfinityCat.IsEquivalence R)
    (hL : InfinityCat.IsEquivalence L) :
    ∃ J : U ⊗ V ⟶ pullback r l,
      AreNaturallyEquivalent ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ J)
        (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ∧
      ∀ E : SSet.{u}, Quasicategory E →
        ∃ ρ : (balancedExactFunctors p r l E : SSet.{u}) ⟶ biexactFunctors U V E,
          ρ ≫ (biexactFunctors U V E).ι = (balancedExactFunctors p r l E).ι ≫ (pre J).app E ∧
            InfinityCat.IsEquivalence ρ := by
  obtain ⟨hq, hs⟩ := PointBar.exists_isEquivalence_firstVertex hr hl
  obtain ⟨μ, hμ, hιμ⟩ := PointBar.exists_localization_fibre hq hs
  have hμi := fun e he => isInvertibleEdge_of_isLocalization hμ (e := e) he
  have := hq.1
  have := hR.2.1
  have := hL.2.1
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
  refine ⟨j ≫ ι, ?_, fun E hE => ?_⟩
  · have h := hj₁.symm.comp_right ι
    rwa [Category.assoc, Category.id_comp] at h
  let B := balancedExactFunctors p r l E
  let C := biexactFunctors U V E
  have : Quasicategory (C : SSet.{u}) := quasicategory_fullSubcomplex _
  have hB (x : (B : SSet.{u}) _⦋0⦌) : IsBalancedExact p r l ((homVertexEquiv _ _).symm x.1) :=
    (vertex_mem_fullSubcomplex_iff x.1).1 x.2
  have hC (x : (C : SSet.{u}) _⦋0⦌) : IsExactInEachVariable ((homVertexEquiv _ _).symm x.1) :=
    (vertex_mem_fullSubcomplex_iff x.1).1 x.2
  have hBC : Subcomplex.range (B.ι ≫ (pre (j ≫ ι)).app E) ≤ C := by
    refine range_le_fullSubcomplex _ fun x => ?_
    obtain ⟨-, H, hH, hGH⟩ := (isBalancedExact_iff hR hL).1 (hB x)
    have h := hj₂.comp_right H
    rw [Category.assoc, Category.id_comp] at h
    change IsExactInEachVariable ((homVertexEquiv _ E).symm (((pre (j ≫ ι)).app E).app _ x.1))
    rw [homVertexEquiv_symm_pre_app, Category.assoc]
    exact hH.of_areNaturallyEquivalent ((hGH.comp_left j).trans h)
  have hCB : Subcomplex.range (C.ι ≫ (pre (μ ≫ ε)).app E) ≤ B := by
    refine range_le_fullSubcomplex _ fun x => ?_
    change IsBalancedExact p r l ((homVertexEquiv _ E).symm (((pre (μ ≫ ε)).app E).app _ x.1))
    rw [homVertexEquiv_symm_pre_app, isBalancedExact_iff hR hL]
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

/-- **The tensor product over the point.**  A functor `P` out of the bar construction that is the
functor `H` of two variables over `[0]` exhibits the tensor product over the point exactly when it
inverts the coCartesian edges and `H` is universal among the functors of two variables that are
exact in each of them. -/
theorem isSmallStableTensor_iff_biexact
    (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) (hR : InfinityCat.IsEquivalence R)
    (hL : InfinityCat.IsEquivalence L) {P : pullback r l ⟶ T} {H : U ⊗ V ⟶ T}
    (hH : AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
      ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ H)) :
    IsSmallStableTensor.{w} p r l P ↔
      (∀ e, IsCoCartesianEdge (barToBase p r l) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (P.app _ e))) ∧
      (IsSmallStable.{w} U ∧ IsSmallStable.{w} V ∧ IsSmallStable.{w} T) ∧ IsExactInEachVariable H ∧
        ∀ E : SSet.{u}, IsSmallStable.{w} E →
          ∃ D : (SSet.rightExactFunctors T E : SSet.{u}) ⟶ biexactFunctors U V E,
            D ≫ (biexactFunctors U V E).ι = (SSet.rightExactFunctors T E).ι ≫ (pre H).app E ∧
              InfinityCat.IsEquivalence D := by
  have := hR.1
  have := hR.2.1
  have := hL.1
  have := hL.2.1
  obtain ⟨J, hJ, hρ⟩ := exists_isEquivalence_biexactFunctors hr hl hR hL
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
  have key [Quasicategory T] (hb : IsBalancedExact p r l P) (hHc : IsExactInEachVariable H)
      (E : SSet.{u}) [Quasicategory E] :
      InfinityCat.IsEquivalence (exactRestriction hb E) ↔ InfinityCat.IsEquivalence
        (Subcomplex.lift _ (range_pre_le_biexactFunctors (E := E) hHc)) := by
    obtain ⟨ρ, hρι, hρe⟩ := hρ E inferInstance
    let C := biexactFunctors U V E
    have : Quasicategory (C : SSet.{u}) := quasicategory_fullSubcomplex _
    have e : AreNaturallyEquivalent (exactRestriction hb E ≫ ρ)
        (Subcomplex.lift _ (range_pre_le_biexactFunctors (E := E) hHc)) := by
      refine areNaturallyEquivalent_of_comp_ι ?_
      change AreNaturallyEquivalent ((exactRestriction hb E ≫ ρ) ≫ C.ι) (Subcomplex.lift _ _ ≫ C.ι)
      rw [Category.assoc, hρι, Subcomplex.lift_ι, ← Category.assoc, exactRestriction_ι,
        Category.assoc, ← NatTrans.comp_app, ← pre_map]
      exact (hJP.pre (E := E)).comp_left _
    exact ⟨fun h => (h.comp hρe).of_areNaturallyEquivalent e,
      fun h => hρe.of_comp_right (h.of_areNaturallyEquivalent e.symm)⟩
  constructor
  · intro hP
    obtain ⟨⟨hM, hN, hT⟩, hb, -⟩ := id hP
    have := hT.1.quasicategory
    have hHc : IsExactInEachVariable H := by
      obtain ⟨-, H', hH', hGH⟩ := (isBalancedExact_iff hR hL).1 hb
      exact hH'.of_areNaturallyEquivalent (cancel (hH.symm.trans hGH))
    refine ⟨hb.1, ⟨hM.of_isEquivalence hR, hN.of_isEquivalence hL, hT⟩, hHc, fun E hE => ?_⟩
    have := hE.1.quasicategory
    exact ⟨_, Subcomplex.lift_ι _ _, (key hb hHc E).1
      (((isSmallStableTensor_iff hb).1 hP).2 E hE)⟩
  · rintro ⟨hinv, ⟨hU, hV, hT⟩, hHc, hu⟩
    have := hT.1.quasicategory
    have hb := (isBalancedExact_iff hR hL).2 ⟨hinv, H, hHc, hH⟩
    obtain ⟨_, _, R', h₁, h₂⟩ := id hR
    obtain ⟨_, _, L', h₁', h₂'⟩ := id hL
    refine (isSmallStableTensor_iff hb).2 ⟨⟨hU.of_isEquivalence
      ⟨inferInstance, inferInstance, R, h₂.symm, h₁.symm⟩, hV.of_isEquivalence
        ⟨inferInstance, inferInstance, L, h₂'.symm, h₁'.symm⟩, hT⟩, fun E hE hEs =>
      (key hb hHc E).2 ?_⟩
    obtain ⟨D, hD, hDe⟩ := hu E hEs
    rwa [show Subcomplex.lift _ (range_pre_le_biexactFunctors (E := E) hHc) = D from
      (cancel_mono (biexactFunctors U V E).ι).1 ((Subcomplex.lift_ι _ _).trans hD.symm)]

end Point

end FurtherTheorems.PerfectStacks
