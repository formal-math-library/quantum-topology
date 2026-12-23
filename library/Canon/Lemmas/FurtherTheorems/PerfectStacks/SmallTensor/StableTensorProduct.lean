import Canon.AlgebraicTopology.Quasicategory.Stable.Morita.TensorProduct
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.OverPoint
import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto

/-!
# Small stable infinity-categories and the tensor product of stable infinity-categories

The tensor product of stable infinity-categories is defined by its universal property on homotopy
categories of functors.  The infinity-categories of functors have finite colimits and restriction
preserves them, so it is universal for the infinity-categories too.  Hence it is the tensor product
over the point in the infinity-category of small stable infinity-categories.

## Main results

* `FurtherTheorems.PerfectStacks.isExactFunctor_iff_isRightExact`: exact functors.
* `FurtherTheorems.PerfectStacks.exists_isEquivalence_of_stableTensorProduct`: the universal property.
* `FurtherTheorems.PerfectStacks.isSmallStableTensor_iff_stableTensorProduct`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat

namespace FurtherTheorems.PerfectStacks

/-- Between stable infinity-categories the functors that preserve zero objects and pushout squares
are those that preserve finite colimits. -/
theorem isExactFunctor_iff_isRightExact {X Y : SSet.{u}} (hX : SSet.IsStableCategory X)
    (hY : SSet.IsStableCategory Y) {F : X ⟶ Y} : SSet.IsExactFunctor F ↔ SSet.IsRightExact F := by
  have := hX.quasicategory
  have := hY.quasicategory
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨z, hz⟩ := hX.exists_zero
    refine isRightExact_of_map_pushoutSquares F (isStronglyInitial_of_isHomInitial hz.1)
      (isStronglyInitial_of_isHomInitial (h₁ z hz).1)
      (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hX) _) fun w hw => ?_
    exact (NerveSquare.isPushoutSquare_congr rfl rfl).2.2.2 (h₂ ((unitSquareTriangle 0 1).map w)
      ((unitSquareTriangle 1 0).map w) hw)
  · intro h
    refine ⟨fun z hz => isZeroVertex_of_isStronglyInitial hY.exists_zero
      (isStronglyInitial_app_of_isRightExact h (isStronglyInitial_of_isHomInitial hz.1)), ?_⟩
    intro x'' x y'' y f'' g g'' f d τ₁ τ₂ hτ
    obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    have hz := (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
      (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2.2.2 hτ
    exact (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map (z ≫ F))
      (τ₂ := (unitSquareTriangle 1 0).map (z ≫ F)) (σ₁ := τ₁.map F) (σ₂ := τ₂.map F)
      (congrArg (F.app _) h₁) (congrArg (F.app _) h₂)).2.2.1 (isPushoutSquare_comp_of_preserves
        ((isRightExact_iff_isColimitCocone F).1 h _) hz)

/-- Between stable infinity-categories the bi-exact functors are those that preserve finite colimits
in each variable. -/
theorem isBiexact_iff {U V E : SSet.{u}} (hU : SSet.IsStableCategory U)
    (hV : SSet.IsStableCategory V) (hE : SSet.IsStableCategory E) {H : U ⊗ V ⟶ E} :
    SSet.IsBiexact H ↔ IsExactInEachVariable H :=
  and_congr (forall_congr' fun _ => isExactFunctor_iff_isRightExact hU hE)
    (forall_congr' fun _ => isExactFunctor_iff_isRightExact hV hE)

/-- A functor of two variables that is universal for the functors exact in each variable exhibits
the tensor product of stable infinity-categories. -/
theorem exists_stableTensorProduct {U V T : SSet.{u}} {H : U ⊗ V ⟶ T}
    (hU : SSet.IsStableCategory U) (hV : SSet.IsStableCategory V) (hT : SSet.IsStableCategory T)
    (hi : SSet.IsIdempotentComplete T) (hH : IsExactInEachVariable H)
    (h : ∀ E : SSet.{u}, SSet.IsStableCategory E → SSet.IsIdempotentComplete E →
      ∃ D : (SSet.rightExactFunctors T E : SSet.{u}) ⟶ biexactFunctors U V E,
        D ≫ (biexactFunctors U V E).ι = (SSet.rightExactFunctors T E).ι ≫ (pre H).app E ∧
          InfinityCat.IsEquivalence D) :
    ∃ (D : SSet.StableTensorProduct U V) (e : D.carrier = T), D.mul ≫ eqToHom e = H := by
  refine ⟨⟨⟨hU, hV⟩, T, hT, hi, H, (isBiexact_iff hU hV hT).2 hH, fun E hE hE' => ?_⟩, rfl,
    by rw [eqToHom_refl]; exact Category.comp_id H⟩
  have := hE.quasicategory
  have e := SatakeTheory.OneLabel.isEquivalenceOnto_of_isEquivalenceBetween (h E hE hE')
  refine ⟨fun G G' hG hG' => ?_, fun K hK => ?_⟩
  · exact e.bijective (a := hoObj G) (b := hoObj G') ((isExactFunctor_iff_isRightExact hT hE).1 hG)
      ((isExactFunctor_iff_isRightExact hT hE).1 hG')
  · have hK' : IsExactInEachVariable ((homVertexEquiv (U ⊗ V) E).symm K) := by
      rw [InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex]
      exact (isBiexact_iff hU hV hE).1 hK
    obtain ⟨a, ha, i⟩ := e.exists_iso (b := hoObj K) hK'
    exact ⟨a.as.as, (isExactFunctor_iff_isRightExact hT hE).2 ha, i⟩

/-- Restriction along a functor of two variables preserves finite colimits of exact functors. -/
theorem preservesColimitsOfShape_biexactRestriction {U V T E : SSet.{u}} [Quasicategory T]
    [Quasicategory E] {H : U ⊗ V ⟶ T} (hE : SSet.HasFiniteColimits E)
    {D : (SSet.rightExactFunctors T E : SSet.{u}) ⟶ biexactFunctors U V E}
    (hD : D ≫ (biexactFunctors U V E).ι = (SSet.rightExactFunctors T E).ι ≫ (pre H).app E)
    (K : SSet.{u}) [K.Finite] : InfinityCat.PreservesColimitsOfShape K D := by
  have : Quasicategory (biexactFunctors U V E : SSet.{u}) := quasicategory_fullSubcomplex _
  refine preservesColimitsOfShape_of_exists D fun p => ?_
  obtain ⟨h, x, h₀, hh, -, hd⟩ := exists_isColimitCocone_rightExactFunctors hE K p
  refine ⟨h, x, h₀, hh, isColimitCocone_of_comp_fullSubcomplex_ι _ _
    (isColimitCocone_of_evalAt ?_ fun k => ?_)⟩
  · exact (congrArg (· ≫ D ≫ (biexactFunctors U V E).ι) hh.1).trans (SSet.const_comp x _)
  · have e : D ≫ (biexactFunctors U V E).ι ≫ SSet.evalAt E k =
        (SSet.rightExactFunctors T E).ι ≫ SSet.evalAt E (H.app _ k) := by
      rw [reassoc_of% hD, SSet.pre_app_comp_evalAt]
    have h' := hd (H.app _ k)
    rw [← e] at h'
    have e' : (SSet.evalAt E k).app _ (D.app _ x).1 = (SSet.evalAt E (H.app _ k)).app _ x.1 :=
      congrArg (fun φ => φ.app (op ⦋0⦌) x) e
    rw [← e'] at h'
    exact h'

/-- **The universal property of the tensor product of stable infinity-categories.**  Its universal
functor restricts to an equivalence from the infinity-category of exact functors to that of functors
exact in each variable. -/
theorem exists_isEquivalence_of_stableTensorProduct {U V E : SSet.{u}}
    (D : SSet.StableTensorProduct U V) (hE : SSet.IsStableCategory E)
    (hE' : SSet.IsIdempotentComplete E) :
    ∃ R : (SSet.rightExactFunctors D.carrier E : SSet.{u}) ⟶ biexactFunctors U V E,
      R ≫ (biexactFunctors U V E).ι =
          (SSet.rightExactFunctors D.carrier E).ι ≫ (pre D.mul).app E ∧
        InfinityCat.IsEquivalence R := by
  have := hE.quasicategory
  have := D.isStable.1.quasicategory
  have := D.isStable.2.quasicategory
  have := D.isStableCategory.quasicategory
  have hfin := hasFiniteColimits_of_stable hE
  have hH := (isBiexact_iff D.isStable.1 D.isStable.2 D.isStableCategory).1 D.isBiexact
  let R : (SSet.rightExactFunctors D.carrier E : SSet.{u}) ⟶ biexactFunctors U V E :=
    Subcomplex.lift _ (range_pre_le_biexactFunctors hH)
  have hR : R ≫ (biexactFunctors U V E).ι =
    (SSet.rightExactFunctors D.carrier E).ι ≫ (pre D.mul).app E := Subcomplex.lift_ι _ _
  have : Quasicategory (biexactFunctors U V E : SSet.{u}) := quasicategory_fullSubcomplex _
  refine ⟨R, hR, isEquivalence_of_homotopyCategory (C := ⟨_, quasicategory_fullSubcomplex _⟩)
    (D := ⟨_, quasicategory_fullSubcomplex _⟩) (ObjectProperty.homMk R)
    (fun n => hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_rightExactFunctors hfin) _)
    (fun n => preservesColimitsOfShape_biexactRestriction hfin hR _) ?_⟩
  let Φ := (hoFunctor.map R).toFunctor
  let Ψ := (hoFunctor.map ((pre D.mul).app E)).toFunctor
  let ιT := (hoFunctor.map (SSet.rightExactFunctors D.carrier E).ι).toFunctor
  let ιB := (hoFunctor.map (biexactFunctors U V E).ι).toFunctor
  obtain ⟨_, _⟩ := SatakeTheory.OneLabel.full_faithful_fullSubcomplex_ι
    {G : ((ihom D.carrier).obj E) _⦋0⦌ | SSet.IsRightExact (homOfVertex G)}
  obtain ⟨(hB : ιB.Full), (hB' : ιB.Faithful)⟩ :=
    SatakeTheory.OneLabel.full_faithful_fullSubcomplex_ι
      {x : ((ihom (U ⊗ V)).obj E) _⦋0⦌ | IsExactInEachVariable ((homVertexEquiv (U ⊗ V) E).symm x)}
  have e : Φ ⋙ ιB = ιT ⋙ Ψ := by
    rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← hoFunctor.map_comp,
      ← hoFunctor.map_comp, hR]
  have hbij (a b : hoFunctor.obj (SSet.rightExactFunctors D.carrier E : SSet.{u})) :
      Function.Bijective ((ιT ⋙ Ψ).map : (a ⟶ b) → _) := by
    have h := ((D.universal E hE hE').1 a.as.as.1 b.as.as.1
      ((isExactFunctor_iff_isRightExact D.isStableCategory hE).2
        ((vertex_mem_fullSubcomplex_iff _).1 a.as.as.2))
      ((isExactFunctor_iff_isRightExact D.isStableCategory hE).2
        ((vertex_mem_fullSubcomplex_iff _).1 b.as.as.2)))
    exact h.comp ((Functor.FullyFaithful.ofFullyFaithful ιT).map_bijective a b)
  have : (Φ ⋙ ιB).Full := e ▸ ⟨fun {a b} => (hbij a b).2⟩
  have : (Φ ⋙ ιB).Faithful := e ▸ ⟨fun {a b} => @(hbij a b).1⟩
  have : Φ.Full := Functor.Full.of_comp_faithful Φ ιB
  have : Φ.Faithful := Functor.Faithful.of_comp Φ ιB
  have : Φ.EssSurj := ⟨fun b => by
    have hb : IsExactInEachVariable (homOfVertex b.as.as.1) := by
      rw [← InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex]
      exact (vertex_mem_fullSubcomplex_iff _).1 b.as.as.2
    obtain ⟨G, hG, ⟨i⟩⟩ := (D.universal E hE hE').2 b.as.as.1
      ((isBiexact_iff D.isStable.1 D.isStable.2 hE).2 hb)
    let a : hoFunctor.obj (SSet.rightExactFunctors D.carrier E : SSet.{u}) :=
      hoObj ⟨G, (vertex_mem_fullSubcomplex_iff _).2
        ((isExactFunctor_iff_isRightExact D.isStableCategory hE).1 hG)⟩
    exact ⟨a, ⟨ιB.preimageIso (eqToIso (Functor.congr_obj e a) ≪≫ i)⟩⟩⟩
  exact ({ } : Φ.IsEquivalence)

/-- Every infinity-category is small in its own universe. -/
theorem isSmallStable_self_iff {T : SSet.{u}} :
    IsSmallStable.{u} T ↔ SSet.IsStableCategory T ∧ SSet.IsIdempotentComplete T :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, T, fun _ => inferInstance, 𝟙 T,
    have := h.1.quasicategory
    isEquivalence_of_isIso _⟩⟩

/-- **The tensor product over the point is the tensor product of stable infinity-categories.** -/
theorem isSmallStableTensor_iff_stableTensorProduct {A M N U V T : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    [IsIso p] {r : M ⟶ A} {l : N ⟶ A} {R : (tensoredUnderlying p r : SSet.{u}) ⟶ U}
    {L : (tensoredUnderlying p l : SSet.{u}) ⟶ V} (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) (hR : InfinityCat.IsEquivalence R) (hL : InfinityCat.IsEquivalence L)
    {P : pullback r l ⟶ T} {H : U ⊗ V ⟶ T}
    (hH : AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
      ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ H)) :
    IsSmallStableTensor.{u} p r l P ↔
      (∀ e, IsCoCartesianEdge (barToBase p r l) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (P.app _ e))) ∧
      (SSet.IsIdempotentComplete U ∧ SSet.IsIdempotentComplete V) ∧
        ∃ (D : SSet.StableTensorProduct U V) (e : D.carrier = T), D.mul ≫ eqToHom e = H := by
  refine (isSmallStableTensor_iff_biexact hr hl hR hL hH).trans (and_congr_right fun _ => ?_)
  simp only [isSmallStable_self_iff]
  constructor
  · rintro ⟨⟨hU, hV, hT⟩, hb, h⟩
    exact ⟨⟨hU.2, hV.2⟩, exists_stableTensorProduct hU.1 hV.1 hT.1 hT.2 hb fun E hE hE' =>
      h E ⟨hE, hE'⟩⟩
  · rintro ⟨⟨hU, hV⟩, D, rfl, h⟩
    obtain rfl : D.mul = H := (Category.comp_id D.mul).symm.trans h
    exact ⟨⟨⟨D.isStable.1, hU⟩, ⟨D.isStable.2, hV⟩, D.isStableCategory, D.isIdempotentComplete⟩,
      (isBiexact_iff D.isStable.1 D.isStable.2 D.isStableCategory).1 D.isBiexact, fun E hE =>
        exists_isEquivalence_of_stableTensorProduct D hE.1 hE.2⟩

end FurtherTheorems.PerfectStacks
