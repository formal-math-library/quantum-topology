import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Stable.ExactLiftSpectra
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.SpectrumDiagramSwap

/-!
# Exact maps into spectrum diagrams are left exact maps

Let `W` be a stable `∞`-category and `S` a quasicategory with pullbacks and a terminal object
whose spectrum diagrams form a stable `∞`-category.  Composing with the value at `((0, 0), 1)`
identifies the right exact maps from `W` to spectrum diagrams with the left exact maps to `S`:
following the iterated suspensions of `W` gives a section, and the composite the other way is
composition with an equivalence of spectrum diagrams.

See more: Lurie, *Higher algebra*, Corollary 1.4.2.23.

## Main results

* `InfinityCat.isLeftExact_of_map_pullbackSquares`: left exactness out of stable categories.
* `InfinityCat.exists_isEquivalence_rightExactFunctors_map`: post-composition with equivalences.
* `InfinityFoundations.exists_isEquivalence_leftExact_evalAt`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

variable {W S : SSet.{u}} [Quasicategory S]

/-- **A map out of a stable ∞-category that carries zero objects to terminal objects and pullback
squares to pullback squares is left exact.** -/
theorem isLeftExact_of_map_pullbackSquares (hW : IsStableCategory W) (F : W ⟶ S)
    (hzero : ∀ z, IsZeroVertex W z → IsHomTerminal S (F.app _ z))
    (hF : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W,
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (w ≫ F))
          ((unitSquareTriangle 1 0).map (w ≫ F))) :
    SSet.IsLeftExact F := by
  have := hW.quasicategory
  have hWop := isStableCategory_op hW
  have := hWop.quasicategory
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨v, hv⟩ := hW.exists_zero
  refine isRightExact_of_map_pushoutSquares _
    (isStronglyInitial_of_isHomInitial ((isHomTerminal_iff_isHomInitial_op W v).1 hv.2))
    (isStronglyInitial_of_isHomInitial ((isHomTerminal_iff_isHomInitial_op S _).1 (hzero v hv)))
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hWop) _) fun w hw => ?_
  obtain ⟨z, rfl⟩ : ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W, opSquare z = w :=
    ⟨opSquare w ≫ opFunctorCompOpFunctorIso.hom.app W, by
      ext d ⟨s, t⟩
      refine congrArg (w.app d) (Prod.ext ?_ ?_) <;>
      · refine SSet.stdSimplex.ext _ _ fun l => ?_
        exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))⟩
  rw [← isPullbackSquare_iff_opSquare] at hw
  rw [opSquare_comp, ← isPullbackSquare_iff_opSquare]
  exact hF z hw

/-- Equivalent maps have equivalent transposes. -/
theorem AreNaturallyEquivalent.curry_congr {A T Y : SSet.{u}} [Quasicategory Y]
    {f g : A ⊗ T ⟶ Y} (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalent (curry f) (curry g) := by
  rw [← Category.id_comp f, ← Category.id_comp g, MonoidalClosed.curry_natural_right,
    MonoidalClosed.curry_natural_right]
  exact (h.ihom_map A).comp_left _

/-- **Composing with an equivalence identifies right exact maps.** -/
theorem exists_isEquivalence_rightExactFunctors_map [Quasicategory W] {A B : SSet.{u}}
    [Quasicategory A] [Quasicategory B] {f : A ⟶ B} (hf : IsEquivalence f) :
    ∃ P : (rightExactFunctors W A : SSet.{u}) ⟶ (rightExactFunctors W B : SSet.{u}),
      P ≫ (rightExactFunctors W B).ι = (rightExactFunctors W A).ι ≫ (ihom W).map f ∧
        IsEquivalence P := by
  have hlift : ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {g : X ⟶ Y},
      IsEquivalence g → Subcomplex.range ((rightExactFunctors W X).ι ≫ (ihom W).map g) ≤
        rightExactFunctors W Y := fun {X Y} _ _ {g} hg =>
    range_le_fullSubcomplex _ fun v => by
      change SSet.IsRightExact (homOfVertex (((ihom W).map g).app _ v.1))
      rw [homOfVertex_map]
      exact isRightExact_comp ((vertex_mem_fullSubcomplex_iff _).1 v.2) hg.isRightExact
  obtain ⟨-, -, G, h₁, h₂⟩ := id hf
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, f, h₂.symm, h₁.symm⟩
  refine ⟨Subcomplex.lift _ (hlift hf), Subcomplex.lift_ι _ _, inferInstance, inferInstance,
    Subcomplex.lift _ (hlift hG), areNaturallyEquivalent_of_comp_ι ?_,
    areNaturallyEquivalent_of_comp_ι ?_⟩
  · rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    simpa using (h₁.ihom_map W).comp_left (rightExactFunctors W A).ι
  · rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    simpa using (h₂.ihom_map W).comp_left (rightExactFunctors W B).ι

end InfinityCat

namespace InfinityFoundations

open InfinityCat (Band IsEquivalence AreNaturallyEquivalent)

variable {S W : SSet.{u}} [Quasicategory S]

/-- **Right exact maps to spectrum diagrams are left exact maps to their target.** -/
theorem exists_isEquivalence_leftExact_evalAt
    (hS : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ S, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ S) (y : S _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (hterm : ∃ t, IsHomTerminal S t)
    (hD : IsStableCategory (spectrumDiagrams S : SSet.{u})) (hW : IsStableCategory W) :
    ∃ R : (rightExactFunctors W (spectrumDiagrams S : SSet.{u}) : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex ((ihom W).obj S) {G | SSet.IsLeftExact (homOfVertex G)} :
          SSet.{u}),
      R ≫ (InfinityCat.fullSubcomplex ((ihom W).obj S)
          {G | SSet.IsLeftExact (homOfVertex G)}).ι =
        (rightExactFunctors W (spectrumDiagrams S : SSet.{u})).ι ≫ (ihom W).map
          ((spectrumDiagrams S).ι ≫ evalAt S
            ((ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]).app _
              (staircaseToBand.app _ (staircaseVertex 0)))) ∧
        IsEquivalence R := by
  let D : SSet.{u} := (spectrumDiagrams S : SSet.{u})
  let J : SSet.{u} := nerve Band.{u} ⊗ Δ[1]
  let j₀ : J _⦋0⦌ :=
    (ι₁ : nerve Band.{u} ⟶ J).app _ (staircaseToBand.app _ (staircaseVertex 0))
  let e₀ : D ⟶ S := (spectrumDiagrams S).ι ≫ evalAt S j₀
  let L := InfinityCat.fullSubcomplex ((ihom W).obj S) {G | SSet.IsLeftExact (homOfVertex G)}
  let X := rightExactFunctors W D
  have := hW.quasicategory
  have := hD.quasicategory
  have : Quasicategory (L : SSet.{u}) :=
    inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))
  have : Quasicategory (X : SSet.{u}) :=
    inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))
  have he₀z : ∀ v, IsHomTerminal D v → IsHomTerminal S (e₀.app _ v) := fun v hv =>
    spectrumDiagrams.isHomTerminal_evalAt_app hS hterm hv j₀
  have he₀p := fun z hz => spectrumDiagrams.isPullbackSquare_comp_evalAt hS hterm z hz j₀
  -- the map `R`
  have hXmem : ∀ v : (X : SSet.{u}) _⦋0⦌, SSet.IsRightExact (homOfVertex v.1) := fun v =>
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 v.2
  let R : (X : SSet.{u}) ⟶ (L : SSet.{u}) := Subcomplex.lift (X.ι ≫ (ihom W).map e₀)
    (InfinityCat.range_le_fullSubcomplex _ fun v => by
      change SSet.IsLeftExact (homOfVertex (((ihom W).map e₀).app _ v.1))
      rw [InfinityCat.homOfVertex_map]
      exact InfinityCat.isLeftExact_of_map_pullbackSquares hW _
        (fun z hz => he₀z _ (InfinityCat.isZeroVertex_app_of_isRightExact hW hD (hXmem v) hz).2)
        fun w hw => by
          rw [← Category.assoc]
          exact he₀p _ (InfinityCat.isPullbackSquare_comp_of_isRightExact hW hD (hXmem v) w hw))
  have hRι : R ≫ L.ι = X.ι ≫ (ihom W).map e₀ := Subcomplex.lift_ι _ _
  -- the two lifts
  obtain ⟨Φ, hΦ₀, hΦr, hΦm⟩ := exists_suspensionDiagram hW
  let eL : (L : SSet.{u}) ⊗ W ⟶ S := (β_ (L : SSet.{u}) W).hom ≫ uncurry L.ι
  let eX : (X : SSet.{u}) ⊗ W ⟶ D := (β_ (X : SSet.{u}) W).hom ≫ uncurry X.ι
  have hLt : ∀ t : (L : SSet.{u}) _⦋0⦌, lift (const t) (𝟙 W) ≫ eL = homOfVertex t.1 := fun t => by
    rw [show homOfVertex t.1 = homOfVertex (L.ι.app _ t) from rfl, InfinityCat.homOfVertex_app_eq,
      ← Category.assoc, lift_braiding_hom]
  have hXt : ∀ t : (X : SSet.{u}) _⦋0⦌, lift (const t) (𝟙 W) ≫ eX = homOfVertex t.1 := fun t => by
    rw [show homOfVertex t.1 = homOfVertex (X.ι.app _ t) from rfl, InfinityCat.homOfVertex_app_eq,
      ← Category.assoc, lift_braiding_hom]
  have hLmem : ∀ t : (L : SSet.{u}) _⦋0⦌, SSet.IsLeftExact (homOfVertex t.1) := fun t =>
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 t.2
  have hLz : ∀ (t : (L : SSet.{u}) _⦋0⦌) (z : W _⦋0⦌), IsZeroVertex W z →
      IsHomTerminal S (eL.app _ (t, z)) := fun t z hz => by
    have : Quasicategory W.op := SSet.JoyalHorn.quasicategory_op
    have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
    have h : IsHomTerminal S ((homOfVertex t.1).app _ z) :=
      (isHomTerminal_iff_isHomInitial_op S _).2 (InfinityCat.IsStronglyInitial.isHomInitial
        (InfinityCat.isStronglyInitial_app_of_isRightExact (hLmem t)
          (InfinityCat.isStronglyInitial_of_isHomInitial
            ((isHomTerminal_iff_isHomInitial_op W z).1 hz.2))))
    rw [← hLt] at h
    change IsHomTerminal S (eL.app _ ((const (X := W) t).app _ z, z)) at h
    rwa [const_app_vertex] at h
  have hLp : ∀ (t : (L : SSet.{u}) _⦋0⦌) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W),
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ lift (const t) (𝟙 W) ≫ eL))
          ((unitSquareTriangle 1 0).map (z ≫ lift (const t) (𝟙 W) ≫ eL)) := fun t z hz => by
    have : Quasicategory W.op := SSet.JoyalHorn.quasicategory_op
    have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
    rw [hLt, InfinityCat.isPullbackSquare_iff_opSquare, ← InfinityCat.opSquare_comp,
      InfinityCat.isPushoutSquare_iff_squareSpan]
    rw [InfinityCat.isPullbackSquare_iff_opSquare,
      InfinityCat.isPushoutSquare_iff_squareSpan] at hz
    have h := (InfinityCat.isRightExact_iff_isColimitCocone _).1 (hLmem t) _ _ _ hz
    simp only [Category.assoc] at h
    exact h
  have hXz : ∀ (t : (X : SSet.{u}) _⦋0⦌) (z : W _⦋0⦌), IsZeroVertex W z →
      IsHomTerminal D (eX.app _ (t, z)) := fun t z hz => by
    have h := (InfinityCat.isZeroVertex_app_of_isRightExact hW hD (hXmem t) hz).2
    rw [← hXt] at h
    change IsHomTerminal D (eX.app _ ((const (X := W) t).app _ z, z)) at h
    rwa [const_app_vertex] at h
  obtain ⟨k, hk, hkv⟩ := exists_lift_spectrumDiagrams hW hΦm eL hLz hLp
  obtain ⟨Z, hZ, hZv⟩ := exists_lift_spectrumDiagrams hW hΦm eX hXz fun t z hz => by
    rw [hXt]
    exact InfinityCat.isPullbackSquare_comp_of_isRightExact hW hD (hXmem t) z hz
  obtain ⟨q, hq, hqe⟩ := exists_isEquivalence_spectrumDiagrams_evalAt hS hterm hD
  have hZp : Z ≫ (spectrumDiagrams D).ι ≫ evalAt D j₀ = eX := by
    rw [hZv, hΦ₀, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hkp : k ≫ e₀ = eL := by
    rw [hkv, hΦ₀, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hRe : R ▷ W ≫ eL = eX ≫ e₀ := by
    simp only [eL, eX, Category.assoc, BraidedCategory.braiding_naturality_left_assoc]
    rw [← MonoidalClosed.uncurry_natural_left, hRι, MonoidalClosed.uncurry_natural_right]
  have hZq : Z ≫ q = R ▷ W ≫ k := by
    rw [← cancel_mono (spectrumDiagrams S).ι, Category.assoc, Category.assoc, hq, ← Category.assoc,
      hZ, hk, ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
    refine congrArg curry ?_
    rw [← Category.assoc (_ ◁ R ▷ W), show (nerve Band.{u} ⊗ Δ[1]) ◁ R ▷ W ≫
        lift (snd _ _ ≫ fst (L : SSet.{u}) W)
          (lift (fst _ _) (snd _ _ ≫ snd (L : SSet.{u}) W) ≫ Φ) =
      lift (snd _ _ ≫ fst (X : SSet.{u}) W)
        (lift (fst _ _) (snd _ _ ≫ snd (X : SSet.{u}) W) ≫ Φ) ≫ R ▷ W by
          ext d ⟨j, r, w⟩ <;> rfl]
    rw [Category.assoc _ eX, Category.assoc _ (R ▷ W) eL, hRe]
  -- the section
  have : Quasicategory (spectrumDiagrams D : SSet.{u}) :=
    inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))
  have hp : IsEquivalence ((spectrumDiagrams D).ι ≫ evalAt D j₀) :=
    InfinityCat.isEquivalence_of_trivialFibration _
      (hasLiftingProperty_spectrumDiagrams_of_stable hD)
  obtain ⟨-, -, G, h₁, h₂⟩ := id hp
  have hθ : IsEquivalence (G ≫ q) :=
    IsEquivalence.comp ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩ hqe
  have hmain : AreNaturallyEquivalent (R ▷ W ≫ k) (eX ≫ G ≫ q) := by
    rw [← hZq, ← hZp]
    simpa using (h₁.comp_left Z).comp_right q
  let K : (L : SSet.{u}) ⟶ (X : SSet.{u}) := Subcomplex.lift (curry ((β_ W (L : SSet.{u})).hom ≫ k))
    (InfinityCat.range_le_fullSubcomplex _ fun t => by
      change SSet.IsRightExact (homOfVertex _)
      rw [InfinityCat.homOfVertex_app_eq, MonoidalClosed.uncurry_curry, ← Category.assoc,
        lift_braiding_hom]
      have hkt : ∀ j, (lift (const t) (𝟙 W) ≫ k) ≫ (spectrumDiagrams S).ι ≫ evalAt S j =
          (lift (const j) (𝟙 W) ≫ Φ) ≫ lift (const t) (𝟙 W) ≫ eL := fun j => by
        rw [Category.assoc, hkv, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
          comp_const, Category.comp_id]
      refine isRightExact_of_evalAt hW hD _ (fun j z hz => ?_) fun j w hw => ?_
      · rw [hkt, hLt, NatTrans.comp_app_apply]
        have h := hLz t _ (InfinityCat.isZeroVertex_app_of_isRightExact hW hW (hΦr j) hz)
        rw [← hLt t]
        change IsHomTerminal S (eL.app _ ((const (X := W) t).app _ _, _))
        rwa [const_app_vertex]
      · rw [hkt, ← Category.assoc]
        exact hLp t _ (InfinityCat.isPullbackSquare_comp_of_isRightExact hW hW (hΦr j) w hw))
  have hKι : K ≫ X.ι = curry ((β_ W (L : SSet.{u})).hom ≫ k) := Subcomplex.lift_ι _ _
  have hKR : K ≫ R = 𝟙 _ := by
    rw [← cancel_mono L.ι, Category.assoc, hRι, reassoc_of% hKι,
      ← MonoidalClosed.curry_natural_right, Category.assoc, hkp, Category.id_comp]
    simp [eL]
  obtain ⟨P, hP, hPe⟩ := InfinityCat.exists_isEquivalence_rightExactFunctors_map (W := W) hθ
  have hRK : IsEquivalence (R ≫ K) := by
    refine hPe.of_areNaturallyEquivalent (InfinityCat.areNaturallyEquivalent_of_comp_ι ?_)
    change AreNaturallyEquivalent (P ≫ X.ι) ((R ≫ K) ≫ X.ι)
    rw [hP, Category.assoc, hKι, ← MonoidalClosed.curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      show X.ι ≫ (ihom W).map (G ≫ q) = curry ((β_ W (X : SSet.{u})).hom ≫ eX ≫ G ≫ q) by
        rw [← MonoidalClosed.curry_uncurry X.ι, ← MonoidalClosed.curry_natural_right]
        simp [eX]]
    exact ((hmain.comp_left _).curry_congr).symm
  obtain ⟨-, -, M, hM₁, hM₂⟩ := hRK
  refine ⟨R, hRι, inferInstance, inferInstance, K ≫ M, ?_, ?_⟩
  · rw [← Category.assoc]
    exact hM₁
  · have h : AreNaturallyEquivalent (M ≫ R) R := by
      simpa [hKR] using hM₂.comp_right R
    have := h.comp_left K
    rwa [hKR, ← Category.assoc] at this

end InfinityFoundations
