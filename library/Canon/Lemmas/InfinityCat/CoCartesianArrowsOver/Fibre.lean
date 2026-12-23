import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Comparison
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# CoCartesian arrows are determined by their images and their ends

Let `L : M ⟶ B` be an isofibration between coCartesian fibrations over `N(D)` that preserves
coCartesian edges, and `g` a family of edges of `N(D)` such that over the two ends of every edge
of the family `L` is, with a functor to a common infinity-category, an equivalence to a product,
compatibly with transport along the edge.  Then a coCartesian arrow of `M` over the family is
determined up to a contractible choice by its image in `B` and its end (the mechanism of Lurie,
*Higher algebra*, Proposition 2.1.2.12, for the Segal condition of a module).

## Main results

* `InfinityCat.coCartesianArrowsOver.rlp_toEndLifts`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  MorphismProperty

namespace InfinityCat

/-- Natural equivalence in the first component gives natural equivalence of pairs. -/
theorem AreNaturallyEquivalent.lift_left {A K N : SSet.{u}} {f f' : K ⟶ A}
    (h : AreNaturallyEquivalent f f') (g : K ⟶ N) :
    AreNaturallyEquivalent (CartesianMonoidalCategory.lift f g)
      (CartesianMonoidalCategory.lift f' g) := by
  simpa [comp_lift] using
    (h.lift g).comp_right (CartesianMonoidalCategory.lift (snd N A) (fst N A))

/-- The base change of an isofibration that is, with a second component, equivalent to a
projection is, with that component, equivalent to the product. -/
theorem IsEquivalence.of_isPullback_lift {A M N Y P : SSet.{u}} {r : M ⟶ A} {F : M ⟶ N}
    (hr : IsIsofibration r) (h : IsEquivalence (CartesianMonoidalCategory.lift r F))
    [Quasicategory N] [Quasicategory Y] {y : Y ⟶ A} {t : P ⟶ M} {p' : P ⟶ Y}
    (sq : IsPullback t p' r y) :
    IsEquivalence (CartesianMonoidalCategory.lift p' (t ≫ F)) := by
  have := (h.pullback_lift hr y).iso_comp_iso sq.flip.isoPullback (Iso.refl _)
  simpa [comp_lift] using this

/-- In a pullback square over a map of bases the fibres form a pullback square. -/
theorem isPullback_fibreMapOver {P Y M A W S : SSet.{u}} {t : P ⟶ M} {p' : P ⟶ Y} {r : M ⟶ A}
    {y : Y ⟶ A} (sq : IsPullback t p' r y) {qY : Y ⟶ W} {π : A ⟶ S} (j : W ⟶ S)
    (ht : t ≫ r ≫ π = (p' ≫ qY) ≫ j) (hy : y ≫ π = qY ≫ j) (w : W _⦋0⦌) :
    IsPullback (fibreMapOver (π := p' ≫ qY) (π' := r ≫ π) j t ht w)
      (fibreMap (p := p' ≫ qY) (q := qY) p' rfl w) (fibreMap (p := r ≫ π) (q := π) r rfl _)
      (fibreMapOver (π := qY) (π' := π) j y hy w) := by
  refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ => ?_) fun Z a b h => ?_
  · rw [← cancel_mono (fibre π (j.app _ w)).ι]
    simp only [fibreMapOver, fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      sq.w]
  · rw [← cancel_mono (fibre (p' ≫ qY) w).ι]
    refine sq.hom_ext ?_ ?_
    · have := congrArg (· ≫ (fibre (r ≫ π) (j.app _ w)).ι) h₁
      simpa only [fibreMapOver, Category.assoc, Subcomplex.lift_ι] using this
    · have := congrArg (· ≫ (fibre qY w).ι) h₂
      simpa only [fibreMap, Category.assoc, Subcomplex.lift_ι] using this
  · have hab := congrArg (· ≫ (fibre π (j.app _ w)).ι) h
    simp only [fibreMapOver, fibreMap, Category.assoc, Subcomplex.lift_ι] at hab
    let c : Z ⟶ P := sq.lift (a ≫ (fibre _ _).ι) (b ≫ (fibre _ _).ι)
      (by simpa only [Category.assoc] using hab)
    refine ⟨Subcomplex.lift c (range_le_fibre (p' ≫ qY) w _ ?_), ?_, ?_⟩
    · rw [← Category.assoc, sq.lift_snd, Category.assoc, fibre_ι_comp, comp_const]
    · rw [← cancel_mono (fibre (r ≫ π) (j.app _ w)).ι, fibreMapOver, Category.assoc,
        Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, sq.lift_fst]
    · rw [← cancel_mono (fibre qY w).ι, fibreMap, Category.assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc, sq.lift_snd]

namespace coCartesianArrowsOver

variable {M B W : SSet.{u}} {D : Type u} [Category.{0} D] {L : M ⟶ B} {p : B ⟶ nerve D}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)}

/-- In a fibre the starts form a trivial fibration. -/
theorem rlp_startFibre {X S : SSet.{u}} {q : X ⟶ S} {f : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}
    (hq : IsCoCartesianFibration q) (w : W _⦋0⦌) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (fibreMapOver (f ≫ arrowEnd S 0) (start q f) start_comp w) := by
  refine ⟨fun {u v} sq => ?_⟩
  have hw := congrArg (· ≫ (fibre q ((f ≫ arrowEnd S 0).app _ w)).ι) sq.w
  simp only [fibreMapOver, Category.assoc, Subcomplex.lift_ι] at hw
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_extension hq ∂Δ[n].ι (u ≫ (fibre (proj q f) w).ι)
    (SSet.const w) (v ≫ (fibre q _).ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
    (by rw [Category.assoc, fibre_ι_comp, comp_const, const_comp])
    (by rw [← hw]; simp only [Category.assoc])
  refine ⟨⟨⟨Subcomplex.lift σ (range_le_fibre _ w _ h₂), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre (proj q f) w).ι, Category.assoc, Subcomplex.lift_ι, h₁]
  · rw [← cancel_mono (fibre q _).ι, fibreMapOver, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, h₃]

/-- The starts in a fibre are an equivalence. -/
theorem isEquivalence_startFibre {X S : SSet.{u}} {q : X ⟶ S}
    {f : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S} (hq : IsCoCartesianFibration q) (w : W _⦋0⦌) :
    IsEquivalence (fibreMapOver (f ≫ arrowEnd S 0) (start q f) start_comp w) := by
  have := hq.1
  have := (isCoCartesianFibration_proj (g := f) hq).1
  exact isEquivalence_of_trivialFibration _ (rlp_startFibre hq w)

/-- **Trivial fibration.**  If over the ends of each edge of the family `L` is with a functor to
an infinity-category an equivalence to a product, compatibly with transport along the edge, the
comparison has the lifting property against monomorphisms. -/
theorem rlp_toEndLifts [Quasicategory W] (hL : IsIsofibration L) (hp : IsCoCartesianFibration p)
    (hM : IsCoCartesianFibration (L ≫ p))
    (hc : ∀ e : M _⦋1⦌, IsCoCartesianEdge (L ≫ p) e → IsCoCartesianEdge p (L.app _ e))
    (hseg : ∀ w : W _⦋0⦌, ∃ (N : SSet.{u}) (_ : Quasicategory N)
      (F₀ : (fibre (L ≫ p) ((g ≫ arrowEnd (nerve D) 0).app _ w) : SSet.{u}) ⟶ N)
      (F₁ : (fibre (L ≫ p) ((g ≫ arrowEnd (nerve D) 1).app _ w) : SSet.{u}) ⟶ N),
        IsEquivalence (lift (fibreMap (p := L ≫ p) (q := p) L rfl _) F₀) ∧
        IsEquivalence (lift (fibreMap (p := L ≫ p) (q := p) L rfl _) F₁) ∧
        AreNaturallyEquivalent
          (fibreMapOver (g ≫ arrowEnd (nerve D) 0) (start (L ≫ p) g) start_comp w ≫ F₀)
          (fibreMapOver (g ≫ arrowEnd (nerve D) 1) (finish (L ≫ p) g) finish_comp w ≫ F₁)) :
    (monomorphisms SSet.{u}).rlp (toEndLifts L p g hc) := by
  have hT := isCoCartesianFibration_endLifts (f := g) hL hp hM hc
  have hX := isCoCartesianFibration_proj (g := g) hM
  have hiso := isIsofibration_toEndLifts (f := g) hL hp hM hc
  have := hiso.2.2.1
  have := hT.1
  have := hX.1
  have := hp.1
  have := (isCoCartesianFibration_proj (g := g) hp).1
  refine rlp_monomorphisms_of_fibrewise (toEndLifts_proj L p g hc) hX hT
    (fun e he => isCoCartesianEdge_toEndLifts hL hp hM hc he) fun w => ?_
  let φ := fibreMap (toEndLifts L p g hc) (toEndLifts_proj L p g hc) w
  have hφ : IsIsofibration φ := by
    have key : ∀ (qX : coCartesianArrowsOver (L ≫ p) g ⟶ W)
        (h : toEndLifts L p g hc ≫ endLifts.proj L p g = qX),
        IsIsofibration (fibreMap (toEndLifts L p g hc) h w) := by
      rintro _ rfl
      exact isIsofibration_fibreMap _ _ hiso w
    exact key _ _
  obtain ⟨N, hN, F₀, F₁, hE₀, hE₁, hF⟩ := hseg w
  -- the pairs in the fibre are equivalent to a product
  have ht : pullback.snd (finish p g) L ≫ L ≫ p =
      (pullback.fst (finish p g) L ≫ proj p g) ≫ g ≫ arrowEnd (nerve D) 1 := by
    rw [← Category.assoc, ← pullback.condition (f := finish p g) (g := L), Category.assoc,
      finish_comp, Category.assoc]
  have sq := isPullback_fibreMapOver (IsPullback.of_hasPullback (finish p g) L).flip
    (qY := proj p g) (π := p) (g ≫ arrowEnd (nerve D) 1) ht finish_comp w
  have hT₁ := hE₁.of_isPullback_lift (isIsofibration_fibreMap p L hL _) sq
  have hT₂ := hT₁.comp ((isEquivalence_startFibre (f := g) hp w).whiskerRight N)
  have hstart : φ ≫ fibreMap (p := pullback.fst (finish p g) L ≫ proj p g) (q := proj p g)
      (pullback.fst (finish p g) L) rfl w ≫
        fibreMapOver (g ≫ arrowEnd (nerve D) 0) (start p g) start_comp w =
      fibreMapOver (g ≫ arrowEnd (nerve D) 0) (start (L ≫ p) g) start_comp w ≫
        fibreMap (p := L ≫ p) (q := p) L rfl _ := by
    rw [← cancel_mono (fibre p ((g ≫ arrowEnd (nerve D) 0).app _ w)).ι]
    simp only [φ, fibreMap, fibreMapOver, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, toEndLifts, pullback.lift_fst_assoc]
    exact congrArg (_ ≫ ·) (map_start L p g hc)
  have hfinish : φ ≫ fibreMapOver (π := pullback.fst (finish p g) L ≫ proj p g) (π' := L ≫ p)
      (g ≫ arrowEnd (nerve D) 1) (pullback.snd (finish p g) L) ht w =
      fibreMapOver (g ≫ arrowEnd (nerve D) 1) (finish (L ≫ p) g) finish_comp w := by
    rw [← cancel_mono (fibre (L ≫ p) ((g ≫ arrowEnd (nerve D) 1).app _ w)).ι]
    simp only [φ, fibreMap, fibreMapOver, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, toEndLifts, pullback.lift_snd]
  have hcomp := ((isEquivalence_startFibre (f := g) hM w).comp hE₀).of_areNaturallyEquivalent
    (F₁ := φ ≫ _) (by
      rw [comp_lift, comp_lift_assoc, lift_map, Category.comp_id, Category.assoc, hstart,
        reassoc_of% hfinish]
      exact hF.lift _)
  have hφe : IsEquivalence φ := hT₂.of_comp_right hcomp
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a τ} sq => ?_⟩
  have := hφ.2.2.1
  obtain ⟨σ, hσ, hστ⟩ := hφe.exists_lift_boundary (fun x e he ⟨I⟩ => by
    obtain ⟨x', e', -, he'⟩ := hφ.2.2.2 x _ (Edge.mk e he rfl) ⟨I.ofEq rfl⟩
    exact ⟨e'.edge, e'.src_eq, he'⟩) a τ sq.w
  exact ⟨⟨⟨σ, hσ, hστ⟩⟩⟩

end coCartesianArrowsOver

end InfinityCat
