/-
Equivariant functors whose numbering is isomorphic to a given one.
-/
import Canon.Lemmas.FoundationalLemmas.Cofinal.ContractibleCommas
import Canon.Lemmas.FusionFieldTheory.FixedPoints.MapFibration
import Canon.Lemmas.HigherCat.NerveIsofibration
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Selections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Equivalent
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Proofs.Coverings
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Involutive
import Canon.Lemmas.FurtherProofs.MultifusionClassification.StrictMaps.Free
import Canon.Lemmas.FurtherProofs.MultifusionClassification.StrictMaps.Functors

/-!
# Equivariant functors with a given numbering

Let `n : V ⥤ Numbers` number a category `V`, and let `p` be a Kan fibration of superspaces over the
nerve of the groupoid of finite sets, with a map from the nerve of `V` over `n`. If equivariant
functors to `V` are up to homotopy the maps to the total space of `p`, those with numbering `s` up
to isomorphism are the maps over `s`.

## Main results

* `areEquivalent_fibre`: the fibre of a Kan fibration over a point is its fibre product with a
  weakly contractible simplicial set that contains the point.
* `areEquivalent_nerve_costructuredArrow`: equivariant functors with a given numbering.
-/

universe v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace FurtherProofs.MultifusionClassification

/-- Base change along a Kan fibration preserves weak equivalences. -/
theorem isWeakEquivalence_of_isPullback_of_fibration {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration f] (h : IsPullback a b f g) (hg : IsWeakEquivalence g) :
    IsWeakEquivalence a :=
  isWeakEquivalence_of_isHomotopyPullback
    ((CobordismProgram.Descent.isSharp_of_fibration f).isHomotopyPullback h) hg

/-- The fibre of a Kan fibration over a point of a weakly contractible simplicial set is the fibre
product with this simplicial set, and weakly equivalent domains have weakly equivalent ones. -/
theorem areEquivalent_fibre {C C' M G E R : SSet.{u}} {c : C ⟶ M} (hc : IsWeakEquivalence c)
    {r : M ⟶ G} [Fibration r] {π : E ⟶ G} [Fibration π] {p : C' ⟶ E} {q : C' ⟶ C}
    (h : IsPullback p q π (c ≫ r)) {t : Δ[0] ⟶ E} (ht : IsWeakEquivalence t) {i : R ⟶ M}
    {j : R ⟶ Δ[0]} (hR : IsPullback i j r (t ≫ π)) : AreEquivalent C' R := by
  have h₁ : IsPullback (pullback.lift p (q ≫ c) (by rw [h.w, Category.assoc])) q
      (pullback.snd π r) c :=
    .of_right (by rwa [pullback.lift_fst]) (pullback.lift_snd _ _ _) (.of_hasPullback π r)
  have h₂ : IsPullback (pullback.lift i (j ≫ t) (by rw [hR.w, Category.assoc])) j
      (pullback.snd r π) t :=
    .of_right (by rwa [pullback.lift_fst]) (pullback.lift_snd _ _ _) (.of_hasPullback r π)
  have := fibration_of_isPullback (IsPullback.of_hasPullback π r)
  have := fibration_of_isPullback (IsPullback.of_hasPullback r π)
  exact (AreEquivalent.of_map (isWeakEquivalence_of_isPullback_of_fibration h₁ hc)).trans
    (.symm (.of_map ((isWeakEquivalence_of_isPullback_of_fibration h₂ ht).comp
      (isWeakEquivalence_of_isIso (pullbackSymmetry r π).hom))))

/-- The projection from a slice of a groupoid is a Kan fibration on nerves. -/
theorem fibration_nerveMap_forget {C : Type u} [Groupoid.{u} C] (X : C) :
    Fibration (nerveMap (Over.forget X)) :=
  let _ : Groupoid (Over X) := Groupoid.ofIsIso fun f => isIso_of_reflects_iso f (Over.forget X)
  fibration_nerveMap_of_exists_lift _ fun A _ f =>
    ⟨Over.mk (inv f ≫ A.hom), Over.homMk f (IsIso.hom_inv_id_assoc f A.hom), rfl,
      (Category.comp_id _).symm⟩

instance : Category (ULift.{w} Numbers) := uliftCategory Numbers

/-- The groupoid of finite sets, in any universes. -/
abbrev LargeNumbers : Type w := ULiftHom.{v} (ULift.{w} Numbers)

/-- The functor that lowers the universes. -/
abbrev LargeNumbers.down : LargeNumbers.{v, w} ⥤ Numbers := ULiftHom.down ⋙ ULift.downFunctor

/-- The functor that raises the universes. -/
abbrev LargeNumbers.up : Numbers ⥤ LargeNumbers.{v, w} := ULift.upFunctor ⋙ ULiftHom.up

/-- **Equivariant functors to `V` with a numbering isomorphic to `s`** are the maps over `s` to a
superspace over the groupoid of finite sets that replaces the nerve of `V`. -/
theorem areEquivalent_nerve_costructuredArrow {Q V : Type w} [Category.{v} Q] [Category.{v} V]
    {τ : IdInvolution Q} {θ : IdInvolution V}
    (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f) (s : Q ⥤ Numbers)
    (hs : ∀ q, s.map (τ.app q) = 𝟙 (s.obj q)) (n : V ⥤ Numbers) {Y : Superspace.{max w v}}
    (p : Y ⟶ numbersSpace) [Fibration p.hom] (e : θ.superspace ⟶ Y)
    (hn : ∀ (m : SimplexCategoryᵒᵖ) (x : ComposableArrows V m.unop.len),
      (e ≫ p).hom.app m x = ⟨x ⋙ n⟩)
    (he : IsWeakEquivalence (familyValue (τ := τ) e)) {R : SSet.{max w v}}
    {f : R ⟶ strictMaps τ.superspace Y}
    (hR : IsPullback f (SSet.stdSimplex.isTerminalObj₀.from _) (strictMapsPost τ.superspace p)
      (strictPoint (numbersMap τ s hs))) :
    AreEquivalent
      (nerve (CostructuredArrow (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight Q V Numbers).obj n :
        EquivariantFunctor τ θ ⥤ (Q ⥤ Numbers)) s)) R := by
  have hθ (x : V) : n.map (θ.app x) = 𝟙 (n.obj x) := by
    let ζ : ComposableArrows ParityCat.{max w v} 1 := ComposableArrows.mk₁
      (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
      (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Parity.{max w v})
    have h := (isModHom_iff_smulApp BZTwo.{max w v}.X θ.superspace.X numbersSpace.X (e ≫ p).hom).1
      inferInstance (op ⦋1⦌) ζ (ComposableArrows.mk₁ (𝟙 x))
    have h' := Functor.congr_hom (congrArg ULift.down (((hn _ _).symm.trans h).trans
      (congrArg (smulApp BZTwo.{max w v}.X numbersSpace.X (n := op ⦋1⦌) ζ) (hn _ _))))
      (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
    refine Eq.trans ?_ (h'.trans ((Category.id_comp _).trans ((Category.comp_id _).trans
      (n.map_id x))))
    exact congrArg n.map ((Category.id_comp _).trans (pow_ofAdd_one θ x)).symm
  let ν := trivialInvolution LargeNumbers.{v, w}
  let e₁ : ν.superspace ⟶ numbersSpace := numbersMap ν LargeNumbers.down fun _ =>
    LargeNumbers.down.map_id _
  have : IsIso e₁.hom :=
    ⟨{ app := fun _ => ↾fun x => x.down ⋙ LargeNumbers.up }, by ext; rfl, by ext; rfl⟩
  have := isIso_familyValue (τ := τ) e₁
  let s' : EquivariantFunctor τ ν := ⟨s ⋙ LargeNumbers.up, fun q =>
    (congrArg LargeNumbers.up.{v, w}.map (hs q)).trans (LargeNumbers.up.{v, w}.map_id _)⟩
  let F : EquivariantFunctor τ θ ⥤ EquivariantFunctor τ ν := ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (n ⋙ LargeNumbers.up)) fun X q =>
      (congrArg LargeNumbers.up.{v, w}.map ((congrArg n.map (X.property q)).trans (hθ _))).trans
        (LargeNumbers.up.{v, w}.map_id _)
  let G : EquivariantFunctor τ ν ⥤ (Q ⥤ Numbers) :=
    ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj LargeNumbers.down
  have : LargeNumbers.down.{v, w}.IsEquivalence :=
    (ULift.equivalence.trans ULiftHom.equiv).isEquivalence_inverse
  have : G.Full := inferInstanceAs (ObjectProperty.ι _ ⋙ _).Full
  have : G.Faithful := inferInstanceAs (ObjectProperty.ι _ ⋙ _).Faithful
  have h₁ : familyValue e ≫ strictMapsPost _ p = nerveMap F ≫ familyValue (τ := τ) e₁ := by
    ext m x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext y
    refine (hn c (stringValue b.unop x y)).trans (ULift.ext _ _ ?_)
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact n.map_comp _ _
  have h₂ : SSet.const (nerveEquiv.symm s') ≫ familyValue (τ := τ) e₁ =
    strictPoint (numbersMap τ s hs) := by
    ext m x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext y
    refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.comp_id (s.map (y.map f))
  have hI {X X' : EquivariantFunctor τ ν} (f : X ⟶ X') : IsIso f := by
    have : IsIso (G.map f) := NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso f G
  have : Fibration (nerveMap (Over.forget s')) :=
    @fibration_nerveMap_forget _ (Groupoid.ofIsIso fun f => hI f) s'
  have : Fibration (strictMapsPost τ.superspace p) :=
    FusionFieldTheory.fibration_equivariantPostcomp (isLevelwiseFree_superspace hτ) p.hom
  refine (AreEquivalent.symm (areEquivalent_nerve (CostructuredArrow.post F G s'))).trans
    (areEquivalent_fibre he (r := strictMapsPost τ.superspace p)
      (π := nerveMap (Over.forget s') ≫ familyValue (τ := τ) e₁)
      (p := nerveMap (CostructuredArrow.toOver F s')) (q := nerveMap (CostructuredArrow.proj F s'))
      ?_ (t := SSet.const (nerveEquiv.symm (Over.mk (𝟙 s')))) ?_ (i := f)
      (j := SSet.stdSimplex.isTerminalObj₀.from _) ?_)
  · rw [h₁]
    exact (FoundationalLemmas.Cofinal.isPullback_nerveMap_toOver F s').of_iso (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (asIso (familyValue (τ := τ) e₁)) (by simp) (by simp) (by simp)
      (by simp)
  · have := isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀
      CartesianMonoidalCategory.isTerminalTensorUnit
      (SSet.const (nerveEquiv.symm (Over.mk (𝟙 s'))) ≫ toUnit (nerve (Over s')))
    exact (isWeakEquivalence_toUnit_nerve Over.mkIdTerminal).of_comp_right
      (isWeakEquivalence_of_isIso _)
  · rw [← Category.assoc]
    exact h₂ ▸ hR

end FurtherProofs.MultifusionClassification
