import Canon.Bridge.Proofs.InfinityCat.ClassifyingZigzag
import Canon.Lemmas.FurtherTheory.GammaSectionsEvaluation
import Canon.Lemmas.HigherCat.AlgGammaUnique
import Canon.Lemmas.HigherCat.AlgRowsTruncation
import Canon.Lemmas.HigherCat.ClassifyingGamma
import Canon.Lemmas.InfinityCat.GammaFinPointed
import Canon.Lemmas.InfinityCat.TensorColimitsFibres
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Compatibility with colimits does not depend on the presentation by rows

A symmetric monoidal `(∞, 1 + m)`-category `S` is compatible with `K`-indexed colimits if some rows
that present it are.  Its row of objects and 1-morphisms is a symmetric monoidal infinity-category,
for which compatibility with colimits is defined in Lurie's *Higher algebra*, Definition 3.1.1.18.
Two families of rows that present `S` have equivalent rows of this kind: their `Γ`-objects are
joined by natural weak equivalences, so their fibres are equivalent, compatibly with the tensor
products.  So a symmetric monoidal infinity-category is compatible with `K`-indexed colimits as a
higher category exactly if it is so in the sense of the source.

## Main results

* `InfinityCat.exists_fibre_equivalences`: symmetric monoidal infinity-categories with weakly
  equivalent `Γ`-objects have equivalent fibres.
* `HigherCat.IsRowPresentation.isCompatibleWithColimitsOfShape_iff`: independence of the rows.
* `HigherCat.isCompatibleWithColimitsGamma_iff_of_constRows`: agreement with the source.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open HigherCat FurtherTheory

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}}

/-- Equivalent quasicategories have colimits of the same shapes. -/
theorem HasColimitsOfShape.of_isEquivalence {K X Y : SSet.{u}} {F : X ⟶ Y}
    (hY : HasColimitsOfShape K Y) (hF : IsEquivalence F) : HasColimitsOfShape K X := fun p => by
  obtain ⟨hX, hY', G, h₁, h₂⟩ := id hF
  obtain ⟨h, y, hp, hh⟩ := hY (p ≫ F)
  have hG : IsEquivalence G := ⟨hY', hX, F, h₂.symm, h₁.symm⟩
  have hhG := (hG.isColimitCocone_comp_iff hh.1).2 hh
  obtain ⟨h', x', hp', hh', -⟩ := hhG.exists_of_areNaturallyEquivalent (p' := p) (by
    have := (h₁.comp_left p).symm
    rwa [Category.comp_id, ← Category.assoc, ← hp, Category.assoc] at this)
  exact ⟨h', x', hp', hh'⟩

/-- Let the `Γ`-objects of the coCartesian fibrations `q` and `q'` over pointed finite sets be
joined by natural weak equivalences.  Then there are equivalences of the fibres of `q` and `q'` that
commute up to natural equivalence with the functors associated to pointed maps. -/
theorem exists_fibre_equivalences (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration q')
    {S B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (i : S ⟶ B)
    (j : gammaClassifyingDiagram q ⟶ B) (i' : S ⟶ B') (j' : gammaClassifyingDiagram q' ⟶ B')
    (hi : ∀ m K, HigherCat.IsWeakEquivalence ((i.app m).app K))
    (hj : ∀ m K, HigherCat.IsWeakEquivalence ((j.app m).app K))
    (hi' : ∀ m K, HigherCat.IsWeakEquivalence ((i'.app m).app K))
    (hj' : ∀ m K, HigherCat.IsWeakEquivalence ((j'.app m).app K)) :
    ∃ φ : ∀ m : ℕ, (fibre q (NFin.pt.{u} m) : SSet.{u}) ⟶ fibre q' (NFin.pt m),
      (∀ m, IsEquivalence (φ m)) ∧ ∀ (m k : ℕ) (f : Edge (NFin.pt.{u} m) (NFin.pt k))
        {a : (fibre q (NFin.pt m) : SSet.{u}) ⟶ fibre q (NFin.pt k)}, IsAssociatedFunctor q f a →
        ∀ {b : (fibre q' (NFin.pt m) : SSet.{u}) ⟶ fibre q' (NFin.pt k)},
          IsAssociatedFunctor q' f b → AreNaturallyEquivalent (φ m ≫ b) (a ≫ φ k) := by
  obtain ⟨ψ, hψ, nat⟩ := exists_equivalences_of_classifyingDiagram (P := gammaSections q)
    (P' := gammaSections q') (fun m => quasicategory_gammaSections hq m)
    (fun m => quasicategory_gammaSections hq' m) i j i' j' hi hj hi' hj'
  have hev := fun m : SegalGamma => isEquivalence_gammaSectionsEval hq m
  have hev' := fun m : SegalGamma => isEquivalence_gammaSectionsEval hq' m
  choose _ _ r hr₁ hr₂ using id hev
  refine ⟨fun m => r m ≫ ψ m ≫ gammaSectionsEval q' m, fun m => ?_, fun m k f a ha b hb => ?_⟩
  · have hr : IsEquivalence (r m) := ⟨(hev m).2.1, (hev m).1, _, (hr₂ m).symm, (hr₁ m).symm⟩
    exact hr.comp ((hψ m).comp (hev' m))
  obtain ⟨g, rfl⟩ : ∃ g : @Quiver.Hom SegalGamma _ m k,
      nerve.edgeMk (FinPtd.ofGamma.{u}.map g) = f := by
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
    refine ⟨FinPtd.toGamma.{u}.map g, congrArg nerve.edgeMk ?_⟩
    exact (Functor.congr_hom FinPtd.toGamma_comp_ofGamma.{u} g).trans
      ((Category.id_comp _).trans (Category.comp_id g))
  have := fun m => (hev m).1
  have := fun m => (hev m).2.1
  have := fun m => (hev' m).1
  have := fun m => (hev' m).2.1
  have h₁ := areNaturallyEquivalent_map_gammaSectionsEval hq g ha
  have h₂ := areNaturallyEquivalent_map_gammaSectionsEval hq' g hb
  have h₃ : AreNaturallyEquivalent (r m ≫ (gammaSections q).map g) (a ≫ r k) := by
    have e₁ := (hr₁ k).comp_left (r m ≫ (gammaSections q).map g)
    have e₂ := (h₁.comp_left (r m)).comp_right (r k)
    have e₃ := (hr₂ m).comp_right (a ≫ r k)
    simp only [Category.assoc, Category.comp_id, Category.id_comp] at e₁ e₂ e₃
    exact (e₁.trans e₂).trans e₃
  have e₁ := h₂.symm.comp_left (r m ≫ ψ m)
  have e₂ := ((nat g).symm.comp_left (r m)).comp_right (gammaSectionsEval q' k)
  have e₃ := h₃.comp_right (ψ k ≫ gammaSectionsEval q' k)
  simp only [Category.assoc] at e₁ e₂ e₃ ⊢
  exact (e₁.trans e₂).trans e₃

/-- Let the `Γ`-objects of symmetric monoidal infinity-categories `q` and `q'` be joined by natural
weak equivalences.  Then `q` is compatible with `K`-indexed colimits if `q'` is. -/
theorem IsCompatibleWithColimitsOfShape.of_gammaClassifyingDiagram {K : SSet.{u}}
    (hq : InfinityCat.IsSymmetricMonoidal q) (hq' : InfinityCat.IsSymmetricMonoidal q')
    {S B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (i : S ⟶ B)
    (j : gammaClassifyingDiagram q ⟶ B) (i' : S ⟶ B') (j' : gammaClassifyingDiagram q' ⟶ B')
    (hi : ∀ m K, HigherCat.IsWeakEquivalence ((i.app m).app K))
    (hj : ∀ m K, HigherCat.IsWeakEquivalence ((j.app m).app K))
    (hi' : ∀ m K, HigherCat.IsWeakEquivalence ((i'.app m).app K))
    (hj' : ∀ m K, HigherCat.IsWeakEquivalence ((j'.app m).app K))
    (h : IsCompatibleWithColimitsOfShape K (𝟙 _) q') :
    IsCompatibleWithColimitsOfShape K (𝟙 _) q := by
  obtain ⟨φ, hφ, nat⟩ := exists_fibre_equivalences hq.isCoCartesianFibration
    hq'.isCoCartesianFibration i j i' j' hi hj hi' hj'
  refine isCompatibleWithColimitsOfShape_of_fibres_detect (ι := PUnit.{1}) (D := fun _ => V')
    (q := fun _ => q') hq (fun _ => hq') (fun _ => φ) (fun _ m f _ ha _ hb => nat m 1 f ha hb)
    ((h.1 _ rfl).of_isEquivalence (hφ 1)) (fun _ => h) fun c x hx => ?_
  rw [← (hφ 1).isColimitCocone_comp_iff hx]
  exact ⟨fun hh _ => hh, fun hh => hh PUnit.unit⟩

end InfinityCat

namespace HigherCat

open InfinityCat

variable {m : ℕ} {𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}}
  {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)}

/-- If the rows `π` present `S`, the levels of `S` whose last `m` entries are `0` are joined by
natural weak equivalences to the `Γ`-object of the row at `(0, …, 0)`. -/
theorem IsRowPresentation.exists_zigzag (h : IsRowPresentation π S) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
      (i : S ⋙ NUpleSimplicialSpace.truncation (0 + 1) m ⟶ B)
      (j : gammaClassifyingDiagram (π.app (op (zeroIndex m))) ⟶ B),
      (∀ m K, IsWeakEquivalence ((i.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((j.app m).app K) := by
  have hπ := (h.1 (op (zeroIndex m))).isCoCartesianFibration
  obtain ⟨-, Y, B, i, j, hY, hw⟩ := isRowPresentation_truncation h
  obtain ⟨e⟩ := ((isAlgRows_constRows_zero_iff _ 0 _).1 hY).exists_natIso
    (isAlgGamma_gammaClassifyingDiagram hπ)
  refine ⟨B, i, e.inv ≫ j, fun k K => (hw k K).1, fun k K => ?_⟩
  rw [NatTrans.comp_app, NatTrans.comp_app]
  exact (isWeakEquivalence_of_isIso _).comp (hw k K).2

/-- Whether the symmetric monoidal infinity-category of objects and 1-morphisms of `S` is compatible
with `K`-indexed colimits does not depend on the rows that present `S`. -/
theorem IsRowPresentation.isCompatibleWithColimitsOfShape_iff (h : IsRowPresentation π S)
    (h' : IsRowPresentation π' S) (K : SSet.{u}) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) (π.app (op (zeroIndex m))) ↔
      IsCompatibleWithColimitsOfShape K (𝟙 _) (π'.app (op (zeroIndex m))) := by
  obtain ⟨B, i, j, hi, hj⟩ := h.exists_zigzag
  obtain ⟨B', i', j', hi', hj'⟩ := h'.exists_zigzag
  exact ⟨.of_gammaClassifyingDiagram (h'.1 _) (h.1 _) i' j' i j hi' hj' hi hj,
    .of_gammaClassifyingDiagram (h.1 _) (h'.1 _) i j i' j' hi hj hi' hj'⟩

/-- **Compatibility with colimits agrees with the source's.**  Let `S` be presented by the rows
constant at a symmetric monoidal infinity-category `q`: it is `q`, seen as a symmetric monoidal
`(∞, 1 + m)`-category all of whose higher cells are invertible.  Then `S` is compatible with
`K`-indexed colimits if and only if `q` has them and its tensor product preserves them in each
variable. -/
theorem isCompatibleWithColimitsGamma_iff_of_constRows {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hS : IsRowPresentation (constRows m q) S) (K : SSet.{u}) :
    IsCompatibleWithColimitsGamma K S ↔ IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) q :=
  ⟨fun ⟨_, _, h, hK⟩ => (hS.isCompatibleWithColimitsOfShape_iff h K).2 hK.1, fun h =>
    ⟨_, _, hS, h, fun _ => ⟨𝟙 _, (Category.id_comp _).trans (Category.comp_id _).symm,
      fun _ _ hx => hx⟩⟩⟩

end HigherCat
