import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.ModuleFunctorComposition
import Canon.Lemmas.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.FurtherNotions.SelfModule.TensorIso
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Tensor products of modules are unique

Two bilinear functors that exhibit tensor products of the same modules differ by an equivalence of
modules.  For this, sections of a map are compared in the infinity-category of all sections with a
given property.

## Main definitions and results

* `InfinityCat.AreEquivalentSections`
* `InfinityCat.IsUniversalBilinear.exists_factor`
* `InfinityCat.IsUniversalBilinear.exists_isEquivalenceOver`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Sections

variable {M E E' B : SSet.{u}} {π : E ⟶ B} {π' : E' ⟶ B} {m : M ⟶ B} {P : (M ⟶ E) → Prop}
  {P' : (M ⟶ E') → Prop}

/-- Each section with the property is given by one point of their infinity-category. -/
theorem existsUnique_point_sectionsWith (F : M ⟶ E) (hF : F ≫ π = m ∧ P F) :
    ∃! g : Δ[0] ⟶ (sectionsWith π m P : SSet.{u}),
      MonoidalClosed.uncurry (g ≫ (sectionsWith π m P).ι) = fst M Δ[0] ≫ F := by
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (π := π) (m := m) (P := P) (fst M Δ[0] ≫ F)
    (by rw [Category.assoc, hF.1]) fun v => by simpa using hF.2
  exact ⟨g, hg, fun g' hg' => (cancel_mono (sectionsWith π m P).ι).1
    (MonoidalClosed.uncurry_injective (hg'.trans hg.symm))⟩

/-- Each point of the infinity-category of sections with a property gives one. -/
theorem exists_section_of_point (g : Δ[0] ⟶ (sectionsWith π m P : SSet.{u})) :
    ∃ F : M ⟶ E, (F ≫ π = m ∧ P F) ∧
      MonoidalClosed.uncurry (g ≫ (sectionsWith π m P).ι) = fst M Δ[0] ≫ F := by
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have e : (homVertexEquiv M E).symm (g.app _ o).1 =
      lift (𝟙 M) (SSet.const o) ≫ MonoidalClosed.uncurry (g ≫ (sectionsWith π m P).ι) :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ (sectionsWith π m P).ι) o
  refine ⟨_, sectionsWith_vertex (g.app _ o), ?_⟩
  rw [e, ← Category.assoc, comp_lift]
  refine ((congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ (𝟙 _) ?_ ?_)).trans
    (Category.id_comp _)).symm
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

variable (π m P) in
/-- Two sections with a property are equivalent in the infinity-category of such sections. -/
def AreEquivalentSections (F F' : M ⟶ E) : Prop :=
  ∃ g g' : Δ[0] ⟶ (sectionsWith π m P : SSet.{u}),
    MonoidalClosed.uncurry (g ≫ (sectionsWith π m P).ι) = fst M Δ[0] ≫ F ∧
      MonoidalClosed.uncurry (g' ≫ (sectionsWith π m P).ι) = fst M Δ[0] ≫ F' ∧
        AreNaturallyEquivalent g g'

namespace AreEquivalentSections

variable {F F' F'' : M ⟶ E}

/-- Equivalent sections are naturally equivalent over the base. -/
theorem areNaturallyEquivalentOver [InnerFibration π] (hF : F ≫ π = m)
    (h : AreEquivalentSections π m P F F') : AreNaturallyEquivalentOver π F F' := by
  obtain ⟨g, g', hg, hg', H, h₀, h₁, hH⟩ := h
  let S := sectionsWith π m P
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (SSet.const o) (𝟙 _)
  let K : M ⊗ Δ[1] ⟶ E := MonoidalClosed.uncurry ((j ≫ H) ≫ S.ι)
  have hK : K = M ◁ (j ≫ H) ≫ MonoidalClosed.uncurry S.ι := MonoidalClosed.uncurry_natural_left _ _
  have key : ∀ {i : ∀ X : SSet.{u}, X ⟶ X ⊗ Δ[1]} {f : Δ[0] ⟶ (S : SSet.{u})} {G : M ⟶ E},
      i M ≫ M ◁ j = lift (𝟙 M) (SSet.const o) ≫ M ◁ i Δ[0] → i Δ[0] ≫ H = f →
        MonoidalClosed.uncurry (f ≫ S.ι) = fst M Δ[0] ≫ G → i M ≫ K = G :=
    fun {i f G} e hf hG => by
      rw [hK, whiskerLeft_comp, Category.assoc, reassoc_of% e, ← whiskerLeft_comp_assoc, hf,
        ← MonoidalClosed.uncurry_natural_left, hG, lift_fst_assoc, Category.id_comp]
  refine areNaturallyEquivalentOver_of_transformation K (key (i := fun _ => ι₀) ?_ h₀ hg)
    (key (i := fun _ => ι₁) ?_ h₁ hg') ?_ fun k => ?_
  · exact CartesianMonoidalCategory.hom_ext _ _ rfl
      (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl)
  · exact CartesianMonoidalCategory.hom_ext _ _ rfl
      (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl)
  · rw [hF]
    exact uncurry_sections_comp ((j ≫ H) ≫
      Subcomplex.homOfLE (inf_le_left : sectionsWith π m P ≤ sections π m))
  · refine isInvertibleEdge_of_edge_eq ?_ ((hH o).map (lift (SSet.const k) (𝟙 _) ≫
      MonoidalClosed.uncurry S.ι))
    change (lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry S.ι).app _
      (yonedaEquiv (lift (SSet.const o) (𝟙 Δ[1]) ≫ H)) = yonedaEquiv (lift _ (𝟙 Δ[1]) ≫ K)
    rw [← yonedaEquiv_comp, hK, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun f => yonedaEquiv (f ≫ _)) (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)

/-- Equivalence of sections is transitive. -/
theorem trans [InnerFibration π] (h : AreEquivalentSections π m P F F')
    (h' : AreEquivalentSections π m P F' F'') : AreEquivalentSections π m P F F'' := by
  obtain ⟨g, g', hg, hg', h⟩ := h
  obtain ⟨k, k', hk, hk', h'⟩ := h'
  obtain rfl : g' = k := (cancel_mono (sectionsWith π m P).ι).1
    (MonoidalClosed.uncurry_injective (hg'.trans hk.symm))
  exact ⟨g, k', hg, hk', h.trans h'⟩

/-- Composition on the outside keeps equivalence of sections. -/
theorem postcomp (h : AreEquivalentSections π m P F F') {φ : E ⟶ E'} (hφ : φ ≫ π' = π)
    (hPP : ∀ f : M ⟶ E, f ≫ π = m → P f → P' (f ≫ φ)) :
    AreEquivalentSections π' m P' (F ≫ φ) (F' ≫ φ) := by
  obtain ⟨g, g', hg, hg', h⟩ := h
  have e : ∀ {f : Δ[0] ⟶ (sectionsWith π m P : SSet.{u})} {G : M ⟶ E},
      MonoidalClosed.uncurry (f ≫ (sectionsWith π m P).ι) = fst M Δ[0] ≫ G →
        MonoidalClosed.uncurry ((f ≫ sectionsPostcomposition (Q := P') hφ hPP) ≫
          (sectionsWith π' m P').ι) = fst M Δ[0] ≫ G ≫ φ := fun {f G} hf => by
    rw [Category.assoc, sectionsPostcomposition, Subcomplex.lift_ι, ← Category.assoc,
      MonoidalClosed.uncurry_natural_right, hf, Category.assoc]
  exact ⟨_, _, e hg, e hg', h.comp_right _⟩

end AreEquivalentSections

end Sections

section Base

variable {X Y S S' : SSet.{u}} {p : X ⟶ S} {r : Y ⟶ S} {b : S ⟶ S'}

/-- A natural equivalence over the base is one over every base below it. -/
theorem AreNaturallyEquivalentOver.comp_base [InnerFibration (r ≫ b)] {F G : X ⟶ Y}
    (h : AreNaturallyEquivalentOver r F G) : AreNaturallyEquivalentOver (r ≫ b) F G := by
  obtain ⟨H, h₀, h₁, hH, hi⟩ := h.exists_invertibleTransformation
  exact areNaturallyEquivalentOver_of_transformation H h₀ h₁
    ((congrArg (· ≫ b) hH).trans (by simp only [Category.assoc])) hi

/-- An equivalence over the base is one over every base below it. -/
theorem IsEquivalenceOver.comp_base [InnerFibration (p ≫ b)] [InnerFibration (r ≫ b)] {F : X ⟶ Y}
    (h : IsEquivalenceOver p r F) : IsEquivalenceOver (p ≫ b) (r ≫ b) F := by
  obtain ⟨hF, G, hG, h₁, h₂⟩ := h
  exact ⟨by rw [reassoc_of% hF], G, by rw [reassoc_of% hG], h₁.comp_base, h₂.comp_base⟩

end Base

variable {V N M T T' E : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}
  {sT' : T' ⟶ NMarked.{u} Unit} {rT' : T' ⟶ V} {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}
  {P : modulePairs sN rN sM rM ⟶ T} {P' : modulePairs sN rN sM rM ⟶ T'}

variable (sN rN sM rM sE rE) in
/-- Two bilinear functors that preserve small colimits in each variable are equivalent. -/
abbrev AreEquivalentBilinear (B B' : modulePairs sN rN sM rM ⟶ E) : Prop :=
  AreEquivalentSections (lift sE rE)
    (lift (bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra sN rN sM rM))
      (modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE) B B'

/-- Restriction along `P` of the point given by a functor is the point given by the restriction. -/
theorem uncurry_point_comp
    {R : (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u}) ⟶
      modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE}
    (hR : R ≫ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι =
      (cocontinuousModuleFunctors.{w} sT rT sE rE).ι ≫ (MonoidalClosed.pre P).app E)
    {f : Δ[0] ⟶ (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u})} {F : T ⟶ E}
    (hf : MonoidalClosed.uncurry (f ≫ (cocontinuousModuleFunctors.{w} sT rT sE rE).ι) =
      fst T Δ[0] ≫ F) :
    MonoidalClosed.uncurry ((f ≫ R) ≫ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι) =
      fst _ Δ[0] ≫ P ≫ F := by
  rw [Category.assoc, hR, ← Category.assoc, MonoidalClosed.uncurry_pre_app, hf,
    whiskerRight_fst_assoc]

/-- **Each bilinear functor factors through a tensor product**, up to equivalence. -/
theorem IsUniversalBilinear.exists_factor (hP : IsUniversalBilinear.{w} q sN rN sM rM sT rT P)
    (hE : IsPresentableCommutativeModule.{w} q sE rE) {B : modulePairs sN rN sM rM ⟶ E}
    (hB : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE B) :
    ∃ F : T ⟶ E, IsCocontinuousModuleFunctor.{w} sT rT sE rE F ∧
      AreEquivalentBilinear.{w} sN rN sM rM sE rE (P ≫ F) B := by
  obtain ⟨R, hR, -, -, S, -, hS⟩ := hP.2.2.2.2 E sE rE hE
  obtain ⟨b, hb, -⟩ : ∃! b : Δ[0] ⟶ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u}),
      MonoidalClosed.uncurry (b ≫ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι) =
        fst _ Δ[0] ≫ B :=
    existsUnique_point_sectionsWith B ⟨by rw [comp_lift, hB.1, hB.2.choose], hB⟩
  obtain ⟨F, hF, hF'⟩ := exists_section_of_point (π := lift sE rE) (m := lift sT rT)
    (P := IsCocontinuousModuleFunctor.{w} sT rT sE rE) (b ≫ S)
  exact ⟨F, hF.2, (b ≫ S) ≫ R, b, uncurry_point_comp hR hF', hb,
    (congrArg₂ AreNaturallyEquivalent (Category.assoc b S R).symm (Category.comp_id b)).mp
      (hS.comp_left b)⟩

/-- Linear functors out of a tensor product that agree on it up to equivalence are equivalent. -/
theorem IsUniversalBilinear.areNaturallyEquivalentOver_of_comp
    (hP : IsUniversalBilinear.{w} q sN rN sM rM sT rT P)
    (hE : IsPresentableCommutativeModule.{w} q sE rE) {F F' : T ⟶ E}
    (hF : IsCocontinuousModuleFunctor.{w} sT rT sE rE F)
    (hF' : IsCocontinuousModuleFunctor.{w} sT rT sE rE F')
    (h : AreEquivalentBilinear.{w} sN rN sM rM sE rE (P ≫ F) (P ≫ F')) :
    AreNaturallyEquivalentOver (lift sE rE) F F' := by
  obtain ⟨R, hR, hRe⟩ := hP.2.2.2.2 E sE rE hE
  obtain ⟨g, g', hg, hg', h⟩ := h
  have key : ∀ {F : T ⟶ E}
      {g : Δ[0] ⟶ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u})},
      MonoidalClosed.uncurry (g ≫ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι) =
        fst _ Δ[0] ≫ P ≫ F → IsCocontinuousModuleFunctor.{w} sT rT sE rE F →
      ∃ f : Δ[0] ⟶ (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u}), f ≫ R = g ∧
        MonoidalClosed.uncurry (f ≫ (cocontinuousModuleFunctors.{w} sT rT sE rE).ι) =
          fst T Δ[0] ≫ F := fun {F g} hg hF => by
    obtain ⟨f, hf, -⟩ : ∃! f : Δ[0] ⟶ (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u}),
        MonoidalClosed.uncurry (f ≫ (cocontinuousModuleFunctors.{w} sT rT sE rE).ι) =
          fst T Δ[0] ≫ F :=
      existsUnique_point_sectionsWith F ⟨by rw [comp_lift, hF.1, hF.2.choose], hF⟩
    exact ⟨f, (cancel_mono (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι).1
      (MonoidalClosed.uncurry_injective ((uncurry_point_comp hR hf).trans hg.symm)), hf⟩
  obtain ⟨f, rfl, hf⟩ := key hg hF
  obtain ⟨f', rfl, hf'⟩ := key hg' hF'
  have := hRe.1
  have := hE.1.innerFibration_lift
  exact AreEquivalentSections.areNaturallyEquivalentOver (π := lift sE rE) (m := lift sT rT)
    (P := IsCocontinuousModuleFunctor.{w} sT rT sE rE) (by rw [comp_lift, hF.1, hF.2.choose])
      ⟨f, f', hf, hf', hRe.cancel_right h⟩

/-- A bilinear functor and one equivalent to it stay equivalent after a linear functor. -/
theorem AreEquivalentBilinear.comp {B B' : modulePairs sN rN sM rM ⟶ T}
    (h : AreEquivalentBilinear.{w} sN rN sM rM sT rT B B') {F : T ⟶ E}
    (hF : IsCocontinuousModuleFunctor.{w} sT rT sE rE F) :
    AreEquivalentBilinear.{w} sN rN sM rM sE rE (B ≫ F) (B' ≫ F) :=
  AreEquivalentSections.postcomp h (by rw [comp_lift, hF.1, hF.2.choose]) fun _ _ hB => hB.comp hF

/-- **Tensor products of modules are unique**: two that are exhibited by bilinear functors differ
by an equivalence of modules that preserves small colimits. -/
theorem IsUniversalBilinear.exists_isEquivalenceOver
    (hP : IsUniversalBilinear.{w} q sN rN sM rM sT rT P)
    (hP' : IsUniversalBilinear.{w} q sN rN sM rM sT' rT' P') :
    ∃ F : T ⟶ T', IsCocontinuousModuleFunctor.{w} sT rT sT' rT' F ∧
      IsEquivalenceOver (lift sT rT) (lift sT' rT') F ∧
        AreNaturallyEquivalentOver (lift sT' rT') (P ≫ F) P' := by
  have key : ∀ {X Y : SSet.{u}} {sX : X ⟶ NMarked.{u} Unit} {rX : X ⟶ V}
      {sY : Y ⟶ NMarked.{u} Unit} {rY : Y ⟶ V} {A : modulePairs sN rN sM rM ⟶ X}
      {B : modulePairs sN rN sM rM ⟶ Y}, IsUniversalBilinear.{w} q sN rN sM rM sX rX A →
        ∀ {F : X ⟶ Y} {G : Y ⟶ X}, IsCocontinuousModuleFunctor.{w} sX rX sY rY F →
          IsCocontinuousModuleFunctor.{w} sY rY sX rX G →
            AreEquivalentBilinear.{w} sN rN sM rM sY rY (A ≫ F) B →
              AreEquivalentBilinear.{w} sN rN sM rM sX rX (B ≫ G) A →
                AreNaturallyEquivalentOver (lift sX rX) (F ≫ G) (𝟙 X) := by
    intro X Y sX rX sY rY A B hA F G hF hG h h'
    have := hA.2.2.1.1.innerFibration_lift
    refine hA.areNaturallyEquivalentOver_of_comp hA.2.2.1 (hF.comp hG)
      (FurtherNotions.isCocontinuousModuleFunctor_of_iso hA.2.2.1.1.isCoCartesianFibration
        hA.2.2.1.1.isCoCartesianFibration (Iso.refl X) (Category.id_comp _)
          (Category.id_comp _)) ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (h.comp hG).trans h'
  obtain ⟨F, hF, h⟩ := hP.exists_factor hP'.2.2.1 hP'.2.2.2.1
  obtain ⟨G, hG, h'⟩ := hP'.exists_factor hP.2.2.1 hP.2.2.2.1
  have := hP'.2.2.1.1.innerFibration_lift
  have := hP.2.2.1.1.isIsofibration.1
  exact ⟨F, hF, ⟨by rw [comp_lift, hF.1, hF.2.choose], G, by rw [comp_lift, hG.1, hG.2.choose],
    LanglandsSpectral.areNaturallyEquivalentOver_symm (key hP hF hG h h'), key hP' hG hF h' h⟩,
    AreEquivalentSections.areNaturallyEquivalentOver
      (by rw [comp_lift, Category.assoc, Category.assoc, hF.1, hF.2.choose, hP.2.2.2.1.1,
        hP.2.2.2.1.2.choose]
          rfl) h⟩

/-- The underlying infinity-categories of two tensor products of the same modules are
equivalent. -/
theorem IsUniversalBilinear.exists_isEquivalence_underlying
    (hP : IsUniversalBilinear.{w} q sN rN sM rM sT rT P)
    (hP' : IsUniversalBilinear.{w} q sN rN sM rM sT' rT' P') :
    ∃ (F : T ⟶ T') (h : F ≫ sT' = sT), IsCocontinuousModuleFunctor.{w} sT rT sT' rT' F ∧
      IsEquivalence (fibreMap F h (NMarked.pt 0)) := by
  obtain ⟨F, hF, he, -⟩ := hP.exists_isEquivalenceOver hP'
  have := hP.2.2.1.1.isCoCartesianFibration.1
  have := hP'.2.2.1.1.isCoCartesianFibration.1
  have e : lift sT rT ≫ fst _ _ = sT := lift_fst _ _
  have e' : lift sT' rT' ≫ fst _ _ = sT' := lift_fst _ _
  have : InnerFibration (lift sT rT ≫ fst _ _) := by rwa [e]
  have : InnerFibration (lift sT' rT' ≫ fst _ _) := by rwa [e']
  have h := he.comp_base (b := fst (NMarked.{u} Unit) V)
  rw [e, e'] at h
  exact ⟨F, hF.2.choose, hF, h.isEquivalence_fibreMap _⟩

end InfinityCat
