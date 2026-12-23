/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.IrreducibleParts
import Canon.Lemmas.StatementNotions.CompactSupport.ProperPoints

/-!
# Compact spaces as closed subschemes

The complex points of a product of proper schemes are the pairs of complex points.  A compact space
embedded in the complex points of a scheme as an open and closed part of the points of a closed
subset is the space of complex points of a reduced closed subscheme.

## Main results

* `TwistedModuli.isHomeomorph_pair`: the complex points of a product.
* `TwistedModuli.exists_closedSubscheme`: compact spaces as closed subschemes.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Set FurtherTheory
open StatementNotions.SchemePoints

noncomputable section

namespace TwistedModuli

variable {X Y Z : Over (Spec (CommRingCat.of ℂ))}

/-- **The complex points of a product of proper schemes** are the pairs of complex points. -/
theorem isHomeomorph_pair (p : Z ⟶ X) (q : Z ⟶ Y) (h : IsPullback p.left q.left X.hom Y.hom)
    [IsProper X.hom] [IsProper Y.hom] : IsHomeomorph
      fun z : analyticPoints Z => (AnalyticPoints.map p z, AnalyticPoints.map q z) := by
  have hp : IsProper p.left := MorphismProperty.of_isPullback h.flip ‹IsProper Y.hom›
  have hZ : IsProper Z.hom := by
    rw [← Over.w p]
    infer_instance
  have := compactSpace_analyticPoints (X := Z)
  have := t2Space_analyticPoints (X := X)
  have := t2Space_analyticPoints (X := Y)
  refine isHomeomorph_iff_continuous_bijective.2
    ⟨(AnalyticPoints.continuous_map p).prodMk (AnalyticPoints.continuous_map q), fun z z' hz => ?_,
      fun ⟨x, y⟩ => ?_⟩
  · exact toHom_injective (h.hom_ext (congrArg (toHom ∘ Prod.fst) hz)
      (congrArg (toHom ∘ Prod.snd) hz))
  · have hxy : toHom x ≫ X.hom = toHom y ≫ Y.hom := (toHom_comp x).trans (toHom_comp y).symm
    refine ⟨⟨h.lift (toHom x) (toHom y) hxy, ?_⟩, Prod.ext (toHom_injective (h.lift_fst _ _ hxy))
      (toHom_injective (h.lift_snd _ _ hxy))⟩
    rw [← Over.w p, h.lift_fst_assoc]
    exact x.2

/-- **A compact space as a closed subscheme**: a compact space embedded in the complex points of `X`
as an open and closed part of the points of a closed subset. -/
theorem exists_closedSubscheme [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] {t : M → analyticPoints X} (ht : Continuous t)
    (hinj : Function.Injective t) {V : Set X.left} (hV : IsClosed V)
    (htV : ∀ m, basePoint (t m) ∈ V) {C : Set (analyticPoints X)} (hC : IsClosed C)
    (hd : Disjoint (range t) C) (h : basePoint ⁻¹' V ⊆ range t ∪ C) :
    ∃ (Z : Over (Spec (CommRingCat.of ℂ))) (i : Z ⟶ X) (Ψ : M ≃ₜ analyticPoints Z),
      IsClosedImmersion i.left ∧ IsReduced Z.left ∧ ∀ m, AnalyticPoints.map i (Ψ m) = t m := by
  have := t2Space_analyticPoints (X := X)
  have htc := ht.isClosedEmbedding hinj
  have hb : IsClosed (basePoint (X := X) ⁻¹' V) := hV.preimage continuous_basePoint
  obtain ⟨T, -, hT, hTt⟩ := exists_isClosed_of_isClopen hV htc.isClosed_range (hC.inter hb)
    (hd.mono_right inter_subset_left) (Subset.antisymm
      (fun p hp => (h hp).imp_right fun hc => ⟨hc, hp⟩)
      (union_subset (range_subset_iff.2 htV) inter_subset_right))
  let K := Scheme.IdealSheafData.vanishingIdeal (X := X.left) ⟨T, hT⟩
  let i : Over.mk (K.subschemeι ≫ X.hom) ⟶ X := Over.homMk K.subschemeι
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion K.subschemeι)
  have hic := AnalyticPoints.isClosedEmbedding_map i
  have hr : range t = range (AnalyticPoints.map i) := by
    rw [range_map_eq_preimage, ← hTt]
    refine congrArg _ (Eq.symm ?_)
    refine K.range_subschemeι.trans ?_
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  let Ψ : M ≃ₜ analyticPoints (Over.mk (K.subschemeι ≫ X.hom)) :=
    htc.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr hr).trans hic.isEmbedding.toHomeomorph.symm)
  exact ⟨_, i, Ψ, hi, Scheme.isReduced_subscheme_vanishingIdeal _, fun m =>
    congrArg Subtype.val (hic.isEmbedding.toHomeomorph.apply_symm_apply _)⟩

/-- The map of points of a composition. -/
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : analyticPoints X) :
    AnalyticPoints.map (f ≫ g) x = AnalyticPoints.map g (AnalyticPoints.map f x) :=
  toHom_injective (Category.assoc _ _ _).symm

/-- The complex points of an equaliser. -/
theorem mem_range_map_equalizer (f g : X ⟶ Y) {x : analyticPoints X} :
    x ∈ range (AnalyticPoints.map (equalizer.ι f g)) ↔
      AnalyticPoints.map f x = AnalyticPoints.map g x := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨z, rfl⟩
    have h1 := congrArg CommaMorphism.left (equalizer.condition f g)
    exact toHom_injective (by
      show (z.1 ≫ (equalizer.ι f g).left) ≫ f.left = (z.1 ≫ (equalizer.ι f g).left) ≫ g.left
      rw [Category.assoc, Category.assoc]
      exact congrArg (z.1 ≫ ·) h1)
  · let x' : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X := Over.homMk (toHom x) (toHom_comp x)
    have hx : x' ≫ f = x' ≫ g := Over.OverMorphism.ext (congrArg toHom h)
    exact AnalyticPoints.mem_range_map _ (equalizer.lift x' hx).left
      (congrArg CommaMorphism.left (equalizer.lift_ι x' hx))

/-- **Pairs of points with the same image**: let `f` and `f₀` be morphisms of proper schemes to a
separated scheme, and let a compact space be embedded as an open and closed part of the pairs of
complex points with the same image.  It is the space of complex points of a reduced closed subscheme
of the product. -/
theorem exists_subscheme_of_pairs {S S₀ S₁ : Over (Spec (CommRingCat.of ℂ))} [IsProper S.hom]
    [IsProper S₀.hom] [IsSeparated S₁.hom] (f : S ⟶ S₁) (f₀ : S₀ ⟶ S₁) {M : Type*}
    [TopologicalSpace M] [CompactSpace M] {t : M → analyticPoints S} {t₀ : M → analyticPoints S₀}
    (ht : Continuous t) (ht₀ : Continuous t₀) (hinj : Function.Injective t)
    (hf : ∀ m, AnalyticPoints.map f (t m) = AnalyticPoints.map f₀ (t₀ m))
    {C : Set (analyticPoints S × analyticPoints S₀)} (hC : IsClosed C) (htC : ∀ m, (t m, t₀ m) ∉ C)
    (h : ∀ y y₀, AnalyticPoints.map f y = AnalyticPoints.map f₀ y₀ →
      (∃ m, t m = y ∧ t₀ m = y₀) ∨ (y, y₀) ∈ C) :
    ∃ (P Z : Over (Spec (CommRingCat.of ℂ))) (i : Z ⟶ P) (p : P ⟶ S) (q : P ⟶ S₀)
      (Ψ : M ≃ₜ analyticPoints Z), IsPullback p.left q.left S.hom S₀.hom ∧
        IsClosedImmersion i.left ∧ IsReduced Z.left ∧
          (∀ m, AnalyticPoints.map (i ≫ p) (Ψ m) = t m) ∧
            ∀ m, AnalyticPoints.map (i ≫ q) (Ψ m) = t₀ m := by
  let P : Over (Spec (CommRingCat.of ℂ)) := Over.mk (pullback.fst S.hom S₀.hom ≫ S.hom)
  let p : P ⟶ S := Over.homMk (pullback.fst S.hom S₀.hom)
  let q : P ⟶ S₀ := Over.homMk (pullback.snd S.hom S₀.hom) pullback.condition.symm
  have hpq : IsPullback p.left q.left S.hom S₀.hom := IsPullback.of_hasPullback S.hom S₀.hom
  have hP : IsProper P.hom := inferInstanceAs (IsProper (pullback.fst S.hom S₀.hom ≫ S.hom))
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.1 (isHomeomorph_pair p q hpq)
  have hp (z) : AnalyticPoints.map p z = (e z).1 := congrArg Prod.fst (congrFun he z).symm
  have hq (z) : AnalyticPoints.map q z = (e z).2 := congrArg Prod.snd (congrFun he z).symm
  let τ (m : M) : analyticPoints P := e.symm (t m, t₀ m)
  have hτ (m : M) : e (τ m) = (t m, t₀ m) := e.apply_symm_apply _
  have hiff (z : analyticPoints P) : basePoint z ∈ range (equalizer.ι (p ≫ f) (q ≫ f₀)).left ↔
      AnalyticPoints.map f (e z).1 = AnalyticPoints.map f₀ (e z).2 := by
    rw [← hp, ← hq, ← mem_preimage, ← range_map_eq_preimage, mem_range_map_equalizer, map_comp,
      map_comp]
  have hd : Disjoint (range τ) (e ⁻¹' C) := by
    rw [disjoint_left]
    rintro _ ⟨m, rfl⟩ h1
    exact htC m (hτ m ▸ h1)
  have hV : basePoint ⁻¹' range (equalizer.ι (p ≫ f) (q ≫ f₀)).left ⊆ range τ ∪ e ⁻¹' C := by
    refine fun z hz => (h _ _ ((hiff z).1 hz)).imp_left ?_
    rintro ⟨m, h1, h2⟩
    exact ⟨m, e.symm_apply_eq.2 (Prod.ext h1 h2)⟩
  obtain ⟨Z, i, Ψ, hi, hZ, hΨ⟩ := exists_closedSubscheme (X := P) (t := τ)
    (e.symm.continuous.comp (ht.prodMk ht₀))
    (fun m m' h => hinj (congrArg Prod.fst (e.symm.injective h)))
    (equalizer.ι (p ≫ f) (q ≫ f₀)).left.isClosedEmbedding.isClosed_range
    (fun m => (hiff _).2 (by rw [hτ]; exact hf m)) (hC.preimage e.continuous) hd hV
  exact ⟨P, Z, i, p, q, Ψ, hpq, hi, hZ, fun m => by rw [map_comp, hΨ, hp, hτ],
    fun m => by rw [map_comp, hΨ, hq, hτ]⟩

end TwistedModuli
