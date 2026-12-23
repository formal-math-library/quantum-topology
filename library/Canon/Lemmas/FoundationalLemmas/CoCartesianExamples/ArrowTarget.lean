import Canon.InfinityCat.CoCartesianUpToEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.NerveEdges
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The target functor of the category of arrows, and uniqueness of coCartesian lifts

The target functor `Arrow B ⥤ B` is the standard example of a coCartesian fibration: an arrow is
pushed forward along a morphism out of its target by composing.  Its coCartesian morphisms need
not be invertible, and not every morphism of `Arrow B` is coCartesian, so neither is it an
equivalence nor are all its fibres groupoids.  For an inner fibration over a quasicategory two
coCartesian lifts of the same edge out of the same object differ by an invertible morphism.

## Main results

* `FoundationalLemmas.CoCartesianExamples.isCoCartesianFibrationUpToEquivalence_rightFunc`
* `FoundationalLemmas.CoCartesianExamples.isCoCartesianEdge_rightFunc_iff`: the coCartesian edges
  are the squares with invertible source side.
* `FoundationalLemmas.CoCartesianExamples.exists_invertible_comparison`: lifts are unique up to
  invertible morphisms.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace FoundationalLemmas.CoCartesianExamples

section Arrow

variable {B : Type u} [SmallCategory B]

/-- The pushforward of an arrow along a morphism out of its target. -/
@[simps!]
def pushforward (a : Arrow B) {d : B} (g : a.right ⟶ d) : a ⟶ Arrow.mk (a.hom ≫ g) :=
  Arrow.homMk (𝟙 a.left) g (Category.id_comp _)

/-- Every morphism whose target side factors through `g` factors uniquely through the pushforward
along `g`. -/
theorem existsUnique_factor (a : Arrow B) {d : B} (g : a.right ⟶ d) ⦃z : Arrow B⦄ (h : a ⟶ z)
    (w : d ⟶ z.right) (hw : g ≫ w = h.right) :
    ∃! k : Arrow.mk (a.hom ≫ g) ⟶ z, k.right = w ∧ pushforward a g ≫ k = h := by
  refine ⟨Arrow.homMk h.left w ?_, ⟨rfl, ?_⟩, ?_⟩
  · change h.left ≫ z.hom = (a.hom ≫ g) ≫ w
    rw [Category.assoc, hw]
    exact Arrow.w h
  · ext
    · exact Category.id_comp _
    · exact hw
  · rintro k ⟨hk, hk'⟩
    ext
    · exact (Category.id_comp _).symm.trans (congrArg CommaMorphism.left hk')
    · exact hk

/-- A morphism of arrows is coCartesian for the target functor exactly when its source side is
invertible. -/
theorem existsUnique_factor_iff {a b : Arrow B} (f : a ⟶ b) :
    (∀ ⦃z : Arrow B⦄ (h : a ⟶ z) (w : b.right ⟶ z.right), f.right ≫ w = h.right →
      ∃! k : b ⟶ z, k.right = w ∧ f ≫ k = h) ↔ IsIso f.left := by
  constructor
  · intro H
    obtain ⟨k, ⟨hk, hfk⟩, -⟩ := H (pushforward a f.right) (𝟙 _) (Category.comp_id _)
    have h₁ : f.left ≫ k.left = 𝟙 a.left := congrArg CommaMorphism.left hfk
    refine ⟨k.left, h₁, ?_⟩
    obtain ⟨l, -, hl⟩ := H f (𝟙 _) (Category.comp_id _)
    let k' : b ⟶ b := Arrow.homMk (k.left ≫ f.left) (𝟙 _) (by
      rw [Category.assoc, Arrow.w f]
      exact Arrow.w k |>.trans (congrArg (b.hom ≫ ·) hk))
    have e₁ : k' = l := hl k' ⟨rfl, by
      ext
      · change f.left ≫ k.left ≫ f.left = f.left
        rw [← Category.assoc, h₁, Category.id_comp]
      · exact Category.comp_id _⟩
    exact congrArg CommaMorphism.left (e₁.trans (hl (𝟙 b) ⟨rfl, Category.comp_id f⟩).symm)
  · intro hf z h w hw
    refine ⟨Arrow.homMk (inv f.left ≫ h.left) w ?_, ⟨rfl, ?_⟩, ?_⟩
    · rw [Category.assoc, Arrow.w h, IsIso.inv_comp_eq, Arrow.w_assoc, hw]
    · ext
      · exact IsIso.hom_inv_id_assoc f.left h.left
      · exact hw
    · rintro k ⟨hk, hk'⟩
      ext
      · exact (IsIso.eq_inv_comp _).2 (congrArg CommaMorphism.left hk')
      · exact hk

/-- Every morphism out of the target of an arrow has a coCartesian lift. -/
theorem exists_lift (a : Arrow B) (d : B) (g : Arrow.rightFunc.obj a ⟶ d) :
    ∃ (b : Arrow B) (f : a ⟶ b) (e : Arrow.rightFunc.obj b ⟶ d), IsIso e ∧
      Arrow.rightFunc.map f ≫ e = g ∧
        ∀ ⦃z : Arrow B⦄ (h : a ⟶ z) (w : Arrow.rightFunc.obj b ⟶ Arrow.rightFunc.obj z),
          Arrow.rightFunc.map f ≫ w = Arrow.rightFunc.map h →
            ∃! k : b ⟶ z, Arrow.rightFunc.map k = w ∧ f ≫ k = h :=
  ⟨_, pushforward a g, 𝟙 d, inferInstanceAs (IsIso (𝟙 d)), Category.comp_id g,
    existsUnique_factor a g⟩

/-- **The target functor is a coCartesian fibration.** -/
theorem isCoCartesianFibrationUpToEquivalence_rightFunc :
    IsCoCartesianFibrationUpToEquivalence (nerveMap (Arrow.rightFunc : Arrow B ⥤ B)) := by
  refine ⟨inferInstance, inferInstance, fun x d f => ?_⟩
  obtain ⟨y, f', e, hi, hcomp, hc⟩ :=
    exists_lift (nerveEquiv x) (nerveEquiv d) (nerve.homEquiv f)
  obtain ⟨f', rfl⟩ := (nerve.homEquiv (x := x) (y := nerveEquiv.symm y)).surjective f'
  obtain ⟨e, rfl⟩ := (nerve.homEquiv
    (x := (nerveMap (Arrow.rightFunc : Arrow B ⥤ B)).app (Opposite.op ⦋0⦌) (nerveEquiv.symm y))
    (y := d)).surjective e
  exact ⟨nerveEquiv.symm y, f', e,
    ⟨_, 𝟙 (nerve (Arrow B)), _,
      ⟨inferInstance, inferInstance, 𝟙 _, by simpa using areNaturallyEquivalent_refl _,
        by simpa using areNaturallyEquivalent_refl _⟩,
      Category.id_comp _, innerFibration_nerveMap _,
      (isCoCartesianEdge_nerveMap_edge_iff _ f').2 hc⟩,
    (isInvertibleEdge_iff_isIso_homEquiv e).2 hi,
    (nonempty_compStruct_iff_homEquiv _ _ _).2
      ((congrArg (· ≫ nerve.homEquiv e) (homEquiv_map_nerveMap _ f')).trans hcomp)⟩

/-- For the target functor the coCartesian edges are the squares with invertible source side. -/
theorem isCoCartesianEdge_rightFunc_iff {a b : Arrow B} (f : a ⟶ b) :
    IsCoCartesianEdge (nerveMap (Arrow.rightFunc : Arrow B ⥤ B)) (ComposableArrows.mk₁ f) ↔
      IsIso f.left :=
  (isCoCartesianEdge_nerveMap_mk₁_iff _ f).trans (existsUnique_factor_iff f)

end Arrow

/-- Two coCartesian lifts of the same edge out of the same object differ by an invertible
morphism between their targets. -/
theorem exists_invertible_comparison {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : InnerFibration p) {x y y' : X _⦋0⦌} (e : Edge x y) (e' : Edge x y')
    (he : IsCoCartesianEdge p e.edge) (he' : IsCoCartesianEdge p e'.edge)
    (h : p.app _ e.edge = p.app _ e'.edge) :
    ∃ r : Edge y y', IsInvertibleEdge r ∧ Nonempty (Edge.CompStruct e r e') := by
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex e'.edge (e'.src_eq.trans e.src_eq.symm)
    (S.σ 1 (p.app _ e.edge)) (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans h)
  let r : Edge y y' := Edge.mk (X.δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      ((congrArg (X.δ 0) hσ₂).trans e.tgt_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      ((congrArg (X.δ 0) hσ₁).trans e'.tgt_eq))
  have hr : IsCoCartesianEdge p r.edge :=
    IsCoCartesianEdge.second_of_triangle hp σ (by rw [hσ₂]; exact he) (by rw [hσ₁]; exact he')
  have hb : S.IsInvertibleEdge (p.app _ r.edge) := by
    have : p.app _ r.edge = S.σ 0 (S.δ 0 (p.app _ e.edge)) := by
      change p.app _ (X.δ 0 σ) = _
      rw [δ_naturality_apply, hσ]
      exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _
    rw [this]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨I⟩ := hr.isInvertibleEdge_of_base hp r hb
  exact ⟨r, InfinityCat.CoreKan.isInvertibleEdge_of_invStruct (I.ofEq rfl),
    ⟨Edge.CompStruct.mk σ hσ₂ rfl hσ₁⟩⟩

end FoundationalLemmas.CoCartesianExamples
