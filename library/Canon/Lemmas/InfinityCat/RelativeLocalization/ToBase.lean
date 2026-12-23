import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.RelativeLocalization.Large
import Canon.Lemmas.InfinityCat.RelativeLocalization.Strict

/-!
# The relative localization of an opfibration is a coCartesian fibration

Let `p : D ⥤ I` have strongly coCartesian lifts and let `W` be a stable class of vertical
morphisms.  Over a simplicial set isomorphic to the nerve of `I`, the localization of the nerve
of `D` relative to the base at a set of edges whose vertical edges are those of `W` is a
coCartesian fibration.

## Main results

* `InfinityCat.RelativeLocalization.isCoCartesianFibration_relativeLocalization_toBase`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I}

/-- Along a functor with strongly coCartesian lifts isomorphisms lift. -/
theorem exists_isoLift_of_lifts (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (d : D) {i : I} (α : p.obj d ≅ i) :
    ∃ (d' : D) (φ : d ≅ d'), p.IsHomLift α.hom φ.hom := by
  obtain ⟨d', φ, hφ⟩ := hp d α.hom
  have : IsIso φ := Functor.IsStronglyCocartesian.isIso_of_base_isIso p α.hom φ
  exact ⟨d', asIso φ, hφ.toIsHomLift⟩

/-- **The relative localization of an opfibration is a coCartesian fibration.** -/
theorem isCoCartesianFibration_relativeLocalization_toBase
    (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W) {S : SSet.{u + 1}} (e : nerve I ⟶ S)
    [IsIso e] (q : nerve D ⟶ S) (hq : nerveMap p ≫ e = q) (W' : Set ((nerve D) _⦋1⦌))
    (hW' : ∀ x, nerveEdges W x ↔ verticalClass q W' x) :
    IsCoCartesianFibration (relativeLocalization.toBase q W') := by
  obtain ⟨E, L, q₀, hE, hq₀, hLq, hL⟩ := exists_localization_over_large hp hW
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  have : InnerFibration (relativeLocalization.toBase q W') := ⟨(relativeLocalizationData q W').hp⟩
  have := quasicategory_of_innerFibration (relativeLocalization.toBase q W')
  have hL' : IsLocalizationAt (nerveEdges W) (relativeLocalization.unit q W') := by
    rw [show nerveEdges W = verticalClass q W' from funext fun x => propext (hW' x)]
    exact isLocalizationAt_relativeLocalization_unit q W'
  have hq' : relativeLocalization.unit q W' ≫ relativeLocalization.toBase q W' = q := by
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (relativeLocalizationData q W').fac).trans (Limits.pushout.inl_desc _ _ _))
  have h := isCoCartesianFibration_of_isLocalizationAt.{u + 1, u} (p := p) hq₀ hL hL' hLq
    (q' := relativeLocalization.toBase q W' ≫ inv e)
    (by rw [reassoc_of% hq', ← hq, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
    (exists_isoLift_of_lifts hp)
  exact h.of_isPullback
    (IsPullback.of_horiz_isIso (⟨by rw [Category.id_comp]⟩ : CommSq (𝟙 _)
      (relativeLocalization.toBase q W') (relativeLocalization.toBase q W' ≫ inv e) (inv e)))

/-- An edge of the nerve lies over a degenerate edge exactly when its morphism is vertical. -/
theorem app_mk₁_eq_σ_iff {S : SSet.{u + 1}} (e : nerve I ⟶ S) [IsIso e] {a b : D} (f : a ⟶ b) :
    (nerveMap p ≫ e).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        S.σ 0 ((nerveMap p ≫ e).app (op ⦋0⦌) ((nerve D).δ 1 (ComposableArrows.mk₁ f))) ↔
      p.IsHomLift (𝟙 (p.obj a)) f := by
  have hδ : (nerve D).δ 1 (ComposableArrows.mk₁ f) = nerveEquiv.symm a := ComposableArrows.ext₀ rfl
  have hσ : S.σ 0 ((nerveMap p ≫ e).app (op ⦋0⦌) (nerveEquiv.symm a)) =
      e.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (p.obj a))) := by
    have h : (nerveMap p).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (p.obj a) :=
      ComposableArrows.ext₀ rfl
    refine (congrArg (fun z => S.σ 0 (e.app (op ⦋0⦌) z)) h).trans ?_
    rw [← nerve.σ_zero_nerveEquiv_symm]
    exact (SSet.σ_naturality_apply e _ _).symm
  have hbij : Function.Bijective (e.app (op ⦋1⦌)) := (isIso_iff_bijective _).1 inferInstance
  rw [hδ, hσ]
  refine (Iff.trans (Iff.of_eq (congrArg (fun z => e.app (op ⦋1⦌) z =
    e.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (p.obj a)))) (nerveMap_app_mk₁ p f)))
    hbij.1.eq_iff).trans ((mk₁_eq_mk₁_iff _ _).trans ⟨fun ⟨_, h₂, h⟩ => ?_, fun h => ?_⟩)
  · exact IsHomLift.of_fac' p _ f rfl h₂ h
  · exact ⟨rfl, IsHomLift.codomain_eq p (𝟙 (p.obj a)) f,
      IsHomLift.fac' p (𝟙 (p.obj a)) f⟩

variable {A B : Type (u + 1)} [Category.{u} A] [Category.{0} B]

variable (A B) in
/-- The map of the nerve of a product to the nerve of the second factor. -/
def nerveSnd : nerve (A × B) ⟶ nerve B where
  app d := ↾fun (x : ComposableArrows (A × B) d.unop.len) => x ⋙ CategoryTheory.Prod.snd A B
  naturality _ _ _ := rfl

/-- The nerve of a product of categories is the product of the nerves. -/
theorem isIso_lift_nerveMap_fst_nerveSnd :
    IsIso (CartesianMonoidalCategory.lift
      (nerveMap (CategoryTheory.Prod.fst A B) : nerve (A × B) ⟶ nerve A) (nerveSnd A B)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  constructor
  · intro x y h
    have h₁ : (x : ComposableArrows (A × B) _) ⋙ CategoryTheory.Prod.fst A B =
      (y : ComposableArrows (A × B) _) ⋙ CategoryTheory.Prod.fst A B := congrArg Prod.fst h
    have h₂ : (x : ComposableArrows (A × B) _) ⋙ CategoryTheory.Prod.snd A B =
      (y : ComposableArrows (A × B) _) ⋙ CategoryTheory.Prod.snd A B := congrArg Prod.snd h
    exact congrArg₂ Functor.prod' h₁ h₂
  · rintro ⟨x, y⟩
    exact ⟨Functor.prod' (x : ComposableArrows A _) (y : ComposableArrows B _), rfl⟩

end InfinityCat.RelativeLocalization
