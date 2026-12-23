import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.Proofs.TowerSectionsFamily
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.InfinityCat.VerticalClasses

/-!
# The pointwise criterion over a tower with models of the arrows

Let a category `J` with an object `k₀` and a tower `I` in it map to the arrows out of `y`,
compatibly with a tower of structured arrows, and let relative nerves of two diagrams of Kan
complexes model the arrows between auxiliary sections over `J`, the first those from `f` to `sM`,
the second those from `s₁` to `sM`.  When `ζ`, `η` and `eO` compare these sections with `a`, `b`
and `o`, the criterion for composition with `ε` is a statement on the two diagrams.

## Main definitions and results

* `InfinityCat.sectionArrows.restrictPairs`, `InfinityCat.sectionArrows.valueArrows`;
* `InfinityCat.isWeakEquivalence_pairsPush_structuredArrow_models`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

open Export (relativeNerve)
open mappingFibration (cylinderPair)
open Monadicity (objVertex valueIncl pushHom)
open sectionArrows (proj IsComposite cylinder toPt compClass constClass sectionAt)

namespace sectionArrows

variable {E S Z K : SSet.{u}} {q : E ⟶ S}

/-- The arrows of pairs, between the restrictions of the sections. -/
def restrictPairs (a b : K ⟶ E) (z : Z ⟶ K) :
    pullback (proj q a b) z ⟶ sectionArrows q (z ≫ a) (z ≫ b) :=
  reindex (pullback.fst _ _) (pullback.snd _ _) (pullback.condition_assoc a).symm
    (pullback.condition_assoc b).symm

variable {J : Type u} [SmallCategory J] {f g : nerve J ⟶ E} {V : J ⥤ SSet.{u}}

/-- An object as a point of the nerve. -/
abbrev objPoint (k : J) : (Δ[0] : SSet.{u}) ⟶ nerve J :=
  SSet.const (objVertex k)

/-- A map from a relative nerve to arrows over the nerve, on the value at an object. -/
def valueArrows (μ : relativeNerve V ⟶ sectionArrows q f g)
    (hμ : μ ≫ proj q f g = Export.relativeNerve.proj V) (k : J) :
    V.obj k ⟶ sectionArrows q (objPoint k ≫ f) (objPoint k ≫ g) :=
  atPoint (valueIncl V k ≫ μ)
    (by rw [Category.assoc, hμ, Monadicity.valueIncl_proj, SSet.comp_const]) rfl rfl

end sectionArrows

namespace sectionArrows

variable {E S Z L L' : SSet.{u}} {q : E ⟶ S}

/-- The start of a family over an edge of the nerve of a category. -/
theorem ι₀_proj_homEdge {J : Type u} [SmallCategory J] {a b : nerve J ⟶ E} {k k' : J}
    {h : k ⟶ k'} {F : L ⊗ Δ[1] ⟶ sectionArrows q a b}
    (hF : F ≫ proj q a b = snd _ _ ≫ SSet.yonedaEquiv.symm (Monadicity.homEdge h)) :
    (ι₀ ≫ F) ≫ proj q a b = SSet.const (objVertex k) := by
  rw [Category.assoc, hF, ι₀_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_vertex_zero]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- The end of a family over an edge of the nerve of a category. -/
theorem ι₁_proj_homEdge {J : Type u} [SmallCategory J] {a b : nerve J ⟶ E} {k k' : J}
    {h : k ⟶ k'} {F : L ⊗ Δ[1] ⟶ sectionArrows q a b}
    (hF : F ≫ proj q a b = snd _ _ ≫ SSet.yonedaEquiv.symm (Monadicity.homEdge h)) :
    (ι₁ ≫ F) ≫ proj q a b = SSet.const (objVertex k') := by
  rw [Category.assoc, hF, ι₁_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_vertex_one]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- **Transport in a model**: a family over an edge that starts as the model values of `x` ends
as those of the image of `x`. -/
theorem mk_valueArrows_transport {J : Type u} [SmallCategory J] {f g : nerve J ⟶ E}
    (hl : SSet.leftFibrations (proj q f g)) {V : J ⥤ SSet.{u}}
    (μ : relativeNerve V ⟶ sectionArrows q f g)
    (hμ : μ ≫ proj q f g = Export.relativeNerve.proj V) {k k' : J} (h : k ⟶ k')
    (F : L ⊗ Δ[1] ⟶ sectionArrows q f g)
    (hF : F ≫ proj q f g = snd _ _ ≫ SSet.yonedaEquiv.symm (Monadicity.homEdge h))
    (x : L ⟶ V.obj k)
    (h₀ : HigherCat.HomotopyClass.mk (atPoint (w := objPoint k) (ι₀ ≫ F)
        ((ι₀_proj_homEdge hF).trans (SSet.comp_const _ _).symm) rfl rfl) =
      HigherCat.HomotopyClass.mk (x ≫ valueArrows μ hμ k)) :
    HigherCat.HomotopyClass.mk (atPoint (w := objPoint k') (ι₁ ≫ F)
        ((ι₁_proj_homEdge hF).trans (SSet.comp_const _ _).symm) rfl rfl) =
      HigherCat.HomotopyClass.mk (x ≫ V.map h ≫ valueArrows μ hμ k') := by
  let F' : L ⊗ Δ[1] ⟶ sectionArrows q f g := x ▷ Δ[1] ≫ pushHom V h ≫ μ
  have hF' : F' ≫ proj q f g = snd _ _ ≫ SSet.yonedaEquiv.symm (Monadicity.homEdge h) := by
    rw [Category.assoc, Category.assoc, hμ, Monadicity.pushHom_proj, whiskerRight_snd_assoc]
  have hg₀ : ι₀ ≫ snd L Δ[1] ≫ SSet.yonedaEquiv.symm (Monadicity.homEdge h) =
      SSet.const (objVertex k) := by
    rw [← hF, ← Category.assoc, ι₀_proj_homEdge hF]
  have hg₁ : ι₁ ≫ snd L Δ[1] ≫ SSet.yonedaEquiv.symm (Monadicity.homEdge h) =
      SSet.const (objVertex k') := by
    rw [← hF, ← Category.assoc, ι₁_proj_homEdge hF]
  have e₀ : atPoint (w := objPoint k) (ι₀ ≫ F')
      ((ι₀_proj_homEdge hF').trans (SSet.comp_const _ _).symm) rfl rfl = x ≫ valueArrows μ hμ k := by
    refine Eq.trans ?_ (comp_atPoint _ _ _ x).symm
    exact hom_ext_point (by
      rw [cylinder_atPoint, cylinder_atPoint, ι₀_comp_assoc, reassoc_of% Monadicity.ι₀_pushHom])
  have e₁ : atPoint (w := objPoint k') (ι₁ ≫ F')
      ((ι₁_proj_homEdge hF').trans (SSet.comp_const _ _).symm) rfl rfl =
      x ≫ V.map h ≫ valueArrows μ hμ k' := by
    refine Eq.trans ?_ ((comp_atPoint _ _ _ (x ≫ V.map h)).symm.trans (Category.assoc _ _ _))
    exact hom_ext_point (by
      rw [cylinder_atPoint, cylinder_atPoint, ι₁_comp_assoc, reassoc_of% Monadicity.ι₁_pushHom,
        Category.assoc])
  rw [← e₁]
  exact mk_atPoint_of_fibreClass rfl rfl (fibreClass_eq_of_edge hl F F' hF hF' hg₀ hg₁
    (fibreClass_of_mk_atPoint _ _ rfl rfl (h₀.trans (congrArg _ e₀.symm))))

/-- Families composed with sections on both sides have, at each vertex, the composite classes. -/
theorem exists_sections_composite [Quasicategory S] [InnerFibration q] {A₀ A B M : Z ⟶ E}
    (hA : A₀ ≫ q = A ≫ q) (hAB : A ≫ q = B ≫ q) (hBM : B ≫ q = M ≫ q)
    (σ : Z ⟶ sectionArrows q A₀ A) (hσ : σ ≫ proj q A₀ A = 𝟙 Z)
    (τ : Z ⟶ sectionArrows q B M) (hτ : τ ≫ proj q B M = 𝟙 Z)
    (Φ : L ⟶ sectionArrows q A B) :
    ∃ (r : L ⟶ sectionArrows q A₀ M) (hr : r ≫ proj q A₀ M = Φ ≫ proj q A B),
      ∀ {L' : SSet.{u}} (v : L' ⟶ L) {w : Δ[0] ⟶ Z}
        (hw : (v ≫ Φ) ≫ proj q A B = toPt L' ≫ w) {P₀ P P' P₁ : Δ[0] ⟶ E} (h₀ : w ≫ A₀ = P₀)
        (h : w ≫ A = P) (h' : w ≫ B = P') (h₁ : w ≫ M = P₁),
        HigherCat.HomotopyClass.mk (atPoint (v ≫ r)
            (by rw [Category.assoc, hr, ← Category.assoc, hw]) h₀ h₁) =
          compClass (by rw [← h₀, ← h', Category.assoc, Category.assoc, hA, hAB])
            (compClass (by rw [← h₀, ← h, Category.assoc, Category.assoc, hA])
              (constClass L' (sectionAt σ hσ w h₀ h))
              (HigherCat.HomotopyClass.mk (atPoint (v ≫ Φ) hw h h')))
            (constClass L' (sectionAt τ hτ w h' h₁)) := by
  obtain ⟨r₁, hr₁⟩ := exists_isComposite hA (Φ ≫ proj q A B ≫ σ) Φ
    (by rw [Category.assoc, Category.assoc, hσ, Category.comp_id])
  have hp₁ : r₁ ≫ proj q A₀ B = Φ ≫ proj q A B := by
    rw [hr₁.proj_comp, Category.assoc, Category.assoc, hσ, Category.comp_id]
  obtain ⟨r, hr⟩ := exists_isComposite (hA.trans hAB) r₁ (Φ ≫ proj q A B ≫ τ)
    (by rw [Category.assoc, Category.assoc, hτ, Category.comp_id, hp₁])
  refine ⟨r, hr.proj_comp.trans hp₁, fun {L'} v {w} hw {P₀ P P' P₁} h₀ h h' h₁ => ?_⟩
  have hσw : (v ≫ Φ ≫ proj q A B ≫ σ) ≫ proj q A₀ A = toPt L' ≫ w := by
    simp only [Category.assoc, hσ, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans hw
  have hr₁w : (v ≫ r₁) ≫ proj q A₀ B = toPt L' ≫ w := by
    rw [Category.assoc, hp₁, ← Category.assoc, hw]
  have e₁ : atPoint (v ≫ Φ ≫ proj q A B ≫ σ) hσw h₀ h = toPt L' ≫ sectionAt σ hσ w h₀ h := by
    refine Eq.trans (hom_ext_point ?_) (comp_atPoint _ _ _ _).symm
    rw [cylinder_atPoint, cylinder_atPoint, ← Category.assoc v, ← Category.assoc (v ≫ Φ), hw,
      Category.assoc]
  have hτw : (v ≫ Φ ≫ proj q A B ≫ τ) ≫ proj q B M = toPt L' ≫ w := by
    simp only [Category.assoc, hτ, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans hw
  have e₂ : atPoint (v ≫ Φ ≫ proj q A B ≫ τ) hτw h' h₁ = toPt L' ≫ sectionAt τ hτ w h' h₁ := by
    refine Eq.trans (hom_ext_point ?_) (comp_atPoint _ _ _ _).symm
    rw [cylinder_atPoint, cylinder_atPoint, ← Category.assoc v, ← Category.assoc (v ≫ Φ), hw,
      Category.assoc]
  have hP₀ : P₀ ≫ q = P ≫ q := by rw [← h₀, ← h, Category.assoc, Category.assoc, hA]
  have hP : P ≫ q = P' ≫ q := by rw [← h, ← h', Category.assoc, Category.assoc, hAB]
  have hP' : P' ≫ q = P₁ ≫ q := by rw [← h', ← h₁, Category.assoc, Category.assoc, hBM]
  have c₁ := compClass_mk hP₀ hP ((hr₁.comp v).atPoint hσw h₀ h h')
  have c₂ := compClass_mk (hP₀.trans hP) hP' ((hr.comp v).atPoint hr₁w h₀ h' h₁)
  rw [e₁] at c₁
  rw [e₂] at c₂
  rw [constClass, constClass, c₁, c₂]

end sectionArrows

open sectionArrows (restrictPairs objPoint valueArrows)

/-- Composition with a map out of pairs, read at one point of the pairs. -/
theorem exists_pairsPush_point {K Z M W : SSet.{u}} {z : Z ⟶ K} {m : M ⟶ K} {p : W ⟶ Z}
    (c₀ : pullback m z ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m z) {P : Over K}
    (s : (Δ[0] : SSet.{u}) ⟶ pullback P.hom z) {w : Δ[0] ⟶ Z}
    (hs : s ≫ pullback.snd P.hom z = w) :
    ∃ π : mapOver P.hom m ⟶ pullback m z,
      π ≫ pullback.snd m z = toPt _ ≫ w ∧
      π ≫ pullback.fst m z =
        lift (toPt _ ≫ s ≫ pullback.fst P.hom z) (𝟙 _) ≫ mapOver.ev P.hom m ∧
      pairsPush c₀ hc₀ P ≫ mapOver.precomp s hs p ≫ lift (toPt _) (𝟙 _) ≫ mapOver.ev w p =
        π ≫ c₀ := by
  have hl : ∀ {T T' A : SSet.{u}} (φ : T ⟶ T') (χ : T ⟶ A),
      φ ≫ lift (toPt T') (𝟙 T') = lift (toPt T) (𝟙 T) ≫ Δ[0] ◁ φ := fun φ _ =>
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  refine ⟨lift (toPt _ ≫ s) (𝟙 _) ≫ cylinderPair P.hom z _ ≫
    pairsMap (mapOver.ev P.hom m) (mapOver.ev_comp _ _) z, ?_, ?_, ?_⟩
  · simp only [pairsMap, cylinderPair, Category.assoc, pullback.lift_snd, lift_fst_assoc, hs]
  · simp only [pairsMap, cylinderPair, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [← Category.assoc]
    refine congrArg (· ≫ mapOver.ev P.hom m) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  · simp only [Category.assoc]
    rw [← whiskerLeft_pairsPush_ev c₀ hc₀ P, reassoc_of% hl (mapOver.precomp s hs p) (𝟙 _),
      mapOver.whiskerLeft_precomp_ev, lift_whiskerRight_assoc]
    simp only [← Category.assoc]
    refine congrArg (· ≫ mapOver.ev _ p) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [← Category.assoc]) (by simp)

/-- Restrictions to a point, read by evaluation. -/
theorem mapOver.precomp_precomp_point {T T' B W : SSet.{u}} {i : T ⟶ T'} {π : T' ⟶ B} {π' : T ⟶ B}
    (hi : i ≫ π = π') {p : W ⟶ B} (s : (Δ[0] : SSet.{u}) ⟶ T) {w : Δ[0] ⟶ B} (hs : s ≫ π' = w) :
    mapOver.precomp i hi p ≫ mapOver.precomp s hs p ≫ lift (toPt _) (𝟙 _) ≫ mapOver.ev w p =
      lift (toPt _ ≫ s ≫ i) (𝟙 _) ≫ mapOver.ev π p := by
  have hl : ∀ {Y Y' A : SSet.{u}} (φ : Y ⟶ Y') (χ : Y' ⟶ A),
      φ ≫ lift χ (𝟙 Y') = lift (φ ≫ χ) (𝟙 Y) ≫ A ◁ φ := fun φ χ =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [reassoc_of% hl (mapOver.precomp s hs p) (toPt _), mapOver.whiskerLeft_precomp_ev,
    lift_whiskerRight_assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (mapOver.precomp s hs p ≫ toPt _) (toPt _),
    reassoc_of% hl (mapOver.precomp i hi p) (toPt _ ≫ s), mapOver.whiskerLeft_precomp_ev,
    lift_whiskerRight_assoc, ← Category.assoc (mapOver.precomp i hi p) (toPt _),
    SSet.stdSimplex.isTerminalObj₀.hom_ext (mapOver.precomp i hi p ≫ toPt _) (toPt _)]
  simp only [Category.assoc]

section Tower

variable {J : Type u} [SmallCategory J]

/-- The object of a tower at a number. -/
abbrev TowerSections.towerObj (I : AsSmall.{u, 0, 0} ℕᵒᵖ ⥤ J) (n : ℕ) : J :=
  I.obj (AsSmall.up.obj (op n))

/-- The point of the tower lies over its object. -/
theorem TowerSections.point_comp_nerveMap (I : AsSmall.{u, 0, 0} ℕᵒᵖ ⥤ J) (n : ℕ) :
    TowerSections.point n ≫ nerveMap I = objPoint (TowerSections.towerObj I n) :=
  SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)

/-- Restricted to the tower, sections are their values at its objects. -/
theorem TowerSections.point_comp_restrict {E : SSet.{u}} (I : AsSmall.{u, 0, 0} ℕᵒᵖ ⥤ J)
    (s : nerve J ⟶ E) (n : ℕ) :
    TowerSections.point n ≫ nerveMap I ≫ s = objPoint (TowerSections.towerObj I n) ≫ s :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) (TowerSections.point_comp_nerveMap I n))

end Tower

variable {C U J : Type max u v} [Category.{v} C] [Category.{v} U] [SmallCategory J] {j : U ⥤ C}
variable {E S : SSet.{max u v}} {q : E ⟶ S}

/-- The ends of the tower of arrows are those of the tower of structured arrows. -/
theorem TowerSections.objPoint_comp_ends {y : C}
    {t : TowerSections.index.{max u v} ⟶ nerve (StructuredArrow y j)}
    {I : AsSmall.{max u v, 0, 0} ℕᵒᵖ ⥤ J}
    {Γ : nerve J ⟶ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).left}
    {g : nerve J ⟶ nerve C}
    (hg : Γ ≫ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).hom = g)
    (hI : nerveMap I ≫ Γ = t ≫ structuredArrowToPairs y j ≫ pullback.fst _ _)
    {X : SSet.{max u v}} (a : nerve C ⟶ X) (n : ℕ) :
    objPoint (TowerSections.towerObj I n) ≫ g ≫ a =
      (TowerSections.point n ≫ t ≫ nerveMap (StructuredArrow.proj y j)) ≫ nerveMap j ≫ a := by
  rw [← TowerSections.point_comp_nerveMap, ← hg]
  simp only [Category.assoc]
  rw [reassoc_of% hI, pullback.condition_assoc, reassoc_of% structuredArrowToPairs_snd y j]

variable [InnerFibration q] [Quasicategory S]

/-- **The criterion over a tower with models.**  If relative nerves of `V` and `V₁` model the
arrows from `f` and from `s₁` to `sM`, precomposition with `ζ` at `k₀`, postcomposition with `η`
and precomposition with `eO` are invertible, and `c` carries the models of `V` to those of `V₁` as
precomposition with `α`, the hypothesis at `y` holds once maps `θ` identify the values of `V₁`
over each positive stage with finite products and those of `V` at `k₀` with the countable product. -/
theorem isWeakEquivalence_pairsPush_structuredArrow_models
    {a b : nerve C ⟶ E} {o : nerve U ⟶ E} (hab : a ≫ q = b ≫ q)
    (hoa : o ≫ q = nerveMap j ≫ a ≫ q)
    (hp : SSet.leftFibrations (proj q o (nerveMap j ≫ b)))
    (ε : nerve U ⟶ sectionArrows q o (nerveMap j ≫ a)) (hε : ε ≫ proj q _ _ = 𝟙 _)
    (c₀ : pullback (proj q a b) (nerveMap j) ⟶ sectionArrows q o (nerveMap j ≫ b))
    (hc₀ : c₀ ≫ proj q _ _ = pullback.snd (proj q a b) (nerveMap j))
    (hc₀ε : IsComposite (pullback.snd _ _ ≫ ε) (restrictPairs a b (nerveMap j)) c₀) (y : C)
    (t : TowerSections.index.{max u v} ⟶ nerve (StructuredArrow y j))
    (ht : HigherCat.IsWeakEquivalence (mapOver.precomp t
      (p := t ≫ nerveMap (StructuredArrow.proj y j)) rfl (proj q o (nerveMap j ≫ b))))
    (I : AsSmall.{max u v, 0, 0} ℕᵒᵖ ⥤ J) (k₀ : J)
    (e : ∀ n, k₀ ⟶ TowerSections.towerObj I n)
    (Γ : nerve J ⟶ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).left)
    (g : nerve J ⟶ nerve C)
    (hg : Γ ≫ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).hom = g)
    (hI : nerveMap I ≫ Γ = t ≫ structuredArrowToPairs y j ≫ pullback.fst _ _)
    (hΓ : HigherCat.IsWeakEquivalence (mapOver.precomp (objPoint k₀ ≫ Γ)
      (π := (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).hom) rfl (proj q a b)))
    {f s₁ sM : nerve J ⟶ E} (hfa : f ≫ q = g ≫ a ≫ q) (hfM : f ≫ q = sM ≫ q)
    (hs₁ : s₁ ≫ q = f ≫ q)
    (hfe : ∀ x : (nerve J) _⦋1⦌, IsCoCartesianEdge q (f.app _ x))
    (hs₁e : ∀ x : (nerve J) _⦋1⦌, IsCoCartesianEdge q (s₁.app _ x))
    (ζ : nerve J ⟶ sectionArrows q f (g ≫ a)) (hζ : ζ ≫ proj q _ _ = 𝟙 _)
    (hζ₀ : IsInvertibleTransformation (cylinder (objPoint k₀ ≫ ζ)))
    (η : nerve J ⟶ sectionArrows q (g ≫ b) sM) (hη : η ≫ proj q _ _ = 𝟙 _)
    (hη' : IsInvertibleTransformation (cylinder η))
    (eO : TowerSections.index ⟶
      sectionArrows q (nerveMap I ≫ s₁) (t ≫ nerveMap (StructuredArrow.proj y j) ≫ o))
    (heO : eO ≫ proj q _ _ = 𝟙 _) (heO' : IsInvertibleTransformation (cylinder eO))
    {V V₁ : J ⥤ SSet.{max u v}} [∀ k, KanComplex (V.obj k)] [∀ k, KanComplex (V₁.obj k)]
    (μ : relativeNerve V ⟶ sectionArrows q f sM)
    (hμ : μ ≫ proj q _ _ = Export.relativeNerve.proj V)
    (hμ₀ : HigherCat.IsWeakEquivalence (valueArrows μ hμ k₀))
    (μ₁ : relativeNerve V₁ ⟶ sectionArrows q s₁ sM)
    (hμ₁ : μ₁ ≫ proj q _ _ = Export.relativeNerve.proj V₁)
    (hμ₁n : ∀ n, HigherCat.IsWeakEquivalence (valueArrows μ₁ hμ₁ (TowerSections.towerObj I n)))
    (α : ∀ n, Δ[0] ⟶ sectionArrows q (objPoint (TowerSections.towerObj I n) ≫ s₁)
      (objPoint (TowerSections.towerObj I n) ≫ f))
    (c : ∀ n, V.obj (TowerSections.towerObj I n) ⟶ V₁.obj (TowerSections.towerObj I n))
    (hcμ : ∀ n, compClass (by simp only [Category.assoc, hs₁]) (constClass _ (α n))
        (HigherCat.HomotopyClass.mk (valueArrows μ hμ (TowerSections.towerObj I n))) =
      HigherCat.HomotopyClass.mk (c n ≫ valueArrows μ₁ hμ₁ (TowerSections.towerObj I n)))
    (hαζ : ∀ n, @Eq (HigherCat.HomotopyClass Δ[0] (sectionArrows q
      (objPoint (TowerSections.towerObj I n) ≫ s₁)
      ((TowerSections.point n ≫ t ≫ nerveMap (StructuredArrow.proj y j)) ≫ nerveMap j ≫ a)))
      (compClass (by simp only [Category.assoc, hs₁]) (HigherCat.HomotopyClass.mk (α n))
        (HigherCat.HomotopyClass.mk (sectionAt ζ hζ (objPoint (TowerSections.towerObj I n)) rfl
          (TowerSections.objPoint_comp_ends hg hI a n))))
      (compClass (by
          rw [Category.assoc, Category.assoc, hs₁, hfa, hoa,
            TowerSections.objPoint_comp_ends hg hI (a ≫ q) n])
        (HigherCat.HomotopyClass.mk (sectionAt eO heO (TowerSections.point n)
          (TowerSections.point_comp_restrict I s₁ n)
          (show _ = (TowerSections.point n ≫ t ≫ nerveMap (StructuredArrow.proj y j)) ≫ o by
            simp only [Category.assoc])))
        (HigherCat.HomotopyClass.mk (sectionAt ε hε
          (TowerSections.point n ≫ t ≫ nerveMap (StructuredArrow.proj y j)) rfl rfl))))
    {A : ℕ → SSet.{max u v}} [∀ i, KanComplex (A i)]
    (θ : ∀ i : ℕ, V₁.obj (TowerSections.towerObj I (i + 1)) ⟶ A i)
    (hc : ∀ m : ℕ, HigherCat.IsWeakEquivalence (Pi.lift fun i : Fin (m + 1) ↦
      V₁.map (I.map (AsSmall.up.map (homOfLE i.2 : i.1 + 1 ⟶ m + 1).op)) ≫ θ i))
    (hcomp : HigherCat.IsWeakEquivalence
      (Pi.lift fun i : ℕ ↦ V.map (e (i + 1)) ≫ c (i + 1) ≫ θ i)) :
    HigherCat.IsWeakEquivalence
      (pairsPush c₀ hc₀ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)) ≫
        mapOver.precomp (structuredArrowToPairs y j) (structuredArrowToPairs_snd y j)
          (proj q o (nerveMap j ≫ b))) := by
  -- equations of the sections over the base
  have hs₁M : s₁ ≫ q = sM ≫ q := hs₁.trans hfM
  have hbM : (g ≫ b) ≫ q = sM ≫ q := by rw [Category.assoc, ← hab, ← hfa, hfM]
  have hbM' : g ≫ b ≫ q = sM ≫ q := (Category.assoc _ _ _).symm.trans hbM
  let Z := nerveMap (StructuredArrow.proj y j)
  let W : ℕ → (Δ[0] ⟶ nerve U) := fun n => TowerSections.point n ≫ t ≫ Z
  let N : ℕ → J := TowerSections.towerObj I
  let P := outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)
  let X : SSet.{max u v} := mapOver P.hom (proj q a b)
  have hW : ∀ {T : SSet.{max u v}} (s : nerve C ⟶ T) (n : ℕ),
      objPoint (N n) ≫ g ≫ s = W n ≫ nerveMap j ≫ s := fun s n =>
    TowerSections.objPoint_comp_ends hg hI s n
  have hOa : ∀ n, (W n ≫ o) ≫ q = (W n ≫ nerveMap j ≫ a) ≫ q := fun n => by
    simp only [Category.assoc, hoa]
  have hAB : ∀ n, (W n ≫ nerveMap j ≫ a) ≫ q = (W n ≫ nerveMap j ≫ b) ≫ q := fun n => by
    simp only [Category.assoc, hab]
  have hOB : ∀ n, (W n ≫ o) ≫ q = (W n ≫ nerveMap j ≫ b) ≫ q := fun n => (hOa n).trans (hAB n)
  have hBM : ∀ n, (W n ≫ nerveMap j ≫ b) ≫ q = (objPoint (N n) ≫ sM) ≫ q := fun n => by
    rw [← hW b n]
    simp only [Category.assoc, hbM']
  have hFA : ∀ n, (objPoint (N n) ≫ f) ≫ q = (W n ≫ nerveMap j ≫ a) ≫ q := fun n => by
    rw [← hW a n]
    simp only [Category.assoc, hfa]
  have hSF : ∀ n, (objPoint (N n) ≫ s₁) ≫ q = (objPoint (N n) ≫ f) ≫ q := fun n => by
    simp only [Category.assoc, hs₁]
  have hSO : ∀ n, (objPoint (N n) ≫ s₁) ≫ q = (W n ≫ o) ≫ q := fun n =>
    ((hSF n).trans (hFA n)).trans (hOa n).symm
  have hSM : ∀ n, (objPoint (N n) ≫ s₁) ≫ q = (objPoint (N n) ≫ sM) ≫ q := fun n => by
    simp only [Category.assoc, hs₁M]
  have := fun n => sectionArrows.kanComplex_point (hSM n)
  -- the arrows of `η` and `eO` at the tower and the homotopy inverses of the models
  let ηn := fun n => sectionAt η hη (objPoint (N n)) (hW b n) rfl
  let eOn := fun n => sectionAt eO heO (TowerSections.point n)
    (TowerSections.point_comp_restrict I s₁ n)
    (show _ = W n ≫ o by simp only [W, Z, Category.assoc])
  let εn := fun n => sectionAt ε hε (W n) (A := W n ≫ o) (B := W n ≫ nerveMap j ≫ a) rfl rfl
  choose ν hν hν' using fun n => (hμ₁n n).exists_homotopyInverse
  have hpost : ∀ n, HigherCat.IsWeakEquivalence (sectionArrows.postMap (hOB n) (ηn n)) := fun n => by
    refine sectionArrows.isWeakEquivalence_postMap (hOB n) (hBM n) _ ?_
    rw [sectionArrows.cylinder_sectionAt]
    exact hη'.restrict _
  have hpre : ∀ n, HigherCat.IsWeakEquivalence
      (sectionArrows.preMap (hSO n) (eOn n) (objPoint (N n) ≫ sM)) := fun n => by
    refine sectionArrows.isWeakEquivalence_preMap (hSO n) ((hOB n).trans (hBM n)) _ ?_
    rw [sectionArrows.cylinder_sectionAt]
    exact heO'.restrict _
  let θ' : ∀ i : ℕ,
      mapOver (W (i + 1)) (proj q o (nerveMap j ≫ b)) ⟶ A i := fun i =>
    sectionArrows.pointArrows (W (i + 1)) o (nerveMap j ≫ b) rfl rfl ≫
      sectionArrows.postMap (hOB (i + 1)) (ηn (i + 1)) ≫
        sectionArrows.preMap (hSO (i + 1)) (eOn (i + 1)) (objPoint (N (i + 1)) ≫ sM) ≫
          ν (i + 1) ≫ θ i
  refine isWeakEquivalence_pairsPush_structuredArrow_family hp c₀ hc₀ y t ht θ' ?_ ?_
  · intro m₀
    have hcm := hc m₀
    revert hcm
    generalize m₀ + 1 = m
    intro hcm
    let st : SSet.{max u v} := (TowerSections.stage.{max u v} m : SSet.{max u v})
    let ι : st ⟶ TowerSections.index := (TowerSections.stage m).ι
    let Y : SSet.{max u v} := TowerSections.stageSections (t ≫ Z) (proj q o (nerveMap j ≫ b)) m
    let evS : st ⊗ Y ⟶ sectionArrows q o (nerveMap j ≫ b) :=
      mapOver.ev (ι ≫ t ≫ Z) (proj q o (nerveMap j ≫ b))
    have hIW : ∀ {T : SSet.{max u v}} (s : nerve C ⟶ T),
        nerveMap I ≫ g ≫ s = t ≫ Z ≫ nerveMap j ≫ s := fun s => by
      rw [← hg, Category.assoc, reassoc_of% hI, pullback.condition_assoc,
        reassoc_of% structuredArrowToPairs_snd y j]
    let Ψ : st ⊗ Y ⟶ sectionArrows q (t ≫ Z ≫ o) (t ≫ Z ≫ nerveMap j ≫ b) :=
      sectionArrows.reindex evS (fst _ _ ≫ ι)
        (by rw [← Category.assoc evS, mapOver.ev_comp]; simp only [Category.assoc]; rfl)
        (by rw [← Category.assoc evS, mapOver.ev_comp]; simp only [Category.assoc]; rfl)
    let τ : TowerSections.index ⟶
        sectionArrows q (t ≫ Z ≫ nerveMap j ≫ b) (nerveMap I ≫ sM) :=
      sectionArrows.reindex (nerveMap I ≫ η) (𝟙 _)
        (by rw [Category.id_comp, Category.assoc, reassoc_of% hη, ← hIW b])
        (by rw [Category.id_comp, Category.assoc, reassoc_of% hη])
    obtain ⟨r, hr, hrc⟩ := sectionArrows.exists_sections_composite
      (A₀ := nerveMap I ≫ s₁) (A := t ≫ Z ≫ o) (B := t ≫ Z ≫ nerveMap j ≫ b)
      (M := nerveMap I ≫ sM) (by simp only [Category.assoc, hs₁, hfa, hIW (a ≫ q), hoa])
      (by simp only [Category.assoc, hoa, hab]) (by simp only [Category.assoc, ← hbM', hIW (b ≫ q)])
      eO heO τ (sectionArrows.reindex_proj _ _ _ _) Ψ
    have hΨ : Ψ ≫ proj q _ _ = fst _ _ ≫ ι := sectionArrows.reindex_proj _ _ _ _
    let R : st ⊗ Y ⟶ sectionArrows q s₁ sM :=
      sectionArrows.reindex r (fst _ _ ≫ ι ≫ nerveMap I)
        (by rw [reassoc_of% hr, reassoc_of% hΨ, Category.assoc, Category.assoc])
        (by rw [reassoc_of% hr, reassoc_of% hΨ, Category.assoc, Category.assoc])
    let insS : (Δ[0] ⟶ st) → (Y ⟶ st ⊗ Y) := fun v => lift (toPt Y ≫ v) (𝟙 Y)
    have hvΨ : ∀ {k : ℕ} {v : Δ[0] ⟶ st}, v ≫ ι = TowerSections.point k →
        (insS v ≫ Ψ) ≫ proj q _ _ = toPt Y ≫ TowerSections.point k := fun hv => by
      rw [Category.assoc, hΨ, lift_fst_assoc, Category.assoc, hv]
    have hvR : ∀ {k : ℕ} {v : Δ[0] ⟶ st}, v ≫ ι = TowerSections.point k →
        (insS v ≫ R) ≫ proj q _ _ = toPt Y ≫ objPoint (N k) := fun {k v} hv => by
      rw [Category.assoc, sectionArrows.reindex_proj, lift_fst_assoc, Category.assoc,
        ← Category.assoc v ι, hv, TowerSections.point_comp_nerveMap]
    have hWk : ∀ {T : SSet.{max u v}} (s : nerve U ⟶ T) (k : ℕ),
        TowerSections.point k ≫ t ≫ Z ≫ s = W k ≫ s := fun s k => by
      simp only [W, Category.assoc]
    let yv : ∀ (k : ℕ) (v : Δ[0] ⟶ st), v ≫ ι = TowerSections.point k →
        (Y ⟶ sectionArrows q (W k ≫ o) (W k ≫ nerveMap j ≫ b)) := fun k v hv =>
      sectionArrows.atPoint (insS v ≫ Ψ) (hvΨ hv) (hWk o k) (hWk (nerveMap j ≫ b) k)
    have hval : ∀ (k : ℕ) (v : Δ[0] ⟶ st) (hv : v ≫ ι = TowerSections.point k),
        HigherCat.HomotopyClass.mk
            (sectionArrows.atPoint (w := objPoint (N k)) (insS v ≫ R) (hvR hv) rfl rfl) =
          HigherCat.HomotopyClass.mk (yv k v hv ≫ sectionArrows.postMap (hOB k) (ηn k) ≫
            sectionArrows.preMap (hSO k) (eOn k) (objPoint (N k) ≫ sM)) := fun k v hv => by
      refine Eq.trans (congrArg HigherCat.HomotopyClass.mk (sectionArrows.hom_ext_point ?_))
        ((hrc (insS v) (hvΨ hv) (TowerSections.point_comp_restrict I s₁ k) (hWk o k)
          (hWk (nerveMap j ≫ b) k) (TowerSections.point_comp_restrict I sM k)).trans ?_)
      · rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint,
          sectionArrows.cylinder_comp, sectionArrows.cylinder_reindex,
          ← sectionArrows.cylinder_comp]
      rw [sectionArrows.compClass_assoc (hSO k) (hOB k) (hBM k),
        sectionArrows.compClass_constClass_right (hOB k) (hBM k),
        sectionArrows.compClass_constClass_left (hSO k) ((hOB k).trans (hBM k)), Category.assoc]
      have e₁ : ∀ h₁ h₂, sectionAt τ (sectionArrows.reindex_proj _ _ _ _) (TowerSections.point k)
          (A := W k ≫ nerveMap j ≫ b) (B := objPoint (N k) ≫ sM) h₁ h₂ = ηn k := fun _ _ =>
        sectionArrows.hom_ext_point (by
          rw [sectionArrows.cylinder_sectionAt, sectionArrows.cylinder_sectionAt,
            sectionArrows.cylinder_reindex, sectionArrows.cylinder_comp,
            ← comp_whiskerRight_assoc, TowerSections.point_comp_nerveMap])
      rw [e₁]
    let vm : Δ[0] ⟶ st := SSet.yonedaEquiv.symm (TowerSections.top m)
    let ym := yv m vm rfl
    have hym : HigherCat.IsWeakEquivalence ym := by
      let w : Δ[0] ⟶ nerve U := vm ≫ ι ≫ t ≫ Z
      have hw : ∀ {T : SSet.{max u v}} (s : nerve U ⟶ T), w ≫ s = W m ≫ s := fun s => by
        simp only [w, W, vm, ι, Category.assoc]
      have := sectionArrows.isIso_pointArrows (q := q) (w := w) (hw o) (hw (nerveMap j ≫ b))
      refine Eq.mp (congrArg HigherCat.IsWeakEquivalence ?_)
        ((TowerSections.isWeakEquivalence_evalTop (h := t ≫ Z) hp m).comp
          (HigherCat.isWeakEquivalence_of_isIso
            (sectionArrows.pointArrows w o (nerveMap j ≫ b) (hw o) (hw (nerveMap j ≫ b)))))
      refine (sectionArrows.comp_atPoint _ _ _ _).trans (sectionArrows.hom_ext_point ?_)
      rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint,
        sectionArrows.cylinder_comp (insS vm) Ψ, sectionArrows.cylinder_reindex,
        ← sectionArrows.cylinder_comp]
      have h : mapOver.precomp vm rfl (proj q o (nerveMap j ≫ b)) ≫ lift (toPt _) (𝟙 _) =
          lift (toPt Y) (𝟙 Y) ≫ Δ[0] ◁ mapOver.precomp vm rfl (proj q o (nerveMap j ≫ b)) :=
        CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp)
      refine congrArg cylinder ((reassoc_of% h) _ |>.trans ?_)
      rw [mapOver.whiskerLeft_precomp_ev, lift_whiskerRight_assoc]
    let x₁ : Y ⟶ V₁.obj (N m) := (ym ≫ sectionArrows.postMap (hOB m) (ηn m) ≫
      sectionArrows.preMap (hSO m) (eOn m) (objPoint (N m) ≫ sM)) ≫ ν m
    have hx₁ : HigherCat.IsWeakEquivalence x₁ :=
      (hym.comp ((hpost m).comp (hpre m))).comp
        (HigherCat.isWeakEquivalence_of_homotopyInverse (ν m) _ (hν' m) (hν m))
    have hl := sectionArrows.leftFibrations_proj_of_source hs₁M hs₁e
    refine TowerSections.isWeakEquivalence_family_lift _
      (fun i : Fin m => x₁ ≫
        V₁.map (I.map (AsSmall.up.map (homOfLE i.2 : i.1 + 1 ⟶ m).op)) ≫ θ i) (fun i => ?_) ?_
    · let n := i.1 + 1
      let ψ : AsSmall.up.obj (op m) ⟶ (AsSmall.up.obj (op n) : AsSmall.{max u v, 0, 0} ℕᵒᵖ) :=
        AsSmall.up.map (homOfLE i.2 : n ⟶ m).op
      let ed : (Δ[1] : SSet.{max u v}) ⟶ st := SSet.yonedaEquiv.symm
        ⟨ComposableArrows.mk₁ ψ, (TowerSections.mem_stage_iff _ m).2 le_rfl⟩
      let vn : Δ[0] ⟶ st := SSet.yonedaEquiv.symm (TowerSections.top n) ≫
        Subcomplex.homOfLE (TowerSections.stage_mono i.2)
      have hed : ed ≫ ι ≫ nerveMap I =
          SSet.yonedaEquiv.symm (Monadicity.homEdge (I.map ψ)) := by
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv ed = _ from Equiv.apply_symm_apply _ _,
          Equiv.apply_symm_apply]
        exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      have hF : (lift (snd Y Δ[1] ≫ ed) (fst _ _) ≫ R) ≫ proj q s₁ sM =
          snd _ _ ≫ SSet.yonedaEquiv.symm (Monadicity.homEdge (I.map ψ)) := by
        rw [Category.assoc, sectionArrows.reindex_proj, lift_fst_assoc, Category.assoc, hed]
      have hL₀ : ι₀ ≫ lift (snd Y Δ[1] ≫ ed) (fst _ _) = insS vm :=
        CartesianMonoidalCategory.hom_ext _ _ (by
          rw [Category.assoc, lift_fst, lift_fst, ι₀_snd_assoc, SSet.const_comp]
          refine (congrArg SSet.const (yonedaEquiv_symm_app_vertex_zero _)).trans ?_
          refine Eq.trans ?_ (congrArg (toPt Y ≫ ·) (SSet.yonedaEquiv_symm_zero _)).symm
          rw [SSet.comp_const]
          exact congrArg SSet.const (Subtype.ext (ComposableArrows.ext₀ rfl))) (by simp [insS])
      have hL₁ : ι₁ ≫ lift (snd Y Δ[1] ≫ ed) (fst _ _) = insS vn :=
        CartesianMonoidalCategory.hom_ext _ _ (by
          rw [Category.assoc, lift_fst, lift_fst, ι₁_snd_assoc, SSet.const_comp]
          refine (congrArg SSet.const (yonedaEquiv_symm_app_vertex_one _)).trans ?_
          simp only [vn, SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.comp_const]
          exact congrArg SSet.const (Subtype.ext (ComposableArrows.ext₀ rfl))) (by simp [insS])
      have hvn : vn ≫ ι = TowerSections.point n := Category.assoc _ _ _
      have htr := sectionArrows.mk_valueArrows_transport hl μ₁ hμ₁ (I.map ψ)
        (lift (snd Y Δ[1] ≫ ed) (fst _ _) ≫ R) hF x₁ (by
          refine Eq.trans (congrArg HigherCat.HomotopyClass.mk (sectionArrows.hom_ext_point ?_))
            ((hval m vm rfl).trans ?_)
          · rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint, ← hL₀,
              Category.assoc]
          have h := HigherCat.HomotopyClass.mk_comp_congr_right
            (ym ≫ sectionArrows.postMap (hOB m) (ηn m) ≫
              sectionArrows.preMap (hSO m) (eOn m) (objPoint (N m) ≫ sM)) (hν' m)
          rw [Category.comp_id] at h
          simp only [x₁, Category.assoc] at h ⊢
          exact h.symm)
      have hn : HigherCat.HomotopyClass.mk (yv n vn hvn ≫ sectionArrows.postMap (hOB n) (ηn n) ≫
          sectionArrows.preMap (hSO n) (eOn n) (objPoint (N n) ≫ sM)) =
          HigherCat.HomotopyClass.mk (x₁ ≫ V₁.map (I.map ψ) ≫ valueArrows μ₁ hμ₁ (N n)) := by
        refine (hval n vn hvn).symm.trans (Eq.trans ?_ htr)
        refine congrArg HigherCat.HomotopyClass.mk (sectionArrows.hom_ext_point ?_)
        rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint, ← hL₁, Category.assoc]
      have hy : TowerSections.restrict (t ≫ Z) (proj q o (nerveMap j ≫ b)) (m := n) (n := m) i.2 ≫
          mapOver.precomp (SSet.yonedaEquiv.symm (TowerSections.top n)) (p := W n)
            (Category.assoc _ _ _).symm (proj q o (nerveMap j ≫ b)) ≫
          sectionArrows.pointArrows (W n) o (nerveMap j ≫ b) rfl rfl = yv n vn hvn := by
        refine ((Category.assoc _ _ _).symm.trans (sectionArrows.comp_atPoint _ _ _ _)).trans
          (sectionArrows.hom_ext_point ?_)
        rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint,
          sectionArrows.cylinder_comp (insS vn) Ψ, sectionArrows.cylinder_reindex,
          ← sectionArrows.cylinder_comp, Category.assoc]
        exact congrArg cylinder (mapOver.precomp_precomp_point _ _ _)
      have h := HigherCat.HomotopyClass.mk_comp_congr_left hn (ν n ≫ θ i)
      have h' := HigherCat.HomotopyClass.mk_comp_congr_left
        (HigherCat.HomotopyClass.mk_comp_congr_right (x₁ ≫ V₁.map (I.map ψ)) (hν n)) (θ i)
      rw [← hy] at h
      simp only [Category.assoc, Category.comp_id] at h h'
      simp only [θ', n] at h h' ⊢
      exact h.trans h'
    · refine Eq.mp (congrArg HigherCat.IsWeakEquivalence (Pi.hom_ext _ _ fun i => ?_))
        (hx₁.comp hcm)
      simp only [Category.assoc, Pi.lift_π]
  -- the family of the values of the sections over `J`
  let evJ : nerve J ⊗ X ⟶ sectionArrows q a b := Γ ▷ X ≫ mapOver.ev P.hom (proj q a b)
  have hevJ : evJ ≫ proj q a b = fst _ _ ≫ g := by
    rw [Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, hg]
  let Φ : nerve J ⊗ X ⟶ sectionArrows q (g ≫ a) (g ≫ b) :=
    sectionArrows.reindex evJ (fst _ _) (by rw [reassoc_of% hevJ]) (by rw [reassoc_of% hevJ])
  have hΦ : Φ ≫ proj q _ _ = fst _ _ := sectionArrows.reindex_proj _ _ _ _
  obtain ⟨r, hr, hrc⟩ := sectionArrows.exists_sections_composite
    (A₀ := f) (A := g ≫ a) (B := g ≫ b) (M := sM) (by rw [hfa, Category.assoc])
    (by simp only [Category.assoc, hab]) hbM ζ hζ η hη Φ
  let ins : J → (X ⟶ nerve J ⊗ X) := fun k => lift (toPt X ≫ objPoint k) (𝟙 X)
  have hins : ∀ k, (ins k ≫ Φ) ≫ proj q _ _ = toPt X ≫ objPoint k := fun k => by
    rw [Category.assoc, hΦ, lift_fst]
  have hcyl : ∀ k, cylinder (ins k ≫ Φ) = cylinder (ins k ≫ evJ) := fun k => by
    rw [sectionArrows.cylinder_comp, sectionArrows.cylinder_reindex, ← sectionArrows.cylinder_comp]
  -- the initial value
  have hA₀ : (objPoint k₀ ≫ f) ≫ q = (objPoint k₀ ≫ g ≫ a) ≫ q := by
    simp only [Category.assoc, hfa]
  have hB₀ : (objPoint k₀ ≫ g ≫ a) ≫ q = (objPoint k₀ ≫ g ≫ b) ≫ q := by
    simp only [Category.assoc, hab]
  have hM₀ : (objPoint k₀ ≫ g ≫ b) ≫ q = (objPoint k₀ ≫ sM) ≫ q := by
    simp only [Category.assoc, hbM']
  have := sectionArrows.kanComplex_point ((hA₀.trans hB₀).trans hM₀)
  let ev₀ : X ⟶ sectionArrows q (objPoint k₀ ≫ g ≫ a) (objPoint k₀ ≫ g ≫ b) :=
    sectionArrows.atPoint (ins k₀ ≫ Φ) (hins k₀) rfl rfl
  have hev₀ : HigherCat.IsWeakEquivalence ev₀ := by
    let w : Δ[0] ⟶ nerve C := (objPoint k₀ ≫ Γ) ≫ P.hom
    have hw : ∀ {T : SSet.{max u v}} (s : nerve C ⟶ T), w ≫ s = objPoint k₀ ≫ g ≫ s :=
      fun s => by rw [← hg]; simp only [w, P, Category.assoc]
    have := sectionArrows.isIso_pointArrows (q := q) (w := w) (hw a) (hw b)
    refine Eq.mp (congrArg HigherCat.IsWeakEquivalence ?_)
      (hΓ.comp (HigherCat.isWeakEquivalence_of_isIso
        (sectionArrows.pointArrows w a b (hw a) (hw b))))
    refine (sectionArrows.comp_atPoint _ _ _ _).trans (sectionArrows.hom_ext_point ?_)
    rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint, hcyl]
    refine congrArg cylinder ?_
    have h : mapOver.precomp (objPoint k₀ ≫ Γ) (π := P.hom) rfl (proj q a b) ≫
        lift (toPt _) (𝟙 _) =
        lift (toPt X) (𝟙 X) ≫ Δ[0] ◁ mapOver.precomp (objPoint k₀ ≫ Γ) (π := P.hom) rfl
          (proj q a b) :=
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [reassoc_of% h, mapOver.whiskerLeft_precomp_ev]
    rw [← Category.assoc (ins k₀), ← Category.assoc (lift _ _), lift_whiskerRight,
      lift_whiskerRight, Category.assoc (toPt X)]
  let ζ₀ := sectionAt ζ hζ (objPoint k₀) (A := objPoint k₀ ≫ f) (B := objPoint k₀ ≫ g ≫ a) rfl rfl
  let η₀ := sectionAt η hη (objPoint k₀) (A := objPoint k₀ ≫ g ≫ b) (B := objPoint k₀ ≫ sM) rfl rfl
  let x₀ := ev₀ ≫ sectionArrows.preMap hA₀ ζ₀ _ ≫ sectionArrows.postMap (hA₀.trans hB₀) η₀
  obtain ⟨g₀, hg₀, hg₀'⟩ := hμ₀.exists_homotopyInverse
  let x : X ⟶ V.obj k₀ := x₀ ≫ g₀
  have hx : HigherCat.IsWeakEquivalence x := by
    refine (hev₀.comp ((sectionArrows.isWeakEquivalence_preMap hA₀ hB₀ _ ?_).comp
      (sectionArrows.isWeakEquivalence_postMap (hA₀.trans hB₀) hM₀ _ ?_))).comp
        (HigherCat.isWeakEquivalence_of_homotopyInverse g₀ _ hg₀' hg₀)
    · rw [sectionArrows.cylinder_sectionAt, ← sectionArrows.cylinder_comp]
      exact hζ₀
    · rw [sectionArrows.cylinder_sectionAt]
      exact hη'.restrict _
  have hl := sectionArrows.leftFibrations_proj_of_source hfM hfe
  -- the composites at the objects of the tower, in the model
  have hev : ∀ n, compClass ((hFA n).trans (hAB n))
      (compClass (hFA n) (constClass X (sectionAt ζ hζ (objPoint (N n)) rfl (hW a n)))
        (HigherCat.HomotopyClass.mk
          (sectionArrows.atPoint (ins (N n) ≫ Φ) (hins _) (hW a n) (hW b n))))
      (constClass X (ηn n)) =
      HigherCat.HomotopyClass.mk (x ≫ V.map (e n) ≫ valueArrows μ hμ (N n)) := fun n => by
    refine Eq.trans (hrc (ins (N n)) (hins _) rfl (hW a n) (hW b n) rfl).symm ?_
    let L : X ⊗ Δ[1] ⟶ nerve J ⊗ X :=
      lift (snd _ _ ≫ SSet.yonedaEquiv.symm (Monadicity.homEdge (e n))) (fst _ _)
    have hF : (L ≫ r) ≫ proj q f sM =
        snd _ _ ≫ SSet.yonedaEquiv.symm (Monadicity.homEdge (e n)) := by
      rw [Category.assoc, hr, hΦ, lift_fst]
    have hL₀ : ι₀ ≫ L = ins k₀ := CartesianMonoidalCategory.hom_ext _ _ (by
      rw [Category.assoc, lift_fst, lift_fst, ι₀_snd_assoc, SSet.const_comp,
        yonedaEquiv_symm_app_vertex_zero, SSet.comp_const]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)) (by simp [L, ins])
    have hL₁ : ι₁ ≫ L = ins (N n) := CartesianMonoidalCategory.hom_ext _ _ (by
      rw [Category.assoc, lift_fst, lift_fst, ι₁_snd_assoc, SSet.const_comp,
        yonedaEquiv_symm_app_vertex_one, SSet.comp_const]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)) (by simp [L, ins])
    refine Eq.trans (congrArg HigherCat.HomotopyClass.mk (sectionArrows.hom_ext_point ?_))
      (sectionArrows.mk_valueArrows_transport hl μ hμ (e n) (L ≫ r) hF x ?_)
    · rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint, ← hL₁, Category.assoc]
    refine Eq.trans (congrArg HigherCat.HomotopyClass.mk (sectionArrows.hom_ext_point ?_))
      ((hrc (ins k₀) (hins _) rfl rfl rfl rfl).trans ?_)
    · rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint, ← hL₀, Category.assoc]
    rw [sectionArrows.compClass_constClass_left hA₀ hB₀,
      sectionArrows.compClass_constClass_right (hA₀.trans hB₀) hM₀, Category.assoc]
    have h := HigherCat.HomotopyClass.mk_comp_congr_right x₀ hg₀'
    rw [Category.comp_id] at h
    simp only [x, x₀, Category.assoc] at h ⊢
    exact h.symm
  -- composition with `ε` at the objects of the tower
  have hpush : ∀ n, HigherCat.HomotopyClass.mk (pairsPush c₀ hc₀ P ≫
      mapOver.precomp (TowerSections.point n ≫ t ≫ structuredArrowToPairs y j) (p := W n)
        ((Category.assoc _ _ _).trans (congrArg (TowerSections.point n ≫ ·)
          ((Category.assoc _ _ _).trans
            (congrArg (t ≫ ·) (structuredArrowToPairs_snd y j))))) (proj q o (nerveMap j ≫ b)) ≫
      sectionArrows.pointArrows (W n) o (nerveMap j ≫ b) rfl rfl) =
      compClass (hOa n) (constClass X (εn n))
        (HigherCat.HomotopyClass.mk
          (sectionArrows.atPoint (ins (N n) ≫ Φ) (hins _) (hW a n) (hW b n))) := fun n => by
    obtain ⟨π, hπs, hπf', hK⟩ := exists_pairsPush_point c₀ hc₀ (P := P)
      (TowerSections.point n ≫ t ≫ structuredArrowToPairs y j) (w := W n)
      ((Category.assoc _ _ _).trans (congrArg (TowerSections.point n ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) (structuredArrowToPairs_snd y j)))))
    have hsf : (TowerSections.point n ≫ t ≫ structuredArrowToPairs y j) ≫ pullback.fst _ _ =
        objPoint (N n) ≫ Γ := by
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Γ) (TowerSections.point_comp_nerveMap I n)))
      exact ((Category.assoc _ _ _).trans (congrArg (TowerSections.point n ≫ ·)
        ((Category.assoc _ _ _).trans hI.symm)))
    have hπf : π ≫ pullback.fst _ _ = ins (N n) ≫ evJ := by
      rw [hπf', hsf, ← Category.assoc (ins (N n)), ← Category.assoc (toPt _),
        ← lift_whiskerRight]
    have hm : (π ≫ pullback.snd _ _ ≫ ε) ≫ proj q o (nerveMap j ≫ a) = toPt X ≫ W n := by
      rw [Category.assoc, Category.assoc, hε, Category.comp_id, hπs]
    refine Eq.trans (congrArg HigherCat.HomotopyClass.mk ?_) (sectionArrows.compClass_mk (hOa n)
      (hAB n) ((hc₀ε.comp π).atPoint hm (A := W n ≫ o) (B := W n ≫ nerveMap j ≫ a) rfl rfl
        (C := W n ≫ nerveMap j ≫ b) rfl)).symm |>.trans ?_
    · refine ((Category.assoc _ _ _).symm.trans (sectionArrows.comp_atPoint _ _ _ _)).trans
        (sectionArrows.hom_ext_point ?_)
      rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint, Category.assoc, hK]
    · congr 2
      · refine Eq.trans (sectionArrows.hom_ext_point ?_) (sectionArrows.comp_atPoint _ _ _ _).symm
        rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint, reassoc_of% hπs]
      · refine sectionArrows.hom_ext_point ?_
        rw [sectionArrows.cylinder_atPoint, sectionArrows.cylinder_atPoint, hcyl,
          sectionArrows.cylinder_comp, restrictPairs, sectionArrows.cylinder_reindex,
          ← sectionArrows.cylinder_comp, hπf]
  refine TowerSections.isWeakEquivalence_family_lift _
    (fun i => x ≫ V.map (e (i + 1)) ≫ c (i + 1) ≫ θ i) (fun i => ?_) ?_
  · let n := i + 1
    let x' := x ≫ V.map (e n)
    have hconst : ∀ {A' B' : Δ[0] ⟶ E} (d : Δ[0] ⟶ sectionArrows q A' B'),
        constClass X d = HigherCat.HomotopyClass.precomp (toPt X) _
          (HigherCat.HomotopyClass.mk d) := fun _ => rfl
    have hαx : compClass (hSF n) (constClass X (α n))
        (HigherCat.HomotopyClass.mk (x' ≫ valueArrows μ hμ (N n))) =
        HigherCat.HomotopyClass.mk (x' ≫ c n ≫ valueArrows μ₁ hμ₁ (N n)) := by
      have h := congrArg (HigherCat.HomotopyClass.precomp x' _) (hcμ n)
      rw [sectionArrows.precomp_compClass (hSF n) (by simp only [N, Category.assoc, hfM]),
        constClass, HigherCat.HomotopyClass.precomp_mk, HigherCat.HomotopyClass.precomp_mk,
        HigherCat.HomotopyClass.precomp_mk, ← Category.assoc x' (toPt _),
        SSet.stdSimplex.isTerminalObj₀.hom_ext (x' ≫ toPt _) (toPt X)] at h
      exact h
    have hexch : compClass (hSO n) (constClass X (eOn n)) (constClass X (εn n)) =
        compClass (hSF n) (constClass X (α n))
          (constClass X (sectionAt ζ hζ (objPoint (N n)) rfl (hW a n))) := by
      rw [hconst, hconst, hconst, hconst, ← sectionArrows.precomp_compClass (hSO n) (hOa n),
        ← sectionArrows.precomp_compClass (hSF n) (hFA n)]
      exact congrArg _ (hαζ n).symm
    let Pn := pairsPush c₀ hc₀ P ≫
      mapOver.precomp (TowerSections.point n ≫ t ≫ structuredArrowToPairs y j) (p := W n)
        ((Category.assoc _ _ _).trans (congrArg (TowerSections.point n ≫ ·)
          ((Category.assoc _ _ _).trans
            (congrArg (t ≫ ·) (structuredArrowToPairs_snd y j))))) (proj q o (nerveMap j ≫ b)) ≫
      sectionArrows.pointArrows (W n) o (nerveMap j ≫ b) rfl rfl
    have key : HigherCat.HomotopyClass.mk ((Pn ≫ sectionArrows.postMap (hOB n) (ηn n)) ≫
        sectionArrows.preMap (hSO n) (eOn n) (objPoint (N n) ≫ sM)) =
        HigherCat.HomotopyClass.mk (x' ≫ c n ≫ valueArrows μ₁ hμ₁ (N n)) := by
      rw [← sectionArrows.compClass_constClass_left (hSO n) ((hOB n).trans (hBM n)),
        ← sectionArrows.compClass_constClass_right (hOB n) (hBM n), hpush n,
        sectionArrows.compClass_assoc (hOa n) (hAB n) (hBM n),
        ← sectionArrows.compClass_assoc (hSO n) (hOa n) ((hAB n).trans (hBM n)), hexch,
        sectionArrows.compClass_assoc (hSF n) (hFA n) ((hAB n).trans (hBM n)),
        ← sectionArrows.compClass_assoc (hFA n) (hAB n) (hBM n), hev n, ← hαx]
      simp only [x', Category.assoc]
    have h := HigherCat.HomotopyClass.mk_comp_congr_left key (ν n ≫ θ i)
    have h' := HigherCat.HomotopyClass.mk_comp_congr_left
      (HigherCat.HomotopyClass.mk_comp_congr_right (x' ≫ c n) (hν n)) (θ i)
    simp only [Category.assoc, Category.comp_id] at h h'
    simp only [θ', Pn, n, x', Category.assoc] at h h' ⊢
    exact h.trans h'
  · refine Eq.mp (congrArg HigherCat.IsWeakEquivalence (Pi.hom_ext _ _ fun i => ?_))
      (hx.comp hcomp)
    simp only [Category.assoc, Pi.lift_π]

end InfinityCat

end
