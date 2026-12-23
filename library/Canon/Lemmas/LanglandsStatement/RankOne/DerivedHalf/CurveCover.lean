import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.TwistSpace
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.LanglandsStatement.RankOne.DerivedHalf.ConstantsChart
import Mathlib.RingTheory.Smooth.Fiber

/-!
# A smooth projective curve is covered by two charts along which constants are detected

The rational points outside a chart with an étale coordinate are finitely many, and some chart
with an étale coordinate contains them and any further point.  So a smooth projective curve with a
rational point has two affine opens with étale coordinates that cover it and contain the point;
their intersection is affine with the coordinate of either.

## Main results

* `LanglandsStatement.exists_curveCover`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Polynomial
open BeilinsonDrinfeldGrassmannian

noncomputable section

namespace LanglandsStatement

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The spectrum of the functions on an affine open as a scheme over the ground field. -/
abbrev sectionsSpec (V : X.left.Opens) : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, V)))

/-- The inclusion of an affine open. -/
def sectionsSpecIncl {V : X.left.Opens} (hV : IsAffineOpen V) : sectionsSpec V ⟶ X :=
  Over.homMk hV.fromSpec (by
    show hV.fromSpec ≫ toBase k X.left = _
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec (toBase k X.left) (isAffineOpen_top _) hV
      (le_preimage_top V), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl)

instance isOpenImmersion_sectionsSpecIncl {V : X.left.Opens} (hV : IsAffineOpen V) :
    IsOpenImmersion (sectionsSpecIncl hV).left :=
  inferInstanceAs (IsOpenImmersion hV.fromSpec)

/-- The restriction to a smaller affine open. -/
def sectionsSpecRes {V W : X.left.Opens} (h : W ≤ V) : sectionsSpec W ⟶ sectionsSpec V :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
    { (X.left.presheaf.map (homOfLE h).op).hom with
      commutes' := map_sectionsHom h }).op

theorem sectionsSpecRes_incl {V W : X.left.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (h : W ≤ V) : sectionsSpecRes h ≫ sectionsSpecIncl hV = sectionsSpecIncl hW :=
  Over.OverMorphism.ext (hV.map_fromSpec hW (homOfLE h).op)

/-- A restriction between affine opens is étale. -/
theorem etale_restriction {V W : X.left.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (h : W ≤ V) : RingHom.Etale (X.left.presheaf.map (homOfLE h).op).hom := by
  have : IsOpenImmersion (Spec.map (X.left.presheaf.map (homOfLE h).op) ≫ hV.fromSpec) := by
    rw [hV.map_fromSpec hW]
    infer_instance
  have : IsOpenImmersion (Spec.map (X.left.presheaf.map (homOfLE h).op)) :=
    IsOpenImmersion.of_comp _ hV.fromSpec
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).1
    (inferInstance : Etale (Spec.map (X.left.presheaf.map (homOfLE h).op)))

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] [CharZero k] in
/-- A flat unramified coordinate is formally étale. -/
theorem formallyEtale_of_flat_unramified {V : X.left.Opens} (hV : IsAffineOpen V)
    (y : Γ(X.left, V))
    (hy : (eval₂RingHom (sectionsHom (k := k) V) y).Flat ∧
      (eval₂RingHom (sectionsHom (k := k) V) y).FormallyUnramified) :
    (eval₂RingHom (sectionsHom (k := k) V) y).FormallyEtale := by
  have : LocallyOfFiniteType (toBase k X.left) :=
    (inferInstance : LocallyOfFiniteType X.hom)
  let : Algebra k[X] Γ(X.left, V) := (eval₂RingHom (sectionsHom (k := k) V) y).toAlgebra
  have : IsScalarTower k k[X] Γ(X.left, V) :=
    IsScalarTower.of_algebraMap_eq fun c => (eval₂_C _ _).symm
  have := finiteType_sections (k := k) hV
  have : Algebra.FiniteType k[X] Γ(X.left, V) := .of_restrictScalars_finiteType k k[X] _
  have : Algebra.FinitePresentation k[X] Γ(X.left, V) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Module.Flat k[X] Γ(X.left, V) := hy.1
  have : Algebra.FormallyUnramified k[X] Γ(X.left, V) := hy.2
  have : Algebra.Etale k[X] Γ(X.left, V) := .of_formallyUnramified_of_flat
  exact (inferInstance : Algebra.FormallyEtale k[X] Γ(X.left, V))

/-- An affine open with a formally étale coordinate has a constants chart. -/
theorem hasConstantsChart_sectionsSpec {V : X.left.Opens} (hV : IsAffineOpen V) [Nonempty V]
    (φ : k[X] →+* Γ(X.left, V)) (hφ : φ.FormallyEtale)
    (hC : ∀ c, φ (C c) = sectionsHom (k := k) V c) : HasConstantsChart (sectionsSpec V) := by
  have : IsIntegral X.left := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : LocallyOfFiniteType (toBase k X.left) :=
    (inferInstance : LocallyOfFiniteType X.hom)
  let : Algebra k[X] Γ(X.left, V) := φ.toAlgebra
  have : IsScalarTower k k[X] Γ(X.left, V) :=
    IsScalarTower.of_algebraMap_eq fun c => (hC c).symm
  have : Algebra.FormallyEtale k[X] Γ(X.left, V) := hφ
  have := finiteType_sections (k := k) hV
  exact hasConstantsChart_of_formallyEtale (CommAlgCat.of k Γ(X.left, V)) (Iso.refl _)

/-- **A smooth projective curve with a rational point is covered by two constants charts around
it**, whose intersection is one too. -/
theorem exists_curveCover (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ (W U₁ U₂ : Over (Spec (CommRingCat.of k))) (_ : LocallyOfFiniteType W.hom)
      (_ : IsSeparated W.hom) (_ : LocallyOfFiniteType U₁.hom) (_ : IsSeparated U₁.hom)
      (_ : LocallyOfFiniteType U₂.hom) (_ : IsSeparated U₂.hom)
      (a : W ⟶ U₁) (b : W ⟶ U₂) (c : U₁ ⟶ X) (d : U₂ ⟶ X)
      (_ : IsOpenImmersion c.left) (_ : IsOpenImmersion d.left),
      IsPullback a b c d ∧ Set.range c.left ∪ Set.range d.left = Set.univ ∧
        HasConstantsChart W ∧ HasConstantsChart U₁ ∧ HasConstantsChart U₂ ∧
        ∃ q, q ≫ a ≫ c = p := by
  classical
  have : IsIntegral X.left := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : LocallyOfFiniteType (toBase k X.left) :=
    (inferInstance : LocallyOfFiniteType X.hom)
  have : SmoothOfRelativeDimension 1 (toBase k X.left) :=
    (inferInstance : SmoothOfRelativeDimension 1 X.hom)
  have : IsSeparated (toBase k X.left) := (inferInstance : IsSeparated X.hom)
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let p' : {p : Spec (CommRingCat.of k) ⟶ X.left // p ≫ toBase k X.left = 𝟙 _} :=
    ⟨p.left, Over.w p⟩
  -- the first chart
  obtain ⟨_, V, y, hV, hy, hF⟩ := exists_chart_family (k := k) (X := X.left) 1
  obtain ⟨h₁, hp₁, -⟩ := hF {p'} (Finset.singleton_nonempty _) (Finset.card_singleton _).le
  have hp₁' := (top_le_preimage_iff _ _).1 (hp₁ p' (Finset.mem_singleton_self _))
  have : Nonempty (V h₁) := ⟨⟨_, hp₁'⟩⟩
  -- the second chart, around the points outside the first
  let F := insert p' (finite_setOf_notMem (k := k) (X := X.left) (V h₁)).toFinset
  obtain ⟨_, V', y', hV', hy', hF'⟩ := exists_chart_family (k := k) (X := X.left) F.card
  obtain ⟨h₂, hp₂, -⟩ := hF' F (Finset.insert_nonempty _ _) le_rfl
  have hp₂' := (top_le_preimage_iff _ _).1 (hp₂ p' (Finset.mem_insert_self _ _))
  let A₁ := V h₁
  let A₂ := V' h₂
  have hA₁ : IsAffineOpen A₁ := (hV h₁).1
  have hA₂ : IsAffineOpen A₂ := (hV' h₂).1
  have : IsSeparated (terminal.from X.left) := by
    rw [← terminal.comp_from X.hom]
    infer_instance
  have hA : IsAffineOpen (A₁ ⊓ A₂) := IsAffineOpen.inf hA₁ hA₂
  have : Nonempty A₁ := ⟨⟨_, hp₁'⟩⟩
  have : Nonempty A₂ := ⟨⟨_, hp₂'⟩⟩
  have : Nonempty (A₁ ⊓ A₂ : X.left.Opens) := ⟨⟨_, hp₁', hp₂'⟩⟩
  have hft : ∀ {B : X.left.Opens} (hB : IsAffineOpen B),
      LocallyOfFiniteType (sectionsSpec B).hom ∧ IsSeparated (sectionsSpec B).hom := fun hB => by
    rw [← Over.w (sectionsSpecIncl hB)]
    exact ⟨inferInstance, inferInstance⟩
  let a := sectionsSpecRes (k := k) (X := X) (V := A₁) (W := A₁ ⊓ A₂) inf_le_left
  let b := sectionsSpecRes (k := k) (X := X) (V := A₂) (W := A₁ ⊓ A₂) inf_le_right
  refine ⟨sectionsSpec (A₁ ⊓ A₂), sectionsSpec A₁, sectionsSpec A₂, (hft hA).1, (hft hA).2,
    (hft hA₁).1, (hft hA₁).2, (hft hA₂).1, (hft hA₂).2, a, b, sectionsSpecIncl hA₁,
    sectionsSpecIncl hA₂, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ha : a.left ≫ (sectionsSpecIncl hA₁).left = (sectionsSpecIncl hA).left :=
      congrArg CommaMorphism.left (sectionsSpecRes_incl hA₁ hA inf_le_left)
    have hb : b.left ≫ (sectionsSpecIncl hA₂).left = (sectionsSpecIncl hA).left :=
      congrArg CommaMorphism.left (sectionsSpecRes_incl hA₂ hA inf_le_right)
    have : IsOpenImmersion (a.left ≫ (sectionsSpecIncl hA₁).left) := by rw [ha]; infer_instance
    have : IsOpenImmersion a.left := IsOpenImmersion.of_comp a.left (sectionsSpecIncl hA₁).left
    refine IsPullback.of_map (Over.forget _)
      ((sectionsSpecRes_incl hA₁ hA inf_le_left).trans
        (sectionsSpecRes_incl hA₂ hA inf_le_right).symm) ?_
    refine (IsOpenImmersion.isPullback b.left a.left (sectionsSpecIncl hA₂).left
      (sectionsSpecIncl hA₁).left (ha.trans hb.symm) ?_).flip
    refine TopologicalSpace.Opens.ext (Set.ext fun z => ?_)
    change (sectionsSpecIncl hA₁).left z ∈ Set.range hA₂.fromSpec ↔ z ∈ Set.range a.left
    rw [hA₂.range_fromSpec]
    constructor
    · intro hz
      have hz' : (sectionsSpecIncl hA₁).left z ∈ Set.range hA.fromSpec := by
        rw [hA.range_fromSpec]
        exact ⟨hA₁.range_fromSpec ▸ (Set.mem_range_self z : _ ∈ Set.range hA₁.fromSpec), hz⟩
      obtain ⟨w, hw⟩ := hz'
      refine ⟨w, (sectionsSpecIncl hA₁).left.isOpenEmbedding.injective ?_⟩
      rw [← hw]
      exact congrArg (fun f => f w) ha
    · rintro ⟨w, rfl⟩
      have h : hA.fromSpec w ∈ ((A₁ ⊓ A₂ : X.left.Opens) : Set X.left) :=
        hA.range_fromSpec ▸ Set.mem_range_self w
      have e : (sectionsSpecIncl hA₁).left (a.left w) = hA.fromSpec w :=
        congrArg (fun f => f w) ha
      rw [e]
      exact h.2
  · refine Set.eq_univ_of_forall fun x => ?_
    change x ∈ Set.range hA₁.fromSpec ∪ Set.range hA₂.fromSpec
    rw [hA₁.range_fromSpec, hA₂.range_fromSpec]
    obtain ⟨r, hr, hxr⟩ := exists_rationalPoint_specializes (k := k) x
    by_cases h : r default ∈ A₁
    · exact Or.inl (hxr.mem_open A₁.2 h)
    · refine Or.inr (hxr.mem_open A₂.2 ?_)
      exact (top_le_preimage_iff _ _).1 (hp₂ ⟨r, hr⟩ (Finset.mem_insert_of_mem
        ((Set.Finite.mem_toFinset _).2 h)))
  · refine hasConstantsChart_sectionsSpec hA
      ((X.left.presheaf.map (homOfLE inf_le_left).op).hom.comp
        (eval₂RingHom (sectionsHom (k := k) A₁) (y h₁))) ?_ fun c => ?_
    · exact RingHom.FormallyEtale.comp
        (formallyEtale_of_flat_unramified hA₁ _ (hy h₁))
        (etale_restriction hA₁ hA inf_le_left).formallyEtale
    · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      exact map_sectionsHom _ c
  · exact hasConstantsChart_sectionsSpec hA₁ _ (formallyEtale_of_flat_unramified hA₁ _ (hy h₁))
      fun c => eval₂_C _ _
  · exact hasConstantsChart_sectionsSpec hA₂ _ (formallyEtale_of_flat_unramified hA₂ _ (hy' h₂))
      fun c => eval₂_C _ _
  · have hr : Set.range p.left ⊆ Set.range hA.fromSpec := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim (α := Spec (CommRingCat.of k)) z default, hA.range_fromSpec]
      exact ⟨hp₁', hp₂'⟩
    refine ⟨Over.homMk (IsOpenImmersion.lift (sectionsSpecIncl hA).left p.left hr) ?_, ?_⟩
    · rw [← Over.w (sectionsSpecIncl hA)]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ X.hom) (IsOpenImmersion.lift_fac _ _ _))).trans (Over.w p)
    · refine Over.OverMorphism.ext ?_
      rw [sectionsSpecRes_incl hA₁ hA]
      exact IsOpenImmersion.lift_fac _ _ _

end LanglandsStatement

end
