/-
Derivations are fibred over maps of animated algebras.
-/
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.PrismDiagram
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.FurtherNotions.DerivationExamples.PairFibration
import Canon.Lemmas.FurtherNotions.DerivationExamples.ShapeOutline
import Canon.Lemmas.SSet.IsofibrationExamples

/-!
# Derivations form an isofibration over maps of algebras

The map that takes a derivation to its map of animated algebras is an isofibration.  So the
derivations of one map, the strict fibre, form an infinity-category, and it is the homotopy fibre:
equivalent maps have equivalent infinity-categories of derivations.

## Main results

* `DerivedGeometry.isIsofibration_toMap`: derivations over maps of algebras.
* `DerivedGeometry.quasicategory_derivationsOf`: derivations of one map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet Limits
  InfinityCat

noncomputable section

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

open DerivationShape

variable (k : Type u) [CommRing k]

/-- Restriction along a constant map is the value at its vertex, as a constant functor. -/
theorem pre_const {K L W : SSet.{u}} (v : K _⦋0⦌) :
    (pre (SSet.const v : L ⟶ K)).app W = SSet.evalAt W v ≫ MonoidalClosed.curry (snd L W) := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_pre, SSet.evalAt]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  congr 1

/-- The value of a functor at a vertex is natural in its target. -/
theorem map_comp_evalAt {K W W' : SSet.{u}} (i : W ⟶ W') (v : K _⦋0⦌) :
    (ihom K).map i ≫ SSet.evalAt W' v = SSet.evalAt W v ≫ i := by
  rw [comp_evalAt, ← Category.id_comp ((ihom K).map i), uncurry_natural_right,
    uncurry_id_eq_ev, ← Category.assoc]
  rfl

/-- Maps of animated algebras with a module over their target. -/
abbrev mapsWithModule : SSet.{u + 1} :=
  pullback (SSet.evalAt (animatedAlgebras k) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
    (animatedModules.toAlgebra k)

/-- The part of the diagram of a derivation that its map and module prescribe. -/
theorem exists_prescribed :
    ∃ g : mapsWithModule k ⟶ (ihom (outline : SSet.{u + 1})).obj (algebraPresheaves k),
      g ≫ (pre sourceOutline).app _ = pullback.fst _ _ ≫ (ihom Δ[1]).map (animatedAlgebras.ι k) ≫
        (pre (SSet.stdSimplex.σ 1)).app _ ∧
      g ≫ (pre algebraOutline).app _ = pullback.fst _ _ ≫ (ihom Δ[1]).map (animatedAlgebras.ι k) ≫
        (pre (SSet.stdSimplex.σ 1)).app _ ∧
      g ≫ (pre extensionOutline).app _ = pullback.snd _ _ ≫ squareZeroTriangle k := by
  let v : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let m : mapsWithModule k ⟶ animatedModules k := pullback.snd _ _
  let θ : mapsWithModule k ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (algebraPresheaves k) :=
    pullback.fst _ _ ≫ (ihom Δ[1]).map (animatedAlgebras.ι k)
  have hv : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = SSet.const v := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 2, Fin.predAbove (1 : Fin 2) (Fin.succAbove 0 a) = 1 := by decide
    exact key _
  have hθ : θ ≫ SSet.evalAt _ v = m ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k := by
    rw [Category.assoc, map_comp_evalAt, ← Category.assoc, pullback.condition, Category.assoc]
  have h₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫
        flipHom (θ ≫ (pre (SSet.stdSimplex.σ (1 : Fin 2))).app _) =
      SSet.stdSimplex.δ (1 : Fin 3) ≫ flipHom (m ≫ squareZeroTriangle k) := by
    have e₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫
        flipHom (θ ≫ (pre (SSet.stdSimplex.σ (1 : Fin 2))).app _) =
          flipHom (θ ≫ (pre (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1])).app _) := by
      rw [← hv, flipHom_comp_pre, flipHom_comp_pre]
      rfl
    have e₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ flipHom (m ≫ squareZeroTriangle k) =
        flipHom (m ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k ≫ curry (snd _ _)) :=
      (flipHom_comp_pre _ _).symm.trans (congrArg flipHom ((Category.assoc _ _ _).trans
        (congrArg (m ≫ ·) (squareZeroTriangle_edge k))))
    rw [e₀, e₁, pre_const, ← Category.assoc θ, hθ]
    rfl
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_outline_desc _ _ _ rfl h₀
  refine ⟨flipHom F, ?_, ?_, ?_⟩ <;> refine flipHom_injective ?_ <;>
    rw [flipHom_comp_pre, flipHom_flipHom]
  · rw [h₁, ← Category.assoc]
  · rw [h₂, ← Category.assoc]
  · rw [h₃]

/-- Families of functors on the outline are equal when they are on the three triangles. -/
theorem hom_ext_outline {T W : SSet.{u}} {F G : T ⟶ (ihom (outline : SSet.{u})).obj W}
    (h₁ : F ≫ (pre sourceOutline).app W = G ≫ (pre sourceOutline).app W)
    (h₂ : F ≫ (pre algebraOutline).app W = G ≫ (pre algebraOutline).app W)
    (h₃ : F ≫ (pre extensionOutline).app W = G ≫ (pre extensionOutline).app W) : F = G :=
  flipHom_injective (outline_hom_ext
    ((flipHom_comp_pre _ _).symm.trans ((congrArg flipHom h₁).trans (flipHom_comp_pre _ _)))
    ((flipHom_comp_pre _ _).symm.trans ((congrArg flipHom h₂).trans (flipHom_comp_pre _ _)))
    ((flipHom_comp_pre _ _).symm.trans ((congrArg flipHom h₃).trans (flipHom_comp_pre _ _))))

/-- Restriction to the outline and then to one of its triangles. -/
theorem comp_pre_outline {T W : SSet.{u}} {t : (Δ[2] : SSet.{u}) ⟶ (outline : SSet.{u})}
    {s : (Δ[2] : SSet.{u}) ⟶ nerve (ULift.{u} DerivationShape)} (h : t ≫ outline.ι = s)
    (F : T ⟶ (ihom (nerve (ULift.{u} DerivationShape))).obj W) :
    (F ≫ (pre outline.ι).app W) ≫ (pre t).app W = F ≫ (pre s).app W := by
  rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, h]

/-- The conditions on the datum of a derivation. -/
theorem derivations_ι_comp :
    (derivations.toPair k ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k =
      (derivations.toMap k ≫ (ihom Δ[1]).map (animatedAlgebras.ι k)) ≫
        SSet.evalAt _ (stdSimplex.obj₀Equiv.symm 1)) ∧
    ((derivations k).ι ≫ derivationData.diagram k) ≫ (pre sourceTriangle).app _ =
      (derivations.toMap k ≫ (ihom Δ[1]).map (animatedAlgebras.ι k)) ≫
        (pre (SSet.stdSimplex.σ 1)).app _ ∧
    ((derivations k).ι ≫ derivationData.diagram k) ≫ (pre algebraTriangle).app _ =
      (derivations.toMap k ≫ (ihom Δ[1]).map (animatedAlgebras.ι k)) ≫
        (pre (SSet.stdSimplex.σ 1)).app _ ∧
    ((derivations k).ι ≫ derivationData.diagram k) ≫ (pre extensionTriangle).app _ =
      derivations.toPair k ≫ squareZeroTriangle k := by
  have key : ∀ {Y : SSet.{u + 1}} {a b : derivationData k ⟶ Y},
      derivations k ≤ equalizerSubcomplex a b → (derivations k).ι ≫ a = (derivations k).ι ≫ b :=
    fun h => Cotangent.comp_equalizer _ (by
      rintro d _ ⟨x, rfl⟩
      exact h _ x.2)
  exact ⟨key inf_le_left, key (inf_le_right.trans inf_le_left),
    key (inf_le_right.trans (inf_le_right.trans inf_le_left)),
    key (inf_le_right.trans (inf_le_right.trans inf_le_right))⟩

/-- Families of data of derivations that satisfy the conditions are families of derivations. -/
theorem exists_derivation {T : SSet.{u + 1}} (f : T ⟶ animatedAlgebraMaps k)
    (m : T ⟶ animatedModules k)
    (D : T ⟶ (ihom (nerve (ULift.{u + 1} DerivationShape))).obj (algebraPresheaves k))
    (h₀ : m ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k =
      (f ≫ (ihom Δ[1]).map (animatedAlgebras.ι k)) ≫ SSet.evalAt _ (stdSimplex.obj₀Equiv.symm 1))
    (h₁ : D ≫ (pre sourceTriangle).app _ = (f ≫ (ihom Δ[1]).map (animatedAlgebras.ι k)) ≫
      (pre (SSet.stdSimplex.σ 1)).app _)
    (h₂ : D ≫ (pre algebraTriangle).app _ = (f ≫ (ihom Δ[1]).map (animatedAlgebras.ι k)) ≫
      (pre (SSet.stdSimplex.σ 1)).app _)
    (h₃ : D ≫ (pre extensionTriangle).app _ = m ≫ squareZeroTriangle k) :
    ∃ d : T ⟶ (derivations k : SSet.{u + 1}), d ≫ derivations.toMap k = f ∧
      d ≫ derivations.toPair k = m ∧ d ≫ (derivations k).ι ≫ derivationData.diagram k = D := by
  let h : T ⟶ derivationData k := lift f (lift m D)
  have hr : Subcomplex.range h ≤ derivations k :=
    le_inf (Cotangent.range_le_equalizer _ h₀) (le_inf (Cotangent.range_le_equalizer _ h₁)
      (le_inf (Cotangent.range_le_equalizer _ h₂) (Cotangent.range_le_equalizer _ h₃)))
  exact ⟨Subcomplex.lift h hr, rfl, rfl, rfl⟩

/-- The derivations are the diagrams with the part that their map and module prescribe. -/
theorem exists_isPullback_derivations :
    ∃ (q : (derivations k : SSet.{u + 1}) ⟶ mapsWithModule k)
      (g : mapsWithModule k ⟶ (ihom (outline : SSet.{u + 1})).obj (algebraPresheaves k)),
      q ≫ pullback.fst _ _ = derivations.toMap k ∧
      IsPullback ((derivations k).ι ≫ derivationData.diagram k) q ((pre outline.ι).app _) g := by
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_prescribed k
  obtain ⟨e₀, e₁, e₂, e₃⟩ := derivations_ι_comp k
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (InfinityCat.fullSubcomplex _ _).ι)
  let q : (derivations k : SSet.{u + 1}) ⟶ mapsWithModule k :=
    pullback.lift (derivations.toMap k) (derivations.toPair k) (by
      rw [← cancel_mono (animatedAlgebras.ι k), Category.assoc, Category.assoc, e₀,
        ← map_comp_evalAt, Category.assoc])
  have hq₁ : q ≫ pullback.fst _ _ = derivations.toMap k := pullback.lift_fst _ _ _
  have hq₂ : q ≫ pullback.snd _ _ = derivations.toPair k := pullback.lift_snd _ _ _
  have w : ((derivations k).ι ≫ derivationData.diagram k) ≫ (pre outline.ι).app _ = q ≫ g := by
    refine hom_ext_outline ?_ ?_ ?_
    · rw [comp_pre_outline (s := sourceTriangle) rfl, e₁, Category.assoc q, hg₁, reassoc_of% hq₁,
        Category.assoc]
    · rw [comp_pre_outline (s := algebraTriangle) rfl, e₂, Category.assoc q, hg₂, reassoc_of% hq₁,
        Category.assoc]
    · rw [comp_pre_outline (s := extensionTriangle) rfl, e₃, Category.assoc q, hg₃,
        reassoc_of% hq₂]
  have hex (s : PullbackCone ((pre outline.ι).app (algebraPresheaves k)) g) :
      ∃ d : s.pt ⟶ (derivations k : SSet.{u + 1}),
        d ≫ (derivations k).ι ≫ derivationData.diagram k = s.fst ∧ d ≫ q = s.snd := by
    obtain ⟨d, h₁, h₂, h₃⟩ := exists_derivation k (s.snd ≫ pullback.fst _ _)
      (s.snd ≫ pullback.snd _ _) s.fst
      (by rw [Category.assoc, ← reassoc_of% (pullback.condition
          (f := SSet.evalAt (animatedAlgebras k) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
          (g := animatedModules.toAlgebra k)),
        ← map_comp_evalAt, Category.assoc, Category.assoc])
      (by rw [← comp_pre_outline (t := sourceOutline) (s := sourceTriangle) rfl, s.condition,
        Category.assoc, hg₁, Category.assoc, Category.assoc])
      (by rw [← comp_pre_outline (t := algebraOutline) (s := algebraTriangle) rfl, s.condition,
        Category.assoc, hg₂, Category.assoc, Category.assoc])
      (by rw [← comp_pre_outline (t := extensionOutline) (s := extensionTriangle) rfl, s.condition,
        Category.assoc, hg₃, Category.assoc])
    refine ⟨d, h₃, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hq₁, h₁]
    · rw [Category.assoc, hq₂, h₂]
  choose L hL₁ hL₂ using hex
  refine ⟨q, g, hq₁, ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ L hL₁ hL₂ fun s d h₁ h₂ => ?_⟩⟩⟩
  rw [← cancel_mono (derivations k).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · have h := (h₂.trans (hL₂ s).symm) =≫ pullback.fst _ _
    rwa [Category.assoc, Category.assoc, hq₁] at h
  · have h := (h₂.trans (hL₂ s).symm) =≫ pullback.snd _ _
    rwa [Category.assoc, Category.assoc, hq₂] at h
  · exact h₁.trans (hL₁ s).symm

/-- The map that takes a derivation to its map of algebras is an isofibration. -/
theorem isIsofibration_toMap : InfinityCat.IsIsofibration (derivations.toMap k) := by
  obtain ⟨q, g, hq, sq⟩ := exists_isPullback_derivations k
  have : Quasicategory (animatedAlgebras k) := Cotangent.quasicategory_animatedAlgebras k
  have h₁ : InfinityCat.IsIsofibration (pullback.fst _ _ : mapsWithModule k ⟶ _) :=
    (isIsofibration_toAlgebra k).of_isPullback (IsPullback.of_hasPullback _ _).flip
  have := h₁.1
  have h₂ : InfinityCat.IsIsofibration q := (isIsofibration_pre _).of_isPullback sq
  have := h₂.1
  rw [← hq, ← isIsofibration_iff_infinityCat]
  exact ((isIsofibration_iff_infinityCat _).2 h₂).comp ((isIsofibration_iff_infinityCat _).2 h₁)

variable {k} in
/-- The derivations of a map of animated algebras form an infinity-category. -/
theorem quasicategory_derivationsOf (f : (animatedAlgebraMaps k) _⦋0⦌) :
    Quasicategory (derivationsOf f) := by
  have := (isIsofibration_toMap k).2.2.1
  exact InfinityCat.quasicategory_fibre _ _

end DerivedGeometry

end
