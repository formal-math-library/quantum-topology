/-
Bundles with connection as families with connection on two charts.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SystemCategory
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm

/-!
# Bundles with connection are two-chart systems

The category of bundles with connection on a curve, over all algebras, is equivalent over algebras
to the category of families of torsors with connection on two charts.

* `LanglandsSpectral.TwoChartSystem.exists_isEquivalence`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Krichever (restriction₀ restriction₁)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace LanglandsSpectral.TwoChartSystem

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {F : C.toTwoChartCurve.CoordinateFields}

/-- A bundle realises the family of its restrictions to the charts. -/
abbrev model {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (B : Restriction C b) :
    Model B.family :=
  ⟨b.torsor, B.map₀, B.map₁, B.isRealisation⟩

/-- The connection of a bundle is that of the family of its restrictions to the charts. -/
structure IsConnectionOf (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (B : Restriction C A.toBunPoint) (D : B.family.Connection F) : Prop where
  hasDerivation₀ : A.connection.HasDerivation (restriction₀ (model B)) D.conn₀
  hasDerivation₁ : A.connection.HasDerivation (restriction₁ (model B)) D.conn₁

variable {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {B : Restriction C A.toBunPoint} {B' : Restriction C A'.toBunPoint}
  {D : B.family.Connection F} {D' : B'.family.Connection F}

/-- Maps of bundles with connection carry the connections on the charts. -/
theorem carries_hom (hD : IsConnectionOf A B D) (hD' : IsConnectionOf A' B' D') (m : A ⟶ A') :
    (B.hom B' m.toBunHom).Carries D D' where
  isRestriction₀ a := by
    refine SchemeTorsor.ConnectionAlongFst.HasDerivation.map_eq m.toBunHom.torsor m.comm
      (B.hom B' m.toBunHom).hom₀.toAlgHom ?_ _ (B.hom B' m.toBunHom).hom₀.map_algebraMap
      D.isConnection₀.apply_algebraMap (fun s => ?_) D'.isConnection₀.apply_algebraMap 1
      (fun b => ?_) hD.hasDerivation₀ hD'.hasDerivation₀ a
    · rw [LocalSystemPoint.restriction₀_point, LocalSystemPoint.restriction₀_point]
      exact (B.hom_spec B' m.toBunHom).1
    · simp
    · exact AdjustedConnections.baseDerivation_map _ _ b
  isRestriction₁ a := by
    refine SchemeTorsor.ConnectionAlongFst.HasDerivation.map_eq m.toBunHom.torsor m.comm
      (B.hom B' m.toBunHom).hom₁.toAlgHom ?_ _ (B.hom B' m.toBunHom).hom₁.map_algebraMap
      D.isConnection₁.apply_algebraMap (fun s => ?_) D'.isConnection₁.apply_algebraMap 1
      (fun b => ?_) hD.hasDerivation₁ hD'.hasDerivation₁ a
    · rw [LocalSystemPoint.restriction₁_point, LocalSystemPoint.restriction₁_point]
      exact (B.hom_spec B' m.toBunHom).2
    · simp
    · exact AdjustedConnections.baseDerivation_map _ _ b

/-- **Bundles with connection are families with connection on two charts.** -/
theorem exists_isEquivalence (hF : F.IsDual) :
    ∃ Θ : TwoChartSystem H F ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Θ.IsEquivalence ∧ Nonempty (Θ ⋙ LocalSystemPoint.toAlgebra X _ ≅ algebra H F) ∧
        ∀ (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
          {T : TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra} {D : T.Connection F},
          A.IsGivenBy D → Nonempty (Θ.obj ⟨⟨A.toBunPoint.algebra, T⟩, D⟩ ≅ A) := by
  have h (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
      ∃ (B : Restriction C A.toBunPoint) (D : B.family.Connection F), IsConnectionOf A B D := by
    obtain ⟨T, D, q₀, q₁, h, h₀, h₁⟩ := A.exists_isGivenBy (F := F)
    exact ⟨⟨T, q₀, q₁, h⟩, D, h₀, h₁⟩
  choose B D hD using h
  let Φ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ TwoChartSystem H F :=
    { obj := fun A => ⟨(B A).obj, D A⟩
      map := fun m => ⟨(B _).arrow (B _) m.toBunHom, carries_hom (hD _) (hD _) m⟩
      map_id := fun A => Subtype.ext (congrArg (ChartFamily.Map.mk _) (B A).hom_id)
      map_comp := fun m n => Subtype.ext ((B _).arrow_comp (B _) (B _) _ _) }
  have : Φ.Faithful := ⟨fun {A A'} m n h => LocalSystemPoint.Hom.ext
    (((B A).arrow_bijective (B A')).injective (congrArg Subtype.val h))⟩
  have : Φ.Full := ⟨fun {A A'} ⟨f, hf⟩ => by
    obtain ⟨m, rfl⟩ := ((B A).arrow_bijective (B A')).surjective f
    obtain ⟨h₀, h₁⟩ := (B A).hom_spec (B A') m
    exact ⟨⟨m, LocalSystemPoint.commutes_of_carries hF (M := model (B A)) (M' := model (B A'))
      (hD A).1 (hD A).2 (hD A').1 (hD A').2 m.torsor _ _ h₀ h₁ hf⟩, rfl⟩⟩
  have hΦ (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      {T : TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra} {D' : T.Connection F}
      (hA : A.IsGivenBy D') : Nonempty (Φ.obj A ≅ ⟨⟨A.toBunPoint.algebra, T⟩, D'⟩) := by
    obtain ⟨q₀, q₁, h, h₀, h₁⟩ := hA
    let B' : Restriction C A.toBunPoint := ⟨T, q₀, q₁, h⟩
    have hD' : IsConnectionOf A B' D' := ⟨h₀, h₁⟩
    have e {B₁ B₂ : Restriction C A.toBunPoint} :
        B₁.arrow B₂ (𝟙 A.toBunPoint) ≫ B₂.arrow B₁ (𝟙 A.toBunPoint) = 𝟙 B₁.obj := by
      rw [← B₁.arrow_comp, Category.comp_id]
      exact congrArg (ChartFamily.Map.mk _) B₁.hom_id
    exact ⟨⟨(B A).arrow B' (𝟙 _), carries_hom (hD A) hD' (𝟙 A)⟩,
      ⟨B'.arrow (B A) (𝟙 _), carries_hom hD' (hD A) (𝟙 A)⟩, Subtype.ext e, Subtype.ext e⟩
  have : Φ.EssSurj := ⟨fun S => by
    obtain ⟨E, c, h⟩ := LocalSystemPoint.exists_isGivenBy_of_connection hF S.connection
    exact ⟨_, hΦ _ h⟩⟩
  have : Φ.IsEquivalence := {}
  exact ⟨Φ.inv, inferInstance, ⟨(Functor.associator _ Φ (algebra H F)).symm ≪≫
    Functor.isoWhiskerRight Φ.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _⟩,
    fun A _ _ h => (hΦ A h).map fun e => Φ.inv.mapIso e.symm ≪≫
      (Φ.asEquivalence.unitIso.app A).symm⟩

end LanglandsSpectral.TwoChartSystem

end
