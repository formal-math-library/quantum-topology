/-
The modular functor of the sections, its glueing given by sewing isomorphisms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Adapted
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.Assembly
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.Map
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.Sum
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.Laws
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.SectionImage
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing
import Canon.Lemmas.FurtherProofs.LevelVacua.Spheres.Empty
import Canon.Lemmas.FurtherProofs.LevelVacua.Spheres.Sections
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Evaluation
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Equiv
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Laws
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Section
import Canon.Lemmas.FurtherProofs.LevelVacua.VacuaFunctor

/-!
# The modular functor from sewing isomorphisms

As evaluation at a pointed curve is bijective, the sections have their images, products and
dimensions on spheres; isomorphisms by sewing then respect morphisms and disjoint unions.  If they
also commute, the sections form the vacua modular functor.

## Main results

* `LevelVacua.exists_isVacuaIdentification_of_sewing`: the functor.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT ModularFunctor Function MarkedSurface CategoryTheory FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData}

/-- **Sewing isomorphisms which commute give the vacua modular functor.** -/
theorem exists_isVacuaIdentification_of_sewing (γ : SewingFamily D)
    (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a))
    (E : ∀ {S S' : MarkedSurface} {p q : S.points}
      {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q g S') (l : S'.points → D.Label),
      sectionSpace (Labeled.mk S' l) ≃ₗ[ℂ] ∀ μ, sectionSpace (Labeled.mk S (G.label l μ)))
    (hE : ∀ {S S' : MarkedSurface} {p q : S.points}
      {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q g S') (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      IsSewnNear G γ c (fun i : Σ l, sectionSpace (Labeled.mk S' l) => i.1)
        (fun i => i.2.1) fun i μ => (E G i.1 i.2 μ).1)
    (hEcomm : ∀ {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
      {p₂ q₂ : S₂.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
      {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
      {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
      (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (G₂ : S.Glueing a b d S₂)
      (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂) (l : S₁₂.points → D.Label)
      (ι : ∀ μ ν, Labeled.mk S (G₁.label (G₁₂.label l ν) μ) ⟶
        Labeled.mk S (G₂.label (G₂₁.label l μ) ν)),
      (∀ μ ν, (ι μ ν).toMorphism = Morphism.id S) →
      G₁.collapse a₁ = a → G₁.collapse b₁ = b → G₂.collapse p₂ = p → G₂.collapse q₂ = q →
      (∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
        G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y)) →
      ∀ Φ μ ν, IsSectionImage (ι μ ν) (E G₁ (G₁₂.label l ν) (E G₁₂ l Φ ν) μ)
        (E G₂ (G₂₁.label l μ) (E G₂₁ l Φ μ) ν)) :
    ∃ (V : BordismB.ModularFunctor D.Label) (e : SectionIdentification V),
      IsVacuaIdentification V e := by
  have hev : ∀ {S : MarkedSurface} {m : ℕ} (l : S.points → D.Label) (c : PointedCurve S m),
      Bijective (vacuumValue D l c) := fun l c => bijective_vacuumValue D l c
  have hPex : ∀ X Y : Labeled D.Label,
      ∃ P : sectionSpace (X.sum Y) ≃ₗ[ℂ] sectionSpace X ⊗[ℂ] sectionSpace Y,
        ∀ Ψ, IsSectionProduct (P Ψ) Ψ := fun X Y => by
    obtain ⟨m₁, ⟨c₁⟩⟩ := exists_pointedCurve X.toMarkedSurface
    obtain ⟨m₂, ⟨c₂⟩⟩ := exists_pointedCurve Y.toMarkedSurface
    exact exists_isSectionProduct_equiv_of_bijective (D := D) (fun S l m c => hev l c) c₁ c₂
  choose P hP using hPex
  have hid : ∀ (X : Labeled D.Label) Φ, IsSectionImage (𝟙 X) Φ Φ := fun X Φ =>
    isSectionImage_one (existsUnique_isSectionImage _) Φ
  refine exists_isVacuaIdentification_of_laws E (fun X => ?_) existsUnique_isSectionImage hid
    (fun f g Φ Ψ Ξ => IsSectionImage.comp_of_isSectionImage f g Φ Ψ Ξ) P hP
    (fun f g h hh If Ig hf hg Φ Ψ hΨ => map_unionEquiv P hP f g h hh If Ig hf hg Φ Ψ hΨ)
    (fun X Y Z Φ Ψ hΨ => assoc_unionEquiv P hP X Y Z Φ Ψ hΨ) γ hγ hE
    (fun {S S' T T' p q p₂ q₂ c c₂} G G₂ l l₂ f' f hf Φ Ψ himg μ =>
      isSectionImage_of_isGluedMorphism (E := E) γ hE
        (fun {X m} c Φ h => (hev X.label c).1
          ((Subtype.ext h : vacuumValue D _ c Φ = 0).trans (map_zero _).symm))
        G G₂ l l₂ f' f hf Φ Ψ himg μ)
    (fun {S S' T p q c c'} G G' l w ι hι hG Φ μ Ξ hΞ => ?_)
    (fun {S S' T p q c c'} G G' l w ι hι hG Φ μ Ξ hΞ => ?_)
    hEcomm
    finrank_sectionSpace_empty (fun Q r l x hx => ?_) (fun Q r l x y hxy h => ?_)
  · obtain ⟨m, ⟨c⟩⟩ := exists_pointedCurve X.toMarkedSurface
    exact finiteDimensional_sectionSpace c (hev _ c)
  · obtain ⟨n, d, hd, hp⟩ := PointedCurve.exists_isAdapted G'
    exact glueing_sum_left (E := fun l => E G l) (E' := fun l => E G' l)
      (hE G) hd (hE G' n d hd)
      (PointedCurve.eventually_exists_isPlumbed G' d hd hp)
      (fun c' Φ Φ' h => (hev ((Labeled.mk S' l).sum (Labeled.mk T w)).label c').1 (Subtype.ext h))
      hid (fun h h' => (existsUnique_isSectionImage _ _).unique h h') P hP hG ι hι Φ μ Ξ hΞ
  · obtain ⟨n, d, hd, hp⟩ := PointedCurve.exists_isAdapted G'
    exact glueing_sum_right (E := fun l => E G l) (E' := fun l => E G' l)
      (hE G) hd (hE G' n d hd)
      (PointedCurve.eventually_exists_isPlumbed G' d hd hp)
      (fun c' Φ Φ' h => (hev ((Labeled.mk T w).sum (Labeled.mk S' l)).label c').1 (Subtype.ext h))
      hid (fun h h' => (existsUnique_isSectionImage _ _).unique h h') P hP hG ι hι Φ μ Ξ hΞ
  · obtain ⟨m, ⟨c⟩⟩ := exists_pointedCurve (markedSphere Q r)
    exact finrank_sectionSpace_sphere_one l c (hev _ c) x hx
  · obtain ⟨m, ⟨c⟩⟩ := exists_pointedCurve (markedSphere Q r)
    exact finrank_sectionSpace_sphere_two l c (hev _ c) x y hxy h

end LevelVacua

end
