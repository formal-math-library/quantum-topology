/-
The gluing map of a twice cut surface is the value of a composite of cobordisms.
-/
import Canon.DefectTQFT.FRS.GluingMap
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DGGPR.Operations.Union

/-!
# The gluing map of a twice cut surface is the value of a composite of cobordisms

A filling `B` of the surface `H` gives a cobordism from `S` to `S ⊔ H`: the surface `S` is read as
`S ⊔ ∅`, and the identity cylinder of `S` is put beside `B`.  Followed by the two cobordisms of a
twice cut surface it has the gluing map as its value.

## Main results

* `FurtherNotions.FRSGluing.exists_isGluing_filling`: the cobordism from `S` to `S ⊔ H` exists.
* `FurtherNotions.FRSGluing.map_filling`: its value.
* `FurtherNotions.FRSGluing.exists_composite`, `FurtherNotions.FRSGluing.map_composite`: the composite of a
  twice cut surface and a filling of its spheres exists, and its value is the gluing map.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT
open DefectTQFT.RoundSphere (S2)
open FurtherTheory.FRSGluing
open scoped Manifold ContDiff

noncomputable section

universe w w' v u

namespace FurtherNotions.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C}

/-- The surface `S` is read as `S ⊔ ∅`, and the identity cylinder of `S` is put beside a filling of
`H`. -/
theorem exists_isGluing_filling (S : DecoratedSurface C)
    (B : DecoratedCobordism DecoratedSurface.empty H) :
    ∃ (L : DecoratedCobordism S (S.sum DecoratedSurface.empty)) (I : DecoratedCobordism S S)
      (F : DecoratedCobordism (S.sum DecoratedSurface.empty) (S.sum H))
      (G : DecoratedCobordism S (S.sum H)),
      L.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface).symm ∧
      I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) ∧ I.IsDisjointUnion B F ∧
      L.IsGluing F G := by
  obtain ⟨L, -, hL⟩ :=
    DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty (S := S)).symm
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  obtain ⟨F, -, hF⟩ := DecoratedCobordism.exists_isDisjointUnion I B
  obtain ⟨G, hG⟩ := DecoratedCobordism.exists_isGluing L F
  exact ⟨L, I, F, G, hL, hI, hF, hG⟩

section Functor

variable {V : Type w} [Category.{w'} V] [MonoidalCategory V] [BraidedCategory V]
  {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ V ≅ obj DecoratedSurface.empty}

/-- Reading `S` as `S ⊔ ∅` has the inverse of the right unit constraint as its value. -/
theorem map_sumEmpty_symm (hZ : IsGraphFunctor obj map μ ε)
    {L : DecoratedCobordism S (S.sum DecoratedSurface.empty)}
    (hL : L.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface).symm) :
    map L = (ρ_ (obj S)).inv ≫ (obj S ◁ ε.hom) ≫ (μ S DecoratedSurface.empty).hom := by
  obtain ⟨R, -, hR⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty (S := S))
  obtain ⟨I, -, hI⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl (S.sum DecoratedSurface.empty)
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing R L
  have h : X.IsDiffeomorphic I := DecoratedCobordism.IsMappingCylinder.isDiffeomorphic_gluing hR
    (h := (SurfaceIso.sumEmpty (S := S)).symm) hL hX (by rwa [SurfaceIso.trans_symm])
  have key : map R ≫ map L = 𝟙 _ := by
    rw [← hZ.map_comp R L X hX, hZ.map_congr X I h, hZ.map_id _ I hI]
  rw [Iso.eq_inv_comp, hZ.right_unitality S R hR, Category.assoc, Category.assoc, key,
    Category.comp_id]

/-- The value of the cobordism from `S` to `S ⊔ H` that belongs to a filling of `H`. -/
theorem map_filling (hZ : IsGraphFunctor obj map μ ε)
    {B : DecoratedCobordism DecoratedSurface.empty H}
    {L : DecoratedCobordism S (S.sum DecoratedSurface.empty)}
    (hL : L.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface).symm)
    {I : DecoratedCobordism S S} (hI : I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _))
    {F : DecoratedCobordism (S.sum DecoratedSurface.empty) (S.sum H)} (hF : I.IsDisjointUnion B F)
    {G : DecoratedCobordism S (S.sum H)} (hG : L.IsGluing F G) :
    map G = (ρ_ (obj S)).inv ≫ (obj S ◁ (ε.hom ≫ map B)) ≫ (μ S H).hom := by
  have h := hZ.μ_natural I B F hF
  rw [hZ.map_id S I hI, id_tensorHom] at h
  rw [hZ.map_comp L F G hG, map_sumEmpty_symm hZ hL, Category.assoc, Category.assoc, ← h,
    whiskerLeft_comp, Category.assoc]

end Functor

section TwiceCut

variable {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}

/-- **The composite of a twice cut surface and a filling of its spheres exists.** -/
theorem exists_composite (T : TwiceCut E f ε U U' S H)
    (B : DecoratedCobordism DecoratedSurface.empty H) :
    ∃ (L : DecoratedCobordism S (S.sum DecoratedSurface.empty)) (I : DecoratedCobordism S S)
      (F : DecoratedCobordism (S.sum DecoratedSurface.empty) (S.sum H))
      (G : DecoratedCobordism S (S.sum H)) (M : DecoratedCobordism (S.sum H) E)
      (N : DecoratedCobordism S E),
      L.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface).symm ∧
      I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) ∧ I.IsDisjointUnion B F ∧
      L.IsGluing F G ∧ T.second.cobordism.IsGluing T.first.cobordism M ∧ G.IsGluing M N := by
  obtain ⟨L, I, F, G, hL, hI, hF, hG⟩ := exists_isGluing_filling S B
  obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isGluing T.second.cobordism T.first.cobordism
  obtain ⟨N, hN⟩ := DecoratedCobordism.exists_isGluing G M
  exact ⟨L, I, F, G, M, N, hL, hI, hF, hG, hM, hN⟩

variable {k : Type v} [Field k] [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {d : k} (Z : RTTheory k θ d)

/-- **The gluing map of a twice cut surface is the value of the composite** of its two cobordisms
and the filling of its spheres. -/
theorem map_composite (T : TwiceCut E f ε U U' S H)
    {B : DecoratedCobordism DecoratedSurface.empty H}
    {L : DecoratedCobordism S (S.sum DecoratedSurface.empty)}
    (hL : L.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface).symm)
    {I : DecoratedCobordism S S} (hI : I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _))
    {F : DecoratedCobordism (S.sum DecoratedSurface.empty) (S.sum H)} (hF : I.IsDisjointUnion B F)
    {G : DecoratedCobordism S (S.sum H)} (hG : L.IsGluing F G)
    {M : DecoratedCobordism (S.sum H) E}
    (hM : T.second.cobordism.IsGluing T.first.cobordism M) {N : DecoratedCobordism S E}
    (hN : G.IsGluing M N) : Z.map N = T.gluingMap Z B := by
  have h₁ : Z.map N = Z.map G ≫ Z.map M := Z.isGraphTQFT.1.map_comp G M N hN
  have h₂ : Z.map M = Z.map T.second.cobordism ≫ Z.map T.first.cobordism :=
    Z.isGraphTQFT.1.map_comp _ _ M hM
  have h₃ : Z.map G = (ρ_ (Z.obj S)).inv ≫ (Z.obj S ◁ (Z.unit.hom ≫ Z.map B)) ≫ (Z.μ S H).hom :=
    map_filling Z.isGraphTQFT.1 hL hI hF hG
  rw [h₁, h₂, h₃, TwiceCut.gluingMap, Category.assoc, Category.assoc]

end TwiceCut

end FurtherNotions.FRSGluing

end
