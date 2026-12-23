import Canon.ClassicalLanglands.MapOver
import Canon.Lemmas.AlgebraicGeometry.AffineDescent
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.MainEquivalence.Isogeny.IntegralLifting
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Maps of torsors of finite groups extend over normal bases

Torsors of a finite group are finite over their base.  So over a base that is its own normalisation
in a part, maps of torsors on the part extend uniquely.

## Main results

* `AlgebraicGeometry.SchemeTorsor.hom_ext_of_normal`
* `AlgebraicGeometry.SchemeTorsor.exists_mapOver_of_normal`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Y₀ : Over B}

set_option backward.isDefEq.respectTransparency.types false in
/-- A property of the group holds for the projections of its torsors if it descends along flat
covers. -/
theorem proj_of_descendsAlong {W : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
    [W.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hG : W G.hom)
    (P : SchemeTorsor G Y) : W P.proj.left := by
  have h : W (fst P.tot G).left := by
    rw [Over.fst_left]
    exact MorphismProperty.pullback_fst _ _ hG
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (P.isPullback.map (Over.forget B)).flip
    ⟨⟨P.surjective, P.flat⟩, P.locallyOfFinitePresentation⟩ h

set_option backward.isDefEq.respectTransparency.types false in
/-- Torsors under integral groups are integral. -/
theorem isIntegralHom_proj [IsIntegralHom G.hom] (P : SchemeTorsor G Y) :
    IsIntegralHom P.proj.left :=
  IsIntegralHom.iff_universallyClosed_and_isAffineHom.2
    ⟨P.proj_of_descendsAlong (W := @UniversallyClosed) inferInstance,
      P.proj_of_descendsAlong (W := @IsAffineHom) inferInstance⟩

variable [IsIntegralHom G.hom] [Smooth G.hom] {j : Y' ⟶ Y} [QuasiCompact j.left]
  [QuasiSeparated j.left] [IsIso (Scheme.Hom.fromNormalization j.left)] {E : SchemeTorsor G Y'}
  {P : SchemeTorsor G Y} (e : MapOver j E P) {T : SchemeTorsor G Y₀}

include e

set_option backward.isDefEq.respectTransparency.types false in
/-- Over a normal base two maps of torsors that agree on the part agree. -/
theorem hom_ext_of_normal {l l' : P.tot ⟶ T.tot} (h : e.hom ≫ l = e.hom ≫ l')
    (h' : l ≫ T.proj = l' ≫ T.proj) : l = l' :=
  (existsUnique_lift_of_isPullback_over e.isPullback.flip
    (P.proj_of_descendsAlong (W := @Smooth) inferInstance) T.isIntegralHom_proj
    (t := e.hom ≫ l) (s := l ≫ T.proj) (Category.assoc _ _ _)).unique ⟨rfl, rfl⟩ ⟨h.symm, h'.symm⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- **Over a normal base maps of torsors extend.** -/
theorem exists_mapOver_of_normal {f : Y ⟶ Y₀} {f' : Y' ⟶ Y₀} (e' : MapOver f' E T)
    (hf : j ≫ f = f') : ∃ n : MapOver f P T, e.hom ≫ n.hom = e'.hom := by
  have hP : Smooth P.proj.left := P.proj_of_descendsAlong (W := @Smooth) inferInstance
  obtain ⟨n, ⟨h₁, h₂⟩, -⟩ := existsUnique_lift_of_isPullback_over e.isPullback.flip hP
    T.isIntegralHom_proj (t := e'.hom) (s := P.proj ≫ f)
    (by rw [e'.isPullback.w, ← hf, reassoc_of% e.isPullback.w])
  have hn : P.act ≫ n = lift (fst P.tot G ≫ n) (snd P.tot G) ≫ T.act := by
    have hG : Smooth (fst P.tot G ≫ P.proj).left := by
      rw [Over.comp_left, Over.fst_left]
      exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.pullback_fst _ _ ‹Smooth G.hom›) hP
    refine (existsUnique_lift_of_isPullback_over
      ((isPullback_map_fst e.hom G).paste_vert e.isPullback).flip hG T.isIntegralHom_proj
      (t := E.act ≫ e'.hom) (s := P.act ≫ P.proj ≫ f) ?_).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [Category.assoc, e'.isPullback.w, ← hf, ← reassoc_of% e.isPullback.w,
        reassoc_of% e.act_hom]
    · rw [← reassoc_of% e.act_hom, h₁]
    · rw [Category.assoc, h₂]
    · rw [e'.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, h₁]
    · rw [Category.assoc, T.act_proj, lift_fst_assoc, Category.assoc, h₂, reassoc_of% P.act_proj]
  exact ⟨⟨n, isPullback_of_equivariant n h₂ hn, hn⟩, h₁⟩

end AlgebraicGeometry.SchemeTorsor

end
