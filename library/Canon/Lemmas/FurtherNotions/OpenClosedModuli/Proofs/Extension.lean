/-
Derived extensions of open theories to the chains on moduli spaces of open–closed surfaces.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Representable
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.ModuliCaps
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.NoLabels
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Theories

/-!
# Derived extensions over the chains on moduli spaces

The inclusion of the chains on the moduli spaces of open surfaces in those of open–closed surfaces
has the same derived push-forwards of theories as the cellular one: both categories have caps with
the same rims.  So derived push-forwards of theories are theories, and homotopy initial.

## Main results

* `FurtherNotions.OpenClosedModuli.OpenClosedChains.isHSplit_homPairing`
* `FurtherNotions.OpenClosedModuli.OpenClosedChains.hasTor_iff`
* `FurtherNotions.OpenClosedModuli.OpenClosedChains.exists_isHomotopyInitial_openInclusion`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension ChainDGCategory
open DGSymmetricMonoidalCategory StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OpenClosedChains

open CircleCapping

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The comparison maps of the inclusion of open surfaces are identities. -/
def openSplitting : Splitting (openInclusion K d L) where
  ν X Y := 𝟙 (⟨X.boundary.1.union Y.boundary.1⟩ : OpenClosedChains K d L)
  ν_mem _ _ := (closedDegZero (R := K) (OpenClosedChains K d L)).id_mem _
  μ_ν _ _ := Category.comp_id _
  ν_μ _ _ := Category.comp_id _

theorem bijective_map_openInclusion (a a' : ModuliChains K d L) :
    Function.Bijective ((openInclusion K d L).map : (a ⟶ a') → _) :=
  Function.bijective_id

variable {K d L}

/-- Without labels there are no surfaces from open boundaries to circles. -/
theorem subsingleton_hom [IsEmpty L] {b : OpenClosedChains K d L} (hb : b.boundary.numClosed ≠ 0)
    (a : ModuliChains K d L) : Subsingleton ((openInclusion K d L).obj a ⟶ b) :=
  subsingleton_surfaceChains a.boundary.2 hb

/-- **The products of morphisms** into objects of `OC^d_Λ` are h-split. -/
theorem isHSplit_homPairing (b b' : OpenClosedChains K d L) :
    (homPairing (openSplitting K d L) b b').IsHSplit := by
  have hi := bijective_map_openInclusion K d L
  obtain hL | ⟨⟨l⟩⟩ := isEmpty_or_nonempty L
  · by_cases hb : b.boundary.numClosed = 0
    · by_cases hb' : b'.boundary.numClosed = 0
      · exact isHSplit_homPairing_obj _ hi ⟨⟨b.boundary, hb⟩⟩ ⟨⟨b'.boundary, hb'⟩⟩
      · exact Pairing.isHSplit_of_subsingleton (.inr (subsingleton_hom hb'))
          (subsingleton_hom fun h => hb' (Nat.add_eq_zero_iff.1 h).2)
    · exact Pairing.isHSplit_of_subsingleton (.inl (subsingleton_hom hb))
        (subsingleton_hom fun h => hb (Nat.add_eq_zero_iff.1 h).1)
  · obtain ⟨β, J, x, y, hx, hy⟩ := exists_isCapChain_isCaps K d b.boundary l
    obtain ⟨β', J', x', y', hx', hy'⟩ := exists_isCapChain_isCaps K d b'.boundary l
    exact StatementNotions.OpenModuli.isHSplit_homPairing (openSplitting K d L) hi hx.isModuliCap
      hx'.isModuliCap (isModuliCap_tensorHom hx hx') (e := ⟨b.boundary⟩) (e' := ⟨b'.boundary⟩)
        (isCellCap_of_isCaps hy) (isCellCap_of_isCaps hy') (isCellCap_tensorHom hy hy')

/-- **Derived push-forwards** of a theory on the chains on moduli spaces have the same homology as
those of its cellular theory. -/
theorem hasTor_iff (b : OpenClosedChains K d L)
    (Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L)) {H : ℤ → ModuleCat.{u} K} :
    HasTor (homFunctor (openInclusion K d L) b) Φ.obj H ↔
      HasTor (homFunctor (ChainFactorization.openInclusion K d L) ⟨b.boundary⟩)
        ((cellularTheory K d L).obj Φ).obj H := by
  have hi := bijective_map_openInclusion K d L
  obtain hL | ⟨⟨l⟩⟩ := isEmpty_or_nonempty L
  · by_cases hb : b.boundary.numClosed = 0
    · exact (hasTor_obj_iff (openSplitting K d L) hi (barFlatResolution K _)
        ⟨⟨b.boundary, hb⟩⟩).trans ((hasHomology_cellularTheory_iff Φ).trans (hasTor_obj_iff
          (DerivedExtension.openSplitting K d L)
            (DerivedExtension.bijective_map_openInclusion K d L) (barFlatResolution K _)
              (openObj K d ⟨b.boundary, hb⟩)).symm)
    · exact hasTor_iff_of_subsingleton (barFlatResolution K _) (barFlatResolution K _)
        (subsingleton_hom hb) fun a => subsingleton_cellChains a.property hb
  · obtain ⟨β, J, x, y, hx, hy⟩ := exists_isCapChain_isCaps K d b.boundary l
    exact hasTor_cellularTheory_iff hi hx.isModuliCap (e := ⟨b.boundary⟩) (isCellCap_of_isCaps hy) Φ

/-- **Homotopy universality of the derived open–closed extension.** -/
theorem exists_isHomotopyInitial_openInclusion
    (Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L)) :
    (∃ (P : LeftModule.{u, u, u, u} K (ModuliChains K d L)) (p : P ⟶ Φ.obj)
      (E : LeftModule.{u, u, u, u} K (OpenClosedChains K d L))
      (η : P ⟶ (restrict (openInclusion K d L)).obj E),
      IsDerivedPushforward (openInclusion K d L) p E η) ∧
    ∀ (P : LeftModule.{u, u, u, u} K (ModuliChains K d L)) (p : P ⟶ Φ.obj)
      (E : LeftModule.{u, u, u, u} K (OpenClosedChains K d L))
      (η : P ⟶ (restrict (openInclusion K d L)).obj E),
      IsDerivedPushforward (openInclusion K d L) p E η →
      ∃ (hP : IsHSplit P) (hE : IsHSplit E) (hp : quasiIso p), quasiIso η ∧
        IsHomotopyInitial (f := openInclusion K d L) (hf := isHSplit_openInclusion K d L)
          (Y := (theoryQuasiIso K (OpenClosedChains K d L)).Q.obj ⟨E, hE⟩)
          ((Localization.isoOfHom (theoryQuasiIso K (ModuliChains K d L)).Q
              (theoryQuasiIso K (ModuliChains K d L))
              (ObjectProperty.homMk p : ⟨P, hP⟩ ⟶ Φ) hp).inv ≫
            (theoryQuasiIso K (ModuliChains K d L)).Q.map (ObjectProperty.homMk η : ⟨P, hP⟩ ⟶
              (restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).obj ⟨E, hE⟩)) :=
  exists_isHomotopyInitial (openSplitting K d L)
    ((isHSplit_homPairing_iff (openSplitting K d L)).1 isHSplit_homPairing)
    (barFlatResolution K (ModuliChains K d L)) (isHSplit_openInclusion K d L)
    (bijective_map_openInclusion K d L) Φ

end FurtherNotions.OpenClosedModuli.OpenClosedChains

end
