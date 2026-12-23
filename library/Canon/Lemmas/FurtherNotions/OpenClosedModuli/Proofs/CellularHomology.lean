/-
The homology of the cellular complexes of open–closed surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Extension

/-!
# Cellular complexes and chains on moduli spaces

Between an open boundary and any other one, with or without circles, the cellular complex of
surfaces has the homology of the moduli space with coefficients in `det^d`.  Both categories have
caps with the same rims, which reduce this to open surfaces, and there it is the comparison of the
two categories of open surfaces.

## Main results

* `FurtherNotions.OpenClosedModuli.nonempty_homology_iso`
-/

open CategoryTheory ChainFactorization ChainFactorization.ClosedSector
open ChainFactorization.DerivedExtension DGSymmetricMonoidalCategory StatementNotions.OpenModuli
open StatementNotions.OpenModuli.OrientedCategory

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open CircleCapping
open SurfaceFamily (orientationTheory isSmooth_orientationTheory)

section Functors

variable {K : Type u} [Field K] {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A]
  [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
  {f : DGSymmetricMonoidalFunctor K A B} {H : ℤ → ModuleCat.{u} K}

/-- Quasi-isomorphic contravariant functors have the same homology. -/
theorem hasHomology_iff_of_hom {X : ContravariantFunctor.{u, u, u, u} K A}
    {Y : ContravariantFunctor.{u, u, u, u} K B} (r : ContravariantFunctor.Hom X (precomp f Y))
    {a : A} (hr : IsHomologyIso (X.d a) (Y.d (f.obj a)) (r.app a)) :
    HasHomology X.toComplexFamily a H ↔ HasHomology Y.toComplexFamily (f.obj a) H :=
  ⟨fun h => h.map r.app_mem hr, fun h => h.comap r.app_mem hr⟩

/-- Quasi-isomorphisms on complexes of morphisms keep their homology. -/
theorem hasHomology_iff_of_isQuasiFullyFaithful (hf : IsQuasiFullyFaithful f) (a b : A) :
    HasHomology (homFunctor (.id K A) b).toComplexFamily a H ↔
      HasHomology (homFunctor f (f.obj b)).toComplexFamily a H :=
  ⟨fun h => h.map (f.map_mem ·) (hf a b), fun h => h.comap (f.map_mem ·) (hf a b)⟩

/-- Bijections on complexes of morphisms keep their homology. -/
theorem hasHomology_iff_of_bijective
    (hf : ∀ a b : A, Function.Bijective (f.map : (a ⟶ b) → _)) (a b : A) :
    HasHomology (homFunctor (.id K A) b).toComplexFamily a H ↔
      HasHomology (homFunctor f (f.obj b)).toComplexFamily a H :=
  hasHomology_iff_of_isQuasiFullyFaithful
    (fun a b => .of_bijective (LinearMap.ext fun _ => f.map_d _) (hf a b)) a b

end Functors

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {β : OpenBoundary L}
  {J : Set (Fin β.1.numOpen)} {k : ℤ} {H : ℤ → ModuleCat.{u} K}

/-- The morphisms to objects that have caps with the same rims have the same homology in the
cellular category and in that of chains on moduli spaces. -/
theorem hasHomology_hom_iff_of_isCap {b : OpenClosedChains K d L} {e : OpenClosed K d L}
    {α : b ⟶ (OpenClosedChains.openInclusion K d L).obj ⟨β⟩} (h : IsModuliCap J k α)
    {ε : e ⟶ (openInclusion K d L).obj (openObj K d β)} (g : IsCellCap J k ε)
    (a : OpenBoundary L) :
    HasHomology (homFunctor (OpenClosedChains.openInclusion K d L) b).toComplexFamily ⟨a⟩ H ↔
      HasHomology (homFunctor (openInclusion K d L) e).toComplexFamily (openObj K d a) H := by
  let T := orientationTheory L
  obtain ⟨r, -, hr⟩ := h.exists_hom (OpenClosedChains.bijective_map_openInclusion K d L)
    (ChainDGCategory.id_mem _)
  obtain ⟨s, -, hs⟩ := g.exists_hom (bijective_map_openInclusion K d L) (ChainDGCategory.id_mem _)
  have key {S S' : StatementNotions.OpenModuli.OrientedCategory L} {F : S.Hom S'} {I : S.Sieve β}
      {I' : S'.Sieve β} (hF : IsQuasiFullyFaithful (F.chainFunctor K d))
      (h : ∀ {α : OpenBoundary L} {n : ℕ} σ,
        (I'.part α).mem ((F.map α β).toFun n σ) ↔ (I.part α).mem σ) :=
    hasHomology_iff_of_hom (H := H) (a := ⟨a⟩) (shiftOver (Sieve.map F h) k)
      (isHomologyIso_smul (Sieve.isHomologyIso_map F hF h ⟨a⟩) k)
  have h₁ := key ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
    bijective_classMap_orientedFamilyMap) (orientedFamilyMap_mem_iff J)
  have h₂ := key (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d)
    (flaggedSurfacesToSurfaces_mem_iff T J)
  have h₃ := key (isQuasiFullyFaithful_flaggedSurfacesToFlags d)
    (flaggedSurfacesToFlags_mem_iff T J)
  exact (hasHomology_iff_of_hom r (hr ⟨a⟩)).trans (h₁.symm.trans (h₂.symm.trans (h₃.trans
    (hasHomology_iff_of_hom s (hs (openObj K d a))).symm)))

variable (K d)

/-- Between open boundaries the cellular complexes and the chains on moduli spaces have the same
homology. -/
theorem hasHomology_hom_iff_of_open (a b : OpenBoundary L) :
    HasHomology (homFunctor (OpenClosedChains.openInclusion K d L) ⟨b.1⟩).toComplexFamily ⟨a⟩ H ↔
      HasHomology (homFunctor (openInclusion K d L) ⟨b.1⟩).toComplexFamily (openObj K d a) H := by
  have h₁ := hasHomology_iff_of_isQuasiFullyFaithful (H := H)
    (ModuliChains.isQuasiFullyFaithful_toClasses K d L) ⟨a⟩ ⟨b⟩
  have h₂ := hasHomology_iff_of_isQuasiFullyFaithful (H := H)
    ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective (K := K) (d := d)
      bijective_classMap_orientedFamilyMap) ⟨a⟩ ⟨b⟩
  have h₃ := hasHomology_iff_of_isQuasiFullyFaithful (H := H)
    (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (K := K) (isSmooth_orientationTheory L) d)
      ⟨a⟩ ⟨b⟩
  have h₄ := hasHomology_iff_of_isQuasiFullyFaithful (H := H)
    (isQuasiFullyFaithful_flaggedSurfacesToFlags (K := K) (L := L) d) ⟨a⟩ ⟨b⟩
  have h₅ := hasHomology_iff_of_isQuasiFullyFaithful (H := H)
    (isQuasiFullyFaithful_discSystem (K := K) (d := d)) (openObj K d a) (openObj K d b)
  exact (hasHomology_iff_of_bijective (OpenClosedChains.bijective_map_openInclusion K d L) ⟨a⟩
    ⟨b⟩).symm.trans (h₁.trans (h₂.symm.trans (h₃.symm.trans (h₄.trans (h₅.symm.trans
      (hasHomology_iff_of_bijective (bijective_map_openInclusion K d L) (openObj K d a)
        (openObj K d b)))))))

/-- Between an open boundary and any other one the cellular complexes and the chains on moduli
spaces have the same homology. -/
theorem hasHomology_hom_iff (a : OpenBoundary L) (b : OpenClosedBoundary L) :
    HasHomology (homFunctor (OpenClosedChains.openInclusion K d L) ⟨b⟩).toComplexFamily ⟨a⟩ H ↔
      HasHomology (homFunctor (openInclusion K d L) ⟨b⟩).toComplexFamily (openObj K d a) H := by
  obtain hL | ⟨⟨l⟩⟩ := isEmpty_or_nonempty L
  · by_cases hb : b.numClosed = 0
    · exact hasHomology_hom_iff_of_open K d a ⟨b, hb⟩
    · have h₁ := subsingleton_surfaceChains (K := K) (d := d) a.2 hb
      have h₂ := subsingleton_cellChains (R := K) (d := d) a.2 hb
      have hq : IsHomologyIso ((homFunctor (OpenClosedChains.openInclusion K d L) ⟨b⟩).d ⟨a⟩)
          ((homFunctor (openInclusion K d L) ⟨b⟩).d (openObj K d a)) 0 :=
        .of_bijective (LinearMap.ext fun _ => h₂.elim _ _)
          ⟨fun _ _ _ => h₁.elim _ _, fun _ => ⟨0, h₂.elim _ _⟩⟩
      exact ⟨fun h => h.map (fun _ => zero_mem _) hq, fun h => h.comap (fun _ => zero_mem _) hq⟩
  · obtain ⟨β, J, x, y, hx, hy⟩ := exists_isCapChain_isCaps K d b l
    exact hasHomology_hom_iff_of_isCap (b := ⟨b⟩) (e := ⟨b⟩) hx.isModuliCap
      (isCellCap_of_isCaps hy) a

/-- **The cellular complexes compute the homology of the moduli spaces** of surfaces from an open
boundary to any other one, with coefficients in `det^d`. -/
theorem nonempty_homology_iso (a : OpenBoundary L) (b : OpenClosedBoundary L) (n : ℤ) :
    Nonempty (homology (CellChains K d L) (a.1, b) n ≅
      homology (moduliComplex K a.1 b) (det K d a.1 b) n) :=
  ((hasHomology_hom_iff K d a b).1 (hasHomology_homology _ _)).nonempty_homology_iso n

end FurtherNotions.OpenClosedModuli
