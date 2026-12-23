/-
Resolutions of boundaries by open boundaries, for cells and for moduli spaces at once.
-/
import Canon.Lemmas.CategoryTheory.Twisted.LinkedResolutions
import Canon.Lemmas.FurtherNotions.CircleCap.Detection
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Openings
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.RoofEnds
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.RoofModules

/-!
# Resolutions over cells and moduli spaces

A twisted complex over the roof that resolves a boundary with circles in the cellular category
resolves it in the category of chains on moduli spaces, too.

## Main definitions

* `FurtherNotions.OpenClosedModuli.RoofResolution`: twisted complexes with morphisms to a boundary in
  both categories.

## Main results

* `FurtherNotions.OpenClosedModuli.RoofResolution.isHomologyIso_leftComp`,
  `FurtherNotions.OpenClosedModuli.RoofResolution.isHomologyIso_rightComp`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension ChainDGCategory
  DGSymmetricMonoidalCategory StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open CircleCap CircleCapping

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {b : L}
  {α : OpenClosedBoundary L}

/-- The cells of an opening, as a morphism from the image of an object over the roof. -/
def RoofOpening.cellsHom (O : RoofOpening K d b α) :
    (roofCells K d L).obj (roofObj K d O.source) ⟶ ⟨α⟩ := O.cells

/-- The surfaces of an opening, as a morphism from the image of an object over the roof. -/
def RoofOpening.chainHom (O : RoofOpening K d b α) :
    (roofChains K d L).obj (roofObj K d O.source) ⟶ ⟨α⟩ := O.scalar • O.chain

/-- A twisted complex over the roof with morphisms to `α` in both categories, which extend the
surfaces of an opening. -/
abbrev RoofResolution (O : RoofOpening K d b α) :=
  CommonResolution (TwistedComplexes.extension.{u} (roofCells K d L))
    (TwistedComplexes.extension.{u} (roofChains K d L)) (w := roofObj K d O.source) (a := ⟨α⟩)
    (b := ⟨α⟩) O.cellsHom O.chainHom

theorem RoofOpening.mem_range_cells (O : RoofOpening K d b α) {β : OpenClosed K d L} {g : ⟨α⟩ ⟶ β}
    (h : O.cells ≫ g ∈ LinearMap.range (ChainDGCategory.d ⟨O.source.1⟩ β)) :
    g ∈ LinearMap.range (ChainDGCategory.d ⟨α⟩ β) :=
  (O.isAnnuli.isOpening O.source.2).mem_range (x := g) h

theorem RoofOpening.mem_range_chain (O : RoofOpening K d b α) {β : OpenClosedChains K d L}
    {g : ⟨α⟩ ⟶ β} (hg : ChainDGCategory.d _ _ g = 0)
    (h : (O.scalar • O.chain) ≫ g ∈ LinearMap.range (ChainDGCategory.d ⟨O.source.1⟩ β)) :
    g ∈ LinearMap.range (ChainDGCategory.d ⟨α⟩ β) := by
  have : Nonempty L := ⟨b⟩
  have h' := Submodule.smul_mem _ O.scalar⁻¹ h
  rw [Linear.smul_comp, smul_smul, inv_mul_cancel₀ O.scalar_ne_zero, one_smul] at h'
  exact O.isAnnulusChain.mem_range hg h'

/-- **Morphisms from a resolution.** -/
theorem RoofResolution.isHomologyIso_leftComp {O : RoofOpening K d b α} (S : RoofResolution O)
    (hS : ∃ r, Twisted.HasRank S.obj r)
    (h : ∀ Z : OpenClosed K d L, IsHomologyIso (ChainDGCategory.d _ _) (ChainDGCategory.d _ _)
      (Linear.leftComp K ((TwistedComplexes.inclusion.{u} K _).obj Z) S.fst))
    (Z : OpenClosedChains K d L) :
    IsHomologyIso (ChainDGCategory.d _ _) (ChainDGCategory.d _ _)
      (Linear.leftComp K ((TwistedComplexes.inclusion.{u} K _).obj Z) S.snd) := by
  obtain ⟨β', J, km, kc, hkm, hkc⟩ := exists_isCapChain_isCaps K d Z.boundary b
  refine S.isHomologyIso_leftComp_of_correspond hS O.cells_mem.2 O.smul_chain_mem.2
    (correspond_caps hkm hkc) (h ⟨Z.boundary⟩) (fun g hg => ?_)
    (fun g _ => O.mem_range_cells (g := g)) fun g hg => O.mem_range_chain hg
  obtain ⟨f, e, hf, he, hex, hey⟩ := exists_roof_ends (O.isAnnuli.isOpening O.source.2)
    O.isAnnulusChain hkc hkm hg
  refine ⟨O.scalar⁻¹ • f, e, by rw [map_smul, hf, smul_zero], he, ?_, ?_⟩
  · let a : (⟨O.source.1⟩ : OpenClosed K d L) ⟶ ⟨α⟩ := O.cells
    let k : (⟨Z.boundary⟩ : OpenClosed K d L) ⟶ ⟨β'.1⟩ := kc
    have h' : AreHomologous (R := K) (cellsOf e) ((a ≫ g) ≫ k) := by
      rw [Category.assoc]
      exact hex
    exact h'
  · let a : (⟨O.source.1⟩ : OpenClosedChains K d L) ⟶ ⟨α⟩ := O.chain
    let k : (⟨Z.boundary⟩ : OpenClosedChains K d L) ⟶ ⟨β'.1⟩ := km
    have h' : AreHomologous (R := K) (chainsOf e) (((O.scalar • a) ≫ (O.scalar⁻¹ • f)) ≫ k) := by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ O.scalar_ne_zero, one_smul,
        Category.assoc]
      exact hey
    exact h'

/-- **Morphisms to a resolution.** -/
theorem RoofResolution.isHomologyIso_rightComp {O : RoofOpening K d b α} (S : RoofResolution O)
    (hS : ∃ r, Twisted.HasRank S.obj r)
    (h : ∀ Z : OpenClosed K d L, IsHomologyIso (ChainDGCategory.d _ _) (ChainDGCategory.d _ _)
      (Linear.leftComp K ((TwistedComplexes.inclusion.{u} K _).obj Z) S.fst))
    {W : TwistedComplexes.{u} K (Roof K d L)} (hW : ∃ r, Twisted.HasRank W r)
    (h' : IsHomologyIso (ChainDGCategory.d _ _) (ChainDGCategory.d _ _)
      (Linear.rightComp K ((TwistedComplexes.map (roofCells K d L)).obj W) S.fst)) :
    IsHomologyIso (ChainDGCategory.d _ _) (ChainDGCategory.d _ _)
      (Linear.rightComp K ((TwistedComplexes.map (roofChains K d L)).obj W) S.snd) :=
  S.isHomologyIso_rightComp_of_correspond hS O.cells_mem.2 O.smul_chain_mem.2
    (correspond_caps O.isCapChain O.isCaps) O.d_hom O.cells_comp O.chain_comp
    (isQuasiFullyFaithful_roofCells K d L) (isQuasiFullyFaithful_roofChains K d L) (h ⟨α⟩)
    (fun g _ => O.mem_range_cells (g := g)) hW h'

end FurtherNotions.OpenClosedModuli
