/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CobordismProgram.Realization.Cells
import Canon.Lemmas.CobordismProgram.SpectrumMaps.HomotopyCategory
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.FurtherNotions.CharacterDual.SpectrumWedge
import Canon.Lemmas.StableHomotopy.Preadditive
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Coproducts in the homotopy category of spectra

The realisation of a wedge of spectra of simplicial sets is a coproduct in the homotopy category
of spectra.  As every spectrum is the realisation of its singular complex there, the homotopy
category has all coproducts, and the sphere spectrum is compact: a loop in the realisation of a
wedge meets finitely many cells, so it lies in a finite sub-wedge.

## Main results

* `FurtherNotions.CharacterDual.isColimitWedge`: the realisation of a wedge is a coproduct.
* `FurtherNotions.CharacterDual.factorsFiniteSums_sphere`: the sphere spectrum is compact.
-/

open CategoryTheory Limits Simplicial Opposite
open CobordismProgram CobordismProgram.CoherentSpectrumMap CobordismProgram.coherentMapsSpace
open SequentialSpectrum Triangulated.CompactThick

noncomputable section

namespace FurtherNotions.CharacterDual

variable {J : Type} (E : J → SSet.Spectrum.{0})

/-- Two maps out of the realisation of a wedge that agree on the summands are equal. -/
theorem wedge_hom_ext {B : HomotopyCategory.{0}} {f g : realisationHo.obj (wedge E) ⟶ B}
    (h : ∀ j, realisationHo.map (wedge.ι j) ≫ f = realisationHo.map (wedge.ι j) ≫ g) : f = g := by
  let Y := ofHo B
  obtain ⟨a, rfl⟩ := (bijective_homotopyMap (wedge E) Y).2 f
  obtain ⟨b, rfl⟩ := (bijective_homotopyMap (wedge E) Y).2 g
  induction a with | mk a =>
  induction b with | mk b =>
  have hK := kanComplex_simplicialStabilisation Y
  have he : ∀ j, Nonempty (SSet.Edge (X := coherentMapsSpace (E j) (simplicialStabilisation.obj Y))
      (source (wedge.ι j) a) (source (wedge.ι j) b)) := fun j => by
    have := coherentMapsSpace.kanComplex hK (E j)
    refine HigherCat.nonempty_edge_of_π₀_mk_eq _ ((bijective_homotopyMap (E j) Y).1 ?_)
    exact (homotopyMap_restriction _ _).trans ((h j).trans (homotopyMap_restriction _ _).symm)
  let s : (coherentMapsSpace (wedge E) (simplicialStabilisation.obj Y)) _⦋1⦌ :=
    wedge.family fun j => (he j).some.edge
  have hs : ∀ j, source (wedge.ι j) s = (he j).some.edge := wedge.source_family _
  refine congrArg homotopyMap (SSet.π₀.sound (SSet.Edge.mk s ?_ ?_))
  · refine wedge.family_ext fun j => Eq.trans ?_ (he j).some.src_eq
    rw [← hs]
    rfl
  · refine wedge.family_ext fun j => Eq.trans ?_ (he j).some.tgt_eq
    rw [← hs]
    rfl

/-- A map out of the realisation of a wedge is given on the summands. -/
theorem exists_wedge_desc {B : HomotopyCategory.{0}} (f : ∀ j, realisationHo.obj (E j) ⟶ B) :
    ∃ g : realisationHo.obj (wedge E) ⟶ B, ∀ j, realisationHo.map (wedge.ι j) ≫ g = f j := by
  choose c hc using fun j => (bijective_homotopyMap (E j) (ofHo B)).2 (f j)
  choose v hv using fun j => SSet.π₀.mk_surjective (c j)
  refine ⟨homotopyMap (SSet.π₀.mk (wedge.family v)), fun j => ?_⟩
  refine (homotopyMap_restriction _ _).symm.trans (Eq.trans ?_ (hc j))
  rw [← hv j]
  exact congrArg (fun w => homotopyMap (SSet.π₀.mk w)) (wedge.source_family v j)

/-- **The realisation of a wedge is a coproduct** in the homotopy category of spectra. -/
def isColimitWedge : IsColimit (Cofan.mk (realisationHo.obj (wedge E))
    fun j => realisationHo.map (wedge.ι (E := E) j)) :=
  Cofan.IsColimit.mk _ (fun t => (exists_wedge_desc E t.inj).choose)
    (fun t => (exists_wedge_desc E t.inj).choose_spec)
    fun t _ h => wedge_hom_ext E fun j =>
      (h j).trans ((exists_wedge_desc E t.inj).choose_spec j).symm

/-- A spectrum is the realisation of its singular complex in the homotopy category. -/
def isoRealisation (B : HomotopyCategory.{0}) :
    realisationHo.obj (singularSpectrum.obj (ofHo B)) ≅ B :=
  Localization.isoOfHom toHomotopyCategory weakEquivalences _
    (weakEquivalences_realisationCounit (ofHo B))

/-- **The homotopy category of spectra has coproducts.** -/
instance : HasCoproducts.{0} HomotopyCategory.{0} := fun J => ⟨fun F => by
  have : HasColimit (Discrete.functor fun j : J =>
      realisationHo.obj (singularSpectrum.obj (ofHo (F.obj ⟨j⟩)))) :=
    ⟨⟨_, isColimitWedge fun j => singularSpectrum.obj (ofHo (F.obj ⟨j⟩))⟩⟩
  exact hasColimit_of_iso (F := Discrete.functor fun j : J =>
    realisationHo.obj (singularSpectrum.obj (ofHo (F.obj ⟨j⟩))))
      (Discrete.natIso fun j => (isoRealisation (F.obj j)).symm)⟩

/-- A simplex of a wedge is kept with finitely many summands. -/
theorem exists_keep_app (n : ℕ) (k : SimplexCategoryᵒᵖ) (q : ((wedge E).X n).obj k) :
    ∃ s : Finset J, ∀ t : Set J, ↑s ⊆ t → ((wedge.keep E t).app n).app k q = q := by
  induction q using wedge.ind with
  | h => exact ⟨∅, fun _ _ => rfl⟩
  | h' j x => exact ⟨{j}, fun t ht => congrArg (fun f : E j ⟶ wedge E => (f.app n).app k x)
      (wedge.ι_keep_of_mem (ht (Finset.mem_coe.2 (Finset.mem_singleton_self j))))⟩

/-- **A loop in the realisation of a wedge** lies in finitely many summands. -/
theorem exists_keep_mapLoop (n : ℕ) {m : ℕ}
    (γ : GenLoop (Fin m) ((spectrumRealisation.obj (wedge E)).space n)
      ((spectrumRealisation.obj (wedge E)).base n)) :
    ∃ s : Finset J, (spectrumRealisation.map (wedge.keep E s)).mapLoop n γ = γ := by
  classical
  have hγ := Realization.finite_cells_of_isCompact (X := (wedge E).X n)
    (isCompact_range γ.1.continuous)
  choose s hs using exists_keep_app E n
  refine ⟨hγ.toFinset.biUnion fun P => s _ P.2.1, GenLoop.ext _ _ fun t => ?_⟩
  change SSet.toTop.map _ (γ t) = γ t
  conv_lhs => rw [← Realization.eval_cell (X := (wedge E).X n) (γ t)]
  refine (SSet.toTop_map_toTopSimplexMap _ _ _).trans (Eq.trans ?_ (Realization.eval_cell _))
  refine congrArg (fun x => SSet.toTopSimplexMap x _) (hs _ _ _ ?_)
  exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem
    (fun P : Σ d, ((wedge E).X n).nonDegenerate d => s _ P.2.1)
    (x := ⟨_, (Realization.cell ((wedge E).X n) (γ t)).simplex⟩)
    (hγ.mem_toFinset.2 ⟨γ t, Set.mem_range_self t, rfl⟩))

/-- A map from the sphere spectrum to the realisation of a wedge lies in finitely many summands. -/
theorem exists_comp_keep
    (φ : HomotopyClasses sphereSpectrum.{0} (spectrumRealisation.obj (wedge E))) :
    ∃ s : Finset J, φ ≫ realisationHo.map (wedge.keep E s) = φ := by
  obtain ⟨n, x, hx⟩ := homotopyGroupOf_surjective _ 0 (sphereHomotopyClassesEquiv _ φ)
  induction x using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨s, hs⟩ := exists_keep_mapLoop E _ γ
    refine ⟨s, (sphereHomotopyClassesEquiv _).injective
      ((sphereHomotopyClassesEquiv_comp φ _).trans ?_)⟩
    rw [← hx]
    exact congrArg (fun γ' => homotopyGroupOf _ 0 n (Quotient.mk _ γ')) hs

/-- The realisation of the zero map is zero in the homotopy category. -/
theorem realisationHo_map_zero (E F : SSet.Spectrum.{0}) :
    realisationHo.map (wedge.zero E F) = 0 := by
  have h : spectrumRealisation.map (wedge.zero E F) = 0 :=
    SequentialSpectrum.hom_ext fun n q => toTop_map_toUnit_base F n q
  exact (congrArg toHomotopyCategory.map h).trans (Functor.map_zero _ _ _)

/-- **The sphere spectrum is compact**: a map from it to a coproduct lies in finitely many
summands. -/
theorem factorsFiniteSums_sphere :
    factorsFiniteSums.{0} HomotopyCategory.{0} (toHomotopyCategory.obj sphereSpectrum) := by
  intro J Y _ f
  let E := fun j => singularSpectrum.obj (ofHo (Y j))
  let e : ∀ j, realisationHo.obj (E j) ≅ Y j := fun j => isoRealisation (Y j)
  obtain ⟨h, hh⟩ := exists_wedge_desc E fun j => (e j).hom ≫ Sigma.ι Y j
  let g : ∐ Y ⟶ realisationHo.obj (wedge E) :=
    Sigma.desc fun j => (e j).inv ≫ realisationHo.map (wedge.ι (E := E) j)
  have hg : g ≫ h = 𝟙 _ := Sigma.hom_ext _ _ fun j => by
    rw [Sigma.ι_desc_assoc, Category.assoc, hh, Iso.inv_hom_id_assoc, Category.comp_id]
  obtain ⟨s, hs⟩ := exists_comp_keep E (f ≫ g)
  refine ⟨s, ?_⟩
  have hr : realisationHo.map (wedge.keep E s) ≫ h = h ≫ sigmaRestrict Y s :=
    wedge_hom_ext E fun j => by
      rw [← Functor.map_comp_assoc, ← Category.assoc _ h, hh j, Category.assoc]
      by_cases hj : j ∈ s
      · rw [wedge.ι_keep_of_mem hj, ι_sigmaRestrict_of_mem Y hj, hh]
      · rw [wedge.ι_keep_of_notMem hj, ι_sigmaRestrict_of_notMem Y hj, realisationHo_map_zero,
          zero_comp, comp_zero]
  calc f ≫ sigmaRestrict Y s = (f ≫ g) ≫ h ≫ sigmaRestrict Y s := by
        rw [Category.assoc, reassoc_of% hg]
    _ = f := by rw [← hr, ← Category.assoc _ _ h, hs, Category.assoc, hg, Category.comp_id]

end FurtherNotions.CharacterDual
