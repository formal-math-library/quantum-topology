/-
Maps between resolutions of a bigon that keep the colours outside.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.BigonColours
import Canon.Lemmas.FoamCategories.Reidemeister.SecondThin
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.BigonTwin

/-!
# Maps that keep the colours off a bigon

Where both crossings of a parallel bigon are smoothed, or one of them, a colouring is known from
outside the bigon.  So a map between two such resolutions that joins only colourings which agree off
the bigon is zero as soon as it is so after the step down, or before the step up.

* `FoamCat.KeepsOff`: maps that join only colourings which agree off the bigon.
* `FoamCat.eq_zero_of_fallMap_comp`, `FoamCat.eq_zero_of_comp_riseMap`: **such a map is zero if it
  is so with a step.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FloerLinks FloerLinks.Sweep
open FloerLinks.RootValue FloerLinks.Monochrome KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

section Entries

variable {D D' : DrawnDiagram} {r : D.State} {r' : D'.State}

/-- The entries of the map of a foam in a slab are those of its colour matrix. -/
theorem mapEntries_slabFoam (W : SlabFoam (D.resolution r) (D'.resolution r')) :
    mapEntries (W.map (D.isDualWeb_resolution N r) (D'.isDualWeb_resolution N r')) =
      fun γ γ' => SlabFoam.colourMatrix N W γ.1 γ'.1 :=
  mapEntries_eq fun v γ' => by
    obtain ⟨x, rfl⟩ := classOfVector_surjective v
    rw [SlabFoam.map_classOfVector, stateVector_classOfVector, stateVector_classOfVector]
    show Matrix.vecMul x.1 (SlabFoam.colourMatrix N W) γ'.1 = _
    rw [Matrix.vecMul, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ ((D.resolution r).colourings N)) fun γ _ hγ => ?_]
    · exact (Finset.sum_coe_sort ((D.resolution r).colourings N)
        fun γ => x.1 γ * SlabFoam.colourMatrix N W γ γ'.1).symm
    · classical
      rw [eq_zero_of_mem_colourLattice x.2 fun h =>
        hγ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), zero_mul]

end Entries

section Local

variable {D : DrawnDiagram} {A B c c' : Fin D.numCrossings} {s s' s'' t r ra : D.State}

/-- The map has entries only at colourings that agree off the bigon. -/
def KeepsOff (A B : Fin D.numCrossings) (φ : StateSpace N ℤ (D.resolution s) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D.resolution s')) : Prop :=
  ∀ γ γ', mapEntries φ γ γ' ≠ 0 → Set.EqOn (pigments (⟨s, γ⟩ : Coloured N D))
    (pigments (⟨s', γ'⟩ : Coloured N D)) (D.bigonLocal A B)ᶜ

/-- So has a composite. -/
theorem KeepsOff.comp {φ : StateSpace N ℤ (D.resolution s) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D.resolution s')} {ψ : StateSpace N ℤ (D.resolution s') →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D.resolution s'')} (hψ : KeepsOff A B ψ) (hφ : KeepsOff A B φ) :
    KeepsOff A B (ψ ∘ₗ φ) := fun γ γ'' h => by
  rw [mapEntries_comp, Matrix.mul_apply] at h
  obtain ⟨γ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hφ γ γ' (left_ne_zero_of_mul h)).trans (hψ γ' γ'' (right_ne_zero_of_mul h))

/-- The map of a foam in a slab that keeps the outside does. -/
theorem keepsOff_of_keepsOutside {W : SlabFoam (D.resolution s) (D.resolution s')}
    (hW : KeepsOutside A B W N) :
    KeepsOff A B (W.map (D.isDualWeb_resolution N s) (D.isDualWeb_resolution N s')) :=
  fun γ γ' h => by
    rw [mapEntries_slabFoam] at h
    have e := (hW γ.1 γ'.1 h).2.2
    rwa [webColour_pieceThickness, webColour_pieceThickness] at e

/-- The steps at the bigon do. -/
theorem keepsOff_step (hD : ∀ e, D.colour e = 1) (hcc : c = A ∨ c = B)
    (hne : ∀ d, d ≠ c → s' d = s d) (hc : (s' c : ℕ) = s c + 1) :
    KeepsOff A B (riseMap N hne hc) ∧ KeepsOff A B (fallMap N hne hc) := by
  obtain ⟨up, down⟩ := keepsOutside_membrane (N := N) hD hcc hne hc
  rw [riseMap, fallMap,
    ← SlabFoam.map_toSlab (D.isDualWeb_resolution N s) (D.isDualWeb_resolution N s'),
    ← SlabFoam.map_toSlab (D.isDualWeb_resolution N s') (D.isDualWeb_resolution N s)]
  exact ⟨keepsOff_of_keepsOutside up, keepsOff_of_keepsOutside down⟩

variable (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
  (hA : (t A : ℕ) = 1) (hB : (t B : ℕ) = 1) (hcc : c = A ∨ c = B)
  (hcc' : c' = A ∨ c' = B) (hcd : c ≠ c')
  (hne : ∀ d, d ≠ c → t d = ra d) (hc : (t c : ℕ) = ra c + 1)
  (hs : ∀ d, d ≠ c' → ra d = r d) (vs : (ra c' : ℕ) = r c' + 1)

include h hD hA hB hcc hcc' hcd hne hc in
/-- **The step down loses nothing** of a map from both crossings smoothed that keeps the outside. -/
theorem eq_zero_of_fallMap_comp {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D.resolution ra)} (hφ : KeepsOff A B φ)
    (e : fallMap N hs vs ∘ₗ φ = 0) : φ = 0 := by
  classical
  refine mapEntries_injective fun γ δ => ?_
  rw [mapEntries_zero, Matrix.zero_apply]
  by_contra hγδ
  have he := hφ γ δ hγδ
  have kγ := (Finset.mem_filter.1 γ.2).2
  have kδ := (Finset.mem_filter.1 δ.2).2
  have hM := (step_ne_zero (N := N) h hD hA hB hcc hcc' hcd hne hc hs vs kγ kδ
    (by rwa [webColour_pieceThickness, webColour_pieceThickness])).2
  have key := congrFun (congrFun (congrArg mapEntries e) γ) γ
  rw [mapEntries_comp, mapEntries_zero, Matrix.mul_apply, Finset.sum_eq_single δ
    (fun δ' _ hδ' => ?_) fun hn => absurd (Finset.mem_univ _) hn, fallMap,
    ← SlabFoam.map_toSlab (D.isDualWeb_resolution N ra) (D.isDualWeb_resolution N r),
    mapEntries_slabFoam] at key
  · exact mul_ne_zero hγδ hM key
  · refine mul_eq_zero_of_left (by_contra fun h0 => hδ' (Subtype.ext ?_)) _
    refine eq_of_one_smooth h hD hA hB hcc hne hc (Finset.mem_filter.1 δ'.2).2 kδ ?_
    rw [webColour_pieceThickness, webColour_pieceThickness]
    exact (hφ γ δ' h0).symm.trans he

include h hD hA hB hcc hcc' hcd hne hc in
/-- **Maps to both crossings smoothed** that keep the outside are known on what comes up there. -/
theorem eq_zero_of_comp_riseMap {φ : StateSpace N ℤ (D.resolution ra) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D.resolution r)} (hφ : KeepsOff A B φ)
    (e : φ ∘ₗ riseMap N hs vs = 0) : φ = 0 := by
  classical
  refine mapEntries_injective fun δ γ => ?_
  rw [mapEntries_zero, Matrix.zero_apply]
  by_contra hγδ
  have he := hφ δ γ hγδ
  have kγ := (Finset.mem_filter.1 γ.2).2
  have kδ := (Finset.mem_filter.1 δ.2).2
  have hM := (step_ne_zero (N := N) h hD hA hB hcc hcc' hcd hne hc hs vs kγ kδ
    (by rw [webColour_pieceThickness, webColour_pieceThickness]; exact he.symm)).1
  have key := congrFun (congrFun (congrArg mapEntries e) γ) γ
  rw [mapEntries_comp, mapEntries_zero, Matrix.mul_apply, Finset.sum_eq_single δ
    (fun δ' _ hδ' => ?_) fun hn => absurd (Finset.mem_univ _) hn, riseMap,
    ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N ra),
    mapEntries_slabFoam] at key
  · exact mul_ne_zero hM hγδ key
  · refine mul_eq_zero_of_right _ (by_contra fun h0 => hδ' (Subtype.ext ?_))
    refine eq_of_one_smooth h hD hA hB hcc hne hc (Finset.mem_filter.1 δ'.2).2 kδ ?_
    rw [webColour_pieceThickness, webColour_pieceThickness]
    exact (hφ δ' γ h0).trans he.symm

end Local

end FoamCat
