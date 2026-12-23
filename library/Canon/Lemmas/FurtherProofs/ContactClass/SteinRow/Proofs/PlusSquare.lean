/-
Lemmas only: the signed plus complex of an admissible diagram.
-/
import Canon.Lemmas.FloerTheory.ContactClass.Proofs.SubordinateReduction

/-!
# The signed plus complex of an admissible diagram

On a weakly admissible diagram the discs of each multiplicity between generators of one
structure are finitely many at a regular path, and the signs of the composable pairs of one
multiplicity cancel.  So the differential of `CF⁺` over the integers squares to zero (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Section 4.2).
It is enough that the domains between generators of the structure are an antichain.

## Main results

* `FurtherProofs.ContactClass.signedCoefficients_eq_weightCount`: sums over discs.
* `FurtherProofs.ContactClass.levelDifferential_plus_comp_self`: square zero.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- The coefficients of the signed differential between generators in `G`. -/
abbrev signedCoefficients (or : D.Orientations) (J : D.StructurePath) (G : Set D.Generator) :
    G → G → ℤ → ℤ := fun x y =>
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
    (fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O)

/-- The sums of the signs of the discs of each multiplicity. -/
abbrev signedSums (or : D.Orientations) (J : D.StructurePath) (G : Set D.Generator) :
    G → G → ℤ → ℤ := fun x y =>
  DiscLevels.weightCount (fun _ _ s : _ => s.1.1)
    (fun a b (s : Disc D.lower D.upper J a b) =>
      CoherentOrientation.diskSign or (x := a) (y := b) J s.1.1 s.2.1) D.basepoint x.1 y.1

section Antichain

variable {G : Set D.Generator} {hd : 0 < D.genus + 1 - 1} {J : D.StructurePath}

/-- A disc has no negative multiplicity at the basepoint. -/
theorem multiplicity_nonneg (hJ : IsRegular D hd J) {x y : D.Generator}
    (s : Disc D.lower D.upper J x y) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint s.1.1 n) :
    0 ≤ n := by
  obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := s
  exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ.1 hu
    ((pointed D hd).w_notMem (0 : Fin 1)) hn

/-- **The coefficients are sums over discs** where the domains are an antichain. -/
theorem signedCoefficients_eq_weightCount (hJ : IsRegular D hd J)
    (hanti : FlavourLevels.HasDomainAntichain (pointed D hd) G) (or : D.Orientations) :
    (∀ x ∈ G, ∀ y ∈ G, ∀ n,
      Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n)) ∧
    signedCoefficients or J G = signedSums or J G := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hfin : ∀ x ∈ G, ∀ y ∈ G, ∀ n,
      Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n) := fun x hx y hy n =>
    (data D hd).finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 rfl (0 : Fin 1) hw
      hanti hx hy n
  exact ⟨hfin, funext fun x => funext fun y => funext fun n =>
    integralHomology_count_eq_weightCount or J (fun _ _ s _ => multiplicity_nonneg hJ s)
      ((pointed D hd).w_notMem (0 : Fin 1)) (hfin x.1 x.2 y.1 y.2 n)⟩

variable [CompactSpace Y]

/-- The signed differential of the plus complex squares to zero where the domains between the
generators of a structure are an antichain. -/
theorem levelDifferential_plus_comp_self_of_antichain {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (hJ : IsRegular D hd J)
    (hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators t))
    (or : D.Orientations) :
    levelDifferential (signedCoefficients or J (D.spinGenerators t)) Flavour.plus.levels ∘ₗ
      levelDifferential (signedCoefficients or J (D.spinGenerators t)) Flavour.plus.levels =
        0 := by
  classical
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hclosed : ∀ x y : D.Generator, x ∈ D.spinGenerators t →
      Nonempty (Cls D.lower D.upper x y) → y ∈ D.spinGenerators t :=
    fun x y hx hc => (SpinClass.mem_spinGenerators_iff_joined D hx).2 hc
  obtain ⟨hfin, heq⟩ := signedCoefficients_eq_weightCount hJ hanti or
  have hnn : ∀ (x y : D.Generator) (s : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint s.1.1 n → 0 ≤ n :=
    fun _ _ s _ => multiplicity_nonneg hJ s
  obtain ⟨c, hc⟩ : ∃ c, c = signedSums or J (D.spinGenerators t) := ⟨_, rfl⟩
  have hneg : ∀ x y n, n < 0 → c x y n = 0 := fun x y n hn =>
    hc ▸ DiscLevels.weightCount_of_neg hnn x.1 y.1 hn
  have hconv : FlavourLevels.convolve c c = fun _ _ _ => 0 :=
    funext fun x => funext fun z => funext fun n => by
      have := DiscLevels.finite_pairs (A := Disc D.lower D.upper J)
        (B := Disc D.lower D.upper J) (f := fun _ _ s => s.1.1) (g := fun _ _ s => s.1.1) hz hnn
        hnn hclosed hfin hfin x.2 z.2 n
      rw [hc, DiscLevels.convolve_weightCount hz hnn hnn hclosed hfin hfin x z n]
      exact FloerTheory.CorrectionTerm.finsum_composable_eq_zero hJ or
  have hsum : FlavourLevels.IsSummable c Flavour.plus.levels :=
    (FlavourLevels.isSummable_hat_plus hneg).2
  have := FlavourLevels.ordConnected_levels Flavour.plus
  have hcomp := FlavourLevels.levelMap_comp hneg hneg hsum hsum
    (by rw [hconv]; intro x y i _; simp)
  rw [heq, ← hc, AnalyticBridge.levelDifferential_eq_levelMap]
  refine hcomp.trans (LinearMap.ext fun v => Finsupp.ext fun p => ?_)
  rw [hconv, FlavourLevels.levelMap_apply (fun x y i _ => by simp)]
  simp

end Antichain

variable [CompactSpace Y]

/-- **The signed differential of the plus complex squares to zero** at generic paths of an
admissible diagram. -/
theorem levelDifferential_plus_comp_self (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => IsAdmissibleDiagram univ D.lower D.upper {D.basepoint} →
      ∀ or : D.Orientations,
        levelDifferential (signedCoefficients or J (D.spinGenerators t)) Flavour.plus.levels ∘ₗ
          levelDifferential (signedCoefficients or J (D.spinGenerators t)) Flavour.plus.levels =
            0 := by
  by_cases hd : 0 < D.genus + 1 - 1
  swap
  · refine ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun J _ _ or => ?_⟩
    have h0 : ∀ x y n, signedCoefficients or J.1 (D.spinGenerators t) x y n = 0 := fun x y n =>
      (ContactCurves.CobordismReduction.count_eq_zero_of_genus (by omega) x.1 y.1 n).1
    have hδ : levelDifferential (signedCoefficients or J.1 (D.spinGenerators t))
        Flavour.plus.levels = 0 :=
      Finsupp.lhom_ext fun p r => by simp only [levelDifferential,
        Finsupp.linearCombination_single, h0, Finsupp.single_zero, finsum_zero, smul_zero,
        LinearMap.zero_apply]
    rw [hδ, LinearMap.comp_zero]
  exact AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_isRegular D hd) fun J hJ hadm or =>
      levelDifferential_plus_comp_self_of_antichain hJ
        (FlavourLevels.hasDomainAntichain_of_isAdmissible (D := pointed D hd)
          ((congrArg (IsAdmissibleDiagram univ D.lower D.upper) range_const).mpr hadm) _) or

end FurtherProofs.ContactClass

end
