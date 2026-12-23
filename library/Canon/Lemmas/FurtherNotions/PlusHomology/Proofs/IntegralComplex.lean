/-
The integral Floer homology of an admissible diagram is the homology of a complex.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerAnalysis.Naturality.ModuleComplex
import Canon.Lemmas.FurtherNotions.PlusHomology.Proofs.BalancedDiscs
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusSquare

/-!
# The integral Floer complex

For a `Spin^c` structure for which a diagram is admissible, weakly for the flavours hat and `+` and
strongly for `-` and `∞`, a generic path has finitely many discs of index one of each multiplicity,
their signed count squares to zero and commutes with `U`, and its homology is
`HeegaardFloer.AnalyticDiagram.integralHomology` (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 4.15).

## Main results

* `FurtherNotions.PlusHomology.convolve_self_eq_zero`: the counts convolve to zero.
* `FurtherNotions.PlusHomology.holdsForGenericPath_integralHomology_iso`: the homology of a complex.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels
  FarFloer.Signs.Degeneration FurtherProofs.ContactClass
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherNotions.PlusHomology

section Levels

variable {R G : Type*} [CommRing R] [Finite G] {c : G → G → ℤ → R}

/-- Coefficients whose map on the levels of the flavour `+` squares to zero convolve to zero. -/
theorem convolve_self_eq_zero (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ
      levelDifferential c Flavour.plus.levels = 0) : convolve c c = fun _ _ _ => 0 := by
  have hconv : ∀ x z n, n < 0 → convolve c c x z n = 0 := fun x z n hn => by
    simp [convolve, Finset.Icc_eq_empty_of_lt hn]
  have hp : BddBelow Flavour.plus.levels :=
    HeegaardFloer.bddBelow_levels_of_neg_one_notMem' (f := .plus)
      (show ¬(0 : ℤ) ≤ -1 by norm_num)
  have hs := isSummable_of_bddBelow hneg hp
  have := ordConnected_levels Flavour.plus
  have hcomp := levelMap_comp hneg hneg hs hs (isSummable_of_bddBelow hconv hp)
  rw [← AnalyticBridge.levelDifferential_eq_levelMap, hsq] at hcomp
  funext x z n
  rcases lt_or_ge n 0 with hn | hn
  · exact hconv x z n hn
  have := levelMap_single_apply (isSummable_of_bddBelow hconv hp) x ⟨n, hn⟩ 1 z
    ⟨0, show (0 : ℤ) ≤ 0 from le_rfl⟩
  rw [← hcomp] at this
  simpa using this.symm

/-- Such a map squares to zero on the levels of each flavour with finite sums. -/
theorem levelDifferential_comp_self (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ
      levelDifferential c Flavour.plus.levels = 0) (f : Flavour) (hs : IsSummable c f.levels) :
    levelDifferential c f.levels ∘ₗ levelDifferential c f.levels = 0 := by
  have := ordConnected_levels f
  have h0 := convolve_self_eq_zero hneg hsq
  have hs0 : IsSummable (convolve c c) f.levels := by
    rw [h0]
    intro x y i _
    simp
  rw [AnalyticBridge.levelDifferential_eq_levelMap, levelMap_comp hneg hneg hs hs hs0]
  refine LinearMap.ext fun v => Finsupp.ext fun p => ?_
  rw [levelMap_apply hs0, h0]
  simp

end Levels

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {J : D.StructurePath}
  {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- The coefficient for a multiplicity is the sum of the signs of its discs, which are finitely
many. -/
theorem signedCoefficients_eq_finsum {f : Flavour} (hadm : D.IsAdmissibleFor f s)
    (hJ : ∀ hd, IsRegular D hd J) (or : D.Orientations) (x y : D.spinGenerators s) (n : ℤ) :
    Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n) ∧
      signedCoefficients or J (D.spinGenerators s) x y n =
        ∑ᶠ r : DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n,
          discSign or J r.1 := by
  by_cases hd : 0 < D.genus + 1 - 1
  · obtain ⟨h, he⟩ := signedCoefficients_eq_weightCount (hJ hd)
      (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd hadm) or
    exact ⟨h _ x.2 _ y.2 n, congrFun (congrFun (congrFun he x) y) n⟩
  · have := isEmpty_disc_of_genus_eq_zero (J := J) hd x.1 y.1
    exact ⟨inferInstance,
      (ContactCurves.CobordismReduction.count_eq_zero_of_genus (by omega) x.1 y.1 n).1.trans
        (finsum_of_isEmpty _).symm⟩

/-- **`HeegaardFloer.AnalyticDiagram.integralHomology` is the homology of a complex.**  At a generic
path, on the generators of a structure `s` for which the diagram is admissible as the flavour asks,
the discs of index one and of each multiplicity at the basepoint are finitely many.  The map that
sends `[x, i]` to the sum of the `[y, k]`, each as often as the signs of the discs from `x` to `y`
of multiplicity `i - k` add up to, squares to zero and commutes with `U`, and the group is the
homology of this complex of modules over `ℤ[U]`. -/
theorem holdsForGenericPath_integralHomology_iso (f : Flavour) (hadm : D.IsAdmissibleFor f s) :
    D.HoldsForGenericPath fun J => ∀ or : D.Orientations,
      ∃ (δ : Module.End ℤ (D.spinGenerators s × f.levels →₀ ℤ))
        (h : Commute (lowerLevel ℤ (D.spinGenerators s) f.levels) δ) (hsq : δ ∘ₗ δ = 0),
        (∀ (x y : D.spinGenerators s) (i k : f.levels),
          Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 (i - k)) ∧
          δ (.single (x, i) 1) (y, k) =
            ∑ᶠ r : DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 (i - k),
              discSign or J r.1) ∧
        Nonempty (D.integralHomology or J f (D.spinGenerators s) ≅
          (moduleComplex _ δ h hsq).homology ()) := by
  have hreg : D.HoldsForGenericPath fun J => ∀ hd, IsRegular D hd J := by
    by_cases hd : 0 < D.genus + 1 - 1
    · exact AnalyticDiagram.holdsForGenericPath_mono
        (AnalyticBridge.holdsForGenericPath_isRegular D hd) fun J hJ _ => hJ
    · exact ⟨univ, isOpen_univ, mem_univ _, univ, .univ, dense_univ, fun J _ h => absurd h hd⟩
  have hbal : D.HoldsForGenericPath fun J => (-1 : ℤ) ∈ f.levels → ∀ or : D.Orientations,
      HasBalancedDiscs D.lower D.upper or J D.basepoint (D.spinGenerators s) := by
    by_cases h : (-1 : ℤ) ∈ f.levels
    · exact AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath_hasBalancedDiscs
        ⟨fun _ => hadm.1 h, fun h' => absurd trivial h'⟩) fun J hJ _ => hJ
    · exact ⟨univ, isOpen_univ, mem_univ _, univ, .univ, dense_univ, fun J _ h' => absurd h' h⟩
  refine AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticDiagram.holdsForGenericPath_and hreg hbal) fun J ⟨hJ, hB⟩ or => ?_
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hdisc := signedCoefficients_eq_finsum hadm hJ or
  have hneg : ∀ x y n, n < 0 → signedCoefficients or J (D.spinGenerators s) x y n = 0 :=
    fun x y n hn => if_pos hn
  have hs : IsSummable (signedCoefficients or J (D.spinGenerators s)) f.levels := by
    by_cases h : (-1 : ℤ) ∈ f.levels
    · refine isSummable_of_finite (fun x y => ?_) _
      have hb := hB h or
      have := hb.finite _ x.2
      have : Finite (Disc D.lower D.upper J x.1 y.1) :=
        Finite.of_injective (fun r => (⟨y.1, r⟩ : Σ y, Disc D.lower D.upper J x.1 y))
          sigma_mk_injective
      choose m hm using fun r : Disc D.lower D.upper J x.1 y.1 => existsUnique_mult r.1.1 hb.notMem
      refine (finite_range m).subset fun n hn => ?_
      by_contra h0
      have : IsEmpty (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n) :=
        ⟨fun r => h0 ⟨r.1, ((hm r.1).2 n r.2).symm⟩⟩
      exact hn ((hdisc x y n).2.trans (finsum_of_isEmpty _))
    · exact isSummable_of_bddBelow hneg (HeegaardFloer.bddBelow_levels_of_neg_one_notMem' h)
  have hplus : levelDifferential (signedCoefficients or J (D.spinGenerators s))
      Flavour.plus.levels ∘ₗ levelDifferential (signedCoefficients or J (D.spinGenerators s))
        Flavour.plus.levels = 0 := by
    by_cases hd : 0 < D.genus + 1 - 1
    · exact levelDifferential_plus_comp_self_of_antichain (hJ hd)
        (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd hadm) or
    · have h0 : signedCoefficients or J (D.spinGenerators s) = 0 :=
        funext fun x => funext fun y => funext fun n =>
          (ContactCurves.CobordismReduction.count_eq_zero_of_genus (by omega) x.1 y.1 n).1
      have h1 : levelDifferential (signedCoefficients or J (D.spinGenerators s))
          Flavour.plus.levels = 0 := by
        rw [h0]
        exact Finsupp.lhom_ext fun p r => by simp [levelDifferential]
      exact (congrArg (· ∘ₗ _) h1).trans (LinearMap.zero_comp _)
  refine ⟨levelDifferential (signedCoefficients or J (D.spinGenerators s)) f.levels,
    LinearMap.ext (lowerLevel_levelMap f hs hneg), levelDifferential_comp_self hneg hplus f hs,
    fun x y i k => ⟨(hdisc x y _).1, ?_⟩, ?_⟩
  · exact ((levelMap_single_apply hs x i 1 y k).trans (one_mul _)).trans (hdisc x y _).2
  · exact ⟨(exists_polynomialHomology_iso_moduleComplex _ _).choose⟩

end FurtherNotions.PlusHomology
