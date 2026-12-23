/-
The total hat group of a closed oriented three-manifold is counted by its total plus group.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusSquare
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.TotalHat
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.GraphManifold.HatCount

/-!
# The hat group from the plus group

The number of elements of the hat homology of a closed connected oriented three-manifold is that
of the classes of the total plus group killed by `U` times that of the quotient modulo the
multiples of `U`.

## Main result

* `FloerAnalysis.FlavourLevels.natCard_eq_killedCard_totalPlus`
-/

open Set HeegaardFloer KnotFloer.HatCone
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Without circles no disk is counted. -/
theorem levelCount_eq_zero_of_noCircles {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) (a b : Fin d → Set S) (z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : SymmetricProductSpace S d) (n : ℤ) :
    levelCount SymmetricProductSpace.mk a b z J x y n = 0 := by
  subst hd
  unfold levelCount diskCount
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ =>
      one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 hφ.1)

omit [CompactSpace M] [ConnectedSpace M] in
/-- The differential of the plus complex of an admissible diagram squares to zero at a generic
path. -/
theorem holdsForGenericPath_plus_sq (D : AnalyticDiagram o) (hD : D.IsAdmissible) :
    D.HoldsForGenericPath fun J => ∀ v,
      levelMap (fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) y.1)
          Flavour.plus.levels
        (levelMap (fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) y.1)
          Flavour.plus.levels v) = 0 := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have : Finite D.Generator := AnalyticBridge.finite_generator D
    refine ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ, fun J _ =>
      levelMap_plus_sq_eq_zero (fun x y n hn => if_pos hn) fun x y n => ?_⟩
    exact finsum_eq_zero_of_forall_eq_zero fun _ => Finset.sum_eq_zero fun _ _ =>
      mul_eq_zero_of_left (levelCount_eq_zero_of_noCircles hd _ _ _ _ _ _ _) _
  · exact AnalyticBridge.holdsForGenericPath_of_data D hd
      (hasPlusSquareZero MinusParity.systemInputs _ rfl (isAdmissible_pointed D hd hD)
        (AnalyticBridge.data D hd) (0 : Fin 1))

/-- **The hat group is counted by the plus group.** -/
theorem natCard_eq_killedCard_totalPlus {V : ModuleCat (ZMod 2)[X]} (hV : IsTotalPlusHomology o V)
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W] (hW : ∀ g, INV.IsHomologyOfDiagrams o g 1 W) :
    Nat.card W = killedCard (ZMod 2) V := by
  obtain ⟨D, hD, hP⟩ := hV
  obtain ⟨J, ⟨e⟩, ⟨f⟩, hsq⟩ := exists_path_and D hP (holdsForGenericPath_and D
    (holdsForGenericPath_totalHat BDC.moveInputs hW D hD) (holdsForGenericPath_plus_sq D hD))
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  refine (Nat.card_congr f.toEquiv).symm.trans (Eq.trans ?_ (killedCard_congr e))
  rw [HatDifferential.hatFloerHomology_eq]
  let c := fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) y.1
  refine natCard_hat_eq_killedCard (c := c) (K := D.Generator) (fun x y n hn => if_pos hn) hsq
    (Equiv.Set.univ _).symm fun x y => ?_
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
    torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := ‹Finite D.Generator›
  show _ = levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
    (x : D.SymProduct) y 0
  rw [levelCount, if_neg (lt_irrefl 0)]
  exact (HatDifferential.single_apply x y).trans (HatDifferential.diskCount_congr fun φ _ =>
    and_congr_right fun _ => ⟨fun h => h 0, fun h _ => h⟩)

end FloerAnalysis.FlavourLevels
