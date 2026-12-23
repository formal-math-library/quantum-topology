import Canon.Lemmas.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.MiddleClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.RankBridge

/-!
# The number of towers from a pointed diagram

The winding diagrams and the diagrams of their cores are pointed diagrams, with no condition on
holomorphic spheres.  On one of a rational homology sphere the index of `U` on the total plus
group is the dimension of the folded homology of all generators, at a generic path of any data.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.holdsForGenericPath_towerCount_pointed`: the
  number from the diagram. -/

open scoped Manifold ContDiff Polynomial

open Set Module HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

open FloerTheory.LargeSurgery FurtherProofs.DInvariant.FloerTheory.LargeSurgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

/-- The folded differential squares to zero when that of `CF⁺` does. -/
theorem foldedDifferential_sq_of_plus {R : Type*} [CommRing R] {G : Type*} [Finite G]
    {c : G → G → ℤ → R} {M : G → ℤ} (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0) (w : G →₀ R) :
    foldedDifferential c (foldedDifferential c w) = 0 :=
  foldedDifferential_sq H (infinity_sq_of_plus H hsq) w

/-- The dimension of the homology of a differential. -/
theorem finrank_differentialHomology_add {G : Type*} [Finite G]
    {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} (hsq : ∀ v, δ (δ v) = 0) :
    finrank (ZMod 2) (differentialHomology δ) + finrank (ZMod 2) (LinearMap.range δ) =
      finrank (ZMod 2) (LinearMap.ker δ) :=
  (congrArg (_ + ·) (Submodule.comapSubtypeEquivOfLe
    (LinearMap.range_le_ker_iff.2 (LinearMap.ext hsq))).finrank_eq.symm).trans
      (Submodule.finrank_quotient_add_finrank _)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The number of towers is the dimension of the folded homology of a pointed diagram.** -/
theorem holdsForGenericPath_towerCount_pointed
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) {D : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsDiagramOf o) (A : AnalyticData D) (i : Fin D.k) :
    A.HoldsForGenericPath fun J =>
      towerCount { carrier := Y, orientation := o } = finrank (ZMod 2) (differentialHomology
        (foldedDifferential fun x y : D.Generator => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) (D.w i) J x.1 y.1)) := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : Finite D.Generator := D.finite_generator
  have hA := hD.isAdmissible_of_isRationalHomologySphere hk hY
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨M, hM⟩ := D.exists_grading_of_periodic_null i fun f hf =>
    hD.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hY) hf
  obtain ⟨V, hV⟩ := exists_totalPlus o
  obtain ⟨G, hG, hGd, hGP⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun b => cond b (fun J => ∀ m, Nonempty (plusHomology D m J ≃ₗ[(ZMod 2)[X]] V))
      (fun J => ∀ v, levelMap (fun x y : (univ : Set D.Generator) =>
          levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (D.w i) J
            (x.1 : SymmetricProductSpace D.Surface D.d) y.1) Flavour.plus.levels
        (levelMap (fun x y : (univ : Set D.Generator) =>
          levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (D.w i) J
            (x.1 : SymmetricProductSpace D.Surface D.d) y.1) Flavour.plus.levels v) = 0))
    (Bool.forall_bool.2 ⟨hasPlusSquareZero MinusParity.systemInputs D hk hA A i,
      holdsForGenericPath_totalPlus_pointed plusMoveInputs
        (hasPlusSquareZero MinusParity.systemInputs) (moves_connect_pointed_diagrams_proved o).2.2
        hV hk hD hA A⟩)
  refine ⟨G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨e⟩ := hGP J hJ true i
  have hd := hGP J hJ false
  set c := fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) (D.w i) J.1 (x.1 : SymmetricProductSpace D.Surface D.d) y.1
  have H : IsGradedBy c fun x => M x.1 :=
    isGradedBy_levelCount_of_forall fun x y φ μ n hμ hn => hM x.1 y.1 φ μ n hμ hn
  have hsq := foldedDifferential_sq_of_plus H fun v => hd v
  let f : levelHomology c Flavour.plus.levels ≃ₗ[(ZMod 2)[X]] V := e
  rw [towerCount_eq hV, variableIndex_congr f.symm (variableHasFiniteIndex_totalPlus hV) ?_,
    variableIndex]
  · let : Module (ZMod 2) (levelHomology c Flavour.plus.levels) :=
      Module.compHom _ (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
    have : IsScalarTower (ZMod 2) (ZMod 2)[X] (levelHomology c Flavour.plus.levels) :=
      .of_algebraMap_smul fun _ _ => rfl
    have hidx := (hasFiniteIndex_and_index_eq_folded H hsq).2
    have hq := finrank_differentialHomology_add hsq
    let Φ := Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) (Equiv.Set.univ D.Generator)
    let δ' := foldedDifferential fun x y : D.Generator => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) (D.w i) J.1 x.1 y.1
    have hcomm : ∀ v, δ' (Φ v) = Φ (foldedDifferential c v) := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single x r =>
        refine Finsupp.ext fun y => ?_
        obtain ⟨y, rfl⟩ := (Equiv.Set.univ D.Generator).surjective y
        simp [Φ, δ', Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply,
          Finsupp.equivMapDomain_single, foldedDifferential_single_apply, c]
    obtain ⟨g⟩ := ComplexTransport.nonempty_differentialHomology_equiv Φ hcomm
    rw [← g.finrank_eq]
    change (plusVariable c).index = _
    omega
  · let : Module (ZMod 2) (levelHomology c Flavour.plus.levels) :=
      Module.compHom _ (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
    have : IsScalarTower (ZMod 2) (ZMod 2)[X] (levelHomology c Flavour.plus.levels) :=
      .of_algebraMap_smul fun _ _ => rfl
    exact (hasFiniteIndex_and_index_eq_folded H hsq).1

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
