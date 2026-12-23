import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PartClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryCounts.Proofs.TowerCount

/-!
# One tower on each part of a pointed diagram

A pointed diagram with one basepoint of a rational homology sphere, with no condition on
holomorphic spheres, has as many parts as elements of the first homology, each with an odd number
of generators, and the folded homology of all generators has one dimension for each.  So the
folded homology of each part has dimension one, at generic paths of any data.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_label_pointed`: the parts as
  labels.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.holdsForGenericPath_folded_eq_one_pointed`:
  the dimension. -/

open scoped Manifold ContDiff Polynomial

open Set Function Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.GradedTower

open FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory _root_.FloerTheory.TorsionNonvanishing

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- The parts of a pointed diagram of a rational homology sphere are as many as elements of the
first homology, and odd. -/
theorem exists_label_pointed (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsDiagramOf o) :
    ∃ (L : Type) (_ : Fintype L) (lab : D.Generator → L),
      Fintype.card L = Manifold3.firstHomologyOrder Y ∧
      (∀ x y, y ∈ part D x ↔ lab x = lab y) ∧ ∀ η, Odd {x | lab x = η}.ncard := by
  obtain ⟨g, k, d, hd₁, hd, S, hS, a, b, w, ha, hb, hA, hB, htr, hw, hwm, hla, hub⟩ := D
  obtain rfl : k = 1 := hk
  obtain rfl : g = d := by omega
  obtain ⟨H₁, H₂, ι, hι⟩ := hD
  obtain ⟨a', b', u, lab, -, -, hfin, hcard, hlab, hodd, -⟩ :=
    CrossingRing.exists_label_turns_of_isComplexHeegaardDiagram (lower := a) (upper := b)
      (w₀ := w 0) hY
      ((show (fun _ : Fin 1 => ι (w 0)) = ι ∘ w from funext fun m => congrArg _
        (congrArg w (Subsingleton.elim 0 m))) ▸ hι) hd
  have := Fintype.ofFinite ((Fin g → ℤ) ⧸ Submodule.span ℤ (range (CrossingRing.degreeMatrix u b')))
  exact ⟨_, this, lab, by rw [← Nat.card_eq_fintype_card]; exact hcard,
    fun x y => (mem_part_iff rfl).trans (hlab x y), hodd⟩

/-- **Each part has folded homology of dimension one.** -/
theorem holdsForGenericPath_folded_eq_one_pointed
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) {D : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsDiagramOf o) (A : AnalyticData D) (i : Fin D.k) :
    A.HoldsForGenericPath fun J => ∀ x : D.Generator,
      let c := fun p q : ↥(part D x) => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) (D.w i) J (p.1 : SymmetricProductSpace D.Surface D.d) q.1
      (∀ v, foldedDifferential c (foldedDifferential c v) = 0) ∧
      finrank (ZMod 2) (LinearMap.ker (foldedDifferential c)) =
        finrank (ZMod 2) (LinearMap.range (foldedDifferential c)) + 1 := by
  classical
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : Finite D.Generator := D.finite_generator
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨L, _, lab, hcard, hlab, hodd⟩ := exists_label_pointed hY hk hD
  obtain ⟨M, hM⟩ := D.exists_grading_of_periodic_null i fun f hf =>
    hD.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hY) hf
  have hA := hD.isAdmissible_of_isRationalHomologySphere hk hY
  obtain ⟨G, hG, hGd, hGP⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun b => cond b
      (fun J => LargeSurgery.towerCount { carrier := Y, orientation := o } =
        finrank (ZMod 2) (differentialHomology (foldedDifferential fun p q : D.Generator =>
          levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (D.w i) J p.1
            q.1)))
      (fun J => ∀ m, ∀ v, levelMap (fun p q : (univ : Set D.Generator) =>
          levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (D.w m) J
            (p.1 : SymmetricProductSpace D.Surface D.d) q.1) Flavour.plus.levels
        (levelMap (fun p q : (univ : Set D.Generator) =>
          levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (D.w m) J
            (p.1 : SymmetricProductSpace D.Surface D.d) q.1) Flavour.plus.levels v) = 0))
    (Bool.forall_bool.2
      ⟨A.holdsForGenericPath_forall fun m =>
          hasPlusSquareZero MinusParity.systemInputs D hk hA A m,
        InfinityLarge.holdsForGenericPath_towerCount_pointed hY hk hD A i⟩)
  refine ⟨G, hG, hGd, fun J hJ x => ?_⟩
  have htotal := hGP J hJ true
  set cu := fun p q : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) (D.w i) J.1 (p.1 : SymmetricProductSpace D.Surface D.d) q.1
  have H : IsGradedBy cu fun p => M p.1 :=
    InfinityLarge.isGradedBy_levelCount_of_forall fun p q φ μ n hμ hn => hM p.1 q.1 φ μ n hμ hn
  have hsq := InfinityLarge.foldedDifferential_sq_of_plus H (hGP J hJ false i)
  let E : (Σ η, {y : D.Generator // lab y = η}) ≃ D.Generator := Equiv.sigmaFiberEquiv lab
  let ca := fun p q : D.Generator => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) (D.w i) J.1 p.1 q.1
  let E' : (Σ η, {y : D.Generator // lab y = η}) ≃ (univ : Set D.Generator) :=
    E.trans (Equiv.Set.univ D.Generator).symm
  let cc := fun η (p q : {y : D.Generator // lab y = η}) => ca p.1 q.1
  have hzero : ∀ η η' p q n, η ≠ η' → cu (E' ⟨η, p⟩) (E' ⟨η', q⟩) n = 0 := by
    intro η η' p q n hne
    show levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (D.w i) J.1
      (p.1.1 : SymmetricProductSpace D.Surface D.d) q.1.1 n = 0
    unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ =>
        (hne (p.2.symm.trans (((hlab p.1 q.1).1 ((mem_part_iff hk).2 ⟨φ⟩)).trans q.2))).elim
  have hc : ∀ η p q n, cu (E' ⟨η, p⟩) (E' ⟨η, q⟩) n = cc η p q n := fun _ _ _ _ => rfl
  have hkeyη : ∀ η, (∀ v, foldedDifferential (cc η) (foldedDifferential (cc η) v) = 0) ∧
      finrank (ZMod 2) (LinearMap.ker (foldedDifferential (cc η))) =
        finrank (ZMod 2) (LinearMap.range (foldedDifferential (cc η))) + 1 := fun η => by
    refine ⟨LargeSurgery.folded_sigma_sq E' hc hzero hsq η,
      LargeSurgery.finrank_folded_eq_one_of_sum E' hc hzero hsq (fun η => ?_) ?_ η⟩
    · exact (Nat.card_coe_set_eq {y | lab y = η}).symm ▸ hodd η
    · have hsum := InfinityLarge.finrank_differentialHomology_add hsq
      let Φ := Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) (Equiv.Set.univ D.Generator)
      have hcomm : ∀ v, foldedDifferential ca (Φ v) = Φ (foldedDifferential cu v) := fun v => by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single p r =>
          refine Finsupp.ext fun y => ?_
          obtain ⟨y, rfl⟩ := (Equiv.Set.univ D.Generator).surjective y
          simp [Φ, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply,
            Finsupp.equivMapDomain_single, foldedDifferential_single_apply, cu, ca]
      obtain ⟨e⟩ := ComplexTransport.nonempty_differentialHomology_equiv
        (δ := foldedDifferential cu) (δ' := foldedDifferential ca) Φ hcomm
      rw [show LargeSurgery.towerCount _ = (Manifold3.firstHomologyOrder Y : ℤ) from
          DInvariant.SurgeryCounts.towerCount_eq_firstHomologyOrder
            (M := { carrier := Y, orientation := o }) hY] at htotal
      have := e.finrank_eq
      rw [hcard]
      simp only [cond_true] at htotal
      change _ = ((finrank (ZMod 2) ↑(differentialHomology (foldedDifferential ca)) : ℕ) : ℤ)
        at htotal
      omega
  have hpart : part D x = {y | lab y = lab x} :=
    Set.ext fun y => (hlab x y).trans eq_comm
  rw [hpart]
  exact hkeyη (lab x)

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
