import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.BasepointClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.ClassRank
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.LowerBound
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.Rebase

/-!
# Equally many towers in each structure

The rank of a structure is seen on every diagram and agrees on the two structures of a tuple for
two base points.  The moves of the base point reach every structure, so the rank is one number,
and the number of towers is the order of the first homology times it.

Ozsváth–Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
Theorem 10.1.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.exists_forall_classRank_eq`: one rank for all
  structures.
* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.exists_towerCount_eq_mul`: the number of
  towers. -/

open scoped Manifold ContDiff

open Set Module Function HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.LargeSurgery

open _root_.FloerTheory.LargeSurgery

section

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **One rank for all structures.** -/
theorem exists_forall_classRank_eq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) :
    ∃ r : ℤ, ∀ (s : Manifold.VectorFieldClass (𝓡 3) Y) (E : AnalyticDiagram o), 0 < E.genus →
      E.HoldsForGenericPath fun J =>
        r + finrank (ZMod 2) (LinearMap.range (foldedDifferential
            fun x y : E.spinGenerators s => levelCount SymmetricProductSpace.mk
              (range ∘ E.lower) (range ∘ E.upper) E.basepoint J (x.1 : E.SymProduct)
              (y.1 : E.SymProduct))) =
          finrank (ZMod 2) (LinearMap.ker (foldedDifferential
            fun x y : E.spinGenerators s => levelCount SymmetricProductSpace.mk
              (range ∘ E.lower) (range ∘ E.upper) E.basepoint J (x.1 : E.SymProduct)
              (y.1 : E.SymProduct))) := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  choose R hR using fun s : Manifold.VectorFieldClass (𝓡 3) Y => exists_classRank (o := o) hY s
  obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram o hY
  have key := forall_eq_of_tuples hY D hg R fun z z' hz hz' p hp s s' hs hs' =>
    classRank_eq_of_basepoints hY D hg hR hz hz' p hp hs hs'
  rcases isEmpty_or_nonempty (Manifold.VectorFieldClass (𝓡 3) Y) with h | ⟨⟨s₀⟩⟩
  · exact ⟨0, fun s => isEmptyElim s⟩
  · exact ⟨R s₀, fun s => key s s₀ ▸ hR s⟩

end

/-- **The number of towers is the order of the first homology times one number.** -/
theorem exists_towerCount_eq_mul (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    ∃ r : ℕ, towerCount M = Manifold3.firstHomologyOrder M.carrier * r := by
  classical
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨r, hr⟩ := exists_forall_classRank_eq (o := M.orientation) hM
  obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram M.orientation hM
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨a, b, u, lab, -, -, hfin, hcard, hlab, hodd⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hM D hg
  have hclass : ∀ η, ∃ s, {y : D.Generator | lab y = η} = D.spinGenerators s := fun η => by
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (hodd η).pos.ne'
    obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
    exact ⟨s, Set.ext fun y => (show lab y = η ↔ lab x = lab y from
      ⟨fun h => (show lab x = η from hx).trans h.symm, fun h => h ▸ hx⟩).trans <|
      (hlab x y).symm.trans (SpinClass.mem_spinGenerators_iff_joined D hs).symm⟩
  choose cls hcls using hclass
  have := Fintype.ofFinite
    ((Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range (CrossingRing.degreeMatrix u b)))
  have hall : ∀ F : Finset ((Fin D.genus → ℤ) ⧸
      Submodule.span ℤ (range (CrossingRing.degreeMatrix u b))),
      D.HoldsForGenericPath fun J => ∀ η ∈ F,
        r + finrank (ZMod 2) (LinearMap.range (foldedDifferential
            fun x y : D.spinGenerators (cls η) => levelCount SymmetricProductSpace.mk
              (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
              (y.1 : D.SymProduct))) =
          finrank (ZMod 2) (LinearMap.ker (foldedDifferential
            fun x y : D.spinGenerators (cls η) => levelCount SymmetricProductSpace.mk
              (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
              (y.1 : D.SymProduct))) := fun F => by
    induction F using Finset.induction with
    | empty =>
      exact AnalyticDiagram.holdsForGenericPath_mono
        (holdsForGenericPath_towerCount_eq_folded hM D hg)
        fun J _ η h => absurd h (Finset.notMem_empty η)
    | insert η F _ ih =>
      exact AnalyticDiagram.holdsForGenericPath_mono
        (holdsForGenericPath_and D (hr (cls η) D hg) ih)
        fun J h η' hη' => (Finset.mem_insert.1 hη').elim (fun e => e ▸ h.1) (h.2 η')
  obtain ⟨J, ⟨-, htotal⟩, hJ⟩ := exists_path D (holdsForGenericPath_and D
    (holdsForGenericPath_towerCount_eq_folded hM D hg) (hall Finset.univ))
  let E : (Σ η, D.spinGenerators (cls η)) ≃ (univ : Set D.Generator) :=
    { toFun := fun p => ⟨p.2.1, mem_univ _⟩
      invFun := fun y => ⟨lab y.1, y.1, hcls (lab y.1) ▸ rfl⟩
      left_inv := by
        rintro ⟨η, y, hy⟩
        rw [← hcls η] at hy
        obtain rfl : lab y = η := hy
        rfl
      right_inv := fun _ => rfl }
  obtain ⟨hker, hrange⟩ := finrank_folded_sigma
    (cc := fun η (x y : D.spinGenerators (cls η)) => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
    (c := fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
    E (fun _ _ _ _ => rfl) (fun η η' x y n hne => levelCount_eq_zero_of_label_ne
      (fun x y h => (hlab x y).1 h) J (fun e => hne
        (((hcls η).symm ▸ x.2 : x.1 ∈ {y : D.Generator | lab y = η}).symm.trans
          (e.trans ((hcls η').symm ▸ y.2 : y.1 ∈ {y : D.Generator | lab y = η'})))) n)
  have hsum : (Fintype.card ((Fin D.genus → ℤ) ⧸
      Submodule.span ℤ (range (CrossingRing.degreeMatrix u b))) : ℤ) * r =
      towerCount { carrier := M.carrier, orientation := M.orientation } := by
    have h := Finset.sum_congr rfl fun η (hη : η ∈ Finset.univ) => hJ η hη
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hker, hrange] at htotal
    push_cast at htotal
    linarith
  have hlow := firstHomologyOrder_le_towerCount M hM
  rw [← hcard, Nat.card_eq_fintype_card] at hlow ⊢
  change (_ : ℤ) ≤ towerCount { carrier := M.carrier, orientation := M.orientation } at hlow
  have hpos : (0 : ℤ) < Fintype.card ((Fin D.genus → ℤ) ⧸
      Submodule.span ℤ (range (CrossingRing.degreeMatrix u b))) := by
    exact_mod_cast Fintype.card_pos
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by nlinarith)
  exact ⟨k, hsum.symm⟩

end FurtherProofs.DInvariant.FloerTheory.LargeSurgery

end
