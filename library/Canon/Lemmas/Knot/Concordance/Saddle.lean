/-
A slab of a concordance with one saddle point gives a saddle between plane diagrams.
-/
import Canon.Lemmas.Knot.Concordance.SaddleFlat
import Canon.Lemmas.Knot.Concordance.FlatSlab
import Canon.Lemmas.Knot.Concordance.MorseHeight

/-!
# A slab of a concordance with one saddle point

The normal form of a concordance near a nondegenerate critical point of its height
(`Knot.IsSlabMap.exists_flat_slab`) reduces a slab with one saddle point to a slab with a
flat saddle (`Knot.IsSlabMap.exists_saddle_of_flat`): the level links at the two ends of the
slab have plane diagrams which differ by a saddle in a round disc.  The reduction is made for
slab maps (`Knot.IsSlabMap`), the maps of the plane which are concordances over a set of heights
containing the slab.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace Knot

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {S : Set ℝ}

/-- **A slab of a slab map with one saddle point.**  If the only critical points of the height
of a slab map with values in `[a, b]`, a slab of its set of heights, are the deck translates of
a nondegenerate saddle point `c`, with value strictly between `a` and `b`, then for every level
link at the height `a` the upper level `b` has a level link such that suitable plane diagrams of
the two level links differ by a saddle in a round disc; components with a common branch outside
the disc are joined inside the slab. -/
theorem IsSlabMap.exists_saddle (hF : IsSlabMap F S) {a b : ℝ} (hS : Icc a b ⊆ S) {c : ℝ × ℝ}
    (hc : IsSaddleAt (fun p => (F p).2) c)
    (hnd : Function.Injective (fderiv ℝ (fderiv ℝ fun p => (F p).2) c))
    (hac : a < (F c).2) (hcb : (F c).2 < b)
    (huniq : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc a b → ∃ k : ℤ, p = c + deck k)
    {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {γ : Fin n → ℝ → ℝ × ℝ} (hL : IsLevelLink F a L γ) :
    ∃ (n' : ℕ) (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
      (γ' : Fin n' → ℝ → ℝ × ℝ)
      (D : Diagram.PlaneDiagram n) (D' : Diagram.PlaneDiagram n')
      (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      IsLevelLink F b L' γ' ∧ D.IsDiagramOf L ∧ D'.IsDiagramOf L' ∧
      (D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r) ∧
      ∀ i j, D.SharesBranchOff D' x r i j →
        SlabJoined (fun p => (F p).2) a b (γ i 0) (γ' j 0) := by
  obtain ⟨hcrit, hneg, hpos⟩ := hc
  have hgsm : ContDiff ℝ ∞ fun p => (F p).2 := hF.isAnnulusHeight.contDiff
  -- the second derivative of the height and the first derivative of the space coordinate
  have hBs : ∀ v w, fderiv ℝ (fderiv ℝ fun p => (F p).2) c v w =
      fderiv ℝ (fderiv ℝ fun p => (F p).2) c w v := fun v w =>
    ((hgsm.contDiffAt (x := c)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq v w
  have hcS : S ∈ 𝓝 (F c).2 := Filter.mem_of_superset (Icc_mem_nhds hac hcb) hS
  have hA : Function.Injective (fderiv ℝ (fun p => (F p).1) c) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    apply hF.fderiv_fst_ne_zero (hS ⟨hac.le, hcb.le⟩) hne
      (show fderiv ℝ (fun q => (F q).2) c v = 0 by
        rw [hcrit]
        rfl)
    rw [← hv, fderiv.fst (hF.contDiff.differentiable (by simp) c)]
    rfl
  -- the slab map in normal form satisfies the hypotheses of the flat case
  obtain ⟨FN, ρ, hFN, -, hρ, hFNc, hflatN, huniqN, hIcc, hlow, hup⟩ :=
    hF.exists_flat_slab hcS hcrit hnd hac hcb huniq
  obtain ⟨n', L', γ', D, D', x, r, hL', hD, hD', hsaddle, hjoin⟩ :=
    hFN.exists_saddle_of_flat hS hρ hA hBs hnd hneg hpos (by rw [hFNc]; exact hflatN)
      (by rw [hFNc]; exact hac) (by rw [hFNc]; exact hcb) huniqN (hlow hL)
  exact ⟨n', L', γ', D, D', x, r, hup hL', hD, hD', Or.inl hsaddle,
    fun i j hij => (hjoin i j hij).of_forall_mem hIcc⟩

end Knot
