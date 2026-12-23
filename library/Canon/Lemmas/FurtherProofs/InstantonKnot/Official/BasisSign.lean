/-
The signs of the bases of a tangent space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectorySigns

/-!
# Signs of the bases of a tangent space

The orientation of a moduli space of trajectories gives a sign to each basis of its tangent spaces.
For another basis the sign changes by that of the determinant of the change of bases.  So each basis
has at most one sign.

## Main results

* `FurtherProofs.InstantonKnot.Official.linearIndependent_of_isFrameSign`: frames with a sign.
* `FurtherProofs.InstantonKnot.Official.isFrameSign_eq_mul`: **the sign for another basis**.
* `FurtherProofs.InstantonKnot.Official.eq_of_isFrameSign`: **the sign is unique**.
-/

open scoped Manifold ContDiff
open Filter InstantonWeb GaugeAnalysis InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- Vectors on which some linear functions have a non-zero determinant. -/
private theorem linearIndependent_of_det_ne_zero {U : Type*} [AddCommGroup U] [Module ℝ U]
    {U0 : Submodule ℝ U} {k n : ℕ} {Q : U → Fin n → ℝ} {v : Fin k → U}
    (hQ : ∀ i, IsLinearMap ℝ fun u : U0 => Q u i) (hv : ∀ j, v j ∈ U0) (hn : n = k)
    (hd : (Matrix.of fun i j => Q (v j) (Fin.cast hn.symm i)).det ≠ 0) :
    LinearIndependent ℝ v := by
  subst hn
  have h : LinearIndependent ℝ (LinearMap.pi (fun i => (hQ i).mk' _) ∘ fun j => ⟨v j, hv j⟩) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hd
  exact (h.of_comp _).map' U0.subtype U0.ker_subtype

private theorem eq_sum_one_smul {U : Type*} [AddCommGroup U] [Module ℝ U] {k : ℕ} (v : Fin k → U)
    (j : Fin k) : v j = ∑ i, (1 : Matrix (Fin k) (Fin k) ℝ) i j • v i := by
  simp [Matrix.one_apply]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : InstantonFloer.Admissible.FloerData o w}
  {d : OrientationData a} {x y : a.CriticalClass} {B : ℝ → FrameOneForm a.atlas} {k : ℕ}
  {v v' : Fin k → FramePairPath a.atlas} {σ σ' : ℤ}

/-- Frames with a sign are linearly independent. -/
theorem linearIndependent_of_isFrameSign (h : d.IsFrameSign x y B v σ) :
    LinearIndependent ℝ v := by
  obtain ⟨p, ⟨hv, b, hb, -, hn, hd⟩, -⟩ := h
  exact linearIndependent_of_det_ne_zero (U0 := weightedSubmodule (P := (d.rep x).bundle))
    (fun i => isLinearMap_testForms (hb.1.1.2 i))
      (fun j => mem_weightedSections_of_mem_cylinderSections (hv j).1) hn hd.ne'

variable [I.Boundaryless]

/-- **The sign of another basis** changes by the sign of the determinant of the change of bases. -/
theorem isFrameSign_eq_mul {L : Matrix (Fin k) (Fin k) ℝ} (hv : ∀ j, v' j = ∑ i, L i j • v i)
    (h' : d.IsFrameSign x y B v' σ') (h : d.IsFrameSign x y B v σ) :
    σ' = SignType.sign L.det * σ := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨p, hp, hg⟩ := h
  obtain ⟨p', hp', hg'⟩ := h'
  obtain ⟨τ, β, hτ, hB, -⟩ := hg.2
  obtain ⟨K, D, hK, e⟩ := exists_isSlidingFamily_top hτ.1 hB
  have hl := e ▸ hK.eventually_isLinearOn ⊤ 0
  have hs {v : Fin k → FramePairPath a.atlas} {p : d.PathOrientation x B}
      (hp : p.IsGivenByKernel v) := eventually_all.2 fun j => (hp.1 j).2.2
  obtain ⟨b, hb⟩ := p.exists_isGivenBy
  obtain ⟨b', hb'⟩ := p'.exists_isGivenBy
  have h1 := hasRelSign_of_gluesWithSign hg hg' hb hb'
  have h2 : σ * σ' = 1 ↔ p = p' := by
    refine ⟨fun h => ((DetOrientation.isGivenBy_iff hl hb).2 ⟨hb'.1, h ▸ h1⟩).eq hb', ?_⟩
    rintro rfl
    obtain ⟨ε, h3, h4⟩ := (h1.and ((DetOrientation.isGivenBy_iff hl hb).1 hb').2).exists
    exact h3.symm.trans h4
  have h3 : p = p' ↔ 0 < L.det :=
    have h (j) := And.intro (hp'.1 j).1 (hp'.1 j).2.1
    ⟨fun h1 => (hp.iff_det_pos hl (hs hp) hv h).1 (h1 ▸ hp'),
      fun h1 => ((hp.iff_det_pos hl (hs hp) hv h).2 h1).eq hl (hs hp') hp'⟩
  have h4 : L.det ≠ 0 := by
    obtain ⟨-, c, hc, -, hn, hd⟩ := hp'
    rw [DetOrientation.det_eq_mul hl (hs hp) hc.1 hn hv] at hd
    exact right_ne_zero_of_mul hd.ne'
  obtain rfl | rfl := Int.isUnit_eq_or_eq_neg hg'.1 hg.1
  · rw [sign_pos (h3.1 (h2.1 (Int.isUnit_mul_self hg.1))), SignType.coe_one, one_mul]
  · have h5 : ¬0 < L.det := fun h => by simpa [Int.isUnit_mul_self hg.1] using h2.2 (h3.2 h)
    rw [sign_neg (h4.lt_of_le (not_lt.1 h5)), SignType.coe_neg_one, neg_one_mul]

/-- **A basis of the tangent space has at most one sign.** -/
theorem eq_of_isFrameSign (h : d.IsFrameSign x y B v σ) (h' : d.IsFrameSign x y B v σ') :
    σ = σ' := by
  simpa using isFrameSign_eq_mul (eq_sum_one_smul v) h h'

end FurtherProofs.InstantonKnot.Official
