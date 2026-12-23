/-
Finitely many rigid strips for a confined pair.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.BoundedDiscs
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.RegularDiscs
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.OrbitChart

/-!
# Finitely many rigid strips

When all discs of a confined pair are regular, of index the difference of the degrees of their
ends, a chain of non-constant discs lowers the degree at each step.  So discs that lower it by one
do not break, and up to translation there are finitely many of them.

## Main results

* `SeidelSmith.IsConfinedPair.finite_orbits`: finitely many discs up to translation.
* `SeidelSmith.IsConfinedPair.finite_rigidStrips`: finitely many rigid strips.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open EmbeddedKahler (IsCutOutWithIndex rigidStrips)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

/-- A function that decreases at each of `m` steps decreases by at least `m`. -/
theorem natCast_le_sub_of_forall_lt {m : ℕ} {f : Fin (m + 1) → ℤ}
    (hf : ∀ i : Fin m, f i.succ < f i.castSucc) : (m : ℤ) ≤ f 0 - f (Fin.last m) := by
  suffices ∀ i : Fin (m + 1), ((i : ℕ) : ℤ) ≤ f 0 - f i by simpa using this (Fin.last m)
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ i hi =>
    have := hf i
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hi ⊢
    omega

namespace IsConfinedPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W}
  {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {x y : X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {deg : X → ℤ}
  (h : IsConfinedPair Tα Tβ J e θ gα gβ K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hreg : HasRegularDiscs p Tα Tβ J deg)

include h hp hp' hreg

/-- **Finitely many discs up to translation** join points whose degrees differ by one. -/
theorem finite_orbits (hxy : deg x - deg y = 1) :
    {O | ∃ u ∈ {u | IsDiscBetween Tα Tβ J x y u}, O = {v | IsTranslate u v}}.Finite := by
  have : T2Space X := h.isClosedEmbedding.isEmbedding.t2Space
  have hne : ∀ u, IsDiscBetween Tα Tβ J x y u → ∃ z z', u z ≠ u z' := fun u hu =>
    hu.exists_ne fun he => by simp [he] at hxy
  refine finite_orbits_of_seq_compact (fun u => ?_) (fun u hu v huv => ?_)
    (fun u hu c c' hc hc' hcc => ?_) fun u hu => ?_
  · obtain ⟨n, hn, hdeg⟩ := hreg x y u.1 u.2
    obtain rfl : n = 1 := by omega
    obtain ⟨Φ, hΦ⟩ := h.straight.exists_chart_of_regular h.tamedPath hp hp'
      (hreg.hasFredholmDiscs hp hp') u hn
    exact ⟨Φ.trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hΦ⟩
  · obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq huv
    exact IsDiscBetween.translate h.tamedPath.1 hu τ
  · have e : ∀ {a : ℝ} (ha : |a| < 1),
        diskShift (-(2 / Real.pi) * Real.artanh a) = diskTranslation a ha := fun ha => by
      simp only [diskShift, shiftParam_artanh ha]
    set τ := -(2 / Real.pi) * Real.artanh c with hτ
    set σ := -(2 / Real.pi) * Real.artanh c' with hσ
    rw [← e hc, ← e hc', ← hτ, ← hσ] at hcc
    have h0 : τ - σ = 0 := eq_zero_of_comp_diskShift_eq (hne u hu) (by
      rw [sub_eq_add_neg, diskShift_add, ← ContinuousMap.comp_assoc, hcc, ContinuousMap.comp_assoc,
        ← diskShift_add, add_neg_cancel, diskShift_zero, ContinuousMap.comp_id])
    rw [← shiftParam_artanh hc, ← shiftParam_artanh hc', ← hτ, ← hσ, sub_eq_zero.1 h0]
  · obtain ⟨j, hj, m, q, v, c, rfl, rfl, hv, hlim⟩ := h.exists_chain hu
    have hm := natCast_le_sub_of_forall_lt (f := deg ∘ q) fun i =>
      h.straight.degree_lt h.tamedPath hp hp' hreg (hv i).1 (hv i).2
    match m with
    | 0 => simp at hxy
    | 1 => exact ⟨j, fun n => translate (c n 0) (u (j n)), v 0, hj, (hv 0).1,
        fun n => GLUB.isTranslate_translate _ _,
        hlim.tendsto_translate h.isClosedEmbedding.isInducing⟩
    | m + 2 =>
      simp only [Function.comp_apply] at hm
      push_cast at hm
      omega

/-- **Finitely many rigid strips** join two common points, when discs cut out with index one lower
the degree by one. -/
theorem finite_rigidStrips (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    (hcut : ∀ u, IsDiscBetween Tα Tβ J x y u → ∀ φ : WhitneyClass Tα Tβ x y,
      IsCutOutWithIndex J φ u 1 → deg x - deg y = 1) : (rigidStrips J Tα Tβ x y).Finite := by
  by_cases hxy : deg x - deg y = 1
  · refine (h.finite_orbits hp hp' hreg hxy).subset ?_
    rintro O ⟨φ, ⟨u, hu, rfl⟩, -⟩
    exact ⟨u, ((mem_moduliSpace_iff h.tamedPath.1 hx hy).1 hu).1, rfl⟩
  · refine finite_empty.subset ?_
    rintro O ⟨φ, ⟨u, hu, rfl⟩, v, huv, hv⟩
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq huv
    exact hxy (hcut _ (((mem_moduliSpace_iff h.tamedPath.1 hx hy).1 hu).1.translate
      h.tamedPath.1 τ) φ hv)

end IsConfinedPair

end SeidelSmith
