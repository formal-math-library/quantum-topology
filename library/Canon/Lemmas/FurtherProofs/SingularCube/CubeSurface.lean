/-
The surface of all changes of a cube of links in the 3-sphere.
-/
import Canon.Lemmas.GaugeAnalysis.RegularZeroSet
import Canon.Lemmas.Knot.LinkEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Cone
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCube
import Canon.Lemmas.FurtherProofs.SingularCube.TotalSystem
import Canon.Lemmas.Skein.CrossingChange

/-!
# The surface of all changes of a cube in the 3-sphere

Each link in the 3-sphere has an equation.  So the links of a cube and the surface of all their
changes have equations.

## Main definition

* `FurtherProofs.SingularCube.CubeEquations.surface`: the surface of all changes, with local
  equations.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.isSaddleCube`: the links of a cube agree off its balls.
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

/-- **Links in the 3-sphere have equations.** -/
private theorem Knot.Link.exists_isEquation {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ g, IsEquation (𝓡 3) K.carrier g := by
  classical
  choose f hf hf0 hfd using fun i => GaugeAnalysis.exists_regular_zeroSet_knot (K.component i)
  have hmem (i x) : x ∈ (K.component i).carrier ↔ ∃ t, K i t = x := by
    rw [Knot.Link.mem_carrier]
    exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  have hp (s : Finset (Fin n)) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => ∏ i ∈ s, f i x :=
    (contDiff_prod fun i _ => contDiff_apply ℝ ℂ i).contMDiff.comp (contMDiff_pi_space.2 hf)
  refine ⟨fun x => ∏ i, f i x, hp _, fun x => ?_, fun x hx c => ?_⟩
  · rw [Finset.prod_eq_zero_iff, Knot.Link.mem_carrier]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, (hmem i x).1 ((hf0 i x).1 h)⟩,
      fun ⟨i, h⟩ => ⟨i, Finset.mem_univ i, (hf0 i x).2 ((hmem i x).2 h)⟩⟩
  · obtain ⟨i, t, ht⟩ := Knot.Link.mem_carrier.1 hx
    have hi : f i x = 0 := (hf0 i x).2 ((hmem i x).2 ⟨t, ht⟩)
    have hR : ∏ j ∈ Finset.univ.erase i, f j x ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj e => by
      obtain ⟨s, hs⟩ := (hmem j x).1 ((hf0 j x).1 e)
      exact (Finset.mem_erase.1 hj).1 (K.injective (hs.trans ht.symm)).1
    have h1 := ((hp (Finset.univ.erase i)).mdifferentiable (by simp) x).hasMFDerivAt.mul
      ((hf i).mdifferentiable (by simp) x).hasMFDerivAt
    have h2 : ((fun x => ∏ j ∈ Finset.univ.erase i, f j x) * f i) = fun x => ∏ j, f j x :=
      funext fun x => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    have h3 (r : ℂ) (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (hr : r ≠ 0) (hA : Surjective A)
        (c : ℂ) : ∃ v, (r • A + (0 : ℂ) • B) v = c := by
      obtain ⟨v, hv⟩ := hA (r⁻¹ * c)
      exact ⟨v, by simp [hv, hr]⟩
    rw [h2, hi] at h1
    rw [h1.mfderiv]
    exact h3 _ _ _ hR (hfd i x hi) c

namespace FurtherProofs.SingularCube

variable {N : ℕ}

/-- **The surface of all changes** in the line times `Y`, with local equations.  Each ball shows the
pictures `m`, …, `1`, `0`. -/
def CubeEquations.surface {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y] {T : SaddleEquations}
    {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}
    (Z : CubeEquations T L φ) (h : IsSaddleCube L φ) (m : ℕ) :
    Orbifold.ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) where
  zeros := totalSurface m L φ
  Index := (Fin N → Fin (m + 1)) ⊕ Fin N × Fin m
  source := Sum.elim (stillRegion φ) (changeBox φ)
  equation := Sum.elim (fun v p => Z.equation (pictures v) p.2) (changeEquation T φ)
  isEquationSystem := Z.isEquationSystem h
  exists_mem_source p := (exists_mem_stillRegion_or_changeBox m φ p).elim
    (fun ⟨v, hv⟩ => ⟨.inl v, hv⟩) fun ⟨x, hx⟩ => ⟨.inr x, hx⟩

/-- **The links of a cube agree off its balls**, and they have equations. -/
theorem SaddleCube.isSaddleCube (X : SaddleCube N) :
    IsSaddleCube (fun v => (X.link v).link.carrier) X.ball where
  isLocalDiffeomorph i q :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (BoundarylessManifold.isInteriorPoint)
      (.of_forall fun _ => (X.isOrientedBall i).1.contMDiffAt)
      ((X.isOrientedBall i).bijective_mfderiv q)
  injOn i := by
    have h : closedBall 0 2 ⊆ Skein.standardBall := fun q hq k =>
      ((PiLp.norm_apply_le q k).trans (mem_closedBall_zero_iff.1 hq)).trans (by norm_num)
    exact (X.isOrientedBall i).2.2.mono h
  disjoint := X.disjoint
  exists_isEquation v := (X.link v).link.exists_isEquation
  mem_iff v i q hq := by
    have h : cubeIndex v i = v i := Fin.cast_val_eq_self (v i)
    rw [X.mem_iff v i q hq, h]
    rfl
  mem_iff_of_notMem v w y hy := by
    have h := Set.ext_iff.1 (X.carrier_diff v w) y
    simpa [hy] using h

end FurtherProofs.SingularCube
