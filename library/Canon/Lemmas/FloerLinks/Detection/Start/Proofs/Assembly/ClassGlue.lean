/-
Lemmas only: the share of the outside, the value of the side and the first level.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideValue
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveClass
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.KnotEnd
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutRegular

/-!
# The share of the outside

The rounding function of the cubes outside a two-sided set is one less the value of the set, cut
off at three quarters.  So its level `15 / 16` is where the value is `1 / 16`, and there the two
have opposite differentials.  A link cut out there by a function, turning with the two, turns in
the same way with the share of the outside.  The boundary of the first level of a signed layout is
the interface chain, so on a fine subdivision that curve is one of the link.

## Main results

* `FloerLinks.Lattice.IsTwoSided.overlapFun_compl_eq`
* `FloerLinks.Lattice.IsTwoSided.overlapFun_compl_eq_iff`,
  `FloerLinks.Lattice.IsTwoSided.fderiv_overlapFun_compl`
* `FloerLinks.Lattice.IsTwoSided.range_and_turning_overlapFun`
* `FloerLinks.Lattice.sum_level_zero_signedLayout`
* `FloerLinks.Lattice.IsSignedInterface.exists_isCurveOf`
-/

noncomputable section

open Set Filter Finset Grid.Cubical
open FloerLinks.Detection (outerFaces)
open scoped Topology ContDiff Manifold

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {P : Finset Vertex} {y : Space}

namespace IsTwoSided

variable (hP : IsTwoSided P)

include hP

/-- **The share of the outside** is one less the value, cut off. -/
theorem overlapFun_compl_eq (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (y : Space) :
    overlapFun κ (↑(outerFaces P) : Set Square) (↑P : Set Vertex)ᶜ (latticeCoords N y) =
      (1 - sideValue N κ P y) * cutoff (1 - sideValue N κ P y) := by
  classical
  have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
  rw [overlapFun_eq_sum hκ hκ₁ hP.acute (isRegion_compl P) hv]
  have hsum : ∑ o ∈ univ.filter (fun o => ¬octantCube (vertexNear N y) o ∈ P),
      octantWeight (vertexNear N y) o (magnified N κ (vertexNear N y) y) =
        1 - sideValue N κ P y := by
    have h := sum_filter_add_sum_filter_not univ
      (fun o => octantCube (vertexNear N y) o ∈ P)
      (fun o => octantWeight (vertexNear N y) o (magnified N κ (vertexNear N y) y))
    rw [sum_octantWeight] at h
    rw [sideValue_eq_sum hκ hκ₁ hv]
    linarith
  rw [← hsum, Finset.sum_mul]
  refine sum_congr (by ext o; simp) fun o ho => ?_
  have hval := hP.sectorValue_eq (N := N) hκ hκ₁ hv o
  rw [if_neg (mem_filter.1 ho).2, sectorValue] at hval
  rw [hsum, ← hval]
  rfl

/-- The level `15 / 16` of the share is the level `1 / 16` of the value. -/
theorem overlapFun_compl_eq_iff (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    overlapFun κ (↑(outerFaces P) : Set Square) (↑P : Set Vertex)ᶜ (latticeCoords N y) = 15 / 16 ↔
      1 / 16 - sideValue N κ P y = 0 := by
  rw [hP.overlapFun_compl_eq hκ hκ₁]
  obtain ⟨-, h₁⟩ := sideValue_mem_Icc (N := N) (P := P) hκ hκ₁ y
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc : cutoff (1 - sideValue N κ P y) ≤ 1 := Real.smoothTransition.le_one _
    have hge : 15 / 16 ≤ 1 - sideValue N κ P y :=
      h.symm.trans_le (mul_le_of_le_one_right (by linarith) hc)
    rw [cutoff_of_ge (by linarith), mul_one] at h
    linarith
  · rw [cutoff_of_ge (by linarith), mul_one]
    linarith

/-- On that level the share changes as one sixteenth less the value does. -/
theorem fderiv_overlapFun_compl (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hy : 1 / 16 - sideValue N κ P y = 0) :
    fderiv ℝ (fun z => overlapFun κ (↑(outerFaces P) : Set Square) (↑P : Set Vertex)ᶜ
        (latticeCoords N z)) y =
      fderiv ℝ (fun z => 1 / 16 - sideValue N κ P z) y := by
  have hS : ContDiff ℝ ∞ (sideValue N κ P) := contDiff_sideValue hκ hκ₁
  have hev : (fun z => overlapFun κ (↑(outerFaces P) : Set Square) (↑P : Set Vertex)ᶜ
      (latticeCoords N z)) =ᶠ[𝓝 y] fun z => 15 / 16 + (1 / 16 - sideValue N κ P z) := by
    filter_upwards [hS.continuous.continuousAt.eventually_lt continuousAt_const
      (show sideValue N κ P y < 1 / 8 by linarith)] with z hz
    rw [hP.overlapFun_compl_eq hκ hκ₁, cutoff_of_ge (by linarith), mul_one]
    ring
  rw [hev.fderiv_eq, fderiv_const_add]

/-- A link cut out by the value and a function, turning with them in the positive sense, is cut
out by the share and the function and turns with these in the same sense. -/
theorem range_and_turning_overlapFun (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {g : Space → ℝ} {σ : ℝ}
    (hσ : 0 < σ) {l : ℕ} {γ : Fin l → ℝ → Space}
    (hγ : (⋃ i, Set.range (γ i)) = {y | 1 / 16 - sideValue N κ P y = 0 ∧ g y = 0})
    (hturn : ∀ i t v w,
      0 < σ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (γ i) t, v, w] →
        0 < fderiv ℝ (fun y => 1 / 16 - sideValue N κ P y) (γ i t) v * fderiv ℝ g (γ i t) w -
          fderiv ℝ (fun y => 1 / 16 - sideValue N κ P y) (γ i t) w * fderiv ℝ g (γ i t) v) :
    let u := fun y => overlapFun κ (↑(outerFaces P) : Set Square) (↑P : Set Vertex)ᶜ
      (latticeCoords N y)
    (⋃ i, Set.range (γ i)) = {y | u y = 15 / 16 ∧ g y = 0} ∧ ∀ i t v w,
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (γ i) t, v, w] →
        0 < fderiv ℝ u (γ i t) v * fderiv ℝ g (γ i t) w -
          fderiv ℝ u (γ i t) w * fderiv ℝ g (γ i t) v := by
  intro u
  refine ⟨hγ.trans (Set.ext fun y => and_congr_left fun _ =>
    (hP.overlapFun_compl_eq_iff hκ hκ₁).symm), fun i t v w h => ?_⟩
  have hy := (hγ.le (Set.mem_iUnion.2 ⟨i, t, rfl⟩)).1
  rw [hP.fderiv_overlapFun_compl hκ hκ₁ hy]
  exact hturn i t v w (mul_pos hσ h)

end IsTwoSided

/-- The boundary of the first level of a signed layout is the interface chain. -/
theorem sum_level_zero_signedLayout (P : Finset Vertex) (σ : Square → Bool) (u v : Vertex) :
    ∑ s ∈ (signedLayout P σ).squares.filter (fun s => (signedLayout P σ).level s = 0),
      ((signedLayout P σ).orientation s : ℤ) * s.boundary u v = interfaceChain P σ u v := by
  rw [interfaceChain]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun s _ => rfl
  cases hs : σ s <;> simp [signedLayout, hs]

/-- **The curve of the first level is one of the link.**  On a fine subdivision, with the overlap
one over it, the boundary of the first level of the sampled layout is a curve of every link that
the value and the function cut out, turning with them in the positive sense. -/
theorem IsSignedInterface.exists_isCurveOf {g : Space → ℝ} (h : IsSignedInterface N P g) :
    ∃ M₁ : ℕ, ∀ M, M₁ ≤ M → ∀ {l : ℕ} (L : Knot.Link 𝓘(ℝ, Space) Space l) (σ : ℝ), 0 < σ →
      (⋃ i, Set.range (L i)) = {y | 1 / 16 - sideValue N (1 / M) P y = 0 ∧ g y = 0} →
      (∀ i t v w,
        0 < σ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, v, w] →
          0 < fderiv ℝ (fun y => 1 / 16 - sideValue N (1 / M) P y) (L i t) v *
              fderiv ℝ g (L i t) w -
            fderiv ℝ (fun y => 1 / 16 - sideValue N (1 / M) P y) (L i t) w *
              fderiv ℝ g (L i t) v) →
      ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l),
        L.toSphere.IsotopicB K →
        ∀ (S : Finset Vertex) (next : Equiv.Perm Vertex), IsCurve S next →
          (∀ u v, ∑ s ∈ (signedLayout (fineCubes M P) (sampledSign (N * M) g)).squares.filter
              (fun s => (signedLayout (fineCubes M P) (sampledSign (N * M) g)).level s = 0),
            ((signedLayout (fineCubes M P) (sampledSign (N * M) g)).orientation s : ℤ) *
              s.boundary u v = curveChain S next u v) →
          IsCurveOf K S next := by
  obtain ⟨κ₀, hκ₀, M₀, hclass⟩ := h.exists_hasCurveClass
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / κ₀)
  refine ⟨max M₀ (k + 1), fun M hM l L σ hσ hrange hturn K hK S next hS hsum => ?_⟩
  have hM₀ : M₀ ≤ M := (le_max_left _ _).trans hM
  have hkM : k + 1 ≤ M := (le_max_right _ _).trans hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.le_add_left 1 k).trans hkM
  have hκ : (0 : ℝ) < 1 / M := by positivity
  have hκ₁ : (1 : ℝ) / M ≤ 1 := by rw [div_le_one (by linarith)]; exact hM1
  have hκle : (1 : ℝ) / M ≤ κ₀ := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_lt_iff₀ hκ₀] at hk
    nlinarith [show (k : ℝ) + 1 ≤ M by exact_mod_cast hkM]
  obtain ⟨hr, ht⟩ := h.twoSided.range_and_turning_overlapFun hκ hκ₁ hσ hrange hturn
  exact ⟨L, hK, hclass _ hκ hκle M hM₀ L hr ht S next hS fun a b =>
    (sum_level_zero_signedLayout _ _ a b).symm.trans (hsum a b)⟩

end FloerLinks.Lattice

end
