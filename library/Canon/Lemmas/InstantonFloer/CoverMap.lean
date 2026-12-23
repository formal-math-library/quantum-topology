/-
Endomorphisms of the tangent spaces of a branched double cover, given by their matrices.
-/
import Canon.Lemmas.InstantonFloer.BranchLift
import Canon.Lemmas.FurtherProofs.SingularCobordism.CoverPoints

/-!
# Endomorphisms of a branched double cover

A matrix gives an endomorphism of each tangent space of a double cover branched along a surface, by
the frame `coverFrame`.

## Main definitions and results

* `coverMap s₀ s₁ ζ (q, K)`: the endomorphism at `q` with the matrix `K`.
* `coverFrame_mulVec`: the components of a tangent vector of the double cover.
* `nhdsWithin_compl_le`: points off the surface lie under points of the double cover.
-/

open Matrix Filter Topology
open scoped Quaternion ContDiff

noncomputable section

namespace SingularInstanton

open FurtherProofs.SingularCube (frameComponents frameComponents_sum frameComponents_add
  frameComponents_smul)

/-- Smoothness of a family of linear maps, on each vector. -/
theorem contDiffAt_clm_of_apply {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : D → E →L[ℝ] F} {x : D}
    (h : ∀ y, ContDiffAt ℝ n (fun x => f x y) x) : ContDiffAt ℝ n f x := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp x (contDiffAt_pi.2 fun i => h _)

variable {S U : Set (ℝ × ℍ[ℝ])} {s₀ s₁ : Fin 4 → ℝ} {ζ : ℝ → ℍ[ℝ] → ℂ} {p₀ : ℝ × ℍ[ℝ]}

variable (s₀ s₁) in
/-- The components of a vector of the double cover in the frame. -/
def coverComponents (x : ℍ[ℝ]) (ξ : ℝ × ℍ[ℝ] × ℂ) : Fin 4 → ℝ :=
  ![s₀ ⬝ᵥ frameComponents x ξ.1 ξ.2.1, s₁ ⬝ᵥ frameComponents x ξ.1 ξ.2.1, ξ.2.2.re, ξ.2.2.im]

theorem coverComponents_add (x : ℍ[ℝ]) (ξ η : ℝ × ℍ[ℝ] × ℂ) :
    coverComponents s₀ s₁ x (ξ + η) = coverComponents s₀ s₁ x ξ + coverComponents s₀ s₁ x η := by
  simp [coverComponents, frameComponents_add, dotProduct_add]

theorem coverComponents_smul (x : ℍ[ℝ]) (r : ℝ) (ξ : ℝ × ℍ[ℝ] × ℂ) :
    coverComponents s₀ s₁ x (r • ξ) = r • coverComponents s₀ s₁ x ξ := by
  simp [coverComponents, frameComponents_smul, dotProduct_smul]

variable (s₀ s₁ ζ) in
/-- The endomorphism with the matrix `K` in the frame of the double cover. -/
def coverMap (r : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 × Fin 4 → ℝ)) :
    (ℝ × ℍ[ℝ] × ℂ) →L[ℝ] (ℝ × ℍ[ℝ] × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => coverVector s₀ s₁ ζ r.1
        (Matrix.of (fun i j => r.2 (i, j)) *ᵥ coverComponents s₀ s₁ r.1.2.1 ξ)
      map_add' := fun ξ η => by rw [coverComponents_add, mulVec_add, coverVector_add]
      map_smul' := fun r ξ => by
        rw [coverComponents_smul, mulVec_smul, coverVector_smul, RingHom.id_apply] }

/-- A vector by its components. -/
theorem coverVector_eq_sum (q : ℝ × ℍ[ℝ] × ℂ) (a : Fin 4 → ℝ) :
    coverVector s₀ s₁ ζ q a = ∑ i, a i • coverVector s₀ s₁ ζ q (Pi.single i 1) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ × ℍ[ℝ] × ℂ :=
    ⟨⟨coverVector s₀ s₁ ζ q, coverVector_add q⟩, coverVector_smul q⟩
  have h : L a = _ := congrArg L (pi_eq_sum_univ' a)
  simp only [map_sum, map_smul] at h
  exact h

/-- The endomorphism depends smoothly on the point and on the matrix. -/
theorem contDiffAt_coverMap (hζ : IsSurfaceFunctionOn S U ζ) {q : ℝ × ℍ[ℝ] × ℂ}
    (hq : (q.1, q.2.1) ∈ overCylinder U)
    (h : (surfaceCoframe s₀ s₁ ζ (toCylinder (q.1, q.2.1))).det ≠ 0) (K : Fin 4 × Fin 4 → ℝ) :
    ContDiffAt ℝ 1 (coverMap s₀ s₁ ζ) (q, K) := by
  refine contDiffAt_clm_of_apply fun ξ => ?_
  have h1 (r : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 × Fin 4 → ℝ)) : coverMap s₀ s₁ ζ r ξ =
      ∑ i, (Matrix.of (fun i j => r.2 (i, j)) *ᵥ coverComponents s₀ s₁ r.1.2.1 ξ) i •
        coverVector s₀ s₁ ζ r.1 (Pi.single i 1) := coverVector_eq_sum _ _
  simp only [h1]
  have h2 (i : Fin 4) : ContDiffAt ℝ 1 (fun r : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 × Fin 4 → ℝ) =>
      coverVector s₀ s₁ ζ r.1 (Pi.single i 1)) (q, K) :=
    ((contDiffAt_coverVector hζ hq h _).of_le (by simp)).comp (q, K) contDiffAt_fst
  have hx : ContDiff ℝ 1 fun r : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 × Fin 4 → ℝ) => r.1.2.1 := by fun_prop
  have h3 (ν : Fin 4) : ContDiff ℝ 1 fun r : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 × Fin 4 → ℝ) =>
      frameComponents r.1.2.1 ξ.1 ξ.2.1 ν := by
    refine Fin.cases contDiff_const (fun k => ?_) ν
    exact (hx.mul contDiff_const).inner ℝ contDiff_const
  have h4 (s : Fin 4 → ℝ) : ContDiff ℝ 1 fun r : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 × Fin 4 → ℝ) =>
      s ⬝ᵥ frameComponents r.1.2.1 ξ.1 ξ.2.1 := by
    simp only [dotProduct]
    exact ContDiff.sum fun ν _ => contDiff_const.mul (h3 ν)
  have h5 (j : Fin 4) : ContDiff ℝ 1 fun r : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 × Fin 4 → ℝ) =>
      coverComponents s₀ s₁ r.1.2.1 ξ j := by
    fin_cases j
    exacts [h4 s₀, h4 s₁, contDiff_const, contDiff_const]
  have h6 (i : Fin 4) : ContDiffAt ℝ 1 (fun r : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 × Fin 4 → ℝ) =>
      (Matrix.of (fun i j => r.2 (i, j)) *ᵥ coverComponents s₀ s₁ r.1.2.1 ξ) i) (q, K) := by
    simp only [mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => ContDiffAt.mul
      ((contDiff_apply ℝ ℝ (i, j)).comp contDiff_snd).contDiffAt (h5 j).contDiffAt
  exact ContDiffAt.sum fun i _ => (h6 i).smul (h2 i)

/-- The components of a tangent vector of the double cover. -/
theorem coverComponents_liftVector {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (c : Fin 4 → ℝ) (z : ℂ) :
    coverComponents s₀ s₁ x (liftVector x c z) = ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, z.re, z.im] := by
  simp only [coverComponents, liftVector, frameComponents_sum hx]

/-- The projection of a tangent vector of the double cover, by its components. -/
theorem coverFrame_mulVec {q : ℝ × ℍ[ℝ] × ℂ} (hq : ‖q.2.1‖ = 1)
    (h : (surfaceCoframe s₀ s₁ ζ (q.1, q.2.1)).det ≠ 0) {c : Fin 4 → ℝ} {z : ℂ}
    (hz : 2 * q.2.2 * z = surfaceDeriv ζ (q.1, q.2.1) c) :
    coverFrame s₀ s₁ ζ q *ᵥ ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, z.re, z.im] = c := by
  have h1 : branchMatrix q.2.2 *ᵥ ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, z.re, z.im] =
      surfaceCoframe s₀ s₁ ζ (q.1, q.2.1) *ᵥ c := by
    rw [branchMatrix_mulVec, surfaceCoframe_mulVec, ← hz]
    rfl
  rw [coverFrame, toCylinder_of_norm_eq_one (p := (q.1, q.2.1)) hq, ← mulVec_mulVec, h1,
    mulVec_mulVec, Matrix.nonsing_inv_mul _ h.isUnit, one_mulVec]

/-- A surface has no inner points. -/
theorem neBot_nhdsWithin_compl (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U)
    (hp : ‖p₀.2‖ = 1) : (𝓝[{p | ‖p.2‖ = 1 ∧ p ∉ S}] p₀).NeBot := by
  refine ⟨fun h => ?_⟩
  have hp0 : toCylinder p₀ = p₀ := toCylinder_of_norm_eq_one hp
  have hpU : p₀ ∈ overCylinder U := ⟨fun h0 => by simp [h0] at hp, by rw [hp0]; exact hp₀.2⟩
  have h1 : ∀ᶠ p in 𝓝 p₀, ‖p.2‖ = 1 → p ∈ S := by
    rw [← empty_mem_iff_bot, mem_nhdsWithin_iff_eventually] at h
    exact h.mono fun p hp h1 => by_contra fun h2 => hp ⟨h1, h2⟩
  have h2 : Tendsto toCylinder (𝓝 p₀) (𝓝 p₀) := by
    have := (contDiffOn_toCylinder.contDiffAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds hpU.1)).continuousAt.tendsto
    rwa [hp0] at this
  have h3 : (fun p : ℝ × ℍ[ℝ] => ζ p.1 (‖p.2‖⁻¹ • p.2)) =ᶠ[𝓝 p₀] fun _ => 0 := by
    filter_upwards [h2.eventually h1, (isOpen_overCylinder hζ.1).mem_nhds hpU] with p hp hpU
    have hn := norm_toCylinder hpU.1
    exact (hζ.2.2.1 _ _ hn hpU.2).2 (hp hn)
  obtain ⟨c, hc⟩ := hζ.2.2.2 p₀ hp₀ 1
  rw [surfaceDeriv_eq_fderiv hp ((differentiableAt_const 0).congr_of_eventuallyEq h3),
    h3.fderiv_eq] at hc
  simp at hc

/-- Points off the surface lie under points of the double cover. -/
theorem nhdsWithin_compl_le (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U) (hp : ‖p₀.2‖ = 1) :
    𝓝[{p | ‖p.2‖ = 1 ∧ p ∉ S}] p₀ ≤
      map (fun q : ℝ × ℍ[ℝ] × ℂ => (q.1, q.2.1)) (branchFilter U ζ p₀) := by
  intro s hs
  obtain ⟨O, hO, hpO, hOs⟩ := FurtherProofs.Orbifold.exists_forall_mem_doubleCover hζ hp hp₀.2
    (P := fun v => v ∈ doubleCover U ζ ∧ v.2.2 ≠ 0 → (v.1, v.2.1) ∈ s) fun w hw => by
      rw [(hζ.2.2.1 _ _ hp hp₀.2).2 hp₀.1, sq_eq_zero_iff] at hw
      subst hw
      exact mem_nhdsWithin_iff_eventually.1 hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hO.inter hζ.1).mem_nhds ⟨hpO, hp₀.2⟩),
    self_mem_nhdsWithin] with p hpO hpS
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = ζ p.1 p.2 := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  exact hOs (p.1, p.2, w) ⟨hpS.1, hpO.1, hw⟩ ⟨⟨hpS.1, hpO.2, hw⟩, fun h0 => hpS.2
    ((hζ.2.2.1 _ _ hpS.1 hpO.2).1 (by rw [← hw]; simpa using h0))⟩

/-- There are points of the double cover near each branch point. -/
theorem neBot_branchFilter (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U) (hp : ‖p₀.2‖ = 1) :
    (branchFilter U ζ p₀).NeBot := by
  have := neBot_nhdsWithin_compl hζ hp₀ hp
  exact map_neBot_iff _ |>.1 (this.mono (nhdsWithin_compl_le hζ hp₀ hp))

end SingularInstanton
