/-
A fan near the base point of a circle does not run towards the disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.HalfPlaneGrowth
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanLines

/-!
# A fan near a base point

Near the base point of a circle the disc of the circle is a half of a plane in a chart. Upwards
along the lines of a fan the distance from the disc decreases there at most by a factor close to
one.

## Main results

* `FurtherProofs.KuperbergFramed.exists_equation_of_isFan`: the equation of the disc.
* `FurtherProofs.KuperbergFramed.exists_growth_of_isFanNear`: the distance from the disc.
-/

open Set Filter Topology Kuperberg Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {σ : ℝ} {B S : Set M} {g : ℕ} {γ : Fin g → Circle → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {χ Θ : VecThree → M} {c : VecThree}

/-- **The equation of a disc near a base point**, in a chart in which the disc is a half of a plane:
it vanishes on this half, its square does not decrease upwards along the lines of a fan, and the
first vector of the framing is not between the opposite of the fan and the gradient of the
square. -/
theorem exists_equation_of_isFan (hσ : σ ≠ 0) (hχ : ContinuousAt χ c)
    (hΘ : IsFan F B S γ σ (fun q => χ (c + q)) Θ) (j : Fin g)
    (hp : γ j 1 ∉ Θ '' {v | 0 < σ * v 2}) (hpc : γ j 1 ≠ χ c)
    {φ : OpenPartialHomeomorph M VecThree} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hpφ : γ j 1 ∈ φ.source) (hBS : ∀ᶠ x in 𝓝 (γ j 1), x ∈ B \ S ↔ 0 < φ x 1)
    (hU : ∀ᶠ x in 𝓝 (γ j 1), x ∈ Θ '' {v | 0 < σ * v 2} ↔ 0 < φ x 1 ∧ φ x 0 ≠ 0) :
    ∃ f : M → ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (γ j 1) ∧
      ContDiffAt ℝ ∞ (f ∘ φ.symm) (φ (γ j 1)) ∧ fderiv ℝ (f ∘ φ.symm) (φ (γ j 1)) ≠ 0 ∧
      (∀ᶠ x in 𝓝 (φ (γ j 1)), x 0 = 0 → 0 < x 1 → (f ∘ φ.symm) x = 0) ∧
      ∀ᶠ q in 𝓝 (γ j 1), ∀ v, 0 < σ * v 2 → Θ v = q →
        0 ≤ σ * inner ℝ (gradVec F (f ^ 2) (Θ v)) (fanVelocity F Θ v) ∧
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a * σ) • fanVelocity F Θ v + b • gradVec F (f ^ 2) (Θ v) ≠
          EuclideanSpace.single 0 1 := by
  obtain ⟨f, hf, hdf, hf0, hfan⟩ := hΘ.2.2.2.2.2.2.2.2 j
  set p := γ j 1
  have hφp := φ.map_source hpφ
  have hg : ContDiffAt ℝ ∞ (f ∘ φ.symm) (φ p) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (φ p) ?_
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds hφp)))
    rwa [φ.left_inv hpφ]
  have hg' : fderiv ℝ (f ∘ φ.symm) (φ p) ≠ 0 := fun h => by
    have h2 : f =ᶠ[𝓝 p] (f ∘ φ.symm) ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hpφ] with x hx
      exact congrArg f (φ.left_inv hx).symm
    have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) φ p := ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hpφ)).mdifferentiableAt (by simp)
    refine hdf (h2.mfderiv_eq.trans ((mfderiv_comp p (mdifferentiableAt_iff_differentiableAt.2
      (hg.differentiableAt (by simp))) h3).trans ?_))
    rw [mfderiv_eq_fderiv, h]
    exact ContinuousLinearMap.zero_comp _
  have hlim : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have := φ.continuousAt_symm hφp
    rwa [ContinuousAt, φ.left_inv hpφ] at this
  refine ⟨f, hf, hg, hg', ?_, eventually_of_notMem_fan hσ hχ hΘ hp hpc hfan⟩
  filter_upwards [φ.open_target.mem_nhds hφp, hlim.eventually (hf0.and (hBS.and hU))]
    with x hx hx' hx0 hx1
  refine hx'.1 (hx'.2.1.2 ?_) fun hm => (hx'.2.2.1 hm).2 ?_
  · rwa [φ.right_inv hx]
  · rwa [φ.right_inv hx]

/-- **Near a base point a fan does not run towards the disc**, up to an error: along its lines the
distance from the disc decreases at most by a factor close to one. -/
theorem exists_growth_of_isFanNear [IsManifold (𝓡 3) ∞ M] (hσ : σ = 1 ∨ σ = -1)
    (hχ : ContinuousAt χ c) (hΘ : IsFan F B S γ σ (fun q => χ (c + q)) Θ) (j : Fin g)
    (hp : γ j 1 ∉ Θ '' {v | 0 < σ * v 2}) (hpc : γ j 1 ≠ χ c)
    {φ : OpenPartialHomeomorph M VecThree} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hpφ : γ j 1 ∈ φ.source) (h0 : φ (γ j 1) 0 = 0) (h1 : φ (γ j 1) 1 = 0)
    (hBS : ∀ᶠ x in 𝓝 (γ j 1), x ∈ B \ S ↔ 0 < φ x 1)
    (hU : ∀ᶠ x in 𝓝 (γ j 1), x ∈ Θ '' {v | 0 < σ * v 2} ↔ 0 < φ x 1 ∧ φ x 0 ≠ 0) :
    ∃ C ≥ 0, ∃ O ∈ 𝓝 (γ j 1), ∀ (v : VecThree) (r : ℝ), 0 < σ * v 2 → 0 ≤ r →
      (∀ t ∈ Icc 0 r, Θ (v + t • EuclideanSpace.single 2 σ) ∈ O) →
        |φ (Θ v) 0| * (1 - C * ‖φ (Θ (v + r • EuclideanSpace.single 2 σ)) - φ (Θ v)‖) ≤
          |φ (Θ (v + r • EuclideanSpace.single 2 σ)) 0| := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨f, hf, hg, hg', hg0, hpos⟩ :=
    exists_equation_of_isFan hσ0 hχ hΘ j hp hpc hφ hpφ hBS hU
  set p := γ j 1
  obtain ⟨C, hC, W, hW, hCW⟩ :=
    exists_growth_of_half_plane (hg.of_le ENat.LEInfty.out) hg' h0 h1 hg0
  have hfd : ∀ᶠ x in 𝓝 p, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := by
    obtain ⟨O, hO, hfO⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := 1) (by simp)).1
      (hf.of_le (by simp))
    filter_upwards [interior_mem_nhds.2 hO] with q hq
    exact (hfO.contMDiffAt (mem_interior_iff_mem_nhds.1 hq)).mdifferentiableAt (by simp)
  refine ⟨C, hC, _, hpos.and (hfd.and (hU.and (((φ.continuousAt hpφ).eventually hW).and
    (φ.open_source.mem_nhds hpφ)))), fun v r hv hr hO => ?_⟩
  set u : VecThree := EuclideanSpace.single 2 σ
  have hv' : ∀ t ∈ Icc 0 r, 0 < σ * (v + t • u) 2 := fun t ht => by
    have h2 : σ * (v + t • u) 2 = σ * v 2 + t * (σ * σ) := by
      simp [u]
      ring
    rw [h2, hσσ, mul_one]
    exact add_pos_of_pos_of_nonneg hv ht.1
  have hder : ∀ t ∈ Icc 0 r, HasDerivAt (fun t : ℝ => (f ^ 2) (Θ (v + t • u)))
      (σ * inner ℝ (gradVec F (f ^ 2) (Θ (v + t • u))) (fanVelocity F Θ (v + t • u))) t :=
    fun t ht => hasDerivAt_fanLine F (((hΘ.2.1 _ (hv' t ht)).contMDiffAt
      ((isOpen_half σ).mem_nhds (hv' t ht))).mdifferentiableAt (by simp)) ((hO t ht).2.1.pow 2)
  have hmono : MonotoneOn (fun t : ℝ => (f ^ 2) (Θ (v + t • u))) (Icc 0 r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt)
      fun t ht => ((hO t (interior_subset ht)).1 _ (hv' t (interior_subset ht)) rfl).1
  have h2 := sq_le_sq.1 (hmono (left_mem_Icc.2 hr) (right_mem_Icc.2 hr) hr)
  have hf' : ∀ t ∈ Icc 0 r, (f ∘ φ.symm) (φ (Θ (v + t • u))) = f (Θ (v + t • u)) := fun t ht =>
    congrArg f (φ.left_inv (hO t ht).2.2.2.2)
  have h1' : ∀ t ∈ Icc 0 r, 0 < φ (Θ (v + t • u)) 1 := fun t ht =>
    ((hO t ht).2.2.1.1 (mem_image_of_mem Θ (hv' t ht))).1
  have key := hCW _ (hO 0 (left_mem_Icc.2 hr)).2.2.2.1 _ (hO r (right_mem_Icc.2 hr)).2.2.2.1
    (h1' 0 (left_mem_Icc.2 hr)) (h1' r (right_mem_Icc.2 hr))
    (by rwa [hf' 0 (left_mem_Icc.2 hr), hf' r (right_mem_Icc.2 hr)])
  rwa [zero_smul, add_zero] at key

end FurtherProofs.KuperbergFramed
