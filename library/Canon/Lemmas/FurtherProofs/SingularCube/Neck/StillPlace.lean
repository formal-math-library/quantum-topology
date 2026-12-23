/-
The cylinder over the link of a host.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeZeros
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubePlace

/-!
# The place of a static neck

In the cylinder over a host the link stands still.  It consists of the core of the solid torus and
of the part in the ball.  The inside of a neck which goes round both lies over the place.

## Main results

* `FurtherProofs.SingularCube.IsHost.isPlaceSurface`: the cylinder over the link.
* `FurtherProofs.SingularCube.IsNeckMap.snd_mem_place`: the inside of a neck.
-/

open scoped Manifold ContDiff Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **The cylinder over the link of a host** in the coordinates of the place. -/
theorem IsHost.isPlaceSurface {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    [SigmaCompactSpace Y] {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
    {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T} {S : InstantonKnot.MetricFrame (𝓡 3) Y 3}
    {C : ConeStructure (𝓡 3) Y} {q : X ≃ₜ Y} {ε m : ℝ} {Ψ : Circle × ℂ → Y}
    (h : IsHost F S C q ε m Ψ) {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ p, ‖p‖ ≤ m → (Ψ (tonguePoint ε p) ∈ C.zeros ↔ p ∈ P)) (hε : 0 < ε) (hm : 5 ≤ m)
    (hεm : 2 * ε * m < 1) :
    IsPlaceSurface ε m {x | x.2 ∈ P}
      ((fun p : ℝ × (Circle × ℂ) => Ψ p.2) ⁻¹' C.zeros)
      (fun i => (fun p : ℝ × (Circle × ℂ) => Ψ p.2) ⁻¹' C.source i)
      fun i => C.equation i ∘ fun p => Ψ p.2 := by
  refine ⟨(C.isEquationSystem.comp_isLocalDiffeomorph h.isLocalDiffeomorph).comp_of_surjective
      (φ := Prod.snd) contMDiff_snd fun p v => ?_,
    C.isClosed_zeros.preimage (h.isLocalDiffeomorph.contMDiff.continuous.comp continuous_snd),
    fun p => C.exists_mem_source _, fun {i p} hi hp => ?_, fun {p} hp hpS => ?_,
    fun {t p} hp h0 h1 h2 hpS => ?_, fun {t p} hp _ => hP p hp⟩
  · rw [mfderiv_snd]
    exact ⟨(0, v), rfl⟩
  · exact (h.isConformalAt (by simp [hp]) hi).comp (φ := Prod.snd) (x := p) contMDiff_snd
  · refine (h.eq_zero_or (.inl hp) hpS).resolve_right ?_
    rintro ⟨p', hp', h1⟩
    exact hp.not_gt (h1 ▸ one_lt_norm_tonguePoint hε hεm (mem_closedBall_zero_iff.1 hp'))
  · obtain h4 | ⟨p', hp', h4⟩ := h.eq_zero_or (.inr ⟨p, .inr ⟨h0, h1, h2⟩, rfl⟩) hpS
    · exact neg_ne_zero.2 (Complex.exp_ne_zero _) h4
    · rw [mem_closedBall_zero_iff] at hp'
      exact hp.not_ge (eq_of_tonguePoint_eq hε (by linarith) hεm h0 h1 h2 hp' h4.symm ▸ hp')

/-- The inside of a neck lies over the place. -/
theorem IsNeckMap.snd_mem_place {ε m K : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)}
    {f : ℝ × (Circle × ℂ) → ℝ} (h : IsNeckMap K ε j f) (hK : 0 < K) (hK' : K ≤ 1 / 2) (hm : 5 ≤ m)
    (hKm : 27 / K ^ 2 + 6 ≤ m ^ 2) {p : ℝ × (Circle × ℂ)} (hp : f p ≤ 0) :
    p.2 ∈ place (√3 * ε) m := by
  obtain ⟨-, h2⟩ := h.of_nonpos p hp
  rcases h2 with h2 | ⟨x, y, rfl, h3, h4⟩
  · exact .inl h2
  set v : EuclideanSpace ℝ (Fin 3) := !₂[x 1, y, x 2] with hv
  have h5 : tonguePoint (√3 * ε) ((√3)⁻¹ • v) = tonguePoint ε v := by
    rw [← tonguePoint_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul,
      tonguePoint_smul]
  have h6 (i : Fin 3) : ((√3)⁻¹ • v) i = v i / √3 := (div_eq_inv_mul _ _).symm
  have h7 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine .inr ⟨(√3)⁻¹ • v, ?_, h5⟩
  rcases le_or_gt y 0 with hy | hy
  · have h8 : |y / √3| = -y / √3 := by
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy (by positivity)), neg_div]
    have h9 : -y / 3 ≤ -y / √3 := by
      gcongr
      · linarith
      · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    right
    rw [h6, h6, h6, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    refine ⟨div_nonpos_of_nonpos_of_nonneg hy (by positivity), ?_, ?_⟩
    · rw [show 2 * (√3 * ε) * (v 1 / √3) = 2 * ε * v 1 by field_simp]
      exact h3
    · show x 1 ^ 2 / 3 + x 2 ^ 2 / 3 ≤ m + |y / √3|
      nlinarith [sq_nonneg (x 0)]
  · left
    have h8 : y ≤ 9 / K := (le_div_iff₀' hK).2 (by linarith [sq_nonneg ‖x‖])
    have h9 : y ^ 2 ≤ 81 / K ^ 2 := by
      refine (pow_le_pow_left₀ hy.le h8 2).trans_eq ?_
      rw [div_pow]
      norm_num
    have h10 : 81 / K ^ 2 = 3 * (27 / K ^ 2) := by ring
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h6, h6, h6, div_pow, div_pow, div_pow,
      Real.sq_sqrt (by norm_num)]
    show x 1 ^ 2 / 3 + y ^ 2 / 3 + x 2 ^ 2 / 3 ≤ m ^ 2
    nlinarith [sq_nonneg (x 0), mul_pos hK hy]

end FurtherProofs.SingularCube
