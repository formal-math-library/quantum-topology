/-
Smooth fields of endomorphisms that preserve a surface, lifted to a branched double cover.
-/
import Canon.Lemmas.InstantonFloer.CoverFrame
import Canon.Lemmas.InstantonFloer.OrbifoldLipschitz
import Canon.Lemmas.InstantonFloer.RoughFunctions
import Canon.Lemmas.InstantonFloer.SelfDualBound

/-!
# Lifts of endomorphisms to a branched double cover

Let `M` be a smooth field of endomorphisms of the tangent spaces of `ℝ × S³` that carries the
tangent planes of the surface into themselves.  On the double cover `w² = ζ` it has a lift off the
branch points, whose entries are bounded but depend on the direction of `w`.

## Main definitions and results

* `branchLift w N`: the lift of the endomorphism `N` by the differential of the square.
* `branchFilter U ζ p₀`: the points of the double cover near the branch point over `p₀`.
* `isBlockwise_branchLift`: the entries of the lift are rough.
* `exists_le_branchLift`: a lower bound for the self-dual part of the lift.
-/

open Matrix Filter Topology Asymptotics
open scoped Quaternion ContDiff

noncomputable section

namespace SingularInstanton

/-- The endomorphism `N`, lifted by the differential of the square. -/
def branchLift (w : ℂ) (N : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c := w.re / ‖w‖
  let s := w.im / ‖w‖
  !![N 0 0, N 0 1, 2 * (w.re * N 0 2 + w.im * N 0 3), 2 * (w.re * N 0 3 - w.im * N 0 2);
    N 1 0, N 1 1, 2 * (w.re * N 1 2 + w.im * N 1 3), 2 * (w.re * N 1 3 - w.im * N 1 2);
    ((2 * w)⁻¹ * ⟨N 2 0, N 3 0⟩).re, ((2 * w)⁻¹ * ⟨N 2 1, N 3 1⟩).re,
      c * c * N 2 2 + c * s * (N 2 3 + N 3 2) + s * s * N 3 3,
      c * c * N 2 3 + c * s * (N 3 3 - N 2 2) - s * s * N 3 2;
    ((2 * w)⁻¹ * ⟨N 2 0, N 3 0⟩).im, ((2 * w)⁻¹ * ⟨N 2 1, N 3 1⟩).im,
      c * c * N 3 2 + c * s * (N 3 3 - N 2 2) - s * s * N 2 3,
      c * c * N 3 3 - c * s * (N 2 3 + N 3 2) + s * s * N 2 2]

/-- The lift of an endomorphism. -/
theorem branchMatrix_mul_branchLift {w : ℂ} (hw : w ≠ 0) (N : Matrix (Fin 4) (Fin 4) ℝ) :
    branchMatrix w * branchLift w N = N * branchMatrix w := by
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h1 : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h2 : Complex.normSq w ≠ 0 := (Complex.normSq_pos.2 hw).ne'
  have h3 : w.re * w.re + w.im * w.im = Complex.normSq w := (Complex.normSq_apply w).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, branchMatrix, branchLift] <;> simp
  · ring
  · ring
  · ring
  · ring
  · field_simp
    linear_combination N 2 0 * h3
  · field_simp
    linear_combination N 2 1 * h3
  · field_simp
    linear_combination (w.re * N 2 2 + w.im * N 2 3) * h1
  · field_simp
    linear_combination (w.re * N 2 3 - w.im * N 2 2) * h1
  · field_simp
    linear_combination N 3 0 * h3
  · field_simp
    linear_combination N 3 1 * h3
  · field_simp
    linear_combination (w.re * N 3 2 + w.im * N 3 3) * h1
  · field_simp
    linear_combination (w.re * N 3 3 - w.im * N 3 2) * h1

variable {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {p₀ : ℝ × ℍ[ℝ]}

variable (U ζ p₀) in
/-- The points of the double cover near the point over `p₀`, without the branch points. -/
def branchFilter : Filter (ℝ × ℍ[ℝ] × ℂ) :=
  𝓝[{q ∈ doubleCover U ζ | q.2.2 ≠ 0}] (p₀.1, p₀.2, 0)

theorem branchFilter_le : branchFilter U ζ p₀ ≤ 𝓝 (p₀.1, p₀.2, 0) := nhdsWithin_le_nhds

/-- The root tends to zero. -/
theorem tendsto_norm_branchFilter :
    Tendsto (fun q : ℝ × ℍ[ℝ] × ℂ => ‖q.2.2‖) (branchFilter U ζ p₀) (𝓝 0) := by
  have h : Continuous fun q : ℝ × ℍ[ℝ] × ℂ => ‖q.2.2‖ := by fun_prop
  simpa using (h.tendsto (p₀.1, p₀.2, 0)).mono_left branchFilter_le

theorem tendsto_base_branchFilter :
    Tendsto (fun q : ℝ × ℍ[ℝ] × ℂ => (q.1, q.2.1)) (branchFilter U ζ p₀) (𝓝 p₀) := by
  have h : Continuous fun q : ℝ × ℍ[ℝ] × ℂ => (q.1, q.2.1) := by fun_prop
  exact (h.tendsto (p₀.1, p₀.2, 0)).mono_left branchFilter_le

theorem eventually_mem_branchFilter :
    ∀ᶠ q in branchFilter U ζ p₀, q ∈ doubleCover U ζ ∧ q.2.2 ≠ 0 := self_mem_nhdsWithin

/-- Half the quotient by the root of a function that vanishes on the surface. -/
theorem isSmall_div (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U) (hp : ‖p₀.2‖ = 1)
    {E : ℝ × ℍ[ℝ] → ℂ} (hE : ContDiffAt ℝ ∞ E p₀)
    (h0 : ∀ᶠ p : ℝ × ℍ[ℝ] in 𝓝 p₀, ζ p.1 (‖p.2‖⁻¹ • p.2) = 0 → E p = 0) :
    IsSmall (branchFilter U ζ p₀) (fun q => ‖q.2.2‖)
        (fun q => ((2 * q.2.2)⁻¹ * E (q.1, q.2.1)).re) ∧
      IsSmall (branchFilter U ζ p₀) (fun q => ‖q.2.2‖)
        (fun q => ((2 * q.2.2)⁻¹ * E (q.1, q.2.1)).im) := by
  have hpU : p₀ ∈ overCylinder U := ⟨fun h0 => by simp [h0] at hp, by
    rw [toCylinder_of_norm_eq_one hp]; exact hp₀.2⟩
  have hg := hζ.2.1.contDiffAt ((isOpen_overCylinder hζ.1).mem_nhds hpU)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  obtain ⟨C, hC, hCO⟩ := exists_norm_sub_le_of_zeros (hg.of_le h2) (hE.of_le h2)
    (fun z => by
      obtain ⟨d, hd⟩ := hζ.2.2.2 p₀ hp₀ z
      exact ⟨_, (surfaceDeriv_eq_fderiv hp (hg.differentiableAt (by simp)) d).symm.trans hd⟩)
    (by simpa [hp] using (hζ.2.2.1 p₀.1 p₀.2 hp hp₀.2).2 hp₀.1) h0
  obtain ⟨O, hO, hCO⟩ := eventually_smallSets.1 hCO
  have hCO := hCO O subset_rfl
  let N (q : ℝ × ℍ[ℝ] × ℂ) : ℂ := (2 * q.2.2)⁻¹ * E (q.1, q.2.1)
  have hl : ∀ᶠ q in branchFilter U ζ p₀, (q ∈ doubleCover U ζ ∧ q.2.2 ≠ 0) ∧ (q.1, q.2.1) ∈ O ∧
      ‖q.2.2‖ ≤ 1 :=
    eventually_mem_branchFilter.and ((tendsto_base_branchFilter.eventually hO).and
      (tendsto_norm_branchFilter.eventually_le_const one_pos))
  have h3 {q : ℝ × ℍ[ℝ] × ℂ} (hq : q ∈ doubleCover U ζ) :
      ζ q.1 (‖q.2.1‖⁻¹ • q.2.1) = q.2.2 ^ 2 := by
    rw [hq.1, _root_.inv_one, one_smul]
    exact hq.2.2.symm
  have h4 : N =O[branchFilter U ζ p₀] fun q => ‖q.2.2‖ := by
    refine .of_bound C (hl.mono fun q ⟨hq, hqO, _⟩ => ?_)
    have h1 := (hCO _ hqO _ hqO).1
    rw [h3 hq.1, norm_pow] at h1
    rw [norm_norm, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, inv_mul_le_iff₀
      (mul_pos two_pos (norm_pos_iff.2 hq.2))]
    nlinarith [mul_nonneg hC (sq_nonneg ‖q.2.2‖)]
  have h5 : (fun q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) => N q.1 - N q.2)
      =O[branchFilter U ζ p₀ ×ˢ branchFilter U ζ p₀] fun q => ‖q.1 - q.2‖ := by
    have key {q q' : ℝ × ℍ[ℝ] × ℂ} (hq : q ∈ doubleCover U ζ) (hqO : (q.1, q.2.1) ∈ O)
        (hq' : q' ∈ doubleCover U ζ) (hqO' : (q'.1, q'.2.1) ∈ O) (h1 : ‖q'.2.2‖ ≤ 1)
        (hqq : ‖q'.2.2‖ ≤ ‖q.2.2‖) : ‖N q - N q'‖ ≤ 3 * C * ‖q - q'‖ := by
      have h4 := hCO _ hqO _ hqO'
      have h5 := hCO _ hqO' _ hqO
      simp only [h3 hq, h3 hq'] at h4 h5
      refine (norm_div_sub_div_le hC h4.1 h5.1 h4.2 (norm_nonneg _) h1 hqq).trans ?_
      have h6 : ‖q.2.2 - q'.2.2‖ ≤ ‖q - q'‖ := (norm_snd_le (q - q').2).trans (norm_snd_le _)
      have h7 : ‖(q.1, q.2.1) - (q'.1, q'.2.1)‖ ≤ ‖q - q'‖ :=
        max_le (norm_fst_le (q - q')) ((norm_fst_le (q - q').2).trans (norm_snd_le _))
      nlinarith
    refine .of_bound (3 * C) ((hl.prod_mk hl).mono fun q hq => ?_)
    rw [norm_norm]
    obtain h1 | h1 := le_total ‖q.2.2.2‖ ‖q.1.2.2‖
    · exact key hq.1.1.1 hq.1.2.1 hq.2.1.1 hq.2.2.1 hq.2.2.2 h1
    · rw [norm_sub_rev, norm_sub_rev q.1]
      exact key hq.2.1.1 hq.2.2.1 hq.1.1.1 hq.1.2.1 hq.1.2.2 h1
  have h6 (L : ℂ →L[ℝ] ℝ) : IsSmall (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) fun q => L (N q) :=
    ⟨(L.isBigO_comp N _).trans h4, ((L.isBigO_comp _ _).congr_left fun q => map_sub L _ _).trans h5⟩
  exact ⟨h6 Complex.reCLM, h6 Complex.imCLM⟩

/-- The length of the root is Lipschitz. -/
theorem isBigO_sub_norm : (fun q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) => ‖q.1.2.2‖ - ‖q.2.2.2‖)
    =O[branchFilter U ζ p₀ ×ˢ branchFilter U ζ p₀] fun q => ‖q.1 - q.2‖ :=
  .of_norm_le fun q => (abs_norm_sub_norm_le _ _).trans
    ((norm_snd_le (q.1 - q.2).2).trans (norm_snd_le (q.1 - q.2)))

/-- The parts of the root are small. -/
theorem isSmall_root (L : ℂ →L[ℝ] ℝ) :
    IsSmall (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) fun q => L q.2.2 := by
  have h : ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => L q.2.2 := L.contDiff.comp (by fun_prop)
  exact ⟨(L.isBigO_comp (fun q : ℝ × ℍ[ℝ] × ℂ => q.2.2) _).norm_right,
    h.contDiffAt.isBigO_sub branchFilter_le⟩

/-- **The lift of a smooth field of endomorphisms** that carries the tangent planes of the surface
into themselves. -/
theorem isBlockwise_branchLift (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U) (hp : ‖p₀.2‖ = 1)
    {M : ℝ × ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ} (hM : ∀ i j, ContDiffAt ℝ ∞ (fun p => M p i j) p₀)
    (h0 : ∀ᶠ p : ℝ × ℍ[ℝ] in 𝓝 p₀, ζ p.1 (‖p.2‖⁻¹ • p.2) = 0 →
      ∀ i j : Fin 4, i.val / 2 = 1 → j.val / 2 = 0 → M p i j = 0) :
    IsBlockwise (branchFilter U ζ p₀) (fun q => ‖q.2.2‖)
      fun q => branchLift q.2.2 (M (q.1, q.2.1)) := by
  have hρ : (fun q : ℝ × ℍ[ℝ] × ℂ => ‖q.2.2‖) =O[branchFilter U ζ p₀] fun _ => (1 : ℝ) :=
    tendsto_norm_branchFilter.isBigO_one ℝ
  have m (i j : Fin 4) : IsRough (branchFilter U ζ p₀) (fun q => ‖q.2.2‖)
      fun q => M (q.1, q.2.1) i j :=
    isRough_of_contDiffAt (x := (p₀.1, p₀.2, (0 : ℂ))) hρ (ContDiffAt.comp (p₀.1, p₀.2, (0 : ℂ))
      (f := fun q : ℝ × ℍ[ℝ] × ℂ => (q.1, q.2.1)) ((hM i j).of_le (by simp)) (by fun_prop))
        branchFilter_le
  have hu := isSmall_root (U := U) (ζ := ζ) (p₀ := p₀) Complex.reCLM
  have hv := isSmall_root (U := U) (ζ := ζ) (p₀ := p₀) Complex.imCLM
  have hne : ∀ᶠ q in branchFilter U ζ p₀, ‖q.2.2‖ ≠ 0 :=
    eventually_mem_branchFilter.mono fun q hq => norm_ne_zero_iff.2 hq.2
  have hc := hu.div hne isBigO_sub_norm
  have hs := hv.div hne isBigO_sub_norm
  have h2 := isRough_const hρ 2
  have e (j : Fin 4) (hj : j.val / 2 = 0) := isSmall_div hζ hp₀ hp
    (E := fun p => ⟨M p 2 j, M p 3 j⟩) (by
      have h1 : (fun p => (⟨M p 2 j, M p 3 j⟩ : ℂ)) =
          fun p => (M p 2 j : ℂ) + M p 3 j * Complex.I :=
        funext fun p => Complex.mk_eq_add_mul_I _ _
      rw [h1]
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p₀ (hM 2 j)).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp p₀ (hM 3 j)).mul contDiffAt_const))
    (h0.mono fun p h hz => Complex.ext (h hz 2 j rfl hj) (h hz 3 j rfl hj))
  have r {f : ℝ × ℍ[ℝ] × ℂ → ℝ} {i j : Fin 4} (hij : i.val / 2 = j.val / 2)
      (h : IsRough (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) f) :
      IsRough (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) f ∧ (i.val / 2 ≠ j.val / 2 →
        IsSmall (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) f) := ⟨h, fun h' => absurd hij h'⟩
  have t {f : ℝ × ℍ[ℝ] × ℂ → ℝ} {i j : Fin 4}
      (h : IsSmall (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) f) :
      IsRough (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) f ∧ (i.val / 2 ≠ j.val / 2 →
        IsSmall (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) f) := ⟨h.isRough hρ, fun _ => h⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact r rfl (m 0 0)
  · exact r rfl (m 0 1)
  · exact t (h2.mul_isSmall ((hu.mul_isRough (m 0 2)).add (hv.mul_isRough (m 0 3))))
  · exact t (h2.mul_isSmall ((hu.mul_isRough (m 0 3)).sub (hv.mul_isRough (m 0 2))))
  · exact r rfl (m 1 0)
  · exact r rfl (m 1 1)
  · exact t (h2.mul_isSmall ((hu.mul_isRough (m 1 2)).add (hv.mul_isRough (m 1 3))))
  · exact t (h2.mul_isSmall ((hu.mul_isRough (m 1 3)).sub (hv.mul_isRough (m 1 2))))
  · exact t (e 0 rfl).1
  · exact t (e 1 rfl).1
  · exact r rfl ((((hc.mul hc).mul (m 2 2)).add ((hc.mul hs).mul ((m 2 3).add (m 3 2)))).add
      ((hs.mul hs).mul (m 3 3)))
  · exact r rfl ((((hc.mul hc).mul (m 2 3)).add ((hc.mul hs).mul ((m 3 3).sub (m 2 2)))).sub
      ((hs.mul hs).mul (m 3 2)))
  · exact t (e 0 rfl).2
  · exact t (e 1 rfl).2
  · exact r rfl ((((hc.mul hc).mul (m 3 2)).add ((hc.mul hs).mul ((m 3 3).sub (m 2 2)))).sub
      ((hs.mul hs).mul (m 2 3)))
  · exact r rfl ((((hc.mul hc).mul (m 3 3)).sub ((hc.mul hs).mul ((m 2 3).add (m 3 2)))).add
      ((hs.mul hs).mul (m 2 2)))

/-- **The self-dual part of the lift** of a smooth field of endomorphisms has a lower bound if the
field turns the vectors of the tangent plane of the surface and of the plane of the equation to the
same side. -/
theorem exists_le_branchLift (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U) (hp : ‖p₀.2‖ = 1)
    {M : ℝ × ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ} (hM : ∀ i j, ContDiffAt ℝ ∞ (fun p => M p i j) p₀)
    (h0 : ∀ᶠ p : ℝ × ℍ[ℝ] in 𝓝 p₀, ζ p.1 (‖p.2‖⁻¹ • p.2) = 0 →
      ∀ i j : Fin 4, i.val / 2 = 1 → j.val / 2 = 0 → M p i j = 0)
    {g : ℝ × ℍ[ℝ] × ℂ → Matrix (Fin 4) (Fin 4) ℝ} {G₀ : Matrix (Fin 4) (Fin 4) ℝ}
    (hgt : ∀ i j, Tendsto (fun q => g q i j) (branchFilter U ζ p₀) (𝓝 (G₀ i j))) (hG : G₀.PosDef)
    (hG' : ∀ i j : Fin 4, i.val / 2 ≠ j.val / 2 → G₀ i j = 0) {σ : ℝ}
    (h₂ : ∀ y z, 0 ≤ σ * (y * (M p₀ 1 0 * y + M p₀ 1 1 * z) - z * (M p₀ 0 0 * y + M p₀ 0 1 * z)))
    (h₃ : ∀ y z, y ≠ 0 →
      0 < σ * (y * (M p₀ 1 0 * y + M p₀ 1 1 * z) - z * (M p₀ 0 0 * y + M p₀ 0 1 * z)))
    (h₄ : ∀ y z, 0 ≤ σ * (y * (M p₀ 3 2 * y + M p₀ 3 3 * z) - z * (M p₀ 2 2 * y + M p₀ 2 3 * z))) :
    ∃ c > 0, ∀ᶠ q in branchFilter U ζ p₀,
      c ≤ σ * (g q * selfDualEnd (g q) (branchLift q.2.2 (M (q.1, q.2.1)))) 1 0 := by
  have hb := isBlockwise_branchLift hζ hp₀ hp hM h0
  have hm (i j : Fin 4) : Tendsto (fun q : ℝ × ℍ[ℝ] × ℂ => M (q.1, q.2.1) i j - M p₀ i j)
      (branchFilter U ζ p₀) (𝓝 0) := by
    have := ((hM i j).continuousAt.tendsto.comp
      (tendsto_base_branchFilter (U := U) (ζ := ζ))).sub_const (M p₀ i j)
    rwa [sub_self] at this
  have hne : ∀ᶠ q in branchFilter U ζ p₀, ‖q.2.2‖ ≠ 0 :=
    eventually_mem_branchFilter.mono fun q hq => norm_ne_zero_iff.2 hq.2
  have hc := ((isSmall_root (U := U) (ζ := ζ) (p₀ := p₀) Complex.reCLM).div hne
    isBigO_sub_norm).isBigO
  have hs := ((isSmall_root (U := U) (ζ := ζ) (p₀ := p₀) Complex.imCLM).div hne
    isBigO_sub_norm).isBigO
  have hmul {f k : ℝ × ℍ[ℝ] × ℂ → ℝ} (hf : f =O[branchFilter U ζ p₀] fun _ => (1 : ℝ))
      (hk : Tendsto k (branchFilter U ζ p₀) (𝓝 0)) :
      Tendsto (fun q => f q * k q) (branchFilter U ζ p₀) (𝓝 0) :=
    (isLittleO_one_iff ℝ).1 (by simpa using hf.mul_isLittleO ((isLittleO_one_iff ℝ).2 hk))
  have hcc := hc.mul hc
  have hcs := hc.mul hs
  have hss := hs.mul hs
  simp only [mul_one] at hcc hcs hss
  have key (i j : Fin 4) (h : i.val / 2 = j.val / 2) :
      Tendsto (fun q => branchLift q.2.2 (M (q.1, q.2.1)) i j - branchLift q.2.2 (M p₀) i j)
        (branchFilter U ζ p₀) (𝓝 0) := by
    have z {k k' k'' f : ℝ × ℍ[ℝ] × ℂ → ℝ} (h1 : Tendsto k (branchFilter U ζ p₀) (𝓝 0))
        (h2 : Tendsto k' (branchFilter U ζ p₀) (𝓝 0)) (h3 : Tendsto k'' (branchFilter U ζ p₀) (𝓝 0))
        (h : ∀ q, k q + k' q + k'' q = f q) : Tendsto f (branchFilter U ζ p₀) (𝓝 0) := by
      have := (h1.add h2).add h3
      rw [add_zero, add_zero] at this
      exact this.congr h
    have a (i j k m : Fin 4) : Tendsto (fun q : ℝ × ℍ[ℝ] × ℂ => (M (q.1, q.2.1) i j - M p₀ i j) +
        (M (q.1, q.2.1) k m - M p₀ k m)) (branchFilter U ζ p₀) (𝓝 0) := by
      simpa using (hm i j).add (hm k m)
    have b (i j k m : Fin 4) : Tendsto (fun q : ℝ × ℍ[ℝ] × ℂ => (M (q.1, q.2.1) i j - M p₀ i j) -
        (M (q.1, q.2.1) k m - M p₀ k m)) (branchFilter U ζ p₀) (𝓝 0) := by
      simpa using (hm i j).sub (hm k m)
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | skip
    · exact hm 0 0
    · exact hm 0 1
    · exact hm 1 0
    · exact hm 1 1
    · exact z (hmul hcc (hm 2 2)) (hmul hcs (a 2 3 3 2)) (hmul hss (hm 3 3)) fun q => by
        simp [branchLift]; ring
    · exact z (hmul hcc (hm 2 3)) (hmul hcs (b 3 3 2 2)) (hmul hss.neg_left (hm 3 2)) fun q => by
        simp [branchLift]; ring
    · exact z (hmul hcc (hm 3 2)) (hmul hcs (b 3 3 2 2)) (hmul hss.neg_left (hm 2 3)) fun q => by
        simp [branchLift]; ring
    · exact z (hmul hcc (hm 3 3)) (hmul hcs.neg_left (a 2 3 3 2)) (hmul hss (hm 2 2)) fun q => by
        simp [branchLift]; ring
  refine exists_le_mul_selfDualEnd (B := M p₀) (A' := fun q => Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then branchLift q.2.2 (M p₀) i j else 0) hgt hG hG'
    (fun i j => (hb i j).1.isBigO) (fun i j => ?_) (.of_forall fun q i j hi hj => ?_) h₂ h₃
    (.of_forall fun q y z => ?_)
  · by_cases h : i.val / 2 = j.val / 2
    · simpa only [of_apply, if_pos h] using key i j h
    · simpa only [of_apply, if_neg h, sub_zero] using
        ((hb i j).2 h).isBigO.trans_tendsto tendsto_norm_branchFilter
  · rw [of_apply, if_pos (hi.trans hj.symm)]
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hi (by decide) |
      exact absurd hj (by decide)
  · refine (h₄ (q.2.2.re / ‖q.2.2‖ * y - q.2.2.im / ‖q.2.2‖ * z)
      (q.2.2.im / ‖q.2.2‖ * y + q.2.2.re / ‖q.2.2‖ * z)).trans_eq (congrArg (σ * ·) ?_)
    simp [branchLift]
    ring

end SingularInstanton
