/-
The orthogonal part of a field of endomorphisms on a branched double cover.
-/
import Canon.Lemmas.InstantonFloer.BranchLift
import Canon.Lemmas.InstantonFloer.OrthogonalLipschitz

/-!
# The orthogonal part on a branched double cover

Let `B` be a smooth field of endomorphisms of the tangent spaces of `ℝ × S³` that carries the
tangent planes of a surface into themselves and turns the vectors of these and of the normal planes
to the same side.  Then the orthogonal part of `B` for an orbifold metric is Lipschitz on the double
cover branched along the surface.

## Main definitions and results

* `coverField s₀ s₁ ζ J`: a field of endomorphisms in the frame of the double cover.
* `isBigO_sub_coverField`: the orthogonal part is Lipschitz.
-/

open Matrix Filter Topology Asymptotics
open scoped Quaternion ContDiff

noncomputable section

namespace SingularInstanton

open FurtherProofs.Orbifold (IsCoverMetric)

/-- The matrix of the involution of the double cover. -/
def branchSign : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, -1, -1]

/-- The involution is its own inverse. -/
theorem branchSign_mul_self : branchSign * branchSign = 1 := by
  rw [branchSign, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The involution changes the sign of the root. -/
theorem branchMatrix_neg (w : ℂ) : branchMatrix (-w) = branchMatrix w * branchSign := by
  ext i j
  rw [branchSign, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [branchMatrix]

/-- The entries between the first two and the last two vectors change their sign. -/
theorem branchSign_conj_apply (N : Matrix (Fin 4) (Fin 4) ℝ) {i j : Fin 4}
    (h : i.val / 2 ≠ j.val / 2) : (branchSign * N * branchSign) i j = -N i j := by
  rw [branchSign, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp

variable {S U : Set (ℝ × ℍ[ℝ])} {s₀ s₁ : Fin 4 → ℝ} {ζ : ℝ → ℍ[ℝ] → ℂ} {p₀ : ℝ × ℍ[ℝ]}

/-- The involution of the double cover. -/
def coverInvolution (q : ℝ × ℍ[ℝ] × ℂ) : ℝ × ℍ[ℝ] × ℂ := (q.1, q.2.1, -q.2.2)

theorem tendsto_coverInvolution :
    Tendsto coverInvolution (branchFilter U ζ p₀) (branchFilter U ζ p₀) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_branchFilter.mono fun q hq =>
    ⟨⟨hq.1.1, hq.1.2.1, (neg_sq q.2.2).trans hq.1.2.2⟩, neg_ne_zero.2 hq.2⟩⟩
  have h : Continuous coverInvolution := by unfold coverInvolution; fun_prop
  simpa [coverInvolution] using (h.tendsto (p₀.1, p₀.2, 0)).mono_left branchFilter_le

theorem isBigO_coverInvolution :
    (fun q => ‖q - coverInvolution q‖) =O[branchFilter U ζ p₀] fun q => ‖q.2.2‖ := by
  refine .of_bound 2 (.of_forall fun q => ?_)
  have : q - coverInvolution q = (0, 0, 2 * q.2.2) := by
    refine Prod.ext (sub_self _) (Prod.ext (sub_self _) ?_)
    show q.2.2 - -q.2.2 = 2 * q.2.2
    ring
  simp [this, Prod.norm_def]

theorem coverFrame_coverInvolution (q : ℝ × ℍ[ℝ] × ℂ) :
    coverFrame s₀ s₁ ζ (coverInvolution q) = coverFrame s₀ s₁ ζ q * branchSign := by
  rw [coverFrame, coverFrame, Matrix.mul_assoc, ← branchMatrix_neg]
  rfl

/-- Off the branch points the frame is positive. -/
theorem det_coverFrame_pos {q : ℝ × ℍ[ℝ] × ℂ} (hq : ‖q.2.1‖ = 1) (hw : q.2.2 ≠ 0)
    (h : 0 < (surfaceCoframe s₀ s₁ ζ (q.1, q.2.1)).det) : 0 < (coverFrame s₀ s₁ ζ q).det := by
  rw [coverFrame, toCylinder_of_norm_eq_one (p := (q.1, q.2.1)) hq, det_mul, det_branchMatrix,
    det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_pos (inv_pos.2 h) (mul_pos four_pos (pow_pos (norm_pos_iff.2 hw) 2))

variable (s₀ s₁ ζ) in
/-- The field `J` of endomorphisms in the frame of the double cover. -/
def coverField (J : Gram4) (q : ℝ × ℍ[ℝ] × ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (coverFrame s₀ s₁ ζ q)⁻¹ * J q.1 q.2.1 * coverFrame s₀ s₁ ζ q

/-- The field at the image of a point under the involution. -/
theorem coverField_coverInvolution (J : Gram4) (q : ℝ × ℍ[ℝ] × ℂ) :
    coverField s₀ s₁ ζ J (coverInvolution q) =
      branchSign * coverField s₀ s₁ ζ J q * branchSign := by
  have h : branchSign⁻¹ = branchSign := inv_eq_left_inv branchSign_mul_self
  rw [coverField, coverFrame_coverInvolution, Matrix.mul_inv_rev, h, coverField]
  simp only [Matrix.mul_assoc]
  rfl

/-- **The orthogonal part of a smooth field** of endomorphisms is Lipschitz on the double cover. -/
theorem isBigO_sub_coverField {G B : Gram4} {Q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) → ℝ}
    (hQ : IsCoverMetric G U ζ Q) (hG : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (G t x).PosDef)
    (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U) (hp : ‖p₀.2‖ = 1)
    (hB : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => B p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0})
    (hT : ∀ p ∈ S ∩ U, ‖p.2‖ = 1 → ∀ c, surfaceDeriv ζ p c = 0 →
      surfaceDeriv ζ p (B p.1 p.2 *ᵥ c) = 0)
    (hdet : 0 < (surfaceCoframe s₀ s₁ ζ p₀).det) {σ : ℝ} (hσ : σ * σ = 1)
    {M₀ : Matrix (Fin 4) (Fin 4) ℝ}
    (hM₀ : surfaceCoframe s₀ s₁ ζ p₀ * B p₀.1 p₀.2 * (surfaceCoframe s₀ s₁ ζ p₀)⁻¹ = M₀)
    (h₂ : ∀ y z, 0 ≤ σ * (y * (M₀ 1 0 * y + M₀ 1 1 * z) - z * (M₀ 0 0 * y + M₀ 0 1 * z)))
    (h₃ : ∀ y z, y ≠ 0 → 0 < σ * (y * (M₀ 1 0 * y + M₀ 1 1 * z) - z * (M₀ 0 0 * y + M₀ 0 1 * z)))
    (h₄ : ∀ y z, 0 ≤ σ * (y * (M₀ 3 2 * y + M₀ 3 3 * z) - z * (M₀ 2 2 * y + M₀ 2 3 * z)))
    (i j : Fin 4) :
    (fun q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) =>
      coverField s₀ s₁ ζ (fun t x => orthogonalPart (G t x) (B t x)) q.1 i j -
        coverField s₀ s₁ ζ (fun t x => orthogonalPart (G t x) (B t x)) q.2 i j)
          =O[branchFilter U ζ p₀ ×ˢ branchFilter U ζ p₀] fun q => ‖q.1 - q.2‖ := by
  obtain h | hne := (branchFilter U ζ p₀).eq_or_neBot
  · simp [h]
  have hs : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (G t x).IsSymm := fun t x hx h =>
    isHermitian_iff_isSymm.1 (hG t x hx h).1
  obtain ⟨g, hg, hg'⟩ := exists_coverGram hQ hs hζ s₀ s₁
  have hp0 : toCylinder p₀ = p₀ := toCylinder_of_norm_eq_one hp
  have hpU : p₀ ∈ overCylinder U := ⟨fun h0 => by simp [h0] at hp, by rw [hp0]; exact hp₀.2⟩
  have hC := contDiffAt_surfaceCoframe (s₀ := s₀) (s₁ := s₁) hζ hpU
  have hdet' : ∀ᶠ q in branchFilter U ζ p₀, 0 < (surfaceCoframe s₀ s₁ ζ (q.1, q.2.1)).det := by
    filter_upwards [tendsto_base_branchFilter.eventually
      (eventually_det_surfaceCoframe hζ hp₀.2 hp hdet), eventually_mem_branchFilter] with q h hq
    exact h hq.1.1
  have hgq := fun i j => hg (p₀.1, p₀.2, 0) hpU (by rw [hp0]; exact hdet.ne') i j
  have hg0 := (hg' (p₀.1, p₀.2, 0) ⟨hp, hp₀.2, by
    simpa using ((hζ.2.2.1 p₀.1 p₀.2 hp hp₀.2).2 hp₀.1).symm⟩ hdet.ne').1
  have hρ : (fun q : ℝ × ℍ[ℝ] × ℂ => ‖q.2.2‖) =O[branchFilter U ζ p₀] fun _ => (1 : ℝ) :=
    tendsto_norm_branchFilter.isBigO_one ℝ
  have hgb : IsBlockwise (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) g := by
    refine fun i j => ⟨isRough_of_contDiffAt hρ ((hgq i j).of_le (by simp)) branchFilter_le,
      fun hij => .of_odd (((hgq i j).of_le (by simp)).isBigO_sub branchFilter_le)
        tendsto_coverInvolution ?_ isBigO_coverInvolution⟩
    filter_upwards [hdet', tendsto_coverInvolution.eventually hdet', eventually_mem_branchFilter,
      tendsto_coverInvolution.eventually eventually_mem_branchFilter] with q h1 h2 h3 h4
    rw [(hg' q h3.1 h1.ne').2 h3.2, (hg' _ h4.1 h2.ne').2 h4.2, coverFrame_coverInvolution,
      transpose_mul, show branchSignᵀ = branchSign from diagonal_transpose _,
      ← branchSign_conj_apply _ hij]
    simp only [Matrix.mul_assoc]
    rfl
  let M (p : ℝ × ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ := surfaceCoframe s₀ s₁ ζ (toCylinder p) *
    B (toCylinder p).1 (toCylinder p).2 * (surfaceCoframe s₀ s₁ ζ (toCylinder p))⁻¹
  have hMp : M p₀ = M₀ := by rw [← hM₀]; simp only [M, hp0]
  have hM (i j : Fin 4) : ContDiffAt ℝ ∞ (fun p => M p i j) p₀ :=
    contDiffAt_mul_apply (contDiffAt_mul_apply hC fun i j => (hB i j).contDiffAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds hpU.1))
      (contDiffAt_inv_apply hC (by rw [hp0]; exact hdet.ne')) i j
  have h0 : ∀ᶠ p : ℝ × ℍ[ℝ] in 𝓝 p₀, ζ p.1 (‖p.2‖⁻¹ • p.2) = 0 →
      ∀ i j : Fin 4, i.val / 2 = 1 → j.val / 2 = 0 → M p i j = 0 := by
    filter_upwards [(isOpen_overCylinder hζ.1).mem_nhds hpU,
      (contDiffAt_det hC).continuousAt.eventually_ne
        (show (surfaceCoframe s₀ s₁ ζ (toCylinder p₀)).det ≠ 0 by rw [hp0]; exact hdet.ne')]
      with p hpU hd hz i j hi hj
    have hn := norm_toCylinder hpU.1
    exact surfaceCoframe_conj_apply hd
      (hT _ ⟨(hζ.2.2.1 _ _ hn hpU.2).1 hz, hpU.2⟩ hn) hi hj
  subst hMp
  have hlow := exists_le_branchLift hζ hp₀ hp hM h0
    (fun i j => (hgq i j).continuousAt.tendsto.mono_left branchFilter_le) hg0 (fun i j hij => ?_)
      h₂ h₃ h₄
  · obtain ⟨c, hc, hlow⟩ := hlow
    have hgl : ∀ᶠ q in branchFilter U ζ p₀, (g q).PosDef := by
      filter_upwards [hdet', eventually_mem_branchFilter] with q h1 h2
      exact (hg' q h2.1 h1.ne').1
    have h1 := isBigO_sub_orthogonalPart branchFilter_le tendsto_norm_branchFilter
      (fun i j => (hgq i j).of_le (by simp)) hg0 hgl hgb
      (isBlockwise_branchLift hζ hp₀ hp hM h0) hc hσ hlow i j
    have h2 : ∀ᶠ q in branchFilter U ζ p₀,
        orthogonalPart (g q) (branchLift q.2.2 (M (q.1, q.2.1))) =
          coverField s₀ s₁ ζ (fun t x => orthogonalPart (G t x) (B t x)) q := by
      filter_upwards [hdet', eventually_mem_branchFilter] with q h1 h2
      have h3 := det_coverFrame_pos h2.1.1 h2.2 h1
      have h4 : branchLift q.2.2 (M (q.1, q.2.1)) =
          (coverFrame s₀ s₁ ζ q)⁻¹ * B q.1 q.2.1 * coverFrame s₀ s₁ ζ q := by
        have h5 := branchMatrix_mul_branchLift h2.2 (M (q.1, q.2.1))
        have h6 : toCylinder (q.1, q.2.1) = (q.1, q.2.1) := toCylinder_of_norm_eq_one h2.1.1
        rw [Matrix.mul_assoc, ← Matrix.nonsing_inv_mul_cancel_left (coverFrame s₀ s₁ ζ q)
          (branchLift _ _) h3.ne'.isUnit]
        congr 1
        simp only [coverFrame, M, h6] at h5 ⊢
        rw [Matrix.mul_assoc, h5]
        simp only [Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ h1.ne'.isUnit]
      have hS := notMem_of_mem_doubleCover hζ h2.1 h2.2
      rw [(hg' q h2.1 h1.ne').2 h2.2, h4, orthogonalPart_changeBasis (hG _ _ h2.1.1 hS) h3]
      rfl
    exact h1.congr' ((h2.prod_mk h2).mono fun q hq =>
      congrArg₂ (fun A B : Matrix (Fin 4) (Fin 4) ℝ => A i j - B i j) hq.1 hq.2) (.refl _ _)
  · exact tendsto_nhds_unique ((hgq i j).continuousAt.tendsto.mono_left branchFilter_le)
      (((hgb i j).2 hij).isBigO.trans_tendsto tendsto_norm_branchFilter)

end SingularInstanton
