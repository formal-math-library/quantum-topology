/-
The place of a tube between two strands of a link.
-/
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InnerPlace
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.BandTube

/-!
# The place of a tube

Two strands of a link are joined by a band and separated again.  This happens in the inner part of a
solid torus with a tongue round the component of one of the strands.  The other strand is a segment
in the ball at the end of the tongue.

## Main result

* `FurtherProofs.SingularCube.exists_bandPlace`
-/

open scoped Manifold ContDiff
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {n : ℕ} {K : Knot.Link (𝓡 3) Y n} {i : Fin n} {U P O : Set Y}
  {β : ℂ × ℝ → Y} {f : Y → ℂ} {m : ℝ}

/-- The points of the tongue which are opposite to the arc, at the distance of the strand. -/
private theorem tonguePoint_snd_eq_iff {ε : ℝ} (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : |ε * p 0| < Real.pi) (h2 : |ε * p 2| < Real.pi) :
    (tonguePoint ε p).2 = -Real.exp (1 / 2) ↔ p 1 = 0 ∧ p 2 = 0 := by
  have h3 (h : p 1 = 0 ∧ p 2 = 0) : (tonguePoint ε p).2 = -Real.exp (1 / 2) := by
    simp [tonguePoint, h.1, h.2]
  refine ⟨fun h => ?_, h3⟩
  have h4 : tonguePoint 1 (ε • p) = tonguePoint 1 (ε • !₂[p 0, 0, 0]) := by
    rw [tonguePoint_smul, tonguePoint_smul]
    exact Prod.ext rfl (h.trans (by simp [tonguePoint]))
  have h5 := injOn_tonguePoint_of_abs_lt ⟨h0, h2⟩ ⟨h0, by simpa using Real.pi_pos⟩ h4
  have h6 := smul_right_injective _ hε.ne' h5
  exact ⟨congrArg (· 1) h6, congrArg (· 2) h6⟩

/-- **The place of a tube.**  A solid torus round a component of a link reaches another strand of
the link along a band. -/
theorem exists_bandPlace (o : Manifold.Orientation (𝓡 3) Y) (hβ : IsBand U K.carrier β)
    (hc : ∀ z ∈ bandRegion, β (z, 0) ∈ range (K i) ↔ z.re = 1)
    (hf : IsEquation (𝓡 3) K.carrier f)
    (hfβ : ∀ y : ℝ, |y| ≤ 7 / 2 → IsConformalAt 𝓘(ℝ, ℂ × ℝ) (f ∘ β)
      (fun p => (⟨p.1.re - 1, p.2⟩ : ℂ)) (⟨1, y⟩, 0)) (hP : IsOpen P) (hcP : range (K i) ⊆ P)
    (hβP : β '' (closure bandRegion ×ˢ Icc (-1 / 2) (1 / 2)) ⊆ P) (hO : IsOpen O)
    (hcO : range (K i) ⊆ O) (hm : 5 ≤ m) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ Ψ : Circle × ℂ → Y,
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ ∧ Injective Ψ ∧
      ((Orientation.euclidean 3).Preserves o fun p => Ψ (tonguePoint 1 p)) ∧ range Ψ ⊆ P ∧
      (range fun a => Ψ (a, 0)) = range (K i) ∧ Ψ '' {x | ‖x.2‖ ≤ 1} ⊆ O ∧
      (∀ a, IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (f ∘ Ψ) Prod.snd (a, 0)) ∧
      (∀ x ∈ place ε m, Ψ x ∈ K.carrier → x.2 = 0 ∨ x ∈ tonguePoint ε '' closedBall 0 m) ∧
      (∀ p, ‖p‖ ≤ m → Ψ (tonguePoint ε p) ∈ range β ∧
        (Ψ (tonguePoint ε p) ∈ K.carrier ↔ p 1 = 0 ∧ p 2 = 0)) ∧
      (fun z => β (z, 0)) '' bandCore ⊆ Ψ '' innerPlace ε := by
  have hcr : range (K.toCircle i) = range (K i) := K.range_toCircle i
  obtain ⟨r, hr, hT⟩ := exists_bandTube (K.isSmoothEmbedding_toCircle i) hβ
    (hcr ▸ subset_iUnion (fun i => range (K i)) i) (by rwa [hcr]) hf hfβ hP (hcr ▸ hcP) hβP hO
    (hcr ▸ hcO)
  refine ⟨min (r ^ 2) (1 / m ^ 2), by positivity, fun ε hε hεε₀ => ?_⟩
  -- the orientation
  obtain ⟨Ψ, hΨ, hΨi, ho, hΨP, hΨc, hΨO, hΨf, hΨ1, hΨr, hΨ3⟩ : ∃ Ψ : Circle × ℂ → Y,
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ ∧ Injective Ψ ∧
      ((Orientation.euclidean 3).Preserves o fun p => Ψ (tonguePoint 1 p)) ∧ range Ψ ⊆ P ∧
      (range fun a => Ψ (a, 0)) = range (K i) ∧ Ψ '' {x | ‖x.2‖ ≤ 1} ⊆ O ∧
      (∀ a, IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (f ∘ Ψ) Prod.snd (a, 0)) ∧
      (∀ x, ‖x.2‖ ≤ 1 → Ψ x ∈ K.carrier → x.2 = 0) ∧
      (∀ (θ : ℝ) (v : ℂ), |θ| ≤ r → v.re < 0 → Ψ (Circle.exp θ, v) ∈ range β ∧
        (Ψ (Circle.exp θ, v) ∈ K.carrier ↔ v = -Real.exp (1 / 2))) ∧
      ∀ z ∈ bandCore, ∃ θ s : ℝ, |θ| < ε ∧ 0 ≤ s ∧ s ≤ Real.exp (1 / 2) ∧
        Ψ (Circle.exp θ, -s) = β (z, 0) := by
    obtain ⟨Ψ, hΨ, hΨi, hΨP, hΨc, hΨO, hΨf, hΨ1, hΨr, hΨ3⟩ := hT ε hε
    rw [hcr] at hΨc
    rcases preserves_or_preserves_turnCore o hΨ with ho | ho
    · exact ⟨Ψ, hΨ, hΨi, ho, hΨP, hΨc, hΨO, hΨf, hΨ1, hΨr, hΨ3⟩
    refine ⟨Ψ ∘ turnCore, fun x => IsLocalDiffeomorphAt.comp (𝓡 3) Y (turnCore.isLocalDiffeomorph x)
      (hΨ _), hΨi.comp turnCore.injective, ho, (range_comp_subset_range turnCore Ψ).trans hΨP, ?_,
      ?_, fun a => (hΨf a⁻¹).comp (x := (a, 0)) turnCore.contMDiff, fun x => hΨ1 (turnCore x),
      fun θ v hθ hv => ?_, fun z hz => ?_⟩
    · rw [← hΨc, ← (Equiv.inv Circle).surjective.range_comp fun a => Ψ (a, 0)]
      rfl
    · rintro _ ⟨x, hx, rfl⟩
      exact hΨO ⟨turnCore x, hx, rfl⟩
    · have h1 := hΨr (-θ) v (by rwa [abs_neg]) hv
      rwa [Circle.exp_neg] at h1
    · obtain ⟨θ, s, hθ, hs, hs', h1⟩ := hΨ3 z hz
      refine ⟨-θ, s, by rwa [abs_neg], hs, hs', ?_⟩
      show Ψ ((Circle.exp (-θ))⁻¹, -s) = _
      rw [Circle.exp_neg, inv_inv, h1]
  have hm2 : ε * m ^ 2 ≤ 1 := (le_div_iff₀ (by positivity)).1 (hεε₀.trans (min_le_right _ _))
  have hεm : ε * m ≤ 1 / 5 := by
    nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ε * m)]
  have hε5 : ε ≤ 1 / 25 := by nlinarith
  have hsmall {a : ℝ} (ha : (ε * a) ^ 2 ≤ ε) : |ε * a| ≤ 1 / 5 :=
    abs_le_of_sq_le_sq (ha.trans (by linarith)) (by norm_num)
  have key (p : EuclideanSpace ℝ (Fin 3)) (h0 : (ε * p 0) ^ 2 ≤ ε) (h2 : (ε * p 2) ^ 2 ≤ ε) :
      Ψ (tonguePoint ε p) ∈ range β ∧ (Ψ (tonguePoint ε p) ∈ K.carrier ↔ p 1 = 0 ∧ p 2 = 0) := by
    have hπ := Real.pi_gt_three
    have h3 := abs_le.1 (hsmall h2)
    have h4 := mul_pos (Real.exp_pos (1 / 2 + ε * p 1)) (Real.cos_pos_of_mem_Ioo (x := ε * p 2)
      ⟨by linarith, by linarith⟩)
    have h5 := hΨr (ε * p 0) (tonguePoint ε p).2
      (abs_le_of_sq_le_sq (h0.trans (hεε₀.trans (min_le_left _ _))) hr.le)
      (by simpa [tonguePoint, Complex.exp_re] using h4)
    exact ⟨h5.1, h5.2.trans (tonguePoint_snd_eq_iff hε ((hsmall h0).trans_lt (by linarith))
      ((hsmall h2).trans_lt (by linarith)))⟩
  have hball {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) (j : Fin 3) : (ε * p j) ^ 2 ≤ ε := by
    have h1 : p j ^ 2 ≤ m ^ 2 := sq_le_sq' (neg_le_of_abs_le ((PiLp.norm_apply_le p j).trans hp))
      (le_of_abs_le ((PiLp.norm_apply_le p j).trans hp))
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)]
  refine ⟨Ψ, hΨ, hΨi, ho, hΨP, hΨc, hΨO, hΨf, ?_, fun p hp => key p (hball hp 0) (hball hp 2), ?_⟩
  · rintro x (hx | ⟨p, hp | ⟨hp1, hp2, hp3⟩, rfl⟩) hK
    · exact .inl (hΨ1 x hx hK)
    · exact .inr ⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩
    · rw [abs_of_nonpos hp1] at hp3
      have h1 : ε * (p 0 ^ 2 + p 2 ^ 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hp3 hε.le).trans (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hε.le
      obtain ⟨h3, h4⟩ := (key p (by nlinarith [sq_nonneg (ε * p 2)])
        (by nlinarith [sq_nonneg (ε * p 0)])).2.1 hK
      refine .inr ⟨p, mem_closedBall_zero_iff.2 ((sq_le_sq₀ (norm_nonneg p) (by linarith)).1 ?_),
        rfl⟩
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h3, h4]
      rw [h3, h4] at hp3
      nlinarith
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨θ, s, hθ, hs, hs', h1⟩ := hΨ3 z hz
    refine ⟨_, ?_, h1⟩
    by_cases h : s < 9 / 10
    · exact .inl (by simpa [abs_of_nonneg hs] using h)
    have h2 : 0 < s := by linarith
    have h3 : Real.log s ≤ 1 / 2 := (Real.log_le_iff_le_exp h2).2 hs'
    refine .inr ⟨!₂[θ / ε, (Real.log s - 1 / 2) / ε, 0], ⟨?_, ?_⟩, Prod.ext ?_ ?_⟩
    · have h4 : (θ / ε) ^ 2 < 1 := by
        rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hε, div_lt_one hε]
        exact hθ
      simpa using h4.trans one_lt_two
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le).trans_lt two_pos
    · simp [tonguePoint, mul_div_cancel₀ _ hε.ne']
    · have h4 : (1 / 2 + ε * (((Real.log s - 1 / 2) / ε : ℝ) + (0 : ℝ) * Complex.I) : ℂ) =
          (Real.log s : ℝ) := by
        push_cast
        field_simp [hε.ne']
        ring
      show -Complex.exp (1 / 2 + ε * (((Real.log s - 1 / 2) / ε : ℝ) + (0 : ℝ) * Complex.I)) = -s
      rw [h4, ← Complex.ofReal_exp, Real.exp_log h2]

end FurtherProofs.SingularCube
