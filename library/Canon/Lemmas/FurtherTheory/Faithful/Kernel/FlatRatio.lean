/-
Averages over flat sections of the Verlinde bundles move slowly in the level.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.NormSquare
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.SlowRatio
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Flat

/-!
# Averages over flat sections

Along a path in Teichmüller space the operators of Hitchin's connection of all levels are given by
one second order operator and one function on the circle bundle, up to the factor `1 / 4(k + l)`.
For a flat section `T` of level `k` the average of a fixed function with respect to `|T|²`,
weighted by a function that does not depend on the level, then moves by `O(1/k)`.

## Main results

* `FurtherTheory.Faithful.HasLevelFormula`: the form of the operators.
* `FurtherTheory.Faithful.exists_weight_flat_ratio_le`: the estimate.
-/

open Bundle FlatConnection MeasureTheory Manifold FurtherNotions.ExplicitFormula Set QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- **One formula for all levels**: along every path in Teichmüller space there are real vector
fields `W i` on the circle bundle and complex functions `A i j`, `B i`, `γ`, none depending on the
level `k`, for which `-(∑ W_i (A_ij W_j s) + ∑ B_i W_i s + k γ s) / 4(k + l)` are operators of the
heat equation of level `k` on holomorphic sections; the combinations `∑ A_ij W_j`, `∑ A_ij W_i` and
`∑ B_i W_i` are horizontal of type `(1, 0)`, so that their conjugates kill these sections. -/
def HasLevelFormula : Prop :=
  ∀ (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve c),
    ∃ (N : ℕ) (W : Fin N → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p)
      (A : Fin N → Fin N → ℝ × IrrTotal Q → ℂ) (B : Fin N → ℝ × IrrTotal Q → ℂ)
      (γ : ℝ × IrrTotal Q → ℂ),
      (∀ i, ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
        fun p => (⟨p, W i p⟩ : TangentBundle (𝓡 (moduliDim g n + 1)) (IrrTotal Q))) ∧
      (∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞ (A i j)) ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞ (B i)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞ γ ∧
      ∀ k : ℕ+, ∃ u, HasHeatLaws Q k u ∧
        ∀ t, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
          (∀ i p, ∑ j, conj (A i j (t, p)) * fieldDeriv (W j) s p = 0) ∧
          (∀ j p, ∑ i, conj (A i j (t, p)) * fieldDeriv (W i) s p = 0) ∧
          (∀ p, ∑ i, conj (B i (t, p)) * fieldDeriv (W i) s p = 0) ∧
          ∀ p, u (c t) (markingVelocity c t) s p =
            -(∑ i, fieldDeriv (W i) (fun y => ∑ j, A i j (t, y) * fieldDeriv (W j) s y) p +
              ∑ i, B i (t, p) * fieldDeriv (W i) s p + k * (γ (t, p) * s p)) /
                (4 * (k + Nat.gcd n d.val))

/-- The derivative of the square of the norm of a complex function of time. -/
theorem hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => Complex.normSq (f s)) (2 * (conj (f t) * f').re) t := by
  have hr : HasDerivAt (fun s => (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hi : HasDerivAt (fun s => (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  refine ((hr.mul hr).add (hi.mul hi)).congr_deriv ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

variable {Q} [CompactSpace (IrrTotal Q)] [MeasurableSpace (IrrTotal Q)] [BorelSpace (IrrTotal Q)]
  (G : ContMDiffRiemannianMetric (𝓡 (moduliDim g n + 1)) ∞
    (EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (fun p : IrrTotal Q => TangentSpace (𝓡 (moduliDim g n + 1)) p))

/-- **Averages over flat sections move by `O(1/k)`** along a path in Teichmüller space. -/
theorem exists_weight_flat_ratio_le (hF : HasLevelFormula Q)
    (hU : ∀ k, IsUniqueUpToScalars Q k) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) :
    ∃ w : ℝ × IrrTotal Q → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ q, 0 < w q) ∧
      ∀ f : IrrTotal Q → ℝ, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℝ) ∞ f → ∃ C, 0 ≤ C ∧
        ∀ (k : ℕ+) u, HasHeatLaws Q k u →
          ∀ T : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ, Q.IsFlatSection k u T →
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
            (fun q : ℝ × IrrTotal Q => T (c q.1) q.2) →
          |(∫ p, f p * (w (1, p) * Complex.normSq (T (c 1) p)) ∂(Riemannian.volumeMeasure G)) /
              (∫ p, w (1, p) * Complex.normSq (T (c 1) p) ∂(Riemannian.volumeMeasure G)) -
            (∫ p, f p * (w (0, p) * Complex.normSq (T (c 0) p)) ∂(Riemannian.volumeMeasure G)) /
              (∫ p, w (0, p) * Complex.normSq (T (c 0) p) ∂(Riemannian.volumeMeasure G))| ≤
            C / k := by
  have : T2Space Q.Total := Q.t2
  obtain ⟨N, W, A, B, γ, hW, hA, hB, hγ, hu₀⟩ := hF c hc
  have hre : ∀ {a : ℝ × IrrTotal Q → ℂ},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞ a →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℝ) ∞ fun q => (a q).re := fun ha =>
    Complex.reCLM.contDiff.contMDiff.comp ha
  obtain ⟨w, hw, hw0, hest⟩ := exists_weight_ratio_sub_le G hW (fun i j => hre (hA i j))
    (fun i => hre (hB i)) (hre hγ) (Nat.gcd n d.val : ℝ)
  refine ⟨w, hw, hw0, fun f hf => ?_⟩
  obtain ⟨C, hC, hCf⟩ := hest f hf
  refine ⟨C, hC, fun k u hu T hT hTs => ?_⟩
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 k.pos
  have hkl : (0 : ℝ) < k + (Nat.gcd n d.val : ℝ) := by positivity
  obtain ⟨u₀, hu₀', hf₀⟩ := hu₀ k
  choose a ha using hT.2.2 c hc
  choose b hb using hU k u₀ u hu₀' hu c hc
  refine (hCf k hkl (fun q => Complex.normSq (T (c q.1) q.2)) (contMDiff_normSq hTs)
    (fun q => Complex.normSq_nonneg _) (fun t => ?_) (fun t => 2 * (a t + b t).re)
    fun t p => ?_).trans (div_le_div_of_nonneg_left hC hk (le_add_of_nonneg_right (by positivity)))
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 (hT.1 (c t) (hc.1 t)).2
    exact ⟨p, fun h => hp (Complex.normSq_eq_zero.1 h)⟩
  · have hmem := (hT.1 (c t) (hc.1 t)).1
    obtain ⟨h₁, h₂, h₃, e⟩ := hf₀ t _ hmem
    refine (hasDerivAt_normSq (ha t p)).congr_deriv ?_
    have hs : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (T (c t)) := hmem.1.1
    have hre := re_conj_mul_eq_fieldOperators hW hA B t hs h₁ h₂ h₃ p
    rw [hb t _ hmem p, e p, ← hre]
    set z := T (c t) p
    set D := ∑ i, fieldDeriv (W i) (fun y => ∑ j, A i j (t, y) * fieldDeriv (W j) (T (c t)) y) p +
      ∑ i, B i (t, p) * fieldDeriv (W i) (T (c t)) p
    have hcast : (4 * ((k : ℕ) + (Nat.gcd n d.val : ℕ)) : ℂ) =
        ((4 * ((k : ℕ) + (Nat.gcd n d.val : ℕ)) : ℝ) : ℂ) := by push_cast; rfl
    have e1 : conj z * (-(D + (k : ℕ) * (γ (t, p) * z)) / (4 * ((k : ℕ) + (Nat.gcd n d.val : ℕ))) +
        b t * z + a t * z) =
        -(conj z * D + ((k : ℕ) : ℝ) * (Complex.normSq z * γ (t, p))) /
          ((4 * ((k : ℕ) + (Nat.gcd n d.val : ℕ)) : ℝ) : ℂ) + Complex.normSq z * (a t + b t) := by
      rw [hcast, Complex.normSq_eq_conj_mul_self]
      push_cast
      ring
    rw [e1, Complex.add_re, Complex.div_ofReal_re, Complex.neg_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    field_simp
    ring

end FurtherTheory.Faithful

end
