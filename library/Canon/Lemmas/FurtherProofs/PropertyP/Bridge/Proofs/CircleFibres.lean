/-
Visible fibres in the product of a surface and a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.CyclicFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Fibration
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.SeamSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Tube
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Complement

/-!
# Visible fibres in the product of a surface and a circle

Let `p` and `z` be the projections of the product of a surface and a circle, and `g` a map of the
surface to the circle which crosses the second label once.  The map with the values
`g (p x) * z x ^ k` is a fibration.  On its fibres `z` and the second label have an odd product, so
that they are visible if all surfaces with this property are.

## Main results

* `FurtherProofs.PropertyP.IsCircleProduct.exists_label`
* `FurtherProofs.PropertyP.IsCircleProduct.isVisible`
* `FurtherProofs.PropertyP.IsCircleProduct.isNormalField`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.IsCircleProduct

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N}
  (hJ : IsCircleProduct J) {p : N → S} (hp : ∀ q, p (J q) = q.1) {z : N → ℂ}
  (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) {g : S → ℂ} {k : ℕ}

include hJ hz

/-- The map of the circle is homotopic to one which is constant next to the surface. -/
theorem exists_label : ∃ (ψ : N → ℝ) (r : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ψ ∧ r ∈ Ioc 0 1 ∧
    ∀ s, ∀ t ∈ Ioo (-r) r, z (J (s, t)) * Complex.exp (ψ (J (s, t)) * Complex.I) = 1 := by
  have hπ := Real.two_le_pi
  have hz' := hJ.isCircleMap hz
  have hJ1 := hJ.isCollar hz one_pos (by linarith)
  obtain ⟨χ, r, hr, hχ, -, hχ1, hχt⟩ := hJ1.exists_cutoff hz'
  refine ⟨fun x => χ x • -(z x).arg, r, contMDiff_of_tsupport fun x hx => ?_, hr, fun s t ht => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hχt (tsupport_smul_subset_left χ _ hx)
    refine (hχ _).smul (ContMDiffAt.neg ((Manifold.contDiffAt_arg ?_).comp_contMDiffAt
      (hz'.contMDiff _)))
    rw [hz, Complex.mem_slitPlane_iff_arg, ← hz, hJ1.arg_apply (by linarith) q.1 hq]
    exact ⟨(hq.2.trans_le (by linarith)).ne, hz'.ne_zero _⟩
  · have h1 : (z (J (s, t))).arg = t := hJ1.arg_apply (by linarith) s
      ⟨by linarith [ht.1, hr.2], by linarith [ht.2, hr.2]⟩
    beta_reduce
    rw [h1, hχ1 s t ht, hz, one_smul, ← Complex.exp_add]
    simp

include hp

/-- **The fibres of the maps which turn along the circles are visible.** -/
theorem isVisible [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {n : Counting}
    (hn : IsInvariant n) {α : ℝ} (hα : 0 < α) {σ : ℤ → Finset ℂ} (hσ : IsSpectrum n α σ)
    (h : ∀ K : SurfaceNeck, 0 < K.complexity → (∃ (o : Manifold.Orientation (𝓡 2) K) (m : ℤ),
      Odd m ∧ circlePairing o K.left K.right = m) → K.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α)
    (o : Manifold.Orientation (𝓡 3) N) (o' : Manifold.Orientation (𝓡 2) S)
    (hS : 0 < -AlgebraicTopology.eulerCharacteristic S) {r : S → ℂ}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r) (hr1 : ∀ s, ‖r s‖ = 1) (hg : IsCrossing g r) {ψ : N → ℝ}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ψ) [NeZero k] :
    IsVisible n α N (fun x => z x * Complex.exp (ψ x * Complex.I)) (fun x => r (p x))
      fun x => g (p x) * z x ^ k := by
  have hz' := hJ.isCircleMap hz
  have ha := hz'.mul (.exp hψ)
  have hb : IsCircleMap fun x => r (p x) := ⟨hr.comp (hJ.contMDiff_proj hp), fun _ => hr1 _⟩
  have hG := hJ.isCircleMap_mul hp hz hg.contMDiff hg.norm_eq_one (k := k)
  have hG0 := hJ.mfderiv_ne_zero hp hz hg.contMDiff hg.norm_eq_one (NeZero.pos k)
  obtain ⟨c, hc, hgc⟩ := hg.exists_degree_one
  have hpos : 0 < complexity fun x => g (p x) * z x ^ k := by
    rw [hJ.complexity_eq hp hz hg.contMDiff hg.norm_eq_one o' hc hgc]
    exact mul_pos (Int.natCast_pos.2 (NeZero.pos k)) hS
  obtain ⟨R, _, _, _, _, _, _, J', ρ, hJ', hρ⟩ := exists_isCollar hG.contMDiff hG.norm_eq_one
    (fun x _ => hG0 x) (hJ.isConnected hp hz hg.contMDiff hg.norm_eq_one hc hgc)
  obtain ⟨oR⟩ := hJ'.nonempty_orientation hρ.le hG.contMDiff o
  have hJ0 : ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => J' (s, 0) :=
    hJ'.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨m, hm, ham⟩ : ∃ m : ℤ, Odd m ∧ circlePairing oR
      (fun s => z (J' (s, 0)) * Complex.exp (ψ (J' (s, 0)) * Complex.I))
      (fun s => r (p (J' (s, 0)))) = m := by
    obtain ⟨m, hm, hgm⟩ := hg.exists_odd hr hr1 o'
    obtain ⟨ε, hε⟩ := hJ.exists_circlePairing_eq hp hz hg.contMDiff hg.norm_eq_one hJ' o' oR
    have h1 := hε (a := fun _ => 1) contMDiff_const (fun _ => norm_one) hr hr1 1 0
    rw [circlePairing_one o' hr hr1, circlePairing_swap o' hg.contMDiff hg.norm_eq_one hr hr1,
      hgm] at h1
    refine ⟨ε * -m, Int.odd_mul.2 ⟨?_, hm.neg⟩, (circlePairing_mul_exp_left oR (hψ.comp hJ0)
      (hz'.contMDiff.comp hJ0) (fun _ => hz'.norm_eq_one _) (hb.contMDiff.comp hJ0)
        fun _ => hb.norm_eq_one _).trans (Eq.trans ?_ (h1.trans ?_))⟩
    · rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
    · simp [Function.comp_def]
    · simp
  have hodd : ∃ (o : Manifold.Orientation (𝓡 2) R) (u : R → ℂ) (m : ℤ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ s, ‖u s‖ = 1) ∧ Odd m ∧
        circlePairing o u (fun s => r (p (J' (s, 0)))) = m :=
    ⟨oR, _, m, ha.contMDiff.comp hJ0, fun _ => ha.norm_eq_one _, hm, ham⟩
  refine (hJ'.isCutVisible hn hρ.le hG hG0 ha hb hodd fun hf =>
    h _ (lt_of_lt_of_eq hpos hJ'.complexity_eq) ⟨oR, m, hm, ham⟩).isVisible_of_isCollar hn hα hσ hJ'
      hρ.le hpos hodd fun δ hδ hδρ => ((hJ'.shift hG hρ.le hδ
        (by linarith)).isPreconnected_ne_one_or_exists_exp (by linarith)
          (hG.shift δ).contMDiff.continuous (hG.shift δ).norm_eq_one).resolve_right ?_
  rintro ⟨β, hβ, h1⟩
  obtain ⟨θ, hθ, hθ1, hθc⟩ := hgc
  have hcJ : Continuous fun t => J (c t, 0) :=
    hJ.isLocalDiffeomorph.contMDiff.continuous.comp (hc.continuous.prodMk continuous_const)
  refine zero_ne_one (HasDegree.unique (c := fun t => J (c t, 0)) ⟨_, hβ.comp hcJ, fun t => ?_,
    fun t => h1 _⟩ ⟨fun t => θ t + δ / Real.pi, hθ.add continuous_const, fun t => ?_, fun t => ?_⟩)
  · simp [hc.periodic t]
  · simp only [hθ1]
    ring
  · rw [shiftAngle, hp, hz, hθc, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, mul_one,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp

/-- The normal of the surface is a complex structure for which the fibres of the maps which turn
along the circles are complex curves. -/
theorem isNormalField [IsManifold (𝓡 2) ∞ S] {ν : Fin 3 → S → ℝ}
    {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s} (h : IsStableFrame (𝓡 2) ν u)
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : ∀ i q, mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
      ((u i q.1, ν i q.1) : EuclideanSpace ℝ (Fin 2) × ℝ) = f i (J q))
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ s, ‖g s‖ = 1) (hk : 0 < k) :
    IsNormalField f (fun x => g (p x) * z x ^ k) fun x => normalField ν (p x) := by
  refine ⟨h.contMDiff_normalField.comp (hJ.contMDiff_proj hp), fun _ => h.normal_mul_self _,
    hJ.surjective.forall.2 fun q hq => ?_⟩
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
  have h1 : (ν 0 q.1 • f 0 (J q) + ν 1 q.1 • f 1 (J q) + ν 2 q.1 • f 2 (J q) :
      EuclideanSpace ℝ (Fin 3)) = D (0, 1) := by
    have h2 : ∑ i, ν i q.1 • ((u i q.1, ν i q.1) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1) :=
      Prod.ext ((Prod.fst_sum ..).trans (h.sum_smul q.1))
        ((Prod.snd_sum ..).trans (h.sum_mul_self q.1))
    rw [← h2, map_sum, Fin.sum_univ_three]
    simp only [← hf, map_smul]
    rfl
  have hGJ (t : ℝ) : g (p (J (q.1, t))) * z (J (q.1, t)) ^ k =
      g q.1 * Complex.exp (t * (k * Complex.I)) := by
    rw [hp, hz, ← Complex.exp_nat_mul, mul_left_comm]
  have h2 := (((hJ.isCircleMap_mul hp hz hg hg1 (k := k)).contMDiff.mdifferentiableAt (x := J q)
    (by simp)).hasMFDerivAt.comp q
      (hJ.isLocalDiffeomorph.contMDiff.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt).comp q.2
        ((hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2))
  have h3 : HasDerivAt (fun t : ℝ => g q.1 * Complex.exp (t * (k * Complex.I))) (k * Complex.I)
      q.2 := ((((hasDerivAt_id q.2).ofReal_comp.mul_const (k * Complex.I)).cexp).const_mul
        (g q.1)).congr_deriv (by
    rw [← mul_assoc, id, ← hGJ q.2, hq]
    simp)
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2
    (h3.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq (.of_forall hGJ))) (1 : ℝ)
  have h5 : (normalField ν (p (J q))).imI • f 0 (J q) + (normalField ν (p (J q))).imJ • f 1 (J q) +
      (normalField ν (p (J q))).imK • f 2 (J q) = D (0, 1) := by
    rw [hp]
    exact h1
  rw [h5]
  refine lt_of_lt_of_eq (Nat.cast_pos.2 hk) (Eq.trans ?_ (congrArg Complex.im h4).symm)
  show (k : ℝ) = ((1 : ℝ) • (k * Complex.I : ℂ)).im
  simp

end FurtherProofs.PropertyP.IsCircleProduct
