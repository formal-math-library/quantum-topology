/-
Surfaces on which the first label is trivial.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PhaseStack
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.AnyFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.CircleFibres
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.ParallelHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Sheet
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.TopSheets
import Canon.Lemmas.FurtherProofs.PropertyP.End.OrientedFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.ClassFunctions
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.DualCurves
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.OddPairs

/-!
# Surfaces on which the first label is trivial

A surface on which the first label is one is visible if those are on which the two labels have an
odd product.  In the product of the surface and a circle there are visible fibres of this second
kind, which are the union of another such fibre and of three parallel copies of the surface.

## Main results

* `FurtherProofs.PropertyP.isDiscVisible_of_isCrossing`
* `FurtherProofs.PropertyP.isDiscVisible_of_left_eq_one`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Counting} {α : ℝ} {σ : ℤ → Finset ℂ}

/-- A surface on which the first label is one, with a map to the circle which crosses the second
label once, is visible if those are on which the two labels have an odd product. -/
theorem isDiscVisible_of_isCrossing (hn : IsInvariant n) (hα : 0 < α) (hσ : IsSpectrum n α σ)
    (hs : SplitsHoles n)
    (h : ∀ K : SurfaceNeck, 0 < K.complexity → (∃ (o : Manifold.Orientation (𝓡 2) K) (m : ℤ),
      Odd m ∧ circlePairing o K.left K.right = m) → K.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α)
    {K : SurfaceNeck} (hK : 0 < K.complexity) (hK1 : K.left = 1) {g : K → ℂ}
    (hg : IsCrossing g K.right) : K.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α := by
  obtain ⟨N, _, _, _, _, _, _, J, hJ⟩ := exists_isCircleProduct K
  obtain ⟨p, -, hp⟩ := hJ.exists_comp_eq (I := 𝓡 2) contMDiff_fst fun _ _ => rfl
  obtain ⟨z, hz', hz⟩ := hJ.exists_map (g := fun _ => 1) (θ := id) (d := 1) contMDiff_const
    (fun _ => norm_one) contDiff_id (by simp)
  replace hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I) := fun q => by simpa using hz q.1 q.2
  obtain ⟨f, hf, hfJ⟩ := hJ.exists_frame K.isStableFrame
  obtain ⟨o, -, -⟩ := exists_orientedFrame hf
  obtain ⟨oK, -⟩ := K.exists_odd
  obtain ⟨ψ, r, hψ, hr, hψ1⟩ := hJ.exists_label hz
  have hb : IsCircleMap fun x => K.right (p x) :=
    ⟨K.contMDiff_right.comp (hJ.contMDiff_proj hp), fun _ => K.norm_right _⟩
  have hπ := Real.two_le_pi
  have hJ1 := hJ.isCollar hz one_pos (by linarith)
  have hA (τ : ℝ) : IsCircleMap fun x => Complex.exp (-τ * Complex.I) * z x := by
    simpa using (IsCircleMap.exp (f := fun _ => -τ) contMDiff_const).mul hz'
  -- a sheet in a small part of the collar
  obtain ⟨η, hη, hηr⟩ : ∃ η > 0, 10 * η < r := ⟨r / 20, by linarith [hr.1], by linarith [hr.1]⟩
  have key {τ : ℝ} (hτ : |τ| < 5 * η) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ G : N → ℂ,
      (∀ s, ∀ t ∈ Ioo (τ - η) 1, G (J (s, t)) = g s * (1 * Complex.exp (k * t * Complex.I))) →
      ∃ (t₀ ρ : ℝ) (G' : N → ℂ) (μ ν : ℝ → ℝ), |t₀| < r ∧ HasMoreSheet (fun x => K.right (p x))
        (fun x => Complex.exp (-t₀ * Complex.I) * z x) G' G (fun q => J (q.1, t₀ + q.2)) ρ g μ ν ∧
        ∀ s, ∀ t ∈ Ioo (τ + η) 1, G' (J (s, t)) = g s * (1 * Complex.exp (k * t * Complex.I)) := by
    obtain ⟨hτ1, hτ2⟩ := abs_lt.1 hτ
    obtain ⟨k₀, h₀⟩ := hJ1.exists_hasMoreSheet (g := g) (τ := τ) hb.contMDiff.continuous
      hb.norm_eq_one (by linarith) (by simpa only [hp] using hg) hη
      ⟨by linarith [hr.2], by linarith [hr.2]⟩
    refine ⟨k₀, fun k hk G hG => ?_⟩
    obtain ⟨t₀, ρ, G', μ, ν, ht, H⟩ := h₀ k hk norm_one fun s t ht =>
      hG s t ⟨ht.1, by linarith [ht.2, hr.2]⟩
    have hρ := H.isCollar.pos
    obtain ⟨ht1, ht2⟩ := abs_lt.1 ((lt_add_of_pos_right _ hρ).trans ht)
    refine ⟨t₀, ρ, G', μ, ν, abs_lt.2 ⟨by linarith, by linarith⟩, H, fun s t h => (H.eq_off _
      ?_).symm.trans (hG s t ⟨by linarith [h.1], h.2⟩)⟩
    have h1 : -(t₀ : ℂ) * Complex.I + t * Complex.I = (t - t₀ : ℝ) * Complex.I := by
      push_cast
      ring
    rw [hz, ← Complex.exp_add, h1, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2]
    · exact le_abs.2 (.inl (by linarith [h.1, le_abs_self (t₀ - τ)]))
    · constructor <;> linarith [h.1, h.2, hr.2]
  -- three sheets
  obtain ⟨k₁, h₁⟩ := key (τ := -(4 * η)) (by rw [abs_neg, abs_of_pos] <;> linarith)
  obtain ⟨k₂, h₂⟩ := key (τ := 0) (by rw [abs_zero]; linarith)
  obtain ⟨k₃, h₃⟩ := key (τ := 4 * η) (by rw [abs_of_pos] <;> linarith)
  obtain ⟨k, hk, hk₁, hk₂, hk₃⟩ : ∃ k : ℕ, 0 < k ∧ k₁ ≤ k ∧ k₂ ≤ k ∧ k₃ ≤ k :=
    ⟨k₁ + k₂ + k₃ + 1, by omega⟩
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨t₁, r₁, G₁, μ₁, ν₁, ht₁, H₁, e₁⟩ := h₁ k hk₁ (fun x => g (p x) * z x ^ k) fun s t _ => by
    rw [hp, hz, ← Complex.exp_nat_mul, one_mul, mul_assoc]
  obtain ⟨t₂, r₂, G₂, μ₂, ν₂, ht₂, H₂, e₂⟩ := h₂ k hk₂ G₁ fun s t ht =>
    e₁ s t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨t₃, r₃, G₃, μ₃, ν₃, ht₃, H₃, -⟩ := h₃ k hk₃ G₂ fun s t ht =>
    e₂ s t ⟨by linarith [ht.1], ht.2⟩
  -- the cylinder with holes along them
  have hG := hJ.isCircleMap_mul hp hz hg.contMDiff hg.norm_eq_one (k := k)
  obtain ⟨c, hc, hgc⟩ := hg.exists_degree_one
  have hpos : 0 < complexity fun x => g (p x) * z x ^ k := by
    rw [hJ.complexity_eq hp hz hg.contMDiff hg.norm_eq_one oK hc hgc]
    exact mul_pos (Int.natCast_pos.2 hk) hK
  have hG₂ := H₂.isCircleMap (hA t₂) (H₁.isCircleMap (hA t₁) hG)
  have hAK : complexity (fun x => Complex.exp (-t₁ * Complex.I) * z x) = K.complexity :=
    H₁.isCollar.complexity_eq
  have hrot (τ : ℝ) (x : N) : Complex.exp (-τ * Complex.I) * z x =
      z x * Complex.exp ((-τ : ℝ) * Complex.I) := by
    rw [mul_comm, Complex.ofReal_neg]
  have H : IsStack (fun x => z x * Complex.exp (ψ x * Complex.I)) (fun x => K.right (p x))
      [(1 / 5, fun x => Complex.exp (-t₁ * Complex.I) * z x),
        (2 / 5, fun x => Complex.exp (-t₂ * Complex.I) * z x),
        (3 / 5, fun x => Complex.exp (-t₃ * Complex.I) * z x), (4 / 5, G₃)] :=
    ((((IsStack.mk (hz'.mul (.exp hψ)) hb (by simp)).cons (by norm_num) (by norm_num)
      (H₃.isCircleMap (hA t₃) hG₂)).cons (by norm_num) (by norm_num) (hA t₃)).cons (by norm_num)
        (by norm_num) (hA t₂)).cons (by norm_num) (by norm_num) (hA t₁)
  obtain ⟨X, j, hj, l, i, hX, hl, hlj, hgr⟩ := exists_hasGrowth_of_hasMoreSheet o hn hα hσ hs
    (fun x _ => hJ.mfderiv_ne_zero hp hz hg.contMDiff hg.norm_eq_one hk x)
    (hJ.isConnected hp hz hg.contMDiff hg.norm_eq_one hc hgc) (hA t₁) (hA t₂) H₁ H₂ H₃
    ⟨fun _ => t₁ - t₂, contMDiff_const, fun x => by
      rw [mul_right_comm, ← Complex.exp_add]
      push_cast
      ring_nf⟩ (hAK ▸ hK) hpos
    (hJ.isVisible hp hz hn hα hσ h o oK hK K.contMDiff_right K.norm_right hg hψ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG₂ H hf
    (hJ.isNormalField hp hz K.isStableFrame hfJ hg.contMDiff hg.norm_eq_one hk)
  refine IsProductCollar.isDiscVisible hn H (by norm_num) hz' ?_ hf
    (K.isStableFrame.contMDiff_normalField.comp (hJ.contMDiff_proj hp))
    (fun _ => K.isStableFrame.normal_mul_self _) (hJ1.mono hr.1 hr.2) ⟨K.isStableFrame,
      fun i s t _ => hfJ i (s, t), fun s t _ => ?_, fun s t ht => ?_, fun s t _ => ?_⟩ (fun s => ?_)
    (fun s => ?_) hX hj hl hlj (F := ⟨_, hA t₁⟩) (hrot t₁) (by simpa only [hAK] using hgr)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨-t₁, by rwa [abs_neg], hrot t₁⟩, ⟨-t₂, by rwa [abs_neg], hrot t₂⟩,
      ⟨-t₃, by rwa [abs_neg], hrot t₃⟩⟩
  · exact congrArg (normalField K.normal) (hp _)
  · exact (hψ1 s t ht).trans (hψ1 s 0 ⟨neg_lt_zero.2 hr.1, hr.1⟩).symm
  · rw [hp, hp]
  · exact (hψ1 s 0 ⟨neg_lt_zero.2 hr.1, hr.1⟩).trans (congrFun hK1 s).symm
  · rw [hp]

/-- **Surfaces on which the first label is trivial** are visible if those are on which the two
labels have an odd product. -/
theorem isDiscVisible_of_left_eq_one (hn : IsInvariant n) (hα : 0 < α) (hσ : IsSpectrum n α σ)
    (hs : SplitsHoles n) (hH : HasBandHoles n)
    (h : ∀ K : SurfaceNeck, 0 < K.complexity → (∃ (o : Manifold.Orientation (𝓡 2) K) (m : ℤ),
      Odd m ∧ circlePairing o K.left K.right = m) → K.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α)
    {K : SurfaceNeck} (hK : 0 < K.complexity) (hK1 : K.left = 1) :
    K.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α := by
  obtain ⟨o, u, m, hu, hu1, hm, hum⟩ := K.exists_odd
  obtain ⟨i, hi⟩ := exists_isOfType o
  have hi2 : 2 ≤ i := by
    have h1 : K.complexity = -AlgebraicTopology.eulerCharacteristic K := rfl
    have h2 := hi.eulerCharacteristic_eq_of_compact.2
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := exists_abs_circlePairing_eq_one o hi (by omega)
  obtain ⟨m', hm', habm⟩ : ∃ m' : ℤ, Odd m' ∧
      (circlePairing o (fun s => (a s : ℂ)) fun s => b s) = m' := by
    rcases (abs_eq zero_le_one).1 hab with h1 | h1
    · exact ⟨1, odd_one, by simpa using h1⟩
    · exact ⟨-1, odd_one.neg, by simpa using h1⟩
  obtain ⟨Θ, r, t, -, ht, hΘ⟩ := exists_diffeomorph_sq_mul_eq o o hi hi hu hu1 K.contMDiff_right
    K.norm_right ha (fun _ => Circle.norm_coe _) hb (fun _ => Circle.norm_coe _) hm hm' hum habm
  obtain ⟨η, hη, hg⟩ := exists_isCrossing o ha (fun _ => Circle.norm_coe _) hb
    (fun _ => Circle.norm_coe _) (hasDualCurves_of_two_le hi hi2) hab
  let K' : SurfaceNeck :=
    { K with
      right := fun s => b s
      contMDiff_right := hb
      norm_right := fun _ => Circle.norm_coe _
      exists_odd := ⟨o, _, m', ha, fun _ => Circle.norm_coe _, hm', habm⟩ }
  have hK' : K'.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α :=
    isDiscVisible_of_isCrossing hn hα hσ hs h (K := K') hK hK1 hg
  refine hK'.of_labels hn hH (by decide) ?_ ?_ (K' := K) Θ (r := fun _ => 1) (t := t)
    continuous_const ht.continuous (fun s => ?_) fun s => (hΘ s).2.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  · intro i
    fin_cases i <;> norm_num [abs_lt]
  · show K.left (Θ s) = 1 ^ 2 * K.left s
    rw [hK1]
    simp

end FurtherProofs.PropertyP
