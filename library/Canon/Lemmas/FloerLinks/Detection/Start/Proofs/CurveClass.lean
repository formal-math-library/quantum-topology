/-
Lemmas only: the curve of sampled signs is in the class of the level link of the interface.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveSampling.Passes
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveWindowExists
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.LevelWindows

/-!
# The class of the curve of a signed interface

For a small overlap the zeros of the function on the level `15/16` of the rounded outside are a
link near the zeros on the interface.  On a fine subdivision the curve between the sampled signs
is near the same zeros, runs forwards in their windows and crosses each level once, so it is in
the class of that link, turned positively round the gradients of the outside and of the function.

## Main results

* `FloerLinks.Lattice.IsSignedInterface.exists_hasCurveClass`
-/

noncomputable section

open Set Metric Grid Grid.Cubical
open FloerLinks.Detection (outerFaces)
open scoped Manifold InnerProductSpace

namespace FloerLinks.Lattice

variable {N : ℕ} {P : Finset Vertex} {g : Space → ℝ}

/-- **The class of the curve of a signed interface.**  Below some overlap and beyond some
subdivision the boundary of the sampled positive squares is in the class of every link that is
the zero set on the level `15/16` of the rounded outside, turned positively round the two
gradients. -/
theorem IsSignedInterface.exists_hasCurveClass (h : IsSignedInterface N P g) :
    ∃ κ₀, 0 < κ₀ ∧ ∃ M₀ : ℕ, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ M, M₀ ≤ M →
      ∀ {l : ℕ} (L : Knot.Link 𝓘(ℝ, Space) Space l),
        (⋃ i, range (L i)) = {y | overlapFun κ ↑(outerFaces P) (↑P : Set Vertex)ᶜ
          (latticeCoords N y) = 15 / 16 ∧ g y = 0} →
        (∀ i t u v, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (L i) t, u, v] →
          0 < fderiv ℝ (fun y => overlapFun κ ↑(outerFaces P) (↑P : Set Vertex)ᶜ
              (latticeCoords N y)) (L i t) u * fderiv ℝ g (L i t) v -
            fderiv ℝ (fun y => overlapFun κ ↑(outerFaces P) (↑P : Set Vertex)ᶜ
              (latticeCoords N y)) (L i t) v * fderiv ℝ g (L i t) u) →
        ∀ (S : Finset Vertex) (next : Equiv.Perm Vertex), IsCurve S next →
          (∀ a b, interfaceChain (fineCubes M P) (sampledSign (N * M) g) a b =
            curveChain S next a b) →
          FloerLinks.Detection.HasCurveClass S next L := by
  have hN := h.pos
  have hg : Differentiable ℝ g := h.contDiff.differentiable (by simp)
  obtain ⟨ρ, m, hρ, hm, hwin⟩ := h.exists_windows
  obtain ⟨C, R, hR, hRρ, hlevel⟩ := exists_level_windows h hρ hm hwin
  obtain ⟨G, hG⟩ := ((isCompact_interfaceSet (P := P) hN).cthickening (r := ρ))
    |>.exists_bound_of_continuousOn (h.contDiff.continuous_fderiv (by simp)).continuousOn
  obtain ⟨K, hK⟩ := exists_nat_gt (6 * G / m)
  rw [div_lt_iff₀ hm, mul_comm (K : ℝ) m] at hK
  set η := R / (1000 * (C ^ 2 + 1))
  have hη : 0 < η := by positivity
  have hηR : η ≤ R / 1000 := div_le_div_of_nonneg_left hR.le (by norm_num) (by nlinarith)
  have hηC : 200 * C ^ 2 * (2 * η) < R / 2 := by
    have : 1000 * (C ^ 2 + 1) * η = R := mul_div_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨κ₀, hκ₀, hκ⟩ := hlevel η hη
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (((2 * K + 16 : ℕ) : ℝ) / η)
  refine ⟨κ₀, hκ₀, M₀ + 1, fun κ hκpos hκle M hM l L hrange hturn S next hcv hchain => ?_⟩
  obtain ⟨z, w, hz, hW, hzero⟩ := hκ κ hκpos hκle L hrange hturn
  have hMpos : 0 < M := by omega
  set n := N * M
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.mul_pos hN hMpos)
  have hdiv : ∀ x : ℝ, x / n = x * (n : ℝ)⁻¹ := fun x => div_eq_mul_inv x n
  have hμ : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
  have hsmall : ((2 * K + 16 : ℕ) : ℝ) * (n : ℝ)⁻¹ ≤ η := by
    rw [← hdiv, div_le_iff₀ hn0]
    rw [div_lt_iff₀ hη] at hM₀
    have : (M₀ : ℝ) ≤ n := by
      exact_mod_cast le_trans (by omega : M₀ ≤ M) (Nat.le_mul_of_pos_left M hN)
    nlinarith
  push_cast at hsmall
  have hKμ : 0 ≤ (K : ℝ) * (n : ℝ)⁻¹ := by positivity
  set ε := η + ((K + 5 : ℕ) : ℝ) / n
  have hε : ε + (n : ℝ)⁻¹ ≤ 2 * η := by
    simp only [ε, hdiv]
    push_cast
    linarith
  have hedge : ∀ v ∈ S,
      interfaceChain (fineCubes M P) (sampledSign n g) v (next v) = 1 := fun v hv => by
    rw [hchain, curveChain, if_pos ⟨hv, rfl⟩, if_neg fun e => hcv.not_back v hv e.2, sub_zero]
  have hmem : ∀ {a b}, interfaceChain (fineCubes M P) (sampledSign n g) a b ≠ 0 → a ∈ S :=
    fun {a b} hne => by
    rw [hchain, curveChain] at hne
    by_cases ha : a ∈ S ∧ next a = b
    · exact ha.1
    rw [if_neg ha] at hne
    by_cases hb : b ∈ S ∧ next b = a
    · exact hb.2 ▸ (hcv.mem b).1 hb.1
    simp [if_neg hb] at hne
  have hclose : ∀ i s v, ‖(n : ℝ)⁻¹ • latticePoint v - L i s‖ ≤ R / 2 →
      dist (vertexPoint n v) (z i s) ≤ ρ / 4 := fun i s v hv => by
    rw [← dist_eq_norm] at hv
    change dist (vertexPoint n v) (L i s) ≤ _ at hv
    linarith [dist_triangle (vertexPoint n v) (L i s) (z i s), (hz i s).2.2]
  have hroom : ∀ i s v, ‖(n : ℝ)⁻¹ • latticePoint v - L i s‖ ≤ R / 2 →
      dist (vertexPoint n v) (z i s) + 4 / n ≤ ρ := fun i s v hv => by
    rw [hdiv]
    linarith [hclose i s v hv]
  refine FloerLinks.Detection.hasCurveClass_of_windows (W := fun i s => (w i s).direction)
    (C := C) (R := R / 2) (ε := ε) ⟨hW.one_le, half_pos hR, hW.norm_le,
      fun i s j τ hj => hW.advance i s j τ (hj.trans (by linarith)),
      fun i s j τ j' τ' hj hj' => hW.cone i s j τ j' τ' (hj.trans (by linarith))
        (hj'.trans (by linarith))⟩
    (by simp only [ε]; positivity) hμ ?_ hcv (fun v hv => ?_) (fun i => ?_)
    (fun i s v hv hd => ?_) (fun i s v hv hall => ?_) (fun i s u hu v hv hdu hdv h₁ h₂ h₃ h₄ => ?_)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hε (by positivity)) hηC
  · obtain ⟨y, hy, hgy, hvy⟩ := exists_zero_near_of_interfaceChain_ne_zero h.twoSided hN hMpos
      h.contDiff.continuous (v := v) (w := next v) (g := g) (by rw [hedge v hv]; omega)
    obtain ⟨i, t, ht⟩ := hzero y hy hgy
    refine ⟨i, t, ?_⟩
    rw [← dist_eq_norm]
    change dist (vertexPoint n v) (L i t) ≤ _
    rw [show N * M = n from rfl, hdiv] at hvy
    simp only [ε, hdiv]
    push_cast
    linarith [dist_triangle (vertexPoint n v) y (L i t), dist_comm y (L i t)]
  · obtain ⟨hzi, hgz, hLz⟩ := hz i 0
    obtain ⟨a, b, hab, ha⟩ := (w i 0).exists_interfaceChain_ne_zero hN hMpos hg hgz
      (fun x hx => hG x (mem_cthickening_of_dist_le x _ _ _ hzi hx)) hK
      (by rw [show N * M = n from rfl, hdiv]; push_cast; linarith)
    refine ⟨a, hmem hab, 0, ?_⟩
    rw [← dist_eq_norm]
    change dist (vertexPoint n a) (L i 0) ≤ _
    simp only [ε]
    linarith [dist_triangle (vertexPoint n a) (z i 0) (L i 0), dist_comm (z i 0) (L i 0)]
  · rcases (w i s).step hN hMpos h.twoSided hg hm.le (hedge v hv) (hroom i s v hd) with
      ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    norm_num
  · refine not_forall_axis hcv hv (axisIndex (w i s).axisR) fun t => ?_
    have ht := hall t
    rw [zpow_natCast, Equiv.Perm.coe_pow] at ht
    rcases (w i s).step hN hMpos h.twoSided hg hm.le (hedge _ (hcv.level_iterate hv t).1)
      (hroom i s _ ht.1) with ⟨-, up, e⟩ | ⟨e, -⟩
    · exact ⟨up, by rw [Function.iterate_succ_apply']; exact e⟩
    · rw [ht.2] at e
      norm_num at e
  · exact (w i s).eq_of_crossing hN hMpos h.twoSided hg hm.le
      (by rw [show N * M = n from rfl, hdiv]; linarith) (hedge u hu) (hedge v hv)
      (hclose i s u hdu) (hclose i s v hdv) h₁ h₂ h₃ h₄

end FloerLinks.Lattice

end
