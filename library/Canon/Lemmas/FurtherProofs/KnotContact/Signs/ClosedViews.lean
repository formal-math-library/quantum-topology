/-
The signs of problems that are closed by operators at all their ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedBy
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedLevel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.MovedCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PlacedLists

/-!
# The signs of closed problems

The problem of a disc is closed by operators at its punctures and by one at infinity, at small
scales.  It has the sign of the disc, up to the constant of the neck at infinity.

## Main results

* `KnotContact.DiscProblem.exists_hasClosedSign`: the sign.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale)

/-- The lists of a problem that is closed at infinity. -/
theorem EndProblem.closedAt_ofLists (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)
    (l : List (ℂ → Vec)) (L : List ((ℂ → Vec) → ℝ)) (C : EndOperator) (φ : ℂ → Vec) (ν : ℝ) :
    (ofLists F B l L).closedAt C φ ν = ofLists F B (l ++ [φ])
      (L ++ List.ofFn fun j ξ => C.forms j fun w => ξ (invert w / ν)) := by
  have h1 : [φ] = List.ofFn fun _ : Fin 1 => φ := rfl
  nth_rw 2 [← List.ofFn_get l, ← List.ofFn_get L]
  rw [h1, ← List.ofFn_fin_append, ← List.ofFn_fin_append, ofLists_ofFn]
  rfl

variable {P : DiscProblem} {k : ℤ} {top C' : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {σ κ₀ : ℤˣ} {R₀ : ℝ}

/-- **Problems closed by operators** have the sign of the disc. -/
theorem DiscProblem.exists_hasClosedSign (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (h : P.HasSign top C Q σ) (hu : Even P.unknowns) (hκ₀ : top.HasGluedSign C' P.radial R₀ κ₀) :
    ∃ A η : ℝ, 0 < η ∧ ∀ κ > 0, ∀ R : ℝ, ∃ t > 0, ∀ (lam : Fin P.arity → ℝ) (ν : ℝ)
      (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) (g : Fin P.arity → ℂ → ℂ)
      (φ : ℂ → Vec), (∀ i, lam i ∈ Ioo 0 t) → ν ∈ Ioo 0 t → P.IsClosedBy C C' lam ν R κ η T →
      (∀ i, ∀ z ∈ upperHalf, ‖z‖ ≤ A → g i z ∈ upperHalf ∧ ‖g i z - z‖ ≤ η) →
      φ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) →
      C'.IsNearNeck P.radial R₀ η (fun z => ν⁻¹ • φ (z / ν)) →
      (EndProblem.ofLists T.1 T.2 (List.ofFn P.image ++ [φ]) (List.ofFn Q ++
        (List.ofFn fun i => List.ofFn fun l (ξ : ℂ → Vec) =>
          (C i).forms l fun z => ξ (P.puncture i + lam i * g i z)).flatten ++
        List.ofFn fun l ξ => C'.forms l fun z => ξ (invert z / ν))).HasClosedSign (κ₀ * σ) := by
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_hasClosedSign_assembled hP htop hC hends hQ h hX hu hκ₀
  choose δc hδc hcap using fun i => (hC i).exists_hasSign_cut_moved
  obtain ⟨⟨δ₀, hδ₀⟩, hδ₀'⟩ := Finite.exists_ge fun i => (⟨δc i, hδc i⟩ : Ioi (0 : ℝ))
  obtain ⟨δ, hδ⟩ := nonempty_Ioo.2 (lt_min hδ₀ hδ₁)
  choose Nc Ac Mc ηc hηc hcap using fun i =>
    hcap i δ ⟨hδ.1, (hδ.2.trans_le (min_le_left _ _)).trans_le (hδ₀' i)⟩
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le Nc
  obtain ⟨A₀, hA₀⟩ := Finite.exists_le Ac
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le Mc
  obtain ⟨⟨η₀, hη₀⟩, hη₀'⟩ := Finite.exists_ge fun i => (⟨ηc i, hηc i⟩ : Ioi (0 : ℝ))
  replace hη₀ : 0 < η₀ := hη₀
  obtain ⟨K, η₁, hη₁, h1⟩ := h1 δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N₀ A₀ M₀
  have hη : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  have he₀ : min η₀ η₁ ≤ η₀ := min_le_left _ _
  have he₁ : min η₀ η₁ ≤ η₁ := min_le_right _ _
  refine ⟨A₀, min η₀ η₁, hη, fun κ hκ R => ?_⟩
  generalize min η₀ η₁ = η at hη he₀ he₁
  obtain ⟨κ₁, hκ₁, hκκ₁⟩ : ∃ κ₁ ∈ Ioc (0 : ℝ) 1, 2 * κ₁ ≤ κ :=
    ⟨min 1 (κ / 2), ⟨by positivity, min_le_left _ _⟩, by linarith [min_le_right 1 (κ / 2)]⟩
  obtain ⟨t₁, ht₁, h1⟩ := h1 κ₁ hκ₁
  obtain ⟨L, hL0, hL, hLκ⟩ : ∃ L > 0, 1 ≤ t₁ * L ∧ 1 ≤ κ * L :=
    ⟨max t₁⁻¹ κ⁻¹, by positivity, (inv_le_iff_one_le_mul₀' ht₁).1 (le_max_left _ _),
      (inv_le_iff_one_le_mul₀' hκ).1 (le_max_right _ _)⟩
  have ht : ∀ᶠ t : ℝ in nhds 0, t < t₁ ∧ t < κ₁ ∧ |R| * t < t₁ ∧ |K| * (t * L) < 1 ∧
      |R| * (t * (|K| * L + 1)) < 1 := by
    refine .and (Iio_mem_nhds ht₁) (.and (Iio_mem_nhds hκ₁.1) (.and ?_ (.and ?_ ?_)))
    · exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const ht₁
    all_goals exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const one_pos
  obtain ⟨t, ht0, ht⟩ := Metric.eventually_nhds_iff.1 ht
  refine ⟨t, ht0, fun lam ν T g φ hlam hν hT hg hφ hφN => ?_⟩
  have hsmall {s : ℝ} (hs : s ∈ Ioo 0 t) := ht (y := s) (by
    rw [Real.dist_0_eq_abs, abs_of_pos hs.1]
    exact hs.2)
  have hnear : IsNearBy (scale X) {z | z ∉ X ∧ ‖z‖ ≤ K * L ∧ ∀ i, t₁ ≤ ‖z - P.puncture i‖} η₁
      (P.frame, P.potential) T := by
    have hend (i) : R * lam i < t₁ :=
      (mul_le_mul_of_nonneg_right (le_abs_self R) (hlam i).1.le).trans_lt (hsmall (hlam i)).2.2.1
    have hfar {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ K * L) : R * (ν * b) < 1 := by
      refine lt_of_le_of_lt ?_ (hsmall hν).2.2.2.2
      have h3 : b ≤ |K| * L + 1 := by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) hL0.le]
      exact mul_le_mul (le_abs_self R) (mul_le_mul_of_nonneg_left h3 hν.1.le)
        (mul_nonneg hν.1.le hb0) (abs_nonneg R)
    have heq {s : ℝ} (hs : (s : ℂ) ∈ {z | z ∉ X ∧ ‖z‖ ≤ K * L ∧ ∀ i, t₁ ≤ ‖z - P.puncture i‖}) :
        T.1 =ᶠ[nhds s] P.frame := by
      have h4 (i) : R * lam i < |s - P.puncture i| := (hend i).trans_le (by
        simpa [← Complex.ofReal_sub] using hs.2.2 i)
      have h5 : R * (ν * |s|) < 1 := hfar (abs_nonneg s) (by simpa using hs.2.1)
      filter_upwards [Filter.eventually_all.2 fun i => (continuous_abs.comp (continuous_id.sub
        continuous_const)).continuousAt.eventually_const_lt (h4 i),
        (continuous_const.mul (continuous_const.mul
          continuous_abs)).continuousAt.eventually_lt_const h5] with u hu hu'
          using hT.frame_eq u (fun i => (hu i).le) hu'.le
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
    · rw [(heq hs).self_of_nhds, sub_self, norm_zero]
      exact hη₁.le
    · rw [(heq hs).deriv_eq, sub_self, norm_zero, mul_zero]
      exact hη₁.le
    · rw [hT.potential_eq z hz.2 (fun i => (hend i).le.trans (hz.1.2.2 i))
        (hfar (norm_nonneg z) hz.1.2.1).le, sub_self, norm_zero, mul_zero]
      exact hη₁.le
  let T' (i : Fin P.arity) := Coefficients.cut (κ₁ / lam i) (T.zoom (P.puncture i) (lam i))
    ((C i).frame, (C i).potential)
  let Z (i : Fin P.arity) : EndProblem :=
    ⟨(T' i).1, (T' i).2, 0, Fin.elim0, (C i).index, fun l ξ => (C i).forms l fun z => ξ (g i z)⟩
  have hZ (i) := hcap i (T.zoom (P.puncture i) (lam i)) (g i) (κ₁ / lam i)
    ((one_le_div (hlam i).1).2 (hsmall (hlam i)).2.1.le)
    (Coefficients.contDiff_zoom hT.contDiff _ _)
    (Coefficients.contDiffOn_zoom hT.contDiffOn _ (hlam i).1.le)
    ((hT.near_end i).mono (fun z hz => ?_) le_rfl hη.le
      ((one_mul η).trans_le (he₀.trans (hη₀' i))) fun z _ => (one_mul _).ge)
    fun z hz hzA => (hg i z hz (hzA.trans (hA₀ i))).imp_right fun h => h.trans (he₀.trans (hη₀' i))
  swap
  · have h2 : ‖z‖ ≤ 2 * (κ₁ / lam i) := hz
    rw [← mul_div_assoc, le_div_iff₀' (hlam i).1] at h2
    exact h2.trans hκκ₁
  have key := h1 Z (fun _ => 1) P.puncture lam L ν P.image φ T hT.contDiff hT.contDiffOn hL hν.1
    (by
      have h2 := (hsmall hν).2.2.2.1
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) (mul_pos hν.1 hL0).le])
    (fun i => ⟨(hlam i).1, (hsmall (hlam i)).1.le, by simpa using ht₁.le⟩) hnear
    (fun i => ?_) (fun i => rfl) (fun i => ⟨(hZ i).1, Even.zero, (hZ i).2.1,
      (hZ i).2.2.mono (hN₀ i) (hA₀ i) (hM₀ i)⟩) (fun i k => k.elim0)
    (fun j z => ⟨by simpa using hη₁.le, fun h => h.self_of_nhds⟩) (fun j => ?_) ?_
    hT.frame_far hT.potential_far hφ ?_
  · rw [Finset.prod_const_one, mul_one, EndProblem.assembled_eq_ofLists,
      EndProblem.closedAt_ofLists] at key
    have e1 : (List.ofFn fun i => (List.ofFn (Z i).image).map
        (placeImage (P.puncture i) (lam i))).flatten = [] := by simp [Z]
    have e2 : (List.ofFn fun i => (List.ofFn (Z i).form).map
        (placeForm (P.puncture i) (lam i))).flatten =
          (List.ofFn fun i => List.ofFn fun l (ξ : ℂ → Vec) =>
            (C i).forms l fun z => ξ (P.puncture i + lam i * g i z)).flatten := by
      simp only [List.map_ofFn]
      rfl
    rwa [e1, List.append_nil, e2] at key
  · refine (hT.near_end i).mono_inter (fun z hz => hz.1.2.trans hκκ₁) le_rfl hη.le
      ((one_mul η).trans_le he₁) fun z hz => ?_
    have h2 : 0 ≤ z.im := hz.2
    rw [one_mul, scale_singleton, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, Complex.sub_im, Complex.neg_im,
      Complex.I_im]
    nlinarith
  · obtain ⟨η', hη', h0⟩ := hends.image_eq_zero
    exact mem_discTargets_of_mem_localMaps (hQ.1 j) (mem_localMaps_of_forall hη' (h0 j))
  · exact hT.near_far.mono (fun z hz => hLκ.trans (mul_le_mul_of_nonneg_left hz hκ.le)) le_rfl hη.le
      ((one_mul η).trans_le he₁) fun z _ => (one_mul _).ge
  · exact hφN.mono he₁

end KnotContact

end
