/-
Lemmas only: moving the three coordinates of space along one function of the line.
-/
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient

/-!
# Shifting every coordinate

A compactly supported function of the line with slope above `-1` moves each coordinate of space;
faded far away in the other two coordinates this is a diffeomorphism of the three-sphere.

## Main results

* `FloerLinks.exists_coordShift`

## Main definitions

* `FloerLinks.shiftMap`: the shift of all coordinates, faded far away.
-/

noncomputable section

open Set Function Filter Topology
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A function which is one on `[-R, R]` and zero beyond `R + 1`. -/
private def plateau (R t : ℝ) : ℝ := Real.smoothTransition ((R + 1) ^ 2 - t ^ 2)

/-- The fading of the shift of one coordinate. -/
private def fading (R : ℝ) (j : Fin 3) (y : E) : ℝ :=
  ∏ k ∈ Finset.univ.erase j, plateau R (y k)

/-- The faded shift of one coordinate. -/
private def coordShear (h : ℝ → ℝ) (R : ℝ) (j : Fin 3) (y : E) : E :=
  y + (fading R j y * h (y j)) • EuclideanSpace.single j 1

private theorem fading_mem (R : ℝ) (j : Fin 3) (y : E) : fading R j y ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _,
    Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _)
      fun _ _ => Real.smoothTransition.le_one _⟩

private theorem fading_eq_one {R : ℝ} (hR : 0 ≤ R) {j : Fin 3} {y : E}
    (hy : ∀ k, |y k| ≤ R) : fading R j y = 1 :=
  Finset.prod_eq_one fun k _ => Real.smoothTransition.one_of_one_le (by
    nlinarith [sq_le_sq' (abs_le.1 (hy k)).1 (abs_le.1 (hy k)).2])

private theorem fading_congr {R : ℝ} {j : Fin 3} {y z : E} (h : ∀ k, k ≠ j → y k = z k) :
    fading R j y = fading R j z :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.ne_of_mem_erase hk)]

private theorem coordShear_apply (h : ℝ → ℝ) (R : ℝ) (j : Fin 3) (y : E) (i : Fin 3) :
    coordShear h R j y i = y i + if i = j then fading R j y * h (y j) else 0 := by
  simp [coordShear]

/-- The faded shift of one coordinate is the end of a supported diffeotopy. -/
private theorem isSupportedDiffeotopic_coordShear {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (hd : ∀ t, -1 < deriv h t) {R : ℝ} (hR : 0 ≤ R) (j : Fin 3) :
    Canon.IsSupportedDiffeotopic (coordShear h R j) := by
  obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall 0
  set M := max (R + 1) r with hM
  set g : ℝ → E → E := fun s y =>
    y + (Real.smoothTransition s * fading R j y * h (y j)) • EuclideanSpace.single j 1 with hg
  have gk : ∀ s y k, k ≠ j → g s y k = y k := fun s y k hk => by simp [hg, hk]
  have gj : ∀ s y, g s y j = y j + Real.smoothTransition s * fading R j y * h (y j) :=
    fun s y => by simp [hg]
  have amem : ∀ s y, Real.smoothTransition s * fading R j y ∈ Icc (0 : ℝ) 1 := fun s y =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (fading_mem R j y).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (fading_mem R j y).1 (fading_mem R j y).2⟩
  have pos : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t, 0 < 1 + a * deriv h t := fun a ha t => by
    rcases ha.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · nlinarith [hd t, ha.2, mul_lt_mul_of_pos_left (hd t) h0]
  have line : ∀ (a t : ℝ), HasDerivAt (fun u => u + a * h u) (1 + a * deriv h t) t := fun a t =>
    (hasDerivAt_id t).add ((hh.differentiable (by simp) t).hasDerivAt.const_mul a)
  have hp : ∀ k, ContDiff ℝ ∞ fun p : ℝ × E => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  have hsm : ContDiff ℝ ∞ fun p : ℝ × E => g p.1 p.2 := by
    refine contDiff_snd.add (((?_ : ContDiff ℝ ∞ fun p : ℝ × E =>
      Real.smoothTransition p.1 * fading R j p.2 * h (p.2 j))).smul contDiff_const)
    refine ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_prod fun k _ => ?_)).mul
      (hh.comp (hp j))
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((hp k).pow 2))
  have hgs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hsm.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨g, (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹' univ.pi fun _ => Icc (-M) M,
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ => isCompact_Icc), hsm, fun s y hy => ?_, fun y => ?_,
    funext fun y => ?_, fun s y z hyz => ?_, fun s y => ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, M < |y k| := by
      by_contra! hall
      exact hy fun k _ => abs_le.1 (hall k)
    suffices h0 : fading R j y * h (y j) = 0 by simp [hg, mul_assoc, h0]
    rcases eq_or_ne k j with rfl | hkj
    · refine mul_eq_zero_of_right _ (by_contra fun hne => ?_)
      have := hr (subset_tsupport h hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith [le_max_right (R + 1) r]
    · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩)
        (Real.smoothTransition.zero_of_nonpos ?_)) _
      have h1 : R + 1 < |y k| := (le_max_left _ r).trans_lt hk
      nlinarith [sq_abs (y k)]
  · simp [hg, Real.smoothTransition.zero_of_nonpos le_rfl]
  · simp [hg, coordShear, Real.smoothTransition.one_of_one_le le_rfl]
  · have hk : ∀ k, k ≠ j → y k = z k := fun k hk => by
      rw [← gk s y k hk, hyz, gk s z k hk]
    ext i
    rcases eq_or_ne i j with rfl | hi
    · have := gj s y
      rw [hyz, gj, fading_congr hk] at this
      exact ((strictMono_of_deriv_pos fun t => by
        rw [(line _ t).deriv]; exact pos _ (amem s z) t).injective this).symm
    · exact hk i hi
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hD : HasFDerivAt (g s) (fderiv ℝ (g s) y) y :=
      ((hgs s).differentiable (by simp) y).hasFDerivAt
    have hk : ∀ k, k ≠ j → v k = 0 := fun k hk => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp y hD
      have h2 : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) k ∘ g s)
          (EuclideanSpace.proj (𝕜 := ℝ) k) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun z => gk s z k hk)
      have := DFunLike.congr_fun (h1.unique h2) v
      simpa [hv] using this.symm
    set a := Real.smoothTransition s * fading R j y
    have hl : HasDerivAt (fun t : ℝ => g s (y + t • EuclideanSpace.single j 1))
        ((1 + a * deriv h (y j)) • EuclideanSpace.single j (1 : ℝ)) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => h (y j + t)) (deriv h (y j)) 0 := by
        simpa [Function.comp_def] using HasDerivAt.comp_of_eq (0 : ℝ)
          ((hh.differentiable (by simp) (y j)).hasDerivAt) ((hasDerivAt_id (0 : ℝ)).const_add (y j))
          (by simp)
      have h1 : HasDerivAt (fun t : ℝ => t + a * h (y j + t)) (1 + a * deriv h (y j)) 0 :=
        (hasDerivAt_id (0 : ℝ)).add (h0.const_mul a)
      refine ((h1.smul_const (EuclideanSpace.single j (1 : ℝ))).const_add y).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      have hf : fading R j (y + t • EuclideanSpace.single j (1 : ℝ)) = fading R j y :=
        fading_congr fun k hk => by simp [hk]
      simp only [hg, hf, a]
      simp [add_smul, add_assoc]
    have hl' : HasDerivAt (fun t : ℝ => g s (y + t • EuclideanSpace.single j 1))
        (fderiv ℝ (g s) y (EuclideanSpace.single j 1)) 0 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD
        (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add y)
        (by simp)
    have he : fderiv ℝ (g s) y (EuclideanSpace.single j 1) =
        (1 + a * deriv h (y j)) • EuclideanSpace.single j (1 : ℝ) := hl'.unique hl
    have hvj : v = v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      rcases eq_or_ne i j with rfl | hi
      · simp
      · simp [hi, hk i hi]
    rw [hvj, map_smul, he, smul_smul, smul_eq_zero] at hv
    rcases hv with hv | hv
    · rw [hvj, (mul_eq_zero.1 hv).resolve_right (pos a (amem s y) _).ne', zero_smul]
    · simp at hv

/-- The shift of all three coordinates along one function, each faded beyond `R` in the other
two. -/
def shiftMap (h : ℝ → ℝ) (R : ℝ) (y : E) : E :=
  coordShear h R 0 (coordShear h R 1 (coordShear h R 2 y))

private theorem contDiff_coordShear_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (R : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × E => coordShear (p.1 • h) R j p.2 := by
  have hp : ∀ k, ContDiff ℝ ∞ fun p : ℝ × E => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  refine contDiff_snd.add ((?_ : ContDiff ℝ ∞ fun p : ℝ × E =>
    fading R j p.2 * (p.1 * h (p.2 j))).smul contDiff_const)
  exact (contDiff_prod fun k _ => Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((hp k).pow 2))).mul (contDiff_fst.mul (hh.comp (hp j)))

/-- The shifts along the multiples of a function are smooth in the factor and the point. -/
theorem contDiff_shiftMap_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (R : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × E => shiftMap (p.1 • h) R p.2 :=
  (contDiff_coordShear_smul hh R 0).comp (contDiff_fst.prodMk
    ((contDiff_coordShear_smul hh R 1).comp
    (contDiff_fst.prodMk (contDiff_coordShear_smul hh R 2))))

/-- The shift along zero is the identity. -/
theorem shiftMap_zero (R : ℝ) (y : E) : shiftMap 0 R y = y := by
  simp [shiftMap, coordShear]

/-- The shift keeps a coordinate on which the function is zero. -/
theorem shiftMap_apply_of_eq_zero {h : ℝ → ℝ} {R : ℝ} {y : E} {i : Fin 3} (hi : h (y i) = 0) :
    shiftMap h R y i = y i := by
  fin_cases i <;> simp [shiftMap, coordShear_apply] at hi ⊢ <;> simp [hi]

/-- The shifts along the multiples of a compactly supported function fix one neighbourhood of
infinity. -/
theorem exists_isCompact_shiftMap_fixed {h : ℝ → ℝ} (hs : HasCompactSupport h) (R : ℝ) :
    ∃ K : Set E, IsCompact K ∧ ∀ (a : ℝ) y, y ∉ K → shiftMap (a • h) R y = y := by
  obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall 0
  set M := max (|R| + 1) r with hM
  refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹' univ.pi fun _ => Icc (-M) M,
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ => isCompact_Icc), fun a y hy => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, M < |y k| := by
    by_contra! hall
    exact hy fun k _ => abs_le.1 (hall k)
  have step : ∀ j, coordShear (a • h) R j y = y := fun j => by
    suffices h0 : fading R j y * (a • h) (y j) = 0 by
      simp only [coordShear, h0, zero_smul, add_zero]
    rcases eq_or_ne k j with rfl | hkj
    · refine mul_eq_zero_of_right _ ?_
      refine mul_eq_zero_of_right a (by_contra fun hne => ?_)
      have := hr (subset_tsupport h hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith [le_max_right (|R| + 1) r]
    · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩)
        (Real.smoothTransition.zero_of_nonpos ?_)) _
      have h1 : |R| + 1 < |y k| := (le_max_left _ r).trans_lt hk
      nlinarith [sq_abs (y k), sq_abs R, le_abs_self R, neg_abs_le R, abs_nonneg (y k)]
  rw [shiftMap, step, step, step]

/-- **Every coordinate is shifted along one function** by a diffeomorphism of the three-sphere:
exactly in a given box, and by a share of the shift everywhere. -/
theorem exists_coordShift {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (hd : ∀ t, -1 < deriv h t) {B C R : ℝ} (hB : 0 ≤ B) (hC : ∀ t, |h t| ≤ C) (hR : B + C ≤ R) :
    ∃ (Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (H : E → E),
      ContDiff ℝ ∞ (shiftMap h R) ∧ ContDiff ℝ ∞ H ∧ (∀ y, H (shiftMap h R y) = y) ∧
      (∀ y, shiftMap h R (H y) = y) ∧
      (∀ y, Φ (Canon.toSphereThree y) = Canon.toSphereThree (shiftMap h R y)) ∧
      (∀ y i, ∃ c ∈ Icc (0 : ℝ) 1, shiftMap h R y i = y i + c * h (y i)) ∧
      ∀ y, (∀ i, |y i| < B) → ∀ i, shiftMap h R y i = y i + h (y i) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hR0 : 0 ≤ R := by linarith
  set S := coordShear h R with hS
  obtain ⟨g, K, hK, hg, hgK, hg0, hg1, hgi, hgd⟩ :=
    ((isSupportedDiffeotopic_coordShear hh hs hd hR0 0).comp
      (isSupportedDiffeotopic_coordShear hh hs hd hR0 1)).comp
      (isSupportedDiffeotopic_coordShear hh hs hd hR0 2)
  obtain ⟨ψ, hψ⟩ := Canon.AmbientIsotopy.exists_of_supported hg hK hgK hg0 hgi hgd
  obtain ⟨Φ, hΦ, -⟩ := Canon.AmbientIsotopy.exists_sphereDiffeomorph (ψ := ψ)
    (mem_cocompact.2 ⟨K, hK, fun y hy => by rw [mem_ofPred_eq, hψ]; exact hgK 1 y hy⟩)
  have hG : ψ.toFun 1 = fun y => S 0 (S 1 (S 2 y)) := by rw [hψ, hg1]; rfl
  have hG' : shiftMap h R = ψ.toFun 1 := hG.symm
  rw [hG']
  refine ⟨Φ, ψ.invFun 1, ψ.contDiff_toFun 1,
    ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id), ψ.left_inv 1, ψ.right_inv 1, hΦ,
    fun y i => ?_, fun y hy i => ?_⟩
  · rw [hG]
    fin_cases i <;> simp only [hS, coordShear_apply] <;> simp <;>
      first
        | exact ⟨_, fading_mem R _ _, rfl⟩
        | exact ⟨_, fading_mem R _ _, Or.inl rfl⟩
  · have step : ∀ (z : E) (j : Fin 3), (∀ k, |z k| ≤ R) →
        S j z = z + h (z j) • EuclideanSpace.single j 1 := fun z j hz => by
      simp [hS, coordShear, fading_eq_one hR0 hz]
    have b0 : ∀ k, |y k| ≤ R := fun k => by linarith [hy k]
    have b1 : ∀ k, |y k + h (y k)| ≤ R := fun k => by
      linarith [abs_add_le (y k) (h (y k)), hy k, hC (y k)]
    rw [hG]
    show S 0 (S 1 (S 2 y)) i = _
    rw [step y 2 b0, step _ 1 ?_, step _ 0 ?_]
    · fin_cases i <;> simp
    · intro k
      fin_cases k <;> simp <;> first | exact b1 _ | exact b0 _
    · intro k
      fin_cases k <;> simp <;> first | exact b1 _ | exact b0 _

end FloerLinks

end
