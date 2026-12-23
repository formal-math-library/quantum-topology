/-
Links of bundles of spheres over arcs that are graphs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcLinks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcRoot

/-!
# Arcs that are graphs

## Main results

* `SymplecticKhovanov.exists_isArcFamily_graphArc`: families of such arcs.
* `SymplecticKhovanov.eventually_linkedAlong_graphArc`: links of the bundles of spheres over them.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Module Polynomial
open FurtherProofs.SeidelSmith SeidelSmith Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius Pointwise

noncomputable section

namespace SymplecticKhovanov

/-- **Families of arcs that are graphs** and horizontal at their ends. -/
theorem exists_isArcFamily_graphArc {z : ℝ → Fin 3 → ℂ} (hz : ContDiff ℝ ∞ z)
    (hz0 : ∀ s, ∑ j, z s j = 0) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (z s 0).re < (z s 1).re ∧ (∀ j : Fin 3, j ≠ 2 →
      (z s j).im = f (s, (z s j).re) ∧ deriv (fun x => f (s, x)) (z s j).re = 0) ∧
        z s 2 ∉ graphArc (fun x => f (s, x)) (z s 0).re (z s 1).re) {η : ℝ} (hη : 0 < η)
    {e e' : ℝ → ℂ} (he : ∀ s, e s = z s 0 * z s 1 + z s 0 * z s 2 + z s 1 * z s 2)
    (he' : ∀ s, e' s = z s 0 * z s 1 * z s 2) :
    ∃ a d q : ℝ × ℝ → ℂ, IsArcFamily (fun s => η ^ 2 * e s) (fun s => η ^ 3 * e' s)
      (fun s => η • graphArc (fun x => f (s, x)) (z s 0).re (z s 1).re) a d q ∧
      ∀ s ∈ Icc (0 : ℝ) 1, -a (s, -1) = η * z s 0 ∧ -a (s, 1) = η * z s 1 := by
  have hz' : ∀ j, ContDiff ℝ ∞ fun s => z s j := contDiff_pi.1 hz
  let ℓ : ℝ → ℝ := fun s => ((z s 1).re - (z s 0).re) / 2
  let m : ℝ → ℝ := fun s => ((z s 0).re + (z s 1).re) / 2
  let x : ℝ × ℝ → ℝ := fun y => m y.1 + ℓ y.1 * y.2
  let γ : ℝ × ℝ → ℂ := fun y => x y + f (y.1, x y) * Complex.I
  have hre : ∀ j, ContDiff ℝ ∞ fun s => (z s j).re := fun j => Complex.reCLM.contDiff.comp (hz' j)
  have hℓ : ContDiff ℝ ∞ ℓ := ((hre 1).sub (hre 0)).div_const 2
  have hm : ContDiff ℝ ∞ m := ((hre 0).add (hre 1)).div_const 2
  have hx : ContDiff ℝ ∞ x := (hm.comp contDiff_fst).add ((hℓ.comp contDiff_fst).mul contDiff_snd)
  have hγ : ContDiff ℝ ∞ γ := (Complex.ofRealCLM.contDiff.comp hx).add
    ((Complex.ofRealCLM.contDiff.comp (hf.comp (contDiff_fst.prodMk hx))).mul contDiff_const)
  have hℓ0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ℓ s := fun s hs => half_pos (sub_pos.2 (h s hs).1)
  have hγre : ∀ y, (γ y).re = x y := fun y => by simp [γ]
  have hγim : ∀ y, (γ y).im = f (y.1, x y) := fun y => by simp [γ]
  have hx0 : ∀ s, x (s, -1) = (z s 0).re := fun s => by simp only [x, m, ℓ]; ring
  have hx1 : ∀ s, x (s, 1) = (z s 1).re := fun s => by simp only [x, m, ℓ]; ring
  have hγ0 : ∀ s ∈ Icc (0 : ℝ) 1, γ (s, -1) = z s 0 := fun s hs => by
    refine Complex.ext ((hγre _).trans (hx0 s)) ((hγim _).trans ?_)
    rw [hx0]
    exact (((h s hs).2.1 0 (by decide)).1).symm
  have hγ1 : ∀ s ∈ Icc (0 : ℝ) 1, γ (s, 1) = z s 1 := fun s hs => by
    refine Complex.ext ((hγre _).trans (hx1 s)) ((hγim _).trans ?_)
    rw [hx1]
    exact (((h s hs).2.1 1 (by decide)).1).symm
  have hinv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, x (s, (t - m s) / ℓ s) = t := fun s hs t => by
    simp only [x]
    rw [mul_div_cancel₀ _ (hℓ0 s hs).ne']
    ring
  have himage : ∀ s ∈ Icc (0 : ℝ) 1, (fun u => γ (s, u)) '' Icc (-1) 1 =
      graphArc (fun x => f (s, x)) (z s 0).re (z s 1).re := fun s hs => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨x (s, u), ⟨?_, ?_⟩, Complex.ext (hγre (s, u)).symm (hγim (s, u)).symm⟩
      · rw [← hx0]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hu.1 (hℓ0 s hs).le) _
      · rw [← hx1]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hu.2 (hℓ0 s hs).le) _
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨(t - m s) / ℓ s, ⟨?_, ?_⟩, Complex.ext ((hγre _).trans (hinv s hs t)) ?_⟩
      · rw [le_div_iff₀ (hℓ0 s hs)]
        simp only [ℓ, m]
        linarith [ht.1]
      · rw [div_le_iff₀ (hℓ0 s hs)]
        simp only [ℓ, m]
        linarith [ht.2]
      · rw [hγim, hinv s hs]
  have hder : ∀ s, ∀ u : ℝ, deriv (fun x => f (s, x)) (x (s, u)) = 0 →
      deriv (fun u => γ (s, u)) u = ℓ s := fun s u h0 => by
    have h1 : HasDerivAt (fun u => x (s, u)) (ℓ s) u :=
      (((hasDerivAt_id u).const_mul (ℓ s)).const_add (m s)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun x => f (s, x)) 0 (x (s, u)) := by
      rw [← h0]
      exact ((hf.comp (contDiff_prodMk_right s)).differentiable (by simp) _).hasDerivAt
    have h3 := h1.ofReal_comp.add ((h2.comp u h1).ofReal_comp.mul_const Complex.I)
    exact h3.deriv.trans (by simp)
  obtain ⟨R, hR, hR0, hR1⟩ := exists_root hγ (hz' 2) hℓ0 (fun s _ u => by
    rw [hγre, hγre]
    simp only [x]
    ring) fun s hs u hu h1 => (h s hs).2.2 (h1 ▸ himage s hs ▸ mem_image_of_mem _ hu)
  have hη' : (((√η : ℝ) : ℂ) ^ 3) ^ 2 = η ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hη.le]
  have hsum : ∀ s, z s 0 + z s 1 + z s 2 = 0 := fun s => (Fin.sum_univ_three _).symm.trans (hz0 s)
  have habs : {u : ℝ | |u| ≤ 1} = Icc (-1) 1 := by
    ext u
    simp [abs_le]
  refine ⟨fun y => -(η * γ y), fun y => η ^ 2 * (γ y ^ 2 + e y.1), fun y => √η ^ 3 * R y, ?_, ?_⟩
  · refine ⟨(contDiff_const.mul hγ).neg, contDiff_const.mul ((hγ.pow 2).add ?_),
      contDiff_const.mul hR, fun y => mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 hη).ne')) (hR0 y), fun s hs => ?_, fun s hs => ?_, fun s hs u hu => ?_,
      fun s hs u hu => ?_, ?_⟩
    · simp only [he]
      exact ((((hz' 0).mul (hz' 1)).add ((hz' 0).mul (hz' 2))).add ((hz' 1).mul (hz' 2))).comp
        contDiff_fst
    · refine ⟨fun w => (-(w.re / η) - m s) / ℓ s, ((Complex.reCLM.contDiff.div_const η).neg.sub
        contDiff_const).div_const _, fun u _ => ?_⟩
      have h1 : (-(η * γ (s, u))).re = -(η * x (s, u)) := by
        rw [Complex.neg_re, Complex.re_ofReal_mul, hγre]
      beta_reduce
      rw [h1, div_eq_iff (hℓ0 s hs).ne']
      simp only [x]
      field_simp
      ring
    · rw [← himage s hs, habs, ← image_smul, image_image]
      refine image_congr fun u _ => ?_
      rw [neg_neg]
      exact (Complex.real_smul).symm
    · ring
    · have h1 := (hR1 s hs).1 u (abs_le.1 hu)
      rw [hγ0 s hs, hγ1 s hs] at h1
      rw [mul_pow, hη', mul_assoc, h1, he, he']
      linear_combination η ^ 3 * γ (s, u) ^ 2 * hsum s
    · rintro s hs σ hσ
      have h2 : (ℓ s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hℓ0 s hs).ne'
      have h3 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
      obtain ⟨-, h0, h1⟩ := hR1 s hs
      rcases hσ with rfl | rfl
      · rw [hγ0 s hs, hγ1 s hs, hder s 1 (by rw [hx1]; exact ((h s hs).2.1 1 (by decide)).2)] at h1
        refine ⟨2 / (ℓ s * η), ?_⟩
        rw [mul_pow, hη', h1, hγ1 s hs, he]
        push_cast
        field_simp
        linear_combination 2 * z s 1 * hsum s
      · rw [hγ0 s hs, hγ1 s hs,
          hder s (-1) (by rw [hx0]; exact ((h s hs).2.1 0 (by decide)).2)] at h0
        refine ⟨-2 / (ℓ s * η), ?_⟩
        rw [mul_pow, hη', h0, hγ0 s hs, he]
        push_cast
        field_simp
        linear_combination 2 * z s 0 * hsum s
  · intro s hs
    beta_reduce
    rw [hγ0 s hs, hγ1 s hs, neg_neg, neg_neg]
    exact ⟨rfl, rfl⟩

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)} {a : Slice n → ℝ}

/-- **Links of bundles of spheres over families of arcs that are graphs.** -/
theorem eventually_linkedAlong_graphArc (hn : 1 ≤ n) (hc : Injective c) (hk : c k = 0)
    {A : Set (Slice n)} (hA : IsExactPath (2 * n) (fun _ => fibre n c) A fun _ => id)
    (ha : IsGrading (fibreVolume n) A a) {z : ℝ → Fin 3 → ℂ} (hz : ContDiff ℝ ∞ z)
    (hz0 : ∀ s, ∑ j, z s j = 0)
    {c' : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ} (hc' : ContDiff ℝ ∞ c') (hcc : ∀ s (η : ℝ),
      ∏ l, (X - C (c' (s, η) l)) =
        (∏ j, (X - C (η * z s j))) * ∏ l ∈ Finset.univ.erase k, (X - C (c l))) {α : ℝ}
    (hα : Circle.exp (2 * Real.pi * α) = productPhase n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 6)
    {e e' : ℝ → ℂ} (he : ∀ s, e s = z s 0 * z s 1 + z s 0 * z s 2 + z s 1 * z s 2)
    (he' : ∀ s, e' s = z s 0 * z s 1 * z s 2) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
        HasTrace (fun s => c' (s, η)) p → ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f →
        (∀ s ∈ Icc (0 : ℝ) 1, (z s 0).re < (z s 1).re ∧ (∀ j : Fin 3, j ≠ 2 →
          (z s j).im = f (s, (z s j).re) ∧ deriv (fun x => f (s, x)) (z s j).re = 0) ∧
            z s 2 ∉ graphArc (fun x => f (s, x)) (z s 0).re (z s 1).re ∧
              ∀ w ∈ graphArc (fun x => f (s, x)) (z s 0).re (z s 1).re, ‖w‖ ≤ 2) →
        ∀ {Γ : ℝ → Set ℂ}, (∀ s, Γ s = η • graphArc (fun x => f (s, x)) (z s 0).re (z s 1).re) →
        ∀ {b}, IsGrading (fibreVolume (n + 1))
          (arcBundle c k (η ^ 2 * e 0) (η ^ 3 * e' 0) (Γ 0) A) b →
        (∀ Q ∈ A, ∀ j : Fin 3, j ≠ 2 →
          |b (arcPole c k (η ^ 2 * e 0) (η * z 0 j) Q) - (a Q + α)| ≤ δ) →
        ∃ b', LinkedAlong p (arcBundle c k (η ^ 2 * e 0) (η ^ 3 * e' 0) (Γ 0) A) b
            (arcBundle c k (η ^ 2 * e 1) (η ^ 3 * e' 1) (Γ 1) A) b' ∧
          ∀ Q ∈ A, ∀ j : Fin 3, j ≠ 2 →
            |b' (arcPole c k (η ^ 2 * e 1) (η * z 1 j) Q) - (a Q + α)| ≤ 3 * δ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hzc : ∀ j, Continuous fun s => z s j := fun j => (continuous_apply j).comp hz.continuous
  have hec : Continuous e := by
    rw [funext he]
    exact (((hzc 0).mul (hzc 1)).add ((hzc 0).mul (hzc 2))).add ((hzc 1).mul (hzc 2))
  have hec' : Continuous e' := by
    rw [funext he']
    exact ((hzc 0).mul (hzc 1)).mul (hzc 2)
  filter_upwards [eventually_linkedAlong_arcFamily hn hc hk hA ha hec.continuousOn hec'.continuousOn
    hc' (fun s η => by
      have h2 : X ^ 3 + C (η ^ 2 * e s) * X - C (η ^ 3 * e' s) = ∏ j, (X - C (η * z s j)) := by
        have h2 := congrArg C ((Fin.sum_univ_three _).symm.trans (hz0 s))
        rw [Fin.prod_univ_three, he, he']
        simp only [map_add, map_mul, map_pow, map_zero] at h2 ⊢
        linear_combination C (η : ℂ) * X ^ 2 * h2
      rw [hcc, h2]) hα hδ hδ', self_mem_nhdsWithin] with η H hη x y p hp f hf h Γ hΓ b hb hbα
  obtain rfl : Γ = _ := funext hΓ
  obtain ⟨a', d, q, h2, h3⟩ := exists_isArcFamily_graphArc hz hz0 hf
    (fun s hs => ⟨(h s hs).1, (h s hs).2.1, (h s hs).2.2.1⟩) hη he he'
  have h4 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ η • graphArc (fun x => f (s, x)) (z s 0).re (z s 1).re,
      ‖w‖ ≤ 2 * η := by
    rintro s hs _ ⟨w, hw, rfl⟩
    beta_reduce
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hη), mul_comm]
    exact mul_le_mul_of_nonneg_right ((h s hs).2.2.2 w hw) (le_of_lt hη)
  obtain ⟨b', hL, hb'⟩ := H hp h2 h4 hb
  refine ⟨b', hL, fun Q hQ j hj => ?_⟩
  have h5 := hbα Q hQ j hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [← (h3 0 h0).1] at h5
    rw [← (h3 1 h1).1]
    exact hb' Q hQ (-1) (.inr rfl) h5
  · rw [← (h3 0 h0).2] at h5
    rw [← (h3 1 h1).2]
    exact hb' Q hQ 1 (.inl rfl) h5

end SymplecticKhovanov
