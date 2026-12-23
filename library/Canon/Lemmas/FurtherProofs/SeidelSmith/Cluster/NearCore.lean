/-
Points of a fibre near a double locus.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.ChartFibres
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.SmoothZeros
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreFamily

/-!
# The fibres near a double locus

The cubic chart gives points of the fibres of the larger slice from those of a fibre of the smaller
one.  Near the double locus it gives all of them.

## Main results

* `SeidelSmith.eventually_mem_fibre_of_eval`
-/

open Matrix Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {Q₀ : Slice n}

/-- The values of the determinant at the points of the configuration. -/
theorem eval_det_blockPolynomial (hn : 1 ≤ n) (c : Fin (2 * n) → ℂ) (y : Slice n)
    (k : Fin (2 * n)) : (blockPolynomial y).det.eval (centred c k) =
      ∑ j : Fin (2 * n - 1), fibreEquation n (c, y) j * centred c k ^ (j : ℕ) := by
  let p : ℂ[X] := (blockPolynomial y).det - ∏ j, (X - C (centred c j))
  have hd : p.natDegree < 2 * n - 1 := by
    have h : p.natDegree ≤ 2 * n - 2 := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
      rw [coeff_sub, sub_eq_zero]
      rcases (show 2 * n - 1 ≤ j by omega).eq_or_lt with rfl | hj
      · rw [coeff_det_blockPolynomial hn, coeff_prod_X_sub_C hn (sum_centred hn c)]
      · have h1 : (∏ j, (X - C (centred c j))).natDegree = 2 * n := by simp
        have h2 : (∏ j, (X - C (centred c j))).Monic :=
          monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
        rcases (show 2 * n ≤ j by omega).eq_or_lt with rfl | hj
        · have h3 := h2.coeff_natDegree
          rw [h1] at h3
          rw [h3, two_mul, (isMonicOfDegree_blockPolynomial y).coeff_det]
        · rw [coeff_eq_zero_of_natDegree_lt (h1.trans_lt hj), coeff_eq_zero_of_natDegree_lt
            ((isMonicOfDegree_blockPolynomial y).natDegree_det.trans_lt (by omega))]
    omega
  have h : (∏ j, (X - C (centred c j))).eval (centred c k) = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  rw [← sub_zero ((blockPolynomial y).det.eval _), ← h, ← eval_sub, eval_eq_sum_range' hd,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fibreEquation, Pi.sub_apply, adjointQuotient_apply, coeff_sub]

/-- The values at all points but one are linear coordinates for the equation of the fibre. -/
theorem exists_equiv_values (hn : 1 ≤ n) (hc : Function.Injective c) (k₀ : Fin (2 * n)) :
    ∃ T : (Fin (2 * n - 1) → ℂ) ≃L[ℂ] ({k // k ≠ k₀} → ℂ), ∀ (y : Slice n) (k : {k // k ≠ k₀}),
      T (fibreEquation n (c, y)) k = (blockPolynomial y).det.eval (centred c k) := by
  let T : (Fin (2 * n - 1) → ℂ) →ₗ[ℂ] ({k // k ≠ k₀} → ℂ) :=
    LinearMap.pi fun k => ∑ j : Fin (2 * n - 1), centred c k ^ (j : ℕ) • LinearMap.proj j
  have hT : ∀ t k, T t k = ∑ j : Fin (2 * n - 1), t j * centred c k ^ (j : ℕ) := fun t k => by
    simp [T, mul_comm]
  have hcard : Fintype.card {k // k ≠ k₀} = 2 * n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hi : Function.Injective T := (injective_iff_map_eq_zero _).2 fun t ht => by
    let p : ℂ[X] := ∑ j : Fin (2 * n - 1), monomial j (t j)
    have hp : ∀ j : Fin (2 * n - 1), p.coeff j = t j := fun j => by
      simp [p, coeff_monomial, Fin.val_inj]
    have hd : p.natDegree < 2 * n - 1 := by
      have h : p.natDegree ≤ 2 * n - 2 := natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_monomial_le _).trans (by omega)
      omega
    have h0 : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := fun k : {k // k ≠ k₀} => centred c k)
      (fun k l h => Subtype.ext (hc (by simpa [centred] using h))) (fun k => by
        have h := congrFun ht k
        rw [hT] at h
        simpa [p, eval_finsetSum] using h) (hd.trans_eq hcard.symm)
    exact funext fun j => by rw [← hp, h0, coeff_zero, Pi.zero_apply]
  have hb : Function.Bijective T := ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, hcard])).1 hi⟩
  refine ⟨(LinearEquiv.ofBijective T hb).toContinuousLinearEquiv, fun y k => ?_⟩
  rw [eval_det_blockPolynomial hn]
  exact hT _ k

/-- A monic polynomial is a product of linear factors. -/
theorem exists_prod_X_sub_C_eq {N : ℕ} {p : ℂ[X]} (hp : p.Monic) (hd : p.natDegree = N) :
    ∃ μ : Fin N → ℂ, ∏ k, (X - C (μ k)) = p := by
  have hs := IsAlgClosed.splits p
  have hl : p.roots.toList.length = N := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, hd]
  subst hl
  refine ⟨p.roots.toList.get, ?_⟩
  have h := hs.eq_prod_roots_of_monic hp
  rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_get
    p.roots.toList, List.map_ofFn, List.prod_ofFn] at h
  exact h.symm

/-- The polynomial of the cubic chart over a fibre of the smaller slice. -/
theorem blockPolynomial_cubicChart (hn : 1 ≤ n) (hc : Function.Injective c) {Q : Slice n}
    (hQ : Q ∈ fibre n c) (k₀ : Fin (2 * n)) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    blockPolynomial (cubicChart (place c) (c k₀) (rootWeight c k₀) (Q, m)) =
      cubicModel (place c) (c k₀ + place c) (rootWeight c k₀) (shifted (place c) Q) m := by
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (2 * (n + 1)) → ℂ, ∏ k, (X - C (c' k)) =
      ((X - C (c k₀)) * (X ^ 2 - C (((1 - kernelProjection (rootWeight c k₀) (c k₀ + place c)
        (shifted (place c) Q)) * m).trace ^ 2)) + C (kernelProjection (rootWeight c k₀)
        (c k₀ + place c) (shifted (place c) Q) * m).trace * X + C m.det) *
        ∏ k ∈ Finset.univ.erase k₀, (X - C (c k)) := by
    generalize kernelProjection (rootWeight c k₀) (c k₀ + place c) (shifted (place c) Q) = P
    have h1 : (∏ k ∈ Finset.univ.erase k₀, (X - C (c k))).Monic :=
      monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have h2 : (∏ k ∈ Finset.univ.erase k₀, (X - C (c k))).natDegree = 2 * n - 1 := by simp
    let p : Cubic ℂ := ⟨1, -c k₀, (P * m).trace - ((1 - P) * m).trace ^ 2,
      c k₀ * ((1 - P) * m).trace ^ 2 + m.det⟩
    have hp : (X - C (c k₀)) * (X ^ 2 - C (((1 - P) * m).trace ^ 2)) + C (P * m).trace * X +
        C m.det = p.toPoly := by
      simp only [Cubic.toPoly, p, C_1, C_neg, C_sub, C_add, C_mul, C_pow]
      ring
    rw [hp]
    refine exists_prod_X_sub_C_eq ((Cubic.monic_of_a_eq_one rfl).mul h1) ?_
    rw [(Cubic.monic_of_a_eq_one rfl).natDegree_mul h1,
      Cubic.natDegree_of_a_ne_zero (one_ne_zero : p.a ≠ 0), h2]
    omega
  exact (cubicChart_mem_fibre hn hc hQ rfl hc').1

/-- Over a fibre of the smaller slice the cubic chart keeps all roots but one. -/
theorem eval_det_cubicChart (hn : 1 ≤ n) (hc : Function.Injective c) {Q : Slice n}
    (hQ : Q ∈ fibre n c) (m : Matrix (Fin 2) (Fin 2) ℂ) {k : Fin (2 * n)} (hk : k ≠ k₀) :
    (blockPolynomial (cubicChart (place c) (c k₀) (rootWeight c k₀) (Q, m))).det.eval
      (c k + place c) = 0 := by
  rw [blockPolynomial_cubicChart hn hc hQ, det_cubicModel (det_shifted_eq_mul hn hQ k₀)
    (rootWeight_mul_eval hc), eval_mul, eval_prod,
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (by simp), zero_mul]

/-- A map that vanishes on two complementary subspaces has derivative zero where they meet. -/
theorem fderiv_eq_zero_of_prod {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {f : X × Y → Z} {x : X} {y : Y} (hf : DifferentiableAt 𝕜 f (x, y))
    (h1 : ∀ x, f (x, y) = 0) (h2 : ∀ y, f (x, y) = 0) : fderiv 𝕜 f (x, y) = 0 := by
  refine ContinuousLinearMap.prod_ext ?_ ?_
  · have h : HasFDerivAt (fun x => f (x, y)) ((fderiv 𝕜 f (x, y)).comp (.inl 𝕜 X Y)) x :=
      HasFDerivAt.comp (g := f) (f := fun x => (x, y)) x hf.hasFDerivAt
        (hasFDerivAt_prodMk_left x y)
    rw [funext h1] at h
    exact h.unique (hasFDerivAt_const 0 x)
  · have h : HasFDerivAt (fun y => f (x, y)) ((fderiv 𝕜 f (x, y)).comp (.inr 𝕜 X Y)) y :=
      HasFDerivAt.comp (g := f) (f := fun y => (x, y)) y hf.hasFDerivAt
        (hasFDerivAt_prodMk_right x y)
    rw [funext h2] at h
    exact h.unique (hasFDerivAt_const 0 y)

/-- The values at the points of the double locus. -/
theorem eval_det_cubicChart_zero (hn : 1 ≤ n) (Q : Slice n) (k : Fin (2 * n)) (d κ : ℂ) :
    (blockPolynomial (cubicChart (place c) d κ (Q, 0))).det.eval (c k + place c) =
      c k ^ 2 * (blockPolynomial Q).det.eval (centred c k) := by
  have h1 : (shifted (place c) Q).det = taylorAlgHom (place c / n) (blockPolynomial Q).det :=
    ((taylorAlgHom (place c / n)).map_det (blockPolynomial Q)).symm
  have h2 : c k + place c + place c / n = centred c k := by
    have h3 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h4 : (2 * (n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
    rw [place, centred]
    field_simp
    ring
  rw [cubicChart_zero (t := 0), blockPolynomial_linearChart_zero hn, Matrix.det_smul, h1,
    Fintype.card_fin, eval_mul, ← h2]
  congr 1
  · simp
  · exact taylor_eval _ _ _

/-- The cubic chart is smooth for fixed parameters. -/
theorem contDiff_cubicChart_apply (e d κ : ℂ) : ContDiff ℂ ω (cubicChart (n := n) e d κ) := by
  have h := (contDiff_cubicChart (n := n)).comp (contDiff_prodMk_right (e, d, κ))
  exact h

/-- **Near the double locus the cubic chart gives all points of the fibres.** -/
theorem eventually_mem_fibre_of_eval (hn : 1 ≤ n) (hc : Function.Injective c)
    (h0 : ∀ k ≠ k₀, c k ≠ 0) (hQ₀ : Q₀ ∈ fibre n c) :
    ∀ᶠ z : Slice n × Matrix (Fin 2) (Fin 2) ℂ in 𝓝 (Q₀, 0),
      (∀ k ≠ k₀, (blockPolynomial (cubicChart (place c) (c k₀) (rootWeight c k₀) z)).det.eval
        (c k + place c) = 0) → z.1 ∈ fibre n c := by
  obtain ⟨T, hT⟩ := exists_equiv_values hn hc k₀
  have hF : ContDiff ℂ ω fun y => fibreEquation n (c, y) :=
    (contDiff_fibreEquation n).comp (contDiff_prodMk_right c)
  obtain ⟨f, hf⟩ : ∃ f : Slice n × Matrix (Fin 2) (Fin 2) ℂ → {k // k ≠ k₀} → ℂ,
      ∀ z, f z = T (fibreEquation n (c, z.1)) := ⟨fun z => _, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Slice n × Matrix (Fin 2) (Fin 2) ℂ → {k // k ≠ k₀} → ℂ,
      ∀ z k, g z k = (c k ^ 2)⁻¹ * (blockPolynomial (cubicChart (place c) (c k₀) (rootWeight c k₀)
        z)).det.eval (c k + place c) := ⟨fun z k => _, fun _ _ => rfl⟩
  have hΨ := contDiff_cubicChart_apply (n := n) (place c) (c k₀) (rootWeight c k₀)
  have hfs : ContDiff ℂ ω f := by
    rw [funext hf]
    exact T.contDiff.comp (hF.comp contDiff_fst)
  have hgs : ContDiff ℂ ω g := contDiff_pi.2 fun k => by
    simp only [hg]
    exact contDiff_const.mul ((contDiff_apply_det (leval (c k + place c))).comp hΨ)
  have hfib : ∀ z, f z = 0 ↔ z.1 ∈ fibre n c := fun z => by
    rw [mem_fibre_iff_fibreEquation hn, hf]
    exact T.map_eq_zero_iff
  have hgf : ∀ z, f z = 0 → g z = 0 := fun z hz => funext fun k => by
    rw [hg, eval_det_cubicChart hn hc ((hfib z).1 hz) z.2 k.2, mul_zero, Pi.zero_apply]
  have h1 : ∀ Q, f (Q, 0) = g (Q, 0) := fun Q => funext fun k => by
    rw [hf, hg, hT, eval_det_cubicChart_zero hn, inv_mul_cancel_left₀ (pow_ne_zero 2 (h0 k k.2))]
  have h2 : fderiv ℂ f (Q₀, 0) = fderiv ℂ g (Q₀, 0) := by
    have h := fderiv_eq_zero_of_prod ((hfs.sub hgs).differentiable (by simp) (Q₀, 0))
      (fun Q => sub_eq_zero.2 (h1 Q)) fun m => by
        have h := (hfib (Q₀, m)).2 hQ₀
        rw [h, hgf _ h, sub_zero]
    rwa [fderiv_fun_sub (hfs.differentiable (by simp) _) (hgs.differentiable (by simp) _),
      sub_eq_zero] at h
  have hs : Function.Surjective (fderiv ℂ f (Q₀, 0)) := fun w => by
    obtain ⟨v, hv⟩ := surjective_fderiv_fibreEquation hn hc
      ((mem_fibre_iff_fibreEquation hn c Q₀).1 hQ₀) (T.symm w)
    have h3 : HasFDerivAt f (T ∘L fderiv ℂ (fun y => fibreEquation n (c, y)) Q₀ ∘L
        ContinuousLinearMap.fst ℂ _ _) (Q₀, 0) := by
      rw [funext hf]
      have h : HasFDerivAt (Prod.fst : Slice n × Matrix (Fin 2) (Fin 2) ℂ → Slice n)
        (ContinuousLinearMap.fst ℂ _ _) (Q₀, 0) := hasFDerivAt_fst
      exact T.hasFDerivAt.comp (Q₀, 0) (HasFDerivAt.comp (g := fun y => fibreEquation n (c, y))
        (Q₀, 0) (hF.differentiable (by simp) Q₀).hasFDerivAt h)
    refine ⟨(v, 0), ?_⟩
    rw [h3.fderiv]
    exact (congrArg T hv).trans (T.apply_symm_apply w)
  filter_upwards [eventually_eq_zero_of_imp (hfs.contDiffAt.hasStrictFDerivAt (by simp))
    (h2 ▸ hgs.contDiffAt.hasStrictFDerivAt (by simp)) hs ((hfib _).2 hQ₀) (.of_forall hgf)]
    with z hz h
  exact (hfib z).1 (hz (funext fun k => by rw [hg, h k k.2, mul_zero, Pi.zero_apply]))

end SeidelSmith
