/-
The passages of an edge across a horizontal segment of the band of the meridian.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalCrossings

/-!
# Passages across a horizontal segment

A horizontal segment of the band of the meridian that crosses a curve of band strands meets it
from the right to the left, going up in the angle, and finds there the jump of a domain.  If the
segment crosses one strand of each residue, the jumps of an edge add up to the passages of the
angle of the torus along the edge, so they see only the windows of its ends.

## Main results

* `KnotFloer.SurgeryFormula.sum_crossCount_windows`: the passages of all residues together.
* `KnotFloer.SurgeryFormula.sub_eq_sum_jumps`: a segment sees the sum of the jumps on it.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.eventually_sub_eq`: the jump at a strand;
  `eventually_sub_eq_dir`: along any direction to its right.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open HeegaardFloer (CurveFamily.IsCurveFamily velocity)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- **The passages of all residues**: the parameters of one height in the windows of the residues
are passed, in sum, as often as that height is passed by the angle of the torus. -/
theorem sum_crossCount_windows {q : ℕ} (hq : 0 < q) {N : ℤ} (hN : IsCoprime (q : ℤ) N)
    (x₀ y₁ y₂ : ℝ) :
    ∑ r : Fin q, crossCount ((x₀ + strandWindow q N (r : ℕ) * (2 * π)) / q) y₁ y₂ =
      crossCount x₀ ((q : ℝ) * y₁) ((q : ℝ) * y₂) := by
  classical
  set w : Fin q → ℤ := fun r => strandWindow q N (r : ℕ) with hw
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hinj : Injective fun r : Fin q => (w r : ZMod q) := fun r s e => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    have hd : (q : ℤ) ∣ ((s : ℕ) : ℤ) - (r : ℕ) :=
      ⟨N * k + strandTurns q N (s : ℕ) - strandTurns q N (r : ℕ), by
        linear_combination N * hk - strandWindow_spec hN ((s : ℕ) : ℤ) +
          strandWindow_spec hN ((r : ℕ) : ℤ)⟩
    have := Int.eq_zero_of_abs_lt_dvd hd
      (abs_lt.2 ⟨by have := r.2; omega, by have := s.2; omega⟩)
    exact Fin.ext (by omega)
  have : NeZero q := ⟨hq.ne'⟩
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  set G : ℤ → ℤ := fun M => ∑ r, (M - w r) / (q : ℤ) with hG
  have hstep : ∀ M, G (M + 1) = G M + 1 := fun M => by
    obtain ⟨r₀, hr₀, huniq⟩ := hbij.existsUnique ((M + 1 : ℤ) : ZMod q)
    simp only [hG]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single r₀]
    · obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hr₀
      rw [hk, Int.mul_ediv_cancel_left _ hqz.ne', show M - w r₀ = (q - 1) + (k - 1) * q by
        linear_combination hk, Int.add_mul_ediv_right _ _ hqz.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    · intro r _ hr
      have hnd : ¬ (q : ℤ) ∣ M + 1 - w r := fun h =>
        hr (huniq r ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h))
      have e := Int.mul_ediv_add_emod (M - w r) q
      have h0 := Int.emod_nonneg (M - w r) hqz.ne'
      have h1 := Int.emod_lt_of_pos (M - w r) hqz
      have h2 : (M - w r) % q + 1 < q := by
        by_contra! hle
        refine hnd ⟨(M - w r) / q + 1, ?_⟩
        rw [mul_add, mul_one]
        omega
      rw [show M + 1 - w r = ((M - w r) % q + 1) + (M - w r) / q * q by linarith,
        Int.add_mul_ediv_right _ _ hqz.ne', Int.ediv_eq_zero_of_lt (by omega) h2, zero_add,
        sub_self]
    · simp
  have hlin : ∀ M, G M = M + G 0 := fun M => by
    induction M using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hstep, ih]; ring
    | pred i ih =>
      have := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      linarith
  have hfl : ∀ (y : ℝ) (r : Fin q),
      ⌊(y - (x₀ + (w r : ℝ) * (2 * π)) / q) / (2 * π)⌋ =
        (⌊((q : ℝ) * y - x₀) / (2 * π)⌋ - w r) / (q : ℤ) := fun y r => by
    rw [← Int.floor_sub_intCast, ← Int.floor_div_natCast]
    congr 1
    field_simp
    ring
  simp only [crossCount, Finset.sum_sub_distrib]
  simp only [hw] at hfl
  simp only [hfl]
  show G _ - G _ = _
  rw [hlin ⌊((q : ℝ) * y₂ - x₀) / (2 * π)⌋, hlin ⌊((q : ℝ) * y₁ - x₀) / (2 * π)⌋]
  ring

/-- **A segment sees the sum of the jumps on it.** -/
theorem sub_eq_sum_jumps {f J : ℝ → ℤ} (E : Finset ℝ) {A B : ℝ} (hAB : A ≤ B)
    (hE : ∀ e ∈ E, e ∈ Ioo A B)
    (hconst : ∀ u v, A ≤ u → u ≤ v → v ≤ B → (∀ e ∈ E, e ∉ Icc u v) → f v = f u)
    (hjump : ∀ e ∈ E, ∀ᶠ τ in 𝓝[>] 0, f (e + τ) - f (e - τ) = J e) :
    f B - f A = ∑ e ∈ E, J e := by
  classical
  induction E using Finset.induction_on_max generalizing B with
  | empty => simp [hconst A B le_rfl hAB le_rfl (by simp)]
  | insert e E hlt ih =>
    have he : e ∈ insert e E := Finset.mem_insert_self _ _
    obtain ⟨hA, hB⟩ := hE e he
    have hsmall : ∀ e' ∈ E, ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < e - e' := fun e' h =>
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (hlt e' h)))
    have hlow : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < e - A :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hA))
    have hhigh : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < B - e :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hB))
    obtain ⟨τ, h1, h2, h3, h4, h5⟩ := ((hjump e he).and ((eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Ioi 0)).and (hlow.and (hhigh.and ((Finset.eventually_all E).2 hsmall))))).exists
    simp only [mem_Ioi] at h2
    have hlast : f B = f (e + τ) := hconst _ _ (by linarith) (by linarith) le_rfl fun x hx hx' => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · linarith [hx'.1]
      · linarith [hx'.1, hlt x hx]
    have hfirst := ih (B := e - τ) (by linarith)
      (fun x hx => ⟨(hE x (Finset.mem_insert_of_mem hx)).1, by linarith [h5 x hx]⟩)
      (fun u v hu huv hv h => hconst u v hu huv (by linarith) fun x hx hx' => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · linarith [hx'.2]
        · exact h x hx hx')
      (fun x hx => hjump x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert fun h => (hlt e h).false, hlast]
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}

/-- **The jump along a direction**: a segment of the band in a direction `e` to the side right of a
strand finds there the jump of a function across the curve. -/
theorem IsFractionalSystem.eventually_sub_eq_dir
    (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ) {fam : Fin (t + 1) → Circle → S}
    (hfam : CurveFamily.IsCurveFamily fam) (hμ : fam F.μ = γ) {C : Set S} (hC : IsClosed C)
    {f : S → ℤ} (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {j : ℤ} {θ : ℝ}
    (hθ : |θ| < 3 / 4) {k : ℤ}
    (hn : HasJump f γ ((a₀ + strandWindow q N j * (2 * π) - δ₀ * θ) / q) k)
    (hloc : ∀ᶠ y in 𝓝 (F.band F.μ (L j θ, θ)), y ∈ C → y ∈ range γ) {e : ℝ × ℝ}
    (he : 0 < e.1 - deriv (L j) θ * e.2) :
    ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (L j θ + τ * e.1, θ + τ * e.2)) -
      f (F.band F.μ (L j θ - τ * e.1, θ - τ * e.2)) = k := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  have hδ := D.frame.pos
  set w : ℝ := strandWindow q N j * (2 * π) with hw
  set y₀ := (a₀ + w - δ₀ * θ) / q with hy₀
  set h : ℝ → ℝ := fun r => (a₀ + w - q * r) / δ₀ with hh
  have h0 : h y₀ = θ := by
    simp only [hh, hy₀]
    field_simp
    ring
  have hd : HasDerivAt h (-(q : ℝ) / δ₀) y₀ := by
    have := (((hasDerivAt_id y₀).const_mul (q : ℝ)).const_sub (a₀ + w)).div_const δ₀
    simpa using this
  have hnear : ∀ᶠ r in 𝓝 y₀, |h r| < 3 / 4 :=
    (hd.continuousAt.abs).preimage_mem_nhds (Iio_mem_nhds (by rw [h0]; exact hθ))
  have hcγ : ∀ᶠ r in 𝓝 y₀, γ (Circle.exp r) = F.band F.μ (L j (h r), h r) := by
    filter_upwards [hnear] with r hr
    rw [← D.apply_strandParam j hr.le, strandParam]
    congr 2
    simp only [hh, hw]
    field_simp
    ring
  have hγd : HasDerivAt (fun r => (L j (h r), h r))
      (deriv (L j) θ * (-(q : ℝ) / δ₀), -(q : ℝ) / δ₀) y₀ :=
    (((D.strands.contDiff j).differentiable (by simp) θ).hasDerivAt.comp_of_eq y₀ hd h0.symm).prodMk
      hd
  have hband : γ (Circle.exp y₀) = F.band F.μ (L j θ, θ) := by
    rw [hcγ.self_of_nhds, h0]
  -- off the curves beside the point
  have hpath : Continuous fun u : ℝ => F.band F.μ (L j θ + u * e.1, θ + u * e.2) :=
    (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
  have hoff : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → F.band F.μ (L j θ + u * e.1, θ + u * e.2) ∉ C := by
    have hline : ∀ i : ℤ, Continuous fun u : ℝ => L i (θ + u * e.2) - (L j θ + u * e.1) := fun i =>
      ((D.strands.contDiff i).continuous.comp (by fun_prop)).sub (by fun_prop)
    have hlev : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 →
        F.band F.μ (L j θ + u * e.1, θ + u * e.2) ∉ range γ := by
      have hlo := ((hline (j - 1)).tendsto' 0 (L (j - 1) θ - L j θ) (by simp)).eventually
        (Iio_mem_nhds (sub_neg.2 (D.strands.strictMono θ (by omega))))
      have hhi := ((hline (j + 1)).tendsto' 0 (L (j + 1) θ - L j θ) (by simp)).eventually
        (Ioi_mem_nhds (sub_pos.2 (D.strands.strictMono θ (by omega))))
      have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), |θ + u * e.2| < 3 / 4 :=
        ((by fun_prop : Continuous fun u : ℝ => |θ + u * e.2|).tendsto' 0 |θ| (by simp)).eventually
          (Iio_mem_nhds hθ)
      have hself : HasDerivAt (fun u : ℝ => L j (θ + u * e.2) - (L j θ + u * e.1))
          (deriv (L j) θ * e.2 - e.1) 0 := by
        have h1 : HasDerivAt (fun u : ℝ => θ + u * e.2) e.2 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e.2).const_add θ
        have h2 : HasDerivAt (fun u : ℝ => L j θ + u * e.1) e.1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e.1).const_add (L j θ)
        exact (((D.strands.contDiff j).differentiable (by simp) θ).hasDerivAt.comp_of_eq 0 h1
          (by simp)).sub h2
      have hne := hself.eventually_ne (c := 0) (ne_of_lt (by linarith [he]))
      filter_upwards [hlo, hhi, hsmall, eventually_nhdsWithin_iff.1 hne] with u hl hh hs hu hu0 hmem
      obtain ⟨i, hi⟩ := (D.curve.band_mem_middle_iff D.strands D.frame D.injective hs.le).1 hmem
      set g := D.strands.strictMono (θ + u * e.2)
      have h1 : j - 1 < i := g.lt_iff_lt.1 (by linarith)
      have h2 : i < j + 1 := g.lt_iff_lt.1 (by linarith)
      obtain rfl : i = j := by omega
      exact hu hu0 (by linarith)
    have hC' := (hpath.tendsto' 0 _ (by simp)).eventually hloc
    filter_upwards [hlev, hC'] with u hu hu' hne hmem
    exact hu hne (hu' hmem)
  obtain ⟨τ₀, hτ₀, hball⟩ := Metric.eventually_nhds_iff.1 hoff
  filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
  have key := Plus.sub_eq_of_hasJump_coords_near (P := F.band F.μ) hC hf (c := γ)
    (by rw [← hμ]; exact hfam.injective _) (by rw [← hμ]; exact hfam.contMDiff _)
    (by rw [← hμ]; exact hfam.velocity_ne_zero _) hn (by rwa [hband]) hγd hcγ
    ((F.isBand F.μ).contMDiff.mdifferentiableAt (by simp))
    (by rw [h0]; exact F.band_pos F.μ (L j θ, θ) (hθ.trans (by norm_num))) (e := e)
    (by
      have := mul_pos (div_pos (Nat.cast_pos.2 D.strands.pos : (0 : ℝ) < q) hδ) he
      simp only [neg_div]
      linarith)
    hτ.1 ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun u hu hne => by
      simpa [h0, Prod.smul_def] using hball (show dist u 0 < τ₀ by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact (abs_le.2 hu).trans_lt hτ.2) hne)
  simpa [h0, Prod.smul_def, sub_eq_add_neg] using key

/-- **The jump at a strand**: just above a strand in the angle a function exceeds its value just
below by its jump across the curve there. -/
theorem IsFractionalSystem.eventually_sub_eq
    (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ) {fam : Fin (t + 1) → Circle → S}
    (hfam : CurveFamily.IsCurveFamily fam) (hμ : fam F.μ = γ) {C : Set S} (hC : IsClosed C)
    {f : S → ℤ} (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {j : ℤ} {θ : ℝ}
    (hθ : |θ| < 3 / 4) {k : ℤ}
    (hn : HasJump f γ ((a₀ + strandWindow q N j * (2 * π) - δ₀ * θ) / q) k)
    (hloc : ∀ᶠ y in 𝓝 (F.band F.μ (L j θ, θ)), y ∈ C → y ∈ range γ) :
    ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (L j θ + τ, θ)) - f (F.band F.μ (L j θ - τ, θ)) = k := by
  simpa using D.eventually_sub_eq_dir hfam hμ hC hf hθ hn hloc (e := (1, 0)) (by simp)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
