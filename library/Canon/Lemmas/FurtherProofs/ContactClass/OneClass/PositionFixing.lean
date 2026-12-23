/-
Legendrian curves in a slab are put in general position by contact isotopies that fix a point.
-/
import Canon.Lemmas.Port.Manifold.LocalExtremum
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition

/-!
# General position with a fixed point

A contact isotopy that fixes a point turns the Legendrian curves through it, so that their height is
not critical there.  Then they are put in general position by contact isotopies that rest at the
point.

## Main results

* `ContactClass.IsLegendrianFamily.eventually_deriv_ne_zero`: the curves are turned.
* `ContactClass.BandedPlane.IsLiouville.exists_isContactIsotopy_fixing`: general position.
-/

open Set Function Filter Complex Manifold3 FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {τ : M → ℝ}

/-- **Turning at a point.**  The contact flow of the square of the distance from a point of the
plane turns the Legendrian curves through this point, so that their height is not critical there. -/
theorem IsLegendrianFamily.eventually_deriv_ne_zero {κ : ℝ} {ψ : M → ℂ} {a b : ℂ → ℝ}
    {e : (x : M) → TangentSpace (𝓡 3) x} {f m : M → ℝ} {σ : ℝ × ℝ → M} {t : ℝ}
    (hσ : IsLegendrianFamily α e σ) (h : IsSlabReading α C κ τ ψ a b (σ (0, t)))
    (hα : IsContactForm o α) (he : IsContactField α f m e) (hC : C ≠ 0) (hκ : κ ≠ 0)
    (hf : ∀ᶠ x in 𝓝 (σ (0, t)), f x = normSq (ψ x - ψ (σ (0, t))))
    (ha : DifferentiableAt ℝ a (ψ (σ (0, t)))) (hb : DifferentiableAt ℝ b (ψ (σ (0, t))))
    (h0 : a (ψ (σ (0, t))) ≠ 0 ∨ b (ψ (σ (0, t))) ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), deriv (fun u => τ (σ (s, u))) t ≠ 0 := by
  set z₀ := ψ (σ (0, t)) with hz₀
  have hF : ∀ z, HasFDerivAt (fun z => normSq (z - z₀))
      ((2 * (z - z₀).re) • reCLM + (2 * (z - z₀).im) • imCLM) z := fun z => by
    have h1 := (reCLM.hasFDerivAt (x := z)).sub_const z₀.re
    have h2 := (imCLM.hasFDerivAt (x := z)).sub_const z₀.im
    refine ((h1.mul h1).add (h2.mul h2)).congr_fderiv ?_
    ext w
    simp
    ring
  have hk : HasFDerivAt (fun z => (normSq (z - z₀) -
      2 / κ * (b z * (z - z₀).re - a z * (z - z₀).im)) / C)
      ((2 / (κ * C)) • (a z₀ • imCLM - b z₀ • reCLM)) z₀ := by
    have h1 := (reCLM.hasFDerivAt (x := z₀)).sub_const z₀.re
    have h2 := (imCLM.hasFDerivAt (x := z₀)).sub_const z₀.im
    refine (((hF z₀).sub (((hb.hasFDerivAt.mul h1).sub (ha.hasFDerivAt.mul h2)).const_mul
      (2 / κ))).mul_const C⁻¹).congr_fderiv ?_
    ext w
    simp
    field_simp
    exact neg_sub _ _
  obtain ⟨-, hm⟩ := hσ.fderiv_eq_of_hamiltonian h hα he (X := fun z => (2 / κ : ℝ) * (I * (z - z₀)))
    hf hκ hC (Eventually.of_forall fun z => ⟨(hF z).differentiableAt, fun w => by
      rw [(hF z).fderiv]
      simp
      field_simp
      ring, by
      rw [mul_div_cancel₀ _ hC]
      simp
      ring⟩) hk.differentiableAt
  refine (isThinAt_double_critical (hσ.contDiffAt_fst h) fun h1 h2 => ?_).2
  have h3 := (hσ.eventually_eq_zero h).self_of_nhds
  rw [h1, mul_zero, zero_add] at h3
  rw [hm, hk.fderiv] at h2
  replace h2 := (mul_eq_zero.1 (show 2 / (κ * C) * (a z₀ * (fderiv ℝ (ψ ∘ σ) (0, t) (0, 1)).im -
    b z₀ * (fderiv ℝ (ψ ∘ σ) (0, t) (0, 1)).re) = 0 from h2)).resolve_left (by positivity)
  have h4 : a z₀ ^ 2 + b z₀ ^ 2 ≠ 0 := by
    rcases h0 with h0 | h0 <;> positivity
  refine hσ.fderiv_snd_ne_zero h hα (Complex.ext (mul_left_cancel₀ h4 ?_) (mul_left_cancel₀ h4 ?_))
  · rw [zero_re]
    linear_combination a z₀ * h3 - b z₀ * h2
  · rw [zero_im]
    linear_combination b z₀ * h3 + a z₀ * h2

variable [CompactSpace M] {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {W : Set M} {q : M → Y}

omit [T2Space M] [CompactSpace M] in
/-- Off the skeleton and the middles of the bands the Liouville form is not zero in the
coordinates. -/
theorem BandedPlane.IsLiouville.exists_isSlabReading_ne_zero (hB : B.IsLiouville lam)
    (hW : B.IsSlabChart lam α C W τ q) {w : M} (hw : w ∈ W) (hwB : q w ∉ B.skeleton ∪ B.cocores) :
    ∃ (κ : ℝ) (ψ : M → ℂ) (a b : ℂ → ℝ), IsSlabReading α C κ τ ψ a b w ∧ κ ≠ 0 ∧
      Differentiable ℝ a ∧ Differentiable ℝ b ∧ (a (ψ w) ≠ 0 ∨ b (ψ w) ≠ 0) := by
  rcases hB.exists_isSlabReading hW hw with ⟨ψ, hz, hψ, h⟩ | ⟨i, ψ, hz, -, hψ, h⟩
  · refine ⟨2, ψ, _, _, h, two_ne_zero, imCLM.differentiable.neg, reCLM.differentiable, ?_⟩
    by_contra! h0
    have h1 : ψ w = 0 := Complex.ext h0.2 (neg_eq_zero.1 h0.1)
    refine hwB (Or.inl (Or.inl ⟨ψ w, ⟨?_, Or.inl h1⟩, hψ.self_of_nhds⟩))
    rw [h1, map_zero]
    norm_num
  · have hs := contDiff_infty_iff_deriv.1 contDiff_saddleProfile
    refine ⟨1, ψ, _, _, h, one_ne_zero,
      ((hs.1.comp imCLM.differentiable).const_mul 5).sub imCLM.differentiable,
      (((hs.2.differentiable (by simp)).comp imCLM.differentiable).const_mul 5).mul
        reCLM.differentiable, Or.inl (mul_saddleProfile_sub_ne_zero (fun h1 => ?_) hz.2)⟩
    exact hwB (Or.inr (hψ.self_of_nhds ▸ (B.strip_mem_cocores hz).2 h1))

/-- **General position with a fixed point.**  A point of the slab that is not over the skeleton or
the middle of a band can be fixed by the contact isotopy that carries finitely many Legendrian
curves to general position; the height is not critical where they pass the point. -/
theorem BandedPlane.IsLiouville.exists_isContactIsotopy_fixing (hB : B.IsLiouville lam)
    (hW : B.IsSlabChart lam α C W τ q) (hα : IsContactForm o α) {N : Set M} (hN : IsOpen N)
    (hNW : N ⊆ W) {κ : Type*} [Finite κ] {γ : κ → ℝ → M} (hγ : ∀ k, IsLegendrianCurve α (γ k))
    {K : Set ℝ} (hK : IsCompact K) (hγN : ∀ k, ∀ t ∈ K, γ k t ∈ N) {w : M} (hw : w ∈ N)
    (hwB : q w ∉ B.skeleton ∪ B.cocores) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ t, Φ t w = w) ∧
      ∀ k, (∀ t ∈ K, Φ 1 (γ k t) ∈ N) ∧
      {t ∈ K | deriv (fun u => τ (Φ 1 (γ k u))) t = 0}.Finite ∧
      (∀ t ∈ K, deriv (fun u => τ (Φ 1 (γ k u))) t = 0 →
        q (Φ 1 (γ k t)) ∉ B.skeleton ∪ B.cocores) ∧
      ∀ t ∈ K, γ k t = w → deriv (fun u => τ (Φ 1 (γ k u))) t ≠ 0 := by
  obtain ⟨κ', ψ, a, b, h, hκ, ha, hb, h0⟩ := hB.exists_isSlabReading_ne_zero hW (hNW hw) hwB
  obtain ⟨U, hU, hUo, hwU⟩ := eventually_nhds_iff.1 h.contMDiffAt_snd
  obtain ⟨f, hf, hfw, -⟩ := exists_contMDiff_eventually_eq hUo isCompact_singleton
    (singleton_subset_iff.2 hwU) (h := fun x => normSq (ψ x - ψ w)) fun x hx =>
      ((((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)).comp
        (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp x (hU x hx)).contMDiffWithinAt
  have hfin : ∀ k, {t ∈ K | γ k t = w}.Finite := fun k =>
    (hγ k).finite_of_isSlabReading hα hK (S := {w}) fun t ht =>
      have ⟨κ, ψ, a, b, h, _⟩ := hB.exists_isSlabReading_centres hW (hNW (hγN k t ht))
      ⟨κ, ψ, a, b, ψ w, h, Eventually.of_forall fun _ hx => congrArg ψ hx⟩
  obtain ⟨Φ, hΦ, hΦf, h1⟩ := ContactClass.exists_isContactIsotopy hα hf hγ hK hN hγN hfin
    (bad := fun _ _ => False) (bad' := fun c t => deriv (fun u => τ (c u)) t = 0)
    fun m v hv k σ hσ hσ0 => by
      refine ⟨fun t ht => isThinAt_of_eventually_notMem (by simp), fun t ht => ?_⟩
      have h2 : σ (0, t) = w := (hσ0 t).trans ht.2
      rw [← h2] at h hfw h0
      exact hσ.eventually_deriv_ne_zero h hα hv hW.pos.ne' hκ (hfw _ rfl) (ha _) (hb _) h0
  have hw0 : f w = 0 := by
    simpa using (hfw w rfl).self_of_nhds
  have hΦw : ∀ t, Φ t w = w := hΦf w hw0 (IsLocalMin.mfderiv_eq_zero' (by
    filter_upwards [hfw w rfl] with x hx
    rw [hw0, hx]
    exact normSq_nonneg _))
  obtain ⟨Ψ, hΨ, hΨw, h2⟩ := hB.exists_isContactIsotopy hW hα hN hNW
    (fun k => (hγ k).comp (hΦ.exists_pos 1)) hK (fun k t ht => ((h1 k).1 t ht).1)
    (isClosed_singleton (x := w)) fun k t ht hx => (h1 k).2 t ⟨ht, (Φ 1).injective
      (hx.trans (hΦw 1).symm)⟩
  refine ⟨_, hΦ.trans hΨ, fun t => ?_, fun k => ⟨(h2 k).1, (h2 k).2.2.1, (h2 k).2.2.2,
    fun t ht hx => (h2 k).2.1 t ht ?_⟩⟩
  · exact (congrArg (Ψ t) (hΦw t)).trans (hΨw w rfl t)
  · exact (congrArg (Ψ 1 ∘ Φ 1) hx).trans ((congrArg (Ψ 1) (hΦw 1)).trans (hΨw w rfl 1))

end ContactClass
