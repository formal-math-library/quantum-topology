/-
The tubes of an open book after a half twist.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FurtherProofs.ContactClass.GermTubes
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PageScrew
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.RegularZeros
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.StrandCoord

/-!
# The tubes of an open book after a half twist

* `HalfTwist.IsTwistBox.exists_twistTube`: tubes about the new binding that are adapted to the screw
  of the half twist and, along given arcs off the box, to the old tubes.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε θ : ℝ} {χ a : ℝ → ℝ} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L}

/-- The strand in the coordinates of the screw. -/
theorem screwCoord_zero (σ v : ℝ) : screwCoord σ (v, 0) = (v, (σ : ℂ)) := by
  simp [screwCoord, strandPoint]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The old function in the old tubes. -/
theorem IsBookFunction.exists_pageFunction_eq
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n) (p : ℝ × ℂ) :
    ∃ c : ℝ, 0 < c ∧ pageFunction θ s (T i p) = c • p.2 := by
  obtain ⟨t, w⟩ := p
  rcases eq_or_ne w 0 with rfl | hw
  · refine ⟨1, one_pos, ?_⟩
    rw [pageFunction, (hs.eq_zero_iff _).2 (mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩)]
    simp
  · have h1 : T i (t, w) ∉ ⋃ j, range (L j) := fun h => by
      obtain ⟨j, t', h⟩ := mem_iUnion.1 h
      rw [← T.core] at h
      exact hw (T.injective h).2.1.symm
    have h2 : s (T i (t, w)) ≠ 0 := fun h => h1 ((hs.eq_zero_iff _).1 h)
    have h3 : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    refine ⟨‖s (T i (t, w))‖ / ‖w‖, div_pos (norm_pos_iff.2 h2) (norm_pos_iff.2 hw), ?_⟩
    rw [pageFunction]
    nth_rw 1 [hs.eq_mul _ h1]
    rw [hρ i t w hw, Complex.real_smul]
    push_cast
    linear_combination ‖s (T i (t, w))‖ * w / ‖w‖ * h3

/-- **The tubes after a half twist.** -/
theorem IsTwistBox.exists_twistTube [CompactSpace M] [T2Space M] (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist 1 ε χ a) (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hT : T.PreservesOrientation o)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) {Ψ : ℝ × ℂ → M}
    (hΨ : IsPageScrew o (twist χ a s Φ ε) Φ ε θ Ψ)
    {κ : Type*} [Finite κ] {j : κ → Fin n} {t c : κ → ℝ} (hc : ∀ k, 0 < c k)
    (hL : ∀ k l, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      L (j k) (t k + c k * u) = L (j l) (t l + c l * v) → k = l ∧ u = v)
    (hdisj : ∀ k, ∀ u ∈ Icc (-1 : ℝ) 1, L (j k) (t k + c k * u) ∉ Φ '' box ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ₀ : ℝ, 0 < δ₀ → ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L')
      (δ : ℝ), 0 < δ ∧ δ < δ₀ ∧ L'.carrier = {x | twist χ a s Φ ε x = 0} ∧
      T'.PreservesOrientation o ∧
      (∀ i p, (∃ c : ℝ, 0 < c ∧ pageFunction θ (twist χ a s Φ ε) (T' i p) = c • p.2) ∧
        ‖pageFunction θ (twist χ a s Φ ε) (T' i p)‖ < δ₀) ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ (i : Fin n') (t' c' : ℝ), 0 < c' ∧
        ∀ u ∈ Icc (-(Real.pi + θ) - 3 * ε / 4) (Real.pi - θ + 3 * ε / 4), (∀ w,
          T' i (t' + c' * u, w) = Ψ (screwCoord σ (u, OpenPartialHomeomorph.univBall 0 δ w))) ∧
        ∀ v ∈ Metric.closedBall (0 : ℂ) r, ∀ i p, T' i p = Ψ (screwCoord σ (u, v)) →
          v = OpenPartialHomeomorph.univBall (0 : ℂ) δ p.2) ∧
      ∀ k, ∃ (i : Fin n') (t' c' : ℝ), 0 < c' ∧ ∀ u ∈ Icc (-1 : ℝ) 1, ∀ w,
        T' i (t' + c' * u, w) = T (j k) (t k + c k * u, OpenPartialHomeomorph.univBall 0 δ w) := by
  have hε := hΦ.pos
  have hpi := Real.pi_pos
  let u₀ : ℂ := -Complex.exp (-(θ * Complex.I))
  have hu₀ : u₀ ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hpf : pageFunction θ (twist χ a s Φ ε) =
      ContinuousLinearMap.mul ℝ ℂ u₀ ∘ twist χ a s Φ ε := funext fun x => by
    simp [pageFunction, u₀]
  have hF := hΦ.contMDiff_twist hs.contMDiff h
  let e : Bool ⊕ κ → ℝ × ℂ → M := Sum.elim (fun b => Ψ ∘ screwCoord (cond b 1 (-1)))
    fun k p => T (j k) (t k + c k * p.1, p.2)
  let a' : Bool ⊕ κ → ℝ := Sum.elim (fun _ => -(Real.pi + θ) - 3 * ε / 4) fun _ => -1
  let b' : Bool ⊕ κ → ℝ := Sum.elim (fun _ => Real.pi - θ + 3 * ε / 4) fun _ => 1
  have hwin : ∀ {u : ℝ}, u ∈ Icc (-(Real.pi + θ) - 3 * ε / 4) (Real.pi - θ + 3 * ε / 4) →
      ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ((u, (σ : ℂ)) : ℝ × ℂ) ∈
        screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3 := fun hu σ hσ => by
    refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rcases hσ with rfl | rfl <;> simp
  have hσ : ∀ b : Bool, (cond b 1 (-1) : ℝ) = 1 ∨ (cond b 1 (-1) : ℝ) = -1 := fun b => by
    cases b <;> simp
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (pageFunction θ (twist χ a s Φ ε)) := by
    rw [hpf]
    exact (ContinuousLinearMap.mul ℝ ℂ u₀).contMDiff.comp hF
  have hreg : ∀ x, pageFunction θ (twist χ a s Φ ε) x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pageFunction θ (twist χ a s Φ ε)) x) := fun x hx => by
    have hx : twist χ a s Φ ε x = 0 := by simpa [pageFunction] using hx
    rw [hpf]
    intro (y : ℂ)
    obtain ⟨v, hv⟩ := hΦ.surjective_mfderiv_twist h hs.contMDiff hs.surjective hx (y / u₀ : ℂ)
    refine ⟨v, (mfderiv_comp_apply x (ContinuousLinearMap.mul ℝ ℂ u₀).mdifferentiableAt
      (hF.mdifferentiable (by simp) x) v).trans ?_⟩
    rw [hv, ContinuousLinearMap.mfderiv_eq]
    exact mul_div_cancel₀ _ hu₀
  have he : ∀ k, ∀ u ∈ Icc (a' k) (b' k),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (e k) (u, 0) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (e k) (u, 0) := by
    rintro (b | k) u hu
    · obtain ⟨h1, h2⟩ := isLocalDiffeomorphAt_screwCoord (hσ b) (p := (u, 0)) (by simp)
      have h3 := hwin hu (hσ b)
      rw [← screwCoord_zero] at h3
      have h4 := hΨ.isLocalDiffeomorphAt _ h3
      exact ⟨IsLocalDiffeomorphAt.comp _ _ h1 h4, Manifold.Orientation.PreservesAt.comp
        (g := Ψ) (hΨ.preservesAt _ h3) h2 (h4.mdifferentiableAt (by simp))
          (h1.mdifferentiableAt (by simp))⟩
    · let A : ℝ × ℂ → ℝ × ℂ := fun p => (t k + c k * p.1, p.2)
      have hA : HasFDerivAt A ((c k • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (u, 0) :=
        ((hasFDerivAt_fst.const_mul (c k)).const_add (t k)).prodMk hasFDerivAt_snd
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ A (u, 0) :=
        isLocalDiffeomorphAt_of_injective isOpen_univ ((contDiff_const.add (contDiff_const.mul
          contDiff_fst)).prodMk contDiff_snd).contDiffOn (mem_univ _) hA fun v hv => by
            obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
            exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (hc k).ne') h2
      have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T (j k)) (A (u, 0)) := by
        have := isLocalDiffeomorphAt_tube T (j k) (A (u, 0))
        rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
      refine ⟨IsLocalDiffeomorphAt.comp _ _ h1 h2, Manifold.Orientation.PreservesAt.comp
        (g := T (j k)) (hT (j k) _) (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
        (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
      rw [hA.fderiv]
      refine (det_triangular_real_complex (b := c k) (c := 1) 0 fun v => ?_).symm.subst
        (motive := fun x => 0 < x) (by simpa using hc k)
      exact Prod.ext (by simp) (by simp)
  have hinj' : ∀ k l, ∀ u ∈ Icc (a' k) (b' k), ∀ v ∈ Icc (a' l) (b' l), e k (u, 0) = e l (v, 0) →
      k = l ∧ u = v := by
    have hmix : ∀ b k, ∀ u ∈ Icc (a' (Sum.inl b)) (b' (Sum.inl b)), ∀ v ∈ Icc (-1 : ℝ) 1,
        Ψ (screwCoord (cond b 1 (-1)) (u, 0)) ≠ T (j k) (t k + c k * v, 0) := by
      intro b k u hu v hv h1
      rw [screwCoord_zero, T.core] at h1
      exact hdisj k v hv (h1 ▸ hΨ.mem_image _ (hwin hu (hσ b)))
    rintro (b | k) (b₁ | l) u hu v hv h1
    · simp only [e, Sum.elim_inl, comp_apply, screwCoord_zero] at h1
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 (hΨ.injOn (hwin hu (hσ b)) (hwin hv (hσ b₁)) h1)
      refine ⟨congrArg Sum.inl ?_, rfl⟩
      have h3 : (cond b 1 (-1) : ℝ) = cond b₁ 1 (-1) := Complex.ofReal_inj.1 h2
      cases b <;> cases b₁ <;> first | rfl | norm_num at h3
    · exact absurd h1 (hmix b l u hu v hv)
    · exact absurd h1.symm (hmix b₁ k v hv u hu)
    · simp only [e, Sum.elim_inr, T.core] at h1
      obtain ⟨rfl, rfl⟩ := hL k l u hu v hv h1
      exact ⟨rfl, rfl⟩
  have hse : ∀ k, ∀ u ∈ Icc (a' k) (b' k), ∀ᶠ p in 𝓝 ((u, 0) : ℝ × ℂ),
      ∃ c : ℝ, 0 < c ∧ pageFunction θ (twist χ a s Φ ε) (e k p) = c • p.2 := by
    rintro (b | k) u hu
    · have h1 := (isLocalDiffeomorphAt_screwCoord (hσ b) (p := (u, 0)) (by simp)).1
      filter_upwards [h1.contMDiffAt.continuousAt.eventually ((isOpen_screwRegion _ _ _).mem_nhds
        (by rw [screwCoord_zero]; exact hwin hu (hσ b))),
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
          (show ‖((u, 0) : ℝ × ℂ).2‖ < 1 by simp)] with p hp hp'
      obtain ⟨c, hc, h2⟩ := exp_mul_screwCoord (hσ b) hp'
      exact ⟨c, hc, (hΨ.apply_eq _ hp).trans h2⟩
    · have h1 : T (j k) (t k + c k * u, 0) ∉ Φ '' twistCore ε := fun h1 => hdisj k u hu (by
        rw [← T.core]
        exact image_mono (twistCore_subset_box hε) h1)
      have h2 : ContinuousAt (fun p : ℝ × ℂ => T (j k) (t k + c k * p.1, p.2)) (u, 0) :=
        (T.contMDiff (j k)).continuous.continuousAt.comp (by fun_prop)
      filter_upwards [h2.eventually (hΦ.isClosed_image_twistCore.isOpen_compl.mem_nhds h1)]
        with p hp
      obtain ⟨c', hc', h3⟩ := hs.exists_pageFunction_eq hρ (j k) (t k + c k * p.1, p.2)
      refine ⟨c', hc', Eq.trans ?_ h3⟩
      exact congrArg (fun z => -(Complex.exp (-(θ * Complex.I)) * z)) (hΦ.twist_of_notMem h hp)
  have hab : ∀ k, a' k ≤ b' k := by
    rintro (b | k)
    · simp only [a', b', Sum.elim_inl]
      linarith
    · simp [a', b']
  obtain ⟨r, hr, htube⟩ := exists_tube_of_germs o hsm hreg hab (fun k u hu => (he k u hu).1)
    (fun k => ⟨a' k, left_mem_Icc.2 (hab k), (he k _ (left_mem_Icc.2 (hab k))).2⟩) hinj' hse
  refine ⟨r, hr, fun δ₀ hδ₀ => ?_⟩
  obtain ⟨n', L', T', δ, hδ, hδ', hL', hT', hs', hcore, hr'⟩ := htube δ₀ hδ₀
  refine ⟨n', L', T', δ, hδ, hδ', ?_, hT', fun i p => hs' i p.1 p.2, ?_, fun k => hcore (Sum.inr k)⟩
  · rw [hL']
    ext x
    simp [pageFunction]
  · intro σ hσ
    obtain ⟨b, rfl⟩ : ∃ b : Bool, cond b 1 (-1) = σ := by
      rcases hσ with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨i, t', c', hc', h1⟩ := hcore (Sum.inl b)
    exact ⟨i, t', c', hc', fun u hu => ⟨h1 u hu, hr' (Sum.inl b) u hu⟩⟩

end FurtherProofs.ContactClass.HalfTwist
