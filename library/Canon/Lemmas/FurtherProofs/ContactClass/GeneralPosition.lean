/-
Legendrian curves in a slab are put in general position with respect to a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.AvoidCentres
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.TurnPosition

/-!
# General position in a slab

A contact isotopy carries finitely many Legendrian curves of a slab to curves on which the height
has finitely many critical points, none of them over the skeleton or the middle of a band.

## Main results

* `ContactClass.BandedPlane.IsLiouville.exists_isContactIsotopy`: the contact isotopy.
* `ContactClass.BandedPlane.IsSlabChart.exists_isDisc`: overtwisted discs with boundary in a slab.
-/

open Set Function Filter Complex Manifold3 FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {τ : M → ℝ}
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {W : Set M} {q : M → Y}
  {o : Manifold.Orientation (𝓡 3) M} {f m : M → ℝ} {v : (x : M) → TangentSpace (𝓡 3) x}
  {σ : ℝ × ℝ → M} {t : ℝ}

namespace BandedPlane.IsLiouville

/-- The contact flow of the height of the page moves critical points off the middles of the
bands. -/
theorem isThinAt_cocores [T2Space M] (hB : B.IsLiouville lam) (hW : B.IsSlabChart lam α C W τ q)
    (hα : IsContactForm o α) (hv : IsContactField α f m v) (hσ : IsLegendrianFamily α v σ)
    (hx : σ (0, t) ∈ W) (hq : q (σ (0, t)) ∉ B.centres)
    (hf : ∀ᶠ x in 𝓝 (σ (0, t)), f x = B.height (q x)) :
    IsThinAt {p | deriv (fun u => τ (σ (p.1, u))) p.2 = 0 ∧ σ p ∈ q ⁻¹' B.cocores} (0, t) := by
  rcases hB.exists_isSlabReading hW hx with ⟨ψ, hz, hψ, h⟩ | ⟨i, ψ, hz, -, hψ, h⟩
  · refine hσ.isThinAt_wall h (g := fun _ => 1) contDiff_const ?_ (by simp)
    filter_upwards [hψ, h.contMDiffAt_snd.self_of_nhds.continuousAt.eventually
      ((isOpen_lt continuous_normSq continuous_const).mem_nhds
        (show normSq (ψ (σ (0, t))) < 5 by linarith))] with x hx hx5 hxS
    exact absurd (hx ▸ hxS) (B.disc_notMem_cocores hx5)
  · have hc := h.contMDiffAt_snd.self_of_nhds.continuousAt
    have hb := hc.eventually ((isOpen_band d).mem_nhds hz)
    have h0 : ψ (σ (0, t)) ≠ 0 := fun h0 =>
      hq (hψ.self_of_nhds ▸ (B.strip_mem_centres hz).2 h0)
    refine hσ.isThinAt_wall h (g := fun z => z.im) imCLM.contDiff ?_ fun h1 => ?_
    · filter_upwards [hψ, hb, hc.eventually_ne h0] with x hx hxb hx0 hxS
      have h1 : (ψ x).im = 0 := (B.strip_mem_cocores hxb).1 (by rw [hx]; exact hxS)
      have h2 : saddleProfile 0 = 0 := by linarith [neg_zero (G := ℝ) ▸ saddleProfile_neg 0]
      refine ⟨h1, fun w hw => ?_⟩
      rw [h1, h2, mul_zero, sub_zero, zero_mul, zero_add] at hw
      refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L w) imCLM.fderiv).trans
        ((mul_eq_zero.1 hw).resolve_left (mul_ne_zero ?_ fun h3 => hx0 (Complex.ext h3 h1)))
      linarith [one_le_deriv_saddleProfile_zero]
    · have hF : ∀ z, HasFDerivAt (bandProfile d)
          ((-(2 * d * Real.sin (2 * d * z.re))) • reCLM + z.im • imCLM) z := fun z => by
        refine (((reCLM.hasFDerivAt (x := z)).const_mul (2 * d : ℝ)).cos.add
          (((imCLM.hasFDerivAt (x := z)).pow 2).mul_const 2⁻¹)).congr_fderiv ?_
        ext w
        simp
        ring
      have hf' : ∀ᶠ x in 𝓝 (σ (0, t)), f x = bandProfile d (ψ x) := by
        filter_upwards [hf, hψ, hb] with x hx hx' hxb
        rw [hx, ← hx', B.height_strip i _ hxb]
      have h2 := (hσ.eventually_contactField h hα hv
        (Eventually.of_forall fun z => (hF z).differentiableAt) hf').self_of_nhds.1 1
      rw [(hF _).fderiv] at h2
      refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L _) imCLM.fderiv).trans_ne fun h3 => ?_
      replace h3 : (fderiv ℝ (ψ ∘ σ) (0, t) (1, 0)).im = 0 := h3
      rw [h3] at h2
      have hd : (0 : ℝ) < 2 * d := by
        have : (0 : ℝ) < d := by exact_mod_cast Fin.pos i
        positivity
      have h4 := (lt_div_iff₀' hd).1 hz.1
      rw [← abs_of_pos hd, ← abs_mul, abs_lt] at h4
      have h5 : 2 * d * Real.sin (2 * d * (ψ (σ (0, t))).re) = 0 := by simpa using h2.symm
      exact h0 (Complex.ext ((mul_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt h4.1 h4.2).1
        ((mul_eq_zero.1 h5).resolve_left hd.ne'))).resolve_left hd.ne') h1)

/-- The contact flow of the function that turns the disc makes critical points simple and moves them
off the skeleton. -/
theorem isThinAt_skeleton [T2Space M] (hB : B.IsLiouville lam) (hW : B.IsSlabChart lam α C W τ q)
    (hα : IsContactForm o α) (hv : IsContactField α f m v) (hσ : IsLegendrianFamily α v σ)
    (hx : σ (0, t) ∈ W) (hq : q (σ (0, t)) ∉ B.centres) (hqc : q (σ (0, t)) ∉ B.cocores) {H : Y → ℝ}
    (hH₁ : ∀ ζ, normSq ζ < 5 → H (B.disc ζ) = (5 - normSq ζ) ^ 2)
    (hH₂ : ∀ i, ∀ z ∈ band d, H (B.strip i z) = z.im ^ 2)
    (hf : ∀ᶠ x in 𝓝 (σ (0, t)), f x = H (q x)) :
    IsThinAt {p | deriv (fun u => τ (σ (p.1, u))) p.2 = 0 ∧
      (deriv (deriv fun u => τ (σ (p.1, u))) p.2 = 0 ∨ σ p ∈ q ⁻¹' (B.skeleton ∪ B.cocores))}
      (0, t) := by
  rcases hB.exists_isSlabReading hW hx with ⟨ψ, hz, hψ, h⟩ | ⟨i, ψ, hz, -, hψ, h⟩
  · have h5 : normSq (ψ (σ (0, t))) < 5 := by linarith
    have hb := h.contMDiffAt_snd.self_of_nhds.continuousAt.eventually
      ((isOpen_lt continuous_normSq continuous_const).mem_nhds h5)
    obtain ⟨n, hn, hsk⟩ := B.exists_pow_im_eq_zero
    refine hσ.isThinAt_disc h hW.pos.ne' hα hv ?_
      (fun h0 => hq (hψ.self_of_nhds ▸ (B.disc_mem_centres h5).2 h0)) h5 hn ?_
    · filter_upwards [hf, hψ, hb] with x hx hx' hxb
      rw [hx, ← hx', hH₁ _ hxb]
    · filter_upwards [hψ, hb] with x hx hxb hxS
      rw [mem_preimage, ← hx] at hxS
      exact hsk _ hxb (hxS.resolve_right (B.disc_notMem_cocores hxb))
  · have hc := h.contMDiffAt_snd.self_of_nhds.continuousAt
    have hb := hc.eventually ((isOpen_band d).mem_nhds hz)
    have h0 : (ψ (σ (0, t))).im ≠ 0 := fun h0 =>
      hqc (hψ.self_of_nhds ▸ (B.strip_mem_cocores hz).2 h0)
    refine hσ.isThinAt_strip h hW.pos.ne' hα hv ?_ h0 hz.2 ?_
    · filter_upwards [hf, hψ, hb] with x hx hx' hxb
      rw [hx, ← hx', hH₂ _ _ hxb]
    · filter_upwards [hψ, hb, hc.eventually (continuous_im.continuousAt.eventually_ne h0)]
        with x hx hxb hx0 hxS
      rw [mem_preimage, ← hx] at hxS
      exact B.re_eq_zero_of_strip_mem_skeleton hxb
        (hxS.resolve_right fun h => hx0 ((B.strip_mem_cocores hxb).1 h))

/-- The points of an open set that do not lie over a zero of the Liouville form are open. -/
theorem isOpen_notMem_centres (hB : B.IsLiouville lam) (hW : B.IsSlabChart lam α C W τ q)
    {N : Set M} (hN : IsOpen N) (hNW : N ⊆ W) : IsOpen {x ∈ N | q x ∉ B.centres} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨κ, ψ, a, b, h, -, -, hc⟩ := hB.exists_isSlabReading_centres hW (hNW hx.1)
  filter_upwards [hN.mem_nhds hx.1, hc, h.contMDiffAt_snd.self_of_nhds.continuousAt.eventually_ne
    fun h0 => hx.2 (hc.self_of_nhds.2 h0)] with y hy h1 h2 using ⟨hy, fun h3 => h2 (h1.1 h3)⟩

/-- **General position.**  A contact isotopy carries finitely many Legendrian curves of a slab to
curves on which the height has finitely many critical points, none of them over the skeleton or the
middle of a band.  It can rest on a closed set if the height is not critical where the curves meet
this set. -/
theorem exists_isContactIsotopy [T2Space M] [CompactSpace M] (hB : B.IsLiouville lam)
    (hW : B.IsSlabChart lam α C W τ q) (hα : IsContactForm o α) {N : Set M} (hN : IsOpen N)
    (hNW : N ⊆ W) {κ : Type*} [Finite κ] {γ : κ → ℝ → M} (hγ : ∀ k, IsLegendrianCurve α (γ k))
    {K : Set ℝ} (hK : IsCompact K) (hγN : ∀ k, ∀ t ∈ K, γ k t ∈ N) {Q : Set M} (hQ : IsClosed Q)
    (hγQ : ∀ k, ∀ t ∈ K, γ k t ∈ Q → deriv (fun u => τ (γ k u)) t ≠ 0) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ x ∈ Q, ∀ t, Φ t x = x) ∧
      ∀ k, (∀ t ∈ K, Φ 1 (γ k t) ∈ N) ∧
        (∀ t ∈ K, Φ 1 (γ k t) ∈ Q → deriv (fun u => τ (Φ 1 (γ k u))) t ≠ 0) ∧
        {t ∈ K | deriv (fun u => τ (Φ 1 (γ k u))) t = 0}.Finite ∧
        ∀ t ∈ K, deriv (fun u => τ (Φ 1 (γ k u))) t = 0 →
          q (Φ 1 (γ k t)) ∉ B.skeleton ∪ B.cocores := by
  obtain ⟨Φ₁, hΦ₁, hQ₁, h₁⟩ := hB.exists_isContactIsotopy_centres hW hα hN hNW hγ hK hγN hQ hγQ
  have hN' := hB.isOpen_notMem_centres hW hN hNW
  have hN'W : {x ∈ N | q x ∉ B.centres} ⊆ W := fun x hx => hNW hx.1
  have hγ₁ : ∀ k, IsLegendrianCurve α (Φ₁ 1 ∘ γ k) := fun k => (hγ k).comp (hΦ₁.exists_pos 1)
  obtain ⟨Φ₂, hΦ₂, hQ₂, h₂⟩ := exists_isContactIsotopy_critical hα hW.isOpen hW.contMDiffOn_fst
    (B.contMDiff_height.comp_contMDiffOn hW.contMDiffOn_snd) hγ₁ hK hN' hN'W
    (fun k t ht => ⟨(h₁ k t ht).1, (h₁ k t ht).2.2⟩) hQ (fun k t ht => (h₁ k t ht).2.1)
    (bad := fun c t => q (c t) ∈ B.cocores) fun f m v hv k σ hσ hσ0 t ht hf _ =>
      hB.isThinAt_cocores hW hα hv hσ (hσ0 t ▸ hNW (h₁ k t ht).1) (hσ0 t ▸ (h₁ k t ht).2.2) hf
  have hγ₂ : ∀ k, IsLegendrianCurve α (Φ₂ 1 ∘ Φ₁ 1 ∘ γ k) := fun k =>
    (hγ₁ k).comp (hΦ₂.exists_pos 1)
  obtain ⟨H, hH, hH₁, hH₂⟩ := B.exists_turn
  obtain ⟨Φ₃, hΦ₃, hQ₃, h₃⟩ := exists_isContactIsotopy_critical hα hW.isOpen hW.contMDiffOn_fst
    (hH.comp_contMDiffOn hW.contMDiffOn_snd) hγ₂ hK hN' hN'W (fun k t ht => (h₂ k t ht).1) hQ
    (fun k t ht => (h₂ k t ht).2.1)
    (bad := fun c t => deriv (deriv fun u => τ (c u)) t = 0 ∨ q (c t) ∈ B.skeleton ∪ B.cocores)
    fun f m v hv k σ hσ hσ0 t ht hf h0 => hB.isThinAt_skeleton hW hα hv hσ
      (hσ0 t ▸ hN'W (h₂ k t ht).1) (hσ0 t ▸ (h₂ k t ht).1.2) (hσ0 t ▸ (h₂ k t ht).2.2 h0) hH₁ hH₂ hf
  refine ⟨_, (hΦ₁.trans hΦ₂).trans hΦ₃, fun x hx t => ?_, fun k => ⟨fun t ht => (h₃ k t ht).1.1,
    fun t ht => (h₃ k t ht).2.1, ?_, fun t ht h0 h1 => (h₃ k t ht).2.2 h0 (Or.inr h1)⟩⟩
  · exact (congrArg (Φ₃ t) ((congrArg (Φ₂ t) (hQ₁ x hx t)).trans (hQ₂ x hx t))).trans (hQ₃ x hx t)
  refine finite_deriv_eq_zero hK (fun t ht => contDiffAt_infty.1 (ContMDiffAt.contDiffAt ?_) 2)
    fun t ht h0 h1 => (h₃ k t ht).2.2 h0 (Or.inl h1)
  exact (hW.contMDiffOn_fst.contMDiffAt (hW.isOpen.mem_nhds (hN'W (h₃ k t ht).1))).comp t
    ((hγ₂ k).comp (hΦ₃.exists_pos 1)).contMDiff.contMDiffAt

end BandedPlane.IsLiouville

omit [IsManifold (𝓡 3) ∞ M] in
/-- The boundary of an overtwisted disc is a Legendrian curve. -/
theorem isLegendrianCurve_of_isDisc {D : ℂ → M} (hD : IsOvertwisted.IsDisc α D) :
    IsLegendrianCurve α fun u : ℝ => D (exp (u * I)) := by
  obtain ⟨hD, -, himm, hbd⟩ := hD
  have hn : ∀ u : ℝ, ‖exp (u * I)‖ = 1 := norm_exp_ofReal_mul_I
  have he : ContDiff ℝ ∞ fun u : ℝ => exp (u * I) :=
    Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)
  have hd : ∀ u : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => D (exp (u * I))) u (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D (exp (u * I)) (exp (u * I) * I) := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => exp (u * I)) (exp (u * I) * (1 * I)) u :=
      (((hasDerivAt_id u).ofReal_comp).mul_const I).cexp
    have h2 := mfderiv_comp_apply u (hD.mdifferentiable (by simp) (exp (u * I)))
      (he.contMDiff.mdifferentiable (by simp) u) (1 : ℝ)
    rw [mfderiv_eq_fderiv, h1.hasFDerivAt.fderiv] at h2
    exact h2.trans (congrArg _ ((one_smul ℝ _).trans (by rw [one_mul])))
  refine ⟨hD.comp he.contMDiff, fun u => ?_, fun u h => ?_⟩
  · rw [hd]
    refine Eq.trans (congrArg _ ?_) ((hbd _ (hn u) _).2 ⟨exp (u * I) * I, rfl⟩)
    exact funext fun i => by fin_cases i; rfl
  · have h1 := himm (exp (u * I)) (by simp [hn]) (((hd u).symm.trans h).trans (map_zero _).symm)
    exact mul_ne_zero (exp_ne_zero _) I_ne_zero h1

/-- **General position of an overtwisted disc.**  An overtwisted disc with boundary in a slab is
carried by a contact isotopy to one whose boundary has finitely many points at which the height is
critical, none of them over the skeleton or the middle of a band. -/
theorem BandedPlane.IsSlabChart.exists_isDisc [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hW : B.IsSlabChart lam α C W τ q) (hB : B.IsLiouville lam) {D : ℂ → M}
    (hD : IsOvertwisted.IsDisc α D) {N : Set M} (hN : IsOpen N) (hNW : N ⊆ W)
    (hDN : ∀ z, ‖z‖ = 1 → D z ∈ N) :
    ∃ D' : ℂ → M, IsOvertwisted.IsDisc α D' ∧ (∀ z, ‖z‖ = 1 → D' z ∈ N) ∧
      {u ∈ Icc 0 (2 * Real.pi) | deriv (fun u : ℝ => τ (D' (exp (u * I)))) u = 0}.Finite ∧
      ∀ u, deriv (fun u : ℝ => τ (D' (exp (u * I)))) u = 0 →
        q (D' (exp (u * I))) ∉ B.skeleton ∪ B.cocores := by
  obtain ⟨Φ, hΦ, -, h⟩ := hB.exists_isContactIsotopy hW hα hN hNW (κ := Unit)
    (fun _ => isLegendrianCurve_of_isDisc hD) (isCompact_Icc (a := 0) (b := 2 * Real.pi))
    (fun _ u _ => hDN _ (norm_exp_ofReal_mul_I u)) isClosed_empty (by simp)
  obtain ⟨h1, -, h2, h3⟩ := h ()
  have hper : Periodic (fun u : ℝ => exp (u * I)) (2 * Real.pi) := fun u => by
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  refine ⟨Φ 1 ∘ D, isDisc_comp (Φ 1) (fun x => ?_) hD, fun z hz => ?_, h2, fun u hu => ?_⟩
  · obtain ⟨r, hr, h⟩ := hΦ.exists_pos 1 x
    exact ⟨r, hr.ne', h⟩
  · obtain ⟨w, hw, h⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos (arg z)
    rw [← norm_mul_exp_arg_mul_I z, hz, ofReal_one, one_mul, h]
    exact h1 w (Ico_subset_Icc_self hw)
  · have hper' : Periodic (fun u => (deriv (fun u : ℝ => τ (Φ 1 (D (exp (u * I))))) u,
        exp (u * I))) (2 * Real.pi) := fun u => by
      refine Prod.ext ?_ (hper u)
      refine (deriv_comp_add_const _ _ _).symm.trans (congrArg (deriv · u) (funext fun u => ?_))
      exact congrArg (fun z => τ (Φ 1 (D z))) (hper u)
    obtain ⟨w, hw, h⟩ := hper'.exists_mem_Ico₀ Real.two_pi_pos u
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h
    rw [show exp (u * I) = exp (w * I) from h5]
    exact h3 w (Ico_subset_Icc_self hw) (h4.symm.trans hu)

end ContactClass
