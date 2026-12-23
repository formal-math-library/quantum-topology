import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Images
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.DrivenFlow
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.AmbientHamiltonian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Constant
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransversePosition

/-!
# Hamiltonian isotopies to transverse position

On a regular fibre the linear functions, cut off outside a neighbourhood of a compact set, have
Hamiltonian flows, which depend smoothly on the function and whose velocities fill the tangent
spaces at the points of the compact set.  So a compact submanifold of half the dimension becomes
transverse to another one after an arbitrarily small Hamiltonian isotopy with compact support, and
then the two have finitely many common points.

## Main results

* `SeidelSmith.IsRegularFibre.exists_linearFlow`: the flows of the linear functions.
* `SeidelSmith.IsRegularFibre.exists_transverse_isotopy`.
-/

open EmbeddedKahler Function HigherBord Module Set Topology FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : E → W} {Y : Set E}

/-- **Flows of linear functions.**  The linear functions on a regular fibre, multiplied by one
smooth function `χ` with compact support, have Hamiltonian flows `Θ · ℓ`, whose velocities fill the
tangent spaces of the fibre at the points of a given compact set. -/
theorem IsRegularFibre.exists_linearFlow (h : IsRegularFibre G Y) {K : Set E} (hK : IsCompact K)
    (hKY : K ⊆ Y) : ∃ (χ : E → ℝ) (Θ : ℝ → (E →L[ℝ] ℝ) → E → E),
      ContDiff ℝ ∞ (fun p : ℝ × (E →L[ℝ] ℝ) × E => Θ p.1 p.2.1 p.2.2) ∧
      (∀ s y, Θ s 0 y = y) ∧ (∀ ℓ y, Θ 0 ℓ y = y) ∧
      (∀ s t ℓ y, Θ (s + t) ℓ y = Θ s ℓ (Θ t ℓ y)) ∧
      (∀ ℓ, IsHamiltonianFlow Y (fun _ y => χ y * ℓ y) fun s => Θ s ℓ) ∧
      ∀ y ∈ K, ∀ v ∈ tangent Y y, ∃ ℓ,
        fderiv ℝ (fun p : (E →L[ℝ] ℝ) × E => Θ 1 p.1 p.2) (0, y) (ℓ, 0) = v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_cutoff h.isOpen_regular hK fun y hy =>
    h.surjective y (hKY hy)
  let X : (E →L[ℝ] ℝ) × E → E := fun p =>
    hamiltonianField G p.2 (χ p.2 • p.1 + p.1 p.2 • fderiv ℝ χ p.2)
  have hX0 : ∀ ℓ y, y ∉ tsupport χ → X (ℓ, y) = 0 := fun ℓ y hy => by
    have h1 := notMem_tsupport_iff_eventuallyEq.1 hy
    have h2 : fderiv ℝ χ y = 0 := by
      rw [h1.fderiv_eq]
      exact fderiv_const_apply 0
    have h3 : χ y = 0 := h1.self_of_nhds
    simp [X, h2, h3]
  have hX : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : Surjective (fderiv ℂ G p.2)
    · have h1 : ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] ℝ) × E => hamiltonianField G p.2) p :=
        (h.contDiffOn_hamiltonianField.contDiffAt (h.isOpen_regular.mem_nhds hp)).comp p
          contDiffAt_snd
      have h2 : ContDiff ℝ ∞ fun p : (E →L[ℝ] ℝ) × E =>
          χ p.2 • p.1 + p.1 p.2 • fderiv ℝ χ p.2 :=
        ((hχ.comp contDiff_snd).smul contDiff_fst).add ((contDiff_fst.clm_apply contDiff_snd).smul
          ((hχ.fderiv_right (m := ∞) (by simp)).comp contDiff_snd))
      exact h1.clm_apply h2.contDiffAt
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_snd).mem_nhds
        (fun hs => hp (hχs hs) : p.2 ∉ tsupport χ)] with q hq
      exact hX0 q.1 q.2 hq
  have hXs : ∀ (r : ℝ) ℓ y, X (r • ℓ, y) = r • X (ℓ, y) := fun r ℓ y => by
    simp only [X, ← map_smul]
    congr 1
    simp [smul_smul, mul_comm]
  -- the field is bounded by a multiple of the norm of the function
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E →L[ℝ] ℝ) 1).prod
    hχc.isCompact).exists_bound_of_continuousOn hX.continuous.continuousOn
  have hb : ∀ ℓ y, ‖X (ℓ, y)‖ ≤ (|C| * ‖ℓ‖) * (1 + ‖y‖) := fun ℓ y => by
    have h1 : ‖X (ℓ, y)‖ ≤ |C| * ‖ℓ‖ := by
      by_cases hy : y ∈ tsupport χ
      · have e : ℓ = ‖ℓ‖ • (‖ℓ‖⁻¹ • ℓ) := by
          rcases eq_or_ne ℓ 0 with rfl | h0
          · simp
          · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
        have h2 : ‖‖ℓ‖⁻¹ • ℓ‖ ≤ 1 := by
          rw [norm_smul, norm_inv, norm_norm]
          exact inv_mul_le_one
        have h3 := hC (‖ℓ‖⁻¹ • ℓ, y) ⟨mem_closedBall_zero_iff.2 h2, hy⟩
        rw [e, hXs, norm_smul, norm_norm, mul_comm, ← e]
        exact mul_le_mul_of_nonneg_right (h3.trans (le_abs_self C)) (norm_nonneg _)
      · rw [hX0 ℓ y hy, norm_zero]
        positivity
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg y]))
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘa⟩ := Transport.exists_drivenFlow (0 : E →L[ℝ] ℝ) hX
    (c := fun ℓ => |C| * ‖ℓ‖) (by fun_prop) hb
  simp only [smul_zero, add_zero] at hΘd hΘa
  have hΘ1 : ∀ s ℓ y, HasDerivAt (fun r => Θ r ℓ y) (X (ℓ, Θ s ℓ y)) s := fun s ℓ y => hΘd s ℓ y
  -- the flow preserves the fibre
  have hG : ∀ s ℓ y, G (Θ s ℓ y) = G y := fun s ℓ y => by
    have hd : ∀ r, HasDerivAt (fun r => G (Θ r ℓ y)) 0 r := fun r => by
      have h1 := ((h.contDiff.differentiable (by simp) (Θ r ℓ y)).hasFDerivAt).comp_hasDerivAt r
        (hΘ1 r ℓ y)
      rw [h.fderiv_real] at h1
      exact h1.congr_deriv fderiv_hamiltonianField
    have h1 := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) s 0
    rwa [hΘ0] at h1
  have hmaps : ∀ s ℓ, MapsTo (Θ s ℓ) Y Y := fun s ℓ y hy =>
    (h.mem_iff _).2 ((hG s ℓ y).trans ((h.mem_iff y).1 hy))
  have hinv : ∀ s ℓ y, Θ s ℓ (Θ (-s) ℓ y) = y := fun s ℓ y => by
    rw [← hΘa, add_neg_cancel, hΘ0]
  have hinv' : ∀ s ℓ y, Θ (-s) ℓ (Θ s ℓ y) = y := fun s ℓ y => by
    rw [← hΘa, neg_add_cancel, hΘ0]
  have hc : ∀ ℓ : E →L[ℝ] ℝ, HasCompactlySupportedPath Y fun _ y => χ y * ℓ y := fun ℓ =>
    hasCompactlySupportedPath_of_isCompact h.isClosed hχc fun _ y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  refine ⟨χ, Θ, hΘ, fun s y => ?_, hΘ0, hΘa, fun ℓ => ⟨.of_contDiff h.isSymplecticSubmanifold ?_
    (fun y _ => hΘ0 ℓ y) (fun s _ => ⟨hmaps s ℓ, (LeftInverse.injective (hinv' s ℓ)).injOn,
      fun y hy => ⟨_, hmaps (-s) ℓ hy, hinv s ℓ y⟩⟩) fun y hy s _ => ⟨X (ℓ, Θ s ℓ y), ?_,
        (hΘ1 s ℓ y).hasDerivWithinAt, fun w hw => ?_⟩, hc ℓ⟩, fun y hy v hv => ?_⟩
  · have hd : ∀ r, HasDerivAt (fun r => Θ r 0 y) 0 r := fun r => by
      have h1 := hΘ1 r 0 y
      have h2 := hXs 0 0 (Θ r 0 y)
      rw [zero_smul, zero_smul] at h2
      rwa [h2] at h1
    have h1 := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) s 0
    rwa [hΘ0] at h1
  · exact (hχ.comp contDiff_snd).mul (ℓ.contDiff.comp contDiff_snd)
  · exact (h.mem_tangent_iff (hmaps s ℓ hy)).2 fderiv_hamiltonianField
  · have h1 := im_inner_hamiltonianField (ℓ := χ (Θ s ℓ y) • ℓ + ℓ (Θ s ℓ y) • fderiv ℝ χ (Θ s ℓ y))
      ((h.mem_tangent_iff (hmaps s ℓ hy)).1 hw)
    refine h1.trans ?_
    have h2 := ((hχ.differentiable (by simp) (Θ s ℓ y)).hasFDerivAt.mul ℓ.hasFDerivAt).fderiv
    exact (congrArg (fun L : E →L[ℝ] ℝ => L w) h2).symm
  · have hyY := hKY hy
    have hvT := (h.mem_tangent_iff hyY).1 hv
    have h1 : ∀ᶠ z in 𝓝 y, χ z = 1 := Filter.Eventually.filter_mono (nhds_le_nhdsSet hy) hχ1
    have h2 : fderiv ℝ χ y = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq h1]
      exact fderiv_const_apply 1
    have h3 : χ y = 1 := h1.self_of_nhds
    have h4 : X (imInner E v, y) = v := by
      simp only [X, h2, h3, one_smul, smul_zero, add_zero]
      exact (eq_hamiltonianField hvT fun w _ => rfl).symm
    refine ⟨imInner E v, ?_⟩
    set ℓ := imInner E v
    -- the flow of a multiple of a function is that of the function at another time
    have h5 : ∀ r, Θ 1 (r • ℓ) y = Θ r ℓ y := fun r => by
      have h6 := eqOn_of_isSolution isOpen_univ (X := fun p : ℝ × E => X (r • ℓ, p.2))
        (f := fun t => Θ t (r • ℓ) y) (g := fun t => Θ (t * r) ℓ y)
        (hX.comp (contDiff_const.prodMk contDiff_snd)).contDiffOn
        (fun t _ => ⟨mem_univ _, (hΘ1 t _ y).hasDerivWithinAt⟩) (fun t _ => ⟨mem_univ _, by
          have h7 := (hΘ1 (t * r) ℓ y).scomp t ((hasDerivAt_id t).mul_const r)
          rw [one_mul, ← hXs] at h7
          exact h7.hasDerivWithinAt⟩) (by simp [hΘ0])
      simpa using h6 (right_mem_Icc.2 zero_le_one)
    have h8 : HasDerivAt (fun r => Θ r ℓ y) v 0 := by
      have h9 := hΘ1 0 ℓ y
      rwa [hΘ0, h4] at h9
    have hF : ContDiff ℝ ∞ fun p : (E →L[ℝ] ℝ) × E => Θ 1 p.1 p.2 :=
      hΘ.comp (contDiff_const.prodMk contDiff_id)
    have h10 : HasDerivAt (fun r : ℝ => (r • ℓ, y)) (ℓ, (0 : E)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ℓ).prodMk (hasDerivAt_const (0 : ℝ) y)
    have h11 := (hF.differentiable (by simp) ((0 : ℝ) • ℓ, y)).hasFDerivAt.comp_hasDerivAt 0 h10
    rw [zero_smul] at h11
    exact h11.unique (h8.congr_of_eventuallyEq (Filter.Eventually.of_forall h5))

omit [FiniteDimensional ℂ W] in
/-- The complex dimension of the tangent spaces of a regular fibre. -/
theorem IsRegularFibre.finrank_ker (h : IsRegularFibre G Y) {d : ℕ}
    (hd : finrank ℂ E = d + finrank ℂ W) {y : E} (hy : y ∈ Y) :
    finrank ℂ (fderiv ℂ G y).ker = d := by
  have h2 := (fderiv ℂ G y : E →ₗ[ℂ] W).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (h.surjective y hy), finrank_top, hd] at h2
  exact Nat.add_left_cancel (h2.trans (Nat.add_comm _ _))

/-- The dimension of the tangent spaces of a regular fibre. -/
theorem IsRegularFibre.finrank_tangent (h : IsRegularFibre G Y) {d : ℕ}
    (hd : finrank ℂ E = d + finrank ℂ W) {y : E} (hy : y ∈ Y) :
    finrank ℝ (tangent Y y) = 2 * d := by
  have h1 : tangent Y y = ((fderiv ℂ G y).ker.restrictScalars ℝ : Submodule ℝ E) :=
    Submodule.ext fun v => h.mem_tangent_iff hy
  rw [h1, ← h.finrank_ker hd hy]
  exact finrank_real_of_complex (fderiv ℂ G y).ker

/-- Two compact submanifolds have finitely many common points, if they have no common tangent
vectors at them. -/
theorem finite_inter_of_transverse {d : ℕ} {L L' : Set E} (hL : IsSubmanifold d L)
    (hL' : IsSubmanifold d L') (hc : IsCompact L) (hc' : IsCompact L')
    (ht : ∀ y ∈ L ∩ L', tangent L y ⊓ tangent L' y = ⊥) : (L ∩ L').Finite := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  refine (hc.inter hc').finite (isDiscrete_iff_nhdsNE.2 fun y hy => ?_)
  obtain ⟨c, F, -, hF, hFs, U, hU, hyU, hLU⟩ := hL y hy.1
  obtain ⟨c', F', -, hF', hFs', U', hU', hyU', hLU'⟩ := hL' y hy.2
  have hd := (hF.differentiable (by simp) y).hasFDerivAt.prodMk
    (hF'.differentiable (by simp) y).hasFDerivAt
  have hk : LinearMap.ker (((fderiv ℝ F y).prod (fderiv ℝ F' y) :
      E →L[ℝ] (Fin c → ℝ) × (Fin c' → ℝ)) : E →ₗ[ℝ] (Fin c → ℝ) × (Fin c' → ℝ)) = ⊥ := by
    rw [eq_bot_iff, ← ht y hy, tangent_eq_ker hy.1 ⟨hF, hFs, U, hU, hyU, hLU⟩,
      tangent_eq_ker hy.2 ⟨hF', hFs', U', hU', hyU', hLU'⟩]
    exact fun v hv => ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith _ hk
  have hne := hd.eventually_ne ⟨C, hC⟩ (c := 0)
  rw [← disjoint_iff, Filter.disjoint_principal_right]
  filter_upwards [hne, nhdsWithin_le_nhds (hU.mem_nhds hyU), nhdsWithin_le_nhds (hU'.mem_nhds hyU')]
    with z hz hzU hzU' hzL
  exact hz (Prod.ext (hLU.subset ⟨hzL.1, hzU⟩).1 (hLU'.subset ⟨hzL.2, hzU'⟩).1)

/-- **Hamiltonian isotopies to transverse position.**  In a regular fibre a compact submanifold of
half the dimension is carried into transverse position to another one by the flow of a function
with compact support. -/
theorem IsRegularFibre.exists_transverse_isotopy (h : IsRegularFibre G Y) {d : ℕ}
    (hd : finrank ℂ E = d + finrank ℂ W) {L₀ L₁ : Set E} (h₀ : IsSubmanifold d L₀)
    (h₁ : IsSubmanifold d L₁) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) (hY₀ : L₀ ⊆ Y) :
    ∃ (H : E → ℝ) (Φ : ℝ → E → E), IsHamiltonianFlow Y (fun _ => H) Φ ∧
      ContDiff ℝ ∞ (uncurry Φ) ∧ (∀ y, Φ 0 y = y) ∧ (∀ s t y, Φ (s + t) y = Φ s (Φ t y)) ∧
      (∀ y ∈ L₀ ∩ Φ 1 '' L₁, tangent L₀ y ⊓ tangent (Φ 1 '' L₁) y = ⊥) ∧
      (L₀ ∩ Φ 1 '' L₁).Finite := by
  obtain ⟨χ, Θ, hΘ, hΘ0, hΘ1, hΘa, hH, hv⟩ := h.exists_linearFlow (hc₀.inter hc₁)
    (inter_subset_left.trans hY₀)
  obtain ⟨ℓ, -, hℓ⟩ := exists_transverse_parameter (P := E →L[ℝ] ℝ)
    (Φ := fun p => Θ 1 p.1 p.2) (hΘ.comp (contDiff_const.prodMk contDiff_id)) (hΘ0 1) h₀ h₁ hc₀ hc₁
    (fun x hx => ⟨tangent Y x, h.finrank_tangent hd (hY₀ hx.1),
      Submodule.span_mono (tangentConeAt_mono hY₀), hv x hx⟩) one_pos
  have hs : ContDiff ℝ ∞ (uncurry fun s => Θ s ℓ) :=
    hΘ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hs1 : ∀ r, ContDiff ℝ ∞ (Θ r ℓ) := fun r => hs.comp (contDiff_const.prodMk contDiff_id)
  have hi : LeftInverse (Θ (-1) ℓ) (Θ 1 ℓ) := fun y => by rw [← hΘa, neg_add_cancel, hΘ1]
  obtain ⟨hL, hLt⟩ := isSubmanifold_image hc₁ h₁ (hs1 1) hi.injective.injOn fun y _ v _ hv0 => by
    have h2 := (((hs1 (-1)).differentiable (by simp) _).hasFDerivAt.comp y
      ((hs1 1).differentiable (by simp) y).hasFDerivAt).unique
        ((hasFDerivAt_id y).congr_of_eventuallyEq (Filter.Eventually.of_forall hi))
    have h3 := congrArg (fun A : E →L[ℝ] E => A v) h2
    rw [ContinuousLinearMap.comp_apply, hv0, map_zero] at h3
    exact h3.symm
  have ht : ∀ y ∈ L₀ ∩ Θ 1 ℓ '' L₁, tangent L₀ y ⊓ tangent (Θ 1 ℓ '' L₁) y = ⊥ := by
    rintro _ ⟨hy, x, hx, rfl⟩
    rw [eq_bot_iff, hLt x hx]
    rintro _ ⟨hw, v, hv, rfl⟩
    have e : ∀ v, fderiv ℝ (fun p : (E →L[ℝ] ℝ) × E => Θ 1 p.1 p.2) (ℓ, x) (0, v) =
        fderiv ℝ (Θ 1 ℓ) x v := fun v => by
      have h3 : ContDiff ℝ ∞ fun p : (E →L[ℝ] ℝ) × E => Θ 1 p.1 p.2 :=
        hΘ.comp (contDiff_const.prodMk contDiff_id)
      have h4 := (h3.differentiable (by simp) (ℓ, x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right ℓ x)
      exact (congrArg (fun A : E →L[ℝ] E => A v) h4.fderiv).symm
    have h2 : v = 0 := hℓ x hx hy v hv (by rw [e]; exact hw)
    simp [h2]
  exact ⟨fun y => χ y * ℓ y, fun s => Θ s ℓ, hH ℓ, hs, hΘ1 ℓ, fun s t => hΘa s t ℓ,
    ht, finite_inter_of_transverse h₀ hL hc₀ (hc₁.image (hs1 1).continuous) ht⟩

end SeidelSmith
