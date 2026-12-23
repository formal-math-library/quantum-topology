/-
Legendrian curves in a slab are moved off the zeros of the Liouville form.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.ContactIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.SkeletonCharts
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Legendrian curves avoid the centres

Over the zeros of the Liouville form the height of every Legendrian curve of a slab is critical.  A
Legendrian curve meets these lines in isolated points, and a contact isotopy moves it off them.

## Main results

* `ContactClass.BandedPlane.IsLiouville.exists_isContactIsotopy_centres`: the contact isotopy.
-/

open Set Function Filter Manifold3 FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Finitely many tangent vectors are seen by one smooth function. -/
theorem exists_forall_mvfderiv_ne_zero [T2Space M] [CompactSpace M] {ι : Type*} [Finite ι]
    {x : ι → M} {v : (i : ι) → TangentSpace (𝓡 3) (x i)} (hv : ∀ i, v i ≠ 0) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ i, mvfderiv (𝓡 3) f (x i) (v i) ≠ 0 := by
  obtain ⟨n, j, hj, -, hji⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i => (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 3) (𝓡 n) j (x i) (v i)))
    fun i h => hv i (hji (x i) (h.trans (map_zero _).symm))
  refine ⟨l.toContinuousLinearMap ∘ j, l.toContinuousLinearMap.contDiff.contMDiff.comp hj,
    fun i h => hl i ?_⟩
  have h1 := mfderiv_comp_apply (x i) (l.toContinuousLinearMap.mdifferentiableAt (x := j (x i)))
    (hj.mdifferentiable (by simp) (x i)) (v i)
  rw [ContinuousLinearMap.mfderiv_eq] at h1
  exact h1.symm.trans h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a function along a curve. -/
theorem hasDerivAt_comp_curve {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {t : ℝ}
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, F) ∞ f (γ t)) :
    HasDerivAt (f ∘ γ) (mvfderiv (𝓡 3) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ))) t := by
  have h1 := hγ.mdifferentiable (by simp) t
  have h2 := hf.mdifferentiableAt (by simp)
  refine (h2.comp t h1).differentiableAt.hasDerivAt.congr_deriv ?_
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact mfderiv_comp_apply t h2 h1 (1 : ℝ)

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {τ : M → ℝ} {x₀ : M}
  {o : Manifold.Orientation (𝓡 3) M}

/-- A Legendrian curve meets a set in isolated points if the set is a single point in the plane
coordinates. -/
theorem IsLegendrianCurve.finite_of_isSlabReading (hα : IsContactForm o α) {γ : ℝ → M}
    (hγ : IsLegendrianCurve α γ) {K : Set ℝ} (hK : IsCompact K) {S : Set M}
    (hS : ∀ t ∈ K, ∃ (κ : ℝ) (ψ : M → ℂ) (a b : ℂ → ℝ) (z : ℂ),
      IsSlabReading α C κ τ ψ a b (γ t) ∧ ∀ᶠ x in 𝓝 (γ t), x ∈ S → ψ x = z) :
    {t ∈ K | γ t ∈ S}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (sep_subset _ _)
  refine accPt_iff_frequently_nhdsNE.1 hacc ?_
  obtain ⟨κ, ψ, a, b, z, h, hz⟩ := hS t ht
  filter_upwards [(hasDerivAt_comp_curve hγ.contMDiff h.contMDiffAt_snd.self_of_nhds).eventually_ne
    (c := z) (h.mvfderiv_ne_zero hα (hγ.apply_eq_zero t) (hγ.mfderiv_ne_zero t)),
    eventually_nhdsWithin_of_eventually_nhds
      (hγ.contMDiff.continuous.continuousAt.eventually hz)] with u hu hu' h using hu (hu' h.2)

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {W : Set M} {q : M → Y}

namespace BandedPlane.IsLiouville

/-- In suitable coordinates the zeros of the Liouville form are the zeros of the second
coordinate. -/
theorem exists_isSlabReading_centres (hB : B.IsLiouville lam) (hW : B.IsSlabChart lam α C W τ q)
    (hx : x₀ ∈ W) : ∃ (κ : ℝ) (ψ : M → ℂ) (a b : ℂ → ℝ), IsSlabReading α C κ τ ψ a b x₀ ∧
      a 0 = 0 ∧ b 0 = 0 ∧ ∀ᶠ x in 𝓝 x₀, (q x ∈ B.centres ↔ ψ x = 0) := by
  rcases hB.exists_isSlabReading hW hx with ⟨ψ, hz, hψ, h⟩ | ⟨i, ψ, hz, -, hψ, h⟩
  · refine ⟨2, ψ, _, _, h, neg_zero, rfl, ?_⟩
    filter_upwards [hψ, h.contMDiffAt_snd.self_of_nhds.continuousAt.eventually
      ((isOpen_lt Complex.continuous_normSq continuous_const).mem_nhds
        (show Complex.normSq (ψ x₀) < 5 by linarith))] with x hx hx5
    rw [← hx, B.disc_mem_centres hx5]
  · have h0 : saddleProfile 0 = 0 := by linarith [neg_zero (G := ℝ) ▸ saddleProfile_neg 0]
    refine ⟨1, ψ, _, _, h, by simp [h0], mul_zero _, ?_⟩
    filter_upwards [hψ, h.contMDiffAt_snd.self_of_nhds.continuousAt.eventually
      ((isOpen_band d).mem_nhds hz)] with x hx hxb
    rw [← hx, B.strip_mem_centres hxb]

/-- Over the zeros of the Liouville form the height of a Legendrian curve is critical. -/
theorem deriv_eq_zero_of_mem_centres (hB : B.IsLiouville lam) (hW : B.IsSlabChart lam α C W τ q)
    {γ : ℝ → M} (hγ : IsLegendrianCurve α γ) {t : ℝ} (ht : γ t ∈ W) (hq : q (γ t) ∈ B.centres) :
    deriv (fun u => τ (γ u)) t = 0 := by
  obtain ⟨κ, ψ, a, b, h, ha, hb, hc⟩ := hB.exists_isSlabReading_centres hW ht
  have h1 := h.apply_eq.self_of_nhds (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ))
  rw [hγ.apply_eq_zero, hc.self_of_nhds.1 hq, ha, hb, zero_mul, zero_mul, add_zero, add_zero] at h1
  exact (hasDerivAt_comp_curve hγ.contMDiff h.contMDiffAt_fst.self_of_nhds).deriv.trans
    ((mul_eq_zero.1 h1.symm).resolve_left hW.pos.ne')

/-- A Legendrian curve meets the zeros of the Liouville form in isolated points. -/
theorem finite_centres (hB : B.IsLiouville lam) (hW : B.IsSlabChart lam α C W τ q)
    (hα : IsContactForm o α) {γ : ℝ → M} (hγ : IsLegendrianCurve α γ) {K : Set ℝ}
    (hK : IsCompact K) (hγW : ∀ t ∈ K, γ t ∈ W) : {t ∈ K | q (γ t) ∈ B.centres}.Finite :=
  hγ.finite_of_isSlabReading hα hK (S := q ⁻¹' B.centres) fun t ht =>
    have ⟨κ, ψ, a, b, h, _, _, hc⟩ := hB.exists_isSlabReading_centres hW (hγW t ht)
    ⟨κ, ψ, a, b, 0, h, hc.mono fun _ hx => hx.1⟩

/-- The contact flow of a function that is not critical along a Legendrian curve moves the curve off
the zeros of the Liouville form. -/
theorem isThinAt_centres [T2Space M] [CompactSpace M] (hB : B.IsLiouville lam)
    (hW : B.IsSlabChart lam α C W τ q) (hα : IsContactForm o α) {f m : M → ℝ}
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsContactField α f m v) {σ : ℝ × ℝ → M}
    (hσ : IsLegendrianFamily α v σ) {t : ℝ} (hx : σ (0, t) ∈ W)
    (hft : q (σ (0, t)) ∈ B.centres → deriv (fun u => f (σ (0, u))) t ≠ 0) :
    IsThinAt {p | q (σ p) ∈ B.centres} (0, t) := by
  obtain ⟨κ', ψ, a, b, h, -, -, hc⟩ := hB.exists_isSlabReading_centres hW hx
  have hf := hv.contMDiff hα.1
  refine isThinAt_of_eventually_notMem ?_
  suffices h1 : ∀ᶠ p in 𝓝[≠] (0, t), ψ (σ p) ≠ 0 by
    filter_upwards [h1, eventually_nhdsWithin_of_eventually_nhds
      (hσ.contMDiff.continuous.continuousAt.eventually hc)] with p h1 h2 h3 using h1 (h2.1 h3)
  have hz := (hσ.contDiffAt_snd h).differentiableAt (by simp)
  by_cases h0 : ψ (σ (0, t)) = 0
  swap
  · exact eventually_nhdsWithin_of_eventually_nhds (hz.continuousAt.eventually_ne h0)
  have hf0 : fderiv ℝ (f ∘ σ) (0, t) (0, 1) ≠ 0 := fun h1 => hft (hc.self_of_nhds.2 h0)
    ((((hf.comp hσ.contMDiff).contDiff.differentiable (by simp) (0, t)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_right (0 : ℝ) t)).hasDerivAt.deriv.trans h1)
  set L := fderiv ℝ (ψ ∘ σ) (0, t)
  have hL : (L (1, 0)).re * (L (0, 1)).im - (L (1, 0)).im * (L (0, 1)).re ≠ 0 := fun h1 => by
    have h2 := hv.extDeriv_add (σ (0, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ (0, t) ((0, 1) : ℝ × ℝ))
    rw [hσ.apply_eq_zero (0, t), mul_zero, ← hσ.mfderiv_fst t, h.extDeriv_eq.self_of_nhds,
      ← fderiv_comp_surface_apply h.contMDiffAt_snd.self_of_nhds hσ.contMDiff,
      ← fderiv_comp_surface_apply h.contMDiffAt_snd.self_of_nhds hσ.contMDiff, h1, mul_zero,
      zero_add] at h2
    exact hf0 ((fderiv_comp_surface_apply (hf _) hσ.contMDiff _).trans h2)
  obtain ⟨D, -, hD⟩ := (LinearMap.injective_iff_antilipschitz L.toLinearMap).1
    ((injective_iff_map_eq_zero L).2 fun w hw => by
      rw [show w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_add,
        map_smul, map_smul] at hw
      have h1 := congrArg Complex.re hw
      have h2 := congrArg Complex.im hw
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Complex.zero_re, Complex.zero_im] at h1 h2
      refine Prod.ext (mul_right_cancel₀ hL ?_) (mul_right_cancel₀ hL ?_)
      · rw [Prod.fst_zero]
        linear_combination (L (0, 1)).im * h1 - (L (0, 1)).re * h2
      · rw [Prod.snd_zero]
        linear_combination (L (1, 0)).re * h2 - (L (1, 0)).im * h1)
  exact hz.hasFDerivAt.eventually_ne ⟨D, hD⟩

/-- **Legendrian curves are moved off the centres** by a contact isotopy.  It can rest on a closed
set if the height is not critical where the curves meet this set. -/
theorem exists_isContactIsotopy_centres [T2Space M] [CompactSpace M] (hB : B.IsLiouville lam)
    (hW : B.IsSlabChart lam α C W τ q) (hα : IsContactForm o α) {N : Set M} (hN : IsOpen N)
    (hNW : N ⊆ W) {κ : Type*} [Finite κ] {γ : κ → ℝ → M} (hγ : ∀ k, IsLegendrianCurve α (γ k))
    {K : Set ℝ} (hK : IsCompact K) (hγN : ∀ k, ∀ t ∈ K, γ k t ∈ N) {Q : Set M} (hQ : IsClosed Q)
    (hγQ : ∀ k, ∀ t ∈ K, γ k t ∈ Q → deriv (fun u => τ (γ k u)) t ≠ 0) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ x ∈ Q, ∀ t, Φ t x = x) ∧
      ∀ k, ∀ t ∈ K, Φ 1 (γ k t) ∈ N ∧
        (Φ 1 (γ k t) ∈ Q → deriv (fun u => τ (Φ 1 (γ k u))) t ≠ 0) ∧
        q (Φ 1 (γ k t)) ∉ B.centres := by
  have hfin := fun k => (hB.finite_centres hW hα (hγ k) hK fun t ht => hNW (hγN k t ht)).to_subtype
  obtain ⟨g, hg, hgγ⟩ := exists_forall_mvfderiv_ne_zero
    (x := fun p : (Σ k, {t ∈ K | q (γ k t) ∈ B.centres}) => γ p.1 p.2)
    (v := fun p => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ p.1) p.2 (1 : ℝ)) fun p => (hγ p.1).mfderiv_ne_zero p.2
  obtain ⟨Φ, hΦ, hΦQ, h⟩ := exists_isContactIsotopy_critical hα hW.isOpen hW.contMDiffOn_fst
    hg.contMDiffOn hγ hK hN hNW hγN hQ hγQ (bad := fun c t => q (c t) ∈ B.centres)
    fun f m v hv k σ hσ hσ0 t ht hfg _ => by
      refine (hB.isThinAt_centres hW hα hv hσ (hσ0 t ▸ hNW (hγN k t ht)) fun hq => ?_).mono
        (Eventually.of_forall fun p hp => hp.2)
      rw [hσ0] at hfg hq
      simp only [hσ0]
      have h1 : (fun u => f (γ k u)) =ᶠ[𝓝 t] g ∘ γ k :=
        (hγ k).contMDiff.continuous.continuousAt.eventually hfg
      rw [h1.deriv_eq, (hasDerivAt_comp_curve (hγ k).contMDiff (hg _)).deriv]
      exact hgγ ⟨k, t, ht, hq⟩
  exact ⟨Φ, hΦ, hΦQ, fun k t ht => ⟨(h k t ht).1, (h k t ht).2.1, fun hq => (h k t ht).2.2
    (hB.deriv_eq_zero_of_mem_centres hW ((hγ k).comp (hΦ.exists_pos 1)) (hNW (h k t ht).1) hq) hq⟩⟩

end BandedPlane.IsLiouville

end ContactClass
