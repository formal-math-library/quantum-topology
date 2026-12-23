/-
The monodromy of frames with bounded covariant derivatives around a surface.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.LocalFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.NearlyParallel

/-!
# Monodromy around surfaces of codimension two

Let the adjoint bundle of a connection over `ℝ × S³` have frames off a surface which are unique up
to constants and whose covariant derivatives are bounded.  Around small circles such frames are
nearly parallel.  So they exist near the surface if the holonomy around small circles tends to `-1`,
also on branched covers, on which circles go several times around the surface.

## Main result

* `FurtherProofs.InstantonKnot.IsDiscChart.exists_frame_of_bounded`
-/

open scoped Quaternion ContDiff Topology Real
open Set Filter SingularInstanton
open FurtherProofs.PropertyP (IsImaginaryPath)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An automorphism moves quaternions little if it is nearly conjugate to the conjugation by a unit
quaternion near `-1`. -/
private theorem norm_apply_sub_le {g h : automorphisms} {u q : ℍ[ℝ]} {δ : ℝ} (hu : ‖u‖ = 1)
    (hg : ‖g.1 (h.1 q) - u * g.1 q * star u‖ ≤ δ) : ‖h.1 q - q‖ ≤ δ + 2 * ‖u + 1‖ * ‖q‖ := by
  have h1 : u * g.1 q * star u - g.1 q = (u + 1) * g.1 q * star u - g.1 q * star (u + 1) := by
    rw [star_add, star_one]
    noncomm_ring
  have h2 : ‖u * g.1 q * star u - g.1 q‖ ≤ 2 * ‖u + 1‖ * ‖q‖ := by
    rw [h1]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, hu, g.1.norm_map]
    ring
  rw [← g.1.norm_map, map_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hg h2)

private theorem norm_mul_exp {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ‖(σ * Complex.exp (τ * Complex.I) : ℂ)‖ = σ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hσ.le]

variable {X : Type*} [NormedAddCommGroup X] {N : Type*} [TopologicalSpace N] {A : PairPath}
  {p : N → ℝ × ℍ[ℝ]} {D : Set N} {y : N} {e : OpenPartialHomeomorph N (X × ℂ)}
  {f : X → ℂ → ℝ × ℍ[ℝ]} {m : ℕ} {l : Filter ℍ[ℝ]}

/-- **The monodromy** of frames with bounded covariant derivatives around a surface. -/
private theorem IsDiscChart.norm_apply_sub_le (he : IsDiscChart A p D m l e f y)
    (hi : ∀ z ∈ D, ∀ v, (cylinderForm A (p z) v).re = 0)
    (hc : ContinuousOn (cylinderForm A) (p '' D)) {t : X} {σ C : ℝ}
    (ht : IsDiscCircle D m e f t σ) {γ : ℝ → N}
    (hγ : γ = fun s : ℝ => e.symm (t, σ * Complex.exp (s * Complex.I))) {R : ℝ → automorphisms}
    {h : automorphisms} (hRh : R (2 * π) = R 0 * h) (hR : ∀ s q, ∃ R',
      HasDerivAt (fun s => (R s).1 q) R' s ∧
        ‖R' + ⁅cylinderForm A (p (γ s)) (deriv (fun s => p (γ s)) s), (R s).1 q⁆‖ ≤ C * ‖q‖)
    (q : ℍ[ℝ]) {u : ℍ[ℝ]}
    (hu : holonomyCylinder A (fun τ => f t ((σ ^ m : ℝ) * Complex.exp (τ * Complex.I))) = u) :
    ‖u‖ = 1 ∧ ‖h.1 q - q‖ ≤ C * (2 * π) * ‖q‖ + 2 * ‖u ^ m + 1‖ * ‖q‖ := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne_zero
  set c : ℝ → ℝ × ℍ[ℝ] := fun τ => f t ((σ ^ m : ℝ) * Complex.exp (τ * Complex.I))
  have hσm : 0 < σ ^ m := pow_pos ht.pos m
  have hγD (s : ℝ) : γ s ∈ D := hγ ▸ (ht.mem (norm_mul_exp ht.pos s)).2
  have hpγ (s : ℝ) : p (γ s) = c (m * s) := by
    rw [hγ]
    refine (he.apply_symm (ht.mem (norm_mul_exp ht.pos s)).1).trans (congrArg (f t) ?_)
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hcγ (τ : ℝ) : p (γ (τ / m)) = c τ := by rw [hpγ, mul_div_cancel₀ τ hm]
  -- the circle in the cylinder
  have hcd : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun τ =>
    (ht.contDiffAt (norm_mul_exp hσm τ)).1.comp τ
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)).contDiffAt
  have him : IsImaginaryPath fun τ => cylinderForm A (c τ) (deriv c τ) :=
    ⟨(hc.comp_continuous hcd.continuous fun τ => ⟨_, hγD _, hcγ τ⟩).clm_apply
      (hcd.continuous_deriv (by simp)), fun τ => hcγ τ ▸ hi _ (hγD _) _⟩
  have hdγ (τ : ℝ) : deriv (fun s => p (γ s)) (τ / m) = (m : ℝ) • deriv c τ := by
    have h1 := (hcd.differentiable (by simp) (m * (τ / m))).hasDerivAt.scomp (τ / m)
      ((hasDerivAt_id (τ / m)).const_mul (m : ℝ))
    rw [mul_div_cancel₀ τ hm, mul_one] at h1
    exact (funext hpγ) ▸ h1.deriv
  have h1 := norm_apply_mul_two_pi_sub_le (A := A) (R := fun τ => R (τ / m)) (ε := C / m) hcd
    (fun τ => (ht.contDiffAt (norm_mul_exp hσm τ)).2) (fun τ => by
      simp only [c]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]) him (fun τ q => by
      obtain ⟨R', hR', hb⟩ := hR (τ / m) q
      refine ⟨(m : ℝ)⁻¹ • R', ?_, ?_⟩
      · have h2 := hR'.scomp τ ((hasDerivAt_id τ).div_const (m : ℝ))
        rwa [one_div] at h2
      · have h2 : (m : ℝ)⁻¹ • R' + ⁅cylinderForm A (c τ) (deriv c τ), (R (τ / m)).1 q⁆ =
            (m : ℝ)⁻¹ • (R' + ⁅cylinderForm A (p (γ (τ / m))) (deriv (fun s => p (γ s)) (τ / m)),
              (R (τ / m)).1 q⁆) := by
          rw [hdγ, hcγ, map_smul, smul_add, Ring.lie_def, Ring.lie_def, smul_mul_assoc,
            mul_smul_comm, ← smul_sub, inv_smul_smul₀ hm]
        rw [h2, norm_smul, norm_inv, Real.norm_natCast, div_mul_eq_mul_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg m)) m q
  rw [hu] at h1
  refine ⟨h1.1, FurtherProofs.InstantonKnot.norm_apply_sub_le (g := R 0) ?_ ?_⟩
  · rw [norm_pow, h1.1, one_pow]
  · have h2 := h1.2
    rw [mul_div_cancel_left₀ _ hm, hRh, zero_div] at h2
    refine h2.trans_eq ?_
    field_simp

variable [NormedSpace ℝ X]

/-- **Frames near a surface.**  Off a surface let there be frames which are unique up to constants
and have bounded covariant derivatives.  If the holonomy around small circles tends to `-1`, they
exist near the surface. -/
theorem IsDiscChart.exists_frame_of_bounded (he : IsDiscChart A p D m l e f y)
    (hDd : Dense D) (hl : Tendsto (· ^ m) (l ⊓ 𝓟 {v | ‖v‖ = 1}) (𝓝 (-1)))
    (hi : ∀ z ∈ D, ∀ v, (cylinderForm A (p z) v).re = 0)
    (hc : ContinuousOn (cylinderForm A) (p '' D))
    (hp : ∀ z ∈ e.source, DifferentiableAt ℝ (p ∘ e.symm) (e z))
    {P : (N → automorphisms) → N → Prop} {C : ℝ}
    (h1 : ∀ r x, P r x → ∀ᶠ z in 𝓝 x, P r z)
    (h2 : ∀ r s x, P r x → (∀ᶠ z in 𝓝[D] x, s z = r z) → P s x)
    (h3 : ∀ r x g, P r x → P (fun z => r z * g) x)
    (hu : ∀ z ∈ e.source, (e z).2 ≠ 0 → ∀ r s, P r z → P s z →
      ∃ g, ∀ᶠ w in 𝓝[D] z, s w = r w * g)
    (hex : ∀ z ∈ e.source, (e z).2 ≠ 0 → ∃ r, P r z)
    (hP : ∀ r, ∀ z ∈ e.source, z ∈ D → P r z → ∀ q, ∃ a : X × ℂ →L[ℝ] ℍ[ℝ],
      HasFDerivAt (fun w => (r (e.symm w)).1 q) a (e z) ∧ ∀ v, ‖a v +
        ⁅cylinderForm A (p z) (fderiv ℝ (p ∘ e.symm) (e z) v), (r z).1 q⁆‖ ≤ C * ‖v‖ * ‖q‖) :
    ∃ r, ∀ᶠ z in 𝓝 y, (e z).2 ≠ 0 → P r z := by
  refine exists_frame_of_monodromy h1 h2 h3 he.mem_source he.apply_snd (fun z _ => hDd z) hu hex
    fun h ⟨ε, hε, hg⟩ => ?_
  refine Subtype.ext (LinearIsometryEquiv.ext fun q => sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
  have h4 : Tendsto (fun κ : ℝ => |C| * κ * (2 * π) * ‖q‖ + 2 * κ * ‖q‖) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h4 (eventually_nhdsWithin_of_forall fun κ (hκ : 0 < κ) => ?_)
  have hK : {v : ℍ[ℝ] | ‖v‖ = 1 → ‖v ^ m + 1‖ < κ} ∈ l := by
    filter_upwards [mem_inf_principal.1 (hl (Metric.ball_mem_nhds (-1) hκ))] with v hv h
    simpa [dist_eq_norm] using hv h
  obtain ⟨t, σ, ht, hσ, hcirc, hv⟩ := he.exists_isDiscCircle (lt_min hε hκ) hK
  rw [lt_min_iff] at ht hσ
  have hn (s : ℝ) := hcirc.mem (norm_mul_exp hcirc.pos s)
  obtain ⟨R, hR0, hR⟩ := hg t σ ht.1 hcirc.pos hσ.1 fun τ => (hn τ).2
  obtain ⟨h5, h6⟩ := he.norm_apply_sub_le (C := |C| * κ) hi hc hcirc rfl hR0 (fun s q => by
    obtain ⟨r, hr, hRr⟩ := hR s
    obtain ⟨a, ha, hav⟩ := hP r _ (e.map_target (hn s).1) (hn s).2 hr q
    have hps := hp _ (e.map_target (hn s).1)
    rw [e.right_inv (hn s).1] at ha hav hps
    have hd : HasDerivAt (fun s : ℝ => ((t, σ * Complex.exp (s * Complex.I)) : X × ℂ))
        (0, σ * (Complex.exp (s * Complex.I) * Complex.I)) s := by
      refine (hasDerivAt_const s t).prodMk ?_
      have h7 := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp
      simpa using h7.const_mul (σ : ℂ)
    refine ⟨_, (ha.comp_hasDerivAt s hd).congr_of_eventuallyEq (hRr.mono fun s hs => ?_), ?_⟩
    · simp only [Function.comp_apply, hs]
    · have h7 := (hps.hasFDerivAt.comp_hasDerivAt s hd).deriv
      have h8 := hav (0, σ * (Complex.exp (s * Complex.I) * Complex.I))
      rw [← h7, ← hRr.self_of_nhds] at h8
      refine h8.trans ?_
      have h9 : ‖((0, σ * (Complex.exp (s * Complex.I) * Complex.I)) : X × ℂ)‖ = σ := by
        rw [Prod.norm_mk, norm_zero, ← mul_assoc, norm_mul, Complex.norm_I, mul_one,
          norm_mul_exp hcirc.pos, max_eq_right hcirc.pos.le]
      rw [h9]
      gcongr
      · exact hcirc.pos.le
      · exact le_abs_self C
      · exact hσ.2.le) q rfl
  refine h6.trans (add_le_add le_rfl ?_)
  gcongr
  exact (hv h5).le

end FurtherProofs.InstantonKnot
