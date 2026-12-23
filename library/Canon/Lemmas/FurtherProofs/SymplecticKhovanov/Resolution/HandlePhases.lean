/-
Squared phases of handles over the poles of their spheres.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcGradings
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandlePoles

/-!
# Squared phases of handles

Three points `-η`, `0`, `η` are close together.  At the poles of its spheres the squared phases of a
handle over a resolution are nearly those of the resolution, up to a constant and the direction of a
curve in the last plane.

## Main results

* `SymplecticKhovanov.eventually_volume_pole`: the volume form at the poles.
* `SymplecticKhovanov.eventually_phase_handleSet`: the squared phases.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Matrix Module Polynomial Set
open FurtherProofs.SeidelSmith SeidelSmith
open scoped ContDiff Matrix.Norms.Frobenius Topology

noncomputable section

namespace SymplecticKhovanov

section Vectors

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {N : ℕ} {V : Set (PlaneSpace E₀ N)} {W : Set (PlaneSpace E (N + 1))}

/-- The tangent vectors along a lift to the product with one more plane. -/
theorem liftPlane_mem_tangent {s : E₀ → E} {p : PlaneSpace E₀ N} (hs : DifferentiableAt ℂ s p.fst)
    {z : ℂ} (h : ∀ q ∈ V, snocPoint (s q.fst, q.snd, z) ∈ W) {x : PlaneSpace E₀ N}
    (hx : x ∈ tangent V p) : liftPlane N (fderiv ℂ s p.fst).toLinearMap x ∈
      tangent W (snocPoint (s p.fst, p.snd, z)) := by
  have h1 := (snocPoint (E := E) (N := N)).hasFDerivAt.comp p
    (((hs.hasFDerivAt.restrictScalars ℝ).comp p
      (WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt).prodMk
        ((WithLp.sndL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt.prodMk
          (hasFDerivAt_const z p)))
  have h2 := fderiv_mem_tangent h1.differentiableAt h hx
  rw [h1.fderiv] at h2
  exact h2

/-- The tangent vectors of curves in the last plane. -/
theorem single_mem_tangent {y : E} {ζ : EuclideanSpace ℂ (Fin N)} {g : ℝ → ℂ} {g' : ℂ} {s : ℝ}
    (hg : HasDerivAt g g' s) (h : ∀ t, snocPoint (y, ζ, g t) ∈ W) :
    planePoint 0 (Pi.single (Fin.last N) g') ∈ tangent W (snocPoint (y, ζ, g s)) := by
  have h1 : HasDerivAt (fun t => g (s + t)) g' 0 := by
    rw [← add_zero s] at hg
    exact hg.comp_const_add s 0
  have h2 := (snocPoint (E := E) (N := N)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) y).prodMk ((hasDerivAt_const (0 : ℝ) ζ).prodMk h1))
  have h3 := Submodule.subset_span (R := ℝ)
    (mem_tangentConeAt_of_hasDerivAt h2 (.of_forall fun t => h (s + t)))
  rw [Function.comp_apply, add_zero] at h3
  have h4 : snocPoint ((0 : E), (0 : EuclideanSpace ℂ (Fin N)), g') =
      planePoint 0 (Pi.single (Fin.last N) g') :=
    snocPoint_eq_planePoint_iff.2 ⟨rfl, fun k => by simp [(Fin.castSucc_lt_last k).ne], by simp⟩
  exact h4 ▸ h3

/-- **The squared phases along a lift** to the product with one more plane. -/
theorem exists_phase_lift_map [FiniteDimensional ℂ E] {d : ℕ} {η₀ : E₀ → E₀ [⋀^Fin d]→ₗ[ℂ] ℂ}
    {η : E → E [⋀^Fin (d + 2)]→ₗ[ℂ] ℂ} {Y : Set E₀} (hV : V ⊆ overPlanes Y N) {s : E₀ → E}
    {g : ℝ → ℂ} (hW : ∀ q ∈ V, ∀ t, snocPoint (s q.fst, q.snd, g t) ∈ W) {p : PlaneSpace E₀ N}
    (hp : p ∈ V) (hs : DifferentiableAt ℂ s p.fst) {T : Submodule ℂ E₀} [FiniteDimensional ℂ T]
    (hT : finrank ℂ T = d) (hTY : ∀ v ∈ tangent Y p.fst, v ∈ T) {m : Fin 2 → E} {t : ℝ}
    {q : PlaneSpace E (N + 1)} (hq : q = snocPoint (s p.fst, p.snd, g t))
    (hm : ∀ i, snocPoint (m i, 0, 0) ∈ tangent W q) {κ : ℂ} (h0 : κ ≠ 0)
    (hκ : ∀ v : Fin d → E₀, (∀ i, v i ∈ T) →
      η (s p.fst) (Fin.append (fun i => fderiv ℂ s p.fst (v i)) m) = κ * η₀ p.fst v)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hg : HasDerivAt g ζ t) {u : Circle}
    (hu : HasSquaredPhase (planeVolume N η₀ p) (tangent V p) u)
    (hd : finrank ℝ (tangent W q) = d + 2 + (N + 1)) :
    ∃ z : Circle, HasSquaredPhase (planeVolume (N + 1) η q) (tangent W q) z ∧
      (z : ℂ) = κ ^ 2 / (‖κ‖ : ℂ) ^ 2 * (ζ ^ 2 / (‖ζ‖ : ℂ) ^ 2) * u := by
  subst hq
  obtain ⟨z, hz, hz'⟩ := exists_phase_lift (η := η) (q := snocPoint (s p.fst, p.snd, g t)) hT
    (D := (fderiv ℂ s p.fst).toLinearMap) hκ hu
    (fun x hx => hTY _ (fst_mem_tangent hV hx)) hd
    (fun x hx => liftPlane_mem_tangent hs (fun q hq => hW q hq t) hx) (fun i => by
      rw [← show snocPoint (m i, (0 : EuclideanSpace ℂ (Fin N)), (0 : ℂ)) = planePoint (m i) 0 from
        snocPoint_eq_planePoint_iff.2 ⟨rfl, fun _ => rfl, rfl⟩]
      exact hm i) (single_mem_tangent hg fun t => hW p hp t) (mul_ne_zero h0 hζ)
  refine ⟨z, hz, hz'.trans ?_⟩
  rw [norm_mul, Complex.ofReal_mul, mul_pow, mul_pow (‖κ‖ : ℂ), mul_div_mul_comm]

end Vectors

/-- The direction of the curve over the poles, as an angle in half turns. -/
def Handle.poleAngle (H : Handle) (b : Bool) (s : ℝ) : ℝ :=
  1 / 4 + Real.arctan ((if b then -1 else 1) * deriv H.spread s) / Real.pi

/-- The derivative of the curve over the poles. -/
theorem IsHandle.hasDerivAt_polePlane {η : ℝ} {H : Handle} (h : IsHandle η H) (b : Bool) (s : ℝ) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ HasDerivAt (H.polePlane b) ζ s ∧
      ζ ^ 2 / (‖ζ‖ : ℂ) ^ 2 = Circle.exp (2 * Real.pi * H.poleAngle b s) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = if b then -1 else 1 := ⟨_, rfl⟩
  have h1 := (h.contDiff_spread.differentiable (by simp) s).hasDerivAt
  generalize hy : deriv H.spread s = y at h1
  have h2 : HasDerivAt (H.polePlane b) ((1 + Complex.I) * (1 + (σ * y : ℝ) * Complex.I)) s := by
    have h2 := ((((hasDerivAt_id s).ofReal_comp).add
      ((h1.ofReal_comp.const_mul (σ : ℂ)).mul_const Complex.I)).const_mul (1 + Complex.I))
    refine (h2.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    rw [Handle.polePlane, hσ]
    cases b <;> simp
  have h3 : H.poleAngle b s = 1 / 4 + Real.arctan (σ * y) / Real.pi := by
    rw [Handle.poleAngle, hσ, hy]
  rw [h3]
  generalize σ * y = x at h2
  have h4 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h5 : Complex.exp (Real.arctan x * Complex.I) * (√(1 + x ^ 2) : ℝ) = 1 + x * Complex.I := by
    have h5 : (√(1 + x ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h4).ne'
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
      Real.sin_arctan]
    push_cast
    field_simp
  generalize Real.arctan x = a at h5 ⊢
  have h6 : ‖(1 + Complex.I) * (1 + x * Complex.I)‖ ^ 2 = 2 * (1 + x ^ 2) := by
    rw [norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  refine ⟨_, fun h7 => ?_, h2, ?_⟩
  · rw [h7, norm_zero] at h6
    nlinarith
  · rw [← Complex.ofReal_pow ‖_‖, h6, Circle.coe_exp, div_eq_iff (Complex.ofReal_ne_zero.2
      (by positivity)), ← h5, mul_pow, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt h4.le]
    have h7 : 2 * Real.pi * (1 / 4 + a / Real.pi) = Real.pi / 2 + 2 * a := by
      field_simp
      ring
    have h8 : Complex.exp ((Real.pi / 2 + 2 * a : ℝ) * Complex.I) =
        Complex.I * Complex.exp (a * Complex.I) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, mul_assoc]
    rw [h7, h8]
    push_cast
    linear_combination (Complex.exp (a * Complex.I) ^ 2 * (1 + x ^ 2)) * Complex.I_sq

variable {n N : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)} (hn : 1 ≤ n) (hc : Injective c)
  (hk : c k = 0)
include hn hc hk

/-- **The volume forms at the poles** on lifted vectors and two vertical ones. -/
theorem eventually_volume_pole {A : Set (Slice n)} (hA : A ⊆ fibre n c)
    (hb : Bornology.IsBounded A) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {a : ℝ}, |a| = η →
      ∀ {c' : Fin (2 * (n + 1)) → ℂ}, Injective c' → ∀ Q ∈ A, ∀ {P s}, P = strandProjection c k Q →
      s = (fun Q => strandChart c k (Q, a • (1 - strandProjection c k Q))) →
      s Q ∈ fibre (n + 1) c' → ∀ {r : ℝ}, r ≠ 0 → (∀ B, P * B * (1 - P) = B →
        fderiv ℂ (strandChart c k) (Q, a • (1 - P)) (0, B + r • blockAdjoint P B) ∈
          tangent (fibre (n + 1) c') (s Q)) →
      ∃ κ : ℂ, κ ≠ 0 ∧ (∃ τ : ℝ, |τ| ≤ δ ∧
          κ ^ 2 / (‖κ‖ : ℂ) ^ 2 = productPhase n * Circle.exp (2 * Real.pi * τ)) ∧
        DifferentiableAt ℂ s Q ∧
        ∃ m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ i, ∃ B, P * B * (1 - P) = B ∧ m i = B + r • blockAdjoint P B) ∧
          ∀ v : Fin (2 * n) → Slice n, (∀ i, fderiv ℂ (adjointQuotient n) Q (v i) = 0) →
            fibreVolume (n + 1) (s Q) (Fin.append (n := 2) (fun i => fderiv ℂ s Q (v i)) fun i =>
              fderiv ℂ (strandChart c k) (Q, a • (1 - P)) (0, m i)) = κ * fibreVolume n Q v := by
  have hcl : closure A ⊆ fibre n c :=
    (isRegularFibre_fibre hn hc).isClosed.closure_subset_iff.2 hA
  obtain ⟨ρ, hρ, H⟩ := exists_forall_of_eventually (G := fun x : Slice n × ℝ => (x.2, x.1))
    hb.isCompact_closure (by fun_prop)
    fun Q hQ => eventually_volume_strandChart hn hc hk (hcl hQ) hδ
  filter_upwards [Ioo_mem_nhdsGT hρ] with η hη a ha c' hc' Q hQA P s hP hs hy r hr hv
  have hQ := hA hQA
  obtain ⟨htr, hdet⟩ := strandProjection_spec hn hc hk hQ
  rw [← hP] at htr hdet
  obtain ⟨h2, h3⟩ := mem_tangent_fibre_iff (by omega) hc' hy
  have h4 := (mem_tangent_fibre_iff hn hc hQ).2
  obtain ⟨m, hm, t, ht, hmt⟩ := exists_pole_frame htr hdet hr
  have hsQ : s Q = strandChart c k (Q, a • (1 - P)) := by rw [hs, hP]
  obtain ⟨κ, hκ0, hκτ, hκ⟩ := H Q (subset_closure hQA) a
    (by rw [Real.norm_eq_abs, ha]; exact hη.2) (abs_pos.1 (ha ▸ hη.1)) hQ hP rfl rfl
    (hsQ ▸ h2) rfl ht hmt fun i => by
      obtain ⟨B, hB, hmB⟩ := hm i
      rw [hmB]
      rw [← hsQ]
      exact (h3 _).1 (hv B hB)
  have h6 : DifferentiableAt ℂ (fun Q => a • (1 - strandProjection c k Q)) Q :=
    ((contDiff_strandProjection.differentiable (by simp) _).const_sub 1).const_smul a
  have h7 : HasFDerivAt s ((fderiv ℂ (strandChart c k) (Q, a • (1 - P))).comp
      ((ContinuousLinearMap.id ℂ _).prod
        (fderiv ℂ (fun Q => a • (1 - strandProjection c k Q)) Q))) Q := by
    rw [hs, hP]
    exact HasFDerivAt.comp Q (contDiff_strandChart.differentiable (by simp) _).hasFDerivAt
      ((hasFDerivAt_id (𝕜 := ℂ) Q).prodMk h6.hasFDerivAt)
  refine ⟨κ, hκ0, hκτ, h7.differentiableAt, m, hm, fun v hv => ?_⟩
  rw [h7.fderiv, hsQ]
  refine hκ v (fun i => fderiv ℂ (fun Q => a • (1 - strandProjection c k Q)) Q (v i)) hv
    fun i => ?_
  rw [← hsQ]
  refine (h3 _).1 ?_
  have h8 := h7.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h9 := fderiv_mem_tangent h8.differentiableAt
    (hs ▸ mapsTo_pole_fibre hn hc hk hQ (hs ▸ hy)) ((h4 _).2 (hv i))
  rw [h8.fderiv, h7.fderiv] at h9
  exact h9

/-- **The squared phases of a handle at the poles.** -/
theorem eventually_phase_handleSet {V : Set (PlaneSpace (Slice n) N)}
    (hV : V ⊆ overPlanes (fibre n c) N) {m : ℕ} (hVm : HigherBord.IsSubmanifold m V)
    (hb : Bornology.IsBounded (WithLp.fst '' V)) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ η : ℝ in 𝓝[>] 0,
    ∀ {H}, IsHandle η H → ∀ {ε : Bool} {c' : Fin (2 * (n + 1)) → ℂ}, Injective c' →
      ∀ {W : Set (PlaneSpace (Slice (n + 1)) (N + 1))},
      W = handleSet ε η H (strandProjection c k) (strandChart c k) V →
      W ⊆ overPlanes (fibre (n + 1) c') (N + 1) → ∀ p ∈ V, ∀ (b : Bool) (s : ℝ) {w},
      w = snocPoint (arcPole c k (-η ^ 2) (if b == ε then η else -η) p.fst, p.snd,
        H.polePlane b s) →
      w ∈ W ∧ (finrank ℝ (tangent W w) = 2 * (n + 1) + (N + 1) → ∀ {u : Circle},
        HasSquaredPhase (planeVolume N (fibreVolume n) p) (tangent V p) u → ∃ τ : ℝ, |τ| ≤ δ ∧
          HasSquaredPhase (planeVolume (N + 1) (fibreVolume (n + 1)) w) (tangent W w)
            (productPhase n * u * Circle.exp (2 * Real.pi * (τ + H.poleAngle b s)))) := by
  have hP : ContDiff ℝ ∞ (strandProjection c k) :=
    (contDiff_strandProjection.restrict_scalars ℝ).of_le le_top
  have hPV : ∀ p ∈ V, (strandProjection c k p.fst).trace = 1 ∧
      (strandProjection c k p.fst).det = 0 := fun p hp => strandProjection_spec hn hc hk (hV hp)
  have hΨ : ContDiff ℝ ∞ (strandChart c k) :=
    (contDiff_strandChart.restrict_scalars ℝ).of_le le_top
  have hd : Differentiable ℂ (strandChart c k) := contDiff_strandChart.differentiable (by simp)
  filter_upwards [eventually_volume_pole hn hc hk (image_subset_iff.2 hV) hb hδ,
    self_mem_nhdsWithin] with η H' hη H hH ε c' hc' W hW hWY p hp b s w hw
  have hη : 0 < η := hη
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = if b == ε then -η else η := ⟨_, rfl⟩
  have ha' : |a| = η := by
    rw [ha]
    split_ifs <;> simp [abs_of_pos hη]
  obtain ⟨f, hf⟩ : ∃ f : Slice n → Slice (n + 1),
    f = fun Q => strandChart c k (Q, a • (1 - strandProjection c k Q)) := ⟨_, rfl⟩
  have hf' : ∀ Q, strandChart c k (Q, a • (1 - strandProjection c k Q)) = f Q := fun Q =>
    (congrFun hf Q).symm
  have h1 : ∀ q ∈ V, ∀ t, snocPoint (f q.fst, q.snd, H.polePlane b t) ∈ W := fun q hq t => by
    rw [← hf', ha, hW]
    exact hH.snocPoint_mem_handleSet hPV hq b t
  obtain ⟨r, hr, h2⟩ := hH.exists_snocPoint_mem_tangent (ε := ε) (Ψ := strandChart c k) hVm hP
    hPV hΨ hd hp b s
  rw [← ha, ← hW, hf'] at h2
  rw [arcPole_sideArc, ← ha, hf'] at hw
  -- the fibre is only a set here
  have hWY' : ∀ {y ζ z}, snocPoint (y, ζ, z) ∈ W → y ∈ fibre (n + 1) c' := by
    generalize fibre (n + 1) c' = Y at hWY
    exact fun {y ζ z} h => (hWY h : (snocPoint (y, ζ, z)).fst ∈ Y)
  have hWT : ∀ {v y ζ z}, snocPoint (v, 0, 0) ∈ tangent W (snocPoint (y, ζ, z)) →
      v ∈ tangent (fibre (n + 1) c') y := by
    generalize fibre (n + 1) c' = Y at hWY
    exact fun {v y ζ z} h =>
      (fst_mem_tangent hWY h : (snocPoint (v, 0, 0)).fst ∈ tangent Y (snocPoint (y, ζ, z)).fst)
  refine ⟨hw ▸ h1 p hp s, fun hdim u hu => ?_⟩
  obtain ⟨κ, hκ0, ⟨τ, hτ, hκτ⟩, hs, m, hm, hκ⟩ := H' ha' hc' p.fst ⟨p, hp, rfl⟩ rfl hf
    (hWY' (h1 p hp s)) hr fun B hB => hWT (h2 B hB)
  have hQ := hV hp
  obtain ⟨ζ, hζ, hg, hζ'⟩ := hH.hasDerivAt_polePlane b s
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 2 → Slice (n + 1), m' = fun i => fderiv ℂ (strandChart c k)
    (p.fst, a • (1 - strandProjection c k p.fst)) (0, m i) := ⟨_, rfl⟩
  have h3 : ∀ i, snocPoint (m' i, 0, 0) ∈ tangent W w := fun i => by
    obtain ⟨B, hB, hmB⟩ := hm i
    simp only [hm', hmB, hw]
    exact h2 B hB
  have h4 (v : Fin (2 * n) → Slice n)
      (hv : ∀ i, v i ∈ LinearMap.ker (fderiv ℂ (adjointQuotient n) p.fst).toLinearMap) :
      fibreVolume (n + 1) (f p.fst) (Fin.append (n := 2) (fun i => fderiv ℂ f p.fst (v i)) m') =
        κ * fibreVolume n p.fst v := hm' ▸ hκ v hv
  have h5 := exists_phase_lift_map (η := fibreVolume (n + 1)) (η₀ := fibreVolume n) (u := u) hV
    h1 hp hs (finrank_ker_fderiv_adjointQuotient (mem_tangent_fibre_iff hn hc hQ).1)
    (fun v hv => ((mem_tangent_fibre_iff hn hc hQ).2 v).1 hv) hw h3 hκ0 h4 hζ hg
  obtain ⟨z, hz, hz'⟩ := h5 hu hdim
  rw [hκτ, hζ', ← Circle.coe_mul, ← Circle.coe_mul, ← Circle.coe_mul] at hz'
  have h6 : productPhase n * u * Circle.exp (2 * Real.pi * (τ + H.poleAngle b s)) = z := by
    rw [Circle.ext hz', mul_add, Circle.exp_add]
    simp only [mul_assoc, mul_comm u]
  exact ⟨τ, hτ, h6 ▸ hz⟩

end SymplecticKhovanov
