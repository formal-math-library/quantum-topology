/-
The copy of the surface in a tube of the standard neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SlicePlace
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubePlaces

/-!
# The copy of the surface in a tube

If the first map of the surface to the circle is constant, then the copy of the surface in a tube
of the standard neck is the slice of the neck at the time zero.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsStandard.isSlicePlace`
-/

open scoped Manifold Quaternion Topology ComplexConjugate
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {d d' : Fin 3 → G} {up low : ℝ × ℂ → N} {O : Set M}
  {p : M → ℂ}

/-- A function of the times of a neck and of the line which vanishes exactly on the slice. -/
theorem IsProductPart.isSlicePlace (h : IsProductPart G f' e univ τ R j)
    (hN : IsFramedNeck J f q d d' up low) {u : N → ℂ} (huG : ∀ (g : G) y, u (g • y) = u y)
    (hu : ∀ i, ∀ x ∈ sheet, u (![up, low] i x) = Complex.exp (2 * Real.pi * x.1 * Complex.I))
    {c : ℝ} (hc : c ≠ 0) (hO : ∀ y, j (0, y) ∈ O)
    (hp : ∀ t y, p (j (t, y)) = 1 - neckRadius (c * t) * u y) : IsSlicePlace G up low j O p := by
  have hu1 : ∀ (g : G) i, ∀ x ∈ sheet, u (g • ![up, low] i x) =
      Complex.exp (2 * Real.pi * x.1 * Complex.I) := fun g i x hx => by rw [huG, hu i x hx]
  obtain ⟨b, hb, hb'⟩ := hasStrictDerivAt_neckRadius (c * 0)
  have h0 : HasDerivAt (fun t => neckRadius (c * t)) (b * c) (0 : ℝ × ℝ).1 :=
    (HasDerivAt.comp (0 : ℝ) (h₂ := neckRadius) hb'.hasDerivAt
      ((hasDerivAt_id (0 : ℝ)).const_mul c)).congr_deriv (by rw [mul_one])
  refine ⟨ext fun x => ⟨fun ⟨_, h3⟩ => ?_, ?_⟩, fun a => 1 - neckRadius (c * a.1) *
    Complex.exp (2 * Real.pi * a.2 * Complex.I), -((Complex.ofRealCLM ∘L
      ((b * c) • ContinuousLinearMap.fst ℝ ℝ ℝ)) + (2 * Real.pi * Complex.I) •
        (Complex.ofRealCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℝ)), ?_, ?_, fun g z hz => ?_⟩
  · obtain ⟨⟨t, y⟩, rfl⟩ : ∃ z, j z = x := ⟨_, (h.exists_eq (mem_univ (τ x))).choose_spec⟩
    obtain ⟨g, z, hz, hy⟩ := hN.exists_eq y
    obtain ⟨i, rfl⟩ : ∃ i, y = g • ![up, low] i z := by
      rcases hy with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    rw [hp, hu1 g i z hz, sub_eq_zero] at h3
    have h4 := congrArg norm h3
    have h5 : (2 * Real.pi * z.1 * Complex.I : ℂ) = (2 * Real.pi * z.1 : ℝ) * Complex.I := by
      push_cast
      ring
    rw [norm_one, norm_mul, h5, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (neckRadius_pos _).le, ← neckRadius_zero] at h4
    obtain rfl : t = 0 := (mul_eq_zero.1 (injective_neckRadius h4).symm).resolve_left hc
    rw [mul_zero, neckRadius_zero, Complex.ofReal_one, one_mul] at h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h3.symm
    have h7 : z = (0, z.2) + latticeVector n 0 0 := by
      refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [latticeVector]
      have h8 : (2 * Real.pi * Complex.I) * z.1 = (2 * Real.pi * Complex.I) * n := by
        rw [mul_comm _ (n : ℂ), ← hn]
        ring
      exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero h8
    obtain ⟨d₁, hd₁⟩ : ∃ d₁, IsSheet J d₁ (![up, low] i) := by
      fin_cases i
      exacts [⟨d, hN.isSheet_up⟩, ⟨d', hN.isSheet_low⟩]
    refine ⟨_, ⟨g * deckElement d₁ n 0 0, i, z.2, hz, rfl⟩, ?_⟩
    show j (0, _) = _
    rw [mul_smul, ← hd₁.add_latticeVector (x := (0, z.2)) hz, ← h7]
  · rintro ⟨_, ⟨g, i, z, hz, rfl⟩, rfl⟩
    refine ⟨hO _, ?_⟩
    rw [hp, hu1 g i _ hz]
    simp [neckRadius_zero]
  · have h1 : HasFDerivAt (fun a : ℝ × ℝ => ((neckRadius (c * a.1) : ℝ) : ℂ)) _ 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp (0 : ℝ × ℝ)
        (HasDerivAt.comp_hasFDerivAt (h₂ := fun t => neckRadius (c * t)) (0 : ℝ × ℝ) h0
          hasFDerivAt_fst)
    have h2 : HasFDerivAt (fun a : ℝ × ℝ => (2 * Real.pi * a.2 * Complex.I : ℂ)) _ 0 :=
      ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℝ × ℝ) hasFDerivAt_snd).const_mul
        (2 * Real.pi : ℂ)).mul_const Complex.I
    refine ((h1.mul h2.cexp).const_sub 1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [neckRadius_zero]
    ring
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h2 := Complex.ext_iff.1 (neg_eq_zero.1 ha)
    simp [hb.ne', hc, Real.pi_ne_zero] at h2
    exact Prod.ext h2.1 h2.2
  · have h2 : ∀ᶠ v : ℝ × ℝ × ℂ in 𝓝 0, (v.2.1, z + v.2.2) ∈ sheet := by
      have h3 : ContinuousAt (fun v : ℝ × ℝ × ℂ => (v.2.1, z + v.2.2)) 0 := by fun_prop
      exact h3.eventually (isOpen_sheet.mem_nhds
        (show z + 0 ∈ holedPlane from (add_zero z).symm ▸ widePlane_subset hz))
    filter_upwards [h2] with v hv
    rw [hp]
    exact congrArg (fun w => 1 - (neckRadius (c * v.1) : ℂ) * w) (hu1 g 0 _ hv)

/-- **The copy of the surface** in a tube is the slice of the neck, if the first map of the surface
to the circle is constant. -/
theorem SurfaceNeck.IsStandard.isSlicePlace {S : Type} [TopologicalSpace S]
    {α : Fin 2 → C(S, Circle)} [ChartedSpace H' (circleProductRoots α 0).Cover]
    [MulAction (Fin 2 → ℤˣ) M] {K : SurfaceNeck}
    {Φ : ℝ × (circleProductRoots α 0).Cover → K.piece} (hΦ : K.IsStandard Φ)
    (hK : ∀ s, K.left s = 1)
    {f f' : Fin 3 → (y : (circleProductRoots α 0).Cover) → TangentSpace J y}
    {R : (circleProductRoots α 0).Cover → Matrix (Fin 4) (Fin 4) ℝ}
    {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α 0).Cover) M}
    {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → (circleProductRoots α 0).Cover}
    (h : IsProductPart (Fin 2 → ℤˣ) f' e univ τ R j) (hN : IsFramedNeck J f pairTwist d d' up low)
    (hu : ∀ i, endDegree 0 i = -1 → ∀ m, ∀ x ∈ sheet, (circleProductRoots α 0).toFun i
      ((circleProductRoots α 0).proj (![up, low] m x)) = Circle.exp (-(2 * Real.pi * x.1)))
    (hO : ∀ y, j (0, y) ∈ O) (hp : ∀ z, p (j z) = conj (K.plane (Φ z)) + 1) :
    IsSlicePlace (Fin 2 → ℤˣ) up low j O p := by
  obtain ⟨c, hc, hcΦ⟩ := hΦ
  refine h.isSlicePlace hN (u := fun y => conj ((circleProductRoots α 0).toFun 0
    ((circleProductRoots α 0).proj y))) (fun g y => by rw [RootData.proj_smul]) (fun i x hx => ?_)
      hc hO fun t y => ?_
  · rw [hu 0 rfl i x hx, Circle.coe_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring_nf
  · have h1 := hcΦ (t, y)
    rw [hK, one_mul] at h1
    rw [hp, h1, map_neg, map_mul, Complex.conj_ofReal]
    ring

end FurtherProofs.PropertyP
