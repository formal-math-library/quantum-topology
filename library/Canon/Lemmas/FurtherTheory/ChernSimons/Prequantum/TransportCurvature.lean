/-
The transports of the Chern–Simons lines determine the curvature of a line bundle on the classes.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Curvature
import Canon.Lemmas.ChernSimons.Prequantum.Transport
import Canon.Lemmas.ChernSimons.Prequantum.TwoFormFamily
import Canon.Lemmas.FurtherTheory.ChernSimons.LineHolonomy

/-!
# Curvature from transports

Let isometries take the Chern–Simons lines of flat connections to a line bundle with connection on
their classes and the cylinder transports to its parallel sections.  Then `i/2π` times the
curvature of this bundle has the value `-2 ∫ ⟨a ∧ b⟩` on the derivatives of a smooth family of two
parameters with variations `a` and `b`.

## Main results

* `FurtherTheory.ChernSimons.curvature_apply_eq`
* `FurtherTheory.ChernSimons.curvature_apply_differential`: the same through the differential of the
  projection.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ChernSimons

open _root_.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The chain rule for variations. -/
theorem hasVariation_comp {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ)
    {r : W → V} {z u : W} {r' : W →L[ℝ] V} (hr : HasFDerivAt r r' z) {a : P.Variation}
    (ha : P.HasVariation γ (r z) (r' u) a) : P.HasVariation (fun w => γ (r w)) z u a := by
  intro q w
  have hF : DifferentiableAt ℝ (fun v => @id E ((γ v).1 q w)) (r z) :=
    (hγ.contDiff_apply ⟨q, w⟩).differentiable (by simp) (r z)
  have h1 : HasDerivAt (fun t : ℝ => @id E ((γ (r z + t • r' u)).1 q w))
      (fderiv ℝ (fun v => @id E ((γ v).1 q w)) (r z) (r' u)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => r z + t • r' u) (r' u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r' u)).const_add (r z)
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF.hasFDerivAt hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => r (z + t • u)) (r' u) 0 := by
    have hl : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hr hl (by simp)
  rw [(ha q w).unique h1]
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF.hasFDerivAt h2 (by simp)

variable {n : ℕ} [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]
  {B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P)}
  {Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection ≃ₗ[ℂ]
      B.Line (StarModuli.mk D P A)}
  {η : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}
  {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

/-- The curvature at a family whose classes lie in the domain of one frame. -/
theorem curvature_apply_eq_of_mem_domain (hη : B.HasCurvature η)
    (hpar : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a b T,
      IsTransport D P (fun t => (γ t).1) a b T → ∀ σ,
        ∃ u, B.IsParallel (fun t => StarModuli.mk D P (γ t)) u ∧
          u a = Φ (γ a) σ ∧ u b = Φ (γ b) (T σ))
    (hw : IsAtiyahBottForm P D.form (-w)) {Γ : ℝ × ℝ → flatStar D P}
    (hΓ : P.IsSmoothFamily fun z => (Γ z).1)
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ fun z => StarModuli.mk D P (Γ z)) {i : B.Index}
    (hi : ∀ z, StarModuli.mk D P (Γ z) ∈ B.domain i) {a b : P.Variation}
    (ha : P.HasVariation (fun z => (Γ z).1) 0 (1, 0) a)
    (hb : P.HasVariation (fun z => (Γ z).1) 0 (0, 1) b) :
    Manifold.pullback 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z => StarModuli.mk D P (Γ z)) η 0
      ![((1, 0) : ℝ × ℝ), ((0, 1) : ℝ × ℝ)] = -w a b := by
  set g : ℝ × ℝ → StarModuli D P := fun z => StarModuli.mk D P (Γ z) with hgdef
  obtain ⟨d, hd, hds⟩ := SurfaceBundle.exists_hasVariation hΓ
  obtain rfl : a = d 0 (1, 0) := ha.unique (hd 0 _)
  obtain rfl : b = d 0 (0, 1) := hb.unique (hd 0 _)
  -- the two functions on the square
  let ζ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℝ) (𝓡 n) g η
  have hζ : ContDiff ℝ ∞ ζ :=
    (Manifold.isSmoothForm_self_iff ζ).1 (hη.isSmoothForm.pullback hg)
  have hζa : ∀ z (v v' : ℝ × ℝ), ζ z ![v, v'] = η (g z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) g z v,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) g z v'] := fun z v v' =>
    congrArg (η (g z)) (funext fun k => by fin_cases k <;> rfl)
  have hf : ContDiff ℝ ∞ fun z => ζ z ![(1, 0), (0, 1)] :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![(1, 0), (0, 1)]).contDiff.comp hζ
  have hh : ContDiff ℝ ∞ fun z => -w (d z (1, 0)) (d z (0, 1)) :=
    (hw.contDiff (hds (1, 0)) (hds (0, 1))).neg
  refine eq_of_exp_squareMean_eq hf hh fun ε => ?_
  -- the square of side `ε`
  have hl : ContDiff ℝ ∞ fun z : ℝ × ℝ => ε • z := contDiff_id.const_smul ε
  have hΓε : P.IsSmoothFamily fun z : ℝ × ℝ => (Γ (ε • z)).1 := hΓ.comp hl
  have hld : ∀ z : ℝ × ℝ, HasFDerivAt (fun z : ℝ × ℝ => ε • z)
      (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := fun z => (hasFDerivAt_id z).const_smul ε
  have hvar : ∀ z u : ℝ × ℝ, P.HasVariation (fun z => (Γ (ε • z)).1) z u (ε • d (ε • z) u) :=
    fun z u => hasVariation_comp hΓ (hld z) (by simpa using hd (ε • z) (ε • u))
  have hrow : ∀ r : ℝ, P.IsSmoothFamily fun s : ℝ => (Γ (ε • (s, r))).1 := fun r =>
    hΓε.comp (contDiff_id.prodMk contDiff_const)
  have hcol : ∀ r : ℝ, P.IsSmoothFamily fun t : ℝ => (Γ (ε • (r, t))).1 := fun r =>
    hΓε.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Tb, hTb, -, -⟩ := exists_isTransport (D := D) (hrow 0) 0 1
  obtain ⟨Tr, hTr, -, -⟩ := exists_isTransport (D := D) (hcol 1) 0 1
  obtain ⟨Tl, hTl, -, hil⟩ := exists_isTransport (D := D) (hcol 0) 0 1
  obtain ⟨Tt, hTt, -, hit⟩ := exists_isTransport (D := D) (hrow 1) 0 1
  obtain ⟨σ, hσ, -⟩ := exists_isUnitVector D (P.field (Γ (ε • (0, 0))).1)
  obtain ⟨ub, hub, hub0, hub1⟩ := hpar (fun s => Γ (ε • (s, 0))) (hrow 0) 0 1 Tb hTb σ
  obtain ⟨ur, hur, hur0, hur1⟩ := hpar (fun t => Γ (ε • (1, t))) (hcol 1) 0 1 Tr hTr (Tb σ)
  obtain ⟨ul, hul, hul0, hul1⟩ := hpar (fun t => Γ (ε • (0, t))) (hcol 0) 0 1 Tl hTl σ
  obtain ⟨ut, hut, hut0, hut1⟩ := hpar (fun s => Γ (ε • (s, 1))) (hrow 1) 0 1 Tt hTt (Tl σ)
  have hsq := parallel_square hη (Γ := fun z => g (ε • z)) (hg.comp hl.contMDiff)
    (fun z => hi (ε • z)) hub hur hul hut (hub0.trans hul0.symm) (hur0.trans hub1.symm)
    (hut0.trans hul1.symm)
  have hcs := square_transport hw hΓε (fun z => hvar z (1, 0)) (fun z => hvar z (0, 1))
    Tb Tr Tl Tt hTb hTr hTl hTt σ
  have hne : ut 1 ≠ 0 := by
    rw [hut1]
    intro h0
    have hσ0 : σ = 0 := hil.2.1.injective ((hit.2.1.injective
      (((Φ _).injective (h0.trans (Φ _).map_zero.symm)).trans Tt.map_zero.symm)).trans
        Tl.map_zero.symm)
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (Γ (ε • (0, 0))).1)
    simpa [hσ0] using hσ F y
  have hzero : ∀ z : ℝ × ℝ, η (g (ε • z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z => g (ε • z)) z ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z => g (ε • z)) z ((0, 1) : ℝ × ℝ)] =
      ε ^ 2 * ζ (ε • z) ![(1, 0), (0, 1)] := fun z => by
    have hm : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z => g (ε • z)) z v =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) g (ε • z) (ε • v) := fun v =>
      congrArg (fun L : ℝ × ℝ →L[ℝ] TangentSpace (𝓡 n) (g (ε • z)) => L v)
        ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp z (hld z).hasMFDerivAt).mfderiv
    rw [hm, hm, ← hζa]
    have h := (ζ (ε • z)).toContinuousMultilinearMap.map_smul_univ (fun _ => ε) ![(1, 0), (0, 1)]
    rw [show ![ε • ((1, 0) : ℝ × ℝ), ε • ((0, 1) : ℝ × ℝ)] =
      fun k : Fin 2 => ε • (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) k from
        funext fun k => by fin_cases k <;> rfl]
    simpa [sq] using h
  have e := smul_left_injective ℂ hne (hsq.symm.trans (hur1.trans ((congrArg (Φ _) hcs).trans
    ((map_smul (Φ _) _ _).trans (congrArg _ hut1.symm)))))
  simp only [hzero, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← sq,
    intervalIntegral.integral_const_mul] at e
  simp only [squareMean, intervalIntegral.integral_neg]
  refine Eq.trans ?_ (e.trans ?_)
  · simp only [Prod.smul_mk, smul_eq_mul]
  · simp only [Prod.smul_mk, smul_eq_mul]
    congr 1
    push_cast
    ring

/-- **The transports determine the curvature**: along a smooth family of two parameters it has the
value `-2 ∫ ⟨a ∧ b⟩` on the variations. -/
theorem curvature_apply_eq (hη : B.HasCurvature η)
    (hpar : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a b T,
      IsTransport D P (fun t => (γ t).1) a b T → ∀ σ,
        ∃ u, B.IsParallel (fun t => StarModuli.mk D P (γ t)) u ∧
          u a = Φ (γ a) σ ∧ u b = Φ (γ b) (T σ))
    (hw : IsAtiyahBottForm P D.form (-w)) {Γ : ℝ × ℝ → flatStar D P}
    (hΓ : P.IsSmoothFamily fun z => (Γ z).1)
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ fun z => StarModuli.mk D P (Γ z)) {a b : P.Variation}
    (ha : P.HasVariation (fun z => (Γ z).1) 0 (1, 0) a)
    (hb : P.HasVariation (fun z => (Γ z).1) 0 (0, 1) b) :
    Manifold.pullback 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z => StarModuli.mk D P (Γ z)) η 0
      ![((1, 0) : ℝ × ℝ), ((0, 1) : ℝ × ℝ)] = -w a b := by
  obtain ⟨i, hi⟩ := B.exists_mem_domain (StarModuli.mk D P (Γ 0))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hg.continuous.continuousAt.preimage_mem_nhds ((B.isOpen_domain i).mem_nhds hi))
  -- a family with the same variations up to a factor that stays in the domain
  let ρ : ℝ × ℝ → ℝ × ℝ := fun z => (δ * Real.sin z.1, δ * Real.sin z.2)
  have hρ : ContDiff ℝ ∞ ρ := (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).prodMk
    (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd))
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρd : HasFDerivAt ρ (δ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).sin).const_mul δ
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).sin).const_mul δ
    exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp; rfl)
  have hρm : ∀ z, StarModuli.mk D P (Γ (ρ z)) ∈ B.domain i := fun z => hball (by
    have hs : ∀ r : ℝ, |δ * Real.sin r| ≤ δ := fun r => by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one r)
    exact mem_closedBall_zero_iff.2 (max_le (hs z.1) (hs z.2)))
  have hvar : ∀ (u : ℝ × ℝ) (c : P.Variation), P.HasVariation (fun z => (Γ z).1) 0 u c →
      P.HasVariation (fun z => (Γ (ρ z)).1) 0 u (δ • c) := fun u c hc => by
    obtain ⟨d, hd, -⟩ := SurfaceBundle.exists_hasVariation hΓ
    refine hasVariation_comp hΓ hρd ?_
    rw [hρ0, hc.unique (hd 0 u), ← map_smul]
    exact hd 0 _
  have h := curvature_apply_eq_of_mem_domain hη hpar hw (Γ := fun z => Γ (ρ z)) (hΓ.comp hρ)
    (hg.comp hρ.contMDiff) hρm (hvar _ a ha) (hvar _ b hb)
  set g : ℝ × ℝ → StarModuli D P := fun z => StarModuli.mk D P (Γ z)
  let ζ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℝ) (𝓡 n) g η
  have hm : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z => g (ρ z)) 0 =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) g (ρ 0)).comp (δ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hρd.hasMFDerivAt).mfderiv
  have e : ζ (ρ 0) ![δ • ((1, 0) : ℝ × ℝ), δ • ((0, 1) : ℝ × ℝ)] = -w (δ • a) (δ • b) := by
    refine Eq.trans (congrArg (η (g (ρ 0))) (funext fun k => ?_)) h
    fin_cases k
    · exact (congrArg (fun L : ℝ × ℝ →L[ℝ] TangentSpace (𝓡 n) (g (ρ 0)) => L (1, 0)) hm).symm
    · exact (congrArg (fun L : ℝ × ℝ →L[ℝ] TangentSpace (𝓡 n) (g (ρ 0)) => L (0, 1)) hm).symm
  have hsm := (ζ 0).toContinuousMultilinearMap.map_smul_univ (fun _ => δ) ![(1, 0), (0, 1)]
  rw [hρ0, show ![δ • ((1, 0) : ℝ × ℝ), δ • ((0, 1) : ℝ × ℝ)] =
    fun k : Fin 2 => δ • (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) k from
      funext fun k => by fin_cases k <;> rfl] at e
  have e' := hsm.symm.trans e
  simp only [map_smul, LinearMap.smul_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at e'
  refine mul_left_cancel₀ (pow_ne_zero 2 hδ.ne') (e'.trans ?_)
  ring

/-- The same through the differential `dπ` of the projection to the classes. -/
theorem curvature_apply_differential (hη : B.HasCurvature η)
    (hmk : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
      ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ fun v => StarModuli.mk D P (γ v))
    {dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}
    (hdπ : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
      P.HasVariation (fun t => (γ t).1) 0 1 a →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a)
    (hpar : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a b T,
      IsTransport D P (fun t => (γ t).1) a b T → ∀ σ,
        ∃ u, B.IsParallel (fun t => StarModuli.mk D P (γ t)) u ∧
          u a = Φ (γ a) σ ∧ u b = Φ (γ b) (T σ))
    (hw : IsAtiyahBottForm P D.form (-w)) {Γ : ℝ × ℝ → flatStar D P}
    (hΓ : P.IsSmoothFamily fun z => (Γ z).1) {a b : P.Variation}
    (ha : P.HasVariation (fun z => (Γ z).1) 0 (1, 0) a)
    (hb : P.HasVariation (fun z => (Γ z).1) 0 (0, 1) b) :
    η (StarModuli.mk D P (Γ 0)) ![dπ (Γ 0) a, dπ (Γ 0) b] = -w a b := by
  have hg := hmk (ℝ × ℝ) Γ hΓ
  refine Eq.trans (congrArg (η (StarModuli.mk D P (Γ 0))) ?_)
    (curvature_apply_eq hη hpar hw hΓ hg ha hb)
  have hside : ∀ (u : ℝ × ℝ) (c : P.Variation), P.HasVariation (fun z => (Γ z).1) 0 u c →
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z => StarModuli.mk D P (Γ z)) 0 u = dπ (Γ 0) c :=
    fun u c hc => by
    have hl : HasFDerivAt (fun t : ℝ => t • u) ((ContinuousLinearMap.id ℝ ℝ).smulRight u) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const u
    have h1 := hdπ (fun t => Γ (t • u)) (hΓ.comp (contDiff_id.smul contDiff_const)) c
      (hasVariation_comp hΓ hl (by simpa using hc))
    have h2 := ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hl.hasMFDerivAt).mfderiv
    have h3 : ∀ z : ℝ × ℝ, z = 0 →
        @id (EuclideanSpace ℝ (Fin n)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n)
          (fun z => StarModuli.mk D P (Γ z)) z u) = @id (EuclideanSpace ℝ (Fin n)) (dπ (Γ z) c) →
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z => StarModuli.mk D P (Γ z)) 0 u = dπ (Γ 0) c := by
      rintro _ rfl h
      exact h
    refine h3 ((0 : ℝ) • u) (zero_smul ℝ u) (Eq.trans ?_ h1)
    refine Eq.trans ?_ (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) => L 1) h2).symm
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z => StarModuli.mk D P (Γ z)) ((0 : ℝ) • u))
      (one_smul ℝ u).symm
  funext k
  fin_cases k
  · exact (hside _ a ha).symm
  · exact (hside _ b hb).symm

end FurtherTheory.ChernSimons
