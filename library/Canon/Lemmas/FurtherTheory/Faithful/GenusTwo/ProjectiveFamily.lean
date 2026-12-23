/-
Smooth frames of the Verlinde bundle from smooth families of homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveSections
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Families of homogeneous coordinates

If the moduli space has homogeneous coordinates that depend smoothly on the marking, the monomials
in them are smooth frames of the Verlinde bundle.

## Main definitions and results

* `FurtherTheory.Faithful.HasProjectiveFrames`
* `FurtherTheory.Faithful.HasProjectiveFrames.hasSmoothFrames`
-/

open FlatConnection QuantumRep.SUn Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- For every smooth two-parameter family of markings there are homogeneous coordinates of the
moduli space, which near a given parameter depend smoothly on the parameter and the point together;
their derivatives in the parameters extend continuously to the whole circle bundle. -/
def HasProjectiveFrames (m : ℕ) : Prop :=
  ∀ (Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hΓ : IsSmoothMarkingFamily Γ) (z₀ : ℝ × ℝ),
    ∃ U ∈ 𝓝 z₀, ∃ F : ∀ z : ℝ × ℝ, ProjectiveFrame Q (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) m,
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun q : (ℝ × ℝ) × IrrTotal Q => (F q.1).restrict q.2) (U ×ˢ Set.univ) ∧
      ∀ z ∈ U, ∀ v i, HasContinuousExtension (fun p : IrrTotal Q => p.1)
        fun p => fderiv ℝ (fun z' => (F z').restrict p i) z v

variable {Q}

/-- Sums of functions with continuous extensions have continuous extensions. -/
theorem hasContinuousExtension_add {P T : Type*} [TopologicalSpace T] {ι : P → T} {f f' : P → ℂ}
    (hf : HasContinuousExtension ι f) (hf' : HasContinuousExtension ι f') :
    HasContinuousExtension ι (f + f') := by
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨F', hF', hFf'⟩ := hf'
  exact ⟨F + F', hF.add hF', fun p => by simp [hFf, hFf']⟩

/-- Products of functions with continuous extensions have continuous extensions. -/
theorem hasContinuousExtension_mul {P T : Type*} [TopologicalSpace T] {ι : P → T} {f f' : P → ℂ}
    (hf : HasContinuousExtension ι f) (hf' : HasContinuousExtension ι f') :
    HasContinuousExtension ι (f * f') := by
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨F', hF', hFf'⟩ := hf'
  exact ⟨F * F', hF.mul hF', fun p => by simp [hFf, hFf']⟩

section Family

variable {m : ℕ} {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {hΓ : IsSmoothMarkingFamily Γ}
  {F : ∀ z : ℝ × ℝ, ProjectiveFrame Q (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) m} {U : Set (ℝ × ℝ)}

/-- The coordinates of a fixed point depend differentiably on the parameters. -/
theorem differentiableAt_restrict {z : ℝ × ℝ} (hz : U ∈ 𝓝 z)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, Fin m → ℂ) ∞
      (fun q : (ℝ × ℝ) × IrrTotal Q => (F q.1).restrict q.2) (U ×ˢ Set.univ)) (p : IrrTotal Q) :
    DifferentiableAt ℝ (fun z' => (F z').restrict p) z := by
  have h1 := hF.contMDiffAt (x := (z, p)) (prod_mem_nhds hz univ_mem)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) ∞
      (fun z' : ℝ × ℝ => (z', p)) z := contMDiffAt_id.prodMk contMDiffAt_const
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin m → ℂ) ∞ (fun z' => (F z').restrict p) z :=
    h1.comp z h2
  exact h3.contDiffAt.differentiableAt (by simp)

/-- The derivatives in the parameters of a polynomial in the coordinates extend continuously. -/
theorem hasContinuousExtension_fderiv_eval {z : ℝ × ℝ}
    (hF : ∀ p, DifferentiableAt ℝ (fun z' => (F z').restrict p) z) {v : ℝ × ℝ}
    (hv : ∀ i, HasContinuousExtension (fun p : IrrTotal Q => p.1)
      fun p => fderiv ℝ (fun z' => (F z').restrict p i) z v) (P : MvPolynomial (Fin m) ℂ) :
    (∀ p, DifferentiableAt ℝ (fun z' => MvPolynomial.eval ((F z').restrict p) P) z) ∧
      HasContinuousExtension (fun p : IrrTotal Q => p.1)
        fun p => fderiv ℝ (fun z' => MvPolynomial.eval ((F z').restrict p) P) z v := by
  have hi : ∀ p i, DifferentiableAt ℝ (fun z' => (F z').restrict p i) z := fun p i =>
    differentiableAt_pi.1 (hF p) i
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact ⟨fun p => differentiableAt_const _, 0, continuous_const, fun p => by simp⟩
  | add P P' hP hP' =>
    simp only [map_add]
    refine ⟨fun p => (hP.1 p).add (hP'.1 p), ?_⟩
    have e : (fun p => fderiv ℝ (fun z' => MvPolynomial.eval ((F z').restrict p) P +
        MvPolynomial.eval ((F z').restrict p) P') z v) =
        (fun p => fderiv ℝ (fun z' => MvPolynomial.eval ((F z').restrict p) P) z v) +
          fun p => fderiv ℝ (fun z' => MvPolynomial.eval ((F z').restrict p) P') z v :=
      funext fun p => by rw [fderiv_fun_add (hP.1 p) (hP'.1 p)]; rfl
    rw [e]
    exact hasContinuousExtension_add hP.2 hP'.2
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine ⟨fun p => (hP.1 p).mul (hi p i), ?_⟩
    have e : (fun p => fderiv ℝ (fun z' => MvPolynomial.eval ((F z').restrict p) P *
        (F z').restrict p i) z v) =
        (fun p => MvPolynomial.eval ((F z).restrict p) P) *
          (fun p => fderiv ℝ (fun z' => (F z').restrict p i) z v) +
        (fun p => (F z).restrict p i) *
          fun p => fderiv ℝ (fun z' => MvPolynomial.eval ((F z').restrict p) P) z v :=
      funext fun p => by rw [fderiv_fun_mul (hP.1 p) (hi p i)]; rfl
    rw [e]
    refine hasContinuousExtension_add (hasContinuousExtension_mul
      ⟨fun x => MvPolynomial.eval ((F z).toFun x) P, ?_, fun p => rfl⟩ (hv i))
      (hasContinuousExtension_mul ⟨fun x => (F z).toFun x i, ?_, fun p => rfl⟩ hP.2)
    exacts [(MvPolynomial.continuous_eval P).comp (F z).continuous_toFun,
      (continuous_apply i).comp (F z).continuous_toFun]

end Family

/-- Polynomials are smooth. -/
theorem contDiff_eval {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) :
    ContDiff ℝ ∞ fun w : σ → ℂ => MvPolynomial.eval w P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add P P' hP hP' => simpa using hP.add hP'
  | mul_X P i hP => simpa using hP.mul (contDiff_apply ℝ ℂ i)

/-- The monomials of one degree in homogeneous coordinates are linearly independent. -/
theorem ProjectiveFrame.linearIndependent_monomials {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {m : ℕ} (F : ProjectiveFrame Q h hh m)
    (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] {k : ℕ} {ι : Type*} [Fintype ι]
    {e : ι → Fin m →₀ ℕ} (he : Function.Injective e) (hek : ∀ i, (e i).degree = k) :
    LinearIndependent ℂ fun i => F.evalHom (MvPolynomial.monomial (e i) 1) := by
  refine Fintype.linearIndependent_iff.2 fun a ha j => ?_
  have h1 : F.evalHom (∑ i, a i • MvPolynomial.monomial (e i) 1) = 0 := by
    rw [map_sum, ← ha]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h2 : (∑ i, a i • MvPolynomial.monomial (e i) 1 : MvPolynomial (Fin m) ℂ).IsHomogeneous k :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      rw [MvPolynomial.smul_monomial]
      exact MvPolynomial.isHomogeneous_monomial _ (hek i)
  have h3 := congrArg (MvPolynomial.coeff (e j)) (F.eq_zero_of_evalHom hm h2 h1)
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j (fun i _ hij => by
    simp [MvPolynomial.coeff_monomial, he.ne hij]) (by simp)] at h3
  simpa using h3

/-- The monomials of one degree in homogeneous coordinates span the holomorphic sections. -/
theorem ProjectiveFrame.verlindeFibre_le_span {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {m : ℕ} (F : ProjectiveFrame Q h hh m)
    (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] {k : ℕ+} {ι : Type*}
    {e : ι → Fin m →₀ ℕ} (he : ∀ b : Fin m →₀ ℕ, b.degree = k → ∃ i, e i = b) :
    Q.verlindeFibre k h hh ≤
      Submodule.span ℂ (Set.range fun i => F.evalHom (MvPolynomial.monomial (e i) 1)) := by
  rw [F.verlindeFibre_eq_map hm]
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, MvPolynomial.as_sum P, map_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨i, rfl⟩ := he b (by
    have := hP (MvPolynomial.mem_support_iff.1 hb)
    rw [← this, Finsupp.degree_eq_weight_one]
    rfl)
  have h1 : MvPolynomial.monomial (e i) (P.coeff (e i)) =
      P.coeff (e i) • MvPolynomial.monomial (e i) 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- There are homogeneous coordinates at every point of Teichmüller space. -/
theorem HasProjectiveFrames.nonempty {m : ℕ} (hQ : HasProjectiveFrames Q m)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) :
    Nonempty (ProjectiveFrame Q h hh m) := by
  have hc : IsSmoothMarkingCurve fun _ : ℝ => h := ⟨fun _ => hh, fun _ _ _ => contDiff_const⟩
  obtain ⟨-, -, F, -⟩ := hQ (fun _ _ => h) ⟨fun _ => hc, fun _ => hc, fun _ _ _ => contDiff_const⟩ 0
  exact ⟨F 0⟩

/-- **Smooth frames of the Verlinde bundle** from homogeneous coordinates. -/
theorem HasProjectiveFrames.hasSmoothFrames {m : ℕ} (hQ : HasProjectiveFrames Q m)
    (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] (k : ℕ+) : HasSmoothFrames Q k := by
  intro Γ hΓ z₀
  obtain ⟨U, hU, F, hF, hFv⟩ := hQ Γ hΓ z₀
  obtain ⟨χ, hχU, -, hχ, -, hχ1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (interior_mem_nhds.2 hU)
  have hfin : {e : Fin m →₀ ℕ | e.degree = k}.Finite :=
    (Finsupp.finite_of_degree_le (k : ℕ)).subset fun e he => le_of_eq he
  have := hfin.fintype
  let N := Fintype.card {e : Fin m →₀ ℕ | e.degree = k}
  let ι : Fin N ≃ {e : Fin m →₀ ℕ | e.degree = k} := (Fintype.equivFin _).symm
  let P : Fin N → MvPolynomial (Fin m) ℂ := fun i => MvPolynomial.monomial (ι i).1 1
  have hP : ∀ i, (P i).IsHomogeneous k := fun i => MvPolynomial.isHomogeneous_monomial 1 (ι i).2
  have hcase : ∀ z, U ∈ 𝓝 z ∨ χ =ᶠ[𝓝 z] 0 := fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact Or.inl (mem_interior_iff_mem_nhds.1 (hχU hz))
    · exact Or.inr (notMem_tsupport_iff_eventuallyEq.1 hz)
  refine ⟨N, fun i z => (χ z : ℂ) • (F z).evalHom (P i), fun i => ?_, fun i z =>
    Submodule.smul_mem _ _ ((F z).evalHom_mem_verlindeFibre (hP i)), fun i z v => ?_, ?_⟩
  · rintro ⟨z, p⟩
    have e : (fun q : (ℝ × ℝ) × IrrTotal Q => ((χ q.1 : ℂ) • (F q.1).evalHom (P i)) q.2) =
        fun q => (χ q.1 : ℂ) * MvPolynomial.eval ((F q.1).restrict q.2) (P i) := funext fun q => by
      rw [Pi.smul_apply, ProjectiveFrame.evalHom_apply, smul_eq_mul]
    rw [e]
    rcases hcase z with hz | hz
    · have h1 := (contDiff_eval (P i)).contMDiff.contMDiffAt.comp (z, p)
        (hF.contMDiffAt (x := (z, p)) (prod_mem_nhds hz univ_mem))
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : (ℝ × ℝ) × IrrTotal Q => (χ q.1 : ℂ)) (z, p) :=
        (Complex.ofRealCLM.contDiff.comp hχ).contMDiff.contMDiffAt.comp (z, p) contMDiffAt_fst
      exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp (z, p) (h2.prodMk_space h1)
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds hz univ_mem] with q hq
      have h1 : χ q.1 = 0 := hq.1
      rw [h1, Complex.ofReal_zero, zero_mul]
  · have e : (fun p : IrrTotal Q => fderiv ℝ
        (fun z' => ((χ z' : ℂ) • (F z').evalHom (P i)) p) z v) = fun p => fderiv ℝ
          (fun z' => (χ z' : ℂ) * MvPolynomial.eval ((F z').restrict p) (P i)) z v :=
      funext fun p => by
        congr 2
        exact funext fun z' => by
          rw [Pi.smul_apply, ProjectiveFrame.evalHom_apply, smul_eq_mul]
    rw [e]
    rcases hcase z with hz | hz
    · obtain ⟨h1, h2⟩ := hasContinuousExtension_fderiv_eval (hΓ := hΓ) (F := F)
        (differentiableAt_restrict (hΓ := hΓ) (F := F) hz hF) (hFv z (mem_of_mem_nhds hz) v) (P i)
      have h3 : DifferentiableAt ℝ (fun z' => (χ z' : ℂ)) z :=
        (Complex.ofRealCLM.contDiff.comp hχ).differentiable (by simp) z
      have e' : (fun p : IrrTotal Q => fderiv ℝ
          (fun z' => (χ z' : ℂ) * MvPolynomial.eval ((F z').restrict p) (P i)) z v) =
          (fun _ => (χ z : ℂ)) *
            (fun p => fderiv ℝ (fun z' => MvPolynomial.eval ((F z').restrict p) (P i)) z v) +
          (fun p => MvPolynomial.eval ((F z).restrict p) (P i)) *
            fun _ => fderiv ℝ (fun z' => (χ z' : ℂ)) z v :=
        funext fun p => by rw [fderiv_fun_mul h3 (h1 p)]; rfl
      rw [e']
      refine hasContinuousExtension_add (hasContinuousExtension_mul
        ⟨fun _ => χ z, continuous_const, fun p => rfl⟩ h2) (hasContinuousExtension_mul
        ⟨fun x => MvPolynomial.eval ((F z).toFun x) (P i), ?_, fun p => rfl⟩
        ⟨fun _ => fderiv ℝ (fun z' => (χ z' : ℂ)) z v, continuous_const, fun p => rfl⟩)
      exact (MvPolynomial.continuous_eval _).comp (F z).continuous_toFun
    · refine ⟨0, continuous_const, fun p => ?_⟩
      have h1 : (fun z' => (χ z' : ℂ) * MvPolynomial.eval ((F z').restrict p) (P i)) =ᶠ[𝓝 z]
          fun _ => 0 := by
        filter_upwards [hz] with z' hz'
        have h2 : χ z' = 0 := hz'
        rw [h2, Complex.ofReal_zero, zero_mul]
      change (0 : ℂ) = fderiv ℝ
        (fun z' => (χ z' : ℂ) * MvPolynomial.eval ((F z').restrict p) (P i)) z v
      rw [h1.fderiv_eq]
      simp
  · have h1 : ∀ᶠ z in 𝓝 z₀, χ z ≠ 0 := hχ.continuous.continuousAt.eventually_ne (by simp [hχ1])
    filter_upwards [h1] with z hz
    have hz' : (χ z : ℂ) ≠ 0 := by exact_mod_cast hz
    have hinj : Function.Injective fun i => (ι i).1 := Subtype.val_injective.comp ι.injective
    refine ⟨((F z).linearIndependent_monomials hm hinj fun i => (ι i).2).units_smul
      fun _ => Units.mk0 _ hz', ((F z).verlindeFibre_le_span hm (e := fun i => (ι i).1)
        fun b hb => ⟨ι.symm ⟨b, hb⟩, by simp⟩).trans (Submodule.span_le.2 ?_)⟩
    rintro _ ⟨i, rfl⟩
    have h2 : (F z).evalHom (MvPolynomial.monomial (ι i).1 1) =
        (χ z : ℂ)⁻¹ • ((χ z : ℂ) • (F z).evalHom (P i)) := by
      rw [smul_smul, inv_mul_cancel₀ hz', one_smul]
    change (F z).evalHom (MvPolynomial.monomial (ι i).1 1) ∈ _
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end FurtherTheory.Faithful

end
