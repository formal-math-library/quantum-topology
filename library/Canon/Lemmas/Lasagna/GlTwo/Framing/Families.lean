/-
Short pushes of curves of the sphere, and linking numbers along families.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Invariance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pushes and families of curves

A disjoint family of closed curves of the sphere pushed a short way along fields that are
independent of the curves and their velocities misses the curves, uniformly in a parameter.  The
linking number of two curves is constant along families in which they stay disjoint, so it does
not depend on the parametrisations.

## Main results

* `Lasagna.GlTwo.eventually_push_avoids`: short pushes miss the curves.
* `Lasagna.GlTwo.curvesLinking_eq_of_family`: invariance along families.
* `Lasagna.GlTwo.curvesLinking_reparam`: independence of the parametrisations.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Knot

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The unit 3-sphere, as a set of four-space. -/
private abbrev Sph : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Four-space. -/
private abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The mean derivative of `f x` on the segment from `q.1` to `q.2`. -/
def segmentMean {X : Type*} (f : X → ℝ → Vec4) (x : X) (q : ℝ × ℝ) : Vec4 :=
  ∫ r in (0 : ℝ)..1, deriv (f x) (q.1 + r * (q.2 - q.1))

theorem segmentMean_self {X : Type*} (f : X → ℝ → Vec4) (x : X) (a : ℝ) :
    segmentMean f x (a, a) = deriv (f x) a := by
  simp [segmentMean]

theorem smul_segmentMean {X : Type*} {f : X → ℝ → Vec4} {x : X} (hf : ContDiff ℝ 1 (f x))
    (a b : ℝ) : (b - a) • segmentMean f x (a, b) = f x b - f x a := by
  have hd : ∀ r, HasDerivAt (fun r => f x (a + r * (b - a)))
      ((b - a) • deriv (f x) (a + r * (b - a))) r := fun r =>
    (hf.differentiable one_ne_zero _).hasDerivAt.scomp r
      (by simpa using ((hasDerivAt_id r).mul_const (b - a)).const_add a)
  have hc : Continuous fun r => (b - a) • deriv (f x) (a + r * (b - a)) :=
    (hf.continuous_deriv_one.comp (by fun_prop)).const_smul (b - a)
  rw [segmentMean, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)]
  simp

theorem continuous_segmentMean {X : Type*} [TopologicalSpace X] {f : X → ℝ → Vec4}
    (hf : Continuous fun p : X × ℝ => deriv (f p.1) p.2) :
    Continuous fun p : X × (ℝ × ℝ) => segmentMean f p.1 p.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : X × (ℝ × ℝ)) r => deriv (f p.1) (p.2.1 + r * (p.2.2 - p.2.1)))
    (hf.comp (f := fun q : (X × (ℝ × ℝ)) × ℝ =>
      (q.1.1, q.1.2.1 + q.2 * (q.1.2.2 - q.1.2.1))) (by fun_prop)) 0 1

/-- An equation between scaled nearby points forces the push to vanish. -/
theorem eq_zero_of_smul_combination {x q d : Vec4} (h : LinearIndependent ℝ ![x, q, d])
    {μ σ e : ℝ} (he : μ • x + σ • q + e • d = 0) : e = 0 :=
  Fintype.linearIndependent_iff.1 h ![μ, σ, e] (by simpa [Fin.sum_univ_three] using he) 2

variable {n : ℕ} {c : Fin n → ℝ → Vec4} {Z : Fin n → ℝ → ℝ → ℝ → Vec4}

/-- **Short pushes miss the curves.**  Let unit curves `c` be disjoint and let `Z j u e t` start
at `c j t` for `e = 0` with a derivative in `e` that is independent of the point and the velocity
of the curve.  For small `e > 0` the points in the directions of `Z` miss all the curves. -/
theorem eventually_push_avoids (hc : ∀ i, ContDiff ℝ 1 (c i))
    (hcp : ∀ i, Periodic (c i) (2 * Real.pi)) (hnorm : ∀ i t, ‖c i t‖ = 1)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hZ : ∀ j, Continuous fun p : ℝ × (ℝ × ℝ) => Z j p.1 p.2.1 p.2.2)
    (hZ1 : ∀ j u t, ContDiff ℝ 1 fun e => Z j u e t)
    (hZd : ∀ j, Continuous fun p : (ℝ × ℝ) × ℝ => deriv (fun e => Z j p.1.1 e p.1.2) p.2)
    (hZp : ∀ j u e, Periodic (Z j u e) (2 * Real.pi)) (hZ0 : ∀ j u t, Z j u 0 t = c j t)
    (hind : ∀ j t, ∀ u ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![c j t, deriv (c j) t, deriv (fun e => Z j u e t) 0]) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      Z j u e t ≠ 0 ∧ ∀ i s, ‖Z j u e t‖⁻¹ • Z j u e t ≠ c i s := by
  have key : ∀ j i, ∀ᶠ e in 𝓝 (0 : ℝ),
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)),
        0 < e → Z j y.1 e y.2.2 ≠ 0 ∧
          ‖Z j y.1 e y.2.2‖⁻¹ • Z j y.1 e y.2.2 ≠ c i y.2.1 := by
    intro j i
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      fun y hy => ?_
    obtain ⟨u₀, s₀, t₀⟩ := y
    obtain ⟨hu₀, -, -⟩ := hy
    set z₀ : ℝ × (ℝ × (ℝ × ℝ)) := (0, u₀, s₀, t₀)
    have hZc : Continuous fun p : ℝ × (ℝ × (ℝ × ℝ)) => Z j p.2.1 p.1 p.2.2.2 :=
      (hZ j).comp (f := fun p : ℝ × (ℝ × (ℝ × ℝ)) => (p.2.1, p.1, p.2.2.2)) (by fun_prop)
    have hne : ∀ᶠ p in 𝓝 z₀, Z j p.2.1 p.1 p.2.2.2 ≠ 0 :=
      hZc.continuousAt.eventually_ne (show Z j u₀ 0 t₀ ≠ 0 by
        rw [hZ0, ← norm_ne_zero_iff, hnorm]
        exact one_ne_zero)
    by_cases heq : c i s₀ = c j t₀
    · obtain ⟨rfl, k, hk⟩ := hinj i j s₀ t₀ heq
      have hper : ∀ s, c i (s - k * (2 * Real.pi)) = c i s := fun s => (hcp i).sub_int_mul_eq k
      let D : ℝ × (ℝ × (ℝ × ℝ)) → Vec4 := fun p =>
        segmentMean (fun (x : ℝ × ℝ) e => Z i x.1 e x.2) (p.2.1, p.2.2.2) (0, p.1)
      let Q : ℝ × (ℝ × (ℝ × ℝ)) → Vec4 := fun p =>
        segmentMean (fun _ : Unit => c i) () (p.2.2.2, p.2.2.1 - k * (2 * Real.pi))
      have hD : Continuous D :=
        (continuous_segmentMean (f := fun (x : ℝ × ℝ) e => Z i x.1 e x.2) (hZd i)).comp
        (f := fun p : ℝ × (ℝ × (ℝ × ℝ)) => ((p.2.1, p.2.2.2), ((0 : ℝ), p.1))) (by fun_prop)
      have hQ : Continuous Q := (continuous_segmentMean (f := fun _ : Unit => c i)
        ((hc i).continuous_deriv_one.comp continuous_snd)).comp
        (f := fun p : ℝ × (ℝ × (ℝ × ℝ)) => ((), (p.2.2.2, p.2.2.1 - k * (2 * Real.pi))))
        (by fun_prop)
      have hV : Continuous fun p : ℝ × (ℝ × (ℝ × ℝ)) => ![c i p.2.2.1, Q p, D p] := by
        refine continuous_pi fun m => ?_
        fin_cases m
        exacts [(hc i).continuous.comp (by fun_prop), hQ, hD]
      have hli : ∀ᶠ p in 𝓝 z₀, LinearIndependent ℝ ![c i p.2.2.1, Q p, D p] := by
        refine hV.continuousAt.eventually (LinearIndependent.eventually ?_)
        have hs : s₀ - k * (2 * Real.pi) = t₀ := le_antisymm (sub_le_comm.1 hk.le)
            (le_sub_comm.1 hk.ge)
        simpa [z₀, D, Q, hs, segmentMean_self, heq] using hind i t₀ u₀ hu₀
      filter_upwards [hne, hli] with p hp hlip he
      refine ⟨hp, fun h => he.ne' ?_⟩
      have e1 : p.1 • D p = Z i p.2.1 p.1 p.2.2.2 - c i p.2.2.2 := by
        have := smul_segmentMean (f := fun (x : ℝ × ℝ) e => Z i x.1 e x.2)
          (x := (p.2.1, p.2.2.2)) (hZ1 i _ _) 0 p.1
        simpa [D, hZ0] using this
      have e2 : (p.2.2.1 - k * (2 * Real.pi) - p.2.2.2) • Q p = c i p.2.2.1 - c i p.2.2.2 := by
        have := smul_segmentMean (f := fun _ : Unit => c i) (x := ()) (hc i) p.2.2.2
          (p.2.2.1 - k * (2 * Real.pi))
        rwa [hper] at this
      refine eq_zero_of_smul_combination hlip (μ := 1 - ‖Z i p.2.1 p.1 p.2.2.2‖)
        (σ := -(p.2.2.1 - k * (2 * Real.pi) - p.2.2.2)) ?_
      rw [e1, neg_smul, e2, ← h, smul_smul, sub_mul, one_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), sub_smul, one_smul]
      abel
    · have hcont : ContinuousAt (fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
          ‖Z j p.2.1 p.1 p.2.2.2‖⁻¹ • Z j p.2.1 p.1 p.2.2.2 - c i p.2.2.1) z₀ :=
        ((hZc.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hne.self_of_nhds)).smul
          hZc.continuousAt).sub ((hc i).continuous.comp (by fun_prop)).continuousAt
      have h1 := hcont.eventually_ne (show ‖Z j u₀ 0 t₀‖⁻¹ • Z j u₀ 0 t₀ - c i s₀ ≠ 0 by
        rw [hZ0, hnorm, inv_one, one_smul, sub_ne_zero]
        exact Ne.symm heq)
      filter_upwards [hne, h1] with p hp hp1 _
      exact ⟨hp, sub_ne_zero.1 hp1⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun i => key j i] with e he hpos
  intro j u hu t
  obtain ⟨t', ht', htt'⟩ := (hZp j u e).exists_mem_Ico₀ Real.two_pi_pos t
  rw [htt']
  refine ⟨(he j j (u, 0, t') ⟨hu, ⟨le_rfl, Real.two_pi_pos.le⟩, Ico_subset_Icc_self ht'⟩ hpos).1,
    fun i s => ?_⟩
  obtain ⟨s', hs', hss'⟩ := (hcp i).exists_mem_Ico₀ Real.two_pi_pos s
  rw [hss']
  exact (he j i (u, s', t') ⟨hu, Ico_subset_Icc_self hs', Ico_subset_Icc_self ht'⟩ hpos).2

/-- A family of curves of the sphere seen from one pole off it is smooth. -/
theorem contDiff_seenCurve_track {A : ℝ → ℝ → Sph} {p : EuclideanSpace ℝ (Fin 3)}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun x : ℝ × ℝ => A x.1 x.2)
    (hoff : ∀ u s, A u s ≠ turnedPole p) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => seenCurve p (A x.1) x.2 :=
  contMDiff_iff_contDiff.1 (contMDiffOn_stereoProj_coe.comp_contMDiff
    (contMDiff_sphereEquiv_family (X := ℝ × ℝ) (J := 𝓘(ℝ, ℝ × ℝ))
      (T := fun c => (poleTurn c).symm) contDiff_poleTurn_symm
      (contDiff_const (c := p)).contMDiff hA)
    fun x => turn_symm_ne_spherePole (hoff x.1 x.2))

theorem isSphereLoop_of_family {A : ℝ → ℝ → Sph}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun x : ℝ × ℝ => A x.1 x.2)
    (hAp : ∀ u, Periodic (A u) (2 * Real.pi)) (u : ℝ) : IsSphereLoop (A u) :=
  ⟨hA.comp ((contDiff_const (c := u)).prodMk contDiff_id).contMDiff, hAp u⟩

/-- **The linking number is constant along families of disjoint curves.** -/
theorem curvesLinking_eq_of_family {A B : ℝ → ℝ → Sph}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun x : ℝ × ℝ => A x.1 x.2)
    (hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun x : ℝ × ℝ => B x.1 x.2)
    (hAp : ∀ u, Periodic (A u) (2 * Real.pi)) (hBp : ∀ u, Periodic (B u) (2 * Real.pi))
    (hne : ∀ u s t, A u s ≠ B u t) (u u' : ℝ) :
    curvesLinking (A u) (B u) = curvesLinking (A u') (B u') := by
  let v : Fin 3 → ℝ × ℝ → Vec4 :=
    ![fun x => A x.1 x.2, fun x => B x.1 x.2, fun _ => EuclideanSpace.single 3 (-1 : ℝ)]
  have hv : ∀ i, ContDiff ℝ 1 (v i) := by
    intro i
    fin_cases i
    exacts [(((contMDiff_coe_sphere (n := 3)).comp hA).contDiff).of_le (by simp),
      (((contMDiff_coe_sphere (n := 3)).comp hB).contDiff).of_le (by simp), contDiff_const]
  obtain ⟨z, hz, -, hoff⟩ := GeneralPosition.exists_mem_sphere_notMem_range hv
    (by simp [Module.finrank_prod]) (norm_eq_of_mem_sphere spherePole) one_pos
  obtain ⟨p, hp⟩ := exists_turnedPole_eq (b := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩) fun h =>
    hoff 2 ⟨0, (eq_south_of_norm_eq_one hz h).symm⟩
  have hpA : ∀ u s, A u s ≠ turnedPole p := fun u s h =>
    hoff 0 ⟨(u, s), congrArg Subtype.val (h.trans hp)⟩
  have hpB : ∀ u s, B u s ≠ turnedPole p := fun u s h =>
    hoff 1 ⟨(u, s), congrArg Subtype.val (h.trans hp)⟩
  have hf : ∀ u, IsFreePole p (A u) (B u) := fun u s => ⟨hpA u s, hpB u s⟩
  rw [curvesLinking_eq (isSphereLoop_of_family hA hAp u) (isSphereLoop_of_family hB hBp u)
      (hne u) (hf u),
    curvesLinking_eq (isSphereLoop_of_family hA hAp u') (isSphereLoop_of_family hB hBp u')
      (hne u') (hf u'),
    curveLinkingNumber, curveLinkingNumber,
    linkingIntegral_eq_of_contDiff_family (g₁ := fun u => seenCurve p (A u))
      (g₂ := fun u => seenCurve p (B u))
      ((contDiff_seenCurve_track hA hpA).of_le ENat.LEInfty.out)
      ((contDiff_seenCurve_track hB hpB).of_le ENat.LEInfty.out)
      (fun u => periodic_seenCurve (isSphereLoop_of_family hA hAp u))
      (fun u => periodic_seenCurve (isSphereLoop_of_family hB hBp u))
      (fun u => seenCurve_ne (hf u) (hne u)) u u']

/-- The linking number does not depend on the parametrisations of the curves. -/
theorem curvesLinking_reparam {a b : ℝ → Sph} (ha : IsSphereLoop a) (hb : IsSphereLoop b)
    (hne : ∀ s t, a s ≠ b t) {θ φ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hφ : ContDiff ℝ ∞ φ)
    (hθp : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi)
    (hφp : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) :
    curvesLinking (fun t => a (θ t)) (fun t => b (φ t)) = curvesLinking a b := by
  let w : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun ψ u t =>
    (1 - Real.smoothTransition u) * t + Real.smoothTransition u * ψ t
  have hw : ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ fun x : ℝ × ℝ => w ψ x.1 x.2 :=
    fun hψ => ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (hψ.comp contDiff_snd))
  have hwp : ∀ {ψ : ℝ → ℝ}, (∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) → ∀ {f : ℝ → Sph},
      Periodic f (2 * Real.pi) → ∀ u, Periodic (fun t => f (w ψ u t)) (2 * Real.pi) :=
    fun hψ f hf u t => by
      simp only [w, hψ]
      rw [show ∀ σ t x : ℝ, (1 - σ) * (t + 2 * Real.pi) + σ * (x + 2 * Real.pi) =
        (1 - σ) * t + σ * x + 2 * Real.pi from fun _ _ _ => by ring]
      exact hf _
  have h := curvesLinking_eq_of_family (A := fun u t => a (w θ u t))
    (B := fun u t => b (w φ u t)) (ha.contMDiff.comp (hw hθ).contMDiff)
    (hb.contMDiff.comp (hw hφ).contMDiff) (hwp hθp ha.periodic) (hwp hφp hb.periodic)
    (fun u s t => hne _ _) 1 0
  simpa [w] using h

end Lasagna.GlTwo

end
