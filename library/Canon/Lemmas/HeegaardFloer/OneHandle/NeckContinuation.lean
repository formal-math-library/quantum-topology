/-
Continuation maps between the paths of a diagram and those of long necks.
-/
import Canon.HeegaardFloer.OneHandleMap
import Canon.Lemmas.HeegaardFloer.Conjugation.JoinedPath
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Continuation maps from and to the path of a long neck

A continuation map by nearly symmetric structures of a diagram is one of the kind that leads from
and to the path of a long neck.  The path of a neck, which is not the complex structure near the
tuples with a point beyond the neck, leaves the divisors of these points complex.

## Main results

* `FloerAnalysis.hasComplexDivisor_of_eq_smul_I`: a divisor is complex for a structure that is
  multiplication by `i` along it.
* `FloerAnalysis.IsJoinedPath.hasComplexDivisor`: the divisors of the points beyond the neck are
  complex for the path of a neck.
* `FloerAnalysis.IsNeckContinuationMap.of_isContinuationMap`.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer Set

namespace FloerAnalysis

section Divisor

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {z : S} {F : ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The real differential of the quotient map of tuples. -/
private theorem mfderiv_mk (p : Fin d → S) (v : Fin d → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v =
        Conjugation.mkDeriv p v :=
  congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v) (Conjugation.hasMFDerivAt_mk p).mfderiv

/-- The divisor of a point is complex for a structure that is multiplication by `i` at the tuples
with this point. -/
theorem hasComplexDivisor_of_eq_smul_I
    (h : ∀ p : Fin d → S, (∃ k, p k = z) → ∀ v : Fin d → ℂ,
      F (SymmetricProductSpace.mk p) v = Complex.I • v) : HasComplexDivisor z F := by
  intro p _ k hk v hv
  refine ⟨Complex.I • v, by simp [hv], ?_⟩
  refine ((mfderiv_mk p _).trans ((Conjugation.mkDeriv p).map_smul Complex.I v)).trans ?_
  refine Eq.trans ?_ (h p ⟨k, hk⟩ _).symm
  exact congrArg (fun w : Fin d → ℂ => Complex.I • w) (mfderiv_mk p v).symm

end Divisor

section Neck

variable {S T U : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [TopologicalSpace U]
  [ChartedSpace ℂ U] [RiemannSurface U] [Nonempty S] [Nonempty U] {d d' : ℕ}
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {ε : ℝ}
  {e₁ : OpenPartialHomeomorph S U} {e₂ : OpenPartialHomeomorph T U}
  {interp : ℝ → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℝ → ∀ x : SymmetricProductSpace U d',
    TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x}

/-- **The path of a neck leaves the divisors of the points beyond the neck complex.** -/
theorem IsJoinedPath.hasComplexDivisor (h : IsJoinedPath z w ε interp e₁ e₂ J)
    (hp : IsPlumbing z w ε e₁ e₂) (hε : ε ∈ Ioo (0 : ℝ) 1) {y : T}
    (hy : y ∉ w.symm '' Metric.closedBall 0 (Real.sqrt ε)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasComplexDivisor (e₂ y) (J s) := by
  have hle : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith [hε.1, hε.2])
  have hsrc₁ : (z.symm '' Metric.closedBall 0 (Real.sqrt ε))ᶜ ⊆ e₁.source := by
    rw [hp.1]
    exact compl_subset_compl.2 (image_mono (Metric.closedBall_subset_closedBall hle))
  have hsrc₂ : (w.symm '' Metric.closedBall 0 (Real.sqrt ε))ᶜ ⊆ e₂.source := by
    rw [hp.2.1]
    exact compl_subset_compl.2 (image_mono (Metric.closedBall_subset_closedBall hle))
  intro q hq k hk v hv
  by_cases hx : ∃ (p : Fin d → S) (y' : T) (σ : Fin d' ≃ Option (Fin d)),
      (∀ k, p k ∉ z.symm '' Metric.closedBall 0 (Real.sqrt ε)) ∧
      y' ∉ w.symm '' Metric.closedBall 0 (Real.sqrt ε) ∧
      SymmetricProductSpace.mk (joinTuple e₁ e₂ σ (p, y')) = SymmetricProductSpace.mk q
  · obtain ⟨p, y', σ, hpk, hy', he⟩ := hx
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he
    obtain ⟨σ', rfl⟩ : ∃ σ' : Fin d' ≃ Option (Fin d), q = joinTuple e₁ e₂ σ' (p, y') :=
      ⟨τ.trans σ, hτ⟩
    -- the point beyond the neck is the one of the second summand
    have hk' : σ' k = none := by
      rcases hi : σ' k with - | i
      · rfl
      have hi' : e₁ (p i) = e₂ y := by
        rw [← hk]
        simp [joinTuple, hi]
      obtain ⟨hxs, hys, -, hprod⟩ := (hp.2.2.2.2.2 _ (hsrc₁ (hpk i)) _ (hsrc₂ hy)).1 hi'
      have h1 : Real.sqrt ε < ‖z (p i)‖ := not_le.1 fun hn =>
        hpk i ⟨z (p i), mem_closedBall_zero_iff.2 hn, z.left_inv hxs⟩
      have h2 : Real.sqrt ε < ‖w y‖ := not_le.1 fun hn =>
        hy ⟨w y, mem_closedBall_zero_iff.2 hn, w.left_inv hys⟩
      have h3 := congrArg norm hprod
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le] at h3
      nlinarith [Real.mul_self_sqrt hε.1.le, Real.sqrt_nonneg ε]
    have he₁ : e₁.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
      ⟨(StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e₁.open_source
          hp.2.2.1).mdifferentiableOn (by simp),
        (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e₁.open_target
          (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e₁.open_source e₁.open_target
            hp.2.2.1 e₁.bijOn ⟨fun _ hx => e₁.left_inv hx, fun _ hx => e₁.right_inv hx⟩
            e₁.continuousOn_symm)).mdifferentiableOn (by simp)⟩
    obtain ⟨A, hA⟩ : ∃ A : Fin d → ℂ →L[ℝ] ℂ, ∀ i,
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (p i) (A i) ∧ Function.Surjective (A i) :=
      ⟨_, fun i => ⟨(he₁.mdifferentiableAt (hsrc₁ (hpk i))).hasMFDerivAt,
        he₁.mfderiv_surjective (hsrc₁ (hpk i))⟩⟩
    obtain ⟨B, hB⟩ : ∃ B : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y' B :=
      ⟨_, (((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e₂.open_source
        hp.2.2.2.1).contMDiffAt (e₂.open_source.mem_nhds (hsrc₂ hy'))).mdifferentiableAt
          (by simp)).hasMFDerivAt⟩
    choose v₁ hv₁ using fun i => (hA i).2 (v (σ'.symm (some i)))
    have hpi : Function.Injective p := fun i j hij => by
      have := @hq (σ'.symm (some i)) (σ'.symm (some j)) (by simp [joinTuple, hij])
      simpa using this
    obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Fin d → ℂ, Conjugation.mkDeriv p v₂ =
        interp (neckRadius w y') s (SymmetricProductSpace.mk p) (Conjugation.mkDeriv p v₁) :=
      (SymmetricProductSpace.bijective_mfderiv_mk hpi).2 _
    have key := (h.2 s hs).1 p y' σ' hpk hy' v₁ v₂ 0
      ((mfderiv_mk p v₂).trans (hv₂.trans (congrArg _ (mfderiv_mk p v₁).symm)))
    have hd := Conjugation.mfderiv_mk_joinTuple σ' (fun i => (hA i).1) hB
    have hv' : (fun j => (σ' j).elim (B 0) fun i => A i (v₁ i)) = v := funext fun j => by
      obtain ⟨o, rfl⟩ := σ'.symm.surjective j
      rcases o with - | i
      · simp [σ'.symm_apply_eq.2 hk'.symm, hk', hv]
      · simp [hv₁]
    refine ⟨fun j => (σ' j).elim (B (Complex.I * 0)) fun i => A i (v₂ i), by simp [hk'], ?_⟩
    exact (mfderiv_mk _ _).trans ((hd v₂ _).symm.trans (key.trans (congrArg _ ((hd v₁ 0).trans
      ((congrArg _ hv').trans (mfderiv_mk _ v).symm)))))
  · refine ⟨Complex.I • v, by simp [hv], ?_⟩
    refine ((mfderiv_mk q _).trans ((Conjugation.mkDeriv q).map_smul Complex.I v)).trans ?_
    refine Eq.trans ?_ ((h.2 s hs).2 _ hx _).symm
    exact congrArg (fun w : Fin d' → ℂ => Complex.I • w) (mfderiv_mk q v).symm

end Neck

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {f : Flavour}
  {s : X.SpinClass} {J J' : D.StructurePath}
  {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]] D.homology J' f (D.spinGenerators s)}

/-- The families of a continuation map by nearly symmetric structures of the diagram are allowed. -/
theorem IsNeckContinuationMap.of_isContinuationMap
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (h : IsContinuationMap D U f s J J' m) : IsNeckContinuationMap D f s J J' m := by
  obtain ⟨T, K, ⟨hK, hn⟩, hr, hm⟩ := h
  refine ⟨D.nearDiagonal, T, K, ⟨hK, fun r hr t => ?_⟩, fun z hz r hr t => ?_, hr, hm⟩
  · obtain ⟨⟨⟨⟨-, -, hV, hd, -, hT, hg⟩, hF⟩, -⟩, h₁, h₂⟩ := hn r hr t
    exact ⟨⟨⟨⟨finite_empty, empty_disjoint _, hV, hd, fun _ ⟨_, ⟨_, hk⟩, _⟩ => hk.elim, hT, hg⟩,
      hF⟩, mem_univ _⟩, h₁, h₂⟩
  · obtain ⟨⟨⟨⟨-, -, -, -, hB, -⟩, hF⟩, -⟩, -⟩ := hn r hr t
    exact hasComplexDivisor_of_eq_smul_I fun p ⟨k, hk⟩ v =>
      hF.2.1 0 (by simp) _ (hB ⟨p, ⟨k, hk ▸ hz⟩, rfl⟩) v

end FloerAnalysis
