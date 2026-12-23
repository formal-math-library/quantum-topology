/-
Changes of the time which depend on a function.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Changes of the time over orbifolds

In a cylinder over an orbifold the time may be changed on each line, in a way which depends on the
value of a smooth function at the point below.  This keeps bundles which come from the orbifold.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_agreesAlong_timeMap`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A change of the time, times the identity. -/
private def timeHomeo {X : Type*} [TopologicalSpace X] (h : C(X, ℝ))
    (g : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (hg : ∀ p, (g p).2 = p.2) :
    OpenPartialHomeomorph (ℝ × X) (ℝ × X) where
  toFun q := ((g (q.1, h q.2)).1, q.2)
  invFun q := ((g.symm (q.1, h q.2)).1, q.2)
  source := {q | (q.1, h q.2) ∈ g.source}
  target := {q | (q.1, h q.2) ∈ g.target}
  map_source' q hq := by
    have h1 : ((g (q.1, h q.2)).1, h q.2) = g (q.1, h q.2) := Prod.ext rfl (hg (q.1, h q.2)).symm
    show ((g (q.1, h q.2)).1, h q.2) ∈ g.target
    exact h1 ▸ g.map_source hq
  map_target' q hq := by
    have h1 : ((g.symm (q.1, h q.2)).1, h q.2) = g.symm (q.1, h q.2) :=
      Prod.ext rfl ((congrArg Prod.snd (g.right_inv hq)).symm.trans (hg _))
    show ((g.symm (q.1, h q.2)).1, h q.2) ∈ g.source
    exact h1 ▸ g.map_target hq
  left_inv' q hq := by
    have h1 : ((g (q.1, h q.2)).1, h q.2) = g (q.1, h q.2) := Prod.ext rfl (hg (q.1, h q.2)).symm
    refine Prod.ext ?_ rfl
    show (g.symm ((g (q.1, h q.2)).1, h q.2)).1 = q.1
    rw [h1, g.left_inv hq]
  right_inv' q hq := by
    have h1 : ((g.symm (q.1, h q.2)).1, h q.2) = g.symm (q.1, h q.2) :=
      Prod.ext rfl ((congrArg Prod.snd (g.right_inv hq)).symm.trans (hg _))
    refine Prod.ext ?_ rfl
    show (g ((g.symm (q.1, h q.2)).1, h q.2)).1 = q.1
    rw [h1, g.right_inv hq]
  open_source := g.open_source.preimage (by fun_prop)
  open_target := g.open_target.preimage (by fun_prop)
  continuousOn_toFun := (continuous_fst.comp_continuousOn (g.continuousOn.comp
    (f := fun q : ℝ × X => (q.1, h q.2)) (by fun_prop) fun _ hq => hq)).prodMk continuousOn_snd
  continuousOn_invFun := (continuous_fst.comp_continuousOn (g.continuousOn_symm.comp
    (f := fun q : ℝ × X => (q.1, h q.2)) (by fun_prop) fun _ hq => hq)).prodMk continuousOn_snd

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {h : C(M, ℝ)} {g : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {hg : ∀ p, (g p).2 = p.2}

/-- Changes of the time keep the orientation. -/
private theorem isPositive_timeHomeo [IsManifold I ∞ M] (T : InstantonKnot.MetricFrame I M n)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (h1 : ContDiffOn ℝ ∞ g g.source)
    (h2 : ContDiffOn ℝ ∞ g.symm g.target)
    (h3 : ∀ p ∈ g.source, 0 < (fderiv ℝ g p (1, 0)).1) :
    T.cylinder.IsPositive T.cylinder (timeHomeo h g hg) where
  contMDiffOn := by
    have h4 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × M => (q.1, h q.2) :=
      contMDiff_fst.prodMk_space (hh.comp contMDiff_snd)
    exact (contDiff_fst.contMDiff.comp_contMDiffOn (h1.contMDiffOn.comp h4.contMDiffOn
      fun _ hq => hq)).prodMk contMDiffOn_snd
  contMDiffOn_symm := by
    have h4 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × M => (q.1, h q.2) :=
      contMDiff_fst.prodMk_space (hh.comp contMDiff_snd)
    exact (contDiff_fst.contMDiff.comp_contMDiffOn (h2.contMDiffOn.comp h4.contMDiffOn
      fun _ hq => hq)).prodMk contMDiffOn_snd
  exists_matrix p hp := by
    set D := fderiv ℝ g (p.1, h p.2)
    let L : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h p.2
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (Fin.cons (Fin.cons (D (1, 0)).1 0)
      fun i => Fin.cons (D (0, L (T.frame i p.2))).1 ((1 : Matrix _ _ ℝ) i))
    refine ⟨C, ?_, fun i => ?_⟩
    · have h0 : C.submatrix Fin.succ (Fin.succAbove 0) = 1 := rfl
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h0]
      simpa [C] using h3 _ hp
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g (p.1, h p.2) D :=
      ((h1.contDiffAt (g.open_source.mem_nhds hp)).differentiableAt
        (by simp)).hasFDerivAt.hasMFDerivAt
    obtain ⟨P, hP, h5⟩ : ∃ P : ℝ × E →L[ℝ] ℝ × ℝ, (∀ v, P v = (v.1, L v.2)) ∧
        HasMFDerivAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × M => (q.1, h q.2)) p P := by
      refine ⟨_, fun v => ?_, HasMFDerivAt.congr_of_eventuallyEq
        (((ContinuousLinearMap.inl ℝ ℝ ℝ).hasMFDerivAt.comp p (hasMFDerivAt_fst p)).add
          ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasMFDerivAt.comp p
            (((hh.mdifferentiable (by simp)) p.2).hasMFDerivAt.comp p (hasMFDerivAt_snd p))))
              (.of_forall fun q => ?_)⟩
      · show ((v.1, 0) : ℝ × ℝ) + (0, L v.2) = _
        simp
      · show _ = ((q.1, 0) : ℝ × ℝ) + (0, h q.2)
        simp
    have h6 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.comp p (h4.comp p h5)).prodMk
      (hasMFDerivAt_snd p)).mfderiv
    have h7 (v : ℝ × E) : (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (timeHomeo h g hg) p v :
        ℝ × E) = ((D (v.1, L v.2)).1, v.2) := by
      rw [← hP]
      exact congrArg (fun A : ℝ × E →L[ℝ] ℝ × E => A v) h6
    refine (h7 _).trans ?_
    refine Eq.trans ?_ (InstantonKnot.sum_smul_cylinderFrame _ _).symm
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · show (D (1, L 0)).1 = (D (1, 0)).1
      rw [map_zero]
    · show (0 : E) = ∑ l, (0 : ℝ) • (T.frame l p.2 : E)
      exact (Finset.sum_eq_zero fun l _ => zero_smul ℝ (T.frame l p.2 : E)).symm
    · rfl
    · show (T.frame i p.2 : E) = ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • (T.frame l p.2 : E)
      simp [Matrix.one_apply]

end Manifold

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Changes of the time** which depend on the value of a smooth function keep cylinders. -/
theorem exists_agreesAlong_timeMap (F : MetricBundle T V) {h : X → ℝ} (hh : IsSmoothFunction I h)
    {g : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    (hi : InjOn (fun p => (g p, p.2)) S)
    (hd : ∀ p ∈ S, 0 < _root_.deriv (fun t => g (t, p.2)) p.1) :
    ∃ j : OpenPartialHomeomorph (ℝ × X) (ℝ × X), j.source = {q | (q.1, h q.2) ∈ S} ∧
      (∀ q, j q = (g (q.1, h q.2), q.2)) ∧ F.cylinder.AgreesAlong F.cylinder j := by
  let Φ (p : ℝ × ℝ) : ℝ × ℝ := (g p, p.2)
  have hΦ : ContDiffOn ℝ ∞ Φ S := hg.prodMk contDiffOn_snd
  have h1 (p : ℝ × ℝ) (hp : p ∈ S) : 0 < (fderiv ℝ Φ p (1, 0)).1 ∧
      ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, HasFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
    have h2 := ((hg.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have h4 : HasDerivAt (fun t => g (t, p.2)) (fderiv ℝ g p (1, 0)) p.1 :=
      h2.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h5 := h4.deriv ▸ hd p hp
    refine ⟨h3.fderiv ▸ h5, ?_⟩
    set D := (fderiv ℝ g p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have h6 : Function.Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h7 : v.2 = 0 := congrArg Prod.snd hv
      have h8 : fderiv ℝ g p v = 0 := congrArg Prod.fst hv
      have h9 : v = v.1 • ((1, 0) : ℝ × ℝ) := Prod.ext (by simp) (by simp [h7])
      rw [h9, map_smul, smul_eq_mul] at h8
      rw [h9, (mul_eq_zero.1 h8).resolve_right h5.ne', zero_smul]
    exact ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap h6).toContinuousLinearEquiv,
      (h3 :)⟩
  obtain ⟨e, he, heq⟩ := exists_openPartialHomeomorph (f := Φ) hS hi fun p hp => by
    obtain ⟨-, L, hL⟩ := h1 p hp
    have h2 := hΦ.contDiffAt (hS.mem_nhds hp)
    exact ⟨_, h2.mem_toOpenPartialHomeomorph_source hL (by simp), .rfl⟩
  have hg (p : ℝ × ℝ) : (e p).2 = p.2 := by rw [heq]
  have heq' : Φ = e := (funext heq).symm
  rw [heq'] at h1 hΦ
  have h2 : ContDiffOn ℝ ∞ e.symm e.target := fun p hp => by
    obtain ⟨-, L, hL⟩ := h1 _ (he ▸ e.map_target hp)
    exact (e.contDiffAt_symm hp hL (hΦ.contDiffAt (hS.mem_nhds
      (he ▸ e.map_target hp)))).contDiffWithinAt
  let h' : C(X, ℝ) := ⟨h, IsSmoothFunction.continuous hh⟩
  let k : C(Cover I X, ℝ) := h'.comp ⟨proj, continuous_proj⟩
  have h3 := isPositive_timeHomeo (h := k) (hg := hg) T.cover hh (he ▸ hΦ) h2 fun p hp =>
    (h1 p (he ▸ hp)).1
  have h4 (q : ℝ × X) : h (proj (lift q.2 : Cover I X)) = h q.2 := congrArg h (proj_lift q.2)
  have h5 (q : ℝ × X) (hq : q ∈ (timeHomeo h' e hg).source) :
      OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ).prod I) (timeHomeo h' e hg) q
        (timeHomeo k e hg) := by
    refine ⟨h3.contMDiffOn, h3.contMDiffOn_symm, ?_, Prod.ext ?_ rfl, fun hy => hy, fun _ => rfl,
      fun _ => Iff.rfl⟩
    · show (q.1, h (proj (lift q.2 : Cover I X))) ∈ e.source
      rwa [h4]
    · show (e (q.1, h (proj (lift q.2 : Cover I X)))).1 = (e (q.1, h q.2)).1
      rw [h4]
  have h6 (k l) (q : ℝ × Cover I X) (hk : q.2 ∈ T.cover.source k) (hl : q.2 ∈ T.cover.source l) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun q => F.cover.change k l q.2) q :=
    (F.cover.contMDiffAt_change hk hl).comp q contMDiffAt_snd
  have h7 (q : ℝ × X) : timeHomeo h' e hg q = (g (q.1, h q.2), q.2) :=
    congrArg (fun p : ℝ × ℝ => (p.1, q.2)) (heq (q.1, h q.2))
  exact ⟨timeHomeo h' e hg, Set.ext fun q => he ▸ Iff.rfl, h7, fun q hq => ⟨_, h5 q hq, h3⟩,
    fun q hq => ⟨_, fun _ => .refl ℝ V, h5 q hq, fun k l q _ => h6 k l q, fun _ _ => rfl⟩⟩

end MetricBundle

end FurtherProofs.Orbifold
