/-
The second order term of Hitchin's formula on a circle bundle with a connection.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Represent
import Canon.Lemmas.FurtherNotions.HitchinFormula.Divergence

/-!
# The second order term of Hitchin's formula

On a circle bundle with a connection over a symplectic manifold let vectors `W i` lie over the
Hamiltonian fields of functions `H i`.  The sum of the second derivatives `∇_{W_i} (a_ij ∇_{W_j} s)`
of a section `s` of a power of the line bundle depends only on the bivector that the `a_ij` and the
fields decompose, because a Hamiltonian field has no divergence.

## Main results

* `FurtherNotions.HitchinFormula.exists_horizontalLift`: horizontal lifts of vector fields are smooth.
* `FurtherNotions.HitchinFormula.sum_covDeriv_eq`: the second order term depends only on the bivector.
-/

open FurtherTheory.Faithful Module QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherNotions.HitchinFormula

section Flat

variable {E ι ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype ι'] {x₀ : E} {B : E → E →L[ℝ] E →L[ℝ] ℝ} {L : E → E →L[ℝ] ℂ}
  {a : ι → ι → E → ℂ} {h : ι → E → ℝ} {X : ι → E → E}
  {a' : ι' → ι' → E → ℂ} {h' : ι' → E → ℝ} {X' : ι' → E → E}

/-- **The second order term in a vector space**: it depends only on the bivector. -/
theorem sum_frameCov_eq (ϑ : E → E →L[ℝ] ℝ) (k : ℕ) (hB : ∀ v, (∀ w, B x₀ v w = 0) → v = 0)
    (hs : ∀ v w, B x₀ v w = -B x₀ w v)
    (hd : ∀ i j, DifferentiableAt ℝ (fun x => a i j x * L x (X j x)) x₀)
    (hh : ∀ i, ContDiffAt ℝ 2 (h i) x₀)
    (hX : ∀ᶠ x in 𝓝 x₀, ∀ i v, B x (X i x) v = fderiv ℝ (h i) x v)
    (hd' : ∀ i j, DifferentiableAt ℝ (fun x => a' i j x * L x (X' j x)) x₀)
    (hh' : ∀ i, ContDiffAt ℝ 2 (h' i) x₀)
    (hX' : ∀ᶠ x in 𝓝 x₀, ∀ i v, B x (X' i x) v = fderiv ℝ (h' i) x v)
    (hT : ∀ᶠ x in 𝓝 x₀, ∀ α β : E →L[ℝ] ℂ, ∑ i, ∑ j, a i j x * α (X i x) * β (X j x) =
      ∑ i, ∑ j, a' i j x * α (X' i x) * β (X' j x)) :
    ∑ i, ∑ j, frameCov ϑ k (fun x => a i j x * L x (X j x)) x₀ (X i x₀) =
      ∑ i, ∑ j, frameCov ϑ k (fun x => a' i j x * L x (X' j x)) x₀ (X' i x₀) := by
  have h1 := sum_fderiv_eq_of_eventuallyEq (x₀ := x₀) (B := B x₀)
    (c := fun (q : ι × ι) x => a q.1 q.2 x * L x (X q.2 x)) (h := fun q => h q.1)
    (X := fun q => X q.1 x₀) (c' := fun (q : ι' × ι') x => a' q.1 q.2 x * L x (X' q.2 x))
    (h' := fun q => h' q.1) (X' := fun q => X' q.1 x₀) hB hs (fun q => hd q.1 q.2)
    (fun q => hh q.1) (fun q => hX.self_of_nhds q.1) (fun q => hd' q.1 q.2) (fun q => hh' q.1)
    (fun q => hX'.self_of_nhds q.1) (by
      filter_upwards [hX, hX', hT] with x hx hx' hxT
      ext v
      have h2 := hxT (Complex.ofRealCLM.comp ((B x).flip v)) (L x)
      simp only [combinedForm_apply, Fintype.sum_prod_type, ← hx, ← hx']
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        mul_right_comm _ _ _).trans (h2.trans (Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _)))
  have h2 := congrArg (k * Complex.I * ·)
    (hT.self_of_nhds (Complex.ofRealCLM.comp (ϑ x₀)) (L x₀))
  have h3 : ∀ f u, frameCov ϑ k f x₀ u =
    fderiv ℝ f x₀ u + f x₀ * (k * Complex.I) * (ϑ x₀ u : ℂ) := fun _ _ => rfl
  simp only [Fintype.sum_prod_type] at h1
  simp only [Finset.mul_sum, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at h2
  simp only [h3, Finset.sum_add_distrib, h1]
  refine congrArg _ (Eq.trans ?_ (h2.trans ?_))
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Flat

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}

/-- A smooth vector field on the base of a circle bundle with a connection has a smooth horizontal
lift. -/
theorem exists_horizontalLift [T2Space M] [T2Space P]
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
    {X : M → EuclideanSpace ℝ (Fin m)}
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) :
    ∃ W : Π p : P, TangentSpace (𝓡 n) p,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p => (⟨p, W p⟩ : TangentBundle (𝓡 n) P)) ∧
        ∀ p, rawDeriv (𝓡 n) (𝓡 m) π p (W p) = X (π p) ∧ θ p (W p) = 0 := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    simp [hn]
  choose W hW using fun p => hc.exists_horizontal p (X (π p))
  refine ⟨W, fun p₀ => ?_, hW⟩
  -- coordinates near the projection
  set c := chartAt (EuclideanSpace ℝ (Fin m)) (π p₀)
  have hp : π p₀ ∈ c.source := mem_chart_source _ _
  have hcc : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c c.source := contMDiffOn_chart
  have hci : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c.symm c.target := contMDiffOn_chart_symm
  obtain ⟨ζ, hζ, hζc⟩ := exists_contMDiff_eventuallyEq_of_eventually (I := 𝓡 m) (f := c)
    (x := π p₀) (by
      filter_upwards [c.open_source.mem_nhds hp] with x hx
      exact hcc.contMDiffAt (c.open_source.mem_nhds hx))
  have hζi : ∀ i, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => ζ x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hζ
  have hcomp : ∀ i p v, rawDeriv (𝓡 n) 𝓘(ℝ) (fun p => ζ (π p) i) p v =
      rawDeriv (𝓡 m) 𝓘(ℝ) (fun x => ζ x i) (π p) (rawDeriv (𝓡 n) (𝓡 m) π p v) := fun i p v =>
    congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => T v)
      (mfderiv_comp p ((hζi i).mdifferentiableAt (by simp))
        (hc.contMDiff_proj.mdifferentiableAt (by simp)))
  refine contMDiffAt_field_of_forms (I := 𝓡 n) (ι := Option (Fin m))
    (α := fun o p => o.elim (θ p) fun i => mfderiv (𝓡 n) 𝓘(ℝ) (fun p => ζ (π p) i) p)
    (fun o Z hZ => ?_) (fun o => ?_) fun v hv => ?_
  · cases o with
    | none => exact hc.contMDiff_form _ hZ
    | some i => exact contMDiff_mfderiv_apply ((hζi i).comp hc.contMDiff_proj) hZ
  · cases o with
    | none => exact contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun p => (hW p).2)
    | some i =>
      refine ((contMDiff_mfderiv_apply (hζi i) hX).comp
        hc.contMDiff_proj).contMDiffAt.congr_of_eventuallyEq (.of_forall fun p => ?_)
      exact (hcomp i p _).trans (congrArg _ (hW p).1)
  · refine hc.eq_zero hdim ?_ (hv none)
    set u := rawDeriv (𝓡 n) (𝓡 m) π p₀ v
    have h1 : ∀ i, rawDeriv (𝓡 m) (𝓡 m) ζ (π p₀) u i = 0 := fun i =>
      (congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => T u)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasMFDerivAt.comp (π p₀)
          (hζ.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv).symm.trans
            ((hcomp i p₀ v).symm.trans (hv (some i)))
    have h2 : rawDeriv (𝓡 m) (𝓡 m) c (π p₀) u = 0 :=
      (congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) => T u)
        hζc.mfderiv_eq).symm.trans (PiLp.ext h1)
    rw [← rawDeriv_symm_chart hcc hci hp u, h2, map_zero]

omit [IsManifold (𝓡 n) ∞ P] in
/-- The covariant derivative depends only on the germ of the function. -/
theorem covDeriv_congr {k : ℕ} {f f' : P → ℂ} {p : P} (h : f =ᶠ[𝓝 p] f')
    (v : EuclideanSpace ℝ (Fin n)) : covDeriv (𝓡 n) θ k f p v = covDeriv (𝓡 n) θ k f' p v := by
  rw [covDeriv, covDeriv, h.mfderiv_eq, h.self_of_nhds]

variable (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)

include hc hn

omit [IsManifold (𝓡 m) ∞ M] in
/-- The derivative of a section along a horizontal lift is a section. -/
theorem fieldDeriv_rotation {X : M → EuclideanSpace ℝ (Fin m)} {W : Π p : P, TangentSpace (𝓡 n) p}
    (hW : ∀ p, rawDeriv (𝓡 n) (𝓡 m) π p (W p) = X (π p) ∧ θ p (W p) = 0) {f : P → ℂ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f) {t : ℝ} {a : ℂ} (ha : ∀ p, f (r t p) = a * f p) (p : P) :
    fieldDeriv W f (r t p) = a * fieldDeriv W f p := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    simp [hn]
  have hr : ContMDiff (𝓡 n) (𝓡 n) ∞ (r t) :=
    hc.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id)
  have hπ : ∀ p, π (r t p) = π p := fun p => ((hc.proj_eq_iff _ _).2 ⟨t, rfl⟩).symm
  have h1 := mfderiv_comp p (hc.contMDiff_proj.mdifferentiableAt (by simp) (x := r t p))
    (hr.mdifferentiableAt (by simp))
  rw [show π ∘ r t = π from funext hπ] at h1
  let w : EuclideanSpace ℝ (Fin n) := rawDeriv (𝓡 n) (𝓡 n) (r t) p (W p)
  let w' : EuclideanSpace ℝ (Fin n) := W (r t p)
  have h2 : rawDeriv (𝓡 n) (𝓡 m) π (r t p) w = rawDeriv (𝓡 n) (𝓡 m) π (r t p) w' :=
    (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) => L (W p))
      h1.symm).trans ((hW p).1.trans ((congrArg X (hπ p).symm).trans (hW (r t p)).1.symm))
  have h3 : θ (r t p) w = θ (r t p) w' :=
    (hc.form_invariant t p (W p)).trans ((hW p).2.trans (hW (r t p)).2.symm)
  have h4 : w = w' := by
    refine sub_eq_zero.1 (hc.eq_zero hdim (p := r t p) ?_ ?_)
    · rw [map_sub, h2, sub_self]
    · exact (map_sub (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from θ (r t p)) w w').trans
        (sub_eq_zero.2 h3)
  refine (fieldDeriv_comp (W := W) (W' := W) (hf.mdifferentiableAt (by simp))
    (hr.mdifferentiableAt (by simp)) h4).symm.trans ?_
  rw [funext ha, fieldDeriv_mul W mdifferentiableAt_const (hf.mdifferentiableAt (by simp)),
    fieldDeriv_const, zero_mul, add_zero]

/-- **Second covariant derivatives in a local section.**  The first derivative is taken along lifts
of a smooth vector field, multiplied by a smooth function, and the second one along any vector. -/
theorem covDeriv_covDeriv_eq [T2Space M] [T2Space P] {k : ℕ} {s : P → ℂ}
    (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s)
    (hsr : ∀ t p, s (r t p) * Complex.exp (k * t * Complex.I) = s p) {A : M → ℂ}
    (hA : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ A) {X : M → EuclideanSpace ℝ (Fin m)}
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) {m₀ : M}
    {σ : EuclideanSpace ℝ (Fin m) → P} {x₀ : EuclideanSpace ℝ (Fin m)}
    (h : IsLocalSection (EuclideanSpace ℝ (Fin n)) π (chartAt _ m₀) σ x₀)
    {V : P → EuclideanSpace ℝ (Fin n)}
    (hV : ∀ᶠ q in 𝓝 (σ x₀), rawDeriv (𝓡 n) (𝓡 m) π q (V q) = X (π q)) :
    DifferentiableAt ℝ (fun x => A ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm x) *
      frameCov (pullForm θ σ) k (s ∘ σ) x (chartField (chartAt _ m₀) X x)) x₀ ∧
    ∀ v u, rawDeriv (𝓡 n) (𝓡 m) π (σ x₀) v = rawDeriv (𝓡 m) (𝓡 m) (chartAt _ m₀).symm x₀ u →
      covDeriv (𝓡 n) θ k (fun q => A (π q) * covDeriv (𝓡 n) θ k s q (V q)) (σ x₀) v =
        frameCov (pullForm θ σ) k (fun x => A ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm x) *
          frameCov (pullForm θ σ) k (s ∘ σ) x (chartField (chartAt _ m₀) X x)) x₀ u := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    simp [hn]
  set c := chartAt (EuclideanSpace ℝ (Fin m)) m₀
  obtain ⟨W, hW, hWX⟩ := exists_horizontalLift hc hn hX
  -- the first derivative along the horizontal lift
  set g : P → ℂ := fun q => A (π q) * fieldDeriv W s q with hg
  have hgs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ g :=
    contMDiff_complex_mul (hA.comp hc.contMDiff_proj) (contMDiff_fieldDeriv hs hW)
  have hsr' : ∀ t p, s (r t p) = Complex.exp (-(k * t * Complex.I)) * s p := fun t p => by
    rw [← hsr t p, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hgr : ∀ t p, g (r t p) * Complex.exp (k * t * Complex.I) = g p := fun t p => by
    rw [hg]
    dsimp only
    rw [fieldDeriv_rotation hc hn hWX hs (hsr' t), ← (hc.proj_eq_iff p (r t p)).2 ⟨t, rfl⟩,
      mul_assoc, mul_right_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hvert : ∀ {f : P → ℂ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f →
      (∀ t p, f (r t p) * Complex.exp (k * t * Complex.I) = f p) → ∀ q v,
        rawDeriv (𝓡 n) (𝓡 m) π q v = 0 → covDeriv (𝓡 n) θ k f q v = 0 := fun hf hr q v =>
    hc.covDeriv_eq_zero hdim (hf.mdifferentiableAt (by simp)) fun t => hr t q
  have hcovW : ∀ q, covDeriv (𝓡 n) θ k s q (W q) = fieldDeriv W s q := fun q => by
    have h1 : covDeriv (𝓡 n) θ k s q (W q) = fieldDeriv W s q +
      ((k : ℕ) * θ q (W q) : ℝ) * Complex.I * s q := rfl
    rw [h1, (hWX q).2, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, add_zero]
  have hfg : (fun q => A (π q) * covDeriv (𝓡 n) θ k s q (V q)) =ᶠ[𝓝 (σ x₀)] g := by
    filter_upwards [hV] with q hq
    have h1 := hvert hs hsr q (V q - (show EuclideanSpace ℝ (Fin n) from W q))
      (by rw [map_sub, hq, (hWX q).1, sub_self])
    rw [← covDerivL_apply, map_sub, sub_eq_zero, covDerivL_apply, covDerivL_apply, hcovW] at h1
    rw [hg, h1]
  -- the section
  have hcov := h.covDeriv_eq hc.contMDiff_proj θ k
  have hgσ : g ∘ σ =ᶠ[𝓝 x₀] fun x => A (c.symm x) *
      frameCov (pullForm θ σ) k (s ∘ σ) x (chartField c X x) := by
    filter_upwards [hcov, h.proj, c.open_target.mem_nhds h.mem_target] with x hx hp hxt
    rw [Function.comp_apply, hg]
    dsimp only
    rw [hp, ← hcovW]
    refine congrArg _ (hx s (hs.mdifferentiableAt (by simp)) (hvert hs hsr (σ x)) _ _ ?_)
    exact (hWX (σ x)).1.trans ((congrArg X hp).trans (rawDeriv_chartField hxt X).symm)
  have hgd : DifferentiableAt ℝ (g ∘ σ) x₀ :=
    (hgs.contMDiffAt.comp x₀ h.contMDiffAt.self_of_nhds).contDiffAt.differentiableAt (by simp)
  refine ⟨hgd.congr_of_eventuallyEq hgσ.symm, fun v u hvu => ?_⟩
  have h2 : frameCov (pullForm θ σ) k (g ∘ σ) x₀ = frameCov (pullForm θ σ) k (fun x =>
      A (c.symm x) * frameCov (pullForm θ σ) k (s ∘ σ) x (chartField c X x)) x₀ := by
    rw [frameCov, frameCov, hgσ.fderiv_eq, hgσ.self_of_nhds]
  rw [covDeriv_congr hfg, ← h2]
  exact hcov.self_of_nhds g (hgs.mdifferentiableAt (by simp)) (hvert hgs hgr (σ x₀)) v u hvu

omit [IsManifold (𝓡 m) ∞ M] in
/-- The covariant derivative of a section at a point is a covector of the base. -/
theorem exists_covector {k : ℕ} {s : P → ℂ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s)
    (hsr : ∀ t p, s (r t p) * Complex.exp (k * t * Complex.I) = s p) (p : P) :
    ∃ α : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ,
      ∀ w, covDeriv (𝓡 n) θ k s p w = α (rawDeriv (𝓡 n) (𝓡 m) π p w) := by
  obtain ⟨R, hR⟩ := (rawDeriv (𝓡 n) (𝓡 m) π p).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (hc.surjective_proj p))
  refine ⟨(covDerivL (𝓡 n) θ k s p).comp R.toContinuousLinearMap, fun w => ?_⟩
  have h1 : rawDeriv (𝓡 n) (𝓡 m) π p (R (rawDeriv (𝓡 n) (𝓡 m) π p w)) =
    rawDeriv (𝓡 n) (𝓡 m) π p w := LinearMap.congr_fun hR _
  have h2 := hc.covDeriv_eq_zero (by simp [hn]) (hs.mdifferentiableAt (by simp))
    (fun t => hsr t p) (v := w - R (rawDeriv (𝓡 n) (𝓡 m) π p w)) (by rw [map_sub, h1, sub_self])
  rw [← covDerivL_apply, map_sub, sub_eq_zero, covDerivL_apply] at h2
  exact h2

variable [T2Space M] [T2Space P]
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
  (hΩ : ∀ Z Z' : Π x : M, TangentSpace (𝓡 m) x,
    ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
    ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => Ω x (Z x) (Z' x))
  (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0) {k : ℕ} {s : P → ℂ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s)
  (hsr : ∀ t p, s (r t p) * Complex.exp (k * t * Complex.I) = s p)

include hΩ hnd hs hsr

/-- The second order term, with lifts of Hamiltonian fields, read in a local section. -/
theorem exists_chartFields {ι : Type*} [Fintype ι] {a : ι → ι → M → ℂ}
    (ha : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (a i j)) {H : ι → M → ℝ}
    (hH : ∀ i, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (H i)) {W : ι → P → EuclideanSpace ℝ (Fin n)} {m₀ : M}
    {σ : EuclideanSpace ℝ (Fin m) → P} {x₀ : EuclideanSpace ℝ (Fin m)}
    (h : IsLocalSection (EuclideanSpace ℝ (Fin n)) π (chartAt _ m₀) σ x₀)
    (hW : ∀ᶠ q in 𝓝 (σ x₀), ∀ i v, Ω (π q) (rawDeriv (𝓡 n) (𝓡 m) π q (W i q)) v =
      rawDeriv (𝓡 m) 𝓘(ℝ) (H i) (π q) v) :
    ∃ X : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      (∀ i j, DifferentiableAt ℝ (fun x => a i j ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm x) *
        frameCov (pullForm θ σ) k (s ∘ σ) x (X j x)) x₀) ∧
      (∀ i, ContDiffAt ℝ 2 (fun x => H i ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm x)) x₀) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ i v, (Ω ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm x)).bilinearComp
          (rawDeriv (𝓡 m) (𝓡 m) (chartAt _ m₀).symm x)
          (rawDeriv (𝓡 m) (𝓡 m) (chartAt _ m₀).symm x) (X i x) v =
        fderiv ℝ (fun x => H i ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm x)) x v) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ i, X i x = rawDeriv (𝓡 m) (𝓡 m) (chartAt (EuclideanSpace ℝ (Fin m)) m₀)
        ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm x)
          (rawDeriv (𝓡 n) (𝓡 m) π (σ x) (W i (σ x)))) ∧
      ∀ i j, covDeriv (𝓡 n) θ k (fun q => a i j (π q) * covDeriv (𝓡 n) θ k s q (W j q)) (σ x₀)
        (W i (σ x₀)) = frameCov (pullForm θ σ) k (fun x =>
          a i j ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm x) *
            frameCov (pullForm θ σ) k (s ∘ σ) x (X j x)) x₀ (X i x₀) := by
  obtain ⟨X, hX, hXΩ⟩ : ∃ X : ι → M → EuclideanSpace ℝ (Fin m),
      (∀ i, ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 m) M)) ∧
        ∀ i x v, Ω x (X i x) v = rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v := by
    choose X hX hXΩ using fun i => exists_representingField (I := 𝓡 m) (B := Ω) hΩ hnd
      (α := fun x => rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x) fun Z hZ => contMDiff_mfderiv_apply (hH i) hZ
    exact ⟨X, hX, hXΩ⟩
  set c := chartAt (EuclideanSpace ℝ (Fin m)) m₀
  have hci : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hct : ∀ᶠ x in 𝓝 x₀, x ∈ c.target := c.open_target.mem_nhds h.mem_target
  have hσ : ContinuousAt σ x₀ := h.contMDiffAt.self_of_nhds.continuousAt
  have hWX : ∀ᶠ q in 𝓝 (σ x₀), ∀ i, rawDeriv (𝓡 n) (𝓡 m) π q (W i q) = X i (π q) := by
    filter_upwards [hW] with q hq i
    refine sub_eq_zero.1 (hnd (π q) _ fun w => ?_)
    rw [map_sub, sub_apply, hq, hXΩ, sub_self]
  have key := fun i j => covDeriv_covDeriv_eq hc hn hs hsr (ha i j) (hX j) h
    (hWX.mono fun q hq => hq j)
  refine ⟨fun i => chartField c (X i), fun i j => (key i j).1, fun i => ?_, ?_, ?_, fun i j =>
    (key i j).2 _ _ ?_⟩
  · exact (((hH i).contMDiffAt.comp x₀ (hci.contMDiffAt
      (c.open_target.mem_nhds h.mem_target))).contDiffAt).of_le ENat.LEInfty.out
  · filter_upwards [hct] with x hxt i v
    rw [fderiv_comp_symm_apply (f := H i) hci ((hH i).mdifferentiableAt (by simp)) hxt, ← hXΩ,
      ContinuousLinearMap.bilinearComp_apply, rawDeriv_chartField hxt]
  · filter_upwards [hσ.eventually hWX, h.proj] with x hx hp i
    rw [hx, hp]
    rfl
  · rw [hWX.self_of_nhds, h.proj.self_of_nhds]
    exact (rawDeriv_chartField h.mem_target (X i)).symm

/-- **The second order term depends only on the bivector**: two combinations of lifts of
Hamiltonian fields that decompose one bivector near a point give the same second derivative. -/
theorem sum_covDeriv_eq (hskew : ∀ x v w, Ω x v w = -Ω x w v) {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] {p : P}
    {a : ι → ι → M → ℂ} (ha : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (a i j))
    {H : ι → M → ℝ} (hH : ∀ i, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (H i)) {W : ι → P → EuclideanSpace ℝ (Fin n)}
    (hW : ∀ᶠ q in 𝓝 p, ∀ i v, Ω (π q) (rawDeriv (𝓡 n) (𝓡 m) π q (W i q)) v =
      rawDeriv (𝓡 m) 𝓘(ℝ) (H i) (π q) v)
    {a' : ι' → ι' → M → ℂ} (ha' : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (a' i j))
    {H' : ι' → M → ℝ} (hH' : ∀ i, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (H' i))
    {W' : ι' → P → EuclideanSpace ℝ (Fin n)}
    (hW' : ∀ᶠ q in 𝓝 p, ∀ i v, Ω (π q) (rawDeriv (𝓡 n) (𝓡 m) π q (W' i q)) v =
      rawDeriv (𝓡 m) 𝓘(ℝ) (H' i) (π q) v)
    (hT : ∀ᶠ q in 𝓝 p, ∀ α β : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ,
      ∑ i, ∑ j, a i j (π q) * α (rawDeriv (𝓡 n) (𝓡 m) π q (W i q)) *
          β (rawDeriv (𝓡 n) (𝓡 m) π q (W j q)) =
        ∑ i, ∑ j, a' i j (π q) * α (rawDeriv (𝓡 n) (𝓡 m) π q (W' i q)) *
          β (rawDeriv (𝓡 n) (𝓡 m) π q (W' j q))) :
    ∑ i, ∑ j, covDeriv (𝓡 n) θ k (fun q => a i j (π q) * covDeriv (𝓡 n) θ k s q (W j q)) p
        (W i p) =
      ∑ i, ∑ j, covDeriv (𝓡 n) θ k (fun q => a' i j (π q) * covDeriv (𝓡 n) θ k s q (W' j q)) p
        (W' i p) := by
  obtain ⟨m₀, x₀, σ, rfl, h⟩ : ∃ (m₀ : M) (x₀ : EuclideanSpace ℝ (Fin m))
      (σ : EuclideanSpace ℝ (Fin m) → P), σ x₀ = p ∧
        IsLocalSection (EuclideanSpace ℝ (Fin n)) π (chartAt _ m₀) σ x₀ := by
    obtain ⟨σ, hσp, h⟩ := exists_isLocalSection hc.contMDiff_proj (hc.surjective_proj p)
    exact ⟨_, _, σ, hσp, h⟩
  obtain ⟨X, hd, hh, hX, hXW, hv⟩ := exists_chartFields hc hn hΩ hnd hs hsr ha hH h hW
  obtain ⟨X', hd', hh', hX', hXW', hv'⟩ := exists_chartFields hc hn hΩ hnd hs hsr ha' hH' h hW'
  simp only [hv, hv']
  set c := chartAt (EuclideanSpace ℝ (Fin m)) m₀
  have hcc : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c c.source := contMDiffOn_chart
  have hci : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hσ : ContinuousAt σ x₀ := h.contMDiffAt.self_of_nhds.continuousAt
  refine sum_frameCov_eq (pullForm θ σ) k (fun v hv => ?_) (fun v w => hskew _ _ _) hd hh hX hd' hh'
    hX' ?_
  · have h1 : rawDeriv (𝓡 m) (𝓡 m) c.symm x₀ v = 0 := hnd _ _ fun w => by
      have h2 := hv (rawDeriv (𝓡 m) (𝓡 m) c (c.symm x₀) w)
      have h3 := rawDeriv_symm_chart hcc hci (c.map_target h.mem_target) w
      rw [c.right_inv h.mem_target] at h3
      rwa [ContinuousLinearMap.bilinearComp_apply, h3] at h2
    rw [← rawDeriv_chart_symm hcc hci h.mem_target v, h1, map_zero]
  · filter_upwards [hσ.eventually hT, h.proj, hXW, hXW'] with x hx hp hxX hxX' α β
    have h1 := hx (α.comp (rawDeriv (𝓡 m) (𝓡 m) c (c.symm x)))
      (β.comp (rawDeriv (𝓡 m) (𝓡 m) c (c.symm x)))
    simpa only [ContinuousLinearMap.comp_apply, ← hxX, ← hxX', hp] using h1

end FurtherNotions.HitchinFormula

end
