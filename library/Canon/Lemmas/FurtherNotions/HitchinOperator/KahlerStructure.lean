/-
Kähler structures from Kähler forms and holomorphic charts.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.SmoothField
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KahlerForm
import Canon.Lemmas.FurtherNotions.HitchinOperator.ChartConnection

/-!
# Kähler structures

A manifold with a Kähler form and holomorphic charts is a Kähler manifold.

## Main results

* `FurtherNotions.HitchinOperator.exists_kahlerStructure`.
-/

open Filter FurtherTheory.Faithful Disproofs VectorField
open scoped Manifold Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherNotions.HitchinOperator

/-- A multiple of a symplectic form. -/
theorem exists_smul_symplecticForm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (σ : SymplecticForm I M) {a : ℝ} (ha : a ≠ 0) :
    ∃ τ : SymplecticForm I M, ∀ x v, τ.toFun x v = a * σ.toFun x v := by
  have h1 : ∀ x, Manifold.localTwoForm I M (fun x => a • σ.toFun x) x =
      a • Manifold.localTwoForm I M σ.toFun x := fun x => rfl
  refine ⟨⟨fun x => a • σ.toFun x, fun x => ?_, fun x => ?_, fun x v hv => ?_⟩, fun x v => rfl⟩
  · rw [h1]
    exact (σ.contDiffWithinAt x).const_smul a
  · rw [h1]
    refine (extDerivWithin_smul a _ (I.uniqueDiffOn _ (Set.mem_range_self _))).trans ?_
    exact (congrArg (a • ·) (σ.closed x)).trans (smul_zero a)
  · exact σ.nondegenerate x v fun w => (mul_eq_zero.1 (hv w)).resolve_left ha

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M] {c : OpenPartialHomeomorph M (Fin r → ℂ)}
  {J : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x}

/-- **A complex structure with holomorphic charts is smooth.** -/
theorem contMDiffAt_complexStructure (hc : IsHolomorphicChart (𝓡 m) (fun x => J x) c) {x : M}
    (hx : x ∈ c.source) {X : Π x : M, TangentSpace (𝓡 m) x}
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) :
    ContMDiffAt (𝓡 m) (𝓡 m).tangent ∞
      (fun x => (⟨x, J x (X x)⟩ : TangentBundle (𝓡 m) M)) x := by
  obtain ⟨ζ, hζ, hζc⟩ := exists_contMDiff_eventuallyEq_of_eventually (I := 𝓡 m) (f := c) (x := x)
    (by
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      exact (contMDiffOn_chart hc).contMDiffAt (c.open_source.mem_nhds hy))
  have hD : ∀ᶠ y in 𝓝 x, ∀ v, rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ζ y v =
      rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c y v := by
    filter_upwards [hζc.eventuallyEq_nhds] with y hy v
    exact congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] Fin r → ℂ => L v) hy.mfderiv_eq
  let P : Fin r × Bool → (Fin r → ℂ) →L[ℝ] ℝ := fun i =>
    (bif i.2 then Complex.reCLM else Complex.imCLM) ∘L ContinuousLinearMap.proj i.1
  refine contMDiffAt_field_of_forms
    (α := fun i y => P i ∘L rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ζ y) (fun i Z hZ => ?_) (fun i => ?_)
      fun v hv => ?_
  · exact (P i).contDiff.contMDiff.comp (contMDiff_mfderiv_apply hζ hZ)
  · have h1 : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun y =>
        P i (mulI (Fin r) (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ζ y (X y))) :=
      (P i ∘L mulI (Fin r)).contDiff.contMDiff.comp (contMDiff_mfderiv_apply hζ hX)
    refine h1.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hD, c.open_source.mem_nhds hx] with y hy hys
    refine congrArg (P i) ((hy _).trans ((hc.rawDeriv_J hys (X y)).trans ?_))
    exact congrArg (mulI (Fin r)) (hy _).symm
  · have h1 : rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c x v = 0 := (hD.self_of_nhds v).symm.trans
      (funext fun a => Complex.ext (hv (a, true)) (hv (a, false)))
    have h2 := rawDeriv_symm_chart (contMDiffOn_chart hc) hc.contMDiffOn_symm hx v
    rw [h1, map_zero] at h2
    exact h2.symm

/-- **A complex structure with holomorphic charts is integrable.** -/
theorem nijenhuis_eq_zero (hc : IsHolomorphicChart (𝓡 m) (fun x => J x) c)
    (hJ : ∀ X : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, J x (X x)⟩ : TangentBundle (𝓡 m) M))
    {x : M} (hx : x ∈ c.source) {X Y : Π x : M, TangentSpace (𝓡 m) x}
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
    (hY : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) :
    mlieBracket (𝓡 m) (fun y => J y (X y)) (fun y => J y (Y y)) x -
      J x (mlieBracket (𝓡 m) (fun y => J y (X y)) Y x) -
        J x (mlieBracket (𝓡 m) X (fun y => J y (Y y)) x) - mlieBracket (𝓡 m) X Y x = 0 := by
  have hcs := contMDiffOn_chart hc
  have hz := c.map_source hx
  let D : EuclideanSpace ℝ (Fin m) →L[ℝ] Fin r → ℂ := rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c x
  have hinj : Function.Injective D :=
    Function.LeftInverse.injective fun v => rawDeriv_symm_chart hcs hc.contMDiffOn_symm hx v
  have hb : ∀ {X Y : Π x : M, TangentSpace (𝓡 m) x},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) →
        D (mlieBracket (𝓡 m) X Y x) = fderiv ℝ (coordField c Y) (c x) (coordField c X (c x)) -
          fderiv ℝ (coordField c X) (c x) (coordField c Y (c x)) := fun hX hY =>
    (coordField_apply hx _).symm.trans (coordField_mlieBracket hcs hc.contMDiffOn_symm hX hY hz)
  have hI : ∀ {X : Π x : M, TangentSpace (𝓡 m) x},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
        coordField c (fun y => J y (X y)) (c x) = Complex.I • coordField c X (c x) ∧
          ∀ v, fderiv ℝ (coordField c fun y => J y (X y)) (c x) v =
            Complex.I • fderiv ℝ (coordField c X) (c x) v := fun {X} hX => by
    have h1 : coordField c (fun y => J y (X y)) =ᶠ[𝓝 (c x)] fun z =>
        Complex.I • coordField c X z :=
      eventually_of_mem (c.open_target.mem_nhds hz) fun z h => hc.rawDeriv_J (c.map_target h) _
    have h2 : DifferentiableAt ℝ (coordField c X) (c x) :=
      (contDiffAt_chart_field hcs hc.contMDiffOn_symm hX hz).differentiableAt (by simp)
    refine ⟨h1.self_of_nhds, fun v => ?_⟩
    rw [h1.fderiv_eq, fderiv_fun_const_smul h2]
    rfl
  have hDJ : ∀ v, D (J x v) = Complex.I • D v := fun v => hc.rawDeriv_J hx v
  refine hinj (Eq.trans ?_ (map_zero D).symm)
  refine (map_sub D _ _).trans ((congrArg (· - _) ((map_sub D _ _).trans (congrArg (· - _)
    (map_sub D _ _)))).trans ?_)
  rw [hDJ, hDJ, hb (hJ X hX) (hJ Y hY), hb (hJ X hX) hY, hb hX (hJ Y hY), hb hX hY]
  simp only [(hI hX).1, (hI hX).2, (hI hY).1, (hI hY).2, smul_sub, smul_smul, Complex.I_mul_I,
    neg_one_smul]
  abel

variable {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
  {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}

/-- **Kähler structures**: a Kähler form on a manifold with holomorphic charts. -/
theorem exists_kahlerStructure (h : IsKahlerForm (𝓡 m) (fun x => J x) Ω₀)
    (σ : SymplecticForm (𝓡 m) M) (hσ : ∀ x v w, σ.toFun x ![v, w] = Ω₀ x v w)
    (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
    (hJ : ∀ x, ∃ c : OpenPartialHomeomorph M (Fin r → ℂ), x ∈ c.source ∧
      IsHolomorphicChart (𝓡 m) (fun x => J x) c) :
    ∃ K : Manifold.KahlerStructure (𝓡 m) Ω, K.J = J := by
  obtain ⟨τ, hτ⟩ := exists_smul_symplecticForm σ Real.two_pi_pos.ne'
  have hs : ∀ X : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, J x (X x)⟩ : TangentBundle (𝓡 m) M) :=
    fun X hX x => by
      obtain ⟨c, hx, hc⟩ := hJ x
      exact contMDiffAt_complexStructure hc hx hX
  refine ⟨⟨J, hs, h.sq, τ, fun x v w => ?_, fun x v w => ?_, fun x v hv => ?_,
    fun X Y hX hY x => ?_⟩, rfl⟩
  · rw [hτ, hσ, hΩ]
  · rw [hΩ, hΩ]
    exact congrArg _ (h.map_J x v w)
  · rw [hΩ]
    exact mul_pos Real.two_pi_pos (h.pos x v hv)
  · obtain ⟨c, hx, hc⟩ := hJ x
    exact nijenhuis_eq_zero hc hs hx hX hY

end FurtherNotions.HitchinOperator

end
