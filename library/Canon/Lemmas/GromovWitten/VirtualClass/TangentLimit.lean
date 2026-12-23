/-
Converging tangent vectors at the marks of converging curves.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.VectorLimit
import Canon.Lemmas.GromovWitten.RelativeTangent.DiscLimit

/-!
# Converging tangent vectors at a mark

Let stable curves converge, and with them discs round their marks with a given label.  Tangent
vectors at these marks converge exactly when their quotients by the velocities of the discs do so.
The labels of the other marks do not matter.

## Main results

* `GromovWitten.IsNearLimit.exists_isDiscLimit`: there are such discs, for a subsequence.
* `GromovWitten.tendsToVector_tangentBundle_iff`
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier} {i : Fin n}

/-- When curves converge there are converging discs round their marks, for a subsequence. -/
theorem IsNearLimit.exists_isDiscLimit (H : IsNearLimit C D h) (i : Fin n) :
    ∃ (φ : ℕ → ℕ) (P : ∀ k, ℂ → (D (φ k)).carrier) (Q : ℂ → C.carrier), StrictMono φ ∧
      IsDiscLimit (fun k => h (φ k)) (1 / 8) P Q ∧ (∀ k, P k 0 = (D (φ k)).mark i) ∧
        Q 0 = C.mark i := by
  obtain ⟨φ, E, F, hN, a, p, h', e, γ, hφ, -, H', he, hγ, -, hl⟩ := H.exists_model
  refine ⟨φ, _, _, hφ, (H'.isDiscLimit i).comp_iso (e := fun k => biholSymm (e k))
    (γ := biholSymm γ) hγ.symm hl, fun k => ?_, ?_⟩
  · exact (congrArg (e k).toEquiv.symm (familyPatch_zero F hN i _)).trans ((he k).symm.2 i).symm
  · exact (congrArg γ.toEquiv.symm (familyPatch_zero F hN i _)).trans (hγ.symm.2 i).symm

/-- The coordinate of a tangent vector in a model family. -/
theorem markFrame_eq_div {F : CoverDiscs C} (hN : ∃ f P r, F.Normalises f P r)
    (a : Fin F.paramDim → ℂ) (v : ℂ) :
    markFrame F hN i a v = v / curveDeriv (familyPatch F hN i a) 0 1 := by
  have h (u : ℂ) : curveDeriv (familyPatch F hN i a) 0 u =
      u * curveDeriv (familyPatch F hN i a) 0 1 := by
    simpa using (curveDeriv (familyPatch F hN i a) 0).map_smul u 1
  have h0 : curveDeriv (familyPatch F hN i a) 0 1 ≠ 0 := fun h0 => by
    have := curveDeriv_familyCoord hN i a 1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  rw [eq_div_iff h0, ← h]
  exact (markFrame F hN i a).symm_apply_apply v

/-- The derivative of a composite with an isomorphism. -/
private theorem curveDeriv_comp_iso {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {ρ : ℝ}
    {P : ℂ → X} (hP : IsDisc ρ P) (hρ : 0 < ρ) (e : Biholomorph X Y) (v : ℂ) :
    curveDeriv (e.toEquiv ∘ P) 0 v = curveDeriv e.toEquiv (P 0) (curveDeriv P 0 v) :=
  curveDeriv_comp_at (e.mdifferentiable_toFun _) (hP.mdifferentiableAt 0 (by simpa)) v

/-- **Tangent vectors at a mark converge** exactly when their quotients by the velocities of
converging discs do so. -/
theorem tendsToVector_tangentBundle_iff (H : IsNearLimit C D h) {ρ : ℝ}
    {P : ∀ k, ℂ → (D k).carrier} {Q : ℂ → C.carrier} (hP : IsDiscLimit h ρ P Q)
    (hP0 : ∀ᶠ k in atTop, P k 0 = (D k).mark i) (hQ0 : Q 0 = C.mark i) {x : ℕ → ℂ} {x₀ : ℂ} :
    (tangentBundle i).TendsToVector h (fun k => x k) x₀ ↔
      Tendsto (fun k => x k / curveDeriv (P k) 0 1) atTop (𝓝 (x₀ / curveDeriv Q 0 1)) := by
  -- the coordinate in a model family
  have key {E : StableNodalCurve g n} {F : CoverDiscs E} {hN : ∃ f P r, F.Normalises f P r}
      {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
      {h' : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
      (H' : IsModelLimit F hN a p h') {φ : ℕ → ℕ} (hφ : StrictMono φ)
      {e : ∀ k, Biholomorph (D (φ k)).carrier (F.curveFamily hN (p k)).carrier}
      (he : ∀ k, IsNodalIso _ _ (e k)) {γ : Biholomorph C.carrier (F.curveFamily hN a).carrier}
      (hγ : IsNodalIso _ _ γ)
      (hl : TendsToIsoBy (fun k => h (φ k)) h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) :
      Tendsto (fun k => markFrame F hN i (p k) (markDeriv i (e k) (x (φ k)))) atTop
        (𝓝 (markFrame F hN i a (markDeriv i γ x₀))) ↔
      Tendsto (fun k => x (φ k) / curveDeriv (P (φ k)) 0 1) atTop (𝓝 (x₀ / curveDeriv Q 0 1)) := by
    have hd {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
        [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {P : ℂ → X} (hP' : IsDisc ρ P)
        {y : X} (hy : P 0 = y) (e : Biholomorph X Y) (c : ℂ) (v : ℂ) :
        curveDeriv e.toEquiv y v / c =
          v / curveDeriv P 0 1 * (curveDeriv (e.toEquiv ∘ P) 0 1 / c) := by
      have h1 := hP'.curveDeriv_ne_zero hP.pos
      have h2 := (curveDeriv e.toEquiv (P 0)).map_smul (v / curveDeriv P 0 1) (curveDeriv P 0 1)
      rw [smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ h1] at h2
      rw [← hy, h2, curveDeriv_comp_iso hP' hP.pos, mul_div_assoc]
    have hr := ((hP.comp hφ).comp_iso hγ hl).tendsto_div H'.isNearLimit (H'.isDiscLimit i)
      ((hφ.tendsto_atTop.eventually hP0).mono fun k hk => by
        rw [familyPatch_zero, comp_apply, hk]
        exact ((he k).2 i).symm)
      (by rw [familyPatch_zero, comp_apply, hQ0]; exact (hγ.2 i).symm)
    have hr0 : curveDeriv (γ.toEquiv ∘ Q) 0 1 / curveDeriv (familyPatch F hN i a) 0 1 ≠ 0 :=
      div_ne_zero ((hP.isDisc_limit.comp_iso γ).curveDeriv_ne_zero hP.pos)
        ((H'.isDiscLimit i).isDisc_limit.curveDeriv_ne_zero (by norm_num))
    refine Iff.trans ?_ (tendsto_mul_iff_of_ne_zero hr hr0)
    rw [markFrame_eq_div]
    refine (tendsto_congr' ?_).trans (iff_of_eq (congrArg (Tendsto _ atTop <| 𝓝 ·)
      (hd hP.isDisc_limit hQ0 γ _ x₀)))
    filter_upwards [hφ.tendsto_atTop.eventually (hP0.and hP.isDisc)] with k hk
    rw [markFrame_eq_div]
    exact hd hk.2 hk.1 (e k) _ _
  refine ⟨fun hx => tendsto_of_subseq_tendsto fun ns hns => ?_,
    fun hx E F hN a _ p h' H' φ hφ e he γ hγ hl => tendsto_pi_nhds.2 fun _ =>
      (key H' hφ he hγ hl).2 (hx.comp hφ.tendsto_atTop)⟩
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, E, F, hN, a, p, h', e, γ, hφ, rfl, H', he, hγ, hl, -⟩ := (H.comp hnψ).exists_model
  exact ⟨fun k => ψ (φ k), (key H' (hnψ.comp hφ) he hγ hl).1 (tendsto_pi_nhds.1
    (hx E F hN 0 ((tangentBundle i).zero_mem_domain F hN) p h' H' _ (hnψ.comp hφ) e he γ hγ hl) ())⟩

end GromovWitten
