/-
Regular zeros of maps between curve bundles, in frames.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Orbibundle
import Canon.Lemmas.GromovWitten.LocalDegree.Frames

/-!
# Regular zeros in frames

A map between the total spaces of two curve bundles has a regular zero at a vector if in the frames
of the bundles over the chart at its curve it has there a zero of degree one.

## Main results

* `GromovWitten.CurveBundle.isRegularZero_of_frame`.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n d r : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {w : Fin r → ℕ}

/-- The averaged change of frames and its inverse are continuous near the centre. -/
theorem eventually_continuousAt_average (V : CurveBundle g n w) (X : CurveChart c) :
    ∀ᶠ u in 𝓝 (0 : Fin d → ℂ), ContinuousAt (V.average X) u ∧
      ContinuousAt (fun u => (V.average X u).inverse) u := by
  have hc : ∀ᶠ u in 𝓝 (0 : Fin d → ℂ), ContinuousAt (V.average X) u :=
    (eventually_eventually_nhds.2 (V.average_domain_mem_nhds X)).mono fun u hu =>
      (V.continuousOn_average X).continuousAt hu
  have he : ∀ᶠ u in 𝓝 (0 : Fin d → ℂ),
      V.average X u ∈ range ((↑) : ((Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ)) → _) := by
    refine hc.self_of_nhds.eventually ?_
    rw [average_zero]
    exact ContinuousLinearEquiv.nhds (.refl ℂ (Fin r → ℂ))
  filter_upwards [hc, he] with u hu ⟨A, hA⟩
  refine ⟨hu, ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ hu⟩
  rw [← hA]
  exact (contDiffAt_map_inverse (𝕜 := ℂ) (n := 0) A).continuousAt

/-- A map that has a zero of degree one in the frames has one in linear charts of the bundles. -/
theorem exists_hasDegreeOneAt_of_frame {s : ℕ} {w' : Fin s → ℕ} (V : CurveBundle g n w)
    (W : CurveBundle g n w') (X : CurveChart c) {E : OrbibundleChart (Total.proj : V.Total → _) c r}
    (hE : ∀ u ∈ E.source, u ∈ V.chartBase X ∧ ∃ A : (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ),
      A = V.average X u ∧ ∀ y, E.toFun (u, y) = V.ofChart X (u, A.symm y))
    {F : OrbibundleChart (Total.proj : W.Total → _) c s}
    (hF : ∀ u ∈ F.source, u ∈ W.chartBase X ∧ ∃ A : (Fin s → ℂ) ≃L[ℂ] (Fin s → ℂ),
      A = W.average X u ∧ ∀ y, F.toFun (u, y) = W.ofChart X (u, A.symm y))
    {Ψ : V.Total → W.Total} {L : (Fin d → ℂ) × (Fin r → ℂ) → Fin s → ℂ} {y : Fin r → ℂ}
    (hL : ∀ᶠ q in 𝓝 (0, y), ContinuousAt L q) (h : HasDegreeOneAt L (0, y))
    (hΨ : ∀ᶠ q in 𝓝 (0, y), Ψ (V.ofChart X q) = W.ofChart X (q.1, L q)) :
    E.toFun (0, y) = V.ofChart X (0, y) ∧
      ∃ (N : Set ((Fin d → ℂ) × (Fin r → ℂ))) (L' : (Fin d → ℂ) × (Fin r → ℂ) → Fin s → ℂ),
        IsOpen N ∧ (0, y) ∈ N ∧ N ⊆ (E.source ∩ F.source) ×ˢ univ ∧ ContinuousOn L' N ∧
          HasDegreeOneAt L' (0, y) ∧ ∀ q ∈ N, Ψ (E.toFun q) = F.toFun (q.1, L' q) := by
  obtain ⟨A, hA⟩ : ∃ A : (Fin d → ℂ) → (Fin r → ℂ) →L[ℂ] (Fin r → ℂ),
      A = fun u => (V.average X u).inverse := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin d → ℂ) → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ), B = W.average X := ⟨_, rfl⟩
  have hE' : ∀ u ∈ E.source, ∀ z, E.toFun (u, z) = V.ofChart X (u, A u z) := fun u hu z => by
    obtain ⟨-, A', hA', h'⟩ := hE u hu
    simp only [h', hA, ← hA', ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
  have hF' : ∀ u ∈ F.source, ∀ z, F.toFun (u, B u z) = W.ofChart X (u, z) := fun u hu z => by
    obtain ⟨-, B', hB', h'⟩ := hF u hu
    rw [h', hB, ← hB', ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hA₀ : A 0 = (ContinuousLinearEquiv.refl ℂ (Fin r → ℂ) : (Fin r → ℂ) →L[ℂ] Fin r → ℂ) := by
    rw [hA]
    show (V.average X 0).inverse = _
    rw [average_zero]
    exact ContinuousLinearMap.inverse_equiv (.refl ℂ (Fin r → ℂ))
  have hfst : Tendsto Prod.fst (𝓝 ((0 : Fin d → ℂ), y)) (𝓝 0) := continuous_fst.tendsto _
  have hAc : ∀ᶠ u in 𝓝 0, ContinuousAt A u :=
    hA ▸ (V.eventually_continuousAt_average X).mono fun u hu => hu.2
  have hBc : ∀ᶠ u in 𝓝 0, ContinuousAt B u :=
    hB ▸ (W.eventually_continuousAt_average X).mono fun u hu => hu.1
  -- the change of frames of the source
  obtain ⟨S, hSdef⟩ : ∃ S : (Fin d → ℂ) × (Fin r → ℂ) → (Fin d → ℂ) × (Fin r → ℂ),
      S = fun q => (q.1, A q.1 q.2) := ⟨_, rfl⟩
  have hS : ∀ᶠ q in 𝓝 (0, y), ContinuousAt S q := hSdef ▸ (hfst.eventually hAc).mono fun q hq =>
    continuousAt_fst.prodMk ((hq.comp continuousAt_fst).clm_apply continuousAt_snd)
  have hS₀ : S (0, y) = (0, y) := by simp [hSdef, hA₀]
  have hSt : Tendsto S (𝓝 (0, y)) (𝓝 (0, y)) := by
    have := hS.self_of_nhds.tendsto
    rwa [hS₀] at this
  have hLS : ∀ᶠ q in 𝓝 (0, y), ContinuousAt (fun q => L (S q)) q := by
    filter_upwards [hS, hSt.eventually hL] with q h₁ h₂
    exact h₂.comp h₁
  have h₁ : HasDegreeOneAt (fun q => L (S q)) (0, y) := by
    rw [hSdef]
    exact HasDegreeOneAt.of_frame_source hAc hA₀ hL h
  have hBq : ∀ᶠ q in 𝓝 ((0 : Fin d → ℂ), y), ContinuousAt (fun q => B q.1) q :=
    (hfst.eventually hBc).mono fun q hq => hq.comp (f := Prod.fst) continuousAt_fst
  have h₂ : HasDegreeOneAt (fun q => B q.1 (L (S q))) (0, y) :=
    HasDegreeOneAt.of_frame_target (B := fun q => B q.1) (B₀ := .refl ℂ (Fin s → ℂ)) hBq
      (by rw [hB]; exact W.average_zero X) hLS h₁
  have hev : ∀ᶠ q in 𝓝 ((0 : Fin d → ℂ), y), (q.1 ∈ E.source ∧ q.1 ∈ F.source) ∧
      ContinuousAt (fun q => B q.1 (L (S q))) q ∧
        Ψ (E.toFun q) = F.toFun (q.1, B q.1 (L (S q))) := by
    filter_upwards [hfst.eventually (E.isOpen_source.mem_nhds E.zero_mem),
      hfst.eventually (F.isOpen_source.mem_nhds F.zero_mem), hBq, hLS, hSt.eventually hΨ]
      with q h₃ h₄ h₅ h₆ h₇
    refine ⟨⟨h₃, h₄⟩, h₅.clm_apply h₆, ?_⟩
    rw [show E.toFun q = V.ofChart X (S q) by rw [hSdef]; exact hE' _ h₃ q.2, h₇, hF' _ h₄,
      hSdef]
  obtain ⟨N, hN, hNo, hyN⟩ := _root_.mem_nhds_iff.1 hev
  refine ⟨?_, N, fun q => B q.1 (L (S q)), hNo, hyN, fun q hq => ⟨(hN hq).1, trivial⟩,
    fun q hq => (hN hq).2.1.continuousWithinAt, h₂, fun q hq => (hN hq).2.2⟩
  rw [hE' 0 E.zero_mem y, hA₀]
  rfl

/-- Every point of a curve bundle lies over the centre of a chart. -/
theorem exists_ofChart {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w)
    (hg : 2 < 2 * g + n) (x : V.Total) : ∃ b y, V.ofChart (curveChart hg b) (0, y) = x := by
  obtain ⟨C, u, rfl⟩ := Total.exists_mk x
  set K := curveChart hg (.mk C)
  obtain ⟨e, he⟩ := StableMappingClass.Moduli.mk_eq_mk_iff.1
    (((isOrbifoldAtlas_curveAtlas hg).apply_zero (.mk C)).symm.trans
      (K.apply_eq 0 (curveAtlas hg (.mk C)).zero_mem))
  exact ⟨.mk C, V.frame _ _ _ (V.map e he u), Total.mk_eq_mk_iff.2
    ⟨_, he.symm, by rw [LinearEquiv.symm_apply_apply, V.map_symm_map]⟩⟩

/-- **A zero of degree one in the frames is regular.** -/
theorem isRegularZero_of_frame {s : ℕ} {w' : Fin s → ℕ} (V : CurveBundle g n w)
    (W : CurveBundle g n w') (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (hg : 2 < 2 * g + n)
    (b : StableNodalCurve.Moduli g n) {Ψ : V.Total → W.Total}
    {L : (Fin (3 * g + n - 3) → ℂ) × (Fin r → ℂ) → Fin s → ℂ} {y : Fin r → ℂ}
    (hL : ∀ᶠ q in 𝓝 (0, y), ContinuousAt L q) (h : HasDegreeOneAt L (0, y))
    (hΨ : ∀ᶠ q in 𝓝 (0, y), Ψ (V.ofChart (curveChart hg b) q) =
      W.ofChart (curveChart hg b) (q.1, L q)) :
    (V.orbibundle hw hg).IsRegularZero (W.orbibundle hw' hg) Ψ
      (V.ofChart (curveChart hg b) (0, y)) := by
  have hb : (V.orbibundle hw hg).proj (V.ofChart (curveChart hg b) (0, y)) = b :=
    ((curveChart hg b).apply_eq 0 (curveAtlas hg b).zero_mem).symm.trans
      ((isOrbifoldAtlas_curveAtlas hg).apply_zero b)
  obtain ⟨h₁, N, L', h₂⟩ := exists_hasDegreeOneAt_of_frame V W (curveChart hg b)
    (V.exists_orbibundleChart (curveChart hg b)).choose_spec
    (W.exists_orbibundleChart (curveChart hg b)).choose_spec hL h hΨ
  suffices key : ∀ b', b' = b → ∃ (y' : Fin r → ℂ)
      (N : Set ((Fin (3 * g + n - 3) → ℂ) × (Fin r → ℂ)))
      (L' : (Fin (3 * g + n - 3) → ℂ) × (Fin r → ℂ) → Fin s → ℂ),
      ((V.orbibundle hw hg).chartAt b').toFun (0, y') = V.ofChart (curveChart hg b) (0, y) ∧
        IsOpen N ∧ (0, y') ∈ N ∧ N ⊆ (((V.orbibundle hw hg).chartAt b').source ∩
          ((W.orbibundle hw' hg).chartAt b').source) ×ˢ univ ∧
        ContinuousOn L' N ∧ HasDegreeOneAt L' (0, y') ∧
        ∀ q ∈ N, Ψ (((V.orbibundle hw hg).chartAt b').toFun q) =
          ((W.orbibundle hw' hg).chartAt b').toFun (q.1, L' q) from key _ hb
  rintro _ rfl
  exact ⟨y, N, L', h₁, h₂⟩

end GromovWitten.CurveBundle
