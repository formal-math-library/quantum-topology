/-
Positive fields of directions along a curve of an oriented surface.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Positive
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Positive fields along a curve

A field along a curve is a map of the plane with the curve for middle line which is smooth near it
and positive on it.  In positive coordinates the convex combinations of two fields are fields, so
fields given near the two ends of a regular curve extend to one field along all of it.

## Main definitions and results

* `FurtherTheory.ColouredRelExists.IsField`: fields along a curve.
* `FurtherTheory.ColouredRelExists.IsField.glue`: two fields are blended inside one chart.
* `FurtherTheory.ColouredRelExists.exists_field`: the field with given ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F}

variable (o) in
/-- The map `Φ` is a **field along `γ` over `J`**: it has `γ` for middle line, is smooth near it
and positive on it. -/
structure IsField (γ : ℝ → F) (Φ : ℝ × ℝ → F) (J : Set ℝ) : Prop where
  /-- The middle line is the curve. -/
  core : ∀ s ∈ J, Φ (s, 0) = γ s
  /-- The map is smooth near the middle line. -/
  smooth : ∀ s ∈ J, ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ q
  /-- The map is positive on the middle line. -/
  positive : ∀ s ∈ J, stdPlane.PreservesAt o Φ (s, 0)

variable {γ : ℝ → F} {Φ Ψ : ℝ × ℝ → F} {J J' : Set ℝ}

/-- A field over fewer parameters. -/
theorem IsField.mono (h : IsField o γ Φ J) (hJ : J' ⊆ J) : IsField o γ Φ J' :=
  ⟨fun s hs => h.core s (hJ hs), fun s hs => h.smooth s (hJ hs),
    fun s hs => h.positive s (hJ hs)⟩

/-- A field along a curve is smooth on it. -/
theorem IsField.mdifferentiableAt (h : IsField o γ Φ J) {s : ℝ} (hs : s ∈ J) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ (s, 0) :=
  (h.smooth s hs).self_of_nhds.mdifferentiableAt (by simp)

omit [IsManifold (𝓡 2) ∞ F] in
/-- What is smooth near a point carries over to a map with the same germ. -/
theorem eventually_contMDiffAt_congr {q₀ : ℝ × ℝ} (h : Φ =ᶠ[𝓝 q₀] Ψ)
    (hΦ : ∀ᶠ q in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ q) :
    ∀ᶠ q in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ q := by
  filter_upwards [hΦ, eventually_eventually_nhds.2 h] with q hq hq'
  exact hq.congr_of_eventuallyEq (Filter.EventuallyEq.symm hq')

/-- A quarter turn of the plane. -/
def quarterTurn : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

omit [IsManifold (𝓡 2) ∞ F] in
/-- A regular curve is regular in coordinates. -/
theorem deriv_ne_zero_of_regular {ψ : OpenPartialHomeomorph F (ℝ × ℝ)}
    (hψ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ.symm ψ.target) {s : ℝ} (hs : γ s ∈ ψ.source)
    (hγc : ContinuousAt γ s) (hg : DifferentiableAt ℝ (fun u => ψ (γ u)) s)
    (hreg : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s ≠ 0) : deriv (fun u => ψ (γ u)) s ≠ 0 := by
  intro h0
  refine hreg ?_
  have hgd : HasFDerivAt (fun u => ψ (γ u)) (0 : ℝ →L[ℝ] ℝ × ℝ) s := by
    have := hg.hasDerivAt
    rw [h0] at this
    simpa using this.hasFDerivAt
  have hsym : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ.symm (ψ (γ s)) :=
    (hψ'.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hs))).mdifferentiableAt (by simp)
  have heq : γ =ᶠ[𝓝 s] ψ.symm ∘ fun u => ψ (γ u) := by
    filter_upwards [hγc.preimage_mem_nhds (ψ.open_source.mem_nhds hs)] with u hu
    exact (ψ.left_inv hu).symm
  rw [heq.mfderiv_eq, (hsym.hasMFDerivAt.comp s hgd.hasMFDerivAt).mfderiv]
  exact ContinuousLinearMap.comp_zero _

/-- In positive coordinates a regular curve has a field: straight across it. -/
theorem exists_chartField {ψ : OpenPartialHomeomorph F (ℝ × ℝ)}
    (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ.symm ψ.target)
    (hpos : ∀ z ∈ ψ.target, stdPlane.PreservesAt o ψ.symm z) {u v : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Ioo u v))
    (hreg : ∀ s ∈ Ioo u v, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s ≠ 0) (hin : MapsTo γ (Ioo u v) ψ.source) :
    ∃ Φ, IsField o γ Φ (Ioo u v) := by
  set g : ℝ → ℝ × ℝ := fun s => ψ (γ s)
  have hg : ContDiffOn ℝ ∞ g (Ioo u v) := contMDiffOn_iff_contDiffOn.1 (hψ.comp hγ hin)
  have hg' : ContDiffOn ℝ ∞ (deriv g) (Ioo u v) := hg.deriv_of_isOpen isOpen_Ioo (by simp)
  set A : ℝ × ℝ → ℝ × ℝ := fun q => g q.1 + q.2 • quarterTurn (deriv g q.1)
  have hA : ContDiffOn ℝ ∞ A (Ioo u v ×ˢ univ) :=
    (hg.comp contDiff_fst.contDiffOn fun q hq => hq.1).add (contDiff_snd.contDiffOn.smul
      (quarterTurn.contDiff.comp_contDiffOn (hg'.comp contDiff_fst.contDiffOn fun q hq => hq.1)))
  have hopen : IsOpen (Ioo u v ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hA0 : ∀ s, A (s, 0) = g s := fun s => by simp [A]
  have hnear : ∀ s ∈ Ioo u v, ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
      q ∈ Ioo u v ×ˢ univ ∧ A q ∈ ψ.target := fun s hs => by
    refine (hopen.eventually_mem ⟨hs, mem_univ _⟩).and
      ((hA.continuousOn.continuousAt (hopen.mem_nhds ⟨hs, mem_univ _⟩)).eventually_mem
        (ψ.open_target.mem_nhds ?_))
    rw [hA0]
    exact ψ.map_source (hin hs)
  have hsm : ∀ q ∈ Ioo u v ×ˢ univ, A q ∈ ψ.target →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => ψ.symm (A q)) q := fun q hq hq' =>
    (hψ'.contMDiffAt (ψ.open_target.mem_nhds hq')).comp q
      (hA.contDiffAt (hopen.mem_nhds hq)).contMDiffAt
  refine ⟨fun q => ψ.symm (A q), fun s hs => ?_, fun s hs => (hnear s hs).mono fun q hq =>
    hsm q hq.1 hq.2, fun s hs => ?_⟩
  · rw [hA0]
    exact ψ.left_inv (hin hs)
  have hcore : ψ.symm (A (s, 0)) ∈ ψ.source := by
    rw [hA0]
    exact ψ.map_target (ψ.map_source (hin hs))
  refine (preservesAt_iff_area_pos o hψ hψ' hpos (Φ := fun q => ψ.symm (A q)) hcore
    ((hsm _ ⟨hs, mem_univ _⟩ (by
      rw [hA0]; exact ψ.map_source (hin hs))).mdifferentiableAt (by simp))).2 ?_
  have hev : (ψ ∘ fun q => ψ.symm (A q)) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] A :=
    (hnear s hs).mono fun q hq => ψ.right_inv hq.2
  rw [hev.fderiv_eq]
  have hgd := ((hg.contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt (by simp)).hasDerivAt
  have hgd' := ((hg'.contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt (by simp)).hasDerivAt
  have h1 := (hgd.hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.1) ((s, 0) : ℝ × ℝ) hasFDerivAt_fst).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).smul
      ((quarterTurn.hasFDerivAt.comp_hasDerivAt s hgd').hasFDerivAt.comp
        (f := fun q : ℝ × ℝ => q.1) ((s, 0) : ℝ × ℝ) hasFDerivAt_fst))
  rw [(show HasFDerivAt A _ (s, 0) from h1).fderiv]
  have hne : deriv g s ≠ 0 := deriv_ne_zero_of_regular hψ' (hin hs)
    (hγ.continuousOn.continuousAt (Ioo_mem_nhds hs.1 hs.2)) hgd.differentiableAt (hreg s hs)
  simp [area, quarterTurn]
  rcases eq_or_ne (deriv g s).1 0 with h | h
  · have h2 : (deriv g s).2 ≠ 0 := fun h2 => hne (Prod.ext h h2)
    nlinarith [mul_self_pos.2 h2]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (deriv g s).2]

/-- **Blending.**  Two fields which overlap where the curve lies in one positive chart give a
field which is the first before the overlap and the second after it. -/
theorem IsField.glue {ψ : OpenPartialHomeomorph F (ℝ × ℝ)}
    (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ.symm ψ.target)
    (hpos : ∀ z ∈ ψ.target, stdPlane.PreservesAt o ψ.symm z) {A b c D : ℝ} (hbc : b < c)
    (hin : MapsTo γ (Icc b c) ψ.source) (hAb : A < b) (hcD : c < D)
    (hΦ : IsField o γ Φ (Ioo A c)) (hΨ : IsField o γ Ψ (Ioo b D)) :
    ∃ Ξ, IsField o γ Ξ (Ioo A D) ∧ (∀ q : ℝ × ℝ, q.1 ≤ b → Ξ q = Φ q) ∧
      ∀ q : ℝ × ℝ, c ≤ q.1 → Ξ q = Ψ q := by
  set b' := b + (c - b) / 3 with hb'
  set c' := c - (c - b) / 3 with hc'
  have hb'c' : 0 < c' - b' := by simp only [hb', hc']; linarith
  set χ : ℝ → ℝ := fun s => Real.smoothTransition ((s - b') / (c' - b')) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 : ∀ s, s ≤ b' → χ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hb'c'.le)
  have hχ1 : ∀ s, c' ≤ s → χ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hb'c']; linarith)
  set M : ℝ × ℝ → ℝ × ℝ := fun q => ψ (Φ q) + χ q.1 • (ψ (Ψ q) - ψ (Φ q))
  set Ξ : ℝ × ℝ → F := fun q =>
    if q.1 ∈ Ioo b c then ψ.symm (M q) else if q.1 ≤ b then Φ q else Ψ q
  have hleft : ∀ q : ℝ × ℝ, q.1 ≤ b → Ξ q = Φ q := fun q hq => by
    simp only [Ξ, mem_Ioo, if_neg (not_and_of_not_left _ (not_lt.2 hq)), if_pos hq]
  have hright : ∀ q : ℝ × ℝ, c ≤ q.1 → Ξ q = Ψ q := fun q hq => by
    simp only [Ξ, mem_Ioo, if_neg (not_and_of_not_right _ (not_lt.2 hq)),
      if_neg (not_le.2 (hbc.trans_le hq))]
  refine ⟨Ξ, ?_, hleft, hright⟩
  have hΦev : ∀ s ∈ Ioo A b', Φ =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] Ξ := by
    intro s hs
    have hsA : s ∈ Ioo A c := ⟨hs.1, hs.2.trans (by simp only [hb']; linarith)⟩
    rcases lt_or_ge s b with h1 | h1
    · filter_upwards [(continuous_fst.continuousAt (x := ((s, 0) : ℝ × ℝ))).preimage_mem_nhds
        (Iio_mem_nhds h1 : Iio b ∈ 𝓝 s)] with q hq
      exact (hleft q (le_of_lt hq)).symm
    · filter_upwards [(continuous_fst.continuousAt (x := ((s, 0) : ℝ × ℝ))).preimage_mem_nhds
          (Iio_mem_nhds hs.2 : Iio b' ∈ 𝓝 s),
        (hΦ.mdifferentiableAt hsA).continuousAt.preimage_mem_nhds
          (ψ.open_source.mem_nhds (hΦ.core s hsA ▸ hin ⟨h1, hsA.2.le⟩))] with q hq hq'
      rcases le_or_gt q.1 b with h2 | h2
      · exact (hleft q h2).symm
      · have h3 : q.1 ∈ Ioo b c :=
          ⟨h2, (show q.1 < b' from hq).trans (by simp only [hb']; linarith)⟩
        simp only [Ξ, if_pos h3, M, hχ0 q.1 (le_of_lt hq), zero_smul, add_zero]
        exact (ψ.left_inv hq').symm
  have hΨev : ∀ s ∈ Ioo c' D, Ψ =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] Ξ := by
    intro s hs
    have hsD : s ∈ Ioo b D := ⟨lt_trans (by simp only [hc']; linarith) hs.1, hs.2⟩
    rcases lt_or_ge c s with h1 | h1
    · filter_upwards [(continuous_fst.continuousAt (x := ((s, 0) : ℝ × ℝ))).preimage_mem_nhds
        (Ioi_mem_nhds h1 : Ioi c ∈ 𝓝 s)] with q hq
      exact (hright q (le_of_lt hq)).symm
    · filter_upwards [(continuous_fst.continuousAt (x := ((s, 0) : ℝ × ℝ))).preimage_mem_nhds
          (Ioi_mem_nhds hs.1 : Ioi c' ∈ 𝓝 s),
        (hΨ.mdifferentiableAt hsD).continuousAt.preimage_mem_nhds
          (ψ.open_source.mem_nhds (hΨ.core s hsD ▸ hin ⟨hsD.1.le, h1⟩))] with q hq hq'
      rcases le_or_gt c q.1 with h2 | h2
      · exact (hright q h2).symm
      · have h3 : q.1 ∈ Ioo b c :=
          ⟨lt_trans (by simp only [hc']; linarith) (show c' < q.1 from hq), h2⟩
        simp only [Ξ, if_pos h3, M, hχ1 q.1 (le_of_lt hq), one_smul, add_sub_cancel]
        exact (ψ.left_inv hq').symm
  have hmix : ∀ s ∈ Ioo b c, Ξ (s, 0) = γ s ∧
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ξ q) ∧
      stdPlane.PreservesAt o Ξ (s, 0) := by
    intro s hs
    have hs1 : s ∈ Ioo A c := ⟨hAb.trans hs.1, hs.2⟩
    have hs2 : s ∈ Ioo b D := ⟨hs.1, hs.2.trans hcD⟩
    have hsrc := hin (Ioo_subset_Icc_self hs)
    have hΦs : Φ (s, 0) ∈ ψ.source := (hΦ.core s hs1).symm ▸ hsrc
    have hΨs : Ψ (s, 0) ∈ ψ.source := (hΨ.core s hs2).symm ▸ hsrc
    have hM0 : M (s, 0) = ψ (γ s) := by simp [M, hΦ.core s hs1, hΨ.core s hs2]
    have hat : ∀ q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ q → Φ q ∈ ψ.source →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ q → Ψ q ∈ ψ.source → ContDiffAt ℝ ∞ M q := by
      intro q h1 h2 h3 h4
      have e1 : ContDiffAt ℝ ∞ (fun q => ψ (Φ q)) q := contMDiffAt_iff_contDiffAt.1
        ((hψ.contMDiffAt (ψ.open_source.mem_nhds h2)).comp q h1)
      have e2 : ContDiffAt ℝ ∞ (fun q => ψ (Ψ q)) q := contMDiffAt_iff_contDiffAt.1
        ((hψ.contMDiffAt (ψ.open_source.mem_nhds h4)).comp q h3)
      exact e1.add ((hχs.contDiffAt.comp q contDiffAt_fst).smul (e2.sub e1))
    have hMs := hat _ (hΦ.smooth s hs1).self_of_nhds hΦs (hΨ.smooth s hs2).self_of_nhds hΨs
    have hMt : M (s, 0) ∈ ψ.target := hM0 ▸ ψ.map_source hsrc
    have hev : Ξ =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => ψ.symm (M q) := by
      filter_upwards [(continuous_fst.continuousAt (x := ((s, 0) : ℝ × ℝ))).preimage_mem_nhds
        (Ioo_mem_nhds hs.1 hs.2 : Ioo b c ∈ 𝓝 s)] with q hq
      exact if_pos hq
    have hsm : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => ψ.symm (M q)) q := by
      filter_upwards [hΦ.smooth s hs1, hΨ.smooth s hs2,
        (hΦ.mdifferentiableAt hs1).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hΦs),
        (hΨ.mdifferentiableAt hs2).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hΨs),
        hMs.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds hMt)] with q h1 h2 h3 h4 h5
      exact (hψ'.contMDiffAt (ψ.open_target.mem_nhds h5)).comp q (hat q h1 h3 h2 h4).contMDiffAt
    have hcore : Ξ (s, 0) = γ s := by
      rw [hev.eq_of_nhds, hM0]
      exact ψ.left_inv hsrc
    have hΞsm := eventually_contMDiffAt_congr hev.symm hsm
    refine ⟨hcore, hΞsm, (preservesAt_iff_area_pos o hψ hψ' hpos
      (hcore.symm ▸ hsrc : Ξ (s, 0) ∈ ψ.source)
      (hΞsm.self_of_nhds.mdifferentiableAt (by simp))).2 ?_⟩
    have hev' : (ψ ∘ Ξ) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] M := by
      filter_upwards [hev, hMs.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds hMt)]
        with q h1 h2
      simp only [Function.comp_apply, h1]
      exact ψ.right_inv h2
    rw [hev'.fderiv_eq]
    have hP : HasFDerivAt (fun q => ψ (Φ q)) (fderiv ℝ (ψ ∘ Φ) (s, 0)) (s, 0) :=
      ((contMDiffAt_iff_contDiffAt.1 ((hψ.contMDiffAt (ψ.open_source.mem_nhds hΦs)).comp _
        (hΦ.smooth s hs1).self_of_nhds)).differentiableAt (by simp)).hasFDerivAt
    have hQ : HasFDerivAt (fun q => ψ (Ψ q)) (fderiv ℝ (ψ ∘ Ψ) (s, 0)) (s, 0) :=
      ((contMDiffAt_iff_contDiffAt.1 ((hψ.contMDiffAt (ψ.open_source.mem_nhds hΨs)).comp _
        (hΨ.smooth s hs2).self_of_nhds)).differentiableAt (by simp)).hasFDerivAt
    have hC : HasFDerivAt (fun q : ℝ × ℝ => χ q.1)
        ((fderiv ℝ χ s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, 0) :=
      (hχs.differentiable (by simp) s).hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.1)
        ((s, 0) : ℝ × ℝ) hasFDerivAt_fst
    rw [(show HasFDerivAt M _ (s, 0) from hP.add (hC.smul (hQ.sub hP))).fderiv]
    have hPpos := (preservesAt_iff_area_pos o hψ hψ' hpos hΦs (hΦ.mdifferentiableAt hs1)).1
      (hΦ.positive s hs1)
    have hQpos := (preservesAt_iff_area_pos o hψ hψ' hpos hΨs (hΨ.mdifferentiableAt hs2)).1
      (hΨ.positive s hs2)
    -- the two maps have the same velocity along the curve
    have hcol : fderiv ℝ (ψ ∘ Φ) (s, 0) (1, 0) = fderiv ℝ (ψ ∘ Ψ) (s, 0) (1, 0) := by
      have hline : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
      refine (HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((u, 0) : ℝ × ℝ)) s hP hline).unique
        ((HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((u, 0) : ℝ × ℝ)) s hQ
          hline).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      simp [hΦ.core u ⟨hAb.trans hu.1, hu.2⟩, hΨ.core u ⟨hu.1, hu.2.trans hcD⟩]
    have hχb : χ s ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    simp only [hΦ.core s hs1, hΨ.core s hs2, sub_self]
    simp only [area] at hPpos hQpos ⊢
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply, hcol,
      smul_zero, add_zero, sub_self, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    rw [hcol] at hPpos
    rcases eq_or_lt_of_le hχb.2 with h1 | h1 <;>
      nlinarith [mul_nonneg hχb.1 hQpos.le, mul_le_mul_of_nonneg_right hχb.2 hPpos.le]
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩ <;>
    by_cases h1 : s ∈ Ioo b c
  · exact (hmix s h1).1
  · rcases not_and_or.1 h1 with h2 | h2
    · rw [hleft _ (not_lt.1 h2)]
      exact hΦ.core s ⟨hs.1, (not_lt.1 h2).trans_lt hbc⟩
    · rw [hright _ (not_lt.1 h2)]
      exact hΨ.core s ⟨hbc.trans_le (not_lt.1 h2), hs.2⟩
  · exact (hmix s h1).2.1
  · rcases not_and_or.1 h1 with h2 | h2
    · exact eventually_contMDiffAt_congr (hΦev s ⟨hs.1, (not_lt.1 h2).trans_lt (by
        simp only [hb']; linarith)⟩) (hΦ.smooth s ⟨hs.1, (not_lt.1 h2).trans_lt hbc⟩)
    · exact eventually_contMDiffAt_congr (hΨev s ⟨lt_of_lt_of_le (by simp only [hc']; linarith)
        (not_lt.1 h2), hs.2⟩) (hΨ.smooth s ⟨hbc.trans_le (not_lt.1 h2), hs.2⟩)
  · exact (hmix s h1).2.2
  · rcases not_and_or.1 h1 with h2 | h2
    · exact (hΦ.positive s ⟨hs.1, (not_lt.1 h2).trans_lt hbc⟩).congr_of_eventuallyEq
        (hΦev s ⟨hs.1, (not_lt.1 h2).trans_lt (by simp only [hb']; linarith)⟩)
    · exact (hΨ.positive s ⟨hbc.trans_le (not_lt.1 h2), hs.2⟩).congr_of_eventuallyEq
        (hΨev s ⟨lt_of_lt_of_le (by simp only [hc']; linarith) (not_lt.1 h2), hs.2⟩)

/-- **The field with given ends.**  Fields near the two ends of a regular curve extend to a field
along the whole curve, which is unchanged near the ends. -/
theorem exists_field {A a₀ a₁ b₁ b₀ B : ℝ} (hA : A < a₀) (ha : a₀ < a₁) (hab : a₁ < b₁)
    (hb : b₁ < b₀) (hB : b₀ < B) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Ioo A B))
    (hreg : ∀ s ∈ Ioo A B, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s ≠ 0) {Φ₀ Φ₁ : ℝ × ℝ → F}
    (h₀ : IsField o γ Φ₀ (Ioo A a₁)) (h₁ : IsField o γ Φ₁ (Ioo b₁ B)) :
    ∃ Ξ, IsField o γ Ξ (Ioo A B) ∧ (∀ q : ℝ × ℝ, q.1 ≤ a₀ → Ξ q = Φ₀ q) ∧
      ∀ q : ℝ × ℝ, b₀ ≤ q.1 → Ξ q = Φ₁ q := by
  choose ψ hψp hψ hψ' hψpos using exists_positiveChart o
  obtain ⟨δ₀, hδ₀, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a₀) (b := b₀))
    (c := fun t : Icc a₀ b₀ => Ioo A B ∩ γ ⁻¹' (ψ (γ t)).source)
    (fun t => hγ.continuousOn.isOpen_inter_preimage isOpen_Ioo (ψ _).open_source)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, ⟨hA.trans_le ht.1, ht.2.trans_lt hB⟩, hψp _⟩
  set δ := min δ₀ (min (a₁ - a₀) (b₀ - b₁))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by linarith) (by linarith))
  have hδa : δ ≤ a₁ - a₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b₀ - b₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hchart : ∀ t ∈ Icc a₀ b₀, ∃ x, ∀ s, |s - t| < δ → s ∈ Ioo A B ∧ γ s ∈ (ψ x).source := by
    intro t ht
    obtain ⟨u, hu⟩ := hleb t ht
    exact ⟨γ u, fun s hs => hu (by
      rw [Metric.mem_ball, Real.dist_eq]; exact hs.trans_le (min_le_left _ _))⟩
  have hstep : ∀ n : ℕ, ∃ Ξ, IsField o γ Ξ (Ioo A (min (a₁ + n * (δ / 2)) (b₁ + δ / 2))) ∧
      ∀ q : ℝ × ℝ, q.1 ≤ a₀ → Ξ q = Φ₀ q := by
    intro n
    induction n with
    | zero => exact ⟨Φ₀, h₀.mono (Ioo_subset_Ioo_right (by simp)), fun q _ => rfl⟩
    | succ n ih =>
      obtain ⟨Ξ, hΞ, hΞ0⟩ := ih
      set c := min (a₁ + n * (δ / 2)) (b₁ + δ / 2)
      set d := min (a₁ + (n + 1 : ℕ) * (δ / 2)) (b₁ + δ / 2)
      have hn : (0 : ℝ) ≤ n * (δ / 2) := by positivity
      have hn1 : a₁ + ((n + 1 : ℕ) : ℝ) * (δ / 2) = a₁ + n * (δ / 2) + δ / 2 := by push_cast; ring
      have hc1 : a₁ ≤ c := le_min (by linarith) (by linarith)
      have hc2 : c ≤ b₁ + δ / 2 := min_le_right _ _
      have hcd : d ≤ c + δ / 2 := by
        rcases le_total (a₁ + n * (δ / 2)) (b₁ + δ / 2) with h | h
        · simp only [c, d, min_eq_left h]
          exact (min_le_left _ _).trans hn1.le
        · simp only [c, d, min_eq_right h]
          exact (min_le_right _ _).trans (by linarith)
      have hcd' : c ≤ d := min_le_min_right _ (by rw [hn1]; linarith)
      rcases hcd'.lt_or_eq with hlt | heq
      swap
      · exact ⟨Ξ, heq ▸ hΞ, hΞ0⟩
      obtain ⟨x, hx⟩ := hchart c ⟨by linarith, by linarith⟩
      have hsub : ∀ s ∈ Ioo (c - δ) (c + δ), s ∈ Ioo A B ∧ γ s ∈ (ψ x).source := fun s hs =>
        hx s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      obtain ⟨Ψ, hΨ⟩ := exists_chartField (o := o) (γ := γ) (hψ x) (hψ' x) (hψpos x)
        (hγ.mono fun s hs => (hsub s hs).1) (fun s hs => hreg s (hsub s hs).1)
        fun s hs => (hsub s hs).2
      obtain ⟨Ξ', hΞ', hΞ'0, -⟩ := hΞ.glue (hψ x) (hψ' x) (hψpos x) (b := c - δ / 2) (D := d)
        (by linarith) (fun s hs => (hsub s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2)
        (by linarith) hlt (hΨ.mono (Ioo_subset_Ioo (by linarith) (by linarith)))
      exact ⟨Ξ', hΞ', fun q hq => (hΞ'0 q (by linarith)).trans (hΞ0 q hq)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((b₁ + δ / 2 - a₁) / (δ / 2))
  rw [div_lt_iff₀ (half_pos hδ)] at hn
  obtain ⟨Ξ, hΞ, hΞ0⟩ := hstep n
  rw [min_eq_right (by linarith)] at hΞ
  obtain ⟨x, hx⟩ := hchart b₁ ⟨by linarith, by linarith⟩
  obtain ⟨Ξ', hΞ', hl, hr⟩ := hΞ.glue (hψ x) (hψ' x) (hψpos x) (b := b₁) (D := B)
    (by linarith) (fun s hs => (hx s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).2)
    (by linarith) (by linarith) h₁
  exact ⟨Ξ', hΞ', fun q hq => (hl q (by linarith)).trans (hΞ0 q hq),
    fun q hq => hr q (by linarith)⟩

end FurtherTheory.ColouredRelExists
