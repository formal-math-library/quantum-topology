/-
Homeomorphisms of surfaces made smooth at the centre of an arc.
-/
import Canon.Lemmas.Jordan.FixedLineGerm
import Canon.Lemmas.Links2.Proofs.MarkedSurface.SmoothPoints

/-!
# Homeomorphisms of surfaces made smooth at the centre of an arc

A homeomorphism of surfaces that carries the germ of a smooth arc at an inner point to the germ of a
smooth arc, with their parameters, becomes a local diffeomorphism at the point after an isotopy
which fixes the arc near the point.

## Main results

* `Published2.Links.SmoothPoints.exists_isotopic_isLocalDiffeomorphAt_arc`: one arc.
* `Published2.Links.SmoothPoints.exists_isotopic_forall_isLocalDiffeomorphAt_arc`: finitely many.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval ComplexConjugate

namespace Published2.Links.SmoothPoints

open Canon (IsIsotopicToIdRel)

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 2) W']
  [IsManifold (𝓡∂ 2) ∞ W']

/-- **A parameter along an arc.**  A smooth curve on a surface that moves at an inner point is, near
the point, the real axis of a smooth parameter. -/
theorem exists_partialDiffeomorph_eq_curve {α : ℝ → W} (hα : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ α)
    (hv : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) α 0 (1 : ℝ) ≠ 0) (h0 : (𝓡∂ 2).IsInteriorPoint (α 0)) :
    ∃ P : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ℂ W ∞, 0 ∈ P.source ∧ ∀ᶠ s : ℝ in 𝓝 0, P s = α s := by
  obtain ⟨Φ, hΦ⟩ := Canon.exists_planeDiffeomorph h0
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), α s ∈ Φ.source :=
    hα.continuous.continuousAt.eventually (Φ.open_source.mem_nhds hΦ)
  have ha : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (Φ ∘ α) s := hmem.mono fun s hs =>
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hs)).comp s (hα s)).contDiffAt
  set v : ℂ := deriv (Φ ∘ α) 0 with hvdef
  have hΦl : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Φ (α 0) := ⟨Φ, hΦ, fun _ _ => rfl⟩
  have hv0 : v ≠ 0 := fun h => hv <| by
    have h1 := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp (0 : ℝ)
      (hΦl.contMDiffAt.mdifferentiableAt (by simp)) ((hα 0).mdifferentiableAt (by simp)))
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Φ ∘ α) 0 (1 : ℝ) = v := by
      rw [mfderiv_eq_fderiv]
      rfl
    exact (hΦl.mfderivToContinuousLinearEquiv (by simp)).injective
      ((h1.symm.trans (h2.trans h)).trans (map_zero _).symm)
  have hd : HasDerivAt (Φ ∘ α) v 0 :=
    (ha.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  let Ψ : ℂ → ℂ := fun z => (Φ ∘ α) z.re + z.im • (Complex.I * v)
  have hΨ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ 0 := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [(Complex.continuous_re.tendsto' 0 0 rfl).eventually ha] with z hz
      exact ((hz.comp z Complex.reCLM.contDiff.contDiffAt).add
        (Complex.imCLM.contDiff.contDiffAt.smul contDiffAt_const)).contMDiffAt
    · have h1 : HasFDerivAt Ψ (ContinuousLinearMap.mul ℝ ℂ v) 0 := by
        have hre : HasFDerivAt ((Φ ∘ α) ∘ Complex.reCLM) _ (0 : ℂ) :=
          (show HasFDerivAt _ _ (Complex.reCLM 0) from hd.hasFDerivAt).comp _
            Complex.reCLM.hasFDerivAt
        refine (hre.add (Complex.imCLM.hasFDerivAt.smul_const (Complex.I * v))).congr_fderiv ?_
        ext z
        simp
        linear_combination v * Complex.re_add_im z
      rw [mfderiv_eq_fderiv, h1.fderiv]
      exact mulLeft_bijective₀ v hv0
  have hΨr : ∀ s : ℝ, Ψ s = Φ (α s) := fun s => by simp [Ψ]
  have hΨ0 : Ψ 0 ∈ Φ.target := by
    rw [← Complex.ofReal_zero, hΨr]
    exact Φ.map_source hΦ
  obtain ⟨P, hP, hPe⟩ :=
    IsLocalDiffeomorphAt.comp (n := ∞) _ _ hΨ ⟨Φ.symm, hΨ0, fun _ _ => rfl⟩
  refine ⟨P, hP, ?_⟩
  filter_upwards [hmem, (Complex.continuous_ofReal.tendsto' 0 0 rfl).eventually
    (P.open_source.mem_nhds hP)] with s hs hsP
  rw [← hPe hsP]
  show Φ.symm (Ψ s) = α s
  rw [hΨr]
  exact Φ.left_inv hs

/-- **Along an arc.**  A homeomorphism of surfaces that carries a smooth arc near an inner point to
a smooth arc becomes a local diffeomorphism at the point after an isotopy which fixes the arc near
the point and all points off a given neighbourhood. -/
theorem exists_isotopic_isLocalDiffeomorphAt_arc [T2Space W] [CompactSpace W] (b : W ≃ₜ W')
    {α : ℝ → W} {β : ℝ → W'} (hα : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ α)
    (hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ β) (hα1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) α 0 (1 : ℝ) ≠ 0)
    (hβ1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) β 0 (1 : ℝ) ≠ 0) (h0 : (𝓡∂ 2).IsInteriorPoint (α 0))
    (hb : ∀ᶠ s in 𝓝 0, b (α s) = β s) {U : Set W} (hU : U ∈ 𝓝 (α 0)) :
    ∃ (e : W ≃ₜ W) (ε : ℝ), 0 < ε ∧ IsIsotopicToIdRel (α '' Icc (-ε) ε ∪ Uᶜ) e ∧
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ e) (α 0) := by
  obtain ⟨P, hP, hPα⟩ := exists_partialDiffeomorph_eq_curve hα hα1 h0
  obtain ⟨P', hP', hPβ⟩ := exists_partialDiffeomorph_eq_curve hβ hβ1 (by
    rw [← hb.self_of_nhds]
    exact (Brouwer.isInteriorPoint_iff_of_isOpenEmbedding _ _ b.isOpenEmbedding _).2 h0)
  have hP0 : P 0 = α 0 := by simpa using hPα.self_of_nhds
  have hP'0 : P' 0 = β 0 := by simpa using hPβ.self_of_nhds
  -- the homeomorphism in the two parameters
  let E : OpenPartialHomeomorph W ℂ := P.toOpenPartialHomeomorph.symm
  let E' : OpenPartialHomeomorph ℂ W' := P'.toOpenPartialHomeomorph
  let Γ : OpenPartialHomeomorph ℂ ℂ := (E'.transHomeomorph b.symm).trans E
  have h0Γ : (0 : ℂ) ∈ Γ.source := ⟨hP', by
    show b.symm (P' 0) ∈ P.target
    rw [hP'0, ← hb.self_of_nhds, b.symm_apply_apply, ← hP0]
    exact P.map_source hP⟩
  have hΓ : ∀ z ∈ Γ.source, P (Γ z) = b.symm (P' z) := fun z hz => P.right_inv hz.2
  have hof : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) :=
    Complex.continuous_ofReal.tendsto' 0 0 rfl
  have hΓr : ∀ᶠ x : ℝ in 𝓝 0, Γ x = x := by
    filter_upwards [hPα, hPβ, hb, hof.eventually (P.open_source.mem_nhds hP)] with x h1 h2 h3 h4
    show P.symm (b.symm (P' x)) = x
    rw [h2, ← h3, b.symm_apply_apply, ← h1]
    exact P.left_inv h4
  obtain ⟨ρ, hρ, hρs, hρr⟩ : ∃ ρ > 0, ball (0 : ℂ) ρ ⊆ Γ.source ∧ ∀ x : ℝ, |x| < ρ → Γ x = x := by
    obtain ⟨ρ₁, h₁, h₁'⟩ := Metric.mem_nhds_iff.1 (Γ.open_source.mem_nhds h0Γ)
    obtain ⟨ρ₂, h₂, h₂'⟩ := Metric.eventually_nhds_iff_ball.1 hΓr
    exact ⟨min ρ₁ ρ₂, lt_min h₁ h₂, (ball_subset_ball (min_le_left _ _)).trans h₁', fun x hx =>
      h₂' x (by simpa using hx.trans_le (min_le_right _ _))⟩
  obtain ⟨R, hR, hRs⟩ : ∃ R > 0, closedBall (0 : ℂ) R ⊆ P.source ∩ P ⁻¹' U := by
    refine Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (P.open_source.mem_nhds hP) ?_)
    exact ((P.contMDiffOn.contMDiffAt (P.open_source.mem_nhds hP)).continuousAt).preimage_mem_nhds
      (hP0 ▸ hU)
  obtain ⟨Φ, hΦ, hΦR, hΦr⟩ := Jordan.exists_homeomorph_extend_fixedLine hρ hR
    (Γ.continuousOn.mono hρs) (Γ.injOn.mono hρs) hρr
  obtain ⟨F, hF, hF0, hF1, hFR, hFl⟩ := BordismPresentation.Markings.exists_planeFamily Φ hΦR
  obtain ⟨h, hh, hh0, hfix, hform⟩ := MarkedSurface.exists_isotopy_of_chart E
    (isCompact_closedBall (0 : ℂ) R) (fun z hz => (hRs hz).1) (fun t => F t)
    (fun t => (F t).symm) hF (fun t => (F t).symm.continuous) (fun t => (F t).symm_apply_apply)
    (fun t => (F t).apply_symm_apply)
    (fun t z hz => hFR t z (le_of_lt (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)))) hF0
  have hhP : ∀ t, ∀ z ∈ P.source, h t (P z) = P (F t z) := fun t z hz => by
    rw [hform t _ (P.map_source hz)]
    exact congrArg (fun w => P (F t w)) (P.left_inv hz)
  obtain ⟨ε, hε, hε'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hPα.and (hof.eventually (P.open_source.mem_nhds hP)))
  refine ⟨h 1, ε, hε, .of_bijective (fun t => h t) hh (fun t => (h t).bijective)
    (fun x => by rw [hh0]; rfl) (fun x => rfl) fun t x hx => ?_, ?_⟩
  · rcases hx with ⟨s, hs, rfl⟩ | hx
    · obtain ⟨h1, h2⟩ := hε' (show s ∈ closedBall (0 : ℝ) ε by simpa [abs_le] using hs)
      rw [← h1, hhP t _ h2, hFl _ fun c _ => ?_]
      simpa using hΦr (c * s)
    · refine hfix t x ?_
      rintro ⟨z, hz, rfl⟩
      exact hx (hRs hz).2
  · obtain ⟨χ, hχ, hbχ⟩ : ∃ χ : ℂ → W', IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ 0 ∧
        ∀ᶠ z in 𝓝 0, b (P (Φ z)) = χ z := by
      have hs := Γ.open_source.mem_nhds h0Γ
      rcases hΦ with hΦ | hΦ
      · refine ⟨P', ⟨P', hP', fun _ _ => rfl⟩, ?_⟩
        filter_upwards [hΦ, hs] with z h1 h2
        rw [h1, hΓ z h2, b.apply_symm_apply]
      · have hc0 : Complex.conjCLE 0 ∈ P'.source := by rwa [map_zero]
        refine ⟨P' ∘ Complex.conjCLE, IsLocalDiffeomorphAt.comp _ _
          (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph 0) ⟨P', hc0, fun _ _ => rfl⟩, ?_⟩
        filter_upwards [hΦ, (Complex.continuous_conj.tendsto' 0 0 (map_zero _)).eventually hs]
          with z h1 h2
        rw [h1, hΓ _ h2, b.apply_symm_apply]
        rfl
    have hPt : α 0 ∈ P.target := hP0 ▸ P.map_source hP
    have hPs : P.symm (α 0) = 0 := by
      rw [← hP0]
      exact P.left_inv hP
    refine (IsLocalDiffeomorphAt.comp (n := ∞) _ _ ⟨P.symm, hPt, fun _ _ => rfl⟩
      (hPs.symm ▸ hχ)).congr_of_eventuallyEq ?_
    have hc : Tendsto P.symm (𝓝 (α 0)) (𝓝 0) := by
      rw [← hPs]
      exact (P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds hPt)).continuousAt
    filter_upwards [P.open_target.mem_nhds hPt, hc.eventually hbχ] with x h1 h2
    show b (h 1 x) = χ (P.symm x)
    rw [← h2, ← hF1]
    exact congrArg b ((congrArg (h 1) (P.right_inv h1)).symm.trans (hhP 1 _ (P.map_target h1)))

/-- **Finitely many arcs.**  A homeomorphism of surfaces that carries finitely many smooth arcs near
inner points to smooth arcs becomes a local diffeomorphism at these points after an isotopy which
fixes the arcs near the points and a given closed set without the points. -/
theorem exists_isotopic_forall_isLocalDiffeomorphAt_arc [T2Space W] [CompactSpace W] {ι : Type*}
    [Finite ι] (b : W ≃ₜ W') {α : ι → ℝ → W} {β : ι → ℝ → W'}
    (hα : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α i)) (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (β i))
    (hα1 : ∀ i, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α i) 0 (1 : ℝ) ≠ 0)
    (hβ1 : ∀ i, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (β i) 0 (1 : ℝ) ≠ 0)
    (h0 : ∀ i, (𝓡∂ 2).IsInteriorPoint (α i 0)) (hinj : Injective fun i => α i 0)
    (hb : ∀ i, ∀ᶠ s in 𝓝 0, b (α i s) = β i s) {N : Set W} (hN : IsClosed N)
    (hαN : ∀ i, α i 0 ∉ N) :
    ∃ (e : W ≃ₜ W) (ε : ℝ), 0 < ε ∧ IsIsotopicToIdRel ((⋃ i, α i '' Icc (-ε) ε) ∪ N) e ∧
      ∀ i, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ e) (α i 0) := by
  classical
  have := Fintype.ofFinite ι
  have hIcc : ∀ {a c : ℝ}, a ≤ c → Icc (-a) a ⊆ Icc (-c) c := fun h =>
    Icc_subset_Icc (neg_le_neg h) h
  suffices H : ∀ s : Finset ι, ∃ (e : W ≃ₜ W) (ε : ℝ), 0 < ε ∧
      IsIsotopicToIdRel ((⋃ i, α i '' Icc (-ε) ε) ∪ N) e ∧
      ∀ i ∈ s, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ e) (α i 0) by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl W, 1, one_pos, Canon.isIsotopicToIdRel_refl _, by simp⟩
  | insert j s hj ih =>
    obtain ⟨e, ε, hε, he, hes⟩ := ih
    -- a neighbourhood of the point off the others and the closed set
    have hcl : IsClosed ((fun i => α i 0) '' {j}ᶜ ∪ N) :=
      ((toFinite _).image _).isClosed.union hN
    obtain ⟨C, ⟨hCj, hCc⟩, hC⟩ := (closed_nhds_basis (α j 0)).mem_iff.1
      (hcl.isOpen_compl.mem_nhds fun h => h.elim
        (fun ⟨i, hi, hij⟩ => hi (hinj hij)) (hαN j))
    have hi : ∀ i, i ≠ j → ∀ᶠ t in 𝓝 0, α i t ∉ C := fun i hij =>
      (hα i).continuous.continuousAt.eventually (hCc.isOpen_compl.mem_nhds fun h =>
        hC h (.inl ⟨i, hij, rfl⟩))
    obtain ⟨ε₂, hε₂, h₂⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      (eventually_all.2 fun i : {i // i ≠ j} => hi i i.2)
    obtain ⟨e', ε₁, hε₁, he', hej⟩ := exists_isotopic_isLocalDiffeomorphAt_arc (e.trans b) (hα j)
      (hβ j) (hα1 j) (hβ1 j) (h0 j) (by
        filter_upwards [hb j, Icc_mem_nhds (neg_lt_zero.2 hε) hε] with t ht ht'
        rw [← ht]
        exact congrArg b (apply_eq_of_isIsotopicToIdRel he
          (.inl (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht'⟩)))) hCj
    refine ⟨e'.trans e, min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), (he'.mono ?_).trans
      (he.mono (union_subset_union_left _ (iUnion_mono fun i => image_mono
        (hIcc (min_le_left _ _))))), fun i his => ?_⟩
    · rintro x (hx | hx)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
        by_cases hij : i = j
        · subst hij
          exact .inl (mem_image_of_mem _ (hIcc ((min_le_right _ _).trans (min_le_left _ _)) ht))
        · refine .inr (h₂ ?_ ⟨i, hij⟩)
          simpa [abs_le] using hIcc ((min_le_right _ _).trans (min_le_right _ _)) ht
      · exact .inr fun h => hC h (.inr hx)
    · by_cases hij : i = j
      · exact hij ▸ hej
      · refine (hes i ((Finset.mem_insert.1 his).resolve_left hij)).congr_of_eventuallyEq ?_
        filter_upwards [hCc.isOpen_compl.mem_nhds fun h => hC h (.inl ⟨i, hij, rfl⟩)] with x hx
        exact congrArg (b ∘ e) (apply_eq_of_isIsotopicToIdRel he' (.inr hx))

end Published2.Links.SmoothPoints
