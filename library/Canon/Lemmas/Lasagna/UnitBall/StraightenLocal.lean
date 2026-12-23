/-
The straightening of a diagram near a point of its output link.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local straightening

Near a point of its output link the surface of a diagram is extended across the sphere by
Seeley's theorem and has the coordinates `(⟪τ, x⟫, ‖x‖²)`, where `τ` is the direction of the
link.  So there is a smooth retraction `P` onto the extended surface that keeps the norm, and the
map `x ↦ x + (‖P x‖ • R (P x / ‖P x‖) - P x)` is the identity on the sphere and sends the surface
to scaled points of the link.  A multiple of a function vanishing on the surface corrects its
differential on the framing.

* `Lasagna.Surface.exists_local_straightening`: the local map, on either side of the sphere.
* `Lasagna.Diagram.exists_local_straightening`: the local map for a diagram.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinate plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The vector of a tangent vector of the unit sphere is orthogonal to the point. -/
theorem inner_proj_sphereVec (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) :
    ⟪(v.proj : E4), sphereVec v⟫ = 0 := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
    (range_mvfderiv_subtypeVal (n := 3) v.proj ▸ ⟨_, rfl⟩)

/-- Over every point of a link there is a vector of its framing. -/
theorem SphereLink.exists_mem_framing (L : SphereLink) {p : sphere (0 : E4) 1}
    (hp : p ∈ L.carrier) : ∃ v ∈ L.framing, v.proj = p := by
  obtain ⟨n, K, ν, -, -, hνproj, -, htan, hfr⟩ := L.exists_parametrization'
  obtain ⟨w, hw, rfl⟩ := hp
  rw [htan] at hw
  obtain ⟨i, t, a, -, rfl⟩ := hw
  exact ⟨ν i t, hfr ▸ ⟨i, t, rfl⟩, hνproj i t⟩

/-- A map that fixes the points of the unit sphere near one of them fixes the tangent vectors
there. -/
theorem fderiv_eq_self_of_eventually_fix_sphere {g : E4 → E4} {x : E4}
    (hd : DifferentiableAt ℝ g x) (hfix : ∀ᶠ y in 𝓝 x, y ∈ sphere (0 : E4) 1 → g y = y)
    (hx : ‖x‖ = 1) {v : E4} (hv : ⟪x, v⟫ = 0) : fderiv ℝ g x v = v := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hsq : HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2) 0 0 := by
    simpa [hv] using hline.norm_sq
  have hnorm : HasDerivAt (fun t : ℝ => ‖x + t • v‖) 0 0 := by
    simpa using hsq.sqrt (by simp [hx])
  have hc : HasDerivAt (fun t : ℝ => ‖x + t • v‖⁻¹ • (x + t • v)) v 0 := by
    have h := (hnorm.inv (by simp [hx])).smul hline
    simpa [hx, Pi.smul_def', Pi.inv_apply] using h
  have h0 : ‖x + (0 : ℝ) • v‖⁻¹ • (x + (0 : ℝ) • v) = x := by simp [hx]
  have hlim : Tendsto (fun t : ℝ => ‖x + t • v‖⁻¹ • (x + t • v)) (𝓝 0) (𝓝 x) := by
    have h := hc.continuousAt.tendsto
    rwa [h0] at h
  have hne : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ≠ 0 :=
    (hline.continuousAt.eventually_ne (by
      rw [zero_smul, add_zero]
      exact norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)))
  have h1 : HasDerivAt (fun t : ℝ => g (‖x + t • v‖⁻¹ • (x + t • v))) (fderiv ℝ g x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h0.symm
  refine h1.unique (hc.congr_of_eventuallyEq ?_)
  filter_upwards [hlim.eventually hfix, hne] with t ht hne
  exact ht (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hne))

/-- **A surface near a point where it crosses the unit sphere in its boundary.**  The extended
surface `g` with the extended framing `n`, the point `a` of the plane and the coordinates
`(⟪τ, x⟫, ‖x‖²)` on it, inverse `χ`: near `q` the surface is where it has to be, the image of the
half plane, whose edge goes to the sphere, and the points of the sphere go to the link. -/
theorem Surface.exists_collarCoordinates {T : SphereLink} (M : Surface (𝓡 4) E4)
    (hX : M.Crosses Ball.standard T) (hTb : Subtype.val '' T.carrier ⊆ M.boundary) {q : E4}
    (hq : q ∈ Subtype.val '' T.carrier)
    (hnear : ∀ᶠ x in 𝓝 q, x ∈ M.boundary → x ∈ Subtype.val '' T.carrier) :
    ∃ (g n : E2 → E4) (Γ : OpenPartialHomeomorph E2 (ℝ × ℝ)) (τ A : E4) (a : E2),
      a ∈ Γ.source ∧ g a = q ∧ ContDiffOn ℝ ∞ g Γ.source ∧ ContDiffOn ℝ ∞ n Γ.source ∧
      ContDiffOn ℝ ∞ Γ.symm Γ.target ∧ (∀ u ∈ Γ.source, Γ u = (⟪τ, g u⟫, ‖g u‖ ^ 2)) ∧
      (∀ z, fderiv ℝ g a z ≠ n a) ∧
      (0 < ⟪q, A⟫ ∧ ∃ (S : Set E2) (z : E2), UniqueDiffWithinAt ℝ S a ∧ a ∈ S ∧
        fderiv ℝ g a z = A ∧ ∀ᶠ u in 𝓝[S] a, g u ∈ M.carrier) ∧
      (a 0 = 0 ∧ ∀ᶠ u in 𝓝 a,
        (0 ≤ u 0 → g u ∈ M.carrier) ∧ (u 0 = 0 → ‖g u‖ = 1)) ∧
      (∀ᶠ x in 𝓝 q, x ∈ M.carrier → ∃ u ∈ Γ.source, 0 ≤ u 0 ∧ g u = x ∧
        ∀ v ∈ M.normal, v.proj = x → (v.2 : E4) = n u) ∧
      ∀ᶠ x in 𝓝 q, x ∈ sphere (0 : E4) 1 → ∃ u ∈ Γ.source, Γ u = (⟪τ, x⟫, ‖x‖ ^ 2) ∧
        ∃ p ∈ T.carrier, g u = p ∧ ∀ v ∈ T.framing, v.proj = p → sphereVec v = n u := by
  obtain ⟨S, _, _, _, _, _, oS, j, ν, hj, hjinj, hjd, hν, hνproj, hνn, hScar, hSbd, hSfr, hSnor⟩ :=
    M.exists_parametrization'
  obtain ⟨p, hp, rfl⟩ := hq
  -- the point of the parametrisation and the plane of the surface there
  obtain ⟨v, hv, hvp⟩ := hp
  obtain ⟨A, hA, hAv⟩ := hX.2.1 v hv
  rw [hSfr] at hAv
  obtain ⟨u₀, b, -, hb⟩ := hAv
  rw [Prod.mk.injEq] at hb
  obtain ⟨hb0, hb1⟩ := hb
  have hju₀ : j u₀ = (p : E4) := by rw [← hvp]; exact (congrArg Bundle.TotalSpace.proj hb0).symm
  have hA0 : (mfderiv (𝓡∂ 2) (𝓡 4) j u₀ (b 0) : E4) = A := by
    refine ((congrArg (fun w : TangentBundle (𝓡 4) E4 => (w.2 : E4)) hb0).symm).trans ?_
    show mfderiv (𝓡 4) (𝓡 4) (id : E4 → E4) v.proj A = A
    rw [mfderiv_id]
    rfl
  have hA1 : (mfderiv (𝓡∂ 2) (𝓡 4) j u₀ (b 1) : E4) = sphereVec v :=
    (congrArg (fun w : TangentBundle (𝓡 4) E4 => (w.2 : E4)) hb1).symm
  set τ := sphereVec v with hτ
  obtain ⟨-, -, -, -, -, hτperp, hτne⟩ := SphereLink.exists_curve_of_mem_tangents hv
  rw [hvp, real_inner_comm] at hA
  rw [hvp] at hτperp
  have hbdry : (𝓡∂ 2).IsBoundaryPoint u₀ := by
    have h : j u₀ ∈ M.boundary := hTb ⟨p, ⟨v, hv, hvp⟩, hju₀.symm⟩
    rw [hSbd] at h
    obtain ⟨u', hu', e⟩ := h
    exact hjinj e ▸ hu'
  -- Seeley extension in the chart at the point
  set e := extChartAt (𝓡∂ 2) u₀ with he
  set a := e u₀ with ha
  have hjn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4 × E4) ∞ fun s => (j s, (ν s).2) :=
    hj.prodMk_space ((contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4)).comp hν)
  have hrange : range (𝓡∂ 2) = {y : E2 | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hpair : ContDiffOn ℝ ∞ ((fun s => (j s, ((ν s).2 : E4))) ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hjn.comp_contMDiffOn (contMDiffOn_extChartAt_symm u₀))
  obtain ⟨U₁, hU₁, haU₁, hU₁t⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) u₀)
  rw [hrange] at hU₁t
  obtain ⟨gn, O, hO, haO, hgn, hgneq⟩ :=
    SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
      (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) (e := EuclideanSpace.single 0 1) (by simp)
      (a := 0) (x := a) (hpair.mono hU₁t) (hU₁.mem_nhds haU₁)
  let g : E2 → E4 := fun u => (gn u).1
  let n : E2 → E4 := fun u => (gn u).2
  have hg : ContDiffOn ℝ ∞ g O := contDiff_fst.comp_contDiffOn hgn
  have hgeq : ∀ u ∈ O, 0 ≤ u 0 → g u = j (e.symm u) := fun u hu h0 =>
    congrArg Prod.fst (hgneq u hu h0)
  have hneq : ∀ u ∈ O, 0 ≤ u 0 → n u = (ν (e.symm u)).2 := fun u hu h0 =>
    congrArg Prod.snd (hgneq u hu h0)
  have har : a ∈ range (𝓡∂ 2) :=
    extChartAt_target_subset_range u₀ (mem_extChartAt_target u₀)
  have ha0' : 0 ≤ a 0 := by rwa [hrange] at har
  have hga : g a = (p : E4) := by
    rw [hgeq a haO ha0', ha, e.left_inv (mem_extChartAt_source u₀), hju₀]
  have hgd : HasFDerivAt g (fderiv ℝ g a) a :=
    ((hg.contDiffAt (hO.mem_nhds haO)).differentiableAt (by simp)).hasFDerivAt
  have hder : ∀ z, fderiv ℝ g a z = (mfderiv (𝓡∂ 2) (𝓡 4) j u₀ z : E4) := by
    have h := ((hj u₀).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at h
    have h' : HasFDerivWithinAt g (mfderiv (𝓡∂ 2) (𝓡 4) j u₀ : E2 →L[ℝ] E4) (range (𝓡∂ 2)) a := by
      refine h.congr_of_eventuallyEq ?_ (hgeq a haO ha0')
      filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds haO), self_mem_nhdsWithin] with u hu hur
      exact hgeq u hu (by rwa [hrange] at hur)
    exact fun z => DFunLike.congr_fun
      (((𝓡∂ 2).uniqueDiffOn a har).eq hgd.hasFDerivWithinAt h') z
  have hna : n a = (ν u₀).2 := by
    rw [hneq a haO ha0', ha, e.left_inv (mem_extChartAt_source u₀)]
  -- the coordinates
  let q : E4 := p
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  let ψ : E2 → ℝ × ℝ := fun u => (⟪τ, g u⟫, ‖g u‖ ^ 2)
  let ψ' : E2 →L[ℝ] ℝ × ℝ :=
    (((innerSL ℝ τ).comp (fderiv ℝ g a))).prod ((2 : ℕ) • (innerSL ℝ q).comp (fderiv ℝ g a))
  have hψ : ContDiffOn ℝ ∞ ψ O :=
    ((innerSL ℝ τ).contDiff.comp_contDiffOn hg).prodMk (hg.norm_sq ℝ)
  have hψd : HasFDerivAt ψ ψ' a := by
    have h2 := hgd.norm_sq
    rw [hga] at h2
    exact ((innerSL ℝ τ).hasFDerivAt.comp a hgd).prodMk h2
  have hinj : Injective ψ' := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let L : E2 →L[ℝ] E4 := mfderiv (𝓡∂ 2) (𝓡 4) j u₀
    obtain ⟨α, β, rfl⟩ : ∃ α β : ℝ, (α • (show E2 from b 0) + β • (show E2 from b 1)) = z :=
      ⟨b.repr z 0, b.repr z 1, (Fin.sum_univ_two (fun i => b.repr z i • b i)).symm.trans
        (b.sum_repr z)⟩
    have hval : fderiv ℝ g a (α • (show E2 from b 0) + β • (show E2 from b 1)) = α • A + β • τ := by
      rw [map_add, map_smul, map_smul, hder, hder, hA0, hA1]
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [ψ', ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, smul_apply,
      Prod.fst_zero, Prod.snd_zero, hval] at h1 h2
    simp only [innerSL_apply_apply, inner_add_right, real_inner_smul_right,
      show ⟪q, τ⟫ = 0 from hτperp,
      mul_zero, add_zero, nsmul_eq_mul, mul_eq_zero, Nat.cast_ofNat, OfNat.ofNat_ne_zero,
      false_or] at h1 h2
    have hα : α = 0 := h2.resolve_right (ne_of_gt hA)
    have hβ : β = 0 := by
      rw [hα, zero_mul, zero_add, mul_eq_zero] at h1
      exact h1.resolve_right (real_inner_self_pos.2 hτne).ne'
    rw [hα, hβ]
    exact (congrArg₂ (· + ·) (zero_smul ℝ (show E2 from b 0))
      (zero_smul ℝ (show E2 from b 1))).trans
      (add_zero 0)
  have hfin : finrank ℝ E2 = finrank ℝ (ℝ × ℝ) := by simp
  let eψ : E2 ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveOfFinrankEq (ψ' : E2 →ₗ[ℝ] ℝ × ℝ) hinj hfin).toContinuousLinearEquiv
  have heψ : (eψ : E2 →L[ℝ] ℝ × ℝ) = ψ' := ContinuousLinearMap.ext fun _ => rfl
  obtain ⟨Γ, haΓ, hΓO, hΓψ, -, hΓs⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hO haO hψ (heψ ▸ hψd)
  let c : ℝ → E2 := fun t => a + t • EuclideanSpace.single 1 1
  have hc0 : c 0 = a := by simp [c]
  have hcc : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have ha0 : a 0 = 0 := by
    have h := (ModelWithCorners.isBoundaryPoint_iff (I := 𝓡∂ 2)).1 hbdry
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have hct : ∀ t, c t 0 = 0 := fun t => by simp [c, ha0]
  have hgc : ContinuousAt (fun t => g (c t)) 0 :=
    ContinuousAt.comp (g := g) (by rw [hc0]; exact hgd.continuousAt) hcc.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Γ.source ∧ ∃ p' ∈ T.carrier, g (c t) = p' ∧
      ∀ w ∈ T.framing, w.proj = p' → sphereVec w = n (c t) := by
    have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U₁ ∩ Γ.source :=
      hcc.continuousAt.preimage_mem_nhds
        ((hU₁.inter Γ.open_source).mem_nhds (by rw [hc0]; exact ⟨haU₁, haΓ⟩))
    have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), g (c t) ∈ M.boundary → g (c t) ∈ Subtype.val '' T.carrier :=
      hgc.eventually (p := fun x => x ∈ M.boundary → x ∈ Subtype.val '' T.carrier)
        (by dsimp only; rw [hc0, hga]; exact hnear)
    filter_upwards [e1, e2] with t ⟨htU, htΓ⟩ htnear
    have ht : c t ∈ e.target := hU₁t ⟨htU, (hct t).ge⟩
    have htb : (𝓡∂ 2).IsBoundaryPoint (e.symm (c t)) := by
      have hsrc : e.symm (c t) ∈ (chartAt (EuclideanHalfSpace 2) u₀).source := by
        rw [← extChartAt_source (𝓡∂ 2)]
        exact e.map_target ht
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
        ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
          (chart_mem_atlas _ _) hsrc]
      intro h
      change e (e.symm (c t)) ∈ interior e.target at h
      rw [e.right_inv ht] at h
      have h' := interior_mono (extChartAt_target_subset_range u₀) h
      rw [interior_range_modelWithCornersEuclideanHalfSpace] at h'
      exact (lt_irrefl (0 : ℝ)) (by rwa [mem_ofPred_eq, hct] at h')
    have hmem : j (e.symm (c t)) ∈ M.boundary := hSbd ▸ mem_image_of_mem j htb
    obtain ⟨p', hp', hp'e⟩ := htnear (by rwa [hgeq _ (hΓO htΓ) (hct t).ge])
    refine ⟨htΓ, p', hp', hp'e.symm, fun w hw hwp => ?_⟩
    have hwn := hX.2.2 (mem_image_of_mem _ hw)
    rw [hSnor] at hwn
    obtain ⟨s, hs⟩ := hwn
    have hproj : j s = j (e.symm (c t)) := by
      rw [← hνproj s, hs, ← hgeq _ (hΓO htΓ) (hct t).ge, ← hp'e, ← hwp]
      rfl
    rw [hneq _ (hΓO htΓ) (hct t).ge, ← hjinj hproj, hs]
    rfl
  have hline : ∀ᶠ u in 𝓝 a, (0 ≤ u 0 → g u ∈ M.carrier) ∧ (u 0 = 0 → ‖g u‖ = 1) := by
    have h1 : Tendsto (fun u : E2 => u 1 - a 1) (𝓝 a) (𝓝 0) := by
      have := ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.sub
        (continuous_const (y := a 1))).tendsto a
      simpa [Pi.sub_def] using this
    filter_upwards [hO.mem_nhds haO, h1.eventually hev] with u hu hev'
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [hgeq u hu h0, hScar]
      exact mem_range_self _
    · obtain ⟨-, p', -, hp', -⟩ := hev'
      have huc : c (u 1 - a 1) = u := by
        ext k
        fin_cases k <;> simp [c, ha0, h0]
      rw [← huc, hp', mem_sphere_zero_iff_norm.1 p'.2]
  refine ⟨g, n, Γ, τ, A, a, haΓ, hga, hg.mono hΓO, (contDiff_snd.comp_contDiffOn hgn).mono hΓO,
    hΓs, fun u _ => hΓψ u, fun z hz => ?_, ⟨hA, range (𝓡∂ 2), b 0, (𝓡∂ 2).uniqueDiffOn a har, har,
      (hder _).trans hA0, ?_⟩, ⟨ha0, hline⟩, ?_, ?_⟩
  · rw [hder, hna] at hz
    exact hνn u₀ z (Bundle.TotalSpace.ext (hνproj u₀) (heq_of_eq hz.symm))
  · rw [hScar]
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds haO), self_mem_nhdsWithin] with u hu hur
    exact ⟨e.symm u, (hgeq u hu (by rwa [hrange] at hur)).symm⟩
  · -- the surface near the point
    have hW : IsOpen (e.source ∩ e ⁻¹' Γ.source) :=
      (continuousOn_extChartAt u₀).isOpen_inter_preimage (isOpen_extChartAt_source u₀)
        Γ.open_source
    obtain ⟨B, hB, hBW⟩ :=
      (hj.continuous.isClosedEmbedding hjinj).isEmbedding.isInducing.isOpen_iff.1 hW
    have hu₀ : u₀ ∈ j ⁻¹' B := hBW ▸ ⟨mem_extChartAt_source u₀, haΓ⟩
    filter_upwards [hB.mem_nhds (show q ∈ B by rw [show q = j u₀ from hju₀.symm]; exact hu₀)]
      with x hx hxS
    rw [hScar] at hxS
    obtain ⟨s, rfl⟩ := hxS
    obtain ⟨hs, hsΓ⟩ : s ∈ e.source ∩ e ⁻¹' Γ.source := by
      rw [← hBW]
      exact hx
    have hs0 : 0 ≤ e s 0 := by
      have h := extChartAt_target_subset_range u₀ (e.map_source hs)
      rwa [hrange] at h
    refine ⟨e s, hsΓ, hs0, by rw [hgeq _ (hΓO hsΓ) hs0, e.left_inv hs], fun w hw hwx => ?_⟩
    rw [hSnor] at hw
    obtain ⟨s', rfl⟩ := hw
    rw [hneq _ (hΓO hsΓ) hs0, e.left_inv hs, hjinj ((hνproj s').symm.trans hwx)]
  · -- the sphere near the point
    -- the first coordinate is a coordinate on the boundary line
    let h : ℝ → ℝ := fun t => ⟪τ, g (c t)⟫
    have hcd : HasDerivAt c (EuclideanSpace.single 1 1) 0 := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add a
    set d := ψ' (EuclideanSpace.single 1 1) with hd
    have hcomp : HasDerivAt (fun t => ψ (c t)) d 0 := hψd.comp_hasDerivAt_of_eq 0 hcd hc0.symm
    have hd2 : d.2 = 0 := by
      refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hcomp).unique
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hev] with t ⟨_, p', _, hp', _⟩
      show ‖g (c t)‖ ^ 2 = 1
      rw [hp', mem_sphere_zero_iff_norm.1 p'.2, one_pow]
    have hd1 : d.1 ≠ 0 := fun h0 => by
      have hz : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 :=
        hinj ((Prod.ext h0 hd2 : d = 0).trans (map_zero ψ').symm)
      simp at hz
    have hh : HasStrictDerivAt h d.1 0 := by
      have hs : ContDiffAt ℝ ∞ h 0 :=
        (innerSL ℝ τ).contDiff.contDiffAt.comp 0
          (ContDiffAt.comp (g := g) 0 (by rw [hc0]; exact hg.contDiffAt (hO.mem_nhds haO))
            (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt)
      exact hs.hasStrictDerivAt' ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        hcomp) (by simp)
    have himg : h '' {t | c t ∈ Γ.source ∧ ∃ p' ∈ T.carrier, g (c t) = p' ∧
        ∀ w ∈ T.framing, w.proj = p' → sphereVec w = n (c t)} ∈ 𝓝 ⟪τ, q⟫ := by
      have := hh.map_nhds_eq hd1 ▸ image_mem_map (m := h) hev
      rwa [show h 0 = ⟪τ, q⟫ by simp only [h, hc0, hga]; rfl] at this
    filter_upwards [(innerSL ℝ τ).continuous.continuousAt.preimage_mem_nhds himg] with x hx hxs
    obtain ⟨t, ⟨htΓ, p', hp', hgp, hfr⟩, htx⟩ := hx
    refine ⟨c t, htΓ, ?_, p', hp', hgp, hfr⟩
    rw [hΓψ]
    show (⟪τ, g (c t)⟫, ‖g (c t)‖ ^ 2) = (⟪τ, x⟫, ‖x‖ ^ 2)
    rw [show ⟪τ, g (c t)⟫ = ⟪τ, x⟫ from htx, hgp, mem_sphere_zero_iff_norm.1 p'.2,
      mem_sphere_zero_iff_norm.1 hxs]

/-- **Local straightening.**  Near a point where a surface crosses the unit sphere in its
boundary there is a smooth map
which is the identity on the unit sphere, pushes outwards there, sends the points of the surface
to the scaled retracted points of the link and the framing to the scaled field. -/
theorem Surface.exists_local_straightening {T : SphereLink} (M : Surface (𝓡 4) E4)
    (hX : M.Crosses Ball.standard T) (hTb : Subtype.val '' T.carrier ⊆ M.boundary)
    {U : Set (EuclideanSpace ℝ (Fin 4))}
    {R V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hU : IsOpen U)
    (hTU : Subtype.val '' T.carrier ⊆ U) (hR : ContDiffOn ℝ ∞ R U) (hV : ContDiffOn ℝ ∞ V U)
    (hval : ∀ x ∈ U, ∃ v ∈ T.framing,
      R x = (v.proj : EuclideanSpace ℝ (Fin 4)) ∧ V x = sphereVec v)
    (hfix : ∀ v ∈ T.framing, R (v.proj : EuclideanSpace ℝ (Fin 4)) = v.proj)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Subtype.val '' T.carrier)
    (hnear : ∀ᶠ x in 𝓝 q, x ∈ M.boundary → x ∈ Subtype.val '' T.carrier) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 4)))
      (G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      IsOpen O ∧ q ∈ O ∧ ContDiffOn ℝ ∞ G O ∧
      (∀ x ∈ O ∩ sphere 0 1, G x = x) ∧
      (∀ x ∈ O ∩ sphere 0 1, 0 < inner ℝ x (fderiv ℝ G x x)) ∧
      (∀ x ∈ O ∩ M.carrier, G x = ‖x‖ • R (‖x‖⁻¹ • x)) ∧
      ∀ v ∈ M.normal, v.proj ∈ O →
        fderiv ℝ G v.proj v.2 = ‖v.proj‖ • V (‖v.proj‖⁻¹ • v.proj) := by
  obtain ⟨g, n, Γ, τ, A, a, haΓ, hga, hg, hn, hΓs, hΓ, hnt, ⟨hA, S, z, hS, haS, hzA, hSg⟩, -,
    hcar, hsph⟩ := M.exists_collarCoordinates hX hTb hq hnear
  have hq1 : ‖q‖ = 1 := by
    obtain ⟨p, -, rfl⟩ := hq
    exact mem_sphere_zero_iff_norm.1 p.2
  -- the retraction
  let coord : E4 → ℝ × ℝ := fun x => (⟪τ, x⟫, ‖x‖ ^ 2)
  have hcoord : ContDiff ℝ ∞ coord := (innerSL ℝ τ).contDiff.prodMk (contDiff_norm_sq ℝ)
  let O₀ : Set E4 := coord ⁻¹' Γ.target
  have hO₀ : IsOpen O₀ := Γ.open_target.preimage hcoord.continuous
  let χ : E4 → E2 := fun x => Γ.symm (coord x)
  have hχ : ContDiffOn ℝ ∞ χ O₀ := hΓs.comp hcoord.contDiffOn fun x hx => hx
  have hχu : ∀ {u x}, u ∈ Γ.source → Γ u = coord x → x ∈ O₀ ∧ χ x = u := fun {u x} hu h =>
    ⟨show coord x ∈ Γ.target from h ▸ Γ.map_source hu,
      show Γ.symm (coord x) = u by rw [← h, Γ.left_inv hu]⟩
  have hqc : Γ a = coord q := by rw [hΓ a haΓ, hga]
  obtain ⟨hqO₀, hχq⟩ := hχu haΓ hqc
  let P : E4 → E4 := fun x => g (χ x)
  have hP : ContDiffOn ℝ ∞ P O₀ := hg.comp hχ fun x hx => Γ.map_target hx
  have hPq : P q = q := by simp only [P, hχq, hga]
  let hat : E4 → E4 := fun x => ‖x‖⁻¹ • x
  have hhat : ∀ x : E4, x ≠ 0 → ContDiffAt ℝ ∞ hat x := fun x hx =>
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
  let W : Set E4 := {y | y ≠ 0 ∧ hat y ∈ U}
  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    filter_upwards [eventually_ne_nhds hy.1,
      (hhat y hy.1).continuousAt.preimage_mem_nhds (hU.mem_nhds hy.2)] with w h1 h2
    exact ⟨h1, h2⟩
  have hqW : q ∈ W := ⟨norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero),
    by rw [show hat q = q by simp [hat, hq1]]; exact hTU hq⟩
  let O₁ : Set E4 := O₀ ∩ P ⁻¹' W
  have hO₁ : IsOpen O₁ := hP.continuousOn.isOpen_inter_preimage hO₀ hW
  have hqO₁ : q ∈ O₁ := ⟨hqO₀, show P q ∈ W by rw [hPq]; exact hqW⟩
  let target : E4 → E4 := fun y => ‖y‖ • R (hat y)
  have htarget : ContDiffOn ℝ ∞ target W := fun y hy =>
    ((contDiffAt_norm ℝ hy.1).smul
      ((hR.contDiffAt (hU.mem_nhds hy.2)).comp y (hhat y hy.1))).contDiffWithinAt
  let G₀ : E4 → E4 := fun x => x + (target (P x) - P x)
  have hG₀ : ContDiffOn ℝ ∞ G₀ O₁ := contDiffOn_id.add
    ((htarget.comp (hP.mono inter_subset_left) fun x hx => hx.2).sub (hP.mono inter_subset_left))
  -- the function that vanishes on the surface
  set μ : E4 := n a - fderiv ℝ P q (n a) with hμdef
  have hμ : μ ≠ 0 := fun h0 => by
    have hχd := ((hχ.contDiffAt (hO₀.mem_nhds hqO₀)).differentiableAt (by simp)).hasFDerivAt
    have hgd : HasFDerivAt g (fderiv ℝ g a) (χ q) := by
      rw [hχq]
      exact ((hg.contDiffAt (Γ.open_source.mem_nhds haΓ)).differentiableAt (by simp)).hasFDerivAt
    have hd : fderiv ℝ P q = (fderiv ℝ g a).comp (fderiv ℝ χ q) := (hgd.comp q hχd).fderiv
    exact hnt _ ((DFunLike.congr_fun hd (n a)).symm.trans (sub_eq_zero.1 h0).symm)
  let lam : E4 → ℝ := fun x => ⟪μ, x - P x⟫
  have hlam : ContDiffOn ℝ ∞ lam O₀ := (innerSL ℝ μ).contDiff.comp_contDiffOn (contDiffOn_id.sub hP)
  let N : E4 → E4 := fun x => n (χ x)
  have hN : ContDiffOn ℝ ∞ N O₀ := hn.comp hχ fun x hx => Γ.map_target hx
  let O₂ : Set E4 := O₁ ∩ P ⁻¹' O₁
  have hO₂ : IsOpen O₂ := (hP.mono inter_subset_left).continuousOn.isOpen_inter_preimage hO₁ hO₁
  have hqO₂ : q ∈ O₂ := ⟨hqO₁, show P q ∈ O₁ by rw [hPq]; exact hqO₁⟩
  have hP₂ : ContDiffOn ℝ ∞ P O₂ := hP.mono (inter_subset_left.trans inter_subset_left)
  let den : E4 → ℝ := fun x => fderiv ℝ lam (P x) (N x)
  have hden : ContDiffOn ℝ ∞ den O₂ :=
    (((hlam.mono inter_subset_left).fderiv_of_isOpen hO₁ le_rfl).comp hP₂
      fun x hx => hx.2).clm_apply
      (hN.mono (inter_subset_left.trans inter_subset_left))
  let O₃ : Set E4 := O₂ ∩ den ⁻¹' {0}ᶜ
  have hO₃ : IsOpen O₃ := hden.continuousOn.isOpen_inter_preimage hO₂ isOpen_compl_singleton
  have hlamd : ∀ x ∈ O₀, ∀ w, fderiv ℝ lam x w = ⟪μ, w - fderiv ℝ P x w⟫ := fun x hx w => by
    have h : HasFDerivAt lam _ x := (innerSL ℝ μ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub
      ((hP.contDiffAt (hO₀.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
    rw [h.fderiv]
    simp [inner_sub_right]
  have hqO₃ : q ∈ O₃ := by
    refine ⟨hqO₂, ?_⟩
    show den q ≠ 0
    simp only [den, hPq, N, hχq, hlamd q hqO₀, ← hμdef]
    exact (real_inner_self_pos.2 hμ).ne'
  let w : E4 → E4 := fun x =>
    (den x)⁻¹ • (‖P x‖ • V (hat (P x)) - fderiv ℝ G₀ (P x) (N x))
  have hnormV : ContDiffOn ℝ ∞ (fun y => ‖y‖ • V (hat y)) W := fun y hy =>
    ((contDiffAt_norm ℝ hy.1).smul
      ((hV.contDiffAt (hU.mem_nhds hy.2)).comp y (hhat y hy.1))).contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ w O₃ :=
    ((hden.mono inter_subset_left).inv fun x hx => hx.2).smul
      (((hnormV.comp hP₂ fun x hx => hx.1.2).sub
        (((hG₀.fderiv_of_isOpen hO₁ le_rfl).comp hP₂ fun x hx => hx.2).clm_apply
          (hN.mono (inter_subset_left.trans inter_subset_left)))).mono inter_subset_left)
  let G : E4 → E4 := fun x => G₀ x + lam x • w x
  have hG : ContDiffOn ℝ ∞ G O₃ := (hG₀.mono (inter_subset_left.trans inter_subset_left)).add
    ((hlam.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))).smul hw)
  -- the neighbourhood
  obtain ⟨B₁, hB₁, hB₁o, hqB₁⟩ := _root_.eventually_nhds_iff.1 hsph
  obtain ⟨B₂, hB₂, hB₂o, hqB₂⟩ := _root_.eventually_nhds_iff.1 hcar
  let O₄ : Set E4 := O₃ ∩ B₁ ∩ B₂
  have hO₄ : IsOpen O₄ := (hO₃.inter hB₁o).inter hB₂o
  have hqO₄ : q ∈ O₄ := ⟨⟨hqO₃, hqB₁⟩, hqB₂⟩
  have hP₄ : IsOpen (O₄ ∩ P ⁻¹' O₄) :=
    (hP.mono fun x hx => hx.1.1.1.1.1).continuousOn.isOpen_inter_preimage hO₄ hO₄
  have hframe : ∀ {p : sphere (0 : E4) 1}, p ∈ T.carrier →
      R p = (p : E4) ∧ ∃ v ∈ T.framing, v.proj = p ∧ V p = sphereVec v := fun {p} hp => by
    obtain ⟨v₀, hv₀, hv₀p⟩ := T.exists_mem_framing hp
    have hR' : R p = (p : E4) := by rw [← hv₀p]; exact hfix v₀ hv₀
    obtain ⟨v, hv, hRv, hVv⟩ := hval p (hTU ⟨p, hp, rfl⟩)
    exact ⟨hR', v, hv, Subtype.ext (hRv.symm.trans hR'), hVv⟩
  -- on the sphere
  have hfix₀ : ∀ x ∈ O₄, x ∈ sphere (0 : E4) 1 → G₀ x = x ∧
      ∃ p ∈ T.carrier, P x = p ∧ ∀ v ∈ T.framing, v.proj = p → sphereVec v = N x := by
    intro x hx hxs
    obtain ⟨u, hu, huc, p, hp, hgp, hpfr⟩ := hB₁ x hx.1.2 hxs
    obtain ⟨-, hχx⟩ := hχu (x := x) hu huc
    have hPx : P x = p := by simp only [P, hχx, hgp]
    have hp1 : ‖(p : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    refine ⟨?_, p, hp, hPx, fun v hv hvp => by simp only [N, hχx]; exact hpfr v hv hvp⟩
    simp [G₀, target, hat, hPx, hp1, (hframe hp).1]
  have hGsph : ∀ x ∈ O₄ ∩ P ⁻¹' O₄, x ∈ sphere (0 : E4) 1 → G x = x := by
    intro x hx hxs
    obtain ⟨hG₀x, p, hp, hPx, hpfr⟩ := hfix₀ x hx.1 hxs
    obtain ⟨-, v, hv, hvp, hVp⟩ := hframe hp
    have hp1 : ‖(p : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    have hPO : (p : E4) ∈ O₄ := hPx ▸ hx.2
    have hNperp : ⟪(p : E4), N x⟫ = 0 := by
      rw [← hpfr v hv hvp, ← hvp]
      exact inner_proj_sphereVec v
    have hd : fderiv ℝ G₀ (p : E4) (N x) = N x :=
      fderiv_eq_self_of_eventually_fix_sphere
        ((hG₀.contDiffAt (hO₁.mem_nhds hPO.1.1.1.1)).differentiableAt (by simp))
        (eventually_of_mem (hO₄.mem_nhds hPO) fun y hy hys => (hfix₀ y hy hys).1) hp1 hNperp
    have hw0 : w x = 0 := by
      simp only [w, hat, hPx, hp1, inv_one, one_smul, hd, hVp, hpfr v hv hvp, sub_self, smul_zero]
    simp only [G, hw0, smul_zero, add_zero, hG₀x]
  -- on the surface
  have hsurf : ∀ x ∈ O₄, x ∈ M.carrier → P x = x ∧ lam x = 0 ∧
      G x = target x ∧ ∀ v ∈ M.normal, v.proj = x → (v.2 : E4) = N x := by
    intro x hx hxS
    obtain ⟨u, hu, -, hgu, hvn⟩ := hB₂ x hx.2 hxS
    obtain ⟨-, hχx⟩ := hχu (x := x) hu (by rw [hΓ u hu, hgu])
    have hPx : P x = x := by simp only [P, hχx, hgu]
    have hl : lam x = 0 := by simp [lam, hPx]
    refine ⟨hPx, hl, ?_, fun v hv hvx => by simp only [N, hχx]; exact hvn v hv hvx⟩
    simp [G, G₀, hl, hPx]
  -- pushing outwards at the point
  have hGq : G q = q := hGsph q ⟨hqO₄, show P q ∈ O₄ by rw [hPq]; exact hqO₄⟩
    (mem_sphere_zero_iff_norm.2 hq1)
  have hGd : DifferentiableAt ℝ G q :=
    (hG.contDiffAt (hO₃.mem_nhds hqO₃)).differentiableAt (by simp)
  have hpush : ⟪q, fderiv ℝ G q q⟫ = 1 := by
    have hgd : HasFDerivAt g (fderiv ℝ g a) a :=
      ((hg.contDiffAt (Γ.open_source.mem_nhds haΓ)).differentiableAt (by simp)).hasFDerivAt
    have hGg : HasFDerivAt (fun u => G (g u)) ((fderiv ℝ G q).comp (fderiv ℝ g a)) a := by
      have h : HasFDerivAt G (fderiv ℝ G q) (g a) := by rw [hga]; exact hGd.hasFDerivAt
      exact h.comp a hgd
    have hev : (fun u => ‖G (g u)‖ ^ 2) =ᶠ[𝓝[S] a] fun u => ‖g u‖ ^ 2 := by
      filter_upwards [hSg, nhdsWithin_le_nhds (hgd.continuousAt.preimage_mem_nhds
        (hO₄.mem_nhds (by rw [hga]; exact hqO₄)))] with u huS hu
      obtain ⟨hPu, -, hGu, -⟩ := hsurf (g u) hu huS
      have hgW : g u ∈ W := hPu ▸ hu.1.1.1.1.2
      obtain ⟨v, -, hRv, -⟩ := hval _ hgW.2
      rw [hGu]
      simp [target, norm_smul, hRv]
    have h1 := hGg.norm_sq.hasFDerivWithinAt (s := S)
    have h2 := (hgd.norm_sq.hasFDerivWithinAt (s := S)).congr_of_eventuallyEq hev
      (by rw [hga, hGq])
    have he := DFunLike.congr_fun (hS.eq h1 h2) z
    simp only [hga, hGq, smul_apply, ContinuousLinearMap.comp_apply, hzA, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat] at he
    have hperp : ⟪q, A - ⟪q, A⟫ • q⟫ = 0 := by
      simp [inner_sub_right, real_inner_smul_right, hq1]
    have hfx := fderiv_eq_self_of_eventually_fix_sphere hGd
      (eventually_of_mem (hP₄.mem_nhds ⟨hqO₄, show P q ∈ O₄ by rw [hPq]; exact hqO₄⟩)
        fun y hy hys => hGsph y hy hys) hq1 hperp
    rw [map_sub, map_smul] at hfx
    have h := congrArg (fun y => ⟪q, y⟫) hfx
    simp only [inner_sub_right, real_inner_smul_right, hperp] at h
    refine mul_left_cancel₀ hA.ne' ?_
    linarith [he, h]
  -- conclusion
  let O₅ : Set E4 := (O₄ ∩ P ⁻¹' O₄) ∩ (fun x => ⟪x, fderiv ℝ G x x⟫) ⁻¹' Ioi 0
  have hO₅ : IsOpen O₅ :=
    ((continuousOn_id.inner
      (((hG.mono fun x hx => hx.1.1.1).continuousOn_fderiv_of_isOpen hP₄ (by simp)).clm_apply
        continuousOn_id))).isOpen_inter_preimage hP₄ isOpen_Ioi
  refine ⟨O₅, G, hO₅, ⟨⟨hqO₄, show P q ∈ O₄ by rw [hPq]; exact hqO₄⟩,
    show 0 < ⟪q, fderiv ℝ G q q⟫ by rw [hpush]; exact one_pos⟩,
    hG.mono fun x hx => hx.1.1.1.1, fun x hx => hGsph x hx.1.1 hx.2, fun x hx => hx.1.2,
    fun x hx => (hsurf x hx.1.1.1 hx.2).2.2.1, fun v hv hvO => ?_⟩
  set x := v.proj with hxdef
  have hxS : x ∈ M.carrier := by
    obtain ⟨S', _, _, _, _, _, oS', j', ν', -, -, -, -, hν', -, hcar', -, -, hnor'⟩ :=
      M.exists_parametrization'
    rw [hnor'] at hv
    obtain ⟨s, rfl⟩ := hv
    rw [hcar', hxdef, hν']
    exact mem_range_self s
  obtain ⟨hPx, hl, -, hvN⟩ := hsurf x hvO.1.1 hxS
  have hx₃ : x ∈ O₃ := hvO.1.1.1.1
  have hd0 : den x ≠ 0 := hx₃.2
  have h0 : HasFDerivAt G _ x :=
    ((hG₀.contDiffAt (hO₁.mem_nhds hx₃.1.1)).differentiableAt (by simp)).hasFDerivAt.add
      (((hlam.contDiffAt (hO₀.mem_nhds hx₃.1.1.1)).differentiableAt (by simp)).hasFDerivAt.fun_smul
        ((hw.contDiffAt (hO₃.mem_nhds hx₃)).differentiableAt (by simp)).hasFDerivAt)
  rw [h0.fderiv, hvN v hv rfl]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, hl, zero_smul, zero_add]
  have hlx : fderiv ℝ lam x (N x) = den x := by simp only [den, hPx]
  rw [hlx]
  simp only [w, hPx, smul_inv_smul₀ hd0, hat]
  abel

/-- The points of the boundary of a diagram near its output link are in the output link. -/
theorem Diagram.eventually_mem_output {ι : Type} [Finite ι] {L : ι → SphereLink}
    {T : SphereLink} (D : Diagram L T) {q : E4} (hq : q ∈ Subtype.val '' T.carrier) :
    ∀ᶠ x in 𝓝 q, x ∈ D.surface.boundary → x ∈ Subtype.val '' T.carrier := by
  have hfar : IsClosed (⋃ i, (D.ball i).image) := isClosed_iUnion_of_finite fun i => by
    obtain ⟨V, -, hV, hVs, -⟩ := (D.ball i).exists_open'
    exact ((isCompact_closedBall 0 1).image_of_continuousOn (hVs.continuousOn.mono hV)).isClosed
  have hqfar : q ∉ ⋃ i, (D.ball i).image := fun h => by
    obtain ⟨p, -, rfl⟩ := hq
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (mem_ball_zero_iff.1 (D.image_subset' i hi)).ne (mem_sphere_zero_iff_norm.1 p.2)
  filter_upwards [hfar.isOpen_compl.mem_nhds hqfar] with x hx hxb
  rw [D.boundary_eq'] at hxb
  refine hxb.resolve_right fun h => hx ?_
  obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨i, p, sphere_subset_closedBall p.2, hp⟩

/-- **Local straightening of a diagram.**  The local map at a point of its output link. -/
theorem Diagram.exists_local_straightening {ι : Type} [Finite ι] {L : ι → SphereLink}
    {T : SphereLink} (D : Diagram L T) {U : Set (EuclideanSpace ℝ (Fin 4))}
    {R V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hU : IsOpen U)
    (hTU : Subtype.val '' T.carrier ⊆ U) (hR : ContDiffOn ℝ ∞ R U) (hV : ContDiffOn ℝ ∞ V U)
    (hval : ∀ x ∈ U, ∃ v ∈ T.framing,
      R x = (v.proj : EuclideanSpace ℝ (Fin 4)) ∧ V x = sphereVec v)
    (hfix : ∀ v ∈ T.framing, R (v.proj : EuclideanSpace ℝ (Fin 4)) = v.proj)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Subtype.val '' T.carrier) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 4)))
      (G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      IsOpen O ∧ q ∈ O ∧ ContDiffOn ℝ ∞ G O ∧
      (∀ x ∈ O ∩ sphere 0 1, G x = x) ∧
      (∀ x ∈ O ∩ sphere 0 1, 0 < inner ℝ x (fderiv ℝ G x x)) ∧
      (∀ x ∈ O ∩ D.surface.carrier, G x = ‖x‖ • R (‖x‖⁻¹ • x)) ∧
      ∀ v ∈ D.surface.normal, v.proj ∈ O →
        fderiv ℝ G v.proj v.2 = ‖v.proj‖ • V (‖v.proj‖⁻¹ • v.proj) :=
  D.surface.exists_local_straightening D.crosses_standard'
    (fun _ hx => D.boundary_eq' ▸ Or.inl hx) hU hTU hR hV hval hfix hq
    (D.eventually_mem_output hq)

end Lasagna

end
