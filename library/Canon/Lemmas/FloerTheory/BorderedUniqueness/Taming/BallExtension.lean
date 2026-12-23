/-
Maps to the circle and sections of coverings extend over an open ball in a compact space.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Extension over an open ball

An open ball `B` in a compact Hausdorff space is a three-cell attached to its complement by no
given map.  Still, a map to the circle on the complement extends over it: it extends to a
neighbourhood, and on a large sphere of the ball it has a logarithm.  A section of a covering over
the complement extends too: it extends to a neighbourhood, and the ball is simply connected with
connected shells.

## Main results

* `FloerTheory.BorderedUniqueness.exists_circle_extension_over_ball`
* `FloerTheory.BorderedUniqueness.exists_section_extension_over_ball`
-/

open Set Metric Topology Function

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {B : Set X}

omit [T2Space X] in
/-- An open ball is space, and a closed set inside it lies in a closed ball. -/
theorem exists_homeomorph_space (hball : Nonempty (↥B ≃ₜ ball (0 : ℂ × ℝ) 1)) :
    ∃ h : ↥B ≃ₜ E3, ∀ K : Set X, IsClosed K → K ⊆ B →
      ∃ R : ℝ, 0 < R ∧ ∀ x : B, (x : X) ∈ K → ‖h x‖ < R := by
  obtain ⟨e⟩ := hball
  obtain ⟨L⟩ : Nonempty ((ℂ × ℝ) ≃L[ℝ] E3) := ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  let h : ↥B ≃ₜ E3 := e.trans (Homeomorph.unitBall.symm.trans L.toHomeomorph)
  refine ⟨h, fun K hK hKB => ?_⟩
  have hc : IsCompact ((Subtype.val : B → X) ⁻¹' K) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK.isCompact
      (by rwa [Subtype.range_coe])
  obtain ⟨R, hR, hsub⟩ := (hc.image h.continuous).isBounded.subset_ball_lt 0 0
  exact ⟨R, hR, fun x hx => mem_ball_zero_iff.1 (hsub ⟨x, hx, rfl⟩)⟩

/-- A map of the closed set to the circle extends to a neighbourhood. -/
theorem exists_circle_extension_nhds {A : Set X} (hA : IsClosed A) (u : C(A, Circle)) :
    ∃ (N : Set X) (F : C(N, Circle)), IsOpen N ∧
      ∀ x : A, ∃ hx : (x : X) ∈ N, F ⟨x, hx⟩ = u x := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ) hA
    ⟨fun x => (u x : ℂ), continuous_subtype_val.comp u.continuous⟩
  have hGu : ∀ x : A, G x = (u x : ℂ) := fun x => DFunLike.congr_fun hG x
  let N : Set X := {x | G x ≠ 0}
  let q : N → ℂ := fun x => G x / (‖G x‖ : ℂ)
  have hq : ∀ x, q x ∈ Submonoid.unitSphere ℂ := fun x => by
    show q x ∈ sphere (0 : ℂ) 1
    simp [q, x.2.out]
  have hqc : Continuous q := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    simp [x.2.out]
  refine ⟨N, ⟨fun x => (⟨q x, hq x⟩ : Circle), hqc.subtype_mk _⟩,
    isOpen_ne_fun G.continuous continuous_const,
    fun x => ⟨show G x ≠ 0 by simp [hGu], Subtype.ext ?_⟩⟩
  show G x / (‖G x‖ : ℂ) = (u x : ℂ)
  rw [hGu, Circle.norm_coe, Complex.ofReal_one, div_one]

/-- **A map to the circle extends over an open ball.** -/
theorem exists_circle_extension_over_ball (hB : IsOpen B)
    (hball : Nonempty (↥B ≃ₜ ball (0 : ℂ × ℝ) 1)) (u : C(↥Bᶜ, Circle)) :
    ∃ F : C(X, Circle), ∀ x : ↥Bᶜ, F x = u x := by
  classical
  obtain ⟨h₀, hbound⟩ := exists_homeomorph_space hball
  obtain ⟨N, F₀, hN, hF₀⟩ := exists_circle_extension_nhds hB.isClosed_compl u
  have hNB : Nᶜ ⊆ B := fun x hx => by_contra fun hxB => hx (hF₀ ⟨x, hxB⟩).1
  obtain ⟨R₀, hR₀, hRN₀⟩ := hbound _ hN.isClosed_compl hNB
  obtain ⟨h, hRN⟩ : ∃ h : ↥B ≃ₜ E3, ∀ x : B, (x : X) ∈ Nᶜ → ‖h x‖ < 1 := by
    refine ⟨h₀.trans (Homeomorph.smulOfNeZero R₀⁻¹ (inv_ne_zero hR₀.ne')), fun x hx => ?_⟩
    show ‖R₀⁻¹ • h₀ x‖ < 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR₀.le, inv_mul_lt_iff₀ hR₀, mul_one]
    exact hRN₀ x hx
  -- the logarithm on the unit sphere
  have hR : (0 : ℝ) < 1 := one_pos
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (sphere (0 : E3) 1)
  let j : C(E3, X) := ⟨fun y => (h.symm y : X), continuous_subtype_val.comp h.symm.continuous⟩
  have hjN : ∀ y : E3, 1 ≤ ‖y‖ → j y ∈ N := fun y hy => by_contra fun hn => by
    have := hRN (h.symm y) hn
    rw [h.apply_symm_apply] at this
    linarith
  let f : C(sphere (0 : E3) 1, Circle) :=
    ⟨fun y => F₀ ⟨j y, hjN y (mem_sphere_zero_iff_norm.1 y.2).ge⟩,
      F₀.continuous.comp ((j.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨y₀⟩ : Nonempty (sphere (0 : E3) 1) :=
    (NormedSpace.sphere_nonempty.2 hR.le).to_subtype
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (f y₀)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f y₀ θ₀ hθ₀
  obtain ⟨θ', hθ'⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) isClosed_sphere θ
  let K : Set X := j '' closedBall 0 1
  have hK : IsClosed K := ((isCompact_closedBall _ _).image j.continuous).isClosed
  let O : Set X := j '' ball 0 1
  have hO : IsOpen O := by
    have : O = Subtype.val '' (h ⁻¹' ball 0 1) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨h.symm y, by simpa using hy, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨h z, hz, congrArg Subtype.val (h.symm_apply_apply z)⟩
    rw [this]
    exact hB.isOpenMap_subtype_val _ (isOpen_ball.preimage h.continuous)
  have hKB : K ⊆ B := by
    rintro _ ⟨y, -, rfl⟩
    exact (h.symm y).2
  have hOK : O ⊆ K := image_mono ball_subset_closedBall
  have hout : ∀ x ∉ O, x ∈ N := fun x hx => by
    by_contra hn
    exact hx ⟨h ⟨x, hNB hn⟩, mem_ball_zero_iff.2 (hRN ⟨x, hNB hn⟩ hn),
      congrArg Subtype.val (h.symm_apply_apply _)⟩
  let F : X → Circle := fun x =>
    if hx : x ∈ O then Circle.exp (θ' (h ⟨x, hKB (hOK hx)⟩)) else F₀ ⟨x, hout x hx⟩
  have hFK : ∀ x (hx : x ∈ K), F x = Circle.exp (θ' (h ⟨x, hKB hx⟩)) := fun x hx => by
    by_cases hxO : x ∈ O
    · exact dif_pos hxO
    rw [show F x = F₀ ⟨x, hout x hxO⟩ from dif_neg hxO]
    obtain ⟨y, hy, rfl⟩ := hx
    have hyR : ‖y‖ = 1 := (mem_closedBall_zero_iff.1 hy).antisymm
      (not_lt.1 fun hlt => hxO ⟨y, mem_ball_zero_iff.2 hlt, rfl⟩)
    have h1 : h ⟨j y, hKB ⟨y, hy, rfl⟩⟩ = y := h.apply_symm_apply y
    rw [h1, show θ' y = θ ⟨y, mem_sphere_zero_iff_norm.2 hyR⟩ from
      DFunLike.congr_fun hθ' ⟨y, mem_sphere_zero_iff_norm.2 hyR⟩]
    exact (congrFun hθ ⟨y, mem_sphere_zero_iff_norm.2 hyR⟩).symm
  have hc : ContinuousOn F (K ∪ Oᶜ) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK hO.isClosed_compl
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (Circle.exp.continuous.comp (θ'.continuous.comp (h.continuous.comp
        (continuous_subtype_val.subtype_mk fun x : K => hKB x.2)))).congr fun x => (hFK x x.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (F₀.continuous.comp (continuous_subtype_val.subtype_mk fun x : ↥Oᶜ => hout x x.2)).congr
        fun x => (dif_neg (c := (x : X) ∈ O) x.2 : F x = F₀ ⟨x, hout x x.2⟩).symm
  have huniv : K ∪ Oᶜ = univ := eq_univ_of_forall fun x =>
    (em (x ∈ O)).imp (fun hx => hOK hx) id
  refine ⟨⟨F, continuousOn_univ.1 (huniv ▸ hc)⟩, fun x => ?_⟩
  have hxO : (x : X) ∉ O := fun hx => x.2 (hKB (hOK hx))
  show F x = u x
  rw [show F x = F₀ ⟨x, hout x hxO⟩ from dif_neg hxO]
  exact (hF₀ x).2

/-- **A section of a covering extends over an open ball.** -/
theorem exists_section_extension_over_ball (hB : IsOpen B)
    (hball : Nonempty (↥B ≃ₜ ball (0 : ℂ × ℝ) 1)) {E : Type*} [TopologicalSpace E] {p : E → X}
    (hp : IsCoveringMap p) (σ : C(↥Bᶜ, E)) (hσ : ∀ x, p (σ x) = x) :
    ∃ τ : C(X, E), (∀ x, p (τ x) = x) ∧ ∀ x : ↥Bᶜ, τ x = σ x := by
  classical
  obtain ⟨h, hbound⟩ := exists_homeomorph_space hball
  have : CompactSpace ↥Bᶜ := isCompact_iff_compactSpace.1 hB.isClosed_compl.isCompact
  have hinj : InjOn p (range σ) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hσ, hσ] at hxy
    rw [Subtype.ext hxy]
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet (isCompact_range σ.continuous)
    (fun e _ => hp.continuous.continuousAt) fun e _ =>
      let ⟨U, hU, he, hi⟩ := hp.isLocalHomeomorph.isLocallyInjective e
      ⟨U, hU.mem_nhds he, hi⟩
  obtain ⟨V, hV, hσV, hVt⟩ := mem_nhdsSet_iff_exists.1 ht
  have hemb : IsOpenEmbedding (V.domRestrict p) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hp.continuous.comp continuous_subtype_val)
      (fun a b hab => Subtype.ext (htinj (hVt a.2) (hVt b.2) hab))
      (hp.isLocalHomeomorph.isOpenMap.comp hV.isOpenMap_subtype_val)
  let N : Set X := range (V.domRestrict p)
  let σ' : C(N, E) := ⟨fun x => (hemb.isEmbedding.toHomeomorph.symm x : V),
    continuous_subtype_val.comp hemb.isEmbedding.toHomeomorph.symm.continuous⟩
  have hσ'p : ∀ x : N, p (σ' x) = x := fun x =>
    congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply x)
  have hσ'V : ∀ x : N, σ' x ∈ V := fun x => (hemb.isEmbedding.toHomeomorph.symm x).2
  have hAN : ∀ x : ↥Bᶜ, ∃ hx : (x : X) ∈ N, σ' ⟨x, hx⟩ = σ x := fun x => by
    refine ⟨⟨⟨σ x, hσV (mem_range_self x)⟩, hσ x⟩, ?_⟩
    exact htinj (hVt (hσ'V _)) (hVt (hσV (mem_range_self x)))
      ((hσ'p _).trans (hσ x).symm)
  have hNB : Nᶜ ⊆ B := fun x hx => by_contra fun hxB => hx (hAN ⟨x, hxB⟩).1
  obtain ⟨R, hR, hRN⟩ := hbound _ hemb.isOpen_range.isClosed_compl hNB
  -- the lift over the ball
  let j : C(E3, X) := ⟨fun y => (h.symm y : X), continuous_subtype_val.comp h.symm.continuous⟩
  let shell : Set E3 := {y | R < ‖y‖}
  have hshell : IsPreconnected shell := by
    have hE : 1 < Module.rank ℝ E3 := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have : shell = (fun q : ℝ × E3 => q.1 • q.2) '' (Ioi R ×ˢ sphere 0 1) := by
      ext y
      constructor
      · intro hy
        have hy0 : ‖y‖ ≠ 0 := (hR.trans hy).ne'
        exact ⟨(‖y‖, ‖y‖⁻¹ • y), ⟨hy, by simp [norm_smul, hy0]⟩, by
          simp [smul_smul, mul_inv_cancel₀ hy0]⟩
      · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
        show R < ‖t • v‖
        have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
        rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg (hR.trans ht).le]
        exact ht
    rw [this]
    exact (isPreconnected_Ioi.prod (isPreconnected_sphere hE 0 1)).image _
      (continuous_fst.smul continuous_snd).continuousOn
  have hjN : ∀ y : E3, R ≤ ‖y‖ → j y ∈ N := fun y hy => by_contra fun hn => by
    have := hRN (h.symm y) hn
    rw [h.apply_symm_apply] at this
    linarith
  obtain ⟨y₀, hy₀⟩ : ∃ y : E3, ‖y‖ = R + 1 := exists_norm_eq E3 (by linarith)
  obtain ⟨L, ⟨hL0, hLp⟩, -⟩ := hp.existsUnique_continuousMap_lifts j y₀
    (σ' ⟨j y₀, hjN y₀ (by linarith)⟩) (hσ'p _)
  have hagree : ∀ y (hy : y ∈ shell), L y = σ' ⟨j y, hjN y (le_of_lt hy)⟩ := by
    have : PreconnectedSpace shell := isPreconnected_iff_preconnectedSpace.1 hshell
    intro y hy
    exact congrFun (hp.eq_of_comp_eq (L.continuous.comp continuous_subtype_val)
      (σ'.continuous.comp ((j.continuous.comp continuous_subtype_val).subtype_mk
        fun z : shell => hjN z (le_of_lt z.2)))
      (funext fun z => (congrFun hLp z.1).trans (hσ'p ⟨j z.1, hjN z.1 (le_of_lt z.2)⟩).symm)
      ⟨y₀, show R < ‖y₀‖ by linarith⟩ hL0) ⟨y, hy⟩
  -- glued
  let K : Set X := j '' closedBall 0 R
  have hK : IsClosed K := ((isCompact_closedBall _ _).image j.continuous).isClosed
  have hNK : ∀ x ∉ K, x ∈ N := fun x hx => by_contra fun hn =>
    hx ⟨h ⟨x, hNB hn⟩, mem_closedBall_zero_iff.2 (hRN ⟨x, hNB hn⟩ hn).le,
      congrArg Subtype.val (h.symm_apply_apply _)⟩
  let τ : X → E := fun x => if hx : x ∈ K then L (h ⟨x, by
      obtain ⟨y, -, rfl⟩ := hx
      exact (h.symm y).2⟩) else σ' ⟨x, hNK x hx⟩
  have hτB : ∀ x (hx : x ∈ B), τ x = L (h ⟨x, hx⟩) := fun x hx => by
    by_cases hxK : x ∈ K
    · exact dif_pos hxK
    rw [show τ x = σ' ⟨x, hNK x hxK⟩ from dif_neg hxK]
    have hsh : h ⟨x, hx⟩ ∈ shell := not_le.1 fun hle => hxK
      ⟨h ⟨x, hx⟩, mem_closedBall_zero_iff.2 hle, congrArg Subtype.val (h.symm_apply_apply _)⟩
    rw [hagree _ hsh]
    exact congrArg σ' (Subtype.ext (congrArg Subtype.val (h.symm_apply_apply ⟨x, hx⟩)).symm)
  have hτc : Continuous τ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ B
    · refine ContinuousOn.continuousAt (s := B) ?_ (hB.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (L.continuous.comp h.continuous).congr fun z => (hτB z z.2).symm
    · refine ContinuousOn.continuousAt (s := Kᶜ) ?_ (hK.isOpen_compl.mem_nhds fun hxK => hx ?_)
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (σ'.continuous.comp (continuous_subtype_val.subtype_mk
          fun z : ↥Kᶜ => hNK z z.2)).congr fun z =>
            (dif_neg (c := (z : X) ∈ K) z.2 : τ z = σ' ⟨z, hNK z z.2⟩).symm
      · obtain ⟨y, -, rfl⟩ := hxK
        exact (h.symm y).2
  refine ⟨⟨τ, hτc⟩, fun x => ?_, fun x => ?_⟩
  · show p (τ x) = x
    by_cases hx : x ∈ B
    · rw [hτB x hx]
      exact (congrFun hLp _).trans (congrArg Subtype.val (h.symm_apply_apply ⟨x, hx⟩))
    · rw [show τ x = σ' _ from dif_neg (c := x ∈ K) fun hxK => hx (by
        obtain ⟨y, -, rfl⟩ := hxK
        exact (h.symm y).2)]
      exact hσ'p _
  · have hxK : (x : X) ∉ K := fun hxK => x.2 (by
      obtain ⟨y, -, hy⟩ := hxK
      exact hy ▸ (h.symm y).2)
    show τ x = σ x
    rw [show τ x = σ' ⟨x, hNK x hxK⟩ from dif_neg hxK]
    exact (hAN x).2

end FloerTheory.BorderedUniqueness

end
