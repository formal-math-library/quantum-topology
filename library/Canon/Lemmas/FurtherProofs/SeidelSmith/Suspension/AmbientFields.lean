/-
Fields of endomorphisms of an embedded manifold from fields of the ambient space.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields of endomorphisms from the ambient space

Let a manifold be embedded in a normed space.  A field of endomorphisms of its tangent spaces is
smooth if it is the restriction of a smooth field of endomorphisms of the ambient space.  So fields
with given convex values on the tangent spaces of a closed subset exist if they exist near each of
its points.

## Main results

* `SeidelSmith.contDiffOn_coefficients_of_comp_eq`: restrictions are smooth.
* `SeidelSmith.exists_field_of_local`: fields given near the points of a closed subset.
-/

open Set Filter Function HeegaardFloer FloerAnalysis
open HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- A family of endomorphisms that smooth injective maps carry to a smooth family is smooth. -/
theorem contDiffAt_of_comp_eq_comp {A V E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : A → V →L[ℝ] E} {C : A → V →L[ℝ] V} {T : A → E →L[ℝ] E} {a : A}
    (hL : ContDiffAt ℝ ∞ L a) (ha : Injective (L a)) (hT : ContDiffAt ℝ ∞ T a)
    (h : ∀ᶠ b in 𝓝 a, (L b).comp (C b) = (T b).comp (L b)) : ContDiffAt ℝ ∞ C a := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨R, hR⟩ := exists_comp_eq_id ha
  have h1 : ContDiffAt ℝ ∞ (fun b => R.comp (L b)) a := contDiffAt_const.clm_comp hL
  have h2 : IsUnit (R.comp (L a)) := by
    rw [hR]
    exact isUnit_one
  have h3 : ContDiffAt ℝ ∞ (fun b => Ring.inverse (R.comp (L b))) a := by
    obtain ⟨u, hu⟩ := h2
    have h4 := contDiffAt_ringInverse ℝ u (n := (∞ : ℕ∞ω))
    rw [hu] at h4
    exact h4.comp a h1
  refine (h3.mul (contDiffAt_const.clm_comp (hT.clm_comp hL) :
    ContDiffAt ℝ ∞ (fun b => R.comp ((T b).comp (L b))) a)).congr_of_eventuallyEq ?_
  filter_upwards [h, h1.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds h2)] with b hb hu
  rw [← hb, ← ContinuousLinearMap.comp_assoc]
  exact (Ring.inverse_mul_cancel_left _ _ hu).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}

/-- **Restrictions of smooth fields of endomorphisms are smooth.** -/
theorem contDiffOn_coefficients_of_comp_eq (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x)) {T : E → E →L[ℝ] E}
    (hT : ContDiff ℝ ∞ T)
    {A : ∀ x : M, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hA : ∀ x v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x (A x v) =
      T (ι x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x v)) (x₀ : M) :
    ContDiffOn ℝ ∞ (coefficients (fun _ => A) x₀)
      (univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) := by
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hφ
  rintro ⟨s, y⟩ ⟨-, hy⟩
  have hsym : ∀ {y}, y ∈ φ.target → MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm y :=
    fun {y} hy => ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  have hL : ∀ {y}, y ∈ φ.target → ∀ v : Fin d → ℂ, fderiv ℝ (ι ∘ φ.symm) y v =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι (φ.symm y)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm y v) := by
    intro y hy v
    rw [← mfderiv_eq_fderiv, mfderiv_comp y ((hι _).mdifferentiableAt (by simp)) (hsym hy)]
    rfl
  have hg : ContDiffAt ℝ ∞ (ι ∘ φ.symm) y := by
    refine ContMDiffAt.contDiffAt ?_
    exact (hι _).comp y ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy))
  have hx : ∀ {y}, y ∈ φ.target → φ.symm y ∈ (chartAt (Fin d → ℂ) x₀).source := fun {y} hy => by
    rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
    exact φ.map_target hy
  have hinj' : Injective (fderiv ℝ (ι ∘ φ.symm) y) := fun v w hvw => by
    have h1 := mfderiv_extChartAt_comp_symm (hx hy)
    rw [φ.right_inv hy] at h1
    have h2 := congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ (φ.symm y))
      (hinj _ (((hL hy v).symm.trans hvw).trans (hL hy w)))
    exact ((ContinuousLinearMap.ext_iff.1 h1 v).symm.trans h2).trans
      (ContinuousLinearMap.ext_iff.1 h1 w)
  have hTg : ContDiffAt ℝ ∞ ((T ∘ ι ∘ φ.symm) ∘ Prod.snd) (s, y) :=
    (hT.contDiffAt.comp y hg).comp (s, y) contDiffAt_snd
  refine (contDiffAt_of_comp_eq_comp (L := fun p : ℝ × (Fin d → ℂ) => fderiv ℝ (ι ∘ φ.symm) p.2)
    (T := fun p => T (ι (φ.symm p.2))) ((hg.fderiv_right (m := ∞) (by simp)).comp (s, y)
      contDiffAt_snd) hinj' hTg ?_).contDiffWithinAt
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_target x₀).mem_nhds hy)] with p hp
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := mfderiv_extChartAt_symm_comp (hx hp)
  rw [φ.right_inv hp] at h1
  refine (hL hp _).trans ?_
  refine ((congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι (φ.symm p.2))
    (ContinuousLinearMap.ext_iff.1 h1 _)).trans (hA _ _)).trans
      (congrArg (T (ι (φ.symm p.2))) (hL hp v).symm)

variable [FiniteDimensional ℝ E]

/-- Near each point of an embedded manifold a smooth field of endomorphisms of the ambient space
projects to the tangent spaces. -/
theorem exists_local_projection (hemb : Topology.IsEmbedding ι)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x)) (x₀ : M) :
    ∃ B ∈ 𝓝 (ι x₀), ∃ G : E → E →L[ℝ] E, ContDiffOn ℝ ∞ G B ∧
      (∀ x, ι x ∈ B → ∀ v, G (ι x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x v) =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x v) ∧
      ∀ x, ι x ∈ B → ∀ w, ∃ v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x v = G (ι x) w := by
  obtain ⟨ρ, W, hW, hxW, hρ, hρι⟩ := exists_chart_leftInverse hι hinj x₀
  set c := chartAt (Fin d → ℂ) x₀
  have hxc : x₀ ∈ c.source := mem_chart_source _ x₀
  have hW₁ : IsOpen (W ∩ ρ ⁻¹' c.target) := hρ.continuousOn.isOpen_inter_preimage hW c.open_target
  have hk : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) ∞ (c.symm ∘ ρ) (W ∩ ρ ⁻¹' c.target) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (x := x₀)).comp
      (hρ.contMDiffOn.mono inter_subset_left) fun q hq => hq.2
  have hg : ContDiffOn ℝ ∞ (ι ∘ c.symm ∘ ρ) (W ∩ ρ ⁻¹' c.target) :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hk)
  have hgood := (hρι.and (c.open_source.mem_nhds hxc)).eventually_nhds
  rw [hemb.isInducing.nhds_eq_comap, eventually_comap] at hgood
  have hx₁ : ι x₀ ∈ W ∩ ρ ⁻¹' c.target := ⟨hxW, by
    rw [mem_preimage, hρι.self_of_nhds.2]
    exact c.map_source hxc⟩
  refine ⟨_, Filter.inter_mem (hW₁.mem_nhds hx₁) hgood, fun q => fderiv ℝ (ι ∘ c.symm ∘ ρ) q,
    (hg.fderiv_of_isOpen hW₁ (by simp)).mono inter_subset_left, fun x hx v => ?_, fun x hx w => ?_⟩
  · have h1 := hx.2 x rfl
    have h2 : (ι ∘ c.symm ∘ ρ) ∘ ι =ᶠ[𝓝 x] ι := by
      filter_upwards [h1] with z hz
      show ι (c.symm (ρ (ι z))) = ι z
      rw [hz.1.2, c.left_inv hz.2]
    have h3 := ((hg.contDiffAt (hW₁.mem_nhds hx.1)).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt.comp x ((hι x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun (h3.mfderiv.symm.trans h2.mfderiv_eq) v
  · have h1 : c.symm (ρ (ι x)) = x := by
      rw [(hx.2 x rfl).self_of_nhds.1.2, c.left_inv (hx.2 x rfl).self_of_nhds.2]
    have h2 : ∃ v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι (c.symm (ρ (ι x))) v =
        fderiv ℝ (ι ∘ c.symm ∘ ρ) (ι x) w := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp (ι x) ((hι _).mdifferentiableAt (by simp))
        ((hk.contMDiffAt (hW₁.mem_nhds hx.1)).mdifferentiableAt (by simp))]
      exact ⟨_, rfl⟩
    rwa [h1] at h2

/-- **Fields of endomorphisms from local ones.**  Let smooth fields of endomorphisms of the ambient
space, near each point of a closed subset of the manifold, have values in given convex sets on some
vectors, and let these consist of tangent vectors of the manifold.  Then a smooth field of
endomorphisms of the manifold has its values there. -/
theorem exists_field_of_local (hemb : Topology.IsEmbedding ι)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x)) {V : Set E} (hV : IsClosed V)
    (hVι : V ⊆ range ι) {τ : E → Set E} {c : E → E → Set E} (hc : ∀ q v, Convex ℝ (c q v))
    (hcι : ∀ x, ι x ∈ V → ∀ v ∈ τ (ι x), ∀ w ∈ c (ι x) v,
      ∃ w', mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x w' = w)
    (hloc : ∀ p ∈ V, ∃ U ∈ 𝓝 p, ∃ P : E → E →L[ℝ] E, ContDiffOn ℝ ∞ P U ∧
      ∀ q ∈ V ∩ U, ∀ v ∈ τ q, P q v ∈ c q v) :
    ∃ A : ∀ x : M, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      (∀ x₀, ContDiffOn ℝ ∞ (coefficients (fun _ => A) x₀)
        (univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) ∧
      ∀ x, ι x ∈ V → ∀ v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x v ∈ τ (ι x) →
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x (A x v) ∈
          c (ι x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x v) := by
  let D (x : M) : (Fin d → ℂ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x
  let t (q : E) : Set (E →L[ℝ] E) := {Q | (∀ x, ι x = q → ∀ v, ∃ w, D x w = Q (D x v)) ∧
    (q ∈ V → ∀ v ∈ τ q, Q v ∈ c q v)}
  have ht : ∀ q, Convex ℝ (t q) := fun q Q hQ Q' hQ' a b ha hb hab => by
    refine ⟨fun x hx v => ?_, fun hq v hv => hc q v (hQ.2 hq v hv) (hQ'.2 hq v hv) ha hb hab⟩
    obtain ⟨w, hw⟩ := hQ.1 x hx v
    obtain ⟨w', hw'⟩ := hQ'.1 x hx v
    exact ⟨a • w + b • w', by rw [map_add, map_smul, map_smul, hw, hw']; rfl⟩
  obtain ⟨Q, hQ⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) (n := ⊤) ht
    fun p => by
      by_cases hp : p ∈ V
      · obtain ⟨x₀, rfl⟩ := hVι hp
        obtain ⟨U, hU, P, hP, hPc⟩ := hloc _ hp
        obtain ⟨B, hB, G, hG, hGD, hGr⟩ := exists_local_projection hemb hι hinj x₀
        refine ⟨U ∩ B, Filter.inter_mem hU hB, fun q => (G q).comp (P q),
          ((hG.mono inter_subset_right).clm_comp (hP.mono inter_subset_left)).contMDiffOn,
          fun q hq => ⟨fun x hx v => ?_, fun hqV v hv => ?_⟩⟩
        · subst hx
          exact hGr x hq.2 _
        · obtain ⟨x, rfl⟩ := hVι hqV
          have h1 := hPc _ ⟨hqV, hq.1⟩ v hv
          obtain ⟨w, hw⟩ := hcι x hqV v hv _ h1
          have h2 : G (ι x) (P (ι x) v) = P (ι x) v := by
            rw [← hw]
            exact hGD x hq.2 w
          show G (ι x) (P (ι x) v) ∈ c (ι x) v
          rwa [h2]
      · exact ⟨Vᶜ, hV.isOpen_compl.mem_nhds hp, 0, contMDiffOn_const, fun q hq =>
          ⟨fun x _ v => ⟨0, map_zero _⟩, fun h => (hq h).elim⟩⟩
  have hT : ∀ x, ∃ T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∀ v, D x (T v) = Q (ι x) (D x v) :=
    fun x => by
      obtain ⟨R, hR⟩ := exists_comp_eq_id (L := D x) (hinj x)
      refine ⟨R.comp ((Q (ι x)).comp (D x)), fun v => ?_⟩
      obtain ⟨w, hw⟩ := (hQ (ι x)).1 x rfl v
      have h1 : R (D x w) = w := DFunLike.congr_fun hR w
      show D x (R (Q (ι x) (D x v))) = _
      rw [← hw, h1]
  choose A hA using hT
  refine ⟨A, contDiffOn_coefficients_of_comp_eq hι hinj Q.contMDiff.contDiff hA,
    fun x hx v hv => ?_⟩
  show D x (A x v) ∈ c (ι x) (D x v)
  rw [hA x v]
  exact (hQ (ι x)).2 hx _ hv

end SeidelSmith
