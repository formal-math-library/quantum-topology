/-
A disc in a surface through the points of a disc tangent to it.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.ContactEmbedding
import Canon.Lemmas.FurtherProofs.LaszloCone.LocalInverse

/-!
# Moving a disc into a level surface

A disc in a contact manifold that is tangent to the contact plane at its centre is moved along the
Reeb vector of the centre into a surface that is transverse to this vector.  Its points on the
surface do not move.

## Main result

* `FurtherProofs.ContactClass.IsContactEmbedding.exists_disc`: the disc.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : ℕ} {A : Ambient N}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ι : M → Space N} {r : Space N → M}

/-- **A disc in a level surface** through the points of a disc on it. -/
theorem IsContactEmbedding.exists_disc (h : IsContactEmbedding A α ι r) {χ : ℂ → M}
    (hχ : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ χ z)
    (hχ' : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0))
    (hplane : ∀ z, α (χ 0) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 z] = 0) {f : Space N → ℝ}
    (hf : ∀ᶠ y in 𝓝 (ι (χ 0)), ContDiffAt ℝ ∞ f y) (hf0 : f (ι (χ 0)) = 0)
    (hfR : fderiv ℝ f (ι (χ 0)) (A.reeb (ι (χ 0))) ≠ 0) :
    ∃ χ' : ℂ → M, (∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ χ' z) ∧
      (∀ᶠ z in 𝓝 0, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ' z)) ∧
      (∀ᶠ z in 𝓝 0, f (ι (χ' z)) = 0) ∧ ∀ᶠ z in 𝓝 0, f (ι (χ z)) = 0 → χ' z = χ z := by
  have hw : ι (χ 0) ∈ A.carrier := h.range_eq ▸ mem_range_self _
  set R := A.reeb (ι (χ 0)) with hRdef
  obtain ⟨hTR, haR, -⟩ := A.reeb_spec hw
  let X : ℂ → Space N := ι ∘ χ
  have hX : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ X z := hχ.mono fun z hz =>
    ((h.contMDiff _).comp z hz).contDiffAt
  have hXd : ∀ v, fderiv ℝ X 0 v = spaceDeriv ι (χ 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 v) := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply 0 ((h.contMDiff _).mdifferentiableAt (by simp))
      (hχ.self_of_nhds.mdifferentiableAt (by simp)) v
  -- the move along the Reeb vector
  let q : ℂ × ℝ → Space N := fun p => X p.1 + p.2 • R
  have hq0 : q 0 = ι (χ 0) := by simp [q, X]
  have hq : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ q p := by
    filter_upwards [(continuous_fst.tendsto' (0 : ℂ × ℝ) 0 rfl).eventually hX] with p hp
    exact (hp.comp p contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  have hqt : Tendsto q (𝓝 0) (𝓝 (ι (χ 0))) := hq0 ▸ hq.self_of_nhds.continuousAt.tendsto
  have hΦ : ∀ y ∈ A.dom, ContDiffAt ℝ ∞ A.Φ y := fun y hy =>
    (A.contDiffOn_Φ y hy).contDiffAt (A.isOpen_dom.mem_nhds hy)
  have hdom : ∀ᶠ p in 𝓝 0, q p ∈ A.dom := hqt.eventually
    (A.isOpen_dom.mem_nhds (A.subset_dom hw))
  have hΦt : Tendsto (fun p => A.Φ (q p)) (𝓝 0) (𝓝 (ι (χ 0))) := by
    have h1 := (hΦ _ (A.subset_dom hw)).continuousAt.tendsto
    rw [A.Φ_eq _ hw] at h1
    exact h1.comp hqt
  let Θ : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, f (A.Φ (q p)))
  have hΘ : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ Θ p := by
    filter_upwards [hq, hdom, hΦt.eventually hf] with p h1 h2 h3
    exact contDiffAt_fst.prodMk (h3.comp p ((hΦ _ h2).comp p h1))
  have hΘ0 : Θ 0 = 0 := by
    simp only [Θ, hq0, A.Φ_eq _ hw, hf0]
    rfl
  have hqd : HasFDerivAt q (((fderiv ℝ X 0).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight R) 0 :=
    HasFDerivAt.add (HasFDerivAt.comp (g := X) (f := Prod.fst) (0 : ℂ × ℝ)
      (hX.self_of_nhds.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst)
      (hasFDerivAt_snd.smul_const R)
  have hΦd : HasFDerivAt (fun p => A.Φ (q p)) ((A.T (ι (χ 0))).comp _) 0 :=
    HasFDerivAt.comp (0 : ℂ × ℝ) (by
      rw [hq0]
      exact ((hΦ _ (A.subset_dom hw)).differentiableAt (by simp)).hasFDerivAt) hqd
  have hfd : HasFDerivAt (fun p => f (A.Φ (q p))) ((fderiv ℝ f (ι (χ 0))).comp _) 0 :=
    HasFDerivAt.comp (0 : ℂ × ℝ) (by
      rw [hq0, A.Φ_eq _ hw]
      exact (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt) hΦd
  have hΘd : ∀ p, fderiv ℝ Θ 0 p =
      (p.1, fderiv ℝ f (ι (χ 0)) (A.T (ι (χ 0)) (fderiv ℝ X 0 p.1 + p.2 • R))) := fun p => by
    rw [(hasFDerivAt_fst.prodMk hfd).fderiv]
    rfl
  have hinj : Injective (fderiv ℝ Θ 0) := (injective_iff_map_eq_zero _).2 fun p hp => by
    rw [hΘd] at hp
    obtain ⟨h1, h2⟩ := Prod.mk.inj hp
    rw [h1, map_zero, zero_add, map_smul, map_smul, hTR] at h2
    exact Prod.ext h1 ((smul_eq_zero.1 h2).resolve_right hfR)
  obtain ⟨ψ, hψ0, hψ, hψΘ, hΘψ⟩ := LaszloCone.exists_localInverse hΘ0 hΘ
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  let τ : ℂ → ℝ := fun z => (ψ (z, 0)).2
  have hz : Tendsto (fun z : ℂ => (z, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hτ : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ τ z := (hz.eventually hψ).mono fun z hz =>
    contDiffAt_snd.comp z (hz.comp z (contDiffAt_id.prodMk contDiffAt_const))
  have hτ0 : τ 0 = 0 := by
    show (ψ 0).2 = 0
    rw [hψ0]
    rfl
  have hψτ : ∀ᶠ z in 𝓝 0, f (A.Φ (q (z, τ z))) = 0 := by
    filter_upwards [hz.eventually hψΘ] with z hz
    obtain ⟨h1, h2⟩ := Prod.mk.inj hz
    rwa [show ψ (z, 0) = (z, τ z) from Prod.ext h1 rfl] at h2
  have hzτ : Tendsto (fun z => (z, τ z)) (𝓝 0) (𝓝 0) := by
    have h1 := (continuousAt_id.prodMk hτ.self_of_nhds.continuousAt).tendsto
    simp only [id, hτ0] at h1
    exact h1
  have hq1 : ∀ z, q (z, 0) = ι (χ z) := fun z => by simp [q, X]
  have hs : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => r (q (z, τ z))) z := by
    filter_upwards [hzτ.eventually (hq.and hdom), hτ] with z h1 h2
    exact (h.contMDiffOn.contMDiffAt (A.isOpen_dom.mem_nhds h1.2)).comp z
      (h1.1.comp z (contDiffAt_id.prodMk h2)).contMDiffAt
  refine ⟨fun z => r (q (z, τ z)), hs, ?_, ?_, ?_⟩
  · -- the disc is immersed
    let Y : ℂ → Space N := fun z => A.Φ (q (z, τ z))
    have hY : ContDiffAt ℝ ∞ Y 0 := by
      have h1 := ((hzτ.eventually (hq.and hdom)).and hτ).self_of_nhds
      exact ContDiffAt.comp (g := fun p => A.Φ (q p)) (f := fun z => (z, τ z)) 0
        ((hΦ _ h1.1.2).comp _ h1.1.1) (contDiffAt_id.prodMk h1.2)
    have hYd : ∀ v, fderiv ℝ Y 0 v = fderiv ℝ X 0 v + fderiv ℝ τ 0 v • R := fun v => by
      have h0 : ((0 : ℂ), τ 0) = 0 := by rw [hτ0]; rfl
      have h1 := HasFDerivAt.comp (g := fun p => A.Φ (q p)) (f := fun z : ℂ => (z, τ z)) (0 : ℂ)
        (by rw [h0]; exact hΦd)
        ((hasFDerivAt_id (0 : ℂ)).prodMk
          (hτ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
      have h2 : fderiv ℝ Y 0 v = A.T (ι (χ 0)) (fderiv ℝ X 0 v + fderiv ℝ τ 0 v • R) :=
        congrArg (fun L : ℂ →L[ℝ] Space N => L v) h1.fderiv
      rw [h2, map_add, map_smul, hTR, hXd, h.T_apply]
    have hYi : Injective (fderiv ℝ Y 0) := (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [hYd] at hv
      have h1 : A.a (ι (χ 0)) (fderiv ℝ X 0 v) = 0 := by
        rw [hXd]
        exact (h.a_apply _ _).trans (hplane v)
      have h2 := congrArg (A.a (ι (χ 0))) hv
      rw [map_add, map_smul, h1, haR, map_zero, zero_add, smul_eq_mul, mul_one] at h2
      rw [h2, zero_smul, add_zero, hXd] at hv
      exact (injective_iff_map_eq_zero _).1 hχ' v
        ((injective_iff_map_eq_zero _).1 (h.injective (χ 0)) _ hv)
    filter_upwards [hs, (hY.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds hYi)] with z h1 h2 v v' hv
    refine h2 ?_
    have h3 : Y = ι ∘ fun z => r (q (z, τ z)) := funext fun z => h.Φ_eq _
    have h4 : ∀ v, fderiv ℝ Y z v = spaceDeriv ι (r (q (z, τ z)))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => r (q (z, τ z))) z v) := fun v => by
      rw [h3, ← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply z ((h.contMDiff _).mdifferentiableAt (by simp))
        (h1.mdifferentiableAt (by simp)) v
    exact (h4 v).trans ((congrArg _ hv).trans (h4 v').symm)
  · filter_upwards [hψτ] with z hz
    rwa [← h.Φ_eq]
  · filter_upwards [hz.eventually hΘψ] with z hz hz0
    have h1 : Θ (z, 0) = (z, 0) := by
      simp only [Θ, hq1, h.Φ_eq, h.leftInverse (χ z), hz0]
    rw [h1] at hz
    have h2 : τ z = 0 := congrArg Prod.snd hz
    rw [h2, hq1, h.leftInverse]

end FurtherProofs.ContactClass
