import Canon.Lemmas.HigherFusion.GappedBoundary.FingerFamily

/-!
# A local graph over the translated box directions

Near a point where the translated box directions are coordinates on a framed manifold, the
manifold is the graph of a smooth map over them.

## Main results

* `HigherFusion.Push.exists_localGraph`
-/

open Bundle Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.Push

open HigherBord

variable {n r : ℕ} {K : Fin n → ℕ} (P : Push n r)
  (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K 0)

/-- The translated box directions are coordinates near a point at which their derivative is
injective on the tangent vectors. -/
theorem exists_localGraph {y₀ : (Fin r → ℝ) × (Fin n → ℝ)} (hy : atVertex y₀ ∈ σ.M)
    (hiso : ∀ v ∈ verticalSpace σ.M (atVertex y₀), v.2 + fderiv ℝ P.shift y₀ v = 0 → v = 0) :
    ∃ (γ : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)) (O : Set (Fin n → ℝ))
      (W : Set ((Fin r → ℝ) × (Fin n → ℝ))),
      ContDiff ℝ ∞ γ ∧ IsOpen O ∧ IsOpen W ∧ y₀ ∈ W ∧ y₀.2 + P.shift y₀ ∈ O ∧
      (∀ u ∈ O, atVertex (γ u) ∈ σ.M ∧ (γ u).2 + P.shift (γ u) = u ∧
        (∀ e, fderiv ℝ γ u e ∈ verticalSpace σ.M (atVertex (γ u)) ∧
          (fderiv ℝ γ u e).2 + fderiv ℝ P.shift (γ u) (fderiv ℝ γ u e) = e) ∧
        ∀ v ∈ verticalSpace σ.M (atVertex (γ u)),
          fderiv ℝ γ u (v.2 + fderiv ℝ P.shift (γ u) v) = v) ∧
      ∀ y ∈ W, atVertex y ∈ σ.M →
        y.2 + P.shift y ∈ O ∧ γ (y.2 + P.shift y) = y := by
  obtain ⟨-, d, F, hd, hF, hmaps, -⟩ := σ.submersion _ hy
  obtain ⟨hFs, -, U, hUo, hxU, hMU⟩ := id hF
  set x₀ := (atVertex y₀).toAmbient with hx₀
  let pr : Ambient r n 0 →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let S : Ambient r n 0 → Fin n → ℝ := fun e => (pr e).2 + P.shift (pr e)
  have hS : ContDiff ℝ ∞ S := (contDiff_snd.comp pr.contDiff).add
      (P.contDiff_shift.comp pr.contDiff)
  let G : Ambient r n 0 → (Fin d → ℝ) × (Fin n → ℝ) := fun e => (F e, S e)
  have hG : ContDiff ℝ ∞ G := hFs.prodMk hS
  have hdG : ∀ e, fderiv ℝ G x₀ e =
      (fderiv ℝ F x₀ e, (pr e).2 + fderiv ℝ P.shift y₀ (pr e)) := fun e => by
    have hη : HasFDerivAt (fun a => P.shift (pr a)) ((fderiv ℝ P.shift y₀).comp pr) x₀ :=
      (P.contDiff_shift.differentiable (by simp) y₀).hasFDerivAt.comp x₀ pr.hasFDerivAt
    have h : HasFDerivAt G _ x₀ := (hFs.differentiable (by simp) x₀).hasFDerivAt.prodMk
      ((((ContinuousLinearMap.snd ℝ _ _).comp pr).hasFDerivAt).add hη)
    rw [h.fderiv]
    rfl
  have hinj : Function.Injective (fderiv ℝ G x₀) := by
    refine (injective_iff_map_eq_zero _).2 fun e he => ?_
    rw [hdG] at he
    have he₁ : fderiv ℝ F x₀ e = 0 := congrArg Prod.fst he
    have h0 : e.2.2 = 0 := funext fun i => by
      have := hmaps e he₁
      simpa [simplexDirection, simplexProj, Fin.fin_one_eq_zero i] using this
    have hv : pr e ∈ verticalSpace σ.M (atVertex y₀) := by
      show (e.1, e.2.1, (0 : Fin 1 → ℝ)) ∈ tangentSpace (Total.toAmbient '' σ.M) x₀
      rw [tangentSpace_eq_ker hF (Set.mem_image_of_mem _ hy), ← h0]
      exact LinearMap.mem_ker.2 he₁
    have hpr := hiso _ hv (congrArg Prod.snd he)
    exact Prod.ext (congrArg Prod.fst hpr :) (Prod.ext (congrArg Prod.snd hpr :) h0)
  have hrank : Module.finrank ℝ (Ambient r n 0) =
      Module.finrank ℝ ((Fin d → ℝ) × (Fin n → ℝ)) := by
    simp [Module.finrank_prod] at hd ⊢
    omega
  let L : Ambient r n 0 ≃L[ℝ] (Fin d → ℝ) × (Fin n → ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ G x₀ : Ambient r n 0 →ₗ[ℝ] _)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩
      ).toContinuousLinearEquiv
  let q : Ambient r n 0 → Ambient r n 0 := fun e => L.symm (G e)
  have hq : ContDiff ℝ ∞ q := L.symm.contDiff.comp hG
  have hdq : ∀ v, fderiv ℝ q x₀ v = v := fun v => by
    have h : HasFDerivAt q _ x₀ :=
      L.symm.hasFDerivAt.comp x₀ (hG.differentiable (by simp) x₀).hasFDerivAt
    rw [h.fderiv]
    exact L.symm_apply_apply v
  obtain ⟨τ, hτ, hτq, hqτ⟩ := exists_smooth_localInverse hq hdq
  let ψ : (Fin n → ℝ) → Ambient r n 0 := fun u => τ (L.symm (0, u))
  have hψ : ContDiff ℝ ∞ ψ := hτ.comp (L.symm.contDiff.comp (contDiff_prodMk_right _))
  have hF0 : F x₀ = 0 := hF.apply_eq_zero (Set.mem_image_of_mem _ hy)
  set z := y₀.2 + P.shift y₀
  have hqz : L.symm (0, z) = q x₀ := congrArg L.symm (Prod.ext hF0.symm rfl)
  have hψz : ψ z = x₀ := by
    show τ (L.symm (0, z)) = x₀
    rw [hqz]
    exact hτq.self_of_nhds
  have hev : ∀ᶠ u in 𝓝 z, q (ψ u) = L.symm (0, u) ∧ ψ u ∈ U := by
    have hc : Tendsto (fun u : Fin n → ℝ => L.symm ((0 : Fin d → ℝ), u)) (𝓝 z) (𝓝 (q x₀)) :=
      hqz ▸ (L.symm.continuous.comp (Continuous.prodMk_right _)).continuousAt
    exact (hc.eventually hqτ).and
      (hψ.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds (hψz.symm ▸ hxU)))
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hev
  have honeVal : ∀ s : ExtSimplex 0, s.1 = fun _ : Fin 1 => (1 : ℝ) := fun s =>
    funext fun i => by simpa [Fin.fin_one_eq_zero i] using s.2
  let γ : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ) := fun u => pr (ψ u)
  have hγ : ContDiff ℝ ∞ γ := pr.contDiff.comp hψ
  have hmem : ∀ u ∈ O, atVertex (γ u) ∈ σ.M ∧ (atVertex (γ u)).toAmbient = ψ u ∧
      (γ u).2 + P.shift (γ u) = u := fun u hu => by
    obtain ⟨h₁, h₂⟩ := hO u hu
    have hG' : G (ψ u) = (0, u) := L.symm.injective h₁
    obtain ⟨⟨x, hx, hxψ⟩, -⟩ := (Set.ext_iff.1 hMU (ψ u)).2 ⟨congrArg Prod.fst hG', h₂⟩
    have hxy : atVertex (γ u) = x := by
      rw [← atVertex_fst x]
      exact congrArg atVertex (congrArg pr hxψ).symm
    exact ⟨hxy ▸ hx, hxy ▸ hxψ, congrArg Prod.snd hG'⟩
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hτq
  let em : (Fin r → ℝ) × (Fin n → ℝ) → Ambient r n 0 := fun y => (y.1, y.2, fun _ => 1)
  have hem : Continuous em := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hem₀ : ∀ y, (atVertex y).toAmbient = em y := fun y =>
    Prod.ext rfl (Prod.ext rfl (honeVal _))
  refine ⟨γ, O, em ⁻¹' (N ∩ U) ∩ (fun y => y.2 + P.shift y) ⁻¹' O, hγ, hOo,
    ((hNo.inter hUo).preimage hem).inter
      (hOo.preimage (continuous_snd.add P.contDiff_shift.continuous)),
    ⟨⟨hem₀ y₀ ▸ hxN, hem₀ y₀ ▸ hxU⟩, hzO⟩, hzO, fun u hu => ?_, fun y hy' hyM => ?_⟩
  · obtain ⟨huM, -, huS⟩ := hmem u hu
    have hline : ∀ e : Fin n → ℝ, HasDerivAt (fun ε : ℝ => u + ε • e) e 0 := fun e => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add u
    have hγd : ∀ e, HasDerivAt (fun ε : ℝ => γ (u + ε • e)) (fderiv ℝ γ u e) 0 := fun e =>
      (hγ.differentiable (by simp) u).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline e) (by simp)
    have hnear : ∀ e : Fin n → ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), u + ε • e ∈ O := fun e =>
      (hline e).continuousAt.preimage_mem_nhds (by simpa using hOo.mem_nhds hu)
    have hγ₁ : ∀ e, HasDerivAt (fun ε : ℝ => (γ (u + ε • e)).1) (fderiv ℝ γ u e).1 0 := fun e =>
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt 0 (hγd e)
    have hγ₂ : ∀ e, HasDerivAt (fun ε : ℝ => (γ (u + ε • e)).2) (fderiv ℝ γ u e).2 0 := fun e =>
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt 0 (hγd e)
    have hV : ∀ e, fderiv ℝ γ u e ∈ verticalSpace σ.M (atVertex (γ u)) := fun e => by
      show ((fderiv ℝ γ u e).1, (fderiv ℝ γ u e).2, (0 : Fin 1 → ℝ)) ∈ tangentSpace _ _
      refine mem_tangentSpace_of_hasDerivAt (γ := fun ε => em (γ (u + ε • e))) ?_
        (by simp [hem₀]) ((hnear e).mono fun ε hε => hem₀ _ ▸ Set.mem_image_of_mem _ (hmem _ hε).1)
      exact (hγ₁ e).prodMk ((hγ₂ e).prodMk (hasDerivAt_const _ _))
    have hid : ∀ e, (fderiv ℝ γ u e).2 + fderiv ℝ P.shift (γ u) (fderiv ℝ γ u e) = e := fun e => by
      have h : HasDerivAt (fun ε : ℝ => (γ (u + ε • e)).2 + P.shift (γ (u + ε • e)))
          ((fderiv ℝ γ u e).2 + fderiv ℝ P.shift (γ u) (fderiv ℝ γ u e)) 0 :=
        (hγ₂ e).add ((P.contDiff_shift.differentiable (by simp) (γ u)).hasFDerivAt
          |>.comp_hasDerivAt_of_eq 0 (hγd e) (by simp))
      exact h.unique ((hline e).congr_of_eventuallyEq ((hnear e).mono fun ε hε => (hmem _ hε).2.2))
    refine ⟨huM, huS, fun e => ⟨hV e, hid e⟩, fun v hv => ?_⟩
    have hinj' : Function.Injective (fderiv ℝ γ u).toLinearMap :=
      fun a b hab => by rw [← hid a, ← hid b, show fderiv ℝ γ u a = fderiv ℝ γ u b from hab]
    have hrange : LinearMap.range (fderiv ℝ γ u).toLinearMap =
        verticalSpace σ.M (atVertex (γ u)) := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨e, rfl⟩
        exact hV e
      · rw [LinearMap.finrank_range_of_inj hinj', σ.finrank_verticalSpace huM, Module.finrank_pi,
          Fintype.card_fin]
    obtain ⟨e, rfl⟩ := hrange.symm ▸ hv
    exact congrArg (fderiv ℝ γ u) (hid e)
  · obtain ⟨⟨hyN, hyU⟩, hyO⟩ := hy'
    refine ⟨hyO, ?_⟩
    have hF' : F (em y) = 0 := by
      rw [← hem₀]
      exact ((Set.ext_iff.1 hMU _).1 ⟨Set.mem_image_of_mem _ hyM, (hem₀ y).symm ▸ hyU⟩).1
    have : q (em y) = L.symm (0, y.2 + P.shift y) := congrArg L.symm (Prod.ext hF' rfl)
    show pr (τ (L.symm (0, y.2 + P.shift y))) = y
    rw [← this, hN _ hyN]
    rfl

end HigherFusion.Push
