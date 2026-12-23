/-
Maps into vector spaces that blow a manifold down.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BlowDown

/-!
# A criterion for blow-downs

Let `α` and `β` be functions on a complex vector space with independent derivatives.  A holomorphic
map into the vector space which has an inverse off the common zeros of `α` and `β` blows a manifold
down, if `β / α` extends to a function of the manifold whose derivative is injective on the kernel
of the derivative of the map.

## Main definitions

* `SeidelSmith.IsBlowDownMap O f e r α β V`: the hypotheses on the map `r`.

## Main results

* `SeidelSmith.exists_linearCoordinates`: there are coordinates in which `α` and `β` are linear.
* `SeidelSmith.IsBlowDownMap.exists_blowDown`: the criterion.
-/

open Set Function HeegaardFloer SymplecticKhovanov
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Two independent linear functions have a dual basis. -/
theorem exists_dual_pair {f g : F →L[ℂ] ℂ} {u v : F} (h : g v * f u ≠ f v * g u) :
    ∃ v₁ v₂, f v₁ = 1 ∧ g v₁ = 0 ∧ f v₂ = 0 ∧ g v₂ = 1 := by
  have hD := sub_ne_zero.2 h
  set D := g v * f u - f v * g u with hD'
  refine ⟨D⁻¹ • (g v • u - g u • v), D⁻¹ • (f u • v - f v • u), ?_, ?_, ?_, ?_⟩
  · rw [map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_comm (g u), ← hD', inv_mul_cancel₀ hD]
  · rw [map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_comm (g u), sub_self, mul_zero]
  · rw [map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_comm (f u), sub_self, mul_zero]
  · rw [map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_comm (f u), ← hD', inv_mul_cancel₀ hD]

/-- Two functions with independent derivatives are linear in suitable coordinates. -/
theorem exists_linearCoordinates [CompleteSpace F] {α β : F → ℂ} (hα : ContDiff ℂ ω α)
    (hβ : ContDiff ℂ ω β) {w v₁ v₂ : F} (h1 : fderiv ℂ α w v₁ = 1) (h2 : fderiv ℂ β w v₁ = 0)
    (h3 : fderiv ℂ α w v₂ = 0) (h4 : fderiv ℂ β w v₂ = 1) :
    ∃ θ : F → F, ContDiff ℂ ω θ ∧ (∀ u, fderiv ℂ α w (θ u) = α u) ∧
      (∀ u, fderiv ℂ β w (θ u) = β u) ∧ fderiv ℂ θ w = ContinuousLinearMap.id ℂ F ∧
        ∃ V ∈ 𝓝 w, InjOn θ V ∧ ∀ u ∈ V, Bijective (fderiv ℂ θ u) := by
  let θ : F → F := fun u => u + ((α u - fderiv ℂ α w u) • v₁ + (β u - fderiv ℂ β w u) • v₂)
  have hθ : ContDiff ℂ ω θ := contDiff_id.add (((hα.sub (fderiv ℂ α w).contDiff).smul
    contDiff_const).add ((hβ.sub (fderiv ℂ β w).contDiff).smul contDiff_const))
  have hd : fderiv ℂ θ w = ContinuousLinearMap.id ℂ F := by
    have hs : ∀ (f : F → ℂ) (v : F), ContDiff ℂ ω f →
        HasFDerivAt (fun u => (f u - fderiv ℂ f w u) • v) (0 : F →L[ℂ] F) w := fun f v hf => by
      have h := ((hf.differentiable (by simp) w).hasFDerivAt.sub
        (fderiv ℂ f w).hasFDerivAt).smul_const v
      rwa [sub_self, ContinuousLinearMap.zero_smulRight] at h
    have h := (hasFDerivAt_id w).add ((hs α v₁ hα).add (hs β v₂ hβ))
    rw [add_zero, add_zero] at h
    exact h.fderiv
  refine ⟨θ, hθ, fun u => ?_, fun u => ?_, hd, ?_⟩
  · simp [θ, h1, h3]
  · simp [θ, h2, h4]
  · have h5 := hθ.contDiffAt.hasStrictFDerivAt (x := w) (by simp)
    rw [hd] at h5
    let φ := HasStrictFDerivAt.toOpenPartialHomeomorph (f' := ContinuousLinearEquiv.refl ℂ F) θ h5
    have h6 : ∀ᶠ u in 𝓝 w, fderiv ℂ θ u ∈ range ((↑) : (F ≃L[ℂ] F) → F →L[ℂ] F) :=
      (hθ.continuous_fderiv (by simp)).continuousAt.eventually (by
        rw [hd]
        exact (ContinuousLinearEquiv.refl ℂ F).nhds)
    refine ⟨φ.source ∩ {u | fderiv ℂ θ u ∈ range ((↑) : (F ≃L[ℂ] F) → F →L[ℂ] F)},
      Filter.inter_mem (φ.open_source.mem_nhds h5.mem_toOpenPartialHomeomorph_source) h6,
      φ.injOn.mono inter_subset_left, ?_⟩
    rintro u ⟨-, e, he⟩
    rw [← he]
    exact e.bijective

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The map `r` has an inverse off the common zeros of `α` and `β`, over a neighbourhood `V` of the
value at `e`.  The function `f` extends `α / β`, and near `e` the quotient `β / α` extends to a
function which is a coordinate where `r` is none. -/
structure IsBlowDownMap (O : Set X) (f : X → ℂ) (e : X) (r : X → F) (α β : F → ℂ) (V : Set F) :
    Prop where
  finrank_eq : Module.finrank ℂ F = d
  contMDiff : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ r
  contDiff_fst : ContDiff ℂ ω α
  contDiff_snd : ContDiff ℂ ω β
  exists_mul_ne : ∃ u v,
    fderiv ℂ β (r e) v * fderiv ℂ α (r e) u ≠ fderiv ℂ α (r e) v * fderiv ℂ β (r e) u
  eq_zero : α (r e) = 0
  mem_nhds : V ∈ 𝓝 (r e)
  exists_eq : ∀ w ∈ V, α w ≠ 0 ∨ β w ≠ 0 → ∃ x, r x = w
  eq_of_eq : ∀ x y, r x ∈ V → α (r x) ≠ 0 ∨ β (r x) ≠ 0 → r x = r y → x = y
  eq_zero_of_derivAt : ∀ x, r x ∈ V → α (r x) ≠ 0 ∨ β (r x) ≠ 0 → ∀ v : Fin d → ℂ,
    derivAt r x v = 0 → v = 0
  mem_of_ne_zero : ∀ x, β (r x) ≠ 0 → x ∈ O
  mul_eq : ∀ x ∈ O, f x * β (r x) = α (r x)
  exists_slope : ∃ (c : X → ℂ) (W : Set X), IsOpen W ∧ e ∈ W ∧
    (∀ x ∈ W, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ c x ∧ β (r x) = α (r x) * c x) ∧
      ∀ v : Fin d → ℂ, derivAt r e v = 0 → derivAt c e v = 0 → v = 0

namespace IsBlowDownMap

variable {O : Set X} {f : X → ℂ} {e : X} {r : X → F} {α β : F → ℂ} {V₀ : Set F}

/-- **A criterion for blow-downs.** -/
theorem exists_blowDown [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [FiniteDimensional ℂ F]
    (h : IsBlowDownMap (d := d) O f e r α β V₀) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {S : Set ℝ} (hJ : ∀ s ∈ S, ∀ x, r x ∈ V₀ → ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      derivAt r x (J s x v) = Complex.I • derivAt r x v) :
    ∃ B : BlowDown J O f e F, B.times = S ∧ (∀ x, B.fst (B.toFun x) = α (r x)) ∧
      ∃ V ∈ 𝓝 (r e), r ⁻¹' V ⊆ B.source := by
  have hr := h.contMDiff
  have hα := h.contDiff_fst
  have hβ := h.contDiff_snd
  obtain ⟨u, v, hαβ⟩ := h.exists_mul_ne
  obtain ⟨c, W, hW, heW, hc, hker⟩ := h.exists_slope
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have : Nonempty X := ⟨e⟩
  obtain ⟨v₁, v₂, h1, h2, h3, h4⟩ := exists_dual_pair hαβ
  obtain ⟨θ, hθ, hθα, hθβ, hθd, V₁, hV₁, hθi, hθb⟩ := exists_linearCoordinates hα hβ h1 h2 h3 h4
  obtain ⟨V, hV, hVo, heV⟩ := mem_nhds_iff.1 (Filter.inter_mem hV₁ h.mem_nhds)
  let U : Set X := {q | r q ∈ V ∧ (α (r q) ≠ 0 ∨ β (r q) ≠ 0)}
  have hU : IsOpen U := (hVo.preimage hr.continuous).inter
    ((isOpen_ne_fun (hα.continuous.comp hr.continuous) continuous_const).union
      (isOpen_ne_fun (hβ.continuous.comp hr.continuous) continuous_const))
  have hUi : InjOn (θ ∘ r) U := fun q hq q' hq' hqq' =>
    h.eq_of_eq q q' (hV hq.1).2 hq.2 (hθi (hV hq.1).1 (hV hq'.1).1 hqq')
  have hθr : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ (θ ∘ r) :=
    ((hθ.restrict_scalars ℝ).of_le (by exact_mod_cast le_top)).contMDiff.comp hr
  have hdθ : ∀ q v, derivAt (θ ∘ r) q v = fderiv ℂ θ (r q) (derivAt r q v) := fun q v =>
    congrArg (fun L => L v) (((hθ.differentiable (by simp) (r q)).hasFDerivAt.restrictScalars
      ℝ).hasMFDerivAt.comp q (hr.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hbij : ∀ {L : (Fin d → ℂ) →L[ℝ] F}, (∀ v, L v = 0 → v = 0) → Bijective L := fun {L} hL =>
    have hL' : Injective L.toLinearMap := (injective_iff_map_eq_zero _).2 hL
    ⟨hL', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_real_of_complex, finrank_real_of_complex, h.finrank_eq,
        Module.finrank_fin_fun])).1 hL'⟩
  have hloc : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ (θ ∘ r) q := fun q hq =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hθr q)
        (hbij fun v hv => h.eq_zero_of_derivAt q (hV hq.1).2 hq.2 v
          ((hθb _ (hV hq.1).1).1 ((hdθ q v).symm.trans (hv.trans (map_zero _).symm))))
  have hkey : ∀ y ∈ θ '' V, fderiv ℂ α (r e) y ≠ 0 ∨ fderiv ℂ β (r e) y ≠ 0 →
      ∃ q ∈ U, (θ ∘ r) q = y := by
    rintro _ ⟨w, hw, rfl⟩ hy
    rw [hθα, hθβ] at hy
    obtain ⟨q, rfl⟩ := h.exists_eq w (hV hw).2 hy
    exact ⟨q, ⟨hw, hy⟩, rfl⟩
  have hslope : Bijective (derivAt (E := Fin d → ℂ)
      (fun q => (θ ∘ r) q + (c q - fderiv ℂ β (r e) ((θ ∘ r) q)) • v₂) e) := by
    let Φ : F × ℂ →L[ℂ] F := ContinuousLinearMap.fst ℂ F ℂ + (ContinuousLinearMap.snd ℂ F ℂ -
      (fderiv ℂ β (r e)).comp (ContinuousLinearMap.fst ℂ F ℂ)).smulRight v₂
    have hre := (hr.mdifferentiableAt (by simp) (x := e)).hasMFDerivAt
    have hce := ((hc e heW).1.mdifferentiableAt (by simp)).hasMFDerivAt
    have hθe := (hθr.mdifferentiableAt (by simp) (x := e)).hasMFDerivAt
    have hT := (Φ.restrictScalars ℝ).hasMFDerivAt.comp e (I' := 𝓘(ℝ, F × ℂ))
      (f := fun q => ((θ ∘ r) q, c q)) ⟨hθe.1.prodMk hce.1, hθe.2.prodMk hce.2⟩
    refine hbij fun v hv => ?_
    have h5 : derivAt r e v + (derivAt c e v - fderiv ℂ β (r e) (derivAt r e v)) • v₂ = 0 := by
      have h := (congrArg (fun L => L v) hT.mfderiv).symm.trans hv
      have h' := hdθ e v
      rw [hθd] at h'
      change derivAt (θ ∘ r) e v + (derivAt c e v - fderiv ℂ β (r e) (derivAt (θ ∘ r) e v)) • v₂ = 0
        at h
      rwa [h'] at h
    have h6 : fderiv ℂ α (r e) (derivAt r e v) = 0 := by
      simpa [h3] using congrArg (fderiv ℂ α (r e)) h5
    have h7 : derivAt c e v = 0 := by
      simpa [h4] using congrArg (fderiv ℂ β (r e)) h5
    have h8 : fderiv ℂ β (r e) (derivAt r e v) = 0 := by
      have hd : ∀ {γ : F → ℂ}, ContDiff ℂ ω γ → HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (γ ∘ r) e
          (((fderiv ℂ γ (r e)).restrictScalars ℝ).comp (derivAt r e)) := fun hγ =>
        ((hγ.differentiable (by simp) (r e)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp e hre
      have h := hasMFDerivAt_unique (hd hβ) (((hd hα).mul hce).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW.mem_nhds heW) fun x hx => (hc x hx).2))
      refine (congrArg (fun L => L v) h).trans ?_
      change α (r e) * derivAt c e v + c e * fderiv ℂ α (r e) (derivAt r e v) = 0
      rw [h6, h7, mul_zero, mul_zero, add_zero]
    rw [h7, h8, sub_zero, zero_smul, add_zero] at h5
    exact hker v h5 h7
  refine ⟨{ source := r ⁻¹' V
            target := θ '' V
            toFun := θ ∘ r
            inverse := invFunOn (θ ∘ r) U
            fst := fderiv ℂ α (r e)
            snd := fderiv ℂ β (r e)
            vector := v₂
            finite := r ⁻¹' V ∩ W
            slope := c
            times := S
            isOpen_source := hVo.preimage hr.continuous
            isOpen_target := isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun w hw => by
              rw [← (hθ.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
                (LinearMap.range_eq_top.2 (hθb w (hV hw).1).2)]
              exact Filter.image_mem_map (hVo.mem_nhds hw))
            mapsTo := fun q hq => mem_image_of_mem θ hq
            contMDiffOn_toFun := hθr.contMDiffOn
            holomorphic := fun s hs q hq v => by rw [hdθ, hdθ, hJ s hs q (hV hq).2, map_smul]
            fst_vector := h3
            snd_vector := h4
            contMDiffOn_inverse := fun y hy => by
              obtain ⟨q, hq, rfl⟩ := hkey y hy.1 hy.2
              exact (Manifold.isLocalDiffeomorphAt_invFunOn hU hUi hq
                (hloc q hq)).contMDiffAt.contMDiffWithinAt
            inverse_mem := fun y hy hy' =>
              have hy := hkey y hy hy'
              ⟨(invFunOn_mem hy).1, invFunOn_eq hy⟩
            inverse_toFun := fun q hq hq' => hUi.leftInvOn_invFunOn
              ⟨hq, hq'.imp (hθα _ ▸ id) (hθβ _ ▸ id)⟩
            mem_of_snd_ne_zero := fun q _ hq => h.mem_of_ne_zero q (hθβ _ ▸ hq)
            mul_snd := fun q hq => by rw [comp_apply, hθα, hθβ, h.mul_eq q hq.2]
            isOpen_finite := (hVo.preimage hr.continuous).inter hW
            mem_finite := ⟨heV, heW⟩
            finite_subset := inter_subset_left
            contMDiffOn_slope := fun q hq => (hc q hq.2).1.contMDiffWithinAt
            snd_eq := fun q hq => by rw [comp_apply, hθα, hθβ, (hc q hq.2).2]
            fst_eq_zero := by rw [comp_apply, hθα, h.eq_zero]
            bijective := hslope }, rfl, fun q => hθα _, V, hVo.mem_nhds heV, subset_rfl⟩

end IsBlowDownMap

end SeidelSmith
