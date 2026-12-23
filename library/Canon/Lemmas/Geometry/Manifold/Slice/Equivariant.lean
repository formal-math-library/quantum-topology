/-
Slice data at a point fixed by a finite group can be chosen equivariant, with a linear action.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Equivariant slices at fixed points

Averaging the coordinates of slice data over a finite group of smooth maps that fix the point
gives slice data on which the group acts by linear maps: Bochner's linearisation.

## Main statements

* `Manifold.exists_equivariant_sliceAt`: the linearised slice data.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {G : Type*} [Group G] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Linearisation at a fixed point.** If a finite group acts smoothly, preserves `S` and fixes
the point `x` of `S`, slice data at `x` can be changed into slice data with an invariant
neighbourhood, centred at `0`, on whose coordinates the group acts linearly. -/
theorem exists_equivariant_sliceAt (Γ : Subgroup G) [Finite Γ] {S : Set M} {x : M} (hx : x ∈ S)
    (hsm : ∀ g : Γ, ContMDiff J J ∞ fun z : M => (g : G) • z)
    (hS : ∀ g : Γ, ∀ z ∈ S, (g : G) • z ∈ S) (hfix : ∀ g : Γ, (g : G) • x = x)
    (d : SliceAt J F S x) :
    ∃ (d' : SliceAt J F S x) (ρ : Γ →* (F ≃L[ℝ] F)), d'.proj x = 0 ∧
      ∀ g : Γ, ∀ z ∈ d'.U, (g : G) • z ∈ d'.U ∧ d'.proj ((g : G) • z) = ρ g (d'.proj z) := by
  classical
  have _ := Fintype.ofFinite Γ
  set f₀ := d.proj x with hf₀
  obtain ⟨hf₀V, hf₀x⟩ := d.param_proj x ⟨hx, d.mem_U⟩
  -- the maps in the coordinates and their derivatives
  set A : Γ → F → F := fun g f => d.proj ((g : G) • d.param f) with hA
  have hA₀ : ∀ g, A g f₀ = f₀ := fun g => by
    show d.proj ((g : G) • d.param f₀) = f₀
    rw [hf₀x, hfix]
  set P : Γ → Set F := fun g => d.V ∩ (fun f => (g : G) • d.param f) ⁻¹' d.U with hP
  have hPo : ∀ g, IsOpen (P g) := fun g =>
    ((hsm g).comp_contMDiffOn d.contMDiffOn_param).continuousOn.isOpen_inter_preimage d.isOpen_V
      d.isOpen_U
  have hP₀ : ∀ g, f₀ ∈ P g := fun g =>
    ⟨hf₀V, by rw [mem_preimage, hf₀x, hfix]; exact d.mem_U⟩
  have hAs : ∀ g, ContDiffOn ℝ ∞ (A g) (P g) := fun g =>
    (d.contMDiffOn_proj.comp (((hsm g).comp_contMDiffOn d.contMDiffOn_param).mono inter_subset_left)
      fun f hf => hf.2).contDiffOn
  have hAd : ∀ g, HasFDerivAt (A g) (fderiv ℝ (A g) f₀) f₀ := fun g =>
    (((hAs g).contDiffAt ((hPo g).mem_nhds (hP₀ g))).differentiableAt (by simp)).hasFDerivAt
  have hmul : ∀ g h : Γ, A g ∘ A h =ᶠ[𝓝 f₀] A (g * h) := by
    intro g h
    filter_upwards [(hPo h).mem_nhds (hP₀ h)] with f hf
    obtain ⟨-, hp⟩ := d.param_proj ((h : G) • d.param f) ⟨hS h _ (d.proj_param f hf.1).1.1, hf.2⟩
    show d.proj ((g : G) • d.param (d.proj ((h : G) • d.param f))) = _
    rw [hp, hA]
    simp [mul_smul]
  have hone : A 1 =ᶠ[𝓝 f₀] id := by
    filter_upwards [d.isOpen_V.mem_nhds hf₀V] with f hf
    simp [hA, (d.proj_param f hf).2]
  have hρmul : ∀ g h v, fderiv ℝ (A (g * h)) f₀ v = fderiv ℝ (A g) f₀ (fderiv ℝ (A h) f₀ v) := by
    intro g h v
    have h1 : HasFDerivAt (A g ∘ A h) ((fderiv ℝ (A g) f₀).comp (fderiv ℝ (A h) f₀)) f₀ :=
      HasFDerivAt.comp f₀ (by rw [hA₀]; exact hAd g) (hAd h)
    rw [((hmul g h).hasFDerivAt_iff.1 h1).fderiv]
    rfl
  have hρone : ∀ v, fderiv ℝ (A 1) f₀ v = v := fun v => by
    rw [hone.fderiv_eq, fderiv_id]
    rfl
  let ρ : Γ →* (F ≃L[ℝ] F) :=
    { toFun := fun g => ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (A g) f₀)
        (fderiv ℝ (A g⁻¹) f₀) (fun v => by rw [← hρmul, inv_mul_cancel, hρone])
        (fun v => by rw [← hρmul, mul_inv_cancel, hρone])
      map_one' := ContinuousLinearEquiv.ext (funext hρone)
      map_mul' := fun g h => ContinuousLinearEquiv.ext (funext fun v => hρmul g h v) }
  have hρρ : ∀ (g h : Γ) v, ρ (g * h) v = ρ g (ρ h v) := hρmul
  -- the averaged coordinates
  set c : ℝ := (Fintype.card Γ : ℝ)⁻¹ with hc
  set η : M → F := fun z => c • ∑ g : Γ, ρ g⁻¹ (d.proj ((g : G) • z) - f₀) with hη
  have hηeq : ∀ (h : Γ) z, η ((h : G) • z) = ρ h (η z) := by
    intro h z
    simp only [hη, map_smul, map_sum]
    refine congrArg (c • ·) (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_)
    rw [← hρρ, Equiv.coe_mulRight]
    simp [mul_smul]
  have hη₀ : η x = 0 := by simp [hη, hfix, hf₀]
  set UΓ : Set M := ⋂ g : Γ, (fun z : M => (g : G) • z) ⁻¹' d.U with hUΓ
  have hUΓo : IsOpen UΓ := isOpen_iInter_of_finite fun g => d.isOpen_U.preimage (hsm g).continuous
  have hxΓ : x ∈ UΓ := mem_iInter.2 fun g => by rw [mem_preimage, hfix]; exact d.mem_U
  have hηs : ContMDiffOn J 𝓘(ℝ, F) ∞ η UΓ := by
    have h1 : ∀ g : Γ, ContMDiffOn J 𝓘(ℝ, F) ∞
        (fun z : M => ρ g⁻¹ (d.proj ((g : G) • z) - f₀)) UΓ := fun g =>
      ((ρ g⁻¹ : F →L[ℝ] F).contDiff.comp
          (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
        (d.contMDiffOn_proj.comp (hsm g).contMDiffOn fun z hz => mem_iInter.1 hz g)
    exact ((contDiff_const (c := c)).smul (ContDiff.sum fun (g : Γ) (_ : g ∈ Finset.univ) =>
      contDiff_apply ℝ F g)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2 h1)
  -- the averaged coordinates in the old ones
  set Q : Set F := d.V ∩ d.param ⁻¹' UΓ with hQ
  have hQo : IsOpen Q := d.contMDiffOn_param.continuousOn.isOpen_inter_preimage d.isOpen_V hUΓo
  have hQ₀ : f₀ ∈ Q := ⟨hf₀V, by rw [mem_preimage, hf₀x]; exact hxΓ⟩
  set ψ : F → F := η ∘ d.param with hψ
  have hψs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ ψ Q :=
    hηs.comp (d.contMDiffOn_param.mono inter_subset_left) fun f hf => hf.2
  have hψd : HasFDerivAt ψ (ContinuousLinearMap.id ℝ F) f₀ := by
    have h1 : HasFDerivAt (fun f => c • ∑ g : Γ, ρ g⁻¹ (A g f - f₀))
        (c • ∑ g : Γ, (ρ g⁻¹ : F →L[ℝ] F).comp (fderiv ℝ (A g) f₀)) f₀ :=
      (HasFDerivAt.fun_sum fun g _ =>
        (ρ g⁻¹ : F →L[ℝ] F).hasFDerivAt.comp f₀ ((hAd g).sub_const f₀)).const_smul c
    have h2 : (c • ∑ g : Γ, (ρ g⁻¹ : F →L[ℝ] F).comp (fderiv ℝ (A g) f₀)) =
        ContinuousLinearMap.id ℝ F := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h3 : ∀ g : Γ, (ρ g⁻¹ : F →L[ℝ] F) (fderiv ℝ (A g) f₀ v) = v := fun g => by
        show fderiv ℝ (A g⁻¹) f₀ (fderiv ℝ (A g) f₀ v) = v
        rw [← hρmul, inv_mul_cancel, hρone]
      simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply, h3, Finset.sum_const,
        Finset.card_univ, ContinuousLinearMap.coe_id', id_eq]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hc, inv_mul_cancel₀ (by simp), one_smul]
    rw [h2] at h1
    exact h1
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ f₀) := by
    rw [mfderiv_eq_fderiv, hψd.fderiv]
    exact Function.bijective_id
  obtain ⟨Φ, h₀Φ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hQo.mem_nhds hQ₀) fun f hf => hψs.contMDiffAt (hQo.mem_nhds hf)) hbij
  set O : Set F := Φ.source ∩ Q with hO
  have hOo : IsOpen O := Φ.open_source.inter hQo
  have hleft : ∀ f ∈ O, Φ.invFun (ψ f) = f := fun f hf => by rw [hΦ hf.1]; exact Φ.left_inv' hf.1
  set T : Set F := Φ.target ∩ Φ.invFun ⁻¹' O with hT
  have hTo : IsOpen T := Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hOo
  set T' : Set F := ⋂ g : Γ, (ρ g) ⁻¹' T with hT'
  have hT'o : IsOpen T' := isOpen_iInter_of_finite fun g => hTo.preimage (ρ g).continuous
  have hT'T : T' ⊆ T := fun v hv => by
    have h1 : fderiv ℝ (A 1) f₀ v ∈ T := mem_iInter.1 hv 1
    rwa [hρone] at h1
  have hT₀ : (0 : F) ∈ T' := mem_iInter.2 fun g => by
    have h : ψ f₀ = 0 := by rw [hψ, Function.comp_apply, hf₀x, hη₀]
    rw [mem_preimage, map_zero, ← h]
    exact ⟨by rw [hΦ h₀Φ]; exact Φ.map_source' h₀Φ,
      by rw [mem_preimage, hleft f₀ ⟨h₀Φ, hQ₀⟩]; exact ⟨h₀Φ, hQ₀⟩⟩
  set N : Set M := d.U ∩ d.proj ⁻¹' O with hN
  have hNo : IsOpen N := d.contMDiffOn_proj.continuousOn.isOpen_inter_preimage d.isOpen_U hOo
  set U : Set M := (UΓ ∩ η ⁻¹' T') ∩ ⋂ g : Γ, (fun z : M => (g : G) • z) ⁻¹' N with hU
  have hUo : IsOpen U := (hηs.continuousOn.isOpen_inter_preimage hUΓo hT'o).inter
    (isOpen_iInter_of_finite fun g => hNo.preimage (hsm g).continuous)
  have hUinv : ∀ (h : Γ) z, z ∈ U → (h : G) • z ∈ U := by
    rintro h z ⟨⟨hzU, hzT⟩, hzN⟩
    have hmem : ∀ {X : Set M}, z ∈ (⋂ g : Γ, (fun z : M => (g : G) • z) ⁻¹' X) →
        (h : G) • z ∈ ⋂ g : Γ, (fun z : M => (g : G) • z) ⁻¹' X := fun hz =>
      mem_iInter.2 fun g => by
        have := mem_iInter.1 hz (g * h)
        rwa [mem_preimage, Subgroup.coe_mul, mul_smul] at this
    refine ⟨⟨hmem hzU, mem_iInter.2 fun g => ?_⟩, hmem hzN⟩
    rw [mem_preimage, hηeq, ← hρρ]
    exact mem_iInter.1 hzT (g * h)
  set s : F → M := d.param ∘ Φ.invFun with hs
  have hss : ContMDiffOn 𝓘(ℝ, F) J ∞ s T :=
    d.contMDiffOn_param.comp (Φ.contMDiffOn_invFun.mono inter_subset_left) fun v hv => hv.2.2.1
  set V : Set F := T' ∩ s ⁻¹' U with hV
  have hright : ∀ v ∈ T, η (s v) = v := fun v hv => (hΦ hv.2.1).trans (Φ.right_inv' hv.1)
  have hinv : ∀ z ∈ S ∩ U, η z ∈ V ∧ s (η z) = z := by
    rintro z ⟨hzS, hzU⟩
    obtain ⟨hzdU, hzO⟩ : z ∈ N := by simpa using mem_iInter.1 hzU.2 1
    obtain ⟨-, hp⟩ := d.param_proj z ⟨hzS, hzdU⟩
    have h1 : η z = ψ (d.proj z) := by rw [hψ, Function.comp_apply, hp]
    have h2 : s (η z) = z := by
      rw [hs, Function.comp_apply, h1, hleft _ hzO, hp]
    exact ⟨⟨hzU.1.2, by rw [mem_preimage, h2]; exact hzU⟩, h2⟩
  refine ⟨{
    U := U
    V := V
    proj := η
    param := s
    isOpen_U := hUo
    isOpen_V := (hss.mono hT'T).continuousOn.isOpen_inter_preimage hT'o hUo
    mem_U := ⟨⟨hxΓ, by rw [mem_preimage, hη₀]; exact hT₀⟩, mem_iInter.2 fun g => by
      rw [mem_preimage, hfix]
      exact ⟨d.mem_U, ⟨h₀Φ, hQ₀⟩⟩⟩
    contMDiffOn_proj := hηs.mono fun z hz => hz.1.1
    contMDiffOn_param := hss.mono fun v hv => hT'T hv.1
    proj_param := fun v hv => ⟨⟨(d.proj_param _ (hT'T hv.1).2.2.1).1.1, hv.2⟩,
      hright v (hT'T hv.1)⟩
    param_proj := hinv }, ρ, hη₀, fun g z hz => ⟨hUinv g z hz, hηeq g z⟩⟩

end Manifold
