/-
Slices through the orbits of a free action of a compact subgroup.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Orbit slices

Let a subgroup `K` of a Lie group `G` act on a manifold `M`, preserving a subset `S` with slice
data, and let slice data of `K` at `1` be given whose orbit map at a point `x` of `S` is an
immersion. If `K` is compact and acts freely at `x`, a piece of a linear complement of the orbit
in a slice of `S` meets each nearby orbit exactly once.

## Main definitions and statements

* `Manifold.OrbitSliceAt J B K S x`: a parametrised piece of `S` meeting each nearby orbit once.
* `Manifold.nonempty_orbitSliceAt`: it exists.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- An orbit slice at `x`: on a neighbourhood `U`, a smooth map `proj` to `B` with a smooth
section `param` into `S`, such that each point of `S ∩ U` is in the `K`-orbit of the section at
its image, and no `K`-orbit meets the section twice. -/
structure OrbitSliceAt (K : Subgroup G) (S : Set M) (x : M) where
  /-- The neighbourhood. -/
  U : Set M
  /-- The parameter domain. -/
  V : Set B
  /-- The coordinate of the orbit. -/
  proj : M → B
  /-- The section. -/
  param : B → M
  /-- The neighbourhood is open. -/
  isOpen_U : IsOpen U
  /-- The parameter domain is open. -/
  isOpen_V : IsOpen V
  /-- The neighbourhood contains the point. -/
  mem_U : x ∈ U
  /-- The coordinate is smooth. -/
  contMDiffOn_proj : ContMDiffOn J 𝓘(ℝ, B) ∞ proj U
  /-- The section is smooth. -/
  contMDiffOn_param : ContMDiffOn 𝓘(ℝ, B) J ∞ param V
  /-- The section lands in the set and is a right inverse of the coordinate. -/
  proj_param : ∀ v ∈ V, param v ∈ S ∩ U ∧ proj (param v) = v
  /-- Every point of the set near `x` is in the orbit of a point of the section. -/
  exists_smul_param : ∀ z ∈ S ∩ U, proj z ∈ V ∧ ∃ k ∈ K, k • param (proj z) = z
  /-- An orbit meets the section once. -/
  injective : ∀ v ∈ V, ∀ v' ∈ V, ∀ k ∈ K, k • param v = param v' → v = v'

variable {J}

/-- A linear complement of an injective linear map. -/
theorem exists_bijective_add {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} (hm : finrank ℝ F = finrank ℝ A + m) {D : A →L[ℝ] F} (hD : Function.Injective D) :
    ∃ W : EuclideanSpace ℝ (Fin m) →L[ℝ] F,
      Function.Bijective fun p : A × EuclideanSpace ℝ (Fin m) => D p.1 + W p.2 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range D.toLinearMap)
  have hCm : finrank ℝ C = m := by
    have h := Submodule.finrank_add_eq_of_isCompl hC
    rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hD] at h
    omega
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] C :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hCm, finrank_euclideanSpace_fin])
  refine ⟨LinearMap.toContinuousLinearMap (C.subtype ∘ₗ e.toLinearMap), ?_⟩
  let T := ((LinearEquiv.ofInjective D.toLinearMap hD).prodCongr e).trans
    (Submodule.prodEquivOfIsCompl _ _ hC)
  have h : (fun p : A × EuclideanSpace ℝ (Fin m) => D p.1 +
      LinearMap.toContinuousLinearMap (C.subtype ∘ₗ e.toLinearMap) p.2) = T := by
    funext p
    rfl
  rw [h]
  exact T.bijective

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ContMDiffSMul I J ∞ G M] [T2Space M] {K : Subgroup G} {S : Set M} {x : M} {m : ℕ}

/-- A compact subgroup that preserves `S`, acts freely at `x` and has an immersed orbit map there
has an orbit slice at `x`. -/
theorem nonempty_orbitSliceAt (hK : IsCompact (K : Set G))
    (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S) (σ : SliceAt I A (K : Set G) 1) (e : SliceAt J F S x)
    (hx : x ∈ S) (hm : finrank ℝ F = finrank ℝ A + m)
    (hfree : ∀ k ∈ K, k • x = x → k = 1)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, A) J (fun a => σ.param a • x) (σ.proj 1))) :
    Nonempty (OrbitSliceAt J (EuclideanSpace ℝ (Fin m)) K S x) := by
  have hK1 : (1 : G) ∈ (K : Set G) ∩ σ.U := ⟨one_mem K, σ.mem_U⟩
  set a₀ : A := σ.proj 1 with ha₀
  obtain ⟨ha₀V, ha₀1⟩ := σ.param_proj 1 hK1
  set f₀ : F := e.proj x with hf₀
  obtain ⟨hf₀V, hf₀x⟩ := e.param_proj x ⟨hx, e.mem_U⟩
  -- the orbit map and its coordinates
  set ι : A → M := fun a => σ.param a • x with hι
  have hιs : ContMDiffOn 𝓘(ℝ, A) J ∞ ι σ.V :=
    σ.contMDiffOn_param.smul (I := I) contMDiffOn_const
  have hι₀ : ι a₀ = x := by rw [hι]; simp only [ha₀, ha₀1, one_smul]
  have hιd : MDifferentiableAt 𝓘(ℝ, A) J ι a₀ :=
    (hιs.contMDiffAt (σ.isOpen_V.mem_nhds ha₀V)).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt J 𝓘(ℝ, F) e.proj x :=
    (e.contMDiffOn_proj.contMDiffAt (e.isOpen_U.mem_nhds e.mem_U)).mdifferentiableAt (by simp)
  set D : A →L[ℝ] F := fderiv ℝ (e.proj ∘ ι) a₀ with hD
  have hcd : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, F) (e.proj ∘ ι) a₀ :=
    MDifferentiableAt.comp (g := e.proj) a₀ (by rw [hι₀]; exact hed) hιd
  have hDinj : Function.Injective D := by
    have hev : ι =ᶠ[𝓝 a₀] e.param ∘ (e.proj ∘ ι) := by
      filter_upwards [σ.isOpen_V.mem_nhds ha₀V,
        hιd.continuousAt.preimage_mem_nhds (e.isOpen_U.mem_nhds (hι₀.symm ▸ e.mem_U))] with a ha hau
      exact (e.param_proj (ι a) ⟨hS _ (σ.proj_param a ha).1.1 x hx, hau⟩).2.symm
    have hpd : MDifferentiableAt 𝓘(ℝ, F) J e.param ((e.proj ∘ ι) a₀) := by
      rw [Function.comp_apply, hι₀]
      exact (e.contMDiffOn_param.contMDiffAt (e.isOpen_V.mem_nhds hf₀V)).mdifferentiableAt (by simp)
    have h : Function.Injective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, F) (e.proj ∘ ι) a₀) := by
      intro u w huw
      apply hinj
      have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, A)) (I' := J)
      have h2 := mfderiv_comp a₀ hpd hcd
      refine (DFunLike.congr_fun (h1.trans h2) u).trans ?_
      refine Eq.trans ?_ (DFunLike.congr_fun (h1.trans h2) w).symm
      show mfderiv 𝓘(ℝ, F) J e.param _ (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, F) (e.proj ∘ ι) a₀ u) = _
      rw [huw]
      rfl
    rw [mfderiv_eq_fderiv] at h
    exact h
  obtain ⟨W, hW⟩ := exists_bijective_add hm hDinj
  -- the section and the map from group parameters and section to coordinates
  set s : EuclideanSpace ℝ (Fin m) → M := fun b => e.param (f₀ + W b) with hs
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := (fun b => f₀ + W b) ⁻¹' e.V with hB₁
  have hB₁o : IsOpen B₁ := e.isOpen_V.preimage (continuous_const.add W.continuous)
  have h0B₁ : (0 : EuclideanSpace ℝ (Fin m)) ∈ B₁ := by simpa [hB₁] using hf₀V
  have hs₀ : s 0 = x := by simp [hs, hf₀, hf₀x]
  have hss : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) J ∞ s B₁ :=
    e.contMDiffOn_param.comp ((contDiff_const.add W.contDiff).contMDiff.contMDiffOn) fun b hb => hb
  set act : A × EuclideanSpace ℝ (Fin m) → M := fun p => σ.param p.1 • s p.2 with hact
  have hacts : ContMDiffOn 𝓘(ℝ, A × EuclideanSpace ℝ (Fin m)) J ∞ act (σ.V ×ˢ B₁) :=
    (σ.contMDiffOn_param.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1).smul (I := I)
      (hss.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
  set O₁ : Set (A × EuclideanSpace ℝ (Fin m)) := (σ.V ×ˢ B₁) ∩ act ⁻¹' e.U with hO₁
  have hO₁o : IsOpen O₁ :=
    hacts.continuousOn.isOpen_inter_preimage (σ.isOpen_V.prod hB₁o) e.isOpen_U
  have hact₀ : act (a₀, 0) = x := by rw [hact]; simp only [hs₀, ha₀, ha₀1, one_smul]
  have h0O₁ : (a₀, (0 : EuclideanSpace ℝ (Fin m))) ∈ O₁ :=
    ⟨⟨ha₀V, h0B₁⟩, by rw [mem_preimage, hact₀]; exact e.mem_U⟩
  have hactS : ∀ p ∈ O₁, act p ∈ S ∩ e.U := fun p hp =>
    ⟨hS _ (σ.proj_param _ hp.1.1).1.1 _ (e.proj_param _ hp.1.2).1.1, hp.2⟩
  set θ : A × EuclideanSpace ℝ (Fin m) → F := e.proj ∘ act with hθ
  have hθs : ContMDiffOn 𝓘(ℝ, A × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, F) ∞ θ O₁ :=
    e.contMDiffOn_proj.comp (hacts.mono inter_subset_left) fun p hp => hp.2
  have hθd : HasFDerivAt θ (fderiv ℝ θ (a₀, 0)) (a₀, 0) :=
    (((hθs.contMDiffAt (hO₁o.mem_nhds h0O₁)).contDiffAt).differentiableAt (by simp)).hasFDerivAt
  have hθsnd : ∀ b, (a₀, b) ∈ O₁ → θ (a₀, b) = f₀ + W b := fun b hb => by
    show e.proj (σ.param a₀ • s b) = _
    rw [ha₀, ha₀1, one_smul]
    exact (e.proj_param _ hb.1.2).2
  have hL : ∀ p, fderiv ℝ θ (a₀, 0) p = D p.1 + W p.2 := by
    intro p
    have h1 : HasFDerivAt (fun a => θ (a, (0 : EuclideanSpace ℝ (Fin m))))
        ((fderiv ℝ θ (a₀, 0)).comp (ContinuousLinearMap.inl ℝ A _)) a₀ :=
      hθd.comp a₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) a₀ (0 : EuclideanSpace ℝ (Fin m)))
    have h1' : (fun a => θ (a, (0 : EuclideanSpace ℝ (Fin m)))) = e.proj ∘ ι := by
      funext a
      simp [hθ, hact, hι, hs₀]
    have h2 : HasFDerivAt (fun b => θ (a₀, b))
        ((fderiv ℝ θ (a₀, 0)).comp (ContinuousLinearMap.inr ℝ A _)) 0 :=
      hθd.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℝ) a₀ (0 : EuclideanSpace ℝ (Fin m)))
    have h2' : (fun b => θ (a₀, b)) =ᶠ[𝓝 0] fun b => f₀ + W b := by
      filter_upwards [(hO₁o.preimage (Continuous.prodMk_right a₀)).mem_nhds h0O₁] with b hb
      exact hθsnd b hb
    have e1 : (fderiv ℝ θ (a₀, 0)).comp (ContinuousLinearMap.inl ℝ A _) = D := by
      rw [hD, ← h1']; exact h1.fderiv.symm
    have e2 : (fderiv ℝ θ (a₀, 0)).comp (ContinuousLinearMap.inr ℝ A _) = W :=
      (h2.congr_of_eventuallyEq h2'.symm).unique (W.hasFDerivAt.const_add f₀)
    rw [← e1, ← e2]
    simp [← map_add]
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, A × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, F) θ
      (a₀, 0)) := by
    rw [mfderiv_eq_fderiv]
    exact (funext hL : ⇑(fderiv ℝ θ (a₀, 0)) = fun p => D p.1 + W p.2) ▸ hW
  obtain ⟨Φ, h0Φ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hO₁o.mem_nhds h0O₁) fun p hp => hθs.contMDiffAt (hO₁o.mem_nhds hp)) hbij
  set O : Set (A × EuclideanSpace ℝ (Fin m)) := Φ.source ∩ O₁ with hO
  have hOo : IsOpen O := Φ.open_source.inter hO₁o
  have hOleft : ∀ p ∈ O, Φ.invFun (θ p) = p := fun p hp => by
    rw [hΦ hp.1]; exact Φ.left_inv' hp.1
  have hθinj : InjOn θ O := fun p hp q hq hpq => by rw [← hOleft p hp, hpq, hOleft q hq]
  set T : Set F := Φ.target ∩ Φ.invFun ⁻¹' O with hT
  have hTo : IsOpen T := Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hOo
  have hθT : ∀ p ∈ O, θ p ∈ T := fun p hp =>
    ⟨by rw [hΦ hp.1]; exact Φ.map_source' hp.1, by rw [mem_preimage, hOleft p hp]; exact hp⟩
  set N : Set M := e.U ∩ e.proj ⁻¹' T with hN
  have hNo : IsOpen N := e.contMDiffOn_proj.continuousOn.isOpen_inter_preimage e.isOpen_U hTo
  set β : M → EuclideanSpace ℝ (Fin m) := fun z => (Φ.invFun (e.proj z)).2 with hβ
  have hβs : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ β N :=
    contDiff_snd.contMDiff.comp_contMDiffOn
      (Φ.contMDiffOn_invFun.comp (e.contMDiffOn_proj.mono inter_subset_left) fun z hz => hz.2.1)
  -- the section meets each nearby orbit once
  have hsc : ContinuousAt s 0 := hss.continuousOn.continuousAt (hB₁o.mem_nhds h0B₁)
  have huniq : ∀ᶠ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in 𝓝 (0, 0),
      ∀ k ∈ (K : Set G), k • s p.1 = s p.2 → p.1 = p.2 := by
    suffices h : ∀ k ∈ (K : Set G), ∀ᶠ z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        G in 𝓝 ((0, 0), k), z.2 ∈ K → z.2 • s z.1.1 = s z.1.2 → z.1.1 = z.1.2 by
      filter_upwards [hK.eventually_forall_of_forall_eventually
        (P := fun p k => k ∈ K → k • s p.1 = s p.2 → p.1 = p.2) h] with p hp k hk
      exact hp k hk hk
    intro k hk
    have hc1 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
        s z.1.1) ((0, 0), k) := ContinuousAt.comp (g := s) (f := fun z :
          (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G => z.1.1)
          (x := ((0, 0), k)) hsc (by fun_prop)
    have hc2 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
        s z.1.2) ((0, 0), k) := ContinuousAt.comp (g := s) (f := fun z :
          (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G => z.1.2)
          (x := ((0, 0), k)) hsc (by fun_prop)
    have hcs : Continuous fun q : G × M => q.1 • q.2 :=
      (ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (n := ∞)).continuous
    have hc3 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
        z.2 • s z.1.1) ((0, 0), k) :=
      hcs.continuousAt.comp (continuousAt_snd.prodMk hc1)
    by_cases hk1 : k = 1
    · subst hk1
      have hσc : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
          (σ.proj z.2, z.1.1)) ((0, 0), 1) :=
        (((σ.contMDiffOn_proj.continuousOn.continuousAt (σ.isOpen_U.mem_nhds σ.mem_U)).comp
          (f := fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G => z.2)
          continuousAt_snd)).prodMk (by fun_prop)
      have h0O : ((a₀, 0) : A × EuclideanSpace ℝ (Fin m)) ∈ O := ⟨h0Φ, h0O₁⟩
      filter_upwards [hσc.preimage_mem_nhds (hOo.mem_nhds h0O),
        ((Continuous.prodMk continuous_const (continuous_snd.comp continuous_fst) :
          Continuous fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
            (a₀, z.1.2)).continuousAt).preimage_mem_nhds (hOo.mem_nhds h0O),
        (continuous_snd.continuousAt).preimage_mem_nhds (σ.isOpen_U.mem_nhds σ.mem_U)]
        with z hz hz' hzU hzK heq
      have hθeq : θ (σ.proj z.2, z.1.1) = θ (a₀, z.1.2) := by
        show e.proj (σ.param (σ.proj z.2) • s z.1.1) = e.proj (σ.param a₀ • s z.1.2)
        rw [(σ.param_proj z.2 ⟨hzK, hzU⟩).2, ha₀, ha₀1, one_smul, heq]
      exact congrArg Prod.snd (hθinj hz hz' hθeq)
    · have hne : k • s 0 ≠ s 0 := fun h => hk1 (hfree k hk (by rwa [hs₀] at h))
      filter_upwards [(hc3.prodMk hc2).preimage_mem_nhds
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with z hz _ heq
      exact (hz heq).elim
  obtain ⟨V₀, hV₀, hV₀'⟩ : ∃ V₀ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)), ∀ b ∈ V₀, ∀ b' ∈ V₀,
      ∀ k ∈ (K : Set G), k • s b = s b' → b = b' := by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 huniq
    exact ⟨u ∩ v, inter_mem hu hv, fun b hb b' hb' => huv (mk_mem_prod hb.1 hb'.2)⟩
  set Bs : Set (EuclideanSpace ℝ (Fin m)) := (fun b => (a₀, b)) ⁻¹' O with hBs
  have hBsN : ∀ b ∈ Bs, s b ∈ N ∧ β (s b) = b := by
    intro b hb
    have h1 : e.proj (s b) = θ (a₀, b) := by
      show e.proj (s b) = e.proj (σ.param a₀ • s b)
      rw [ha₀, ha₀1, one_smul]
    refine ⟨⟨(e.proj_param _ hb.2.1.2).1.2, by rw [mem_preimage, h1]; exact hθT _ hb⟩, ?_⟩
    show (Φ.invFun (e.proj (s b))).2 = b
    rw [h1, hOleft _ hb]
  obtain ⟨V, hVsub, hVo, h0V⟩ := mem_nhds_iff.1 (inter_mem hV₀
    ((hOo.preimage (Continuous.prodMk_right a₀)).mem_nhds (⟨h0Φ, h0O₁⟩ : (a₀, 0) ∈ O)))
  refine ⟨{
    U := N ∩ β ⁻¹' V
    V := V
    proj := β
    param := s
    isOpen_U := hβs.continuousOn.isOpen_inter_preimage hNo hVo
    isOpen_V := hVo
    mem_U := ?_
    contMDiffOn_proj := hβs.mono inter_subset_left
    contMDiffOn_param := hss.mono fun b hb => (hVsub hb).2.2.1.2
    proj_param := ?_
    exists_smul_param := ?_
    injective := fun v hv v' hv' k hk h => hV₀' v (hVsub hv).1 v' (hVsub hv').1 k hk h }⟩
  · obtain ⟨h1, h2⟩ := hBsN 0 (hVsub h0V).2
    rw [hs₀] at h1 h2
    exact ⟨h1, by rw [mem_preimage, h2]; exact h0V⟩
  · intro v hv
    obtain ⟨h1, h2⟩ := hBsN v (hVsub hv).2
    exact ⟨⟨(e.proj_param _ (hVsub hv).2.2.1.2).1.1, h1, by rw [mem_preimage, h2]; exact hv⟩, h2⟩
  · rintro z ⟨hzS, ⟨hzU, hzT⟩, hzV⟩
    refine ⟨hzV, σ.param (Φ.invFun (e.proj z)).1, (σ.proj_param _ hzT.2.2.1.1).1.1, ?_⟩
    obtain ⟨h1, h2⟩ := hactS _ hzT.2.2
    have h3 : e.proj (act (Φ.invFun (e.proj z))) = e.proj z :=
      (hΦ hzT.2.1).trans (Φ.right_inv' hzT.1)
    have h4 : act (Φ.invFun (e.proj z)) = z := by
      rw [← (e.param_proj _ ⟨h1, h2⟩).2, h3, (e.param_proj _ ⟨hzS, hzU⟩).2]
    exact h4

end Manifold
