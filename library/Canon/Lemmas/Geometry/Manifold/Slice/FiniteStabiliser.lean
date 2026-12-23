/-
Slices through orbits with finite stabilisers, with the stabiliser acting linearly.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Equivariant
import Canon.Lemmas.Geometry.Manifold.Slice.OrbifoldSection
import Canon.Lemmas.Geometry.Manifold.Slice.OrbitSlice
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Orbit slices with finite stabilisers

Let a compact subgroup `K` of a Lie group preserve a subset `S` with slice data and have an
immersed orbit map at a point `x` of `S`. Then the stabiliser of `x` in `K` is finite, and there is
a section through `x`, parametrised by a convex invariant neighbourhood of `0` on which the
stabiliser acts linearly, that meets the nearby orbits in orbits of the stabiliser. These are
orbifold charts of the orbit space.

## Main statements

* `Manifold.exists_invariant_isCompl`: an invariant complement for a finite group of linear maps.
* `Manifold.finite_stabilizer_inf`: the stabiliser is finite.
* `Manifold.exists_orbitSlice_finite_stabiliser`: the section, as an orbifold section.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- An invariant subspace of a finite group of linear maps has an invariant complement. -/
theorem exists_invariant_isCompl {Γ : Type*} [Group Γ] [Finite Γ] {F : Type*} [AddCommGroup F]
    [Module ℝ F] (ρ : Γ →* (F ≃ₗ[ℝ] F)) (O : Submodule ℝ F) (hO : ∀ g, ∀ v ∈ O, ρ g v ∈ O) :
    ∃ C : Submodule ℝ F, IsCompl O C ∧ ∀ g, ∀ v ∈ C, ρ g v ∈ C := by
  have _ := Fintype.ofFinite Γ
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl O
  set π := O.projectionOnto C₀ hC₀ with hπ
  set P : F →ₗ[ℝ] F := (Fintype.card Γ : ℝ)⁻¹ •
    ∑ g : Γ, ((ρ g).toLinearMap ∘ₗ O.subtype ∘ₗ π ∘ₗ (ρ g⁻¹).toLinearMap) with hP
  have hρρ : ∀ (g h : Γ) v, ρ (g * h) v = ρ g (ρ h v) := fun g h v => by
    rw [map_mul]
    rfl
  have hP_apply : ∀ v, P v = (Fintype.card Γ : ℝ)⁻¹ • ∑ g : Γ, ρ g (π (ρ g⁻¹ v) : F) := fun v => by
    simp [hP]
  have hfix : ∀ v ∈ O, P v = v := fun v hv => by
    have h1 : ∀ g : Γ, ρ g (π (ρ g⁻¹ v) : F) = v := fun g => by
      rw [hπ, Submodule.projectionOnto_apply_left hC₀ ⟨ρ g⁻¹ v, hO _ v hv⟩]
      show ρ g (ρ g⁻¹ v) = v
      rw [← hρρ, mul_inv_cancel, map_one]
      rfl
    rw [hP_apply, Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
  have hrange : ∀ v, P v ∈ O := fun v => by
    rw [hP_apply]
    exact O.smul_mem _ (O.sum_mem fun g _ => hO g _ (π (ρ g⁻¹ v)).2)
  have hcomm : ∀ (g : Γ) v, P (ρ g v) = ρ g (P v) := by
    intro g v
    simp only [hP_apply, map_smul, map_sum]
    refine congrArg ((Fintype.card Γ : ℝ)⁻¹ • ·)
      (Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => ?_)
    rw [Equiv.coe_mulLeft, ← hρρ g, ← hρρ h⁻¹ g]
    simp
  refine ⟨LinearMap.ker P, ⟨Submodule.disjoint_def.2 fun v hv hv' => ?_, ?_⟩, fun g v hv => ?_⟩
  · rw [← hfix v hv]; exact hv'
  · refine codisjoint_iff.2 (eq_top_iff.2 fun v _ => Submodule.mem_sup.2
      ⟨P v, hrange v, v - P v, ?_, add_sub_cancel _ _⟩)
    rw [LinearMap.mem_ker, map_sub, hfix _ (hrange v), sub_self]
  · rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.1 hv, map_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M] [T2Space M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Subgroup G} {S : Set M} {x : M}

omit [T2Space M] [FiniteDimensional ℝ A] [FiniteDimensional ℝ F] in
/-- An immersed orbit map has injective derivative in the coordinates of a slice of `S`. -/
theorem injective_fderiv_proj_orbitMap (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S)
    (σ : SliceAt I A (K : Set G) 1) (e : SliceAt J F S x) (hx : x ∈ S)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, A) J (fun a => σ.param a • x) (σ.proj 1))) :
    Function.Injective (fderiv ℝ (e.proj ∘ fun a => σ.param a • x) (σ.proj 1)) := by
  set a₀ := σ.proj 1
  obtain ⟨ha₀V, ha₀1⟩ := σ.param_proj 1 ⟨one_mem K, σ.mem_U⟩
  obtain ⟨hf₀V, hf₀x⟩ := e.param_proj x ⟨hx, e.mem_U⟩
  set ι : A → M := fun a => σ.param a • x with hι
  have hι₀ : ι a₀ = x := by rw [hι]; simp only [a₀, ha₀1, one_smul]
  have hιd : MDifferentiableAt 𝓘(ℝ, A) J ι a₀ :=
    ((σ.contMDiffOn_param.smul (I := I) contMDiffOn_const).contMDiffAt
      (σ.isOpen_V.mem_nhds ha₀V)).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt J 𝓘(ℝ, F) e.proj x :=
    (e.contMDiffOn_proj.contMDiffAt (e.isOpen_U.mem_nhds e.mem_U)).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, F) (e.proj ∘ ι) a₀ :=
    MDifferentiableAt.comp (g := e.proj) a₀ (by rw [hι₀]; exact hed) hιd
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

/-- A compact subgroup with an immersed orbit map at `x` has a finite stabiliser there. -/
theorem finite_stabilizer_inf [IsTopologicalGroup G] (hK : IsCompact (K : Set G))
    (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S) (σ : SliceAt I A (K : Set G) 1) (e : SliceAt J F S x)
    (hx : x ∈ S)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, A) J (fun a => σ.param a • x) (σ.proj 1))) :
    Finite (K ⊓ MulAction.stabilizer G x : Subgroup G) := by
  set a₀ := σ.proj 1 with ha₀
  obtain ⟨ha₀V, ha₀1⟩ := σ.param_proj 1 ⟨one_mem K, σ.mem_U⟩
  have hDi := injective_fderiv_proj_orbitMap hS σ e hx hinj
  set c : A → F := e.proj ∘ fun a => σ.param a • x with hc
  set D := fderiv ℝ c a₀ with hD
  have hι : ContMDiffOn 𝓘(ℝ, A) J ∞ (fun a => σ.param a • x) σ.V :=
    σ.contMDiffOn_param.smul (I := I) contMDiffOn_const
  have hO : IsOpen (σ.V ∩ (fun a => σ.param a • x) ⁻¹' e.U) :=
    hι.continuousOn.isOpen_inter_preimage σ.isOpen_V e.isOpen_U
  have h0 : a₀ ∈ σ.V ∩ (fun a => σ.param a • x) ⁻¹' e.U :=
    ⟨ha₀V, by rw [mem_preimage, ha₀, ha₀1, one_smul]; exact e.mem_U⟩
  have hcs : ContDiffAt ℝ ∞ c a₀ :=
    ((e.contMDiffOn_proj.comp (hι.mono inter_subset_left) fun a ha => ha.2).contMDiffAt
      (hO.mem_nhds h0)).contDiffAt
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
    (LinearMap.ker_eq_bot.2 hDi)
  set L' : F →L[ℝ] A := LinearMap.toContinuousLinearMap L with hL'
  have hstrict : HasStrictFDerivAt (L' ∘ c)
      ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) a₀ := by
    have h := L'.hasStrictFDerivAt.comp a₀ (hcs.hasStrictFDerivAt (by simp))
    rwa [show L'.comp (fderiv ℝ c a₀) = ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A)
      from ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v] at h
  set Φ := hstrict.toOpenPartialHomeomorph (L' ∘ c)
  set W : Set G := σ.U ∩ σ.proj ⁻¹' (Φ.source ∩ σ.V) with hW
  have hWo : IsOpen W := σ.contMDiffOn_proj.continuousOn.isOpen_inter_preimage σ.isOpen_U
    (Φ.open_source.inter σ.isOpen_V)
  have h1W : (1 : G) ∈ W := ⟨σ.mem_U, hstrict.mem_toOpenPartialHomeomorph_source, ha₀V⟩
  set Γ : Subgroup G := K ⊓ MulAction.stabilizer G x with hΓ
  have hsingle : ∀ g ∈ Γ, g ∈ W → g = 1 := by
    rintro g ⟨hgK, hgx⟩ ⟨hgU, hgs, -⟩
    obtain ⟨-, hp⟩ := σ.param_proj g ⟨hgK, hgU⟩
    have h2 : (L' ∘ c) (σ.proj g) = (L' ∘ c) a₀ := by
      simp only [Function.comp_apply, hc, hp, ha₀, ha₀1, one_smul]
      rw [show g • x = x from hgx]
    have h3 : σ.proj g = a₀ := Φ.injOn hgs hstrict.mem_toOpenPartialHomeomorph_source h2
    rw [← hp, h3, ha₀, ha₀1]
  have hcs' : Continuous fun g : G => g • x :=
    (contMDiff_id.smul (I := I) (contMDiff_const (c := x)) : ContMDiff I J ∞ _).continuous
  have hΓc : IsCompact (Γ : Set G) :=
    hK.inter_right (isClosed_eq hcs' continuous_const)
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hΓc
  have : DiscreteTopology Γ := by
    refine discreteTopology_iff_isOpen_singleton_one.2 ?_
    convert hWo.preimage (continuous_subtype_val : Continuous (Subtype.val : Γ → G)) using 1
    ext ⟨g, hg⟩
    simp only [mem_singleton_iff, mem_preimage]
    exact ⟨fun h => by
      have hg1 : g = 1 := congrArg Subtype.val h
      exact hg1 ▸ h1W,
      fun h => Subtype.ext (hsingle g hg h)⟩
  exact finite_of_compact_of_discrete

variable [LieGroup I ∞ G]

/-- **An orbit slice at a point with finite stabiliser.** There is an orbifold section through
`x` at the parameter `0`, defined on a convex neighbourhood, whose symmetries are the stabiliser
of `x`. -/
theorem exists_orbitSlice_finite_stabiliser {m : ℕ} (hK : IsCompact (K : Set G))
    (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S) (σ : SliceAt I A (K : Set G) 1) (d : SliceAt J F S x)
    (hx : x ∈ S) (hm : finrank ℝ F = finrank ℝ A + m)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, A) J (fun a => σ.param a • x) (σ.proj 1))) :
    ∃ c : OrbifoldSection I J (EuclideanSpace ℝ (Fin m)) K S,
      c.group = K ⊓ MulAction.stabilizer G x ∧ Convex ℝ c.V ∧ 0 ∈ c.V ∧ c.param 0 = x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hfin : Finite ↥(K ⊓ MulAction.stabilizer G x) := finite_stabilizer_inf hK hS σ d hx hinj
  set Γ : Subgroup G := K ⊓ MulAction.stabilizer G x with hΓ
  obtain ⟨e, ρ, he₀, heq⟩ := exists_equivariant_sliceAt (J := J) Γ hx
    (fun g => ContMDiffSMul.contMDiff_const_smul (I := I) (g : G))
    (fun g z hz => hS _ g.2.1 z hz) (fun g => g.2.2) d
  have hK1 : (1 : G) ∈ (K : Set G) ∩ σ.U := ⟨one_mem K, σ.mem_U⟩
  set a₀ : A := σ.proj 1 with ha₀
  obtain ⟨ha₀V, ha₀1⟩ := σ.param_proj 1 hK1
  obtain ⟨hf₀V, hf₀x⟩ := e.param_proj x ⟨hx, e.mem_U⟩
  rw [he₀] at hf₀V hf₀x
  -- the orbit map and its coordinates
  set ι : A → M := fun a => σ.param a • x with hι
  have hιs : ContMDiffOn 𝓘(ℝ, A) J ∞ ι σ.V :=
    σ.contMDiffOn_param.smul (I := I) contMDiffOn_const
  have hι₀ : ι a₀ = x := by rw [hι]; simp only [ha₀, ha₀1, one_smul]
  set D : A →L[ℝ] F := fderiv ℝ (e.proj ∘ ι) a₀ with hD
  have hDinj : Function.Injective D := injective_fderiv_proj_orbitMap hS σ e hx hinj
  have hιU : IsOpen (σ.V ∩ ι ⁻¹' e.U) :=
    hιs.continuousOn.isOpen_inter_preimage σ.isOpen_V e.isOpen_U
  have hι₀U : a₀ ∈ σ.V ∩ ι ⁻¹' e.U := ⟨ha₀V, by rw [mem_preimage, hι₀]; exact e.mem_U⟩
  have hcd : HasFDerivAt (e.proj ∘ ι) D a₀ :=
    (((e.contMDiffOn_proj.comp (hιs.mono inter_subset_left) fun a ha => ha.2).contMDiffAt
      (hιU.mem_nhds hι₀U)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  -- the orbit directions are invariant
  have hOinv : ∀ g : Γ, ∀ v ∈ LinearMap.range D.toLinearMap,
      (ρ g : F ≃L[ℝ] F).toLinearEquiv v ∈ LinearMap.range D.toLinearMap := by
    rintro g _ ⟨u, rfl⟩
    set cj : A → G := fun a => (g : G) * σ.param a * (g : G)⁻¹ with hcj
    have hcjs : ContMDiffOn 𝓘(ℝ, A) I ∞ cj σ.V :=
      (contMDiffOn_const.mul σ.contMDiffOn_param).mul contMDiffOn_const
    have hcj₀ : cj a₀ = 1 := by simp [hcj, ha₀, ha₀1]
    set Oα : Set A := σ.V ∩ cj ⁻¹' σ.U with hOα
    have hOαo : IsOpen Oα := hcjs.continuousOn.isOpen_inter_preimage σ.isOpen_V σ.isOpen_U
    have hOα₀ : a₀ ∈ Oα := ⟨ha₀V, by rw [mem_preimage, hcj₀]; exact σ.mem_U⟩
    set α : A → A := σ.proj ∘ cj with hα
    have hαd : HasFDerivAt α (fderiv ℝ α a₀) a₀ :=
      (((σ.contMDiffOn_proj.comp (hcjs.mono inter_subset_left) fun a ha => ha.2).contMDiffAt
        (hOαo.mem_nhds hOα₀)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hα₀ : α a₀ = a₀ := by rw [hα, Function.comp_apply, hcj₀]
    have h1 : HasFDerivAt ((e.proj ∘ ι) ∘ α) (D.comp (fderiv ℝ α a₀)) a₀ :=
      HasFDerivAt.comp a₀ (by rw [hα₀]; exact hcd) hαd
    have h2 : HasFDerivAt (fun a => (ρ g : F →L[ℝ] F) ((e.proj ∘ ι) a))
        ((ρ g : F →L[ℝ] F).comp D) a₀ := (ρ g : F →L[ℝ] F).hasFDerivAt.comp a₀ hcd
    have hev : (fun a => (ρ g : F →L[ℝ] F) ((e.proj ∘ ι) a)) =ᶠ[𝓝 a₀] (e.proj ∘ ι) ∘ α := by
      filter_upwards [hιU.mem_nhds hι₀U, hOαo.mem_nhds hOα₀] with a ha ha'
      show ρ g (e.proj (ι a)) = e.proj (σ.param (σ.proj (cj a)) • x)
      have hmemK : cj a ∈ (K : Set G) :=
        mul_mem (mul_mem g.2.1 (σ.proj_param a ha.1).1.1) (inv_mem g.2.1)
      rw [(σ.param_proj (cj a) ⟨hmemK, ha'.2⟩).2, ← (heq g (ι a) ha.2).2, hι, hcj,
        mul_smul, mul_smul, show (g : G)⁻¹ • x = x from inv_smul_eq_iff.2 g.2.2.symm]
    have h3 := DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev).unique h2) u
    exact ⟨fderiv ℝ α a₀ u, h3⟩
  let ρ' : Γ →* (F ≃ₗ[ℝ] F) :=
    { toFun := fun g => (ρ g).toLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  obtain ⟨C, hC, hCinv⟩ := exists_invariant_isCompl ρ' (LinearMap.range D.toLinearMap) hOinv
  have hCm : finrank ℝ C = m := by
    have h := Submodule.finrank_add_eq_of_isCompl hC
    rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hDinj] at h
    omega
  let L : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] C :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hCm, finrank_euclideanSpace_fin])
  set W : EuclideanSpace ℝ (Fin m) →L[ℝ] F :=
    LinearMap.toContinuousLinearMap (C.subtype ∘ₗ L.toLinearMap) with hWdef
  have hW : Function.Bijective fun p : A × EuclideanSpace ℝ (Fin m) => D p.1 + W p.2 := by
    let T := ((LinearEquiv.ofInjective D.toLinearMap hDinj).prodCongr L).trans
      (Submodule.prodEquivOfIsCompl _ _ hC)
    have h : (fun p : A × EuclideanSpace ℝ (Fin m) => D p.1 + W p.2) = T := funext fun p => rfl
    rw [h]
    exact T.bijective
  -- the linear action on the parameters
  have hρρ : ∀ (g h : Γ) v, ρ (g * h) v = ρ g (ρ h v) := fun g h v => by rw [map_mul]; rfl
  let τe : Γ → (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := fun g =>
    L.symm.toLinearMap ∘ₗ (((ρ g).toLinearEquiv.toLinearMap).restrict
      fun v hv => hCinv g v hv) ∘ₗ L.toLinearMap
  have hτW : ∀ g b, W (τe g b) = ρ g (W b) := fun g b => by
    simp [hWdef, τe]
  have hWinj : Function.Injective W := fun b b' h => L.injective (Subtype.ext h)
  let τ : Γ →* (EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun g => LinearEquiv.ofLinearMap (τe g) (τe g⁻¹)
        (LinearMap.ext fun b => hWinj <| by
          rw [LinearMap.comp_apply, hτW, hτW, ← hρρ, mul_inv_cancel, map_one]
          rfl)
        (LinearMap.ext fun b => hWinj <| by
          rw [LinearMap.comp_apply, hτW, hτW, ← hρρ, inv_mul_cancel, map_one]
          rfl)
      map_one' := LinearEquiv.ext fun b => hWinj <| by
        show W (τe 1 b) = W b
        rw [hτW, map_one]; rfl
      map_mul' := fun g h => LinearEquiv.ext fun b => hWinj <| by
        show W (τe (g * h) b) = W (τe g (τe h b))
        rw [hτW, hτW, hτW, hρρ] }
  have hτapp : ∀ g b, W (τ g b) = ρ g (W b) := hτW
  -- the section and the map from group parameters and section to coordinates
  set s : EuclideanSpace ℝ (Fin m) → M := fun b => e.param (W b) with hs
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := W ⁻¹' e.V with hB₁
  have hB₁o : IsOpen B₁ := e.isOpen_V.preimage W.continuous
  have h0B₁ : (0 : EuclideanSpace ℝ (Fin m)) ∈ B₁ := by simpa [hB₁] using hf₀V
  have hs₀ : s 0 = x := by simp [hs, hf₀x]
  have hss : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) J ∞ s B₁ :=
    e.contMDiffOn_param.comp W.contDiff.contMDiff.contMDiffOn fun b hb => hb
  have hsτ : ∀ (g : Γ) b, b ∈ B₁ → τ g b ∈ B₁ ∧ (g : G) • s b = s (τ g b) := by
    intro g b hb
    obtain ⟨⟨hbS, hbU⟩, hbp⟩ := e.proj_param _ hb
    obtain ⟨h1, h2⟩ := heq g _ hbU
    rw [hbp, ← hτapp] at h2
    obtain ⟨h3, h4⟩ := e.param_proj _ ⟨hS _ g.2.1 _ hbS, h1⟩
    rw [h2] at h3 h4
    exact ⟨h3, h4.symm⟩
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
  have hθsnd : ∀ b, (a₀, b) ∈ O₁ → θ (a₀, b) = W b := fun b hb => by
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
    have h2' : (fun b => θ (a₀, b)) =ᶠ[𝓝 0] W := by
      filter_upwards [(hO₁o.preimage (Continuous.prodMk_right a₀)).mem_nhds h0O₁] with b hb
      exact hθsnd b hb
    have e1 : (fderiv ℝ θ (a₀, 0)).comp (ContinuousLinearMap.inl ℝ A _) = D := by
      rw [hD, ← h1']; exact h1.fderiv.symm
    have e2 : (fderiv ℝ θ (a₀, 0)).comp (ContinuousLinearMap.inr ℝ A _) = W :=
      (h2.congr_of_eventuallyEq h2'.symm).unique W.hasFDerivAt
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
  have h0O : ((a₀, 0) : A × EuclideanSpace ℝ (Fin m)) ∈ O := ⟨h0Φ, h0O₁⟩
  -- nearby orbits meet the section in orbits of the stabiliser
  have hsc : ContinuousAt s 0 := hss.continuousOn.continuousAt (hB₁o.mem_nhds h0B₁)
  have hcs : Continuous fun q : G × M => q.1 • q.2 :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (n := ∞)).continuous
  have huniq : ∀ᶠ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) in 𝓝 (0, 0),
      ∀ k ∈ (K : Set G), k • s p.1 = s p.2 → ∃ g : Γ, (g : G) = k ∧ τ g p.1 = p.2 := by
    suffices h : ∀ k ∈ (K : Set G), ∀ᶠ z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        G in 𝓝 ((0, 0), k), z.2 ∈ K → z.2 • s z.1.1 = s z.1.2 →
          ∃ g : Γ, (g : G) = z.2 ∧ τ g z.1.1 = z.1.2 by
      filter_upwards [hK.eventually_forall_of_forall_eventually
        (P := fun p k => k ∈ K → k • s p.1 = s p.2 → ∃ g : Γ, (g : G) = k ∧ τ g p.1 = p.2) h]
      with p hp k hk
      exact hp k hk hk
    intro k hk
    by_cases hkx : k • x = x
    · set g : Γ := ⟨k, hk, hkx⟩ with hg
      have hτc : Continuous fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
          τ g z.1.1 := (τ g).toLinearMap.continuous_of_finiteDimensional.comp (by fun_prop)
      have hu : Continuous fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
          z.2 * k⁻¹ := continuous_snd.mul continuous_const
      have hσc : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
          (σ.proj (z.2 * k⁻¹), τ g z.1.1)) ((0, 0), k) :=
        ((σ.contMDiffOn_proj.continuousOn.continuousAt
          (σ.isOpen_U.mem_nhds σ.mem_U)).comp_of_eq hu.continuousAt (by simp)).prodMk
          hτc.continuousAt
      have hb₁ : Continuous fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
          z.1.1 := continuous_fst.comp continuous_fst
      have hb₂ : Continuous fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
          (a₀, z.1.2) := continuous_const.prodMk (continuous_snd.comp continuous_fst)
      filter_upwards [hσc.preimage_mem_nhds (by simpa [ha₀] using hOo.mem_nhds h0O),
        hb₂.continuousAt.preimage_mem_nhds (hOo.mem_nhds h0O),
        hb₁.continuousAt.preimage_mem_nhds (hB₁o.mem_nhds h0B₁),
        hu.continuousAt.preimage_mem_nhds
          (by simpa using σ.isOpen_U.mem_nhds σ.mem_U)] with z hz hz' hz1 hzU hzK heq'
      refine ⟨g, ?_⟩
      have hzK' : z.2 * k⁻¹ ∈ (K : Set G) := mul_mem hzK (inv_mem hk)
      have hθeq : θ (σ.proj (z.2 * k⁻¹), τ g z.1.1) = θ (a₀, z.1.2) := by
        show e.proj (σ.param (σ.proj (z.2 * k⁻¹)) • s (τ g z.1.1)) =
          e.proj (σ.param a₀ • s z.1.2)
        rw [(σ.param_proj _ ⟨hzK', hzU⟩).2, ← (hsτ g _ hz1).2, ha₀, ha₀1, one_smul, hg,
          smul_smul, inv_mul_cancel_right, heq']
      have hzz := hθinj hz hz' hθeq
      refine ⟨?_, congrArg Prod.snd hzz⟩
      have h1 : z.2 * k⁻¹ = 1 := by
        rw [← (σ.param_proj _ ⟨hzK', hzU⟩).2, show σ.proj (z.2 * k⁻¹) = a₀ from
          congrArg Prod.fst hzz, ha₀, ha₀1]
      exact (mul_inv_eq_one.1 h1).symm
    · have hc1 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
          s z.1.1) ((0, 0), k) := ContinuousAt.comp (g := s) (f := fun z :
            (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G => z.1.1)
            (x := ((0, 0), k)) hsc (by fun_prop)
      have hc2 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G =>
          s z.1.2) ((0, 0), k) := ContinuousAt.comp (g := s) (f := fun z :
            (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G => z.1.2)
            (x := ((0, 0), k)) hsc (by fun_prop)
      have hc3 := hcs.continuousAt.comp (f := fun z :
          (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) × G => (z.2, s z.1.1))
        (x := ((0, 0), k)) (continuousAt_snd.prodMk hc1)
      have hne : k • s 0 ≠ s 0 := fun h => hkx (by rwa [hs₀] at h)
      filter_upwards [(hc3.prodMk hc2).preimage_mem_nhds
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with z hz _ heq'
      exact (hz heq').elim
  obtain ⟨V₀, hV₀, hV₀'⟩ : ∃ V₀ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)), ∀ b ∈ V₀, ∀ b' ∈ V₀,
      ∀ k ∈ (K : Set G), k • s b = s b' → ∃ g : Γ, (g : G) = k ∧ τ g b = b' := by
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
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hV₀
    ((hOo.preimage (Continuous.prodMk_right a₀)).mem_nhds h0O))
  set V : Set (EuclideanSpace ℝ (Fin m)) :=
    ⋂ g : Γ, (τ g) ⁻¹' Metric.ball 0 r with hV
  have hVo : IsOpen V := isOpen_iInter_of_finite fun g =>
    Metric.isOpen_ball.preimage (τ g).toLinearMap.continuous_of_finiteDimensional
  have hVc : Convex ℝ V := convex_iInter fun g => (convex_ball _ _).linear_preimage
      (τ g).toLinearMap
  have h0V : (0 : EuclideanSpace ℝ (Fin m)) ∈ V :=
    mem_iInter.2 fun g => by simp [hr]
  have hVsub : V ⊆ V₀ ∩ Bs := fun v hv => hrsub <| by
    have h := mem_iInter.1 hv 1
    rwa [mem_preimage, map_one] at h
  set κ : M → G := fun z => σ.param (Φ.invFun (e.proj z)).1 with hκ
  have hκs : ContMDiffOn J I ∞ κ N :=
    σ.contMDiffOn_param.comp (contDiff_fst.contMDiff.comp_contMDiffOn
      (Φ.contMDiffOn_invFun.comp (e.contMDiffOn_proj.mono inter_subset_left) fun z hz => hz.2.1))
      fun z hz => hz.2.2.2.1.1
  have hκs₀ : ∀ b ∈ Bs, κ (s b) = 1 := by
    intro b hb
    have h1 : e.proj (s b) = θ (a₀, b) := by
      show e.proj (s b) = e.proj (σ.param a₀ • s b)
      rw [ha₀, ha₀1, one_smul]
    show σ.param (Φ.invFun (e.proj (s b))).1 = 1
    rw [h1, hOleft _ hb, ha₀, ha₀1]
  refine ⟨{
    group := Γ
    group_le := inf_le_left
    finite_group := hfin
    rep :=
      { toFun := fun g => (τ g).toContinuousLinearEquiv
        map_one' := ContinuousLinearEquiv.ext (funext fun b => by
          show τ 1 b = b
          rw [map_one]
          rfl)
        map_mul' := fun g h => ContinuousLinearEquiv.ext (funext fun b => by
          show τ (g * h) b = τ g (τ h b)
          rw [map_mul]
          rfl) }
    U := N ∩ β ⁻¹' V
    V := V
    proj := β
    param := s
    shift := κ
    isOpen_U := hβs.continuousOn.isOpen_inter_preimage hNo hVo
    isOpen_V := hVo
    contMDiffOn_proj := hβs.mono inter_subset_left
    contMDiffOn_param := hss.mono fun b hb => (hVsub hb).2.2.1.2
    contMDiffOn_shift := hκs.mono inter_subset_left
    proj_param := fun v hv => by
      obtain ⟨h1, h2⟩ := hBsN v (hVsub hv).2
      exact ⟨⟨(e.proj_param _ (hVsub hv).2.2.1.2).1.1, h1, by rw [mem_preimage, h2]; exact hv⟩,
        h2, hκs₀ v (hVsub hv).2⟩
    shift_smul_param := by
      rintro z ⟨hzS, ⟨hzU, hzT⟩, hzV⟩
      refine ⟨hzV, (σ.proj_param _ hzT.2.2.1.1).1.1, ?_⟩
      obtain ⟨h1, h2⟩ := hactS _ hzT.2.2
      have h3 : e.proj (act (Φ.invFun (e.proj z))) = e.proj z :=
        (hΦ hzT.2.1).trans (Φ.right_inv' hzT.1)
      have h4 : act (Φ.invFun (e.proj z)) = z := by
        rw [← (e.param_proj _ ⟨h1, h2⟩).2, h3, (e.param_proj _ ⟨hzS, hzU⟩).2]
      exact h4
    rep_mem := fun g v hv => by
      refine ⟨mem_iInter.2 fun h => ?_, (hsτ g v (hVsub hv).2.2.1.2).2⟩
      have h1 := mem_iInter.1 hv (h * g)
      rw [mem_preimage, map_mul] at h1
      exact h1
    eq_of_smul := fun v hv v' hv' k hk h => hV₀' v (hVsub hv).1 v' (hVsub hv').1 k hk h },
    rfl, hVc, h0V, hs₀⟩

end Manifold
