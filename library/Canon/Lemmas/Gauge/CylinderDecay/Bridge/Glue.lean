/-
Connections and forms of a bundle glued from their components in coordinate systems.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Bundle

/-!
# Gluing in coordinate systems

Components in coordinate systems that cover an open set of the manifold and agree on overlaps come
from one smooth one-form there.  Components of a connection of a coordinate model come from a
connection of the bundle, which is flat if they are.

## Main definitions and results

* `Gauge.CylinderDecay.oneFormOf`: the one-form with given components in a coordinate system.
* `Gauge.CylinderDecay.exists_oneForm_of_components`: gluing one-forms.
* `Gauge.CylinderDecay.Charts.exists_connection_of_components`: gluing connections.
* `Gauge.CylinderDecay.Charts.isFlat_of_curv_eq_zero`: a connection with flat components is flat.
-/

open scoped Manifold ContDiff Topology
open Filter Set

set_option maxSynthPendingDepth 3

noncomputable section

universe u w

namespace Gauge.CylinderDecay

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The one-form with the given components in a coordinate system, used on its domain. -/
def oneFormOf (ψ : OpenPartialHomeomorph M Coord) (F : Fin 3 → Coord → 𝔸) :
    (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸 :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, Coord) ψ fun x : Coord =>
    ContinuousAlternatingMap.ofSubsingleton ℝ Coord 𝔸 (0 : Fin 1)
      (∑ l, (ContinuousLinearMap.proj l).smulRight (F l x))

/-- The value of a one-form with given components. -/
theorem oneFormOf_apply (ψ : OpenPartialHomeomorph M Coord) (F : Fin 3 → Coord → 𝔸) (p : M)
    (v : TangentSpace (𝓡 3) p) :
    oneFormOf ψ F p ![v] =
      ∑ l, (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p v) l • F l (ψ p) := by
  show (∑ l, (ContinuousLinearMap.proj l).smulRight (F l (ψ p)) : Coord →L[ℝ] 𝔸)
    (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p v) = _
  rw [_root_.sum_apply]
  rfl

namespace IsSmoothSystem

variable {ψ ψ' : OpenPartialHomeomorph M Coord}

/-- The differential of the coordinates undoes that of the parametrisation. -/
theorem mfderiv_mfderiv_symm (h : IsSmoothSystem ψ) {x : Coord} (hx : x ∈ ψ.target) (u : Coord) :
    (mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ (ψ.symm x) (mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x u) : Coord) =
      u := by
  have hc := mfderiv_comp x (h.mdifferentiableAt (ψ.map_target hx)) (h.mdifferentiableAt_symm hx)
  have hid : (⇑ψ ∘ ⇑ψ.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [ψ.open_target.mem_nhds hx] with z hz using ψ.right_inv hz
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  exact (congr($hc u)).symm

/-- The differential of a second system through the change of coordinates. -/
theorem mfderiv_eq_sum_jac (h : IsSmoothSystem ψ) (h' : IsSmoothSystem ψ') {p : M}
    (hp : p ∈ ψ.source) (hp' : p ∈ ψ'.source) (v : TangentSpace (𝓡 3) p) (j : Fin 3) :
    (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ' p v) j =
      ∑ l, (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p v) l *
        jac (chartChange ψ ψ') (ψ p) l j := by
  set u : Coord := mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p v with hu
  have hxs : ψ.symm (ψ p) = p := ψ.left_inv hp
  have hc := mfderiv_comp (ψ p) (h'.mdifferentiableAt (hxs.symm ▸ hp'))
    (h.mdifferentiableAt_symm (ψ.map_source hp))
  rw [mfderiv_eq_fderiv] at hc
  have h1 : (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ' p v) =
      fderiv ℝ (chartChange ψ ψ') (ψ p) u := by
    have key : ∀ (q : M) (w : EuclideanSpace ℝ (Fin 3)), q = p → w = v →
        (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ' q w) =
          mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ' p v := by
      rintro q w rfl rfl
      rfl
    exact ((congr($hc u)).trans (key _ _ hxs (h.mfderiv_symm_mfderiv hp v))).symm
  rw [h1]
  conv_lhs => rw [coord_eq_sum_smul_single u]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jac, pd,
    Matrix.of_apply]

variable [IsManifold (𝓡 3) ∞ M]

/-- A one-form with smooth components is smooth. -/
theorem contDiffWithinAt_oneFormOf (h : IsSmoothSystem ψ) {F : Fin 3 → Coord → 𝔸} {V : Set Coord}
    (hV : IsOpen V) (hF : ∀ l, ContDiffOn ℝ ∞ (F l) V) {p : M} (hp : p ∈ ψ.source)
    (hpV : ψ p ∈ V) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) p (oneFormOf ψ F)) (range (𝓡 3))
      (extChartAt (𝓡 3) p p) := by
  refine Manifold.contDiffWithinAt_formInChart_pullback
    (Filter.eventually_of_mem (ψ.open_source.mem_nhds hp) fun q hq =>
      h.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hq)) ?_
  have he : Manifold.formInChartB 𝓘(ℝ, Coord) (ψ p) (fun x : Coord =>
      ContinuousAlternatingMap.ofSubsingleton ℝ Coord 𝔸 (0 : Fin 1)
        (∑ l, (ContinuousLinearMap.proj l).smulRight (F l x))) = fun x : Coord =>
      ContinuousAlternatingMap.ofSubsingleton ℝ Coord 𝔸 (0 : Fin 1)
        (∑ l, (ContinuousLinearMap.proj l).smulRight (F l x)) :=
    Manifold.formInChart_modelSpace 𝓘(ℝ, Coord) (V := 𝔸) (k := 1) (ψ p) _
  refine ContDiffWithinAt.congr_of_mem ?_ (fun z _ => congrFun he z) (mem_range_self _)
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 : ContDiffOn ℝ ∞ (fun x : Coord =>
      ∑ l, (ContinuousLinearMap.proj l : Coord →L[ℝ] ℝ).smulRight (F l x)) V :=
    ContDiffOn.sum fun l _ => contDiffOn_const.smulRight (hF l)
  exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord) (F := 𝔸)
      (0 : Fin 1)).contDiff.comp_contDiffAt _
    (h1.contDiffAt (hV.mem_nhds (by simpa using hpV))) :)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a function through its derivative in coordinates. -/
theorem fromTangentSpace_mfderiv_eq_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : IsSmoothSystem ψ) {f : M → V} {p : M} (hp : p ∈ ψ.source)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f p) (v : TangentSpace (𝓡 3) p) :
    NormedSpace.fromTangentSpace (f p) (mfderiv (𝓡 3) 𝓘(ℝ, V) f p v) =
      ∑ l, (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p v) l •
        pd l (fun y => f (ψ.symm y)) (ψ p) := by
  set u : Coord := mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p v with hu
  have hxs : ψ.symm (ψ p) = p := ψ.left_inv hp
  have hc := mfderiv_comp (ψ p) (hxs.symm ▸ hf) (h.mdifferentiableAt_symm (ψ.map_source hp))
  rw [mfderiv_eq_fderiv] at hc
  have h1 : fderiv ℝ (fun y => f (ψ.symm y)) (ψ p) u =
      NormedSpace.fromTangentSpace (f p) (mfderiv (𝓡 3) 𝓘(ℝ, V) f p v) := by
    have key : ∀ (q : M) (w : EuclideanSpace ℝ (Fin 3)), q = p → w = v →
        (show V from mfderiv (𝓡 3) 𝓘(ℝ, V) f q w) = mfderiv (𝓡 3) 𝓘(ℝ, V) f p v := by
      rintro q w rfl rfl
      rfl
    exact (congr($hc u)).trans (key _ _ hxs (h.mfderiv_symm_mfderiv hp v))
  rw [← h1]
  conv_lhs => rw [coord_eq_sum_smul_single u]
  simp only [map_sum, map_smul, pd]

end IsSmoothSystem

variable [IsManifold (𝓡 3) ∞ M]

/-- **Gluing one-forms.**  Components in coordinate systems covering an open set that agree on
overlaps are those of one form, smooth on this set and zero off it. -/
theorem exists_oneForm_of_components {ι : Type*} {ψ : ι → OpenPartialHomeomorph M Coord}
    (hψ : ∀ γ, IsSmoothSystem (ψ γ)) {U : Set M} (hU : IsOpen U) {V : ι → Set Coord}
    (hVo : ∀ γ, IsOpen (V γ)) (hVs : ∀ γ, V γ ⊆ (ψ γ).target)
    (hcov : ∀ p ∈ U, ∃ γ, p ∈ (ψ γ).source ∧ ψ γ p ∈ V γ) (F : ι → Fin 3 → Coord → 𝔸)
    (hF : ∀ γ l, ContDiffOn ℝ ∞ (F γ l) (V γ ∩ (ψ γ).symm ⁻¹' U))
    (hcons : ∀ γ δ, ∀ x ∈ V γ, (ψ γ).symm x ∈ U → (ψ γ).symm x ∈ (ψ δ).source →
      chartChange (ψ γ) (ψ δ) x ∈ V δ → ∀ l, F γ l x =
        ∑ j, jac (chartChange (ψ γ) (ψ δ)) x l j • F δ j (chartChange (ψ γ) (ψ δ) x)) :
    ∃ η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸,
      (∀ p, p ∉ U → η p = 0) ∧
      (∀ p₀ : M, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) p₀ η)
        ((extChartAt (𝓡 3) p₀).target ∩ (extChartAt (𝓡 3) p₀).symm ⁻¹' U)) ∧
      ∀ γ l, ∀ x ∈ V γ, (ψ γ).symm x ∈ U → coordOneForm (ψ γ) η l x = F γ l x := by
  classical
  let η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸 := fun p =>
    if hp : p ∈ U then oneFormOf (ψ (hcov p hp).choose) (F (hcov p hp).choose) p else 0
  have key : ∀ γ p, p ∈ U → p ∈ (ψ γ).source → ψ γ p ∈ V γ →
      η p = oneFormOf (ψ γ) (F γ) p := by
    intro γ p hp hs hV
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = (hcov p hp).choose := ⟨_, rfl⟩
    obtain ⟨hsδ, hVδ⟩ := (hcov p hp).choose_spec
    simp only [η, dif_pos hp]
    rw [← hδ] at hsδ hVδ ⊢
    have hxs : (ψ γ).symm (ψ γ p) = p := (ψ γ).left_inv hs
    have hch : chartChange (ψ γ) (ψ δ) (ψ γ p) = ψ δ p := congrArg (ψ δ) hxs
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [show w = ![w 0] from funext fun j => by fin_cases j; rfl, oneFormOf_apply, oneFormOf_apply]
    have hc := hcons γ δ (ψ γ p) hV (hxs.symm ▸ hp) (hxs.symm ▸ hsδ) (hch.symm ▸ hVδ)
    simp only [hc, hch, (hψ γ).mfderiv_eq_sum_jac (hψ δ) hs hsδ, Finset.smul_sum, Finset.sum_smul,
      smul_smul]
    exact Finset.sum_comm
  refine ⟨η, fun p hp => dif_neg hp, fun p₀ z hz => ?_, fun γ l x hx hxU => ?_⟩
  · set q := (extChartAt (𝓡 3) p₀).symm z with hq
    obtain ⟨γ, hs, hV⟩ := hcov q hz.2
    obtain ⟨N, hN⟩ : ∃ N, N = U ∩ ((ψ γ).source ∩ ψ γ ⁻¹' V γ) := ⟨_, rfl⟩
    have hNo : IsOpen N := hN ▸ hU.inter ((ψ γ).isOpen_inter_preimage (hVo γ))
    have hqN : q ∈ N := hN ▸ ⟨hz.2, hs, hV⟩
    have hev : ∀ᶠ y in 𝓝 q, η y = oneFormOf (ψ γ) (F γ) y :=
      Filter.eventually_of_mem (hNo.mem_nhds hqN) fun y hy => by
        rw [hN] at hy
        exact key γ y hy.1 hy.2.1 hy.2.2
    have hsm := (hψ γ).contDiffWithinAt_oneFormOf
      ((hVo γ).inter ((ψ γ).isOpen_inter_preimage_symm hU))
      (fun l => (hF γ l).mono fun y hy => ⟨hy.1, hy.2.2⟩) hs
      ⟨hV, (ψ γ).map_source hs,
        show (ψ γ).symm (ψ γ q) ∈ U by rw [(ψ γ).left_inv hs]; exact hz.2⟩
    have hzq : (extChartAt (𝓡 3) q).symm (extChartAt (𝓡 3) q q) = q := extChartAt_to_inv q
    have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := η)
      (η' := oneFormOf (ψ γ) (F γ)) q (mem_extChartAt_target q) (hzq.symm ▸ hev)
    exact (Manifold.contDiffWithinAt_formInChart p₀ hz.1
      (hsm.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _)))).mono
        (inter_subset_left.trans (extChartAt_target_subset_range p₀))
  · rw [coordOneForm_apply, key γ _ hxU ((ψ γ).map_target (hVs γ hx))
      (by rw [(ψ γ).right_inv (hVs γ hx)]; exact hx), oneFormOf_apply]
    have h1 := (hψ γ).mfderiv_mfderiv_symm (hVs γ hx) (Pi.single l 1)
    rw [(ψ γ).right_inv (hVs γ hx)]
    show ∑ j, (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) (ψ γ) ((ψ γ).symm x)
      (mfderiv 𝓘(ℝ, Coord) (𝓡 3) (ψ γ).symm x (Pi.single l 1 : Coord))) j • F γ j x = _
    erw [h1]
    simp [Pi.single_apply]

variable {G : Submonoid 𝔸} {P : MatrixBundle.{w} (𝓡 3) M G} {o : Manifold.Orientation (𝓡 3) M}
  {ι : Type} [Fintype ι] (C : Charts o P.baseSet ι) (L : LieFrame G)

/-- Every point lies in the inner box of a coordinate system. -/
theorem Charts.exists_mem_innerBox (p : M) :
    ∃ γ, p ∈ (C.ψ γ).source ∧ C.ψ γ p ∈ openBox (C.lo γ) (C.hi γ) := by
  by_contra! h
  refine one_ne_zero ((C.ρ_sum p).symm.trans (Finset.sum_eq_zero fun γ _ => ?_))
  exact image_eq_zero_of_notMem_tsupport fun hp =>
    h γ (C.ρ_support γ hp).1 (C.ρ_support γ hp).2

variable [CompleteSpace 𝔸]

/-- **Gluing connections.**  Components on open sets that cover the manifold which change by the
law of the bundle are those of a connection. -/
theorem Charts.exists_connection_of_components {V : ι → Set Coord} (hVo : ∀ γ, IsOpen (V γ))
    (hVs : ∀ γ, V γ ⊆ (C.ψ γ).target) (hcov : ∀ p, ∃ γ, p ∈ (C.ψ γ).source ∧ C.ψ γ p ∈ V γ)
    (b : ι → Fin 3 → Coord → Fib) (hb : ∀ γ l, ContDiffOn ℝ ∞ (b γ l) (V γ))
    (htr : ∀ γ δ, ∀ x ∈ V γ, x ∈ chartOverlap (C.ψ γ) (C.ψ δ) →
      chartChange (C.ψ γ) (C.ψ δ) x ∈ V δ → ∀ l v,
        pd l (C.bundleRot L γ δ) x v + br (b γ l x) (C.bundleRot L γ δ x v) =
          C.bundleRot L γ δ x (br (∑ j, jac (chartChange (C.ψ γ) (C.ψ δ)) x l j •
            b δ j (chartChange (C.ψ γ) (C.ψ δ) x)) v)) :
    ∃ A : P.Connection, ∀ γ l, ∀ x ∈ V γ,
      localForm L (C.ψ γ) (A.form (C.index γ)) l x = b γ l x := by
  let F : P.ι → ι → Fin 3 → Coord → 𝔸 := fun m γ l x =>
    transport (transitionIn P (C.ψ γ) (C.index γ) m) (transitionIn P (C.ψ γ) m (C.index γ))
      (L.toAlg (b γ l x)) l x
  have hmem : ∀ γ, ∀ x ∈ V γ, (C.ψ γ).symm x ∈ P.baseSet (C.index γ) := fun γ x hx =>
    C.source_subset γ ((C.ψ γ).map_target (hVs γ hx))
  have hpair : ∀ γ i j, IsGaugePair G (transitionIn P (C.ψ γ) i j) (transitionIn P (C.ψ γ) j i)
      ((C.ψ γ).target ∩ (C.ψ γ).symm ⁻¹' (P.baseSet i ∩ P.baseSet j)) :=
    fun γ i j => isGaugePair_transitionIn (C.smooth γ) i j
  have hsm : ∀ m γ l, ContDiffOn ℝ ∞ (F m γ l) (V γ ∩ (C.ψ γ).symm ⁻¹' P.baseSet m) := by
    intro m γ l
    have hp := hpair γ (C.index γ) m
    have hss : V γ ∩ (C.ψ γ).symm ⁻¹' P.baseSet m ⊆ (C.ψ γ).target ∩
        (C.ψ γ).symm ⁻¹' (P.baseSet (C.index γ) ∩ P.baseSet m) :=
      fun x hx => ⟨hVs γ hx.1, hmem γ x hx.1, hx.2⟩
    exact (((hp.smooth_inv.mono hss).mul
      (L.toAlg.contDiff.comp_contDiffOn ((hb γ l).mono inter_subset_left))).mul
        (hp.smooth.mono hss)).add
      ((hp.smooth_inv.mono hss).mul ((contDiffOn_pd hp.isOpen hp.smooth l).mono hss))
  have hcons : ∀ m γ δ, ∀ x ∈ V γ, (C.ψ γ).symm x ∈ P.baseSet m →
      (C.ψ γ).symm x ∈ (C.ψ δ).source → chartChange (C.ψ γ) (C.ψ δ) x ∈ V δ → ∀ l,
      F m γ l x = ∑ j, jac (chartChange (C.ψ γ) (C.ψ δ)) x l j •
        F m δ j (chartChange (C.ψ γ) (C.ψ δ) x) := by
    intro m γ δ x hx hxm hxs hxV l
    have ho : x ∈ chartOverlap (C.ψ γ) (C.ψ δ) := ⟨hVs γ hx, hxs⟩
    have hxk : (C.ψ γ).symm x ∈ P.baseSet (C.index δ) := C.source_subset δ hxs
    have hB := (C.isGaugePair_overlap γ δ).transport_eq_of_frame_identity L ho l
      (htr γ δ x hx ho hxV l)
    have he : (C.ψ δ).symm (chartChange (C.ψ γ) (C.ψ δ) x) = (C.ψ γ).symm x :=
      C.symm_chartChange ho
    have hd : pd l (transitionIn P (C.ψ γ) (C.index δ) m) x =
        ∑ j, jac (chartChange (C.ψ γ) (C.ψ δ)) x l j •
          pd j (transitionIn P (C.ψ δ) (C.index δ) m) (chartChange (C.ψ γ) (C.ψ δ) x) := by
      rw [← pd_comp_eq_sum ((hpair δ (C.index δ) m).differentiableAt
          ⟨hVs δ hxV, hmem δ _ hxV, show _ ∈ P.baseSet m by rw [he]; exact hxm⟩)
        (differentiableAt_of_contDiffOn (C.isOpen_chartOverlap γ δ)
          (C.contDiffOn_chartChange γ δ) ho)]
      refine pd_congr (Filter.eventuallyEq_of_mem ((C.isOpen_chartOverlap γ δ).mem_nhds ho)
        fun y hy => ?_) l
      simp only [transitionIn, C.symm_chartChange hy]
    calc F m γ l x
        = transport (transitionIn P (C.ψ γ) (C.index δ) m) (transitionIn P (C.ψ γ) m (C.index δ))
            (transport (transitionIn P (C.ψ γ) (C.index γ) (C.index δ))
              (transitionIn P (C.ψ γ) (C.index δ) (C.index γ)) (L.toAlg (b γ l x)) l x) l x := by
          rw [(C.isGaugePair_overlap γ δ).transport_transport (hpair γ (C.index δ) m) ho
            ⟨hVs γ hx, hxk, hxm⟩]
          exact (transport_congr (transitionIn_mul_eventuallyEq (C.smooth γ) (hVs γ hx)
            (hmem γ x hx) hxk hxm) (transitionIn_mul hxm hxk (hmem γ x hx)) _ l).symm
      _ = _ := by
          rw [hB, transport, hd, map_sum]
          simp only [F, transport, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
            smul_mul_assoc, smul_add, Finset.sum_add_distrib, transitionIn, he]
  choose η hη0 hηs hηc using fun m => exists_oneForm_of_components C.smooth (P.isOpen_baseSet m)
    hVo hVs (fun p _ => hcov p) (F m) (hsm m) (hcons m)
  have hval : ∀ m p, p ∈ P.baseSet m → ∀ γ, p ∈ (C.ψ γ).source → C.ψ γ p ∈ V γ →
      ∀ v : TangentSpace (𝓡 3) p, η m p ![v] =
        ∑ l, (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) (C.ψ γ) p v) l • F m γ l (C.ψ γ p) := by
    intro m p hp γ hs hV v
    rw [(C.smooth γ).apply_eq_sum_coordOneForm (η m) hs]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hηc m γ l _ hV (by rw [(C.ψ γ).left_inv hs]; exact hp)]
  refine ⟨⟨η, hηs, fun m p hp v => ?_, hη0, fun i j p hp v => ?_⟩, fun γ l x hx => ?_⟩
  · obtain ⟨γ, hs, hV⟩ := hcov p
    rw [show v = ![v 0] from funext fun t => by fin_cases t; rfl, hval m p hp γ hs hV]
    exact L.mem_lieAlgebra_of_mem_span (Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ((hpair γ _ m).transport_mem L
        (L.toAlg_mem _) ⟨hVs γ hV, hmem γ _ hV,
          show _ ∈ P.baseSet m by rw [(C.ψ γ).left_inv hs]; exact hp⟩ l)))
  · obtain ⟨γ, hs, hV⟩ := hcov p
    have hxs : (C.ψ γ).symm (C.ψ γ p) = p := (C.ψ γ).left_inv hs
    have hi : (C.ψ γ).symm (C.ψ γ p) ∈ P.baseSet i := by rw [hxs]; exact hp.1
    have hj : (C.ψ γ).symm (C.ψ γ p) ∈ P.baseSet j := by rw [hxs]; exact hp.2
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) (P.transition i j) p :=
      ((P.contMDiffOn_transition i j).contMDiffAt
        (((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hp)).mdifferentiableAt
          (by simp)
    rw [hval j p hp.2 γ hs hV, hval i p hp.1 γ hs hV,
      (C.smooth γ).fromTangentSpace_mfderiv_eq_sum hs hd, Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have htt := (hpair γ (C.index γ) i).transport_transport (hpair γ i j)
      ⟨hVs γ hV, hmem γ _ hV, hi⟩ ⟨hVs γ hV, hi, hj⟩ (L.toAlg (b γ l (C.ψ γ p))) l
    rw [transport_congr (transitionIn_mul_eventuallyEq (C.smooth γ) (hVs γ hV) (hmem γ _ hV) hi hj)
      (transitionIn_mul hj hi (hmem γ _ hV))] at htt
    simp only [F, ← htt, mul_smul_comm, smul_mul_assoc, ← smul_add]
    rw [transport]
    simp only [transitionIn, hxs]
    rfl
  · have hp := hpair γ (C.index γ) (C.index γ)
    show L.coord (coordOneForm (C.ψ γ) (η (C.index γ)) l x) = _
    rw [hηc _ γ l x hx (hmem γ x hx)]
    simp only [F]
    rw [hp.transport_of_eq_one ⟨hVs γ hx, hmem γ x hx, hmem γ x hx⟩
      (fun y hy => P.transition_self _ _ hy.2.1), L.coord_toAlg]

/-- **A connection with flat components is flat.** -/
theorem Charts.isFlat_of_curv_eq_zero {V : ι → Set Coord} (hVo : ∀ γ, IsOpen (V γ))
    (hVs : ∀ γ, V γ ⊆ (C.ψ γ).target) (hcov : ∀ p, ∃ γ, p ∈ (C.ψ γ).source ∧ C.ψ γ p ∈ V γ)
    (A : P.Connection) (h0 : ∀ γ l, ∀ x ∈ V γ,
      curv (localForm L (C.ψ γ) (A.form (C.index γ))) l x = 0) : A.IsFlat := by
  intro m p hp
  obtain ⟨γ, hs, hV⟩ := hcov p
  have hxs : (C.ψ γ).symm (C.ψ γ p) = p := (C.ψ γ).left_inv hs
  set W := V γ ∩ ((C.ψ γ).target ∩
    (C.ψ γ).symm ⁻¹' (P.baseSet (C.index γ) ∩ P.baseSet m)) with hW
  have hWo : IsOpen W := (hVo γ).inter (isGaugePair_transitionIn (C.smooth γ) _ _).isOpen
  have hxW : C.ψ γ p ∈ W :=
    ⟨hV, hVs γ hV, C.source_subset γ ((C.ψ γ).map_target (hVs γ hV)),
      show _ ∈ P.baseSet m by rw [hxs]; exact hp⟩
  have hpair := (isGaugePair_transitionIn (C.smooth γ) (C.index γ) m).mono hWo inter_subset_right
  have hc : ∀ l, curv (localForm L (C.ψ γ) (A.form m)) l (C.ψ γ p) = 0 := by
    intro l
    have h1 := curv_frame hWo
      (fun i => (contDiffOn_localForm L (C.smooth γ) A (C.index γ) i).mono
        fun y hy => ⟨hy.2.1, hy.2.2.1⟩)
      (fun i => (contDiffOn_localForm L (C.smooth γ) A m i).mono
        fun y hy => ⟨hy.2.1, hy.2.2.2⟩)
      (hpair.contDiffOn_adjoint L)
      (fun y hy => ⟨hpair.isRot_adjoint L hy, fun i v => hpair.frame_identity L hy i (by
        rw [toAlg_localForm L A hy.2.2.2, toAlg_localForm L A hy.2.2.1]
        exact coordOneForm_transition (C.smooth γ) A hy.2.1 hy.2.2.1 hy.2.2.2 i) v⟩) hxW l
    rw [h0 γ l _ hV] at h1
    exact (hpair.isRot_adjoint L hxW).injective (h1.symm.trans (map_zero _).symm)
  have h2 := curvature_eq_zero_of_curv L (C.smooth γ) A (hVs γ hV)
    (show _ ∈ P.baseSet m by rw [hxs]; exact hp) hc
  rw [hxs] at h2
  exact h2

end Gauge.CylinderDecay

end
