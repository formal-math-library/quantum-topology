/-
The differential of the projection to a quotient manifold of representations.
-/
import Canon.Lemmas.Goldman.Symplectic.Slice
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.RCLike.Basic

/-!
# The differential of the projection to a smooth quotient

For a second countable group the differential of the projection to a smooth quotient kills
exactly the coboundaries at points whose infinitesimal centraliser is a subspace of the centre,
as an orbit is a countable union of images of balls of the dimension of a complement of this
subspace.

## Main results

* `Goldman.IsSmoothQuotient.mfderiv_proj_eq`: the differential on a smooth family.
* `Goldman.IsSmoothQuotient.projDeriv_eq_zero_iff`: the kernel consists of the coboundaries.
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
  {π : Type} [Group π] {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin d)) M] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M]
      [T2Space M]
  {U : Set (π →* G)} {p : U → M}

omit [FiniteDimensional 𝕜 E] in
/-- A parametrisation restricts to the part that lands in an open set. -/
theorem IsLocalParametrization.exists_restrict {n : ℕ} {V : Opens (EuclideanSpace 𝕜 (Fin n))}
    {ψ : V → (π →* G)} (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ) (hU : IsOpen[homTopology π G] U)
    (x : V) (hx : ψ x ∈ U) :
    ∃ (V' : Opens (EuclideanSpace 𝕜 (Fin n))) (ψ' : V' → U) (x' : V'),
      IsLocalParametrization 𝓘(𝕜, E) (fun y => (ψ' y).1) ∧ (ψ' x').1 = ψ x := by
  let _ := homTopology π G
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (hU.preimage hψ.isEmbedding.continuous)
  let V' : Opens (EuclideanSpace 𝕜 (Fin n)) := ⟨V ∩ O, V.isOpen.inter hO⟩
  let j : V' → V := fun y => ⟨y, y.2.1⟩
  have hjmem : ∀ y : V', ψ (j y) ∈ U := fun y => by
    have : j y ∈ ψ ⁻¹' U := hOeq ▸ y.2.2
    exact this
  have hxO : (x : EuclideanSpace 𝕜 (Fin n)) ∈ O := by
    have : x ∈ ψ ⁻¹' U := hx
    rw [← hOeq] at this
    exact this
  have hj : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal
      V'.isOpen.isOpenEmbedding_subtypeVal
  refine ⟨V', fun y => ⟨ψ (j y), hjmem y⟩, ⟨x, x.2, hxO⟩,
    ⟨hψ.isEmbedding.comp hj.isEmbedding, ?_, fun γ y => ?_, fun y v hv => ?_⟩, rfl⟩
  · exact ((Topology.IsOpenEmbedding.mk hψ.isEmbedding hψ.isOpen_range).comp hj).isOpen_range
  · refine ((contMDiffAt_subtype_iff (U := V') (x := y) (f := fun z => extendParam ψ z γ)).2
      (hψ.contMDiffAt_extendParam γ (j y))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
    exact (congrArg (fun f : π →* G => f γ) (extendParam_coe ψ (j z))).symm
  · refine hψ.eq_zero_of_paramVariation (j y) v fun γ => ?_
    have h : (fun z : V' => ψ (j z) γ) = (fun z => extendParam ψ z γ) ∘ Subtype.val :=
      funext fun z => (congrArg (fun f : π →* G => f γ) (extendParam_coe ψ (j z))).symm
    have hd := hψ.contMDiffAt_extendParam γ (j y)
    refine (rightLogDeriv_eq_zero_iff 𝓘(𝕜, E) hd v).2 ?_
    have hc := mfderiv_comp_apply (I' := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))) (I'' := 𝓘(𝕜, E)) y
      (hd.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [mfderiv_opens_val] at hc
    have h' := hv γ
    rw [h] at h'
    exact hc.symm.trans h'

variable {g : ℕ} (e : π ≃* SurfaceGroup g) (B : E →L[𝕜] E →L[𝕜] 𝕜)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
  {Z : Submodule 𝕜 E} (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) (hUZ : U ⊆ centralizerLocus G π Z)
  (hp : IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p)

include e B hB hsym hnd in
/-- Every point of a set with minimal infinitesimal centralisers lies in a parametrisation of a
part of the set. -/
theorem IsSmoothQuotient.exists_parametrization
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π)
    (hp : IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p) (φ : U) :
    ∃ (n : ℕ) (V : Opens (EuclideanSpace 𝕜 (Fin n))) (ψ : V → U) (x : V),
      IsLocalParametrization 𝓘(𝕜, E) (fun y => (ψ y).1) ∧ ψ x = φ := by
  obtain ⟨n, V, ρ, x, hψ, hx, -⟩ :=
    exists_localParametrization e B hB hsym hnd φ.1 (hUW φ.2)
  obtain ⟨V', ψ', x', hψ', hx'⟩ :=
    hψ.exists_restrict hp.isOpen x (show ρ x ∈ U from hx.symm ▸ φ.2)
  exact ⟨n, V', ψ', x', hψ', Subtype.ext (hx'.trans hx)⟩

include e B hB hsym hnd hZ hUZ hp in
/-- Every point of the set lies in a parametrisation of a part of the set. -/
theorem IsSmoothQuotient.exists_parametrization_of_fixed (φ : U) :
    ∃ (n : ℕ) (V : Opens (EuclideanSpace 𝕜 (Fin n))) (ψ : V → U) (x : V),
      IsLocalParametrization 𝓘(𝕜, E) (fun y => (ψ y).1) ∧ ψ x = φ := by
  obtain ⟨n, V, ρ, x, hψ, hx, -⟩ :=
    exists_localParametrization_of_fixed e B hB hsym hnd hZ φ.1 (hUZ φ.2)
  obtain ⟨V', ψ', x', hψ', hx'⟩ :=
    hψ.exists_restrict hp.isOpen x (show ρ x ∈ U from hx.symm ▸ φ.2)
  exact ⟨n, V', ψ', x', hψ', Subtype.ext (hx'.trans hx)⟩

variable {n : ℕ} {V : Opens (EuclideanSpace 𝕜 (Fin n))}

/-- The differential of the projection read in a parametrisation. -/
def projDeriv (p : U → M) (ψ : V → U) (x : V) :
    EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  @id _ (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (p ∘ ψ) x)

variable {ψ : V → U} (hψ : IsLocalParametrization 𝓘(𝕜, E) fun y => (ψ y).1)

omit [FiniteDimensional 𝕜 E] in
include hp hψ in
/-- The projection composed with a parametrisation, on the whole Euclidean space. -/
theorem IsSmoothQuotient.exists_total (x : V) :
    ∃ ρ : EuclideanSpace 𝕜 (Fin n) → U, (∀ y : V, ρ y = ψ y) ∧
      (∀ γ, ∀ y : V, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞ (fun w => (ρ w).1 γ) y) ∧
      ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ (fun w => p (ρ w))
          x ∧
      @id (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (fun w => p (ρ w)) x)
            =
          projDeriv p ψ x := by
  classical
  let ρ : EuclideanSpace 𝕜 (Fin n) → U := fun w => if hw : w ∈ V then ψ ⟨w, hw⟩ else ψ x
  have hρ : ∀ y : V, ρ y = ψ y := fun y => dif_pos y.2
  have hcomp : (fun w => p (ρ w)) ∘ Subtype.val = p ∘ ψ := funext fun y => by simp [hρ y]
  have hsm : ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞
      (fun w => p (ρ w)) x :=
    (contMDiffAt_subtype_iff (U := V) (x := x) (f := fun w => p (ρ w))).1
      (by rw [show (fun y : V => p (ρ y)) = p ∘ ψ from hcomp]
          exact (hp.submersion n V ψ hψ).1 x)
  refine ⟨ρ, hρ, fun γ y => (hψ.contMDiffAt_extendParam γ y).congr_of_eventuallyEq ?_, hsm, ?_⟩
  · filter_upwards [V.isOpen.mem_nhds y.2] with w hw
    rw [show ρ w = ψ ⟨w, hw⟩ from hρ ⟨w, hw⟩]
    exact (congrArg (fun f : π →* G => f γ)
      (extendParam_coe (fun z => (ψ z).1) ⟨w, hw⟩)).symm
  · ext1 v
    have hc := mfderiv_comp_apply x (hsm.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [mfderiv_opens_val] at hc
    rw [projDeriv, ← hcomp]
    exact hc.symm

include e hp hψ in
/-- The differential of the projection on a smooth family is read from its variation. -/
theorem IsSmoothQuotient.mfderiv_proj_eq {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {ρ : P → U} {y : P} (hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun q => (ρ q).1 γ) y) (x : V)
    (hx : ρ y = ψ x) :
    ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ (fun q => p (ρ q)) y ∧
      ∀ (v : P) (w : EuclideanSpace 𝕜 (Fin n)),
        (∀ γ, paramVariation (E := E) (fun z => (ψ z).1) x w γ =
          rightLogDeriv 𝓘(𝕜, E) (fun q => (ρ q).1 γ) y v) →
        @id (EuclideanSpace 𝕜 (Fin d)) (mfderiv 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))
            (fun q => p (ρ q)) y v) =
          projDeriv p ψ x w := by
  obtain ⟨T, hT, hTsm, hTp, hTd⟩ := hp.exists_total hψ x
  obtain ⟨τ, hτ, hτy, hev⟩ :=
    hψ.exists_contDiffAt_factor e (ρ := fun q => (ρ q).1) hρ x (congrArg Subtype.val hx)
  have heq : (fun q => p (ρ q)) =ᶠ[𝓝 y] fun q => p (T (τ q)) := by
    filter_upwards [hev] with q hq
    refine congrArg p (Subtype.ext ?_)
    rw [show T (τ q) = ψ ⟨τ q, hq.1⟩ from hT ⟨τ q, hq.1⟩]
    exact hq.2.symm.trans (extendParam_coe (fun z => (ψ z).1) ⟨τ q, hq.1⟩)
  have hTp' : ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞
      (fun w => p (T w)) (τ y) := by
    rw [hτy]; exact hTp
  refine ⟨(hTp'.comp y hτ.contMDiffAt).congr_of_eventuallyEq heq, fun v w hw => ?_⟩
  have hwv : fderiv 𝕜 τ y v = w := by
    refine sub_eq_zero.1 (hψ.eq_zero_of_paramVariation x _ fun γ => ?_)
    have h1 := hw γ
    rw [rightLogDeriv_congr 𝓘(𝕜, E) (x := fun q => (ρ q).1 γ)
      (y := fun q => extendParam (fun z => (ψ z).1) (τ q) γ)
      (hev.mono fun q hq => by simp [hq.2]),
      rightLogDeriv_comp 𝓘(𝕜, E) (y := fun z => extendParam (fun z => (ψ z).1) z γ)
        (hτy.symm ▸ hψ.contMDiffAt_extendParam γ x) (hτ.differentiableAt (by simp)), hτy] at h1
    simp only [paramVariation, ContinuousLinearMap.comp_apply] at h1 ⊢
    rw [map_sub, h1, sub_self]
  have hm : mfderiv 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (fun q => p (ρ q)) y =
      mfderiv 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (fun q => p (T (τ q))) y := heq.mfderiv_eq
  rw [hm]
  have hc := mfderiv_comp_apply (I' := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)))
      (I'' := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))) y
    (g := fun w => p (T w)) (f := τ)
    (hTp'.mdifferentiableAt (by simp)) (hτ.contMDiffAt.mdifferentiableAt (by simp)) v
  refine hc.trans ?_
  rw [mfderiv_eq_fderiv, hτy, ← hTd]
  exact congrArg (fun z => @id (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
    (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (fun w => p (T w)) x) z)
        hwv

variable [SecondCountableTopology G]

include e B hB hsym hnd hZ hUZ hp hψ in
/-- **The kernel of the differential of the projection consists of the coboundaries.** -/
theorem IsSmoothQuotient.projDeriv_eq_zero_iff (x : V) (w : EuclideanSpace 𝕜 (Fin n)) :
    projDeriv (d := d) p ψ x w = 0 ↔ ∃ X : E, ∀ γ,
      paramVariation (E := E) (fun z => (ψ z).1) x w γ = X - chartAd 𝓘(𝕜, E) ((ψ x).1 γ) X := by
  classical
  have hφ : (ψ x).1 ∈ centralizerLocus G π Z := hUZ (ψ x).2
  set D : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] π → E :=
    { toFun := fun v => paramVariation (E := E) (fun z => (ψ z).1) x v
      map_add' := fun a b => funext fun γ => by simp [paramVariation]
      map_smul' := fun r a => funext fun γ => by simp [paramVariation] } with hDdef
  set δ : E →ₗ[𝕜] π → E :=
    { toFun := fun X γ => X - chartAd 𝓘(𝕜, E) ((ψ x).1 γ) X
      map_add' := fun a b => funext fun γ => by simp; abel
      map_smul' := fun r a => funext fun γ => by simp [smul_sub] } with hδdef
  set A := (projDeriv (d := d) p ψ x).toLinearMap with hA
  set T : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := (LinearMap.range δ).comap D with hT
  have hTA : T ≤ LinearMap.ker A := by
    rintro v ⟨X, hX⟩
    let ρ : 𝕜 → U := fun t =>
      ⟨conjHom (param 𝓘(𝕜, E) G (origin 𝓘(𝕜, E) G + t • X)) (ψ x).1, hp.conj_mem _ _ (ψ x).2⟩
    have hd : HasFDerivAt (fun t : 𝕜 => origin 𝓘(𝕜, E) G + t • X)
        (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) X) 0 :=
      ((ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) X).hasFDerivAt).const_add _
    have hpar : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (param 𝓘(𝕜, E) G) (origin 𝓘(𝕜, E) G + (0 : 𝕜) • X) :=
      contMDiffAt_param 𝓘(𝕜, E) (by
        rw [zero_smul, add_zero]; exact mem_extChartAt_target (I := 𝓘(𝕜, E)) (1 : G))
    have hf : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞
        (fun t : 𝕜 => param 𝓘(𝕜, E) G (origin 𝓘(𝕜, E) G + t • X)) 0 :=
      hpar.comp 0 (f := fun t : 𝕜 => origin 𝓘(𝕜, E) G + t • X)
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.contMDiffAt
    have hρ0 : ρ 0 = ψ x := Subtype.ext (by simp [ρ])
    have hη : ∀ γ, rightLogDeriv 𝓘(𝕜, E) (fun t => (ρ t).1 γ) 0 1 =
        X - chartAd 𝓘(𝕜, E) ((ψ x).1 γ) X := by
      intro γ
      have h1 := rightLogDeriv_conjHom (E := E) (ρ := fun _ : 𝕜 => (ψ x).1) hf
        (fun _ => contMDiffAt_const) γ (1 : 𝕜)
      have h2 : rightLogDeriv 𝓘(𝕜, E) (fun t : 𝕜 => param 𝓘(𝕜, E) G (origin 𝓘(𝕜, E) G + t • X)) 0
          (1 : 𝕜) = X := by
        rw [rightLogDeriv_comp 𝓘(𝕜, E) (y := param 𝓘(𝕜, E) G)
            (f := fun t : 𝕜 => origin 𝓘(𝕜, E) G + t • X)
          hpar hd.differentiableAt, hd.fderiv]
        show chartAd 𝓘(𝕜, E) (param 𝓘(𝕜, E) G _) (chartLogDeriv 𝓘(𝕜, E) G _ _) = X
        simp [chartLogDeriv_origin]
      refine h1.trans ?_
      rw [h2]
      simp
    have h := (hp.mfderiv_proj_eq e hψ (ρ := ρ) (y := (0 : 𝕜))
      (fun γ => (hf.mul contMDiffAt_const).mul hf.inv) x hρ0).2 1 v fun γ => by
        rw [hη γ]
        exact (congrFun hX γ).symm
    have hconst : (fun t => p (ρ t)) = fun _ : 𝕜 => p (ψ x) := funext fun t =>
      ((hp.eq_iff (ψ x) (ρ t)).2 ⟨_, rfl⟩).symm
    rw [hconst, mfderiv_const] at h
    exact LinearMap.mem_ker.2 h.symm
  suffices hKT : LinearMap.ker A = T by
    show A w = 0 ↔ _
    rw [← LinearMap.mem_ker, hKT]
    show D w ∈ LinearMap.range δ ↔ _
    exact ⟨fun ⟨X, hX⟩ => ⟨X, fun γ => (congrFun hX γ).symm⟩,
      fun ⟨X, hX⟩ => ⟨X, funext fun γ => (hX γ).symm⟩⟩
  refine (Submodule.eq_of_le_of_finrank_le hTA (not_lt.1 fun hlt => ?_)).symm
  -- the coboundaries have the dimension of a complement of the centraliser
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Z
  have hDinj : Injective D := (injective_iff_map_eq_zero D).2 fun v hv =>
    hψ.eq_zero_of_paramVariation x v fun γ => congrFun hv γ
  have hTdim : Module.finrank 𝕜 C ≤ Module.finrank 𝕜 T := by
    have hδC : Injective (δ.domRestrict C) := (injective_iff_map_eq_zero _).2 fun c hc =>
      Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _
        ((hφ c).1 fun γ => (sub_eq_zero.1 (congrFun hc γ)).symm) c.2)
    have hrange : LinearMap.range δ ≤ Submodule.map D T := by
      rintro _ ⟨X, rfl⟩
      obtain ⟨v, hv⟩ := hψ.exists_paramVariation_eq_of_fixed e B hB hsym hnd hZ x hφ
          (u := δ X) fun a b => by
        show X - chartAd 𝓘(𝕜, E) ((ψ x).1 (a * b)) X = _
        simp [hδdef, map_mul, chartAd_mul]
      exact ⟨v, ⟨X, (funext hv).symm⟩, funext hv⟩
    let L : C →ₗ[𝕜] Submodule.map D T :=
      (δ.domRestrict C).codRestrict _ fun c => hrange ⟨c, rfl⟩
    have hLinj : Injective L := fun a b h => hδC (congrArg Subtype.val h)
    exact (LinearMap.finrank_le_finrank_of_injective hLinj).trans_eq
      (Submodule.equivMapOfInjective D hDinj T).finrank_eq.symm
  -- the fibre through the point
  obtain ⟨R, hR, hRsm, hRp, hRd⟩ := hp.exists_total hψ x
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(𝕜, E) ∞
  set m₀ := p (ψ x) with hm₀
  let q : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin d) := fun w =>
    extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m₀ (p (R w))
  have hloc : ∀ᶠ w in 𝓝 (x : EuclideanSpace 𝕜 (Fin n)),
      w ∈ V ∧ p (R w) ∈ (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m₀).source := by
    refine Eventually.and (V.isOpen.eventually_mem x.2)
      (hRp.continuousAt.preimage_mem_nhds ?_)
    rw [hR x]
    exact extChartAt_source_mem_nhds m₀
  have hqs : ∀ᶠ w in 𝓝 (x : EuclideanSpace 𝕜 (Fin n)), ContDiffAt 𝕜 ∞ q w := by
    filter_upwards [hloc] with w ⟨hwV, hws⟩
    have hcm : ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞
        (fun w => p (R w)) w :=
      (hp.mfderiv_proj_eq e hψ (ρ := R) (fun γ => hRsm γ ⟨w, hwV⟩) ⟨w, hwV⟩ (hR ⟨w, hwV⟩)).1
    exact ((contMDiffAt_extChartAt' (by
        rw [← extChartAt_source 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))]
        exact hws)).comp w
      hcm).contDiffAt
  have hqd : fderiv 𝕜 q x = projDeriv p ψ x := by
    rw [← hRd, mfderiv_eq_fderiv_chart (I := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))) (y := m₀)
        (hRp.mdifferentiableAt (by simp))
      (by rw [hR x])]
  have hsurjA : Surjective A := (hp.submersion n V ψ hψ).2 x
  have hrk : ∀ᶠ w in 𝓝 (x : EuclideanSpace 𝕜 (Fin n)),
      Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 q w).toLinearMap) ≤
        Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 q x).toLinearMap) :=
    Eventually.of_forall fun w => by
      rw [hqd, show LinearMap.range (projDeriv p ψ x).toLinearMap = ⊤ from
        LinearMap.range_eq_top.2 hsurjA, finrank_top]
      exact Submodule.finrank_le _
  obtain ⟨e₁, hx₁, he₁x, he₁s, -, he₁lev, -⟩ := exists_levelSet_chart q x hqs hrk
  let K := LinearMap.ker (fderiv 𝕜 q x).toLinearMap
  have hK : Module.finrank 𝕜 C < Module.finrank 𝕜 K := by
    have : LinearMap.ker (fderiv 𝕜 q x).toLinearMap = LinearMap.ker A := by rw [hqd]
    show _ < Module.finrank 𝕜 (LinearMap.ker (fderiv 𝕜 q x).toLinearMap)
    rw [this]
    omega
  obtain ⟨O, hOsub, hO, hxO⟩ := eventually_nhds_iff.1 hloc
  -- Hausdorff dimensions are taken over `ℝ`
  let _ : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 C
  have : IsScalarTower ℝ 𝕜 C := RestrictScalars.isScalarTower ℝ 𝕜 C
  have : FiniteDimensional ℝ C := FiniteDimensional.trans ℝ 𝕜 C
  have : FiniteDimensional ℝ K := FiniteDimensional.trans ℝ 𝕜 K
  -- the pieces of the orbit
  let S : Set G := {k | ∃ y : V, (y : EuclideanSpace 𝕜 (Fin n)) ∈ e₁.source ∧
    conjHom k (ψ x).1 = (ψ y).1}
  have hpiece : ∀ k ∈ S, ∃ N ∈ 𝓝 k, ∃ (W : Set C) (Z : C → K),
      Convex ℝ W ∧ ContDiffOn 𝕜 1 Z W ∧ ∀ k' ∈ N, ∀ y : V,
        (y : EuclideanSpace 𝕜 (Fin n)) ∈ e₁.source → conjHom k' (ψ x).1 = (ψ y).1 →
        (e₁ y).2 ∈ Z '' W := by
    rintro k ⟨y, hy, hky⟩
    obtain ⟨hts, ht0, -⟩ := rightLogDeriv_transversal (G := G) C
    let ρ : C → (π →* G) := fun c => conjHom k (conjHom (transversal E C c) (ψ x).1)
    have hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, C) 𝓘(𝕜, E) ∞ (fun c => ρ c γ) 0 := fun γ =>
      (contMDiffAt_const.mul ((hts.self_of_nhds.mul contMDiffAt_const).mul
        hts.self_of_nhds.inv)).mul contMDiffAt_const
    have hρ0 : ρ 0 = (ψ y).1 := by simp [ρ, ht0, hky]
    obtain ⟨τ, hτ, hτ0, hev⟩ := hψ.exists_contDiffAt_factor e hρ y hρ0
    have he₁y : ContDiffAt 𝕜 ∞ e₁ (τ 0) := by
      rw [hτ0]; exact he₁s.contDiffAt (e₁.open_source.mem_nhds hy)
    have hZ : ContDiffAt 𝕜 ∞ (fun c => (e₁ (τ c)).2) (0 : C) :=
      contDiff_snd.contDiffAt.comp (0 : C) (he₁y.comp (0 : C) hτ)
    obtain ⟨W₀, hW₀, -, hZon⟩ :=
      (hZ.contDiffWithinAt (s := univ)).contDiffOn (m := 1) (by simp) (by simp)
    rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ] at hW₀
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hW₀ hev)
    refine ⟨(fun l => k⁻¹ * l) ⁻¹' {l | ∃ c ∈ Metric.ball (0 : C) r, ∃ z,
        conjHom z (ψ x).1 = (ψ x).1 ∧ l = transversal E C c * z}, ?_,
      Metric.ball 0 r, fun c => (e₁ (τ c)).2, convex_ball _ _,
      hZon.mono fun c hc => (hball hc).1, ?_⟩
    · refine (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ?_
      show _ ∈ 𝓝 (k⁻¹ * k)
      rw [inv_mul_cancel]
      exact exists_eventually_eq_transversal_mul_of_fixed e hφ hC (Metric.ball_mem_nhds _ hr)
    · rintro k' ⟨c, hc, z, hz, hl⟩ y' hy' hk'
      refine ⟨c, hc, ?_⟩
      obtain ⟨hcV, hcρ⟩ := (hball hc).2
      have hk'' : k' = k * (transversal E C c * z) := by rw [← hl, mul_inv_cancel_left]
      have h1 : (ψ ⟨τ c, hcV⟩).1 = (ψ y').1 := by
        rw [← hk', hk'', conjHom_mul, conjHom_mul, hz]
        exact (extendParam_coe (fun z => (ψ z).1) ⟨τ c, hcV⟩).symm.trans hcρ
      have h2 := congrArg Subtype.val
        ((@Topology.IsEmbedding.injective _ _ _ (homTopology π G) _ hψ.isEmbedding) h1)
      show (e₁ (τ c)).2 = _
      rw [show τ c = (y' : EuclideanSpace 𝕜 (Fin n)) from h2]
  choose! N hN W Z hW hZ hcover using hpiece
  obtain ⟨t, htS, htc, hSt⟩ := countable_cover_nhdsWithin (s := S)
    fun k hk => mem_nhdsWithin_of_mem_nhds (hN k hk)
  -- a ball of the fibre lies in countably many pieces
  have h0t : ((0 : LinearMap.range (fderiv 𝕜 q x).toLinearMap), (0 : K)) ∈ e₁.target := by
    have := e₁.map_source hx₁
    rw [he₁x] at this
    exact this
  have hnear : ∀ᶠ v in 𝓝 (0 : K), ((0 : LinearMap.range (fderiv 𝕜 q x).toLinearMap), v) ∈
      e₁.target ∧ e₁.symm (0, v) ∈ O := by
    have hc : ContinuousAt (fun v : K => e₁.symm (0, v)) 0 :=
      (e₁.continuousAt_symm h0t).comp (f := fun v : K => (0, v))
        (continuous_const.prodMk continuous_id).continuousAt
    refine Eventually.and ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (e₁.open_target.mem_nhds h0t)) (hc.preimage_mem_nhds (hO.mem_nhds ?_))
    have : e₁.symm ((0 : LinearMap.range (fderiv 𝕜 q x).toLinearMap), (0 : K)) = x := by
      rw [← show e₁ x = (0, 0) from he₁x, e₁.left_inv hx₁]
    rw [this]
    exact hxO
  have hsub : {v : K | ((0 : LinearMap.range (fderiv 𝕜 q x).toLinearMap), v) ∈ e₁.target ∧
      e₁.symm (0, v) ∈ O} ⊆ ⋃ k ∈ t, Z k '' W k := by
    rintro v ⟨hv, hvO⟩
    obtain ⟨hvV, hvs⟩ := hOsub _ hvO
    have hlev := (he₁lev _ (e₁.map_target hv)).2 (by rw [e₁.right_inv hv])
    have hpp : p (ψ x) = p (ψ ⟨_, hvV⟩) := by
      rw [← hR ⟨_, hvV⟩]
      refine (extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m₀).injOn (mem_extChartAt_source m₀) hvs ?_
      refine (Eq.trans ?_ hlev.symm)
      show _ = extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) m₀ (p (R x))
      rw [hR x]
    obtain ⟨k, hk⟩ := (hp.eq_iff _ _).1 hpp
    have hkS : k ∈ S := ⟨⟨_, hvV⟩, e₁.map_target hv, hk⟩
    obtain ⟨k₀, hk₀, hkk₀⟩ := mem_iUnion₂.1 (hSt hkS)
    refine mem_iUnion₂.2 ⟨k₀, hk₀, ?_⟩
    have := hcover k₀ (htS hk₀) k hkk₀ ⟨_, hvV⟩ (e₁.map_target hv) hk
    rwa [e₁.right_inv hv] at this
  have hdim : dimH (⋃ k ∈ t, Z k '' W k) ≤ Module.finrank ℝ C := by
    rw [dimH_bUnion htc]
    refine iSup₂_le fun k hk => ?_
    refine (((hZ k (htS hk)).restrict_scalars ℝ).dimH_image_le (hW k (htS hk))
      subset_rfl).trans ?_
    exact (dimH_mono (subset_univ _)).trans (Real.dimH_of_mem_nhds (x := (0 : C)) univ_mem).le
  have := (Real.dimH_of_mem_nhds hnear).symm.le.trans ((dimH_mono hsub).trans hdim)
  refine absurd (Nat.cast_le.1 this) (not_le.2 ?_)
  rw [← Module.finrank_mul_finrank ℝ 𝕜 C, ← Module.finrank_mul_finrank ℝ 𝕜 K]
  exact Nat.mul_lt_mul_of_pos_left hK Module.finrank_pos

end Goldman
