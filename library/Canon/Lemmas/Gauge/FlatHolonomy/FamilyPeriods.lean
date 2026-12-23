/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.TransportFamily
import Canon.Lemmas.Gauge.FlatHolonomy.Family
import Canon.Lemmas.Gauge.PeriodCup
import Canon.Lemmas.Goldman.LieGroup.Velocity

/-!
# The velocities of the transports of a family of flat connections

In a smooth family of flat connections the transports along all paths are smooth in the parameter.
Their velocities are the periods of the variation of the connections, a closed one-form twisted by
the adjoint action.  Near the boundary of the base the family is supposed to be constant.

## Main definition

* `PrincipalBundle.IsVelocityFrame`: the velocities have primitives over an open set.

## Main results

* `PrincipalBundle.exists_isVelocityFrame_of_isInteriorPoint`, `isVelocityFrame_of_eq`: existence
  near an interior point and where the family is constant.
* `PrincipalBundle.contMDiff_toFun_of_isVelocityFrame`: the transports are smooth.
* `PrincipalBundle.isPeriodPairing_rightLogDeriv`: the velocities are periods.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace LieGroup.ChartCalculus

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

/-- The mixed derivatives of a map to a Lie group: the derivative of the right logarithmic
derivative is the adjoint action on that of the left one, with the directions exchanged. -/
theorem fderiv_rightLogDeriv_apply {x : P → G} {p : P}
    (hx : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(𝕜, P) I ∞ x q) (u v : P) :
    fderiv 𝕜 (rightLogDeriv I x) p u v = chartAd I (x p) (fderiv 𝕜 (logDeriv I x) p v u) := by
  have hA := fderiv_chartAd_inv I (y := fun q => (x q)⁻¹) (hx.mono fun q hq => hq.inv) u
    (logDeriv I x p v)
  simp only [inv_inv, logDeriv_inv I hx.self_of_nhds, neg_apply, ContinuousLinearMap.comp_apply,
    map_neg, ← chartAd_structureForm, ← fderiv_logDeriv_sub I hx] at hA
  have h := (((contDiffAt_chartAd I hx.self_of_nhds).differentiableAt
    (by simp)).hasFDerivAt.clm_comp ((contDiffAt_logDeriv I hx.self_of_nhds).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  have h' : fderiv 𝕜 (rightLogDeriv I x) p u v = chartAd I (x p) (fderiv 𝕜 (logDeriv I x) p u v) +
      fderiv 𝕜 (fun q => chartAd I (x q)) p u (logDeriv I x p v) :=
    DFunLike.congr_fun (DFunLike.congr_fun h u) v
  rw [h', hA, map_sub]
  abel

end LieGroup.ChartCalculus

namespace PrincipalBundle

open LieGroup.ChartCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'}
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A horizontal translate `σ · T` of a section `σ` determines the connection on `σ`. -/
theorem IsConnection.apply_mfderiv_of_horizontal_smul
    {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} (hΘ : P.IsConnection I I' hP Θ)
    {σ : M → P.E} {f : M → N} {T : N → G} {y : M} (hσ : MDifferentiableAt IM I' σ y)
    (hf : MDifferentiableAt IM 𝓘(ℝ, N) f y) (hT : ContMDiffAt 𝓘(ℝ, N) I ∞ T (f y))
    {w : TangentSpace IM y}
    (h0 : Θ (op (T (f y)) • σ y) (mfderiv IM I' (fun y => op (T (f y)) • σ y) y w) = 0) :
    @id E (Θ (σ y) (mfderiv IM I' σ y w)) =
      -rightLogDeriv I T (f y) (mfderiv IM 𝓘(ℝ, N) f y w) := by
  have hTd : MDifferentiableAt 𝓘(ℝ, N) I T (f y) := hT.mdifferentiableAt (by simp)
  have h1 := (hΘ.apply_mfderiv_eventually (hTd.comp y hf) hσ EventuallyEq.rfl w).symm.trans h0
  have h2 : @id E (mfderiv IM I (fun m => (T (f y))⁻¹ * T (f m)) y w) =
      logDeriv I T (f y) (mfderiv IM 𝓘(ℝ, N) f y w) := by
    rw [← mfderiv_eq_logDeriv I hT]
    exact mfderiv_comp_apply_of_eq (g := fun n => (T (f y))⁻¹ * T n) (f := f) y
      ((contMDiffAt_const.mul hT).mdifferentiableAt (by simp)) hf rfl w
  have h3 : chartAd I (T (f y))⁻¹ (@id E (Θ (σ y) (mfderiv IM I' σ y w))) +
      logDeriv I T (f y) (mfderiv IM 𝓘(ℝ, N) f y w) = 0 := by
    rw [← h2, ← mfderiv_conj_eq_chartAd]
    exact h1
  rw [← chartAd_apply_inv I (T (f y)) (@id E (Θ (σ y) (mfderiv IM I' σ y w))),
    eq_neg_of_add_eq_zero_left h3, map_neg]
  rfl

omit [I.Boundaryless] [LieGroup I ∞ G] [IsManifold IM ∞ M] [IsManifold I' ∞ P.E] in
/-- Connections that agree over an open set have the same transports in it. -/
theorem IsFlatTransport.toFun_eq {Θ Θ' : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    {q : M → P.E} {τ τ' : PathTransport M G} (hτ : IsFlatTransport IM I' Θ q τ)
    (hτ' : IsFlatTransport IM I' Θ' q τ') (hq : ∀ y, P.proj (q y) = y) {O : Set M} (hO : IsOpen O)
    (h : ∀ p, P.proj p ∈ O → Θ' p = Θ p)
    (hloc : ∀ x ∈ O, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ U s) {a b : M} (p : Path a b)
    (hp : ∀ t, p t ∈ O) : τ'.toFun p = τ.toFun p := by
  let ι : C(O, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let γ : Path (⟨a, by simpa using hp 0⟩ : O) ⟨b, by simpa using hp 1⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk hp
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  refine PathTransport.eq_of_forall_nhds (τ'.comap ι) (τ.comap ι) (fun x => ?_) γ
  obtain ⟨U, s, hxU, hs⟩ := hloc x x.2
  obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
  have hs' := hs.mono (V := U ∩ O) inter_subset_left (hs.1.inter hO)
  have hs'' : IsHorizontalSection IM I' Θ' (U ∩ O) s := ⟨hs'.1, hs'.2.1, hs'.2.2.1, fun y hy v => by
    rw [h _ (by rw [hs'.2.2.1 y hy]; exact hy.2)]
    exact hs'.2.2.2 y hy v⟩
  refine ⟨Subtype.val ⁻¹' U, (hs.1.preimage continuous_subtype_val).mem_nhds hxU,
    fun c d δ hδ => ?_⟩
  exact (hτ' hs'' g (fun y hy => hg y hy.1) (δ.map ι.continuous) fun t => ⟨hδ t, (δ t).2⟩).trans
    (hτ hs' g (fun y hy => hg y hy.1) (δ.map ι.continuous) fun t => ⟨hδ t, (δ t).2⟩).symm

variable (I I' IM) in
/-- Over the open set `U` the transports `τ` of a family `Θ` of connections are smooth in the
parameter, and in every direction their velocities at `v₀` are the increments of a function whose
differential is the variation of the connections, both carried by the adjoint action of `g`. -/
structure IsVelocityFrame (Θ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)
    (σ : M → P.E) (τ : V → PathTransport M G) (v₀ : V) (U : Set M) (g : M → G) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The transports are smooth in the parameter. -/
  contMDiff : ∀ ⦃a b : M⦄ (p : Path a b), (∀ t, p t ∈ U) →
    ContMDiff 𝓘(ℝ, V) I ∞ fun v => (τ v).toFun p
  /-- The primitives. -/
  exists_primitive : ∀ u : V, ∃ f : M → E, ContMDiffOn IM 𝓘(ℝ, E) ∞ f U ∧
    (∀ ⦃a b : M⦄ (p : Path a b), (∀ t, p t ∈ U) →
      rightLogDeriv I (fun v => (τ v).toFun p) v₀ u = chartAd I (g a) (f b - f a)) ∧
    ∀ y ∈ U, ∀ w, fderiv ℝ (fun v => @id E (Θ v (σ y) (mfderiv IM I' σ y w))) v₀ u =
      chartAd I (g y) (mfderiv IM 𝓘(ℝ, E) f y w)

variable {Θ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} {σ : M → P.E}
  {τ : V → PathTransport M G} {v₀ : V}

omit [LieGroup I ∞ G] [IsManifold IM ∞ M] [IsManifold I' ∞ P.E] in
/-- Where the connections do not depend on the parameter, neither do the transports. -/
theorem isVelocityFrame_of_eq (hσp : ∀ y, P.proj (σ y) = y)
    (hτ : ∀ v, IsFlatTransport IM I' (Θ v) σ (τ v)) {O : Set M} (hO : IsOpen O)
    (h : ∀ v p, P.proj p ∈ O → Θ v p = Θ v₀ p)
    (hloc : ∀ x ∈ O, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' (Θ v₀) U s) :
    IsVelocityFrame I I' IM Θ σ τ v₀ O 1 := by
  have hp : ∀ ⦃a b : M⦄ (p : Path a b), (∀ t, p t ∈ O) →
      (fun v => (τ v).toFun p) = fun _ => (τ v₀).toFun p := fun a b p hp =>
    funext fun v => (hτ v₀).toFun_eq (hτ v) hσp hO (h v) hloc p hp
  refine ⟨hO, fun a b p h => ?_, fun u => ⟨fun _ => 0, contMDiffOn_const, fun a b p h => ?_,
    fun y hy w => ?_⟩⟩
  · rw [hp p h]
    exact contMDiff_const
  · rw [hp p h, rightLogDeriv_const]
    simp
  · rw [show (fun v => @id E (Θ v (σ y) (mfderiv IM I' σ y w))) =
      fun _ => @id E (Θ v₀ (σ y) (mfderiv IM I' σ y w)) from funext fun v => by
        rw [h v _ (by rwa [hσp])], fderiv_fun_const, mfderiv_const]
    exact (map_zero (chartAd I _)).symm

omit [I.Boundaryless] [IsManifold IM ∞ M] [IsManifold I' ∞ P.E] in
/-- If a family of connections has velocity frames near all points, then all transports are smooth
in the parameter. -/
theorem contMDiff_toFun_of_isVelocityFrame
    (h : ∀ x, ∃ U g, x ∈ U ∧ IsVelocityFrame I I' IM Θ σ τ v₀ U g) {a b : M} (p : Path a b) :
    ContMDiff 𝓘(ℝ, V) I ∞ fun v => (τ v).toFun p :=
  PathTransport.mem_of_forall_nhds (H := {
    carrier := {f | ContMDiff 𝓘(ℝ, V) I ∞ f}
    one_mem' := contMDiff_const
    mul_mem' := fun hf hg => hf.mul hg }) (fun x => by
      obtain ⟨U, g, hx, hU⟩ := h x
      exact ⟨U, hU.isOpen.mem_nhds hx, hU.contMDiff⟩) p

section Interior

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ EM]
  [FiniteDimensional ℝ V]

/-- **The velocity of the transports near an interior point.**  A smooth family of flat connections
has a velocity frame near every interior point. -/
theorem exists_isVelocityFrame_of_isInteriorPoint (hΘ : ∀ v, Θ v ∈ P.flatConnections I I' hP)
    (hsm : ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
      fun z : V × TangentBundle I' P.E => @id E (Θ z.1 z.2.1 z.2.2))
    (hσ : ContMDiff IM I' ∞ σ) (hσp : ∀ y, P.proj (σ y) = y)
    (hτ : ∀ v, IsFlatTransport IM I' (Θ v) σ (τ v)) (v₀ : V) {x₀ : M}
    (hx₀ : IM.IsInteriorPoint x₀) :
    ∃ U g, x₀ ∈ U ∧ IsVelocityFrame I I' IM Θ σ τ v₀ U g := by
  obtain ⟨U, T, hxU, -, hUφ, hT, hhor⟩ := exists_isHorizontalSection_family hΘ hsm isOpen_univ
    hσ.contMDiffOn (fun y _ => hσp y) (mem_univ x₀) hx₀
  have hU : IsOpen U := (hhor v₀).1
  set φ := extChartAt IM x₀ with hφ
  have hφs : ContMDiffOn IM 𝓘(ℝ, EM) ∞ φ U := (contMDiffOn_extChartAt (I := IM) (n := ∞)).mono hUφ
  have hval : ∀ v ⦃a b : M⦄ (p : Path a b), (∀ t, p t ∈ U) →
      (τ v).toFun p = T (v, φ a) * (T (v, φ b))⁻¹ := fun v a b p hp => by
    rw [hτ v (hhor v) (fun y => T (v, φ y)) (fun _ _ => rfl) p hp, inv_inv]
  have hTv : ∀ n, ContMDiff 𝓘(ℝ, V) I ∞ fun v => T (v, n) := fun n =>
    hT.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hL : ContDiff ℝ ∞ (logDeriv I T) := contDiff_iff_contDiffAt.2 fun p =>
    contDiffAt_logDeriv I (hT p)
  have hF : ∀ u : V, ContDiff ℝ ∞ fun n => -logDeriv I T (v₀, n) (u, 0) := fun u =>
    ((hL.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const).neg
  have hl : ∀ n (u : V), logDeriv I (fun v => T (v, n)) v₀ u = logDeriv I T (v₀, n) (u, 0) :=
    fun n u => by
      have h := hasFDerivAt_prodMk_left (𝕜 := ℝ) v₀ n
      rw [logDeriv_comp I (y := T) (f := fun v => (v, n)) (hT _) h.differentiableAt, h.fderiv]
      rfl
  refine ⟨U, fun y => T (v₀, φ y), hxU, hU, fun a b p hp => ?_, fun u =>
    ⟨fun y => -logDeriv I T (v₀, φ y) (u, 0), ?_, fun a b p hp => ?_, fun y hy w => ?_⟩⟩
  · exact ((hTv _).mul (hTv _).inv).congr fun v => hval v p hp
  · exact (hF u).contMDiff.comp_contMDiffOn hφs
  · rw [show (fun v => (τ v).toFun p) = fun v => T (v, φ a) * (T (v, φ b))⁻¹ from
      funext fun v => hval v p hp, rightLogDeriv_mul I (hTv _ v₀) ((hTv _).inv v₀),
      rightLogDeriv_eq_neg I ((hTv _).inv v₀), rightLogDeriv]
    simp only [inv_inv, add_apply, ContinuousLinearMap.comp_apply, neg_apply, hl, map_neg, map_sub]
    abel
  · have hφd : MDifferentiableAt IM 𝓘(ℝ, EM) φ y :=
      (hφs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    set n : EM := mfderiv IM 𝓘(ℝ, EM) φ y w
    have hv : ∀ v, @id E (Θ v (σ y) (mfderiv IM I' σ y w)) =
        -rightLogDeriv I T (v, φ y) (0, n) := fun v => by
      have h := hasFDerivAt_prodMk_right (𝕜 := ℝ) v (φ y)
      rw [(hΘ v).1.apply_mfderiv_of_horizontal_smul (T := fun n => T (v, n))
        ((hσ y).mdifferentiableAt (by simp)) hφd ((hT.comp
          (contDiff_const.prodMk contDiff_id).contMDiff) _) ((hhor v).2.2.2 y hy w),
        rightLogDeriv_comp I (y := T) (f := fun n => (v, n)) (hT _) h.differentiableAt, h.fderiv]
      rfl
    have h1 := ((ContinuousLinearMap.apply ℝ E ((0 : V), n)).hasFDerivAt.comp v₀
      (((contDiffAt_rightLogDeriv I (hT (v₀, φ y))).differentiableAt (by simp)).hasFDerivAt.comp v₀
        (hasFDerivAt_prodMk_left v₀ (φ y)))).neg.fderiv
    have h2 := ((ContinuousLinearMap.apply ℝ E (u, (0 : EM))).hasFDerivAt.comp (φ y)
      ((hL.differentiable (by simp) (v₀, φ y)).hasFDerivAt.comp (φ y)
        (hasFDerivAt_prodMk_right v₀ (φ y)))).neg.fderiv
    have h3 : mfderiv IM 𝓘(ℝ, E) (fun y => -logDeriv I T (v₀, φ y) (u, 0)) y w =
        -fderiv ℝ (logDeriv I T) (v₀, φ y) (0, n) (u, 0) := by
      refine (mfderiv_comp_apply_of_eq (g := fun n => -logDeriv I T (v₀, n) (u, 0)) (f := φ) y
        ((hF u).contMDiff.mdifferentiableAt (by simp)) hφd rfl w).trans ?_
      rw [mfderiv_eq_fderiv]
      exact DFunLike.congr_fun h2 n
    rw [h3, map_neg, ← fderiv_rightLogDeriv_apply I (.of_forall hT)]
    simp only [hv]
    exact DFunLike.congr_fun h1 u

end Interior

end PrincipalBundle

namespace PrincipalBundle

open LieGroup.ChartCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Θ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} {σ : M → P.E}
  {τ : V → PathTransport M G} {v₀ : V}

/-- **The velocities of the transports are periods**: those in two directions pair to the product
of the two variations of the connections. -/
theorem isPeriodPairing_rightLogDeriv
    (h : ∀ x, ∃ U g, x ∈ U ∧ IsVelocityFrame I I' IM Θ σ τ v₀ U g)
    {ρ : G →* E →L[ℝ] E} (hρ : ∀ g, ρ g = chartAd I g) {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ (g : G) a b, B (chartAd I g a) (chartAd I g b) = B a b) (u : Fin 2 → V)
    {β : (x : M) → TangentSpace IM x [⋀^Fin 2]→L[ℝ] ℝ} {θ : V → ∀ x : M, TangentSpace IM x → E}
    (hθ : ∀ u y w, θ u y w = fderiv ℝ (fun v => @id E (Θ v (σ y) (mfderiv IM I' σ y w))) v₀ u)
    (hβ : ∀ y w, β y w = B (θ (u 0) y (w 0)) (θ (u 1) y (w 1)) -
      B (θ (u 0) y (w 1)) (θ (u 1) y (w 0))) :
    Manifold.IsPeriodPairing (τ v₀) ρ B β
      (fun {_ _} p => rightLogDeriv I (fun v => (τ v).toFun p) v₀ (u 0))
      fun {_ _} p => rightLogDeriv I (fun v => (τ v).toFun p) v₀ (u 1) where
  invariant g a b := by rw [hρ, hB]
  homotopic hp := by
    simp only [fun v => (τ v).map_homotopic hp, and_self]
  trans p p' := by
    have e : ∀ u, rightLogDeriv I (fun v => (τ v).toFun (p.trans p')) v₀ u =
        rightLogDeriv I (fun v => (τ v).toFun p) v₀ u +
          ρ ((τ v₀).toFun p) (rightLogDeriv I (fun v => (τ v).toFun p') v₀ u) := fun u => by
      simp only [PathTransport.map_trans]
      rw [rightLogDeriv_mul I (contMDiff_toFun_of_isVelocityFrame h p v₀)
        (contMDiff_toFun_of_isVelocityFrame h p' v₀), hρ]
      rfl
    exact ⟨e _, e _⟩
  exists_local y := by
    obtain ⟨U, g, hy, hU⟩ := h y
    obtain ⟨f, hf, hz, hd⟩ := hU.exists_primitive (u 0)
    obtain ⟨f', hf', hz', hd'⟩ := hU.exists_primitive (u 1)
    refine ⟨U, g, f, f', hU.isOpen, hy, hf, hf', fun p hp => ?_, fun x hx w => ?_⟩
    · rw [hρ]
      exact ⟨hz p hp, hz' p hp⟩
    · rw [hβ, hθ, hθ, hθ, hθ, hd x hx, hd x hx, hd' x hx, hd' x hx]
      exact congrArg₂ (· - ·) (hB _ _ _) (hB _ _ _)

end PrincipalBundle
