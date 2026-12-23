/-
The parallel transport of a flat matrix connection on a manifold with boundary.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Gauge.CheegerChernSimons.Primitive
import Canon.Lemmas.Gauge.CheegerChernSimons.Pushforward
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Gauge.WilsonLoop
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.Manifold.ModelTopology
import Mathlib.Topology.Subpath

/-!
# Transport of flat matrix connections

The transport of a connection with values in a normed algebra is the path transport, with values
in the units, of which every primitive is a potential.  It exists for a flat connection on a
compact manifold with boundary, and along a smooth path it is the holonomy.  Two flat
connections of which the transports are gauge transforms of each other are related by a gauge
transformation.

* `Gauge.IsUnitTransport A τ`: the path transport `τ` is the transport of `A`.
* `Gauge.exists_isUnitTransport`: existence.
* `Gauge.IsUnitTransport.hasHolonomyAlong`, `Gauge.IsUnitTransport.hasHolonomy`: the holonomy.
* `Gauge.IsUnitTransport.map_det_eq_one`: for `SL(n, ℂ)` the transports have determinant one.
* `Gauge.IsUnitTransport.exists_carries_of_conj`: conjugate holonomies give a gauge
  transformation.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {A A' : Connection I M G} {τ τ' : PathTransport M 𝔸ˣ}

/-- The path transport `τ` is the transport of the connection `A`: every primitive of `A` on an
open set is a potential of `τ` there. -/
def IsUnitTransport (A : Connection I M G) (τ : PathTransport M 𝔸ˣ) : Prop :=
  ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃h : M → 𝔸ˣ⦄, IsUnitPrimitiveOn A U h → τ.IsPotentialOn U h

variable [CompleteSpace 𝔸]

/-- A path transport is the transport of `A` as soon as near every point some primitive of `A` is
a potential of it. -/
theorem IsUnitTransport.of_forall_exists
    (hτ : ∀ x : M, ∃ (U : Set M) (h : M → 𝔸ˣ),
      IsOpen U ∧ x ∈ U ∧ IsUnitPrimitiveOn A U h ∧ τ.IsPotentialOn U h) :
    IsUnitTransport A τ := by
  intro V hV f hf
  choose U h hUo hxU hh hp using hτ
  have hcov : V = ⋃ x, V ∩ U x := by
    rw [← inter_iUnion, eq_comm, inter_eq_left]
    exact fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  rw [hcov]
  refine PathTransport.IsPotentialOn.iUnion (fun x => hV.inter (hUo x)) fun x a b γ hγ => ?_
  rw [hp x γ fun t => (hγ t).2]
  exact (hf.mono inter_subset_left).inv_mul_eq_of_path (hV.inter (hUo x))
    ((hh x).mono inter_subset_right) γ hγ

omit [CompleteSpace 𝔸] in
/-- Along a smooth path the transports of its initial pieces, read in a primitive, solve
`k' = k A`. -/
theorem IsUnitTransport.hasDerivWithinAt_subpath
    (hex : ∀ z : M, ∃ (U : Set M) (h : M → 𝔸ˣ), IsOpen U ∧ z ∈ U ∧ IsUnitPrimitiveOn A U h)
    (hτ : IsUnitTransport A τ) {x y : M} (γ : Path x y)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun t : ℝ => (τ.toFun (γ.subpath 0 (Set.projIcc 0 1 zero_le_one t)) : 𝔸))
      ((τ.toFun (γ.subpath 0 (Set.projIcc 0 1 zero_le_one t₀)) : 𝔸) *
        A (γ.extend t₀) ![mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) t₀ (1 : ℝ)])
      (Icc 0 1) t₀ := by
  obtain ⟨U, u, hU, hxU, hu⟩ := hex (γ.extend t₀)
  set s₀ := Set.projIcc 0 1 zero_le_one t₀ with hs₀
  have hext : ∀ t ∈ Icc (0 : ℝ) 1, γ.extend t = γ (Set.projIcc 0 1 zero_le_one t) :=
    fun t _ => rfl
  set C : 𝔸ˣ := τ.toFun (γ.subpath 0 s₀) * (u (γ s₀))⁻¹ with hC
  have hnhds : γ.extend ⁻¹' U ∈ 𝓝 t₀ :=
    γ.continuous_extend.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, dist t t₀ < ε →
      (τ.toFun (γ.subpath 0 (Set.projIcc 0 1 zero_le_one t)) : 𝔸) =
        (C : 𝔸) * (u (γ.extend t) : 𝔸) := by
    intro t ht htε
    set s := Set.projIcc 0 1 zero_le_one t with hs
    have hsub : ∀ r, γ.subpath s₀ s r ∈ U := fun r => by
      have hr : γ.subpath s₀ s r ∈ range (γ.subpath s₀ s) := mem_range_self r
      rw [γ.range_subpath] at hr
      obtain ⟨w, hw, hw'⟩ := hr
      rw [← hw', ← Path.extend_extends' γ w]
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      rw [Real.dist_eq] at htε
      have h1 : (s₀ : ℝ) = t₀ := by simp [hs₀, Set.projIcc_of_mem _ ht₀]
      have h2 : (s : ℝ) = t := by simp [hs, Set.projIcc_of_mem _ ht]
      have hw2 : (w : ℝ) ∈ uIcc (s₀ : ℝ) (s : ℝ) := by
        simp only [mem_uIcc] at hw ⊢
        exact_mod_cast hw
      rw [h1, h2] at hw2
      exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hw2) htε
    have hτt : τ.toFun (γ.subpath 0 s) = C * u (γ s) := by
      rw [← τ.map_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 s₀ s⟩, τ.map_trans,
        hτ hU hu _ hsub, hC]
      group
    rw [hτt, hext t ht, Units.val_mul]
  have hud := hasDerivWithinAt_comp_path (u := fun y => (u y : 𝔸))
    ((hu.contMDiffAt _ hxU).mdifferentiableAt (by simp))
    ((hγ t₀ ht₀).mdifferentiableWithinAt (by simp))
  rw [hu.deriv_eq _ hxU] at hud
  have hd := hud.const_mul (C : 𝔸)
  have h0 := hloc t₀ ht₀ (by simpa using hε)
  refine (hd.congr_of_eventuallyEq ?_ h0).congr_deriv ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hε)]
      with t ht htε
    exact hloc t ht htε
  · rw [h0, mul_assoc]

/-- **The holonomy along a smooth path** is the transport of the path. -/
theorem IsUnitTransport.hasHolonomyAlong
    (hex : ∀ z : M, ∃ (U : Set M) (h : M → 𝔸ˣ), IsOpen U ∧ z ∈ U ∧ IsUnitPrimitiveOn A U h)
    (hτ : IsUnitTransport A τ) {x y : M} (γ : Path x y)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) :
    A.HasHolonomyAlong γ.extend (τ.toFun γ : 𝔸) := by
  set k : ℝ → 𝔸ˣ := fun t => τ.toFun (γ.subpath 0 (Set.projIcc 0 1 zero_le_one t)) with hk
  set v := fun s => A (γ.extend s) ![mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) s (1 : ℝ)]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => (k r : 𝔸)) ((k t : 𝔸) * v t) (Icc 0 1) t :=
    fun t ht => hτ.hasDerivWithinAt_subpath hex γ hγ ht
  have hcast : ∀ {a b a' b' : M} (p : Path a b) (ha : a' = a) (hb : b' = b),
      τ.toFun (p.cast ha hb) = τ.toFun p := by
    intro a b a' b' p ha hb
    subst ha hb
    rfl
  have hk0 : k 0 = 1 := by
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := Set.projIcc_left _
    simp only [hk]
    rw [h0, Path.subpath_self, τ.map_refl]
  have hk1 : k 1 = τ.toFun γ := by
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := Set.projIcc_right _
    simp only [hk]
    rw [h1, Path.subpath_zero_one, hcast]
  refine ⟨hγ, fun t => (k t : 𝔸), by simp [hk0], hd, fun g hg0 hg t ht => ?_, by simp only [hk1]⟩
  have hk' : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => g r * ((k r)⁻¹ : 𝔸ˣ).1) 0 (Icc 0 1) s := by
    intro s hs
    have h2 := (hasFDerivAt_ringInverse (𝕜 := ℝ) (k s)).comp_hasDerivWithinAt s (hd s hs)
    have he : (Ring.inverse ∘ fun r => (k r : 𝔸)) = fun r => ((k r)⁻¹ : 𝔸ˣ).1 :=
      funext fun r => Ring.inverse_unit _
    rw [he] at h2
    refine ((hg s hs).mul h2).congr_deriv ?_
    change g s * v s * ((k s)⁻¹ : 𝔸ˣ).1 +
      g s * -(((k s)⁻¹ : 𝔸ˣ).1 * ((k s : 𝔸) * v s) * ((k s)⁻¹ : 𝔸ˣ).1) = 0
    rw [Units.inv_mul_cancel_left, mul_neg, ← mul_assoc, add_neg_cancel]
  have hconst := constant_of_derivWithin_zero
    (fun s hs => (hk' s hs).differentiableWithinAt)
    (fun s hs => (hk' s (Ico_subset_Icc_self hs)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s (Ico_subset_Icc_self hs))) t ht
  rw [hk0, hg0, inv_one, Units.val_one, one_mul] at hconst
  calc g t = g t * ((k t)⁻¹ : 𝔸ˣ).1 * (k t : 𝔸) := (Units.inv_mul_cancel_right _ _).symm
    _ = (k t : 𝔸) := by rw [hconst, one_mul]

/-- **The holonomy representation** is given by the holonomy of the transport. -/
theorem IsUnitTransport.hasHolonomy
    (hex : ∀ z : M, ∃ (U : Set M) (h : M → 𝔸ˣ), IsOpen U ∧ z ∈ U ∧ IsUnitPrimitiveOn A U h)
    (hτ : IsUnitTransport A τ) {x₀ : M} {ρ : FundamentalGroup M x₀ →* G}
    (hρ : ∀ p, (ρ p : 𝔸) = (τ.holonomyHom x₀ p : 𝔸ˣ)) : A.HasHolonomy x₀ ρ :=
  fun γ hγ => by
    rw [hρ, show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm) =
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ from rfl, map_inv,
      PathTransport.holonomyHom_mk, inv_inv]
    exact hτ.hasHolonomyAlong hex γ hγ

/-- A holonomy representation of `A` takes on smooth loops the values of the transport. -/
theorem IsUnitTransport.coe_eq_of_hasHolonomy
    (hex : ∀ z : M, ∃ (U : Set M) (h : M → 𝔸ˣ), IsOpen U ∧ z ∈ U ∧ IsUnitPrimitiveOn A U h)
    (hτ : IsUnitTransport A τ) {x₀ : M} {ρ : FundamentalGroup M x₀ →* G}
    (hρ : A.HasHolonomy x₀ ρ) (γ : Path x₀ x₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : 𝔸) =
      ((τ.toFun γ)⁻¹ : 𝔸ˣ).1 := by
  exact (Units.inv_eq_of_mul_eq_one_right
    (hρ.coe_mul hγ (hτ.hasHolonomyAlong hex γ hγ)).2).symm

/-- If the gauge transform of the transport of `A` by a function `k` is the transport of `A'`, the
function is smooth and carries `A` to `A'`. -/
theorem IsUnitTransport.contMDiff_and_deriv_of_gauge
    (hex : ∀ z : M, ∃ (U : Set M) (h : M → 𝔸ˣ), IsOpen U ∧ z ∈ U ∧ IsUnitPrimitiveOn A U h)
    (hex' : ∀ z : M, ∃ (U : Set M) (h : M → 𝔸ˣ), IsOpen U ∧ z ∈ U ∧ IsUnitPrimitiveOn A' U h)
    (hτ : IsUnitTransport A τ) {k : M → 𝔸ˣ} (hτ' : IsUnitTransport A' (τ.gauge k)) :
    ContMDiff I 𝓘(ℝ, 𝔸) ∞ (fun y => (k y : 𝔸)) ∧ ∀ (y : M) (v : TangentSpace I y),
      NormedSpace.fromTangentSpace (k y : 𝔸) (mfderiv I 𝓘(ℝ, 𝔸) (fun z => (k z : 𝔸)) y v) =
        (k y : 𝔸) * A' y ![v] - A y ![v] * (k y : 𝔸) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have key : ∀ y₀ : M, ∃ (W : Set M) (h h'' : M → 𝔸ˣ),
      IsOpen W ∧ y₀ ∈ W ∧ IsUnitPrimitiveOn A W h ∧ IsUnitPrimitiveOn A' W h'' ∧
        ∀ y ∈ W, k y = (h y)⁻¹ * h'' y := by
    intro y₀
    obtain ⟨U, h, hU, hyU, hh⟩ := hex y₀
    obtain ⟨U', h', hU', hyU', hh'⟩ := hex' y₀
    have hy0 : y₀ ∈ U ∩ U' := ⟨hyU, hyU'⟩
    refine ⟨pathComponentIn (U ∩ U') y₀, h, fun y => h y₀ * k y₀ * (h' y₀)⁻¹ * h' y,
      (hU.inter hU').pathComponentIn y₀, mem_pathComponentIn_self hy0,
      hh.mono (pathComponentIn_subset.trans inter_subset_left),
      (hh'.mono (pathComponentIn_subset.trans inter_subset_right)).const_mul _, fun y hy => ?_⟩
    have e1 := hτ hU hh hy.somePath fun t => (hy.somePath_mem t).1
    have e2 := hτ' hU' hh' hy.somePath fun t => (hy.somePath_mem t).2
    rw [PathTransport.gauge_toFun, e1] at e2
    calc k y = (h y)⁻¹ * h y₀ * k y₀ * ((k y₀)⁻¹ * ((h y₀)⁻¹ * h y) * k y) := by group
      _ = (h y)⁻¹ * h y₀ * k y₀ * ((h' y₀)⁻¹ * h' y) := by rw [e2]
      _ = _ := by group
  have hsm : ContMDiff I 𝓘(ℝ, 𝔸) ∞ fun y => (k y : 𝔸) := by
    intro y
    obtain ⟨W, h, h'', hW, hy, hh, hh'', he⟩ := key y
    refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸)).comp_contMDiffAt
      ((hh.inv_spec hy).1.prodMk_space (hh''.contMDiffAt y hy))).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hy] with z hz
    rw [he z hz]
    rfl
  refine ⟨hsm, fun y v => ?_⟩
  obtain ⟨W, h, h'', hW, hy, hh, hh'', he⟩ := key y
  have hev : ((fun z => (h z : 𝔸)) * fun z => (k z : 𝔸)) =ᶠ[𝓝 y] fun z => (h'' z : 𝔸) := by
    filter_upwards [hW.mem_nhds hy] with z hz
    change ((h z * k z : 𝔸ˣ) : 𝔸) = _
    rw [he z hz, mul_inv_cancel_left]
  have hd := ((hh.hasMFDerivAt hy).mul'
    ((hsm y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [hev.mfderiv_eq] at hd
  have h1 := (congrArg (fun L : TangentSpace I y →L[ℝ] 𝔸 => L v) hd).symm.trans
    (hh''.deriv_eq y hy v)
  change (h y : 𝔸) * NormedSpace.fromTangentSpace (k y : 𝔸)
      (mfderiv I 𝓘(ℝ, 𝔸) (fun z => (k z : 𝔸)) y v) +
    NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) (fun z => (h z : 𝔸)) y v) * (k y : 𝔸) = _
    at h1
  rw [hh.deriv_eq y hy v, ← hev.eq_of_nhds, Pi.mul_apply, ← eq_sub_iff_add_eq,
    mul_assoc (h y : 𝔸), mul_assoc (h y : 𝔸), ← mul_sub] at h1
  simpa only [Units.inv_mul_cancel_left] using congrArg (fun X => ((h y)⁻¹ : 𝔸ˣ).1 * X) h1

end General

section Boundary

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸}

/-- **The transport of a flat connection.**  A flat connection on a compact manifold with boundary
has a transport. -/
theorem exists_isUnitTransport [CompactSpace M] (A : Connection (𝓡∂ 3) M G) (hA : A.IsFlat) :
    ∃ τ : PathTransport M 𝔸ˣ, IsUnitTransport A τ := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  choose U h hUo hxU hh using exists_isUnitPrimitiveOn A hA
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨Ψ, hΨ, hΨi⟩ := VanKampen.exists_isCocycleOn_iUnion (fun i : t => hUo i)
    (fun i : t => h i) fun i j x hx => (((hh i).mono inter_subset_left).eventually_mul_inv_eq
      ((hUo i).inter (hUo j)) ((hh j).mono inter_subset_right) hx)
  have hall : ∀ x, x ∈ ⋃ i : t, U i := fun x => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  let ι : C(M, (⋃ i : t, U i : Set M)) := ⟨fun x => ⟨x, hall x⟩, continuous_id.subtype_mk _⟩
  let τ : PathTransport M 𝔸ˣ :=
    { toFun := fun γ => Ψ _ _ γ
      map_trans := fun γ γ' => hΨ.1 γ γ' (fun t => hall _) fun t => hall _
      map_homotopic := fun {x y γ γ'} hγ => hΨ.2 γ γ' (fun t => hall _) (fun t => hall _)
        (Path.Homotopic.of_forall_eq (p' := γ.map ι.continuous) (q' := γ'.map ι.continuous)
          (fun t => rfl) (fun t => rfl) (hγ.map ι)) }
  refine ⟨τ, IsUnitTransport.of_forall_exists fun x => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hall x)
  exact ⟨U i, h i, hUo i, hi, hh i, fun a b γ hγ => hΨi i γ hγ⟩

end Boundary

section SpecialLinear

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {A A' : Connection (𝓡∂ 3) M (specialLinearMker n)}
  {τ τ' : PathTransport M (Matrix (Fin n) (Fin n) ℂ)ˣ}

/-- The determinant of a primitive of a connection for `SL(n, ℂ)` is locally constant. -/
theorem IsUnitPrimitiveOn.eventually_det_eq {U : Set M}
    {h : M → (Matrix (Fin n) (Fin n) ℂ)ˣ} (hU : IsOpen U) (hh : IsUnitPrimitiveOn A U h) {x : M}
    (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, (h y : Matrix (Fin n) (Fin n) ℂ).det = (h x : Matrix (Fin n) (Fin n) ℂ).det := by
  have hdet : Differentiable ℝ fun X : Matrix (Fin n) (Fin n) ℂ => X.det := by
    simp only [Matrix.det_apply']
    have he : ∀ i j, ContDiff ℝ 1 fun X : Matrix (Fin n) (Fin n) ℂ => X i j := fun i j =>
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff
    exact (ContDiff.sum fun σ _ =>
      contDiff_const.mul (contDiff_prod fun i _ => he (σ i) i)).differentiable (by simp)
  refine Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 3) hU
    (s := fun y => (h y : Matrix (Fin n) (Fin n) ℂ).det) (fun y hy => ?_) (fun y hy => ?_) hx
  · exact ((hdet _).hasFDerivAt.hasMFDerivAt.comp y (hh.hasMFDerivAt hy)).mdifferentiableAt
  · refine ContinuousLinearMap.ext fun v => ?_
    have hd := ((hdet _).hasFDerivAt.hasMFDerivAt.comp y (hh.hasMFDerivAt hy)).mfderiv
    refine (congrArg (fun L : TangentSpace (𝓡∂ 3) y →L[ℝ] ℂ => L v) hd).trans ?_
    change fderiv ℝ (fun X : Matrix (Fin n) (Fin n) ℂ => X.det) (h y : Matrix (Fin n) (Fin n) ℂ)
      (NormedSpace.fromTangentSpace (h y : Matrix (Fin n) (Fin n) ℂ)
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
          (fun z => (h z : Matrix (Fin n) (Fin n) ℂ)) y v)) = 0
    rw [hh.deriv_eq y hy v]
    let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
    set a := A y ![v]
    have hc : HasDerivAt (fun t : ℝ => (h y : Matrix (Fin n) (Fin n) ℂ) *
        NormedSpace.exp (t • a)) ((h y : Matrix (Fin n) (Fin n) ℂ) * a) 0 := by
      simpa using ((hasDerivAt_exp_smul_const a (0 : ℝ)).const_mul
        (h y : Matrix (Fin n) (Fin n) ℂ))
    have h1 := (hdet (h y : Matrix (Fin n) (Fin n) ℂ)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc
      (by simp [NormedSpace.exp_zero])
    have h2 : ((fun X : Matrix (Fin n) (Fin n) ℂ => X.det) ∘ fun t : ℝ =>
        (h y : Matrix (Fin n) (Fin n) ℂ) * NormedSpace.exp (t • a)) =
        fun _ => (h y : Matrix (Fin n) (Fin n) ℂ).det := funext fun t => by
      have ht : (NormedSpace.exp (t • a)).det = 1 := A.mem_lieAlgebra' y _ t
      simp [Matrix.det_mul, ht]
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)

/-- The transports of a connection for `SL(n, ℂ)` have determinant one. -/
theorem IsUnitTransport.map_det_eq_one (hA : A.IsFlat) (hτ : IsUnitTransport A τ) {a b : M}
    (γ : Path a b) : (τ.toFun γ : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
  let f : (Matrix (Fin n) (Fin n) ℂ)ˣ →* ℂˣ := Units.map Matrix.detMonoidHom
  let τd : PathTransport M ℂˣ :=
    { toFun := fun γ => f (τ.toFun γ)
      map_trans := fun γ γ' => by rw [τ.map_trans, map_mul]
      map_homotopic := fun hγ => by rw [τ.map_homotopic hγ] }
  have hloc : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ τd.IsPotentialOn V fun _ => 1 := by
    intro x
    obtain ⟨U, h, hU, hxU, hh⟩ := exists_isUnitPrimitiveOn A hA x
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1
      (inter_mem (hU.mem_nhds hxU) (hh.eventually_det_eq hU hxU))
    refine ⟨V, hVo, hxV, fun a b δ hδ => ?_⟩
    have hf : ∀ t, f (h (δ t)) = f (h x) := fun t => Units.ext (hV (hδ t)).2
    show f (τ.toFun δ) = _
    rw [hτ hU hh δ fun t => (hV (hδ t)).1, map_mul, map_inv]
    have h0 := hf 0
    have h1 := hf 1
    rw [δ.source] at h0
    rw [δ.target] at h1
    rw [h0, h1, inv_mul_cancel, inv_one, one_mul]
  choose V hV hxV hp using hloc
  have h := PathTransport.IsPotentialOn.iUnion hV hp γ fun t => mem_iUnion.2 ⟨_, hxV (γ t)⟩
  rw [inv_one, one_mul] at h
  exact congrArg Units.val h

/-- Conjugate holonomies give a gauge transformation. -/
theorem IsUnitTransport.exists_carries_of_conj [PathConnectedSpace M] (hA : A.IsFlat)
    (hA' : A'.IsFlat) (hτ : IsUnitTransport A τ) (hτ' : IsUnitTransport A' τ') (x₀ : M)
    (c : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hdet : (c : Matrix (Fin n) (Fin n) ℂ).det = 1)
    (hc : ∀ γ, τ'.holonomyHom x₀ γ = c⁻¹ * τ.holonomyHom x₀ γ * c) :
    ∃ g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n), g.Carries A A' := by
  obtain ⟨k, hk, hkτ⟩ := PathTransport.exists_eq_gauge_of_forall_loop
    (τ.gauge fun _ => c) τ' x₀ fun p => by
      have h1 := hc (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      rw [← PathTransport.holonomyHom_gauge τ (fun _ => c) x₀,
        PathTransport.holonomyHom_mk, PathTransport.holonomyHom_mk] at h1
      exact inv_injective h1
  rw [PathTransport.gauge_gauge] at hkτ
  obtain ⟨hsm, hdk⟩ := hτ.contMDiff_and_deriv_of_gauge (exists_isUnitPrimitiveOn A hA)
    (exists_isUnitPrimitiveOn A' hA') (k := fun x => c * k x) (hkτ ▸ hτ')
  set g := fun x => c * k x with hg
  have hg1 : ∀ x, (g x : Matrix (Fin n) (Fin n) ℂ).det = 1 := fun x => by
    let p := PathConnectedSpace.somePath x₀ x
    have e : τ'.toFun p = (g x₀)⁻¹ * τ.toFun p * g x := by rw [hkτ, PathTransport.gauge_toFun]
    have e' : g x = (τ.toFun p)⁻¹ * (g x₀ * τ'.toFun p) := by rw [e]; group
    have hinv : (((τ.toFun p)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ).det = 1 := by
      have h2 := congrArg Matrix.det (τ.toFun p).inv_mul
      rwa [Matrix.det_mul, hτ.map_det_eq_one hA, mul_one, Matrix.det_one] at h2
    rw [e', Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hinv,
      hτ'.map_det_eq_one hA', one_mul, mul_one, hg]
    simp [hk, hdet]
  have hinv : ∀ x, Ring.inverse (g x : Matrix (Fin n) (Fin n) ℂ) ∈ specialLinearMker n := fun x =>
    by
    have h2 := congrArg Matrix.det (g x).inv_mul
    rw [Matrix.det_mul, hg1, mul_one, Matrix.det_one] at h2
    rw [Ring.inverse_unit]
    exact h2
  let G : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n) :=
    { toFun := fun x => (g x : Matrix (Fin n) (Fin n) ℂ)
      smooth' := hsm
      mem' := hg1
      isUnit' := fun x => (g x).isUnit
      inverse_mem' := hinv }
  exact ⟨G, (GaugeTransformation.carries_iff G A A' G.isUnit').mpr hdk⟩

end SpecialLinear

end Gauge

end
