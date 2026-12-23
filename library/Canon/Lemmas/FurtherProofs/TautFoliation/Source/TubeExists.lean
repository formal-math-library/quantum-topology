/-
A tube about every closed curve in a leaf of a Lipschitz foliation.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Tube
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.TubeMap
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Tubes exist

A leaf loop, a field along it in a third direction, and the field across the leaves make a map of
space that is a tube about the loop.  Where the form is a differential, the discs of the tube are
moved along the field across the leaves until they are level.

## Main results

* `FurtherProofs.TautFoliation.IsLeafLoop.exists_isTube`
-/

open Filter Manifold Module Set
open scoped ContDiff NNReal Topology
open GaugeAnalysis.ContactExistence (Space3 IsPositiveAt exists_positive_basis frame)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : Topology.Pseudogroup.CodimensionFoliation 3 1 M}
  {S : Set (OpenPartialHomeomorph M (Plane × Line))} {Z : (x : M) → TangentSpace (𝓡 3) x}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ : ℝ → M}

/-- A map of space that is a tube near every point of its axis is one near the axis. -/
theorem IsLeafLoop.exists_tube_size [T2Space M] (hγ : IsLeafLoop S γ) {X : Space3 → M}
    (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X) (hper : ∀ t y s, X !₂[t + 1, y, s] = X !₂[t, y, s])
    (haxis : ∀ t, X !₂[t, 0, 0] = γ t)
    (hor : ∀ t, (Manifold.Orientation.euclidean 3).PreservesAt o X !₂[t, 0, 0]) :
    ∃ ε > 0, (∀ t, ∀ y ∈ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε,
        (Manifold.Orientation.euclidean 3).PreservesAt o X !₂[t, y, s]) ∧
      ∀ t t', ∀ y ∈ Ioo (-ε) ε, ∀ y' ∈ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε, ∀ s' ∈ Ioo (-ε) ε,
        X !₂[t, y, s] = X !₂[t', y', s'] → (∃ n : ℤ, t' = t + n) ∧ y' = y ∧ s' = s := by
  have hn (n : ℤ) (z : Space3) : X (z + !₂[(n : ℝ), 0, 0]) = X z := by
    have h1 : Function.Periodic (fun t => X !₂[t, z 1, z 2]) 1 := fun t => hper t _ _
    have h2 := h1.zsmul n (z 0)
    rw [zsmul_one] at h2
    convert h2 using 2 <;> ext i <;> fin_cases i <;> simp
  -- the two statements near the points of the axis
  have h1 (t : ℝ) : ∀ᶠ z in 𝓝 (!₂[t, 0, 0] : Space3),
      (Manifold.Orientation.euclidean 3).PreservesAt o X z :=
    (hor t).eventually ((hX _).of_le (by simp))
  have h2 (p : ℝ × ℝ) : ∀ᶠ z : Space3 × Space3 in 𝓝 (!₂[p.1, 0, 0], !₂[p.2, 0, 0]),
      X z.1 = X z.2 → (∃ n : ℤ, z.2 0 = z.1 0 + n) ∧ z.2 1 = z.1 1 ∧ z.2 2 = z.1 2 := by
    by_cases hp : γ p.1 = γ p.2
    · obtain ⟨n, hn'⟩ := hγ.exists_eq_add_of_eq hp
      obtain ⟨Φ, hΦ, he⟩ := (hor p.1).isLocalDiffeomorphAt
        (BoundarylessManifold.isInteriorPoint' _) (Eventually.of_forall hX)
      have h3 : Tendsto (fun z : Space3 × Space3 => (z.1, z.2 - !₂[(n : ℝ), 0, 0]))
          (𝓝 (!₂[p.1, 0, 0], !₂[p.2, 0, 0])) (𝓝 (!₂[p.1, 0, 0], !₂[p.1, 0, 0])) := by
        refine Continuous.tendsto' (by fun_prop) _ _ (Prod.ext rfl ?_)
        ext i
        fin_cases i <;> simp [hn']
      filter_upwards [h3 (prod_mem_nhds (Φ.open_source.mem_nhds hΦ) (Φ.open_source.mem_nhds hΦ))]
        with z hz hXz
      have h4 : X (z.2 - !₂[(n : ℝ), 0, 0]) = X z.2 := by
        rw [← hn n (z.2 - !₂[(n : ℝ), 0, 0]), sub_add_cancel]
      have h5 : z.1 = z.2 - !₂[(n : ℝ), 0, 0] :=
        Φ.injOn hz.1 hz.2 ((he hz.1).symm.trans ((hXz.trans h4.symm).trans (he hz.2)))
      refine ⟨⟨n, ?_⟩, ?_, ?_⟩ <;> simp [h5]
    · have h3 : Tendsto (fun z : Space3 × Space3 => (X z.1, X z.2))
          (𝓝 (!₂[p.1, 0, 0], !₂[p.2, 0, 0])) (𝓝 (γ p.1, γ p.2)) := by
        rw [← haxis, ← haxis]
        exact ((hX.continuous.comp continuous_fst).prodMk
          (hX.continuous.comp continuous_snd)).tendsto _
      filter_upwards [h3 (isClosed_diagonal.isOpen_compl.mem_nhds hp)] with z hz hXz
      exact absurd hXz hz
  -- compactness
  have hc : Continuous fun p : ((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ =>
      ((!₂[p.2.1, p.1.1.1, p.1.1.2], !₂[p.2.2, p.1.2.1, p.1.2.2]) : Space3 × Space3) := by
    fun_prop
  have h3 : ∀ᶠ a : (ℝ × ℝ) × ℝ × ℝ in 𝓝 0, ∀ p ∈ Icc ((0 : ℝ), (0 : ℝ)) (1, 1),
      (X !₂[p.1, a.1.1, a.1.2] = X !₂[p.2, a.2.1, a.2.2] →
        (∃ n : ℤ, p.2 = p.1 + n) ∧ a.2.1 = a.1.1 ∧ a.2.2 = a.1.2) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o X !₂[p.1, a.1.1, a.1.2] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun p _ => ?_
    exact (hc.tendsto' (0, p) (!₂[p.1, 0, 0], !₂[p.2, 0, 0]) rfl).eventually
      ((h2 p).and ((h1 p.1).prod_inl_nhds _))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h3
  have hf (r : ℝ) : Int.fract r ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
  have hb {y s y' s' : ℝ} (hy : y ∈ Ioo (-ε) ε) (hs : s ∈ Ioo (-ε) ε) (hy' : y' ∈ Ioo (-ε) ε)
      (hs' : s' ∈ Ioo (-ε) ε) : ((y, s), y', s') ∈ Metric.ball (0 : (ℝ × ℝ) × ℝ × ℝ) ε := by
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt]
    exact ⟨⟨hy, hs⟩, hy', hs'⟩
  have hfr (t y s : ℝ) : (!₂[t, y, s] : Space3) + !₂[((-⌊t⌋ : ℤ) : ℝ), 0, 0] =
      !₂[Int.fract t, y, s] := by
    ext i
    fin_cases i <;> simp [Int.fract, sub_eq_add_neg]
  refine ⟨ε, hε, fun t y hy s hs => ?_, fun t t' y hy y' hy' s hs s' hs' h => ?_⟩
  · refine preservesAt_of_add hX (hn (-⌊t⌋)) ?_
    rw [hfr]
    exact (h3 _ (hb hy hs hy hs) (Int.fract t, Int.fract t)
      ⟨⟨(hf t).1, (hf t).1⟩, (hf t).2, (hf t).2⟩).2
  · obtain ⟨⟨n, h4⟩, h5⟩ := (h3 _ (hb hy hs hy' hs') (Int.fract t, Int.fract t')
      ⟨⟨(hf t).1, (hf t').1⟩, (hf t).2, (hf t').2⟩).1 (by
        rw [← hfr, ← hfr, hn, hn, h])
    refine ⟨⟨⌊t'⌋ + n - ⌊t⌋, ?_⟩, h5⟩
    simp only [Int.fract] at h4
    push_cast
    linarith

/-- A vector in the kernel of a one-form and a multiple of a vector outside have sum zero only when
both are zero. -/
theorem eq_zero_of_add_smul_eq_zero {W : Space3 [⋀^Fin 1]→L[ℝ] ℝ} {u w : Space3} {r : ℝ}
    (h0 : W (fun _ => u) = 0) (h1 : W (fun _ => w) = 1) (h : u + r • w = 0) : u = 0 ∧ r = 0 := by
  obtain ⟨l, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)).surjective W
  have h2 : l (u + r • w) = r := by
    rw [map_add, map_smul, show l u = 0 from h0, show l w = 1 from h1, zero_add, smul_eq_mul,
      mul_one]
  rw [h, map_zero] at h2
  rw [← h2, zero_smul, add_zero] at h
  exact ⟨h, h2.symm⟩

/-- A vector in the kernel of a one-form is independent of the vectors outside. -/
theorem linearIndependent_of_apply {W : Space3 [⋀^Fin 1]→L[ℝ] ℝ} {u w : Space3} (hu : u ≠ 0)
    (h0 : W (fun _ => u) = 0) (h1 : W (fun _ => w) = 1) : LinearIndependent ℝ ![u, w] := by
  obtain ⟨l, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)).surjective W
  refine (LinearIndependent.pair_iff' hu).2 fun a ha => one_ne_zero (α := ℝ) ?_
  rw [← h1, ← ha]
  exact (l.map_smul a u).trans (by rw [show l u = 0 from h0, smul_zero])

/-- A smooth field that completes the velocity of a leaf loop and the field across the leaves to a
positive frame. -/
theorem IsLeafLoop.exists_field [T2Space M] [CompactSpace M] (h : IsLipschitzFoliation S Z α)
    (hγ : IsLeafLoop S γ) {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hΩ : ∀ x, IsPositiveAt o Ω x) : ∃ V : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ t, 0 < Ω (γ t) ![curveVelocity γ t, V (γ t), Z (γ t)] := by
  have hc (x : M) : Convex ℝ {v : TangentSpace (𝓡 3) x |
      ∀ t, γ t = x → 0 < Ω x ![curveVelocity γ t, v, Z x]} := by
    intro v hv w hw a b ha hb hab t ht
    have h1 := hv t ht
    have h2 := hw t ht
    refine lt_of_lt_of_eq ?_ (threeForm_smul_add_smul (Ω x) _ _ _ _ a b).symm
    rcases ha.eq_or_lt with rfl | ha
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact h2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h2.le)
  have hl (x₀ : M) : ∃ U ∈ 𝓝 x₀, ∃ V : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) U ∧
        ∀ x ∈ U, V x ∈ {v : TangentSpace (𝓡 3) x |
          ∀ t, γ t = x → 0 < Ω x ![curveVelocity γ t, v, Z x]} := by
    by_cases hx : x₀ ∈ range γ
    · obtain ⟨t₀, rfl⟩ := hx
      obtain ⟨v, hv⟩ := exists_pos_apply (Ω := Ω (γ t₀)) (u := curveVelocity γ t₀) (w := Z (γ t₀))
        (fun h0 => by
          obtain ⟨b, hb⟩ := exists_positive_basis o (γ t₀)
          exact (hΩ _ b hb).ne' (congrArg (fun W => W (frame b)) h0)) 
        (linearIndependent_of_apply (hγ.velocity_ne_zero h t₀) (hγ.apply_velocity h t₀)
          (h.apply_eq_one (γ t₀)))
      obtain ⟨V, hVs, hV⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 3) (γ t₀) v
      obtain ⟨Ξ, hΞ, hΞ0, hΞV⟩ := exists_flow hVs
      obtain ⟨Ψ, hΨ, hΨ0, hΨZ⟩ := exists_flow h.contMDiff
      have h1 := preservesAt_tubeMap_iff hΨ hΞ (f := fun _ => 0) contMDiff_const (hγ.contMDiff h)
        hΨZ hΨ0 hΞV hΞ0 (fun _ => rfl) hΩ
      have hX := contMDiff_tubeMap hΨ hΞ (f := fun _ => 0) contMDiff_const (hγ.contMDiff h)
      have h2 : ∀ᶠ t in 𝓝 t₀, (Manifold.Orientation.euclidean 3).PreservesAt o
          (tubeMap Ψ Ξ (fun _ => 0) γ) !₂[t, 0, 0] := by
        have h3 : Continuous fun t : ℝ => (!₂[t, 0, 0] : Space3) := by fun_prop
        exact h3.continuousAt.eventually
          (((h1 t₀).2 (hV.symm ▸ hv)).eventually ((hX _).of_le (by simp)))
      obtain ⟨U, hU, hUV⟩ := (hγ.eventually_forall (hγ.contMDiff h).continuous h2 fun t n hn => by
        refine preservesAt_of_add hX (tubeMap_add hγ.periodic n) ?_
        convert hn using 1
        ext i
        fin_cases i <;> simp).exists_mem
      exact ⟨U, hU, V, hVs.contMDiffOn, fun x hx t ht => by
        subst ht
        exact (h1 t).1 (hUV _ hx t rfl)⟩
    · refine ⟨(range γ)ᶜ, IsOpen.mem_nhds ?_ hx, Z, h.contMDiff.contMDiffOn, fun x hx t ht =>
        (hx ⟨t, ht⟩).elim⟩
      rw [← hγ.periodic.image_Icc one_pos 0]
      exact (isCompact_Icc.image (hγ.contMDiff h).continuous).isClosed.isOpen_compl
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (fun x : M => TangentSpace (𝓡 3) x) _ hc hl
  exact ⟨V, V.contMDiff, fun t => hV _ t rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A function whose differential is the form rises with unit speed along the flow across the
leaves. -/
theorem eventually_apply_flow {Ψ : ℝ → M → M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ψ p.1 p.2)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hΨZ : ∀ x, IsMIntegralCurve (fun t => Ψ t x) Z)
    (hZ : ∀ x, α x (fun _ => Z x) = 1) {f : M → ℝ} {x₀ : M}
    (hf : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x ∧
      ∀ v : TangentSpace (𝓡 3) x, α x (fun _ => v) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) :
    ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), f (Ψ p.1 p.2) = f p.2 + p.1 := by
  have h1 := (hΨ.continuous.tendsto' (0, x₀) x₀ (hΨ0 x₀)).eventually hf
  obtain ⟨u, hu, v, hv, h2⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.1 hu
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ) hv] with p hp
  have h3 (r : ℝ) (hr : r ∈ Metric.ball (0 : ℝ) δ) :
      HasDerivAt (fun r => f (Ψ r p.2) - r) 0 r := by
    obtain ⟨h4, h5⟩ := h2 (mk_mem_prod (hu hr) hp.2)
    have h6 (L : ℝ →L[ℝ] ℝ) (hL : HasFDerivAt (fun r => f (Ψ r p.2)) L r) (h : L 1 = 1) :
        HasDerivAt (fun r => f (Ψ r p.2) - r) 0 r :=
      (hL.hasDerivAt.sub (hasDerivAt_id r)).congr_deriv (by rw [h, sub_self])
    refine h6 _ (h4.hasMFDerivAt.comp r (hΨZ p.2 r)).hasFDerivAt
      (Eq.trans ?_ ((h5 _).symm.trans (hZ (Ψ r p.2))))
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ r p.2)) (one_smul ℝ _)
  have h4 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) δ).isPreconnected
    (fun r hr => (h3 r hr).differentiableAt.differentiableWithinAt) (fun r hr => (h3 r hr).deriv)
    hp.1 (Metric.mem_ball_self hδ)
  simp only [hΨ0, sub_zero] at h4
  linarith

/-- A function whose differential is the form is smooth near the point: near it the leaves and the
orbits of the field across them are smooth coordinates. -/
theorem eventually_contMDiffAt_of_mfderiv (hS : IsFlowAtlas F S) (h : IsLipschitzFoliation S Z α)
    {Ψ : ℝ → M → M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ψ p.1 p.2)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hΨZ : ∀ x, IsMIntegralCurve (fun t => Ψ t x) Z) {f : M → ℝ} {x₀ : M}
    (hf : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x ∧
      ∀ v : TangentSpace (𝓡 3) x, α x (fun _ => v) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) :
    ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x := by
  obtain ⟨φ, hφ, hx₀⟩ := hS.exists_mem_source x₀
  set q := (φ x₀).2 with hq
  set u₀ := (φ x₀).1 with hu₀
  set σ : Plane → M := fun u => φ.symm (u, q) with hσd
  have hσ₀ : σ u₀ = x₀ := φ.left_inv hx₀
  -- the plaque of the point is smooth
  have hσ : ∀ᶠ u in 𝓝 u₀, (u, q) ∈ φ.target := by
    have h1 : Continuous fun u : Plane => (u, q) := by fun_prop
    exact h1.continuousAt.eventually (φ.open_target.mem_nhds (φ.map_source hx₀))
  have hσt : Tendsto σ (𝓝 u₀) (𝓝 x₀) := by
    have h1 := (h.contMDiffAt_plaque φ hφ _ (φ.map_source hx₀)).continuousAt
    rwa [ContinuousAt, φ.left_inv hx₀] at h1
  -- the function is constant on it
  have h1 : ∀ᶠ u in 𝓝 u₀, f (σ u) = f x₀ := by
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.and (hσt.eventually hf))
    filter_upwards [Metric.ball_mem_nhds u₀ hδ] with u hu
    have h4 (u : Plane) (hu : u ∈ Metric.ball u₀ δ) :
        HasFDerivAt (fun u => f (σ u)) (0 : Plane →L[ℝ] ℝ) u := by
      obtain ⟨h5, h6, h7⟩ := h3 u hu
      have h8 := (h6.hasMFDerivAt.comp u ((h.contMDiffAt_plaque φ hφ _ h5).mdifferentiableAt
        (by simp)).hasMFDerivAt).hasFDerivAt
      have h9 (L : Plane →L[ℝ] ℝ) (hL : HasFDerivAt (fun u => f (σ u)) L u) (h : ∀ v, L v = 0) :
          HasFDerivAt (fun u => f (σ u)) (0 : Plane →L[ℝ] ℝ) u :=
        (ContinuousLinearMap.ext h : L = 0) ▸ hL
      exact h9 _ h8 fun v => (h7 _).symm.trans (h.apply_plaque φ hφ _ h5 v)
    rw [← hσ₀]
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball u₀ δ).isPreconnected
      (fun u hu => (h4 u hu).differentiableAt.differentiableWithinAt) (fun u hu => (h4 u hu).fderiv)
      hu (Metric.mem_ball_self hδ)
  -- coordinates along the plaque and across it
  let Φ : Plane × ℝ → M := fun p => Ψ p.2 (σ p.1)
  have hΦ : ∀ᶠ p in 𝓝 (u₀, (0 : ℝ)), ContMDiffAt (𝓘(ℝ, Plane).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ p := by
    filter_upwards [hσ.prod_inl_nhds (0 : ℝ)] with p hp
    exact (hΨ (p.2, σ p.1)).comp p (contMDiffAt_snd.prodMk
      ((h.contMDiffAt_plaque φ hφ _ hp).comp p contMDiffAt_fst))
  have h2 : ∀ᶠ p in 𝓝 (u₀, (0 : ℝ)), f (Φ p) = f x₀ + p.2 := by
    have h3 : Tendsto (fun p : Plane × ℝ => (p.2, σ p.1)) (𝓝 (u₀, 0)) (𝓝 (0, x₀)) :=
      (continuousAt_snd (p := (u₀, (0 : ℝ)))).tendsto.prodMk_nhds
        (hσt.comp (continuousAt_fst (p := (u₀, (0 : ℝ)))).tendsto)
    filter_upwards [h3.eventually (eventually_apply_flow hΨ hΨ0 hΨZ h.apply_eq_one hf),
      h1.prod_inl_nhds (0 : ℝ)] with p hp hp'
    rw [← hp']
    exact hp
  have h3 : Function.Bijective (mfderiv (𝓘(ℝ, Plane).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (u₀, 0)) := by
    obtain ⟨A, hA⟩ : ∃ A : Plane →L[ℝ] Space3, A = mfderiv 𝓘(ℝ, Plane) (𝓡 3) σ u₀ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Space3, w = Z x₀ := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : Plane × ℝ →L[ℝ] Space3,
      D = mfderiv (𝓘(ℝ, Plane).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (u₀, 0) := ⟨_, rfl⟩
    have h4 (v : Plane × ℝ) : D v = A v.1 + v.2 • w := by
      have h5 : (fun u => Φ (u, 0)) = σ := funext fun u => hΨ0 _
      have h6 : mfderiv 𝓘(ℝ, Plane) (𝓡 3) (fun u => Φ (u, 0)) u₀ v.1 = A v.1 := by
        rw [h5, hA]
        rfl
      have h7 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => Φ (u₀, r)) 0 v.2 = v.2 • w :=
        (DFunLike.congr_fun (hΨZ (σ u₀) 0).mfderiv v.2).trans (congrArg (v.2 • ·)
          ((congrArg (fun x => (Z x : Space3)) ((hΨ0 _).trans hσ₀)).trans hw.symm))
      rw [hD]
      exact (mfderiv_prod_eq_add_apply (v := v)
        (hΦ.self_of_nhds.mdifferentiableAt (by simp))).trans
          (congrArg₂ (fun x y : Space3 => x + y) h6 h7)
    have h5 (a : Plane) : α x₀ (fun _ => A a) = 0 := by
      have h6 : ∀ x y : M, x = y → ∀ v : Space3, α x (fun _ => v) = 0 → α y (fun _ => v) = 0 := by
        rintro x _ rfl v hv
        exact hv
      rw [hA]
      exact h6 _ _ hσ₀ _ (h.apply_plaque φ hφ _ (φ.map_source hx₀) a)
    have h6 : Function.Injective A := by
      have h7 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Plane) (fun x => (φ x).1) (σ u₀) :=
        ((h.contMDiffOn_fst φ hφ).contMDiffAt
          (φ.open_source.mem_nhds (hσ₀ ▸ hx₀))).mdifferentiableAt (by simp)
      have h8 : (fun x => (φ x).1) ∘ σ =ᶠ[𝓝 u₀] id := by
        filter_upwards [hσ] with u hu
        exact congrArg Prod.fst (φ.right_inv hu)
      have h9 := h8.mfderiv_eq (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Plane))
      rw [mfderiv_comp u₀ h7 ((h.contMDiffAt_plaque φ hφ _ (φ.map_source hx₀)).mdifferentiableAt
        (by simp)), mfderiv_id] at h9
      refine Function.LeftInverse.injective
        (g := fun v : Space3 => mfderiv (𝓡 3) 𝓘(ℝ, Plane) (fun x => (φ x).1) (σ u₀) v) fun a => ?_
      rw [hA]
      exact DFunLike.congr_fun h9 a
    have h7 : Function.Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      rw [h4] at hv
      have h8 := eq_zero_of_add_smul_eq_zero (W := α x₀) (h5 v.1) (hw ▸ h.apply_eq_one x₀) hv
      exact Prod.ext (h6 (h8.1.trans (map_zero A).symm)) h8.2
    have h8 : Function.Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 h7
    rw [hD] at h7 h8
    exact ⟨h7, h8⟩
  have h4 := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' _) hΦ h3
  have h5 : Φ (u₀, 0) = x₀ := (hΨ0 _).trans hσ₀
  have h6 : Tendsto h4.localInverse (𝓝 x₀) (𝓝 (u₀, 0)) := by
    have h7 := h4.localInverse_contMDiffAt.continuousAt
    rwa [ContinuousAt, h4.localInverse_left_inv h4.localInverse_mem_target, h5] at h7
  have h7 : f =ᶠ[𝓝 x₀] fun x => f x₀ + (h4.localInverse x).2 := by
    filter_upwards [h6.eventually h2, h5 ▸ h4.localInverse_eventuallyEq_right] with x hx hx'
    rw [← hx]
    exact congrArg f hx'.symm
  filter_upwards [h7.eventuallyEq_nhds,
    h4.localInverse.open_source.mem_nhds (h5 ▸ h4.localInverse_mem_source)] with x hx hx'
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hx
  exact contMDiffAt_const.add (contMDiffAt_snd.comp x
    (h4.localInverse_contMDiffOn.contMDiffAt (h4.localInverse.open_source.mem_nhds hx')))

/-- There is a tube about every leaf loop at one of whose points the form is a differential. -/
theorem IsLeafLoop.exists_isTube [T2Space M] [CompactSpace M] (hS : IsFlowAtlas F S)
    (h : IsLipschitzFoliation S Z α) (hγ : IsLeafLoop S γ)
    (hf : ∃ f : M → ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (γ 0) ∧
      ∀ᶠ x in 𝓝 (γ 0), ∀ v : TangentSpace (𝓡 3) x,
        α x (fun _ => v) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ ε > 0, ∃ X, IsTube o Z α γ ε X := by
  obtain ⟨f, hf, hα⟩ := hf
  obtain ⟨Ω, hΩ⟩ := exists_isPositiveAt o
  obtain ⟨V, hVs, hV⟩ := hγ.exists_field h hΩ
  obtain ⟨Ξ, hΞ, hΞ0, hΞV⟩ := exists_flow hVs
  obtain ⟨Ψ, hΨ, hΨ0, hΨZ⟩ := exists_flow h.contMDiff
  have hfα : ∀ᶠ x in 𝓝 (γ 0), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x ∧
      ∀ v : TangentSpace (𝓡 3) x, α x (fun _ => v) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v :=
    (((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))).mono
      fun y hy => hy.mdifferentiableAt one_ne_zero).and hα
  have hfs := eventually_contMDiffAt_of_mfderiv hS h hΨ hΨ0 hΨZ hfα
  -- the correction that makes the discs near the first one level
  obtain ⟨g, hg, hgf, hg0⟩ : ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ᶠ x in 𝓝 (γ 0), g x = f (γ 0) - f x) ∧ ∀ t, g (γ t) = 0 := by
    have h1 : ∀ᶠ x in 𝓝 (γ 0), ∀ t, γ t = x → f (γ t) = f (γ 0) := by
      refine hγ.eventually_forall (hγ.contMDiff h).continuous ?_ fun t n hn => ?_
      · obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1
          ((hγ.contMDiff h).continuous.continuousAt.eventually hfα)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
        have h2 (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) δ) :
            HasDerivAt (fun t => f (γ t)) 0 t := by
          obtain ⟨h3, h4⟩ := h1 t ht
          have h5 (L : ℝ →L[ℝ] ℝ) (hL : HasFDerivAt (fun t => f (γ t)) L t) (h : L 1 = 0) :
              HasDerivAt (fun t => f (γ t)) 0 t := h ▸ hL.hasDerivAt
          exact h5 _ (h3.hasMFDerivAt.comp t
            ((hγ.contMDiff h t).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
            ((h4 _).symm.trans (hγ.apply_velocity h t))
        exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) δ).isPreconnected
          (fun r hr => (h2 r hr).differentiableAt.differentiableWithinAt)
          (fun r hr => (h2 r hr).deriv) ht (Metric.mem_ball_self hδ)
      · have h2 := hγ.periodic.zsmul n t
        rw [zsmul_one] at h2
        rwa [h2] at hn
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (γ 0)).mem_iff.1
      (hfs.and h1)
    refine ⟨fun x => b x * (f (γ 0) - f x), fun x => ?_, ?_, fun t => ?_⟩
    · by_cases hx : x ∈ tsupport b
      · exact b.contMDiff.contMDiffAt.mul (contMDiffAt_const.sub (hb hx).1)
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        rw [hy, Pi.zero_apply, zero_mul]
    · filter_upwards [b.eventuallyEq_one] with x hx
      rw [hx, Pi.one_apply, one_mul]
    · change b (γ t) * (f (γ 0) - f (γ t)) = 0
      by_cases ht : γ t ∈ tsupport b
      · rw [(hb ht).2 t rfl, sub_self, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have hX := contMDiff_tubeMap hΨ hΞ hg (hγ.contMDiff h)
  have hper := tubeMap_add (Ψ := Ψ) (Ξ := Ξ) (f := g) hγ.periodic
  have hadd (t y s : ℝ) : tubeMap Ψ Ξ g γ !₂[t + 1, y, s] = tubeMap Ψ Ξ g γ !₂[t, y, s] := by
    rw [← hper 1 !₂[t, y, s]]
    congr 1
    ext i
    fin_cases i <;> simp
  have haxis (t : ℝ) : tubeMap Ψ Ξ g γ !₂[t, 0, 0] = γ t := by simp [tubeMap, hΨ0, hΞ0, hg0]
  obtain ⟨ε₁, hε₁, h1, h2⟩ := hγ.exists_tube_size (o := o) hX hadd haxis fun t =>
    (preservesAt_tubeMap_iff hΨ hΞ hg (hγ.contMDiff h) hΨZ hΨ0 hΞV hΞ0 hg0 hΩ t).2 (hV t)
  -- the discs near the first one are level
  have h3 : ∀ᶠ z in 𝓝 (!₂[0, 0, 0] : Space3), ∀ v : Space3, α (tubeMap Ψ Ξ g γ z)
      (fun _ => mfderiv (𝓡 3) (𝓡 3) (tubeMap Ψ Ξ g γ) z v) = v 2 := by
    have h4 : Tendsto (tubeMap Ψ Ξ g γ) (𝓝 !₂[0, 0, 0]) (𝓝 (γ 0)) :=
      hX.continuous.tendsto' _ _ (haxis 0)
    have h5 : ∀ᶠ z in 𝓝 (!₂[0, 0, 0] : Space3), f (tubeMap Ψ Ξ g γ z) = f (γ 0) + z 2 := by
      have h6 : Continuous fun z : Space3 => Ξ (z 1) (γ (z 0)) :=
        hΞ.continuous.comp ((EuclideanSpace.proj (1 : Fin 3)).continuous.prodMk
          ((hγ.contMDiff h).continuous.comp (EuclideanSpace.proj (0 : Fin 3)).continuous))
      have h7 : Continuous fun z : Space3 =>
          (z 2 + g (Ξ (z 1) (γ (z 0))), Ξ (z 1) (γ (z 0))) :=
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.add (hg.continuous.comp h6)).prodMk h6
      filter_upwards [(h7.tendsto' !₂[0, 0, 0] (0, γ 0) (by simp [hΞ0, hg0])).eventually
          (eventually_apply_flow hΨ hΨ0 hΨZ h.apply_eq_one hfα),
        (h6.tendsto' !₂[0, 0, 0] (γ 0) (by simp [hΞ0])).eventually hgf] with z hz hz'
      refine Eq.trans hz ?_
      rw [hz']
      ring
    filter_upwards [h4.eventually hfα, h5.eventually_nhds] with z hz hz' v
    have h6 : HasFDerivAt (fun z : Space3 => f (γ 0) + z 2)
        (EuclideanSpace.proj 2 : Space3 →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj 2 : Space3 →L[ℝ] ℝ).hasFDerivAt.const_add (f (γ 0))
    have h7 := hasMFDerivAt_unique (h6.hasMFDerivAt.congr_of_eventuallyEq hz')
      (hz.1.hasMFDerivAt.comp z ((hX z).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact (hz.2 _).trans (DFunLike.congr_fun h7 v).symm
  have h4 : Continuous fun p : ℝ × ℝ × ℝ => (!₂[p.1, p.2.1, p.2.2] : Space3) := by fun_prop
  obtain ⟨ε₂, hε₂, h5⟩ := Metric.eventually_nhds_iff_ball.1
    ((h4.tendsto' (0, 0, 0) !₂[0, 0, 0] rfl).eventually h3)
  have hb {t y s : ℝ} (ht : t ∈ Ioo (-ε₂) ε₂) (hy : y ∈ Ioo (-ε₂) ε₂) (hs : s ∈ Ioo (-ε₂) ε₂) :
      (t, y, s) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ε₂ := by
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt]
    exact ⟨ht, hy, hs⟩
  have hm₁ : Ioo (-min ε₁ ε₂) (min ε₁ ε₂) ⊆ Ioo (-ε₁) ε₁ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hm₂ : Ioo (-min ε₁ ε₂) (min ε₁ ε₂) ⊆ Ioo (-ε₂) ε₂ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, tubeMap Ψ Ξ g γ, hX, hadd, haxis, mfderiv_tubeMap_two hX hΨZ,
    fun t y hy s hs => h1 t y (hm₁ hy) s (hm₁ hs),
    fun t t' y hy y' hy' s hs s' hs' => h2 t t' y (hm₁ hy) y' (hm₁ hy') s (hm₁ hs) s' (hm₁ hs'),
    fun t ht y hy s hs => h5 _ (hb (hm₂ ht) (hm₂ hy) (hm₂ hs))⟩

end FurtherProofs.TautFoliation
