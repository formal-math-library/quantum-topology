/-
Isotopy extension for smooth families of link cobordisms.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Analysis.LipschitzFlow
import Canon.Lemmas.Knot.Cobordism.SmoothFamily.Velocity

/-!
# Isotopy extension for smooth families of link cobordisms

The flow of the velocity of a smooth family of link cobordisms with fixed ends is an ambient
motion that is still outside the open slab and carries the surface at each parameter to the
surface at each later one.  It respects the orientations, as the sign with which it carries a
positive parametrization is locally constant in the parameter.

## Main results

* `Knot.LinkCobordism.IsSmoothFamily.isotopicB`: the cobordisms at the parameters `0` and `1` of
  a smooth family with fixed ends are isotopic.
-/

open scoped Manifold ContDiff Topology NNReal

open Filter Set

noncomputable section

namespace Knot

/-- Two vectors of a plane, sent to vectors on which a pair of forms is read: the value is their
determinant times the value on the basis. -/
theorem wedge_map_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (A : ℝ × ℝ →L[ℝ] E) (x y : ℝ × ℝ) :
    wedge ab (A x) (A y) = (x.1 * y.2 - x.2 * y.1) * wedge ab (A (1, 0)) (A (0, 1)) := by
  conv_lhs => rw [← Prod.mk.eta (p := x), ← Prod.mk.eta (p := y),
    continuousLinearMap_apply_prodMk, continuousLinearMap_apply_prodMk A y.1]
  simp only [wedge, map_add, map_smul, smul_eq_mul]
  ring

/-- The determinant of two vectors of the plane whose images under a linear map are the images of
the basis under an injective map does not vanish. -/
theorem det_ne_zero_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ × ℝ →L[ℝ] E} (hB : Function.Injective B) {x y : ℝ × ℝ} (hx : A x = B (1, 0))
    (hy : A y = B (0, 1)) : x.1 * y.2 - x.2 * y.1 ≠ 0 := by
  intro h
  have key : ∀ r s : ℝ, r • x + s • y = 0 → r = 0 ∧ s = 0 := by
    intro r s h0
    have h1 := congrArg A h0
    rw [map_add, map_smul, map_smul, hx, hy, ← continuousLinearMap_apply_prodMk, map_zero] at h1
    exact Prod.mk_eq_zero.1 (hB (h1.trans (map_zero _).symm))
  obtain ⟨-, h1⟩ := key y.2 (-x.2) (by ext <;> simp <;> linarith)
  obtain ⟨-, h2⟩ := key (-y.1) x.1 (by ext <;> simp <;> linarith)
  have hx0 : x = 0 := Prod.ext h2 (neg_eq_zero.1 h1)
  have := (key 1 0 (by simp [hx0])).1
  exact one_ne_zero this

namespace LinkCobordism.IsSmoothFamily

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S : ℝ → LinkCobordism L₀ L₁}

/-- A bounded Lipschitz smooth field on pairs (parameter, point) that follows a family on an
interval of parameters: its parameter advances at speed `1` on `[0, 1]`, it is still outside the
open slab, and it is tangent to the family. -/
theorem exists_field (hS : IsSmoothFamily S) :
    ∃ (Y : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ))
      (χ : ℝ → ℝ) (K C : ℝ≥0), ContDiff ℝ ∞ Y ∧ LipschitzWith K Y ∧ (∀ z, ‖Y z‖ ≤ C) ∧
      LipschitzWith K χ ∧ (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1, χ u = 1) ∧
      (∀ u, u ∉ Icc (-2 : ℝ) 3 → χ u = 0) ∧ (∀ z, (Y z).1 = χ z.1) ∧
      (∀ z, z.2.2 ≤ 0 ∨ 1 ≤ z.2.2 → Y z = (χ z.1, 0)) ∧
      ∀ {I V φ}, IsFamilyChart (familyCarrier S) (fun u => (S u).coframe) I V φ →
        ∀ w ∈ I ×ˢ V, Y (w.1, φ w) ∈ LinearMap.range (fderiv ℝ (fun w => (w.1, φ w)) w :
          ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ)) := by
  obtain ⟨X, hX, hXend, hXtan⟩ := hS.exists_velocity (-2) 3
  obtain ⟨R, hR, hslabR⟩ := (((hS.isCompact_slab (-2) 3).image
    (continuous_snd.fst)).isBounded.subset_closedBall_lt 0
    (0 : EuclideanSpace ℝ (Fin 3)))
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, one_pos, by norm_num⟩
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨R, R + 1, hR, by linarith⟩
  have hχ0 : ∀ u, u ∉ Icc (-2 : ℝ) 3 → χ u = 0 := fun u hu => by
    refine χ.zero_of_le_dist ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    show 2 ≤ |u - 1 / 2|
    rcases hu with hu | hu
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  let Z : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → EuclideanSpace ℝ (Fin 3) × ℝ := fun z =>
    (χ z.1 * ρ z.2.1) • X z
  have hZ : ContDiff ℝ ∞ Z :=
    ((χ.contDiff.comp contDiff_fst).mul (ρ.contDiff.comp contDiff_snd.fst)).smul hX
  have hZsupp : HasCompactSupport Z := by
    refine HasCompactSupport.intro (K := Icc (-2 : ℝ) 3 ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 1) ×ˢ Icc (0 : ℝ) 1))
      (isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_Icc)) fun z hz => ?_
    simp only [mem_prod, not_and_or] at hz
    rcases hz with hz | hz | hz
    · simp [Z, hχ0 _ hz]
    · have : ρ z.2.1 = 0 :=
        ρ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)))
      simp [Z, this]
    · rw [mem_Icc, not_and_or, not_le, not_le] at hz
      simp [Z, hXend z (hz.imp le_of_lt le_of_lt)]
  obtain ⟨K₁, C₁, hK₁, hC₁⟩ :=
    SmoothFlow.exists_lipschitzWith_bound χ.contDiff χ.hasCompactSupport
  obtain ⟨K₂, hK₂⟩ := (hZ.of_le (by simp) : ContDiff ℝ 1 Z).lipschitzWith_of_hasCompactSupport
    hZsupp one_ne_zero
  obtain ⟨D, hD⟩ := hZsupp.exists_bound_of_continuous hZ.continuous
  refine ⟨fun z => (χ z.1, Z z), χ, max K₁ K₂, max C₁ D.toNNReal,
    (χ.contDiff.comp contDiff_fst).prodMk hZ,
    ?_, fun z => ?_, hK₁.weaken (le_max_left _ _), fun u => ⟨χ.nonneg, χ.le_one⟩, fun u hu => ?_,
    hχ0, fun _ => rfl, fun z hz => ?_, fun {I V φ} h w hw => ?_⟩
  · simpa using ((hK₁.comp LipschitzWith.prod_fst).prodMk hK₂)
  · exact (max_le_max (hC₁ _) ((hD _).trans D.le_coe_toNNReal)).trans_eq (by push_cast; rfl)
  · refine χ.one_of_mem_closedBall (Metric.mem_closedBall.2 ?_)
    show |u - 1 / 2| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  · simp [Z, hXend z hz]
  show (χ w.1, (χ w.1 * ρ (φ w).1) • X (w.1, φ w)) ∈ _
  by_cases hu : w.1 ∈ Icc (-2 : ℝ) 3
  · have hmem := Submodule.smul_mem _ (χ w.1) (hXtan h w hw hu)
    have heq : (χ w.1 * ρ (φ w).1) • X (w.1, φ w) = χ w.1 • X (w.1, φ w) := by
      rcases em ((φ w).2 ≤ 0 ∨ 1 ≤ (φ w).2) with ht | ht
      · simp [hXend (w.1, φ w) ht]
      · rw [not_or, not_le, not_le] at ht
        have hρ : ρ (φ w).1 = 1 := ρ.one_of_mem_closedBall <| hslabR
          ⟨(w.1, φ w), ⟨h.mapsTo hw, hu, ht.1.le, ht.2.le⟩, rfl⟩
        rw [hρ, mul_one]
    rw [heq]
    simpa [Prod.smul_mk] using hmem
  · rw [hχ0 _ hu, zero_mul, zero_smul]
    exact zero_mem _

/-- The field of `exists_field` has a flow that keeps the family. -/
theorem mem_of_flow (hS : IsSmoothFamily S)
    {Y : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ)} {K : ℝ≥0}
    (hY : ContDiff ℝ ∞ Y) (hK : LipschitzWith K Y)
    (htan : ∀ {I V φ}, IsFamilyChart (familyCarrier S) (fun u => (S u).coframe) I V φ →
      ∀ w ∈ I ×ˢ V, Y (w.1, φ w) ∈ LinearMap.range (fderiv ℝ (fun w => (w.1, φ w)) w :
        ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ)))
    {γ : ℝ → ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ)} (hγ : ∀ s, HasDerivAt γ (Y (γ s)) s)
    {a b : ℝ} (hab : ∀ s, (γ s).1 ∈ Icc a b) {s₀ : ℝ} (h0 : γ s₀ ∈ familyCarrier S) (s : ℝ) :
    γ s ∈ familyCarrier S := by
  have hclopen : IsClopen (γ ⁻¹' familyCarrier S) := by
    refine ⟨?_, isOpen_iff_mem_nhds.2 fun s₁ hs₁ => ?_⟩
    · have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
      have : γ ⁻¹' familyCarrier S = γ ⁻¹' (familyCarrier S ∩ Icc a b ×ˢ univ) := by
        ext t
        simp [hab t]
      rw [this]
      exact (hS.isClosed_inter a b).preimage hc
    obtain ⟨I, V, φ, h, q, hq, hu, hp⟩ := hS.exists_familyChart _ _ hs₁
    set w₀ : ℝ × (ℝ × ℝ) := ((γ s₁).1, q)
    have hw₀ : w₀ ∈ I ×ˢ V := ⟨hu, hq⟩
    have hg₀ : (w₀.1, φ w₀) = γ s₁ := Prod.ext rfl hp
    obtain ⟨N, P, hN, hzN, hP, hTN, hP0⟩ := h.exists_leftInverse hw₀
    let g : ℝ × (ℝ × ℝ) → ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) := fun w => (w.1, φ w)
    let O : Set (ℝ × (ℝ × ℝ)) := (I ×ˢ V) ∩ g ⁻¹' N
    have hO : IsOpen O := h.contDiffOn_graph.continuousOn.isOpen_inter_preimage h.isOpen_prod hN
    -- the field in the parameters
    let W : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun w => fderiv ℝ P (g w) (Y (g w))
    have hW : ContDiffAt ℝ 1 W w₀ := by
      have h1 : ContDiffOn ℝ ∞ (fun w => fderiv ℝ P (g w)) O :=
        (hP.fderiv_of_isOpen hN le_rfl).comp (h.contDiffOn_graph.mono fun w hw => hw.1)
          fun w hw => hw.2
      have h2 : ContDiffOn ℝ ∞ (fun w => Y (g w)) O :=
        hY.comp_contDiffOn (h.contDiffOn_graph.mono fun w hw => hw.1)
      exact ((h1.clm_apply h2).contDiffAt (hO.mem_nhds ⟨hw₀, hzN⟩)).of_le (by simp)
    have hgW : ∀ w ∈ O, fderiv ℝ g w (W w) = Y (g w) := by
      intro w hw
      obtain ⟨v, hv⟩ := htan h w hw.1
      have hd : HasFDerivAt (P ∘ g) ((fderiv ℝ P (g w)).comp (fderiv ℝ g w)) w :=
        ((hP.differentiableOn (by simp)).differentiableAt (hN.mem_nhds hw.2)).hasFDerivAt.comp w
          (h.differentiableAt_graph hw.1).hasFDerivAt
      have he : P ∘ g =ᶠ[𝓝 w] id := by
        filter_upwards [hO.mem_nhds hw] with x hx using hP0 x hx.1 hx.2
      have := DFunLike.congr_fun ((hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id w)) v
      have hWv : W w = v := by
        show fderiv ℝ P (g w) (Y (g w)) = v
        rw [← hv]
        exact this
      rw [hWv]
      exact hv
    obtain ⟨α, hα0, ε, hε, hα⟩ :=
      hW.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ s₁
    have hαO : ∀ᶠ t in 𝓝 s₁, α t ∈ O :=
      (hα s₁ ⟨by linarith, by linarith⟩).continuousAt.eventually_mem
        (hO.mem_nhds (hα0.symm ▸ ⟨hw₀, hzN⟩))
    have hsol : ∀ᶠ t in 𝓝 s₁, HasDerivAt (g ∘ α) (Y (g (α t))) t ∧ g (α t) ∈ univ := by
      filter_upwards [hαO, Ioo_mem_nhds (sub_lt_self s₁ hε) (lt_add_of_pos_right s₁ hε)]
        with t ht ht'
      rw [← hgW _ ht]
      exact ⟨(h.differentiableAt_graph ht.1).hasFDerivAt.comp_hasDerivAt t (hα t ht'), trivial⟩
    have heq : γ =ᶠ[𝓝 s₁] g ∘ α :=
      ODE_solution_unique_of_eventually (v := fun _ => Y) (s := fun _ => univ) (K := K)
        (.of_forall fun _ => hK.lipschitzOnWith) (.of_forall fun t => ⟨hγ t, trivial⟩) hsol
        (by simp [g, hα0, hg₀])
    filter_upwards [heq, hαO] with t ht ht'
    rw [mem_preimage, ht]
    exact h.mapsTo ht'.1
  exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨s₀, h0⟩) s

/-- A motion that follows a smooth family respects the orientations. -/
theorem isPositiveChart_comp (hS : IsSmoothFamily S)
    {ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2)
    (hψ0 : ∀ x, ψ 0 x = x) {τ : ℝ → ℝ} (hτc : Continuous τ) (hτ0 : τ 0 = 0) (hτ1 : τ 1 = 1)
    (hmaps : ∀ x ∈ (S 0).carrier, ∀ u, ψ u x ∈ (S (τ u)).carrier)
    (himg : ψ 1 '' (S 0).carrier = (S 1).carrier) {V : Set (ℝ × ℝ)}
    {ξ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hξ : IsPositiveChart (S 0).carrier (S 0).coframe V ξ) :
    IsPositiveChart (S 1).carrier (S 1).coframe V (ψ 1 ∘ ξ) := by
  rw [← himg]
  refine hξ.comp_homeomorph (ψ 1).toHomeomorph (contMDiff_iff_contDiff.1 (ψ 1).contMDiff)
    fun q hq => ?_
  -- the sign with which the motion carries the parametrization
  let B : ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ := fun s =>
    (fderiv ℝ (ψ s) (ξ q)).comp (fderiv ℝ ξ q)
  let F : ℝ → ℝ := fun s => wedge ((S (τ s)).coframe (ψ s (ξ q))) (B s (1, 0)) (B s (0, 1))
  have hψc : ∀ s, ContDiff ℝ ∞ (ψ s) := fun s => contMDiff_iff_contDiff.1 (ψ s).contMDiff
  have hBc : ∀ v, Continuous fun s => B s v := fun v => by
    have h1 : ∀ s, fderiv ℝ (ψ s) (ξ q) (fderiv ℝ ξ q v) =
        fderiv ℝ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) (s, ξ q)
          (0, fderiv ℝ ξ q v) := fun s =>
      DFunLike.congr_fun (((hψ.differentiable (by simp) (s, ξ q)).hasFDerivAt).comp
        (f := fun x => (s, x)) (ξ q)
        ((hasFDerivAt_const s (ξ q)).prodMk (hasFDerivAt_id (ξ q)))).fderiv _
    simp only [B, ContinuousLinearMap.comp_apply, h1]
    exact ((hψ.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  have hloc : IsLocallyConstant fun s => decide (0 < F s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    obtain ⟨I, U, φ, h, r, hr, hu, hp⟩ :=
      hS.exists_familyChart _ _ (hmaps _ (hξ.mapsTo hq) s₀)
    obtain ⟨N, P, hN, hzN, hP, hTN, hP0⟩ := h.exists_leftInverse (w₀ := (τ s₀, r)) ⟨hu, hr⟩
    simp only [hp] at hzN
    let z : ℝ → ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) := fun s => (τ s, ψ s (ξ q))
    have hzc : Continuous z := hτc.prodMk
      (hψ.continuous.comp (continuous_id.prodMk continuous_const))
    let a : ℝ × ℝ → ℝ → ℝ × ℝ := fun v s => (fderiv ℝ P (z s) (0, B s v)).2
    let det : ℝ → ℝ := fun s =>
      (a (1, 0) s).1 * (a (0, 1) s).2 - (a (1, 0) s).2 * (a (0, 1) s).1
    have ha : ∀ v, ContinuousOn (a v) (z ⁻¹' N) := fun v =>
      (((hP.continuousOn_fderiv_of_isOpen hN (by simp)).comp hzc.continuousOn fun s hs => hs)
        |>.clm_apply (continuous_const.prodMk (hBc v)).continuousOn).snd
    have hdetc : ContinuousAt det s₀ :=
      ((((ha _).fst.mul (ha _).snd).sub ((ha _).snd.mul (ha _).fst)).continuousAt
        ((hN.preimage hzc).mem_nhds hzN))
    have key : ∀ s ∈ z ⁻¹' N, ∃ m, 0 < m ∧ F s = det s * m ∧ det s ≠ 0 := by
      intro s hs
      obtain ⟨hw, hgw⟩ := hTN _ ⟨hmaps _ (hξ.mapsTo hq) s, hs⟩
      set w := P (z s) with hwdef
      have hw1 : w.1 = τ s := congrArg Prod.fst hgw
      have hw2 : φ w = ψ s (ξ q) := congrArg Prod.snd hgw
      have hPg : HasFDerivAt (P ∘ fun w => (w.1, φ w))
          ((fderiv ℝ P (z s)).comp (fderiv ℝ (fun w => (w.1, φ w)) w)) w := by
        refine HasFDerivAt.comp w ?_ (h.differentiableAt_graph hw).hasFDerivAt
        rw [hgw]
        exact ((hP.differentiableOn (by simp)).differentiableAt (hN.mem_nhds hs)).hasFDerivAt
      have hid : (P ∘ fun w => (w.1, φ w)) =ᶠ[𝓝 w] id := by
        filter_upwards [(h.contDiffOn_graph.continuousOn.isOpen_inter_preimage h.isOpen_prod
          hN).mem_nhds ⟨hw, by rw [mem_preimage, hgw]; exact hs⟩] with x hx using hP0 x hx.1 hx.2
      have hslice : ∀ v, fderiv ℝ (fun x => φ (w.1, x)) w.2 (a v s) = B s v := by
        intro v
        have hcomp : HasDerivAt (fun t : ℝ => ψ s (ξ (q + t • v))) (B s v) 0 := by
          have hl : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
          exact ((((hψc s).differentiable (by simp) (ξ q)).hasFDerivAt.comp q
            (hξ.differentiableAt hq).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl (by simp))
        obtain ⟨b, hb⟩ := h.mem_range_of_hasDerivAt hw
          (γ := fun t => (τ s, ψ s (ξ (q + t • v)))) (s₀ := 0) (by simp [hw1, hw2])
          ((hasDerivAt_const 0 (τ s)).prodMk hcomp) (by
            have hc : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
            filter_upwards [hc.preimage_mem_nhds (hξ.isOpen.mem_nhds (by simpa using hq))]
              with t ht using hmaps _ (hξ.mapsTo ht) s)
        have hb1 : b = fderiv ℝ P (z s) (0, B s v) := by
          rw [← hb]
          exact (DFunLike.congr_fun
            ((hPg.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id w)) b).symm
        have hb' : (b.1, fderiv ℝ φ w b) = ((0 : ℝ), B s v) := by
          rw [← h.fderiv_graph_apply hw b]
          exact hb
        have h1 : b.1 = 0 := congrArg Prod.fst hb'
        have hb2 : b = (0, a v s) := Prod.ext h1 (congrArg Prod.snd hb1 :)
        rw [h.fderiv_slice_apply hw, ← hb2]
        exact congrArg Prod.snd hb'
      have hinj : Function.Injective (B s) := by
        show Function.Injective (fderiv ℝ (ψ s) (ξ q) ∘ fderiv ℝ ξ q)
        refine Function.Injective.comp ?_ (hξ.injective_fderiv hq)
        exact Function.LeftInverse.injective (g := fderiv ℝ (ψ s).symm (ψ s (ξ q))) fun v => by
          have hd := ((contMDiff_iff_contDiff.1 (ψ s).symm.contMDiff).differentiable (by simp)
            (ψ s (ξ q))).hasFDerivAt.comp (ξ q) ((hψc s).differentiable (by simp) (ξ q)).hasFDerivAt
          rw [show ⇑(ψ s).symm ∘ ⇑(ψ s) = id from funext (ψ s).symm_apply_apply] at hd
          exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id _)) v
      refine ⟨_, (h.isPositiveChart w.1 hw.1).wedge_pos hw.2, ?_,
        det_ne_zero_of_injective hinj (hslice _) (hslice _)⟩
      show wedge ((S (τ s)).coframe (ψ s (ξ q))) (B s (1, 0)) (B s (0, 1)) = _
      rw [← hslice, ← hslice, wedge_map_map, ← hw2, ← hw1]
    have hev : ∀ᶠ s in 𝓝 s₀, 0 < det s * det s₀ :=
      (hdetc.mul_const (det s₀)).eventually_const_lt
        (mul_self_pos.2 (key s₀ hzN).choose_spec.2.2)
    filter_upwards [hev, (hN.preimage hzc).mem_nhds hzN] with s hs hsN
    obtain ⟨m, hm, hF, -⟩ := key s hsN
    obtain ⟨m₀, hm₀, hF₀, -⟩ := key s₀ hzN
    refine decide_eq_decide.2 ?_
    rw [hF, hF₀, mul_pos_iff_of_pos_right hm, mul_pos_iff_of_pos_right hm₀]
    constructor <;> intro h'
    · exact (mul_pos_iff_of_pos_left h').1 hs
    · exact (mul_pos_iff_of_pos_right h').1 hs
  have h01 := hloc.apply_eq_of_preconnectedSpace 1 0
  have hF0 : 0 < F 0 := by
    have : fderiv ℝ (ψ 0) (ξ q) = ContinuousLinearMap.id ℝ _ := by
      rw [show ⇑(ψ 0) = id from funext hψ0, fderiv_id]
    simpa [F, B, this, hτ0, hψ0] using hξ.wedge_pos hq
  have hF1 : 0 < F 1 := by simpa [hF0] using h01
  simpa [F, B, hτ1] using hF1

/-- **Isotopy extension.** The cobordisms at the parameters `0` and `1` of a smooth family with
fixed ends are isotopic relative to the boundary. -/
theorem isotopicB (hS : IsSmoothFamily S) : (S 0).IsotopicB (S 1) := by
  obtain ⟨Y, χ, K, C, hY, hK, hC, hχK, hχ01, hχ1, hχ0, hY1, hYend, htan⟩ := hS.exists_field
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hY hK hC
  set τ : ℝ → ℝ := fun s => (Θ s (0, 0)).1 with hτ
  have hfst : ∀ z s, HasDerivAt (fun r => (Θ r z).1) (χ (Θ s z).1) s := fun z s => by
    rw [← hY1]
    exact (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivAt s (hΘd s z)
  have hτd : ∀ s, HasDerivAt τ (χ (τ s)) s := hfst (0, 0)
  have hτ0 : τ 0 = 0 := by simp [hτ, hΘ0]
  have hfst_eq : ∀ u x y s, (Θ s (u, x)).1 = (Θ s (u, y)).1 := fun u x y s => congrFun
    (LipschitzFlow.IsSol.eq_of_eq (v := fun _ => χ) (fun _ => hχK) (hfst (u, x)) (hfst (u, y))
      (s := 0) (by simp [hΘ0])) s
  have hτx : ∀ x s, (Θ s (0, x)).1 = τ s := fun x s => hfst_eq 0 x 0 s
  -- the parameter stays in the interval and passes `1` at time `1`
  have hτI : ∀ s, τ s ∈ Icc (-2 : ℝ) 3 := by
    intro s
    by_contra hs
    have h1 := LipschitzFlow.IsSol.eq_of_eq (v := fun _ => χ) (fun _ => hχK) hτd
      (g := fun _ => τ s) (fun t => by beta_reduce; rw [hχ0 _ hs]; exact hasDerivAt_const t _)
      (s := s) rfl
    have h2 : τ 0 = τ s := congrFun h1 0
    exact hs (by rw [← h2, hτ0]; norm_num)
  have hτ1 : τ 1 = 1 := by
    have hmono : Monotone τ :=
      monotone_of_hasDerivAt_nonneg hτd fun s => (hχ01 _).1
    have hle : Monotone fun s => s - τ s :=
      monotone_of_hasDerivAt_nonneg (fun s => (hasDerivAt_id' s).sub (hτd s))
        fun s => sub_nonneg.2 (hχ01 _).2
    have hin : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc (0 : ℝ) 1 := fun s hs => by
      have h1 := hmono hs.1
      have h2 := hle hs.1
      simp only [hτ0, sub_zero] at h1 h2
      exact ⟨h1, by linarith [hs.2]⟩
    have h := constant_of_has_deriv_right_zero (f := fun s => τ s - s) (a := 0) (b := 1)
      (Continuous.continuousOn ((continuous_iff_continuousAt.2 fun s =>
        (hτd s).continuousAt).sub continuous_id))
      (fun s hs => by
        have := (hτd s).sub (hasDerivAt_id' s)
        rw [hχ1 _ (hin s (Ico_subset_Icc_self hs)), sub_self] at this
        exact this.hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
    simp only [hτ0] at h
    linarith
  have hback : ∀ u x, (Θ (-u) (τ u, x)).1 = 0 := fun u x => by
    rw [hfst_eq (τ u) x (Θ u (0, 0)).2, show ((τ u, (Θ u (0, 0)).2) : ℝ × _) = Θ u (0, 0) from rfl,
      ← hΘadd, neg_add_cancel, hΘ0]
  -- the motion
  let ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) := fun u =>
    { toFun := fun x => (Θ u (0, x)).2
      invFun := fun x => (Θ (-u) (τ u, x)).2
      left_inv := fun x => by
        show (Θ (-u) (τ u, (Θ u (0, x)).2)).2 = x
        rw [show (τ u, (Θ u (0, x)).2) = Θ u (0, x) from Prod.ext (hτx x u).symm rfl, ← hΘadd,
          neg_add_cancel, hΘ0]
      right_inv := fun x => by
        show (Θ u (0, (Θ (-u) (τ u, x)).2)).2 = x
        rw [show (0, (Θ (-u) (τ u, x)).2) = Θ (-u) (τ u, x) from
          Prod.ext (hback u x).symm rfl, ← hΘadd, add_neg_cancel, hΘ0]
      contMDiff_toFun := contMDiff_iff_contDiff.2
        (hΘ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).snd
      contMDiff_invFun := contMDiff_iff_contDiff.2
        (hΘ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).snd }
  have hΘψ : ∀ u x, Θ u (0, x) = (τ u, ψ u x) := fun u x => Prod.ext (hτx x u) rfl
  have hψ : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2 :=
    (hΘ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).snd
  have hψ0 : ∀ x, ψ 0 x = x := fun x => show (Θ 0 (0, x)).2 = x by rw [hΘ0]
  have hψend : ∀ u (x : EuclideanSpace ℝ (Fin 3) × ℝ), x.2 ≤ 0 ∨ 1 ≤ x.2 → ψ u x = x := by
    intro u x hx
    have h := LipschitzFlow.IsSol.eq_of_eq (v := fun _ => Y) (fun _ => hK)
      (f := fun s => Θ s (0, x)) (g := fun s => (τ s, x)) (fun s => hΘd s _)
      (fun s => by beta_reduce; rw [hYend _ hx]; exact (hτd s).prodMk (hasDerivAt_const s x))
      (s := 0)
      (by simp [hΘ0, hτ0])
    exact congrArg Prod.snd (congrFun h u)
  -- the motion follows the family
  have hmaps : ∀ x ∈ (S 0).carrier, ∀ u, ψ u x ∈ (S (τ u)).carrier := by
    intro x hx u
    have h := hS.mem_of_flow hY hK htan (γ := fun s => Θ s (0, x)) (fun s => hΘd s _)
      (fun s => by rw [hτx]; exact hτI s) (s₀ := 0) (by simpa [hΘ0, familyCarrier] using hx) u
    rwa [hΘψ] at h
  have himg : ψ 1 '' (S 0).carrier = (S 1).carrier := by
    refine (image_subset_iff.2 fun x hx => by simpa [hτ1] using hmaps x hx 1).antisymm
      fun y hy => ⟨(ψ 1).symm y, ?_, (ψ 1).apply_symm_apply y⟩
    have hstart : ((0 : ℝ), (ψ 1).symm y) = Θ (-1) (τ 1, y) :=
      Prod.ext (hback 1 y).symm rfl
    have h := hS.mem_of_flow hY hK htan (γ := fun s => Θ s (0, (ψ 1).symm y)) (fun s => hΘd s _)
      (fun s => by rw [hτx]; exact hτI s) (s₀ := 1)
      (by simpa [hstart, ← hΘadd, hΘ0, hτ1, familyCarrier] using hy) 0
    simpa [hΘ0, familyCarrier] using h
  exact ⟨ψ, hψ, hψ0, hψend, himg, fun V ξ hξ => hS.isPositiveChart_comp hψ hψ0
    (continuous_iff_continuousAt.2 fun s => (hτd s).continuousAt) hτ0 hτ1 hmaps himg hξ⟩

end LinkCobordism.IsSmoothFamily

end Knot
