/-
Finitely many steep charts cover a compact three-manifold.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Box
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.SteepChart

/-!
# Existence of steep charts

About a point where a one-form is positive on a field, a flow box of the field whose slices are
tangent to the kernel of the form at the point becomes a steep chart when its coordinates are
stretched, more in the vertical direction than in the horizontal ones.

## Main results

* `FurtherProofs.TautFoliation.exists_isSteepChart`: finitely many steep charts cover a compact
  manifold.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : M → EuclideanSpace ℝ (Fin 3)} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : M → E} {c : ℝ}

/-- A linear isomorphism that takes the last vector to a vector on which a form is positive, and the
horizontal plane to the kernel of the form. -/
theorem exists_linearEquiv_kernel {a : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < a ![v]) :
    ∃ A : (Plane × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3), A (0, 1) = v ∧
      ∀ p : Plane × ℝ, a ![A p] = p.2 * a ![v] := by
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ∀ w, a ![w] = b w :=
    ⟨(ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm a, fun w => by
      rw [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, Matrix.vec_single_eq_const]⟩
  simp only [hb] at hv ⊢
  obtain ⟨B, hB⟩ : ∃ B : (Plane × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3), B (0, 1) = v := by
    let B : (Plane × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    obtain ⟨C, hC⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      (x := B (0, 1)) (y := v) (by simp) fun h => by simp [h] at hv
    exact ⟨B.trans C, hC⟩
  obtain ⟨l, hl⟩ : ∃ l : Plane →L[ℝ] ℝ, ∀ w, l w = -((b v)⁻¹ * b (B (w, 0))) :=
    ⟨-((b v)⁻¹ • (b ∘L (B : (Plane × ℝ) →L[ℝ] _) ∘L ContinuousLinearMap.inl ℝ Plane ℝ)),
      fun w => rfl⟩
  refine ⟨((ContinuousLinearEquiv.refl ℝ Plane).skewProd (ContinuousLinearEquiv.refl ℝ ℝ) l).trans
    B, by simpa using hB, fun p => ?_⟩
  have h1 : B (p.1, p.2 + l p.1) = B (p.1, 0) + (p.2 + l p.1) • v := by
    rw [← hB, ← map_smul, ← map_add]
    simp
  have h2 : b (B (p.1, p.2 + l p.1)) = p.2 * b v := by
    rw [h1, map_add, map_smul, hl, smul_eq_mul]
    field_simp
    ring
  simpa using h2

/-- Vectors of the cones are steep near the centre of a chart. -/
theorem exists_slope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Z : Type*} [TopologicalSpace Z] {z : Z} {g : Z → V →L[ℝ] E} {a : Z → V [⋀^Fin 1]→L[ℝ] ℝ}
    (hg : ContinuousAt g z) (ha : ContinuousAt a z) (hi : Function.Injective (g z)) (hc : 0 < c) :
    ∃ C > 0, ∀ᶠ y in 𝓝 z, ∀ v, c * ‖g y v‖ ≤ a y ![v] → ‖v‖ ≤ C * a z ![v] := by
  obtain ⟨K, hK, h⟩ := (g z).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hi)
  have hK' : (0 : ℝ) < K := hK
  have h1 : ∀ᶠ y in 𝓝 z, ‖g y - g z‖ < 1 / (4 * K) := by
    have := hg.eventually (Metric.ball_mem_nhds _ (show 0 < 1 / (4 * (K : ℝ)) by positivity))
    simpa [dist_eq_norm] using this
  have h2 : ∀ᶠ y in 𝓝 z, ‖a y - a z‖ < c / (4 * K) := by
    have := ha.eventually (Metric.ball_mem_nhds _ (show 0 < c / (4 * (K : ℝ)) by positivity))
    simpa [dist_eq_norm] using this
  refine ⟨2 * K / c, by positivity, ?_⟩
  filter_upwards [h1, h2] with y hy hy' v hv
  have h3 : ‖v‖ / K ≤ ‖g z v‖ :=
    (div_le_iff₀' hK').2 (by simpa [dist_eq_norm] using h.le_mul_dist v 0)
  have h4 : ‖(g y - g z) v‖ ≤ ‖v‖ / K / 4 :=
    (((g y - g z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg v))).trans_eq
      (by ring)
  have h5 : (a y - a z) ![v] ≤ c * (‖v‖ / K) / 4 := by
    refine (le_abs_self _).trans (((a y - a z).le_opNorm ![v]).trans ?_)
    rw [Fin.prod_univ_one]
    exact (mul_le_mul_of_nonneg_right hy'.le (norm_nonneg v)).trans_eq (by ring)
  have h6 : ‖g z v‖ ≤ ‖g y v‖ + ‖(g y - g z) v‖ := by
    rw [sub_apply]
    simpa using norm_sub_le (g y v) (g y v - g z v)
  have h7 : c * (‖v‖ / K) ≤ 2 * a z ![v] := by
    rw [ContinuousAlternatingMap.sub_apply] at h5
    have := mul_le_mul_of_nonneg_left (h3.trans (h6.trans (add_le_add_right h4 _))) hc.le
    linarith
  calc ‖v‖ = K / c * (c * (‖v‖ / K)) := by field_simp
    _ ≤ K / c * (2 * a z ![v]) := by gcongr
    _ = _ := by ring

/-- The coordinates of a steep chart from those of a chart of the flow. -/
def steepCoordinates (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    (Plane × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[r⁻¹ * p.1 0, r⁻¹ * p.1 1, s⁻¹ * p.2]
      invFun := fun y => (!₂[r * y 0, r * y 1], s * y 2)
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a p => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun p => Prod.ext (by ext i; fin_cases i <;> simp [hr]) (by simp [hs])
      right_inv := fun y => by ext i; fin_cases i <;> simp [hr, hs] }

/-- About a point at which `α` is positive on the field there is a steep chart. -/
theorem exists_isSteepChart_at (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x)
    (hX : ∀ x, IsMIntegralCurve (I := 𝓡 3) (fun t => Θ t x) fun y => X y)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hc : 0 < c) {x : M} (hx : 0 < α x ![X x]) :
    ∃ φ, IsSteepChart X α e c φ ∧ x ∈ φ.source ∧ φ x = 0 := by
  obtain ⟨A, hA, hA0⟩ := exists_linearEquiv_kernel (a := α x) hx
  obtain ⟨f, σ, hf0, hfx, hf, hd⟩ := Manifold.exists_flowBox_of_equiv hΘ h0 hX hA
  have hfs : ∀ p ∈ f.source, ContMDiffAt 𝓘(ℝ, Plane × ℝ) (𝓡 3) ∞ f p := fun p hp =>
    f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hp)
  have hfd : ∀ p ∈ f.source, MDifferentiableAt 𝓘(ℝ, Plane × ℝ) (𝓡 3) f p := fun p hp =>
    (hfs p hp).mdifferentiableAt (by simp)
  -- the vectors of the cones in the chart of the flow
  have hg : ContinuousAt (fderiv ℝ (e ∘ f)) 0 :=
    ((he.contMDiffAt.comp 0 (hfs 0 hf0)).contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt
  let a : Plane × ℝ → (Plane × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ, Plane × ℝ) (𝓡 3) f α
  have ha : ContinuousAt a 0 := by
    have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, Plane × ℝ)) (I' := 𝓡 3)
      (eventually_of_mem (f.open_source.mem_nhds hf0) hfs) (hα.contDiffWithinAt (f 0))
    rw [Manifold.formInChart_modelSpace] at h1
    exact (continuousWithinAt_univ _ _).1 ((ModelWithCorners.range_eq_univ 𝓘(ℝ, Plane × ℝ)) ▸
      h1.continuousWithinAt)
  have hgf : ∀ p ∈ f.source, ∀ u, fderiv ℝ (e ∘ f) p u =
      mfderiv (𝓡 3) 𝓘(ℝ, E) e (f p) (mfderiv 𝓘(ℝ, Plane × ℝ) (𝓡 3) f p u) := fun p hp u => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp p (he.mdifferentiableAt (by simp)) (hfd p hp)]
    rfl
  have hi0 : Function.Injective (fderiv ℝ (e ∘ f) 0) := fun u v h => by
    rw [hgf 0 hf0, hgf 0 hf0, hd] at h
    exact A.injective (hi _ h)
  obtain ⟨C, hC, hC'⟩ := exists_slope hg ha hi0 hc
  have haf : ∀ p u, a p ![u] = α (f p) ![mfderiv 𝓘(ℝ, Plane × ℝ) (𝓡 3) f p u] := fun p u =>
    congrArg (α (f p)) (funext fun i => by fin_cases i; rfl)
  have ha0 : ∀ u, a 0 ![u] = u.2 * α x ![X x] := fun u => by
    rw [haf, hd]
    refine Eq.trans ?_ (hA0 u)
    exact congrArg (fun y => (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from α y) ![A u]) hfx
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1
    (hC'.and (f.open_source.mem_nhds hf0))
  -- the field in the chart of the flow
  have hfX : ∀ p ∈ f.source,
      mfderiv 𝓘(ℝ, Plane × ℝ) (𝓡 3) f p ((0, 1) : Plane × ℝ) = X (f p) := fun p hp => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane × ℝ) (fun t : ℝ => (p.1, t)) p.2
        (ContinuousLinearMap.inr ℝ Plane ℝ) := (hasFDerivAt_prodMk_right p.1 p.2).hasMFDerivAt
    have h2 := (hfd p hp).hasMFDerivAt.comp p.2 h1
    have h3 : f ∘ (fun t : ℝ => (p.1, t)) =ᶠ[𝓝 p.2] fun t => Θ t (σ p.1) := by
      filter_upwards [h1.continuousAt.eventually (f.open_source.mem_nhds hp)] with t ht
      exact hf _ ht
    have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2
      ((hX (σ p.1) p.2).congr_of_eventuallyEq h3)) (1 : ℝ)
    rw [hf p hp]
    refine Eq.trans ?_ (h4.trans ?_)
    · rfl
    · exact one_smul ℝ _
  obtain ⟨D, hD⟩ : ∃ D, D = C * α x ![X x] := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ mul_pos hC hx
  have hw : ∀ p ∈ Metric.ball 0 ρ, ∀ w : Plane × ℝ,
      mfderiv 𝓘(ℝ, Plane × ℝ) (𝓡 3) f p w ∈ coneAt α e c (f p) → D⁻¹ * ‖w‖ ≤ w.2 := by
    intro p hp w h
    have h1 : ‖w‖ ≤ C * a 0 ![w] := by
      refine (hρ' p hp).1 w ?_
      rw [hgf p (hρ' p hp).2, haf]
      exact h
    rwa [ha0, mul_left_comm, ← hD, ← div_le_iff₀ hD0, div_eq_inv_mul] at h1
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s > 0, 16 * D * s * 6 < ρ ∧ s * 4 < ρ := by
    refine ⟨ρ / (96 * D + 5), by positivity, ?_, ?_⟩
    · rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hρ hD0]
  let L := steepCoordinates (16 * D * s) s (by positivity) hs.ne'
  have hL0 : ∀ w i, i ≠ 2 → 16 * |L w i| ≤ s⁻¹ * (D⁻¹ * ‖w‖) := fun w i hi => by
    have h1 : ∀ j : Fin 2, 16 * |(16 * D * s)⁻¹ * w.1 j| ≤ s⁻¹ * (D⁻¹ * ‖w‖) := fun j => by
      have h2 : |w.1 j| ≤ ‖w‖ := (PiLp.norm_apply_le w.1 j).trans (le_max_left _ _)
      rw [abs_mul, abs_of_pos (show 0 < (16 * D * s)⁻¹ by positivity)]
      calc _ = s⁻¹ * (D⁻¹ * |w.1 j|) := by field_simp
        _ ≤ _ := by gcongr
    fin_cases i
    · exact h1 0
    · exact h1 1
    · exact absurd rfl hi
  have hL2 : ∀ w, L w 2 = s⁻¹ * w.2 := fun w => rfl
  have hL : L (0, 1) = EuclideanSpace.single 2 s⁻¹ := by
    ext i
    fin_cases i <;> simp [L, steepCoordinates]
  let φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    (f.toOpenPartialHomeomorph.restrOpen (Metric.ball 0 ρ) Metric.isOpen_ball).symm.transHomeomorph
      L.toHomeomorph
  have hφs : ∀ y ∈ φ.source, ∃ p ∈ Metric.ball 0 ρ, f p = y := fun y hy =>
    ⟨_, hy.2, f.right_inv hy.1⟩
  have hfφ : ∀ p ∈ Metric.ball 0 ρ, f p ∈ φ.source ∧ φ (f p) = L p := fun p hp => by
    have h1 : f.toPartialEquiv.symm (f p) = p := f.left_inv (hρ' p hp).2
    exact ⟨⟨f.map_source (hρ' p hp).2, (congrArg (· ∈ Metric.ball 0 ρ) h1).mpr hp⟩, congrArg L h1⟩
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
    refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact L.contDiff.contMDiff.comp_contMDiffOn (f.contMDiffOn_invFun.mono fun y hy => hy.1)
    · exact f.contMDiffOn_toFun.comp L.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy.1
  have hφd : ∀ p ∈ Metric.ball 0 ρ, ∀ u : Plane × ℝ, mfderiv (𝓡 3) (𝓡 3) φ (f p)
      (mfderiv 𝓘(ℝ, Plane × ℝ) (𝓡 3) f p u) = L u := fun p hp u => by
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) φ (f p) :=
      ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_source.mem_nhds (hfφ p hp).1)).mdifferentiableAt (by simp)
    have h2 : φ ∘ f =ᶠ[𝓝 p] L :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq => (hfφ q hq).2
    have h3 := (mfderiv_comp p h1 (hfd p (hρ' p hp).2)).symm.trans (h2.mfderiv_eq.trans
      (mfderiv_eq_fderiv.trans L.fderiv))
    exact DFunLike.congr_fun h3 u
  refine ⟨φ, ⟨hφ, ⟨s⁻¹, by positivity, fun y hy => ?_⟩, fun y hy => ?_, fun y hy v hv u hu => ?_⟩,
    ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hφs y hy
    exact (congrArg (mfderiv (𝓡 3) (𝓡 3) φ (f p)) (hfX p (hρ' p hp).2).symm).trans
      ((hφd p hp (0, 1)).trans hL)
  · have h1 : L.symm y ∈ Metric.ball 0 ρ := by
      have h2 : L.symm y = (!₂[16 * D * s * y 0, 16 * D * s * y 1], s * y 2) := rfl
      have h3 : 0 < 16 * D * s := by positivity
      rw [mem_ball_zero_iff, h2, Prod.norm_def, max_lt_iff]
      constructor
      · rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hρ, Fin.sum_univ_two]
        have h4 : y 0 ^ 2 + y 1 ^ 2 ≤ 6 ^ 2 := by
          nlinarith [sq_le_sq' (abs_le.1 hy.1).1 (abs_le.1 hy.1).2,
            sq_le_sq' (abs_le.1 hy.2.1).1 (abs_le.1 hy.2.1).2]
        calc ‖16 * D * s * y 0‖ ^ 2 + ‖16 * D * s * y 1‖ ^ 2
            = (16 * D * s) ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
              rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
              ring
          _ ≤ (16 * D * s) ^ 2 * 6 ^ 2 := by gcongr
          _ = (16 * D * s * 6) ^ 2 := by ring
          _ < ρ ^ 2 := pow_lt_pow_left₀ hs1 (by positivity) two_ne_zero
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs]
        exact (mul_le_mul_of_nonneg_left hy.2.2 hs.le).trans_lt hs2
    exact ⟨(hρ' _ h1).2, h1⟩
  · obtain ⟨p, hp, rfl⟩ := hφs y hy
    obtain ⟨w, rfl⟩ : ∃ w : Plane × ℝ, mfderiv 𝓘(ℝ, Plane × ℝ) (𝓡 3) f p w = v :=
      ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ f
        (hρ' p hp).2).mfderivToContinuousLinearEquiv (by simp)).surjective v
    have h1 : s⁻¹ * (D⁻¹ * ‖w‖) ≤ u 2 := by
      rw [hu.trans (hφd p hp w), hL2]
      exact mul_le_mul_of_nonneg_left (hw p hp w hv) (by positivity)
    rw [hu.trans (hφd p hp w)] at h1 ⊢
    exact ⟨(hL0 w 0 (by decide)).trans h1, (hL0 w 1 (by decide)).trans h1⟩
  · exact hfx ▸ (hfφ 0 (Metric.mem_ball_self hρ)).1
  · rw [← hfx, (hfφ 0 (Metric.mem_ball_self hρ)).2, map_zero]

/-- **Steep charts.**  If `α` is positive on the smooth field `X` of a compact three-manifold, then
the inner parts of finitely many steep charts cover the manifold. -/
theorem exists_isSteepChart [CompactSpace M] [T2Space M] (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hXα : ∀ x, 0 < α x ![X x]) (hc : 0 < c) :
    ∃ (n : ℕ) (φ : Fin n → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))),
      (∀ i, IsSteepChart X α e c (φ i)) ∧ ∀ x, ∃ i, x ∈ (φ i).source ∧ ∀ j, |φ i x j| < 1 := by
  obtain ⟨Θ, hΘ, h0, hΘX, -⟩ := Manifold.exists_contMDiff_flow hX isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  choose φ hφ hx hφx using fun x => exists_isSteepChart_at he hi hΘ h0 hΘX hα hc (hXα x)
  obtain ⟨S, -, hS⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => (φ x).source ∩ φ x ⁻¹' ⋂ j, {y | |y j| < 1}) fun x _ => by
      refine ((φ x).isOpen_inter_preimage (isOpen_iInter_of_finite fun j =>
        isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨hx x, ?_⟩
      simp [hφx]
  refine ⟨S.card, fun i => φ (S.equivFin.symm i), fun i => hφ _, fun x => ?_⟩
  obtain ⟨y, hy, h1, h2⟩ := mem_iUnion₂.1 (hS (mem_univ x))
  exact ⟨S.equivFin ⟨y, hy⟩, by simpa using h1, by simpa using h2⟩

end FurtherProofs.TautFoliation
