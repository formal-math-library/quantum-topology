/-
The saddle surface, its orientation, and its parametrizations.
-/
import Canon.Lemmas.Knot.Cobordism.LevelChart
import Canon.Lemmas.Knot.Cobordism.SaddleProfile

/-!
# The saddle surface

The saddle is the surface `x₂ = 0`, `x₀² = γ x₁ t` of `ℝ³ × ℝ`, where `γ` is the profile
`Knot.saddleProfile`.  It is the zero set, in the plane `x₂ = 0`, of the function
`G (p, q, t) = p² - γ q t`, whose derivative vanishes at no point of the surface; so every
point of the surface lies in the graph of one coordinate over the two others.

The surface is oriented by a pair of fields of forms: near the point `(0, 0, 0, 1 / 2)`, where
the two branches of the level curve cross, the pair `(dx₀, dx₁)`; elsewhere the pair of a collar,
(inner product with a positive multiple of the field `(∂γ/∂q, 2 x₀, 0)`, which is tangent to the
level curves, height form).

## Main definitions

* `Knot.saddleCarrier`: the saddle surface.
* `Knot.saddleCoframe c`: the pair of fields of forms, for a positive function `c`.
* `Knot.exists_isPositiveChart_saddleCarrier`: every point of the surface lies in a positive
  parametrization.
-/

open scoped ContDiff Topology

noncomputable section

namespace Knot

/-! ### The plane `x₂ = 0` of `ℝ³ × ℝ` -/

/-- The linear map `(p, q, t) ↦ ((p, q, 0), t)`. -/
def saddlePlaneIncl : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The linear map `(x, t) ↦ (x₀, x₁, t)`. -/
def saddlePlaneCoord : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  ((EuclideanSpace.proj (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).prod
    (((EuclideanSpace.proj (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))

theorem saddlePlaneCoord_apply (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    saddlePlaneCoord x = (x.1 0, x.1 1, x.2) := rfl

@[simp] theorem saddlePlaneIncl_fst_zero (P : ℝ × ℝ × ℝ) : (saddlePlaneIncl P).1 0 = P.1 := by
  simp [saddlePlaneIncl]

@[simp] theorem saddlePlaneIncl_fst_one (P : ℝ × ℝ × ℝ) : (saddlePlaneIncl P).1 1 = P.2.1 := by
  simp [saddlePlaneIncl]

@[simp] theorem saddlePlaneIncl_fst_two (P : ℝ × ℝ × ℝ) : (saddlePlaneIncl P).1 2 = 0 := by
  simp [saddlePlaneIncl]

@[simp] theorem saddlePlaneIncl_snd (P : ℝ × ℝ × ℝ) : (saddlePlaneIncl P).2 = P.2.2 := rfl

theorem saddlePlaneCoord_saddlePlaneIncl (P : ℝ × ℝ × ℝ) :
    saddlePlaneCoord (saddlePlaneIncl P) = P := by
  rw [saddlePlaneCoord_apply]
  simp

theorem saddlePlaneIncl_saddlePlaneCoord {x : EuclideanSpace ℝ (Fin 3) × ℝ} (h : x.1 2 = 0) :
    saddlePlaneIncl (saddlePlaneCoord x) = x := by
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i
  · simp [saddlePlaneCoord_apply]
  · simp [saddlePlaneCoord_apply]
  · simp [h]

theorem saddlePlaneIncl_saddlePlaneCoord_iff (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    saddlePlaneIncl (saddlePlaneCoord x) = x ↔ x.1 2 = 0 :=
  ⟨fun h => by rw [← h]; simp, saddlePlaneIncl_saddlePlaneCoord⟩

/-! ### The function of the saddle -/

/-- The derivative of the profile in `q`. -/
def saddleProfileQ (q t : ℝ) : ℝ := deriv (fun q' => saddleProfile q' t) q

/-- The derivative of the profile in the time. -/
def saddleProfileT (q t : ℝ) : ℝ := deriv (fun t' => saddleProfile q t') t

theorem saddleProfileQ_eq_fderiv (q t : ℝ) :
    saddleProfileQ q t = fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) (q, t) (1, 0) := by
  have hg : HasFDerivAt (fun x : ℝ × ℝ => saddleProfile x.1 x.2)
      (fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) (q, t)) (q, t) :=
    (contDiff_saddleProfile.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc : HasDerivAt (fun q' : ℝ => (q', t)) ((1 : ℝ), (0 : ℝ)) q :=
    (hasDerivAt_id' q).prodMk (hasDerivAt_const q t)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun q' : ℝ => (q', t)) q hg hc).deriv

theorem saddleProfileT_eq_fderiv (q t : ℝ) :
    saddleProfileT q t = fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) (q, t) (0, 1) := by
  have hg : HasFDerivAt (fun x : ℝ × ℝ => saddleProfile x.1 x.2)
      (fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) (q, t)) (q, t) :=
    (contDiff_saddleProfile.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc : HasDerivAt (fun t' : ℝ => (q, t')) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t q).prodMk (hasDerivAt_id' t)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun t' : ℝ => (q, t')) t hg hc).deriv

theorem continuous_saddleProfileQ : Continuous fun x : ℝ × ℝ => saddleProfileQ x.1 x.2 := by
  have h : (fun x : ℝ × ℝ => saddleProfileQ x.1 x.2) = fun x : ℝ × ℝ =>
      fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) x (1, 0) :=
    funext fun x => saddleProfileQ_eq_fderiv x.1 x.2
  rw [h]
  exact (contDiff_saddleProfile.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The function `G (p, q, t) = p² - γ q t`, whose zero set in the plane `x₂ = 0` is the
saddle. -/
def saddleFun (P : ℝ × ℝ × ℝ) : ℝ := P.1 ^ 2 - saddleProfile P.2.1 P.2.2

theorem contDiff_saddleFun : ContDiff ℝ ∞ saddleFun := by
  unfold saddleFun
  have h : ContDiff ℝ ∞ fun P : ℝ × ℝ × ℝ => saddleProfile P.2.1 P.2.2 :=
    contDiff_saddleProfile.comp contDiff_snd
  fun_prop

/-- The derivative of the function of the saddle. -/
theorem fderiv_saddleFun (P v : ℝ × ℝ × ℝ) :
    fderiv ℝ saddleFun P v = 2 * P.1 * v.1 - saddleProfileQ P.2.1 P.2.2 * v.2.1 -
      saddleProfileT P.2.1 P.2.2 * v.2.2 := by
  have hg : HasFDerivAt (fun x : ℝ × ℝ => saddleProfile x.1 x.2)
      (fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) P.2) P.2 :=
    (contDiff_saddleProfile.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.1 ^ 2)
      ((2 * P.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) P := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := P)).pow 2
    simpa using this
  have h2 : HasFDerivAt (fun P : ℝ × ℝ × ℝ => saddleProfile P.2.1 P.2.2)
      ((fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) P.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P :=
    HasFDerivAt.comp (f := fun P : ℝ × ℝ × ℝ => P.2) P hg hasFDerivAt_snd
  have h3 : HasFDerivAt saddleFun ((2 * P.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      (fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) P.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P := h1.sub h2
  rw [h3.fderiv]
  have hv : v.2 = v.2.1 • ((1 : ℝ), (0 : ℝ)) + v.2.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hlin : fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) P.2 v.2 =
      v.2.1 * saddleProfileQ P.2.1 P.2.2 + v.2.2 * saddleProfileT P.2.1 P.2.2 := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, saddleProfileQ_eq_fderiv, saddleProfileT_eq_fderiv]
    rfl
  show 2 * P.1 * v.1 - fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) P.2 v.2 = _
  rw [hlin]
  ring

/-! ### The surface and its orientation -/

/-- The saddle: the points `(x, t)` with `x₂ = 0` and `x₀² = γ x₁ t`. -/
def saddleCarrier : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {x | x.1 2 = 0 ∧ x.1 0 ^ 2 = saddleProfile (x.1 1) x.2}

theorem mem_saddleCarrier_iff (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    x ∈ saddleCarrier ↔
      saddlePlaneIncl (saddlePlaneCoord x) = x ∧ saddleFun (saddlePlaneCoord x) = 0 := by
  rw [saddlePlaneIncl_saddlePlaneCoord_iff, saddlePlaneCoord_apply]
  show _ ∧ _ ↔ _ ∧ x.1 0 ^ 2 - saddleProfile (x.1 1) x.2 = 0
  rw [sub_eq_zero]

/-- The neighbourhood of the crossing point of the saddle on which the surface is oriented by the
pair `(dx₀, dx₁)`. -/
def saddleNbhd : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {x | |x.1 0| < 1 / 16 ∧ |x.1 1| < 1 / 16 ∧ |x.2 - 1 / 2| < 1 / 16}

theorem isOpen_saddleNbhd : IsOpen saddleNbhd := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst
  exact (isOpen_lt h0.abs continuous_const).inter ((isOpen_lt h1.abs continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const))

/-- The field `(∂γ/∂q, 2 x₀, 0)`, tangent to the level curves of the saddle. -/
def saddleField (x : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[saddleProfileQ (x.1 1) x.2, 2 * x.1 0, 0]

/-- The pair of fields of forms that orients the saddle, for a positive function `c`: the pair
`(dx₀, dx₁)` near the crossing point, and elsewhere the pair of a collar for `c` times the field
tangent to the level curves. -/
def saddleCoframe (c : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) := by
  classical
  exact if x ∈ saddleNbhd then
    ((EuclideanSpace.proj (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ),
      (EuclideanSpace.proj (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
  else collarCoframe (c x • saddleField x)

theorem wedge_saddleCoframe_of_mem (c : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ saddleNbhd) (u v : ℝ × ℝ × ℝ) :
    wedge (saddleCoframe c x) (saddlePlaneIncl u) (saddlePlaneIncl v) =
      v.2.1 * u.1 - u.2.1 * v.1 := by
  rw [saddleCoframe, if_pos hx, wedge_apply]
  simp
  ring

theorem wedge_saddleCoframe_of_notMem (c : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∉ saddleNbhd) (u v : ℝ × ℝ × ℝ) :
    wedge (saddleCoframe c x) (saddlePlaneIncl u) (saddlePlaneIncl v) =
      c x * (v.2.2 * (saddleProfileQ (x.1 1) x.2 * u.1 + 2 * x.1 0 * u.2.1) -
        u.2.2 * (saddleProfileQ (x.1 1) x.2 * v.1 + 2 * x.1 0 * v.2.1)) := by
  rw [saddleCoframe, if_neg hx, wedge_apply, collarCoframe_eq]
  simp only [ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', innerSL_apply_apply, saddlePlaneIncl_snd, real_inner_smul_left]
  have hin : ∀ w : ℝ × ℝ × ℝ, inner ℝ (saddleField x) (saddlePlaneIncl w).1 =
      saddleProfileQ (x.1 1) x.2 * w.1 + 2 * x.1 0 * w.2.1 := by
    intro w
    rw [saddleField, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [hin, hin]
  ring

/-! ### Parametrizations -/

/-- A point of the saddle at which the derivative of the function of the saddle along the first
of three coordinates `σ (a, b, c) = (p, q, t)` does not vanish lies in a positive
parametrization, the graph of the first coordinate over the two others taken in the order
`(c, b)`, as soon as the pair of forms is positive on the tangent vectors of such graphs near the
point. -/
theorem exists_isPositiveChart_of_arrangement (c : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (σ τ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (hτσ : ∀ P, τ (σ P) = P) (hστ : ∀ P, σ (τ P) = P)
    {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ saddleCarrier)
    (hd : fderiv ℝ saddleFun (saddlePlaneCoord x) (σ (1, 0, 0)) ≠ 0)
    {W₀ : Set (ℝ × ℝ × ℝ)} (hW₀ : IsOpen W₀) (hxW₀ : saddlePlaneCoord x ∈ W₀)
    (hpos : ∀ Q ∈ W₀, saddleFun Q = 0 → ∀ ψb ψc : ℝ,
      fderiv ℝ saddleFun Q (σ (ψb, 1, 0)) = 0 → fderiv ℝ saddleFun Q (σ (ψc, 0, 1)) = 0 →
      0 < wedge (saddleCoframe c (saddlePlaneIncl Q)) (saddlePlaneIncl (σ (ψc, 0, 1)))
        (saddlePlaneIncl (σ (ψb, 1, 0)))) :
    ∃ V φ, IsPositiveChart saddleCarrier (saddleCoframe c) V φ ∧ x ∈ φ '' V := by
  obtain ⟨hx1, hx2⟩ := (mem_saddleCarrier_iff x).1 hx
  set H : ℝ × ℝ × ℝ → ℝ := fun P => saddleFun (σ P) with hHdef
  have hH : ContDiff ℝ ∞ H := contDiff_saddleFun.comp σ.contDiff
  have hfd : ∀ P v, fderiv ℝ H P v = fderiv ℝ saddleFun (σ P) (σ v) := by
    intro P v
    have h1 : HasFDerivAt saddleFun (fderiv ℝ saddleFun (σ P)) (σ P) :=
      (contDiff_saddleFun.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt H ((fderiv ℝ saddleFun (σ P)).comp σ) P :=
      HasFDerivAt.comp (f := fun P => σ P) P h1 σ.hasFDerivAt
    rw [h2.fderiv]
    rfl
  set P₀ : ℝ × ℝ × ℝ := τ (saddlePlaneCoord x) with hP₀def
  have hσP₀ : σ P₀ = saddlePlaneCoord x := hστ _
  have h0 : H P₀ = 0 := by
    show saddleFun (σ P₀) = 0
    rw [hσP₀]
    exact hx2
  have hd' : fderiv ℝ H P₀ (1, 0, 0) ≠ 0 := by
    rw [hfd, hσP₀]
    exact hd
  obtain ⟨W, V, ψ, hWo, hWsub, hVo, hP₀V, hψ₀, hψ, hg, hz⟩ :=
    exists_graph_of_fderiv_ne_zero hH h0 hd' (hW₀.preimage σ.continuous)
      (show σ P₀ ∈ W₀ by rw [hσP₀]; exact hxW₀)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := graph_chart (saddlePlaneIncl.comp σ) (τ.comp saddlePlaneCoord)
    (fun P => by
      show τ (saddlePlaneCoord (saddlePlaneIncl (σ P))) = P
      rw [saddlePlaneCoord_saddlePlaneIncl, hτσ])
    (S := saddleCarrier) (H := H)
    (fun y => by
      rw [mem_saddleCarrier_iff]
      show _ ↔ saddlePlaneIncl (σ (τ (saddlePlaneCoord y))) = y ∧
        saddleFun (σ (τ (saddlePlaneCoord y))) = 0
      rw [hστ])
    hWo hVo hψ hg hz
  refine ⟨Prod.swap ⁻¹' V, (fun bc => (saddlePlaneIncl.comp σ) (ψ bc, bc)) ∘ Prod.swap,
    isPositiveChart_comp_swap hVo hc1 hc2 hc3 fun bc hbc => ?_, P₀.2.swap, hP₀V, ?_⟩
  · rw [hc4 bc hbc, hc4 bc hbc]
    have hg' := hg bc hbc
    have t1 := fderiv_graph_eq_zero hH hVo hψ (fun bc hbc => (hg bc hbc).2) hbc (1, 0)
    have t2 := fderiv_graph_eq_zero hH hVo hψ (fun bc hbc => (hg bc hbc).2) hbc (0, 1)
    rw [hfd] at t1 t2
    exact hpos (σ (ψ bc, bc)) (hWsub hg'.1) hg'.2 _ _ t1 t2
  · show saddlePlaneIncl (σ (ψ P₀.2, P₀.2)) = x
    rw [hψ₀]
    show saddlePlaneIncl (σ P₀) = x
    rw [hσP₀]
    exact hx1

/-- The coordinates `(a, b, c) ↦ (p, q, t) = (a, c, b)`. -/
def permACB : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The coordinates `(a, b, c) ↦ (p, q, t) = (c, a, b)`. -/
def permCAB : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The coordinates `(p, q, t) ↦ (a, b, c) = (q, t, p)`, inverse to `permCAB`. -/
def permBCA : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))

/-- The coordinates `(a, b, c) ↦ (p, q, t) = (b, a, c)`. -/
def permBAC : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The coordinates `(a, b, c) ↦ (p, q, t) = (c, b, a)`. -/
def permCBA : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))

/-- Near the crossing point the derivative of the profile in the time is negative. -/
theorem saddleProfileT_neg {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ saddleNbhd) :
    saddleProfileT (x.1 1) x.2 < 0 := by
  obtain ⟨-, h1, h2⟩ := hx
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
  have hq : (x.1 1) ^ 2 ≤ 1 / 4 := by nlinarith
  rw [saddleProfileT, (hasDerivAt_saddleProfile_snd (x.1 1) (t := x.2) (by linarith)
    (by linarith)).deriv, saddleBump_of_sq_le hq]
  have : 0 < (4 - x.1 1 ^ 2) / 16 * (8 / 15 * 1 * (1 - x.1 1 ^ 2)) :=
    mul_pos (by nlinarith) (mul_pos (by norm_num) (by nlinarith))
  linarith

/-- Every point of the saddle lies in a positive parametrization. -/
theorem exists_isPositiveChart_saddleCarrier (c : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (hc : ∀ x, 0 < c x) {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ saddleCarrier) :
    ∃ V φ, IsPositiveChart saddleCarrier (saddleCoframe c) V φ ∧ x ∈ φ '' V := by
  have hcoord0 : Continuous fun Q : ℝ × ℝ × ℝ => Q.1 := continuous_fst
  have hQc : Continuous fun Q : ℝ × ℝ × ℝ => saddleProfileQ Q.2.1 Q.2.2 :=
    continuous_saddleProfileQ.comp continuous_snd
  have hx0 : x.1 0 ^ 2 = saddleProfile (x.1 1) x.2 := hx.2
  -- the sign of the pair of forms on a pair of vectors tangent to the surface
  have key : ∀ Q : ℝ × ℝ × ℝ, ∀ u v : ℝ × ℝ × ℝ,
      (saddlePlaneIncl Q ∉ saddleNbhd →
        0 < u.2.2 * (saddleProfileQ Q.2.1 Q.2.2 * v.1 + 2 * Q.1 * v.2.1) -
        v.2.2 * (saddleProfileQ Q.2.1 Q.2.2 * u.1 + 2 * Q.1 * u.2.1)) →
      (saddlePlaneIncl Q ∈ saddleNbhd → 0 < u.2.1 * v.1 - v.2.1 * u.1) →
      0 < wedge (saddleCoframe c (saddlePlaneIncl Q)) (saddlePlaneIncl v) (saddlePlaneIncl u) := by
    intro Q u v h1 h2
    by_cases hN : saddlePlaneIncl Q ∈ saddleNbhd
    · rw [wedge_saddleCoframe_of_mem c hN]
      exact h2 hN
    · rw [wedge_saddleCoframe_of_notMem c hN]
      have := h1 hN
      simp only [saddlePlaneIncl_fst_one, saddlePlaneIncl_snd, saddlePlaneIncl_fst_zero]
      exact mul_pos (hc _) this
  have hT : ∀ Q : ℝ × ℝ × ℝ, saddlePlaneIncl Q ∈ saddleNbhd → saddleProfileT Q.2.1 Q.2.2 < 0 := by
    intro Q hQ
    have := saddleProfileT_neg hQ
    simpa using this
  rcases lt_trichotomy (x.1 0) 0 with hp | hp | hp
  · -- the graph of `p` over `(q, t)`, where `p < 0`
    refine exists_isPositiveChart_of_arrangement c (ContinuousLinearMap.id ℝ _)
      (ContinuousLinearMap.id ℝ _) (fun _ => rfl) (fun _ => rfl) hx ?_
      (W₀ := {Q | Q.1 < 0}) (isOpen_lt hcoord0 continuous_const) hp ?_
    · rw [fderiv_saddleFun]
      show 2 * x.1 0 * 1 - _ * 0 - _ * 0 ≠ 0
      have : 2 * x.1 0 * 1 -
          saddleProfileQ (saddlePlaneCoord x).2.1 (saddlePlaneCoord x).2.2 * 0 -
          saddleProfileT (saddlePlaneCoord x).2.1 (saddlePlaneCoord x).2.2 * 0 = 2 * x.1 0 := by
        ring
      rw [this]
      exact mul_ne_zero two_ne_zero hp.ne
    · intro Q hQ hQ0 ψb ψc t1 t2
      rw [fderiv_saddleFun] at t1 t2
      have hQ' : Q.1 < 0 := hQ
      have e1 : 2 * Q.1 * ψb = saddleProfileQ Q.2.1 Q.2.2 := by
        have : 2 * Q.1 * ψb - saddleProfileQ Q.2.1 Q.2.2 * 1 - saddleProfileT Q.2.1 Q.2.2 * 0 = 0 :=
          t1
        linarith
      have e2 : 2 * Q.1 * ψc = saddleProfileT Q.2.1 Q.2.2 := by
        have : 2 * Q.1 * ψc - saddleProfileQ Q.2.1 Q.2.2 * 0 - saddleProfileT Q.2.1 Q.2.2 * 1 = 0 :=
          t2
        linarith
      refine key Q _ _ (fun _ => ?_) (fun hN => ?_)
      · show 0 < 0 * (saddleProfileQ Q.2.1 Q.2.2 * ψc + 2 * Q.1 * 0) -
          1 * (saddleProfileQ Q.2.1 Q.2.2 * ψb + 2 * Q.1 * 1)
        rw [← e1]
        nlinarith [sq_nonneg ψb]
      · show 0 < 1 * ψc - 0 * ψb
        have hT' := hT Q hN
        rw [← e2] at hT'
        nlinarith
  · -- the points with `p = 0`
    have hγ0 : saddleProfile (x.1 1) x.2 = 0 := by
      rw [← hx0, hp]
      norm_num
    rcases lt_trichotomy (saddleProfileQ (x.1 1) x.2) 0 with hq | hq | hq
    · -- the graph of `q` over `(p, t)`, where `∂γ/∂q < 0`
      refine exists_isPositiveChart_of_arrangement c permBAC permBAC (fun _ => rfl)
        (fun _ => rfl) hx ?_ (W₀ := {Q | saddleProfileQ Q.2.1 Q.2.2 < 0})
        (isOpen_lt hQc continuous_const) hq ?_
      · rw [fderiv_saddleFun]
        show 2 * x.1 0 * 0 - saddleProfileQ (x.1 1) x.2 * 1 - _ * 0 ≠ 0
        have : 2 * x.1 0 * 0 - saddleProfileQ (x.1 1) x.2 * 1 -
            saddleProfileT (saddlePlaneCoord x).2.1 (saddlePlaneCoord x).2.2 * 0 =
            -saddleProfileQ (x.1 1) x.2 := by ring
        rw [this]
        exact neg_ne_zero.2 hq.ne
      · intro Q hQ hQ0 ψb ψc t1 t2
        rw [fderiv_saddleFun] at t1 t2
        have hQ' : saddleProfileQ Q.2.1 Q.2.2 < 0 := hQ
        have e1 : 2 * Q.1 = saddleProfileQ Q.2.1 Q.2.2 * ψb := by
          have : 2 * Q.1 * 1 - saddleProfileQ Q.2.1 Q.2.2 * ψb -
              saddleProfileT Q.2.1 Q.2.2 * 0 = 0 := t1
          linarith
        have e2 : saddleProfileQ Q.2.1 Q.2.2 * ψc = -saddleProfileT Q.2.1 Q.2.2 := by
          have : 2 * Q.1 * 0 - saddleProfileQ Q.2.1 Q.2.2 * ψc -
              saddleProfileT Q.2.1 Q.2.2 * 1 = 0 := t2
          linarith
        refine key Q _ _ (fun _ => ?_) (fun hN => ?_)
        · show 0 < 0 * (saddleProfileQ Q.2.1 Q.2.2 * 0 + 2 * Q.1 * ψc) -
            1 * (saddleProfileQ Q.2.1 Q.2.2 * 1 + 2 * Q.1 * ψb)
          rw [e1]
          nlinarith [sq_nonneg ψb]
        · show 0 < ψb * 0 - ψc * 1
          have hT' := hT Q hN
          nlinarith
    · -- the crossing point: the graph of `t` over `(q, p)`
      obtain ⟨hq0, ht0⟩ := saddleProfile_regular hγ0 hq
      have hxN : x ∈ saddleNbhd := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hp]
          norm_num
        · rw [hq0]
          norm_num
        · rw [ht0]
          norm_num
      refine exists_isPositiveChart_of_arrangement c permCBA permCBA (fun _ => rfl)
        (fun _ => rfl) hx ?_ (W₀ := saddlePlaneIncl ⁻¹' saddleNbhd)
        (isOpen_saddleNbhd.preimage saddlePlaneIncl.continuous) ?_ ?_
      · rw [fderiv_saddleFun]
        show 2 * x.1 0 * 0 - _ * 0 - saddleProfileT (x.1 1) x.2 * 1 ≠ 0
        have : 2 * x.1 0 * 0 -
            saddleProfileQ (saddlePlaneCoord x).2.1 (saddlePlaneCoord x).2.2 * 0 -
            saddleProfileT (x.1 1) x.2 * 1 = -saddleProfileT (x.1 1) x.2 := by ring
        rw [this]
        exact neg_ne_zero.2 (saddleProfileT_neg hxN).ne
      · show saddlePlaneIncl (saddlePlaneCoord x) ∈ saddleNbhd
        rw [saddlePlaneIncl_saddlePlaneCoord hx.1]
        exact hxN
      · intro Q hQ hQ0 ψb ψc t1 t2
        refine key Q _ _ (fun h => absurd hQ h) (fun _ => ?_)
        show 0 < (1 : ℝ) * 1 - 0 * 0
        norm_num
    · -- the graph of `q` over `(t, p)`, where `∂γ/∂q > 0`
      refine exists_isPositiveChart_of_arrangement c permCAB permBCA (fun _ => rfl)
        (fun _ => rfl) hx ?_ (W₀ := {Q | 0 < saddleProfileQ Q.2.1 Q.2.2})
        (isOpen_lt continuous_const hQc) hq ?_
      · rw [fderiv_saddleFun]
        show 2 * x.1 0 * 0 - saddleProfileQ (x.1 1) x.2 * 1 - _ * 0 ≠ 0
        have : 2 * x.1 0 * 0 - saddleProfileQ (x.1 1) x.2 * 1 -
            saddleProfileT (saddlePlaneCoord x).2.1 (saddlePlaneCoord x).2.2 * 0 =
            -saddleProfileQ (x.1 1) x.2 := by ring
        rw [this]
        exact neg_ne_zero.2 hq.ne'
      · intro Q hQ hQ0 ψb ψc t1 t2
        rw [fderiv_saddleFun] at t1 t2
        have hQ' : 0 < saddleProfileQ Q.2.1 Q.2.2 := hQ
        have e1 : saddleProfileQ Q.2.1 Q.2.2 * ψb = -saddleProfileT Q.2.1 Q.2.2 := by
          have : 2 * Q.1 * 0 - saddleProfileQ Q.2.1 Q.2.2 * ψb -
              saddleProfileT Q.2.1 Q.2.2 * 1 = 0 := t1
          linarith
        have e2 : 2 * Q.1 = saddleProfileQ Q.2.1 Q.2.2 * ψc := by
          have : 2 * Q.1 * 1 - saddleProfileQ Q.2.1 Q.2.2 * ψc -
              saddleProfileT Q.2.1 Q.2.2 * 0 = 0 := t2
          linarith
        refine key Q _ _ (fun _ => ?_) (fun hN => ?_)
        · show 0 < 1 * (saddleProfileQ Q.2.1 Q.2.2 * 1 + 2 * Q.1 * ψc) -
            0 * (saddleProfileQ Q.2.1 Q.2.2 * 0 + 2 * Q.1 * ψb)
          rw [e2]
          nlinarith [sq_nonneg ψc]
        · show 0 < ψb * 1 - ψc * 0
          have hT' := hT Q hN
          nlinarith
  · -- the graph of `p` over `(t, q)`, where `p > 0`
    refine exists_isPositiveChart_of_arrangement c permACB permACB (fun _ => rfl)
      (fun _ => rfl) hx ?_ (W₀ := {Q | 0 < Q.1}) (isOpen_lt continuous_const hcoord0) hp ?_
    · rw [fderiv_saddleFun]
      show 2 * x.1 0 * 1 - _ * 0 - _ * 0 ≠ 0
      have : 2 * x.1 0 * 1 -
          saddleProfileQ (saddlePlaneCoord x).2.1 (saddlePlaneCoord x).2.2 * 0 -
          saddleProfileT (saddlePlaneCoord x).2.1 (saddlePlaneCoord x).2.2 * 0 = 2 * x.1 0 := by
        ring
      rw [this]
      exact mul_ne_zero two_ne_zero hp.ne'
    · intro Q hQ hQ0 ψb ψc t1 t2
      rw [fderiv_saddleFun] at t1 t2
      have hQ' : 0 < Q.1 := hQ
      have e1 : 2 * Q.1 * ψb = saddleProfileT Q.2.1 Q.2.2 := by
        have : 2 * Q.1 * ψb - saddleProfileQ Q.2.1 Q.2.2 * 0 - saddleProfileT Q.2.1 Q.2.2 * 1 = 0 :=
          t1
        linarith
      have e2 : 2 * Q.1 * ψc = saddleProfileQ Q.2.1 Q.2.2 := by
        have : 2 * Q.1 * ψc - saddleProfileQ Q.2.1 Q.2.2 * 1 - saddleProfileT Q.2.1 Q.2.2 * 0 = 0 :=
          t2
        linarith
      refine key Q _ _ (fun _ => ?_) (fun hN => ?_)
      · show 0 < 1 * (saddleProfileQ Q.2.1 Q.2.2 * ψc + 2 * Q.1 * 1) -
          0 * (saddleProfileQ Q.2.1 Q.2.2 * ψb + 2 * Q.1 * 0)
        rw [← e2]
        nlinarith [sq_nonneg ψc]
      · show 0 < 0 * ψc - 1 * ψb
        have hT' := hT Q hN
        rw [← e1] at hT'
        nlinarith

end Knot
