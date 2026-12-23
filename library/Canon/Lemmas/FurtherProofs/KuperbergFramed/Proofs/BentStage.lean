/-
The scalars of a stage which is stabilised by a bend.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentDiagram.Diagram
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ConstantFrame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StabilisedScalar
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StageValue
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink

/-!
# Scalars of bent stages

A stage keeps its scalars when its surface is bent in a chart off its circles and its marked point.
The framing is made constant in the chart, and then the two new circles give the factor one.

## Main results

* `FurtherProofs.KuperbergFramed.IsStageValue.bendStep`: the move of stages.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold Metric FloerAnalysis
  FloerAnalysis.MOV
open Canon.BirthModel (Space flat height)
open scoped Manifold ContDiff Topology

universe v u

namespace FurtherProofs.KuperbergFramed

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {f : M → ℝ} {ψ : OpenPartialHomeomorph M Space}

/-- A function without critical zeros which is negative where the surface of a bend is below has
the signs of this surface. -/
theorem sign_eq_flat (hf : Continuous f) (hr : ∀ p, f p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p ≠ 0)
    (h : ∀ x ∈ ψ.source, f x < 0 ↔ flat 1 (-1) (ψ x) < 0) {x : M} (hx : x ∈ ψ.source) :
    SignType.sign (f x) = SignType.sign (flat 1 (-1) (ψ x)) := by
  have hs := ψ.open_source.mem_nhds hx
  rcases lt_or_ge (f x) 0 with h1 | h1
  · rw [sign_neg h1, sign_neg ((h x hx).1 h1)]
  have h2 : 0 ≤ flat 1 (-1) (ψ x) := not_lt.1 fun h2 => h1.not_gt ((h x hx).2 h2)
  have hc : Continuous (flat 1 (-1)) := (Canon.BirthModel.contDiff_flat 1 (-1)).continuous
  rcases h1.eq_or_lt with h3 | h3 <;> rcases h2.eq_or_lt with h4 | h4
  · rw [← h3, ← h4]
  · refine absurd (IsLocalMin.mfderiv_eq_zero ?_) (hr x h3.symm)
    filter_upwards [hs, (hc.continuousAt.comp (ψ.continuousAt hx)).eventually_const_lt h4]
      with y hy hy4
    rw [← h3]
    exact not_lt.1 fun hy0 => lt_asymm hy4 ((h y hy).1 hy0)
  · set y := ψ x
    have hy := ψ.map_source hx
    have h5 : ∀ᶠ q in 𝓝 y, 0 ≤ flat 1 (-1) q := by
      filter_upwards [ψ.open_target.eventually_mem hy,
        (hf.continuousAt.comp (ψ.continuousAt_symm hy)).eventually_const_lt
          (show 0 < f (ψ.symm (ψ x)) by rwa [ψ.left_inv hx])] with q hq hq0
      have h6 := h _ (ψ.map_target hq)
      rw [ψ.right_inv hq] at h6
      exact not_lt.1 fun h7 => lt_asymm hq0 (h6.2 h7)
    have h6 : Tendsto (fun t : ℝ => y + t • (EuclideanSpace.single 0 1 : Space)) (𝓝 0) (𝓝 y) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h7 : HasDerivAt (fun t : ℝ => flat 1 (-1) (y + t • (EuclideanSpace.single 0 1 : Space)))
        (y 0 ^ 2 + 1) 0 := by
      have h8 : HasDerivAt (fun t : ℝ => (y 0 + t) ^ 3 / 3 + (y 0 + t) + (y 1 ^ 2 - y 2 ^ 2))
          (y 0 ^ 2 + 1) 0 := by
        have h9 := (hasDerivAt_id (0 : ℝ)).const_add (y 0)
        refine ((((h9.pow 3).div_const 3).add h9).add_const _).congr_deriv ?_
        simp
      refine h8.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp [flat]
      ring
    have h8 :
        IsLocalMin (fun t : ℝ => flat 1 (-1) (y + t • (EuclideanSpace.single 0 1 : Space))) 0 :=
      (h6.eventually h5).mono fun t ht => by
        simpa [← h4] using ht
    have h9 := h8.hasDerivAt_eq_zero h7
    nlinarith [sq_nonneg (y 0)]
  · rw [sign_pos h3, sign_pos h4]

end Chart

/-- A local diffeomorphism preserves the orientation after a reflection of the second coordinate, if
it does not preserve it itself. -/
private theorem exists_reflection_preservesAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {ψ : Space → M}
    (hψ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ 0) : ∃ (s : ℝ) (S : Space ≃ₗᵢ[ℝ] Space), s ^ 2 = 1 ∧
      (∀ v, S v 0 = v 0 ∧ S v 1 = s * v 1 ∧ S v 2 = v 2) ∧
        (Manifold.Orientation.euclidean 3).PreservesAt o (ψ ∘ S) 0 := by
  rcases Manifold.Orientation.preservesAt_or_neg (.euclidean 3) o
    (hψ.mfderivToContinuousLinearEquiv (by simp)).bijective with h1 | h1
  · exact ⟨1, .refl ℝ _, by simp, fun v => by simp, h1⟩
  · let R := (Submodule.span ℝ {(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection
    have hR : R 0 = 0 := map_zero R
    refine ⟨-1, R, by simp, fun v => ?_, ?_⟩
    · simp [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      rw [EuclideanSpace.inner_single_left, map_one]
      ring
    · exact (Manifold.Orientation.preservesAt_neg_left_iff.2 (by rwa [hR])).comp
        (Manifold.Orientation.euclidean_reverses_reflection (EuclideanSpace.single 1 1) (by simp) 0)
        (by rw [hR]; exact hψ.mdifferentiableAt (by simp))
        (R.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt)

section Reflection

variable {s : ℝ} (hs : s ^ 2 = 1) {S : Space ≃ₗᵢ[ℝ] Space}
  (hS : ∀ v, S v 0 = v 0 ∧ S v 1 = s * v 1 ∧ S v 2 = v 2)
include hs hS

/-- A reflection of the second coordinate keeps the functions of a bend. -/
private theorem height_reflection (v : Space) :
    height 1 (-1) 0 (S v) = height 1 (-1) 0 v ∧ flat 1 (-1) (S v) = flat 1 (-1) v := by
  have h1 : (s * v 1) ^ 2 = v 1 ^ 2 := by rw [mul_pow, hs, one_mul]
  simp only [height, flat, Canon.BirthModel.coeff, Canon.BirthModel.cutoff, S.norm_map, hS, h1,
    and_self]

/-- A reflection of the second coordinate keeps the ovals. -/
private theorem image_ovalLoop {i : Fin 3} {σ : ℝ} (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) :
    S '' range (BendLevel.ovalLoop σ i) = range (BendLevel.ovalLoop σ i) := by
  have hSS (v) : S (S v) = v := by
    ext j
    fin_cases j
    · exact (hS _).1.trans (hS v).1
    · show S (S v) 1 = v 1
      rw [(hS _).2.1, (hS v).2.1]
      linear_combination v 1 * hs
    · exact (hS _).2.2.trans (hS v).2.2
  have key : S '' range (BendLevel.ovalLoop σ i) ⊆ range (BendLevel.ovalLoop σ i) := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := BendLevel.ovalLoop_spec h u
    refine BendLevel.mem_range_ovalLoop h ?_ (fun j hj0 hji => ?_) ?_
    · rw [(height_reflection hs hS _).1, h1]
    · fin_cases j
      · exact (hj0 rfl).elim
      · exact (hS _).2.1.trans (by rw [h3 1 hj0 hji, mul_zero])
      · exact (hS _).2.2.trans (h3 2 hj0 hji)
    · rwa [(hS _).1]
  exact key.antisymm fun v hv => ⟨S v, key ⟨v, hv, rfl⟩, hSS v⟩

end Reflection

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H L : C} [HopfObj H] {P : TypedIntegrals H L} {z : End (𝟙_ C)}

section Bend

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h h' : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {ψ : OpenPartialHomeomorph M Space}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The signs of the function of a bent surface in the whole chart. -/
theorem IsBentSurface.sign_eq_height (hb : IsBentSurface h h' ψ)
    (hh : ∀ x ∈ ψ.source, SignType.sign (h x) = SignType.sign (flat 1 (-1) (ψ x))) {x : M}
    (hx : x ∈ ψ.source) : SignType.sign (h' x) = SignType.sign (height 1 (-1) 0 (ψ x)) := by
  rcases le_or_gt ‖ψ x‖ 128 with h1 | h1
  · have h2 := hb.sign_bent (ψ x) (mem_closedBall_zero_iff.2 h1)
    rwa [ψ.left_inv hx] at h2
  · rw [height_eq_flat (by linarith), ← hh x hx]
    refine hb.sign_out x ?_
    rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hy
    rw [ψ.right_inv (hb.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith)))] at h1
    linarith

/-- **The scalar at a bend** off the circles and off the singular point of the combing. -/
theorem IsLooseElement.exists_bend (hz : IsLooseElement P o F h α β χ z)
    (hb : IsBentSurface h h' ψ)
    (hh : ∀ x ∈ ψ.source, SignType.sign (h x) = SignType.sign (flat 1 (-1) (ψ x)))
    (hα : ∀ i, Disjoint ψ.source (range (α i))) (hβ : ∀ j, Disjoint ψ.source (range (β j)))
    (hχ : χ 0 ∉ ψ.source) :
    ∃ (F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (a b : Circle → M)
      (χ' : EuclideanSpace ℝ (Fin 3) → M), FramingHomotopic o F F' ∧ χ' 0 = χ 0 ∧
        range a = ψ.symm '' range (BendLevel.ovalLoop 1 1) ∧
        range b = ψ.symm '' range (BendLevel.ovalLoop (-1) 2) ∧
        IsLooseElement P o F' h' (Fin.cons a α) (Fin.cons b β) χ' z := by
  have hball := hb.closedBall_subset
  obtain ⟨s, S, hs, hS, ho⟩ := exists_reflection_preservesAt o
    (isLocalDiffeomorphAt_chart_symm hb.mem_maximalAtlas
      (hball (mem_closedBall_self (by norm_num))))
  have hχc : Continuous χ := hz.1.chart.1.continuous
  -- a small ball around the singular point
  obtain ⟨r, hr, hr1, hrK⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ v ∈ closedBall (0 : Space) 1,
      χ (r • v) ∉ ψ.symm '' closedBall 0 128 := by
    have hK : IsClosed (ψ.symm '' closedBall 0 128) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hball)).isClosed
    have h1 : χ 0 ∉ ψ.symm '' closedBall 0 128 := by
      rintro ⟨y, hy, e⟩
      exact hχ (e ▸ ψ.map_target (hball hy))
    obtain ⟨r, hr, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hK.isOpen_compl.preimage hχc).mem_nhds h1)
    refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun v hv => h2 ?_⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg (lt_min hr one_pos).le]
    exact (mul_le_of_le_one_right (lt_min hr one_pos).le hv).trans (min_le_left _ _)
  obtain ⟨G, hG, hzG⟩ := hz.exists_shrink hr hr1
  have hO : IsOpen ((fun v => χ (r • v)) '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall _ _).image (hχc.comp (continuous_const_smul r))).isClosed.isOpen_compl
  -- the chart, reflected and cut down
  let ψ₁ := ψ.transHomeomorph S.symm.toHomeomorph
  have hψ₁ : ψ₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    Canon.transHomeomorph_mem_maximalAtlas_of_contDiff hb.mem_maximalAtlas _ S.symm.contDiff
      S.contDiff
  let ψ' := ψ₁.restrOpen _ hO
  have hψ' : ψ' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := ψ'.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas hψ₁).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ₁).mono inter_subset_left)
  have hS' (y : Space) : y ∈ closedBall 0 128 → S y ∈ closedBall 0 128 := fun hy => by
    rwa [mem_closedBall_zero_iff, S.norm_map, ← mem_closedBall_zero_iff]
  have hball' : closedBall 0 128 ⊆ ψ'.target := fun y hy =>
    ⟨hball (hS' y hy), fun ⟨v, hv, e⟩ => hrK v hv ⟨S y, hS' y hy, e.symm⟩⟩
  have hsource : ψ'.source ⊆ ψ.source := inter_subset_left
  have hψχ : Disjoint ψ'.source ((fun v => χ (r • v)) '' closedBall 0 1) :=
    disjoint_left.2 fun x hx => hx.2
  have hSS (y) : S (S.symm y) = y := S.apply_symm_apply y
  have hflat (x) : flat 1 (-1) (ψ' x) = flat 1 (-1) (ψ x) := by
    rw [← (height_reflection hs hS (ψ' x)).2]
    exact congrArg _ (hSS _)
  have hheight (x) : height 1 (-1) 0 (ψ' x) = height 1 (-1) 0 (ψ x) := by
    rw [← (height_reflection hs hS (ψ' x)).1]
    exact congrArg _ (hSS _)
  have hcubic (x) (hx : x ∈ ψ'.source) : SignType.sign (h x) =
      SignType.sign (ψ' x 0 ^ 3 / 3 + ψ' x 0 + (ψ' x 1 ^ 2 - ψ' x 2 ^ 2)) := by
    rw [hh x (hsource hx), ← hflat, flat, one_mul, neg_one_mul, sub_eq_add_neg]
  have hα' (i) := (hα i).mono_left hsource
  have hβ' (j) := (hβ j).mono_left hsource
  obtain ⟨F₁, hF₁, hz₁, hconst⟩ := hzG.exists_eq_constant (r := 128) hψ' (by norm_num) hball' ho
    hcubic hα' hβ' hψχ
  have hfar (x) (hx : x ∉ ψ'.source) : SignType.sign (h' x) = SignType.sign (h x) := by
    refine hb.sign_out x ?_
    rintro ⟨y, hy, rfl⟩
    have h1 : S.symm y ∈ ψ'.target := hball' (by
      rw [mem_closedBall_zero_iff] at hy ⊢
      rw [S.symm.norm_map]
      linarith)
    exact hx ((congrArg ψ.symm (hSS y)) ▸ ψ'.map_target h1)
  have hbent (x) (hx : x ∈ ψ'.source) :
      SignType.sign (h' x) = SignType.sign (height 1 (-1) 0 (ψ' x)) := by
    rw [hheight, hb.sign_eq_height hh (hsource hx)]
  obtain ⟨F₂, a, b, χ', hF₂, ha, hb', hχ', hz₂⟩ := hz₁.stabilise hψ' hball' hconst
    (fun x hx => by rw [hh x (hsource hx), hflat]) hbent hfar hb.contMDiff_bent hb.regular_bent
    hα' hβ' hψχ
  have himage {i : Fin 3} {σ : ℝ} (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) :
      ψ'.symm '' range (BendLevel.ovalLoop σ i) = ψ.symm '' range (BendLevel.ovalLoop σ i) := by
    conv_rhs => rw [← image_ovalLoop hs hS h, image_image]
    rfl
  exact ⟨F₂, a, b, χ', hG.trans (hF₁.trans hF₂), hχ'.trans (congrArg χ (smul_zero r)),
    ha.trans (himage (.inl ⟨rfl, rfl⟩)), hb'.trans (himage (.inr ⟨rfl, rfl⟩)), hz₂⟩

end Bend

/-- The sets of points of a family of circles with one more circle. -/
private theorem range_range_cons {S : Type*} {n : ℕ} (α : Fin n → Circle → S) (a : Circle → S) :
    (range fun i => range ((Fin.cons a α : Fin (n + 1) → Circle → S) i)) =
      insert (range a) (range fun i => range (α i)) :=
  (range_comp range _).trans (by rw [Fin.range_cons, image_insert_eq, ← range_comp]; rfl)

variable {X : Canon.ClosedOrientedManifold 3} {A A' : Stage X}

/-- The circles of a bent stage are an oval and the circles of the stage. -/
private theorem range_range_bend {ψ : OpenPartialHomeomorph X.carrier Space}
    {e : OpenPartialHomeomorph A.diagram.Surface A'.diagram.Surface}
    {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    {c' : Fin A'.diagram.d → Circle → A'.diagram.Surface}
    (hc : ∀ i, Disjoint ψ.source (range (A.map ∘ c i)))
    (he : ∀ x, A.map x ∉ ψ.source → A'.map (e x) = A.map x) {a a' : Fin A'.diagram.d}
    (hr : range (range ∘ c') = insert (range (c' a)) (range fun i => range (e ∘ c i)))
    (ha' : range (A'.map ∘ c' a') ⊆ ψ.source) :
    (range fun j => range (A'.map ∘ c' j)) =
      insert (range (A'.map ∘ c' a')) (range fun i => range (A.map ∘ c i)) := by
  have h1 (i) : range (A'.map ∘ (e ∘ c i)) = range (A.map ∘ c i) :=
    congrArg range (funext fun u => he _ fun hs => disjoint_left.1 (hc i) hs ⟨u, rfl⟩)
  have h2 : range (c' a') = range (c' a) := by
    rcases hr.le ⟨a', rfl⟩ with h | ⟨i, hi⟩
    · exact h
    · have hi' : range (e ∘ c i) = range (c' a') := hi
      rw [range_comp, ← hi', ← range_comp, h1] at ha'
      exact (disjoint_left.1 (hc i) (ha' (mem_range_self 1)) (mem_range_self 1)).elim
  have h3 := congrArg (image (image A'.map)) hr
  rw [← h2, ← range_comp, image_insert_eq, ← range_comp] at h3
  simp only [← h1]
  simpa only [Function.comp_def, ← range_comp] using h3

variable {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **A stage keeps its scalars at a bend.** -/
theorem IsStageValue.bendStep (h : IsStageValue P F A z) (hA : Stage.IsBendStep A A') :
    IsStageValue P F A' z := by
  obtain ⟨F', f, α, β, χ, hF, hlow, hupp, hα, hβ, hpt, hz⟩ := h
  obtain ⟨ψ, q, e, ⟨hψ, hball, hin, hout, -⟩, -, hψα, hψβ, hψw, -, -, hmap, hw, hfix, a, b, ha,
    hb⟩ := id hA
  have hside (x) : x ∈ A.side ↔ f x < 0 := by
    rw [← not_le, ← not_iff_not, not_not]
    exact Set.ext_iff.1 hupp x
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ p, f p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p ≠ 0 := by
    obtain ⟨-, θl, ϑl, ψl, θu, ϑu, ψu, hc, -⟩ := hz
    refine ⟨hc.contMDiff, fun p hp h0 => ?_⟩
    obtain ⟨i, hi⟩ := hc.regular p hp
    exact hi (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L _) h0)
  have hsign (x) (hx : x ∈ ψ.source) :
      SignType.sign (f x) = SignType.sign (flat 1 (-1) (ψ x)) :=
    sign_eq_flat hfs.1.continuous hfs.2 (fun x hx => (hside x).symm.trans (hin x hx).1) hx
  obtain ⟨f', hbent⟩ := exists_isBentSurface hfs.1 hfs.2 hψ hball fun y hy => by
    have h1 := hsign _ (ψ.map_target (hball hy))
    rwa [ψ.right_inv (hball hy)] at h1
  have hχ : χ 0 ∉ ψ.source := fun h1 => disjoint_left.1 hψw h1 (by
    rw [range_comp, hpt]
    rfl)
  have hoff {n m : ℕ} {γ : Fin n → Circle → X.carrier} {c : Fin m → Circle → A.diagram.Surface}
      (hγ : (range fun i => range (γ i)) = range fun i => range (A.map ∘ c i))
      (hc : ∀ i, Disjoint ψ.source (range (A.map ∘ c i))) (i) :
      Disjoint ψ.source (range (γ i)) := by
    obtain ⟨i', hi'⟩ := hγ.le (mem_range_self i)
    exact hi' ▸ hc i'
  obtain ⟨F₁, a', b', χ', hF₁, hχ', ha', hb', hz₁⟩ :=
    hz.exists_bend hbent hsign (hoff hα hψα) (hoff hβ hψβ) hχ
  -- the circles
  have hoval {σ : ℝ} (hσ : σ ^ 2 = 1) (i : Fin 3) :
      ψ.symm '' range (BendLevel.ovalLoop σ i) ⊆ ψ.source := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ψ.map_target (hball (mem_closedBall_zero_iff.2
      ((Canon.BirthModel.norm_ovalDisc_le hσ i (u : ℂ)).trans (by norm_num))))
  have hfix' (x) (hx : A.map x ∉ ψ.source) : A'.map (e x) = A.map x :=
    (hfix x fun h => absurd h hx).2
  obtain ⟨_, _, -, -, -, -, -, -, -, -, hl, hu⟩ := hmap
  have hlower := range_range_bend hψα hfix' hl (ha.trans_subset (hoval (by norm_num) 1))
  have hupper := range_range_bend hψβ hfix' hu (hb.trans_subset (hoval (by norm_num) 2))
  have hcard {B : Stage X} : (range fun i => range (B.map ∘ B.diagram.lower i)).ncard =
      B.diagram.d := by
    rw [ncard_range_of_injective, Nat.card_fin]
    intro i j hij
    simp only [range_comp B.map] at hij
    have h1 := B.placed.isEmbedding.injective.image_injective hij
    by_contra h2
    exact disjoint_left.1 (B.diagram.lower_disjoint h2) (mem_range_self 1) (h1 ▸ mem_range_self 1)
  have hd : A.diagram.d + 1 = A'.diagram.d := by
    have h1 := congrArg ncard hlower
    rw [ncard_insert_of_notMem _ (finite_range _), hcard, hcard] at h1
    · exact h1.symm
    · rintro ⟨i, hi⟩
      have h2 : A.map (A.diagram.lower i 1) ∈ range (A'.map ∘ A'.diagram.lower a) :=
        hi ▸ mem_range_self (1 : Circle)
      exact disjoint_left.1 (hψα i) (hoval (by norm_num) 1 (ha ▸ h2)) (mem_range_self 1)
  have key : ∀ {n : ℕ}, A.diagram.d + 1 = n → ∃ α' β' : Fin n → Circle → X.carrier,
      (range fun i => range (α' i)) = insert (range a') (range fun i => range (α i)) ∧
      (range fun j => range (β' j)) = insert (range b') (range fun j => range (β j)) ∧
      IsLooseElement P (.ofOther X.orientation) F₁ f' α' β' χ' z := by
    rintro _ rfl
    exact ⟨_, _, range_range_cons α a', range_range_cons β b', hz₁⟩
  obtain ⟨α', β', hα', hβ', hz₂⟩ := key hd
  have hside' : A'.side = {p | f' p < 0} := by
    ext x
    show x ∈ A'.side ↔ f' x < 0
    by_cases hx : x ∈ ψ.source
    · rw [(hin x hx).2, ← sign_eq_neg_one_iff, ← hbent.sign_eq_height hsign hx, sign_eq_neg_one_iff]
    · rw [hout x hx, hside, ← sign_eq_neg_one_iff, ← hbent.sign_out x, sign_eq_neg_one_iff]
      rintro ⟨y, hy, rfl⟩
      exact hx (ψ.map_target (hball (closedBall_subset_closedBall (by norm_num) hy)))
  refine ⟨F₁, f', α', β', χ', hF.trans hF₁, ?_, ?_, ?_, ?_, ?_, hz₂⟩
  · rw [hside']
    exact closure_neg_of_regular hbent.contMDiff_bent.continuous hbent.regular_bent
  · rw [hside']
    ext x
    exact not_lt (α := ℝ)
  · rw [hα', ha', hα, hlower, ha]
  · rw [hβ', hb', hβ, hupper, hb]
  · rw [hχ']
    exact hA.isAtPoint_iff.2 hpt

end FurtherProofs.KuperbergFramed
