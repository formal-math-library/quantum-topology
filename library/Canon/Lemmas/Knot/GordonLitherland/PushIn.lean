/-
Depth functions, push-ins and inward fields of spanning surfaces.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.LevelField
import Canon.Lemmas.Knot.GordonLitherland.InwardPush
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Push-ins of spanning surfaces

Local defining functions of the edge, the second coordinates of edge charts, glued by bump
functions give a depth function on a spanning surface: so every spanning surface can be pushed
into the ball.  The tangential part of the gradient of a depth function along the edge is a
periodic field that points into the surface.

## Main results

* `Knot.Link.IsSpanningSurface.exists_depth`: a depth function.
* `Knot.Link.IsSpanningSurface.exists_isPushedIn`: a push-in.
* `Knot.Link.IsSpanningSurface.mem_posTangentConeAt_of_fderiv_pos`: the inward directions are the
  tangent directions in which a depth function grows.
* `Knot.Link.IsSpanningSurface.exists_inwardField`: an inward field along the edge.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

namespace Knot.Link.IsSpanningSurface

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- In an edge chart a vector of the positive tangent cone that is not tangent to the link has
positive second coordinate. -/
theorem fderiv_chart_apply_one_pos
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1})
    (hC : φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) |
      y 0 = 0 ∧ y 1 = 0})
    {i : Fin n} {t : ℝ} (hp : L i t ∈ φ.source) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ posTangentConeAt F (L i t)) (hnt : ∀ c : ℝ, w ≠ c • deriv (L i) t) :
    0 < fderiv ℝ φ (L i t) w 1 := by
  have hflat : ∀ q ∈ φ.source ∩ L.carrier, φ q 0 = 0 ∧ φ q 1 = 0 := fun q hq =>
    (hC ▸ mem_image_of_mem φ hq : φ q ∈ φ.target ∩ _).2
  have hpC : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
  have hpF : L i t ∈ F := by
    have h : φ (L i t) ∈ φ '' (φ.source ∩ F) := by
      rw [hF]
      exact ⟨φ.map_source hp, (hflat _ ⟨hp, hpC⟩).1, (hflat _ ⟨hp, hpC⟩).2.ge⟩
    obtain ⟨q, ⟨hq, hqF⟩, he⟩ := h
    rwa [φ.injOn hq hp he] at hqF
  obtain ⟨h0, h1⟩ := (mem_posTangentConeAt_iff_of_edgeChart hφ hF hp hpF
    (hflat _ ⟨hp, hpC⟩).2).1 hw
  refine lt_of_le_of_ne h1 fun h1' => ?_
  have hT : deriv (L i) t ∈ tangentConeAt ℝ L.carrier (L i t) :=
    BallCurve.hasDerivAt_mem_tangentConeAt
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt fun s => mem_iUnion.2 ⟨i, s, rfl⟩
  have hT' : ∀ k : Fin 3, k = 0 ∨ k = 1 → fderiv ℝ φ (L i t) (deriv (L i) t) k = 0 := by
    rintro k (rfl | rfl)
    · exact fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hφ hp
        (fun q hq => by rw [(hflat q hq).1, (hflat _ ⟨hp, hpC⟩).1]) hT
    · exact fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hφ hp
        (fun q hq => by rw [(hflat q hq).2, (hflat _ ⟨hp, hpC⟩).2]) hT
  set u := fderiv ℝ φ (L i t) (deriv (L i) t) with hu
  have hu2 : u 2 ≠ 0 := fun h2 => L.deriv_ne_zero i t (by
    have he : u = 0 := by
      ext k
      fin_cases k <;> simp [hT' 0 (Or.inl rfl), hT' 1 (Or.inr rfl), h2]
    rw [← fderiv_chart_symm_comp hφ hp (deriv (L i) t), ← hu, he, map_zero])
  refine hnt (fderiv ℝ φ (L i t) w 2 / u 2) ?_
  have he : fderiv ℝ φ (L i t) w = (fderiv ℝ φ (L i t) w 2 / u 2) • u := by
    ext k
    fin_cases k <;> simp [hT' 0 (Or.inl rfl), hT' 1 (Or.inr rfl), h0, ← h1', hu2]
  conv_lhs =>
    rw [← fderiv_chart_symm_comp hφ hp w, he, map_smul, hu, fderiv_chart_symm_comp hφ hp]

/-- At every point of the edge some vector points into the surface, not along the link. -/
theorem exists_mem_posTangentConeAt (hF : L.IsSpanningSurface F) (i : Fin n) (t : ℝ) :
    ∃ w ∈ posTangentConeAt F (L i t), ∀ c : ℝ, w ≠ c • deriv (L i) t := by
  have hpC : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
  obtain ⟨φ, hφ, hp, hFc, hC⟩ := hF.2.2.2 _ hpC
  have hflat : ∀ q ∈ φ.source ∩ L.carrier, φ q 0 = 0 ∧ φ q 1 = 0 := fun q hq =>
    (hC ▸ mem_image_of_mem φ hq : φ q ∈ φ.target ∩ _).2
  have hsurj : ∀ v, fderiv ℝ φ (L i t) (fderiv ℝ φ.symm (φ (L i t)) v) = v :=
    fderiv_chart_comp_symm hφ hp
  refine ⟨fderiv ℝ φ.symm (φ (L i t)) (EuclideanSpace.single 1 1),
    (mem_posTangentConeAt_iff_of_edgeChart hφ hFc hp (hF.apply_mem i t)
      (hflat _ ⟨hp, hpC⟩).2).2 (by rw [hsurj]; simp), fun c h => ?_⟩
  have hT : deriv (L i) t ∈ tangentConeAt ℝ L.carrier (L i t) :=
    BallCurve.hasDerivAt_mem_tangentConeAt
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt fun s => mem_iUnion.2 ⟨i, s, rfl⟩
  have h1 := congrArg (fun x => fderiv ℝ φ (L i t) x 1) h
  simp only [hsurj, map_smul] at h1
  rw [PiLp.smul_apply, fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hφ hp
    (fun q hq => by rw [(hflat q hq).2, (hflat _ ⟨hp, hpC⟩).2]) hT] at h1
  simp at h1

/-- A spanning surface has a depth function. -/
theorem exists_depth (hF : L.IsSpanningSurface F) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f ∧ (∀ p ∈ L.carrier, f p = 0) ∧
      (∀ p ∈ F \ L.carrier, 0 < f p ∧ f p < 1) ∧
      ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
        0 < fderiv ℝ f (L i t) w := by
  -- local defining functions of the edge
  have hloc : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ F → ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (h :
      EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U ∧ p ∈ U ∧
      ContDiffOn ℝ ∞ h U ∧ (∀ q ∈ U ∩ L.carrier, h q = 0) ∧
      (∀ q ∈ U ∩ (F \ L.carrier), 0 < h q) ∧
      ∀ i t, L i t ∈ U → ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
        0 < fderiv ℝ h (L i t) w := by
    intro p hp
    by_cases hpC : p ∈ L.carrier
    · obtain ⟨φ, hφ, hps, hFc, hC⟩ := hF.2.2.2 _ hpC
      have hsm : ContDiffOn ℝ ∞ φ φ.source := by
        have h := contMDiffOn_of_mem_maximalAtlas hφ
        rwa [contMDiffOn_iff_contDiffOn] at h
      refine ⟨φ.source, fun q => φ q 1, φ.open_source, hps, ?_, fun q hq => ?_,
        fun q hq => ?_, fun i t hi w hw hnt => ?_⟩
      · exact (EuclideanSpace.proj (1 : Fin 3)).contDiff.comp_contDiffOn hsm
      · exact (hC ▸ mem_image_of_mem φ hq : φ q ∈ φ.target ∩ _).2.2
      · have hq' : φ q ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} :=
          hFc ▸ mem_image_of_mem φ (⟨hq.1, hq.2.1⟩ : q ∈ φ.source ∩ F)
        refine lt_of_le_of_ne hq'.2.2 fun h => hq.2.2 ?_
        have h' : φ q ∈ φ '' (φ.source ∩ L.carrier) := by
          rw [hC]
          exact ⟨hq'.1, hq'.2.1, h.symm⟩
        obtain ⟨r, ⟨hr, hrC⟩, he⟩ := h'
        rwa [φ.injOn hr hq.1 he] at hrC
      · have hd : DifferentiableAt ℝ φ (L i t) := differentiableAt_chart hφ hi
        have e : fderiv ℝ (fun q => φ q 1) (L i t) =
            (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ φ
                (L i t)) :=
          ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp (L
              i t)
            hd.hasFDerivAt).fderiv
        rw [e]
        exact fderiv_chart_apply_one_pos hφ hFc hC hi hw hnt
    · exact ⟨L.carrierᶜ, fun _ => 1, L.isClosed_carrier.isOpen_compl, hpC, contDiffOn_const,
        fun q hq => absurd hq.2 hq.1, fun _ _ => one_pos,
        fun i t hi => absurd (mem_iUnion.2 ⟨i, ⟨t, rfl⟩⟩ : L i t ∈ L.carrier) hi⟩
  choose! U h hUo hpU hsm h0 hpos hder using hloc
  have hb : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ F → ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ, tsupport χ
      ⊆ U p ∧ HasCompactSupport χ ∧
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ χ p = 1 := fun p hp =>
    exists_contDiff_tsupport_subset ((hUo p hp).mem_nhds (hpU p hp))
  choose! χ hχU _ hχsm hχr hχ1 using hb
  obtain ⟨s, hsF, hcov⟩ := hF.1.elim_nhds_subcover (fun p => {q | 0 < χ p q}) fun p hp =>
    (isOpen_lt continuous_const (hχsm p hp).continuous).mem_nhds (by simp [hχ1 p hp])
  have hχ0 : ∀ p ∈ s, ∀ q, 0 ≤ χ p q := fun p hp q => (hχr p (hsF p hp) (mem_range_self q)).1
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => ∑ p ∈ s, χ p q • h p q with hg
  have hterm : ∀ p ∈ s, ContDiff ℝ ∞ fun q => χ p q • h p q := fun p hp =>
    contDiff_smul_of_tsupport_subset (hχsm p (hsF p hp)) (hUo p (hsF p hp))
      (hsm p (hsF p hp)) (hχU p (hsF p hp))
  have hgsm : ContDiff ℝ ∞ g := ContDiff.sum hterm
  have hU : ∀ p ∈ s, ∀ q, χ p q ≠ 0 → q ∈ U p := fun p hp q hq =>
    hχU p (hsF p hp) (subset_tsupport _ hq)
  have hgC : ∀ q ∈ L.carrier, g q = 0 := fun q hq => Finset.sum_eq_zero fun p hp => by
    rcases eq_or_ne (χ p q) 0 with hz | hz
    · simp [hz]
    · simp [h0 p (hsF p hp) q ⟨hU p hp q hz, hq⟩]
  have hgF : ∀ q ∈ F \ L.carrier, 0 < g q := fun q hq => by
    obtain ⟨p₀, hp₀, hp₀q⟩ := mem_iUnion₂.1 (hcov hq.1)
    refine Finset.sum_pos' (fun p hp => ?_) ⟨p₀, hp₀, ?_⟩
    · rcases eq_or_ne (χ p q) 0 with hz | hz
      · simp [hz]
      · exact mul_nonneg (hχ0 p hp q) (hpos p (hsF p hp) q ⟨hU p hp q hz, hq⟩).le
    · exact mul_pos hp₀q (hpos p₀ (hsF p₀ hp₀) q ⟨hU p₀ hp₀ q hp₀q.ne', hq⟩)
  obtain ⟨M, hM⟩ := hF.1.bddAbove_image (f := g) hgsm.continuous.continuousOn
  have hM' : ∀ q ∈ F, g q ≤ M := fun q hq => hM (mem_image_of_mem g hq)
  have hc : 0 < max M 0 + 1 := by positivity
  refine ⟨fun q => (max M 0 + 1)⁻¹ • g q, hgsm.const_smul _, fun q hq => by simp [hgC q hq],
    fun q hq => ⟨mul_pos (inv_pos.2 hc) (hgF q hq), ?_⟩, fun i t w hw hnt => ?_⟩
  · simp only [smul_eq_mul]
    rw [inv_mul_lt_one₀ hc]
    have h1 := hM' q hq.1
    have h2 := le_max_left M 0
    linarith
  have hp : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
  rw [fderiv_fun_const_smul ((hgsm.differentiable (by simp)) _)]
  refine mul_pos (inv_pos.2 hc) ?_
  rw [hg, fderiv_fun_sum fun p hp => (hterm p hp).differentiable (by simp) _]
  have hsum := map_sum (ContinuousLinearMap.apply ℝ ℝ w)
    (fun p => fderiv ℝ (fun q => χ p q • h p q) (L i t)) s
  simp only [ContinuousLinearMap.apply_apply] at hsum
  refine lt_of_lt_of_eq ?_ hsum.symm
  obtain ⟨p₀, hp₀, hp₀q⟩ := mem_iUnion₂.1 (hcov (hF.apply_mem i t))
  have hval : ∀ p ∈ s, fderiv ℝ (fun q => χ p q • h p q) (L i t) w =
      χ p (L i t) * fderiv ℝ (h p) (L i t) w := fun p hp' => by
    by_cases hin : L i t ∈ U p
    · rw [fderiv_fun_smul ((hχsm p (hsF p hp')).differentiable (by simp) _)
        (((hsm p (hsF p hp')).contDiffAt ((hUo p (hsF p hp')).mem_nhds hin)).differentiableAt
          (by simp))]
      simp [h0 p (hsF p hp') _ ⟨hin, hp⟩]
    · have hx : L i t ∉ tsupport (χ p) := fun hh => hin (hχU p (hsF p hp') hh)
      have he : (fun q => χ p q • h p q) =ᶠ[𝓝 (L i t)] fun _ => (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with q hq
        simp [hq]
      simp only [he.fderiv_eq, fderiv_const_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]
      rfl
  refine Finset.sum_pos' (fun p hp' => ?_) ⟨p₀, hp₀, ?_⟩
  · rw [hval p hp']
    rcases eq_or_ne (χ p (L i t)) 0 with hz | hz
    · simp [hz]
    · exact mul_nonneg (hχ0 p hp' _)
        (hder p (hsF p hp') i t (hU p hp' _ hz) w hw hnt).le
  · rw [hval p₀ hp₀]
    exact mul_pos hp₀q (hder p₀ (hsF p₀ hp₀) i t (hU p₀ hp₀ _ hp₀q.ne') w hw hnt)

/-- A spanning surface can be pushed into the ball. -/
theorem exists_isPushedIn (hF : L.IsSpanningSurface F) :
    ∃ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F' := by
  obtain ⟨f, h⟩ := hF.exists_depth
  exact ⟨_, f, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩

/-- A tangent vector at the edge along which a depth function grows points into the surface. -/
theorem mem_posTangentConeAt_of_fderiv_pos (hF : L.IsSpanningSurface F)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p ∈ L.carrier, f p = 0)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    {i : Fin n} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tangentConeAt ℝ F (L i t))
    (hpos : 0 < fderiv ℝ f (L i t) w) : w ∈ posTangentConeAt F (L i t) := by
  have hpC : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
  obtain ⟨φ, hφ, hp, hFc, hC⟩ := hF.2.2.2 _ hpC
  have hp1 : φ (L i t) 1 = 0 :=
    (hC ▸ mem_image_of_mem φ (⟨hp, hpC⟩ : L i t ∈ φ.source ∩ L.carrier) :
      φ (L i t) ∈ φ.target ∩ _).2.2
  have hiff : ∀ x, x ∈ posTangentConeAt F (L i t) ↔
      fderiv ℝ φ (L i t) x 0 = 0 ∧ 0 ≤ fderiv ℝ φ (L i t) x 1 := fun x =>
    mem_posTangentConeAt_iff_of_edgeChart hφ hFc hp (hF.apply_mem i t) hp1
  have h0 : fderiv ℝ φ (L i t) w 0 = 0 :=
    (mem_tangentConeAt_iff_of_edgeChart hφ hFc hp (hF.apply_mem i t)).1 hw
  by_contra hne
  have hneg : -w ∈ posTangentConeAt F (L i t) := (hiff _).2 ⟨by simp [h0], by
    have : ¬ 0 ≤ fderiv ℝ φ (L i t) w 1 := fun h => hne ((hiff w).2 ⟨h0, h⟩)
    simp only [map_neg, PiLp.neg_apply]
    linarith [not_le.1 this]⟩
  by_cases hnt : ∀ c : ℝ, -w ≠ c • deriv (L i) t
  · have := hfd i t _ hneg hnt
    simp only [map_neg] at this
    linarith
  · push Not at hnt
    obtain ⟨c, hc⟩ := hnt
    have hT : fderiv ℝ f (L i t) (deriv (L i) t) = 0 := by
      rw [← fderiv_comp_deriv _ (hf.differentiable (by simp) _)
        ((L.contDiff i).differentiable (by simp) t)]
      have : f ∘ L i = fun _ => (0 : ℝ) := funext fun s => hf0 _ (mem_iUnion.2 ⟨i, s, rfl⟩)
      rw [this, deriv_const]
    have := congrArg (fderiv ℝ f (L i t)) hc
    simp [hT] at this
    linarith

/-- Along the edge of a spanning surface there is a smooth periodic field that points into the
surface, normal to the link. -/
theorem exists_inwardField (hF : L.IsSpanningSurface F) :
    ∃ v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ j, ContDiff ℝ ∞ (v j) ∧ Function.Periodic (v j) (2 * Real.pi)) ∧
      (∀ j t, v j t ∈ posTangentConeAt F (L j t) ∧ ∀ c : ℝ, v j t ≠ c • deriv (L j) t) := by
  obtain ⟨f, hf, hf0, -, hfd⟩ := hF.exists_depth
  choose ν hν using fun j =>
    exists_isNormalAlong hF.2.2.1 hF.2.2.2 (L.contDiff j) (hF.apply_mem j)
  set g : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3)) := fun q => gradient f q with hg
  have hgsm : ContDiff ℝ ∞ g :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp
        (contDiff_infty_iff_fderiv.1 hf).2
  refine ⟨fun j t => g (L j t) - ⟪g (L j t), ν j t⟫_ℝ • ν j t, fun j => ⟨?_, fun t => ?_⟩,
    fun j t => ?_⟩
  · exact (hgsm.comp (L.contDiff j)).sub
      (((hgsm.comp (L.contDiff j)).inner ℝ (hν j).1).smul (hν j).1)
  · have h' : IsTransferLinkingNumber.IsNormalAlong F (L j) fun s => ν j (s + 2 * Real.pi) :=
      ⟨(hν j).1.comp (contDiff_id.add contDiff_const), fun s => by
        simpa [L.periodic j s] using (hν j).2 (s + 2 * Real.pi)⟩
    rcases (hν j).eq_or_eq_neg hF.2.2.1 hF.2.2.2 (hF.apply_mem j) h' with he | he
    · simp only [L.periodic j t, congrFun he t]
    · simp only [L.periodic j t, congrFun he t, Pi.neg_apply, inner_neg_right, neg_smul, smul_neg,
        neg_neg]
  have hdot : ∀ x, ⟪g (L j t), x⟫_ℝ = fderiv ℝ f (L j t) x := fun x => by
    simp [hg, gradient]
  have hT : fderiv ℝ f (L j t) (deriv (L j) t) = 0 := by
    rw [← fderiv_comp_deriv _ (hf.differentiable (by simp) _)
      ((L.contDiff j).differentiable (by simp) t)]
    have : f ∘ L j = fun _ => (0 : ℝ) := funext fun s => hf0 _ (mem_iUnion.2 ⟨j, s, rfl⟩)
    rw [this, deriv_const]
  set v := g (L j t) - ⟪g (L j t), ν j t⟫_ℝ • ν j t with hv
  have hν1 : ⟪ν j t, ν j t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, ((hν j).2 t).1, one_pow]
  have hsq : fderiv ℝ f (L j t) v = ⟪v, v⟫_ℝ := by
    rw [← hdot, hv]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm (ν j t) (g (L j t)), hν1]
    ring
  have hv0 : v ≠ 0 := fun h => by
    obtain ⟨w, hw, hnt⟩ := hF.exists_mem_posTangentConeAt j t
    have h1 := hfd j t w hw hnt
    have h2 : ⟪g (L j t), w⟫_ℝ = 0 := by
      rw [← sub_add_cancel (g (L j t)) (⟪g (L j t), ν j t⟫_ℝ • ν j t), ← hv, h, zero_add,
        inner_smul_left, ((hν j).2 t).2 w (tangentConeAt_mono_field hw), mul_zero]
    rw [← hdot, h2] at h1
    exact lt_irrefl _ h1
  have hpos : 0 < fderiv ℝ f (L j t) v := by
    rw [hsq]
    exact real_inner_self_pos.2 hv0
  have hpC : L j t ∈ L.carrier := mem_iUnion.2 ⟨j, t, rfl⟩
  have htan : v ∈ tangentConeAt ℝ F (L j t) := by
    obtain ⟨φ, hφ, hp, hFc, -⟩ := hF.2.2.2 _ hpC
    obtain ⟨w, hw, hnt⟩ := hF.exists_mem_posTangentConeAt j t
    have hiff := fun {x : EuclideanSpace ℝ (Fin 3)} =>
      mem_tangentConeAt_iff_of_edgeChart (w := x) hφ hFc hp (hF.apply_mem j t)
    have hw' := tangentConeAt_mono_field (𝕜' := ℝ) hw
    have hne := (inner_cross_self_pos (L.deriv_ne_zero j t) hnt).ne'
    have hνc := eq_smul_cross_of_inner_eq_zero hne
      (((hν j).2 t).2 _ (hF.deriv_mem_tangentConeAt j t)) (((hν j).2 t).2 w hw')
    have hvν : ⟪ν j t, v⟫_ℝ = 0 := by
      rw [hv]
      simp only [inner_sub_right, inner_smul_right, hν1, real_inner_comm (g (L j t)) (ν j t)]
      ring
    have hvc : ⟪cross (deriv (L j) t) w, v⟫_ℝ = 0 := by
      rw [hνc, inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at hvν
      refine hvν.resolve_left fun h => ?_
      rw [h, zero_smul] at hνc
      simpa [hνc] using ((hν j).2 t).1
    have hexp := inner_cross_self_smul (deriv (L j) t) w v
    rw [hvc, zero_smul, zero_add] at hexp
    rw [hiff, ← inv_smul_smul₀ hne v, hexp]
    simp [hiff.1 (hF.deriv_mem_tangentConeAt j t), hiff.1 hw']
  exact ⟨hF.mem_posTangentConeAt_of_fderiv_pos hf hf0 hfd htan hpos, fun c h => by
    rw [show v = c • deriv (L j) t from h, map_smul, hT, smul_zero] at hpos
    exact lt_irrefl _ hpos⟩

end Knot.Link.IsSpanningSurface
