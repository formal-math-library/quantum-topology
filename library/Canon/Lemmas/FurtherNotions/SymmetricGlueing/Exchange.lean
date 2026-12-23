/-
Glueing data with the two points exchanged.
-/
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.FurtherNotions.ExchangedGlueing

/-!
# Exchanged glueing data

A surface which is the glueing of `S` at `(p, q)` is also the glueing of `S` at `(q, p)` by the
inverse glueing map.  The seam is read from the rays at `q`, the collapse sends it to `q`, and the
polar coordinates across it are turned by a half turn.

## Main results

* `FurtherNotions.exists_isExchangedGlueing`: exchanged glueing data exist.
* `FurtherNotions.IsExchangedGlueing.symm`: exchanging twice gives the first glueing data.
* `FurtherNotions.IsExchangedGlueing.label_eq`: the labels on the cut surface.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}

/-- A glueing map at `(p, q)` has an inverse, which is a glueing map at `(q, p)`. -/
theorem exists_inverse_isGlueingMap (h : S.IsGlueingMap p q c) :
    ∃ c', S.IsGlueingMap q p c' ∧ Function.LeftInverse c' c ∧ Function.RightInverse c' c := by
  obtain ⟨hne, A, hA, hAo, hv⟩ := h
  refine ⟨Module.Ray.map A.symm, ⟨hne.symm, A.symm, fun _ => rfl, ?_, ?_⟩, fun r => ?_,
    fun r => ?_⟩
  · rw [← Orientation.map_symm, Equiv.symm_apply_eq, Orientation.map_neg, hAo]
    exact (neg_neg (S.surface.orientation.toFun q)).symm
  · rw [← hv, hA, ← Module.Ray.map_symm, Equiv.symm_apply_apply]
  · rw [hA, ← Module.Ray.map_symm, Equiv.symm_apply_apply]
  · rw [hA, ← Module.Ray.map_symm, Equiv.apply_symm_apply]

/-- The point of the plane with polar coordinates `(r, θ)` lies at distance `r`. -/
theorem norm_polar_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖polar r θ‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [polar, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]

/-- Local coordinates `P` at a point take near the origin no other point to it: this holds at all
small radii. -/
theorem exists_polar_ne {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] {P : EuclideanSpace ℝ (Fin 2) → X} (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P)
    (hb : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) P 0)) :
    ∃ ε > 0, ∀ r θ, 0 < r → r < ε → P (polar r θ) ≠ P 0 := by
  obtain ⟨U, hU, hinj⟩ := (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun _ => hP _)
    hb).exists_injOn
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε, hε, fun r θ hr hrε h => ?_⟩
  have hnorm := norm_polar_of_pos hr θ
  have h0 := hinj (hεU (by rwa [mem_ball_zero_iff, hnorm])) (mem_of_mem_nhds hU) h
  rw [h0, norm_zero] at hnorm
  exact hr.ne hnorm

/-- A continuous map of the plane takes small radii away from a point other than its value at the
origin. -/
theorem exists_polar_ne_of_ne {X : Type} [TopologicalSpace X] [T1Space X]
    {P : EuclideanSpace ℝ (Fin 2) → X} (hP : Continuous P) {x : X} (hx : P 0 ≠ x) :
    ∃ ε > 0, ∀ r θ, 0 < r → r < ε → P (polar r θ) ≠ x := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1
    (hP.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hx))
  exact ⟨ε, hε, fun r θ hr hrε => hεU (by rwa [mem_ball_zero_iff, norm_polar_of_pos hr θ])⟩

/-- The identification of the spaces in which the two points are one, for the two orders. -/
def pinchSwap {X : Type*} [TopologicalSpace X] (p q : X) : C(Pinch p q, Pinch q p) :=
  ⟨Quotient.lift (pinchMap q p) fun x y h => (pinchMap_eq_iff q p x y).2 (by
      rcases h with h | h | h
      exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]),
    (pinchMap q p).continuous.quotient_lift _⟩

/-- It is compatible with the two natural maps. -/
theorem pinchSwap_comp {X : Type*} [TopologicalSpace X] (p q : X) :
    (pinchSwap p q).comp (pinchMap p q) = pinchMap q p :=
  rfl

/-- It is inverse to the one for the other order. -/
theorem pinchSwap_comp_pinchSwap {X : Type*} [TopologicalSpace X] (p q : X) :
    (pinchSwap q p).comp (pinchSwap p q) = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => Quotient.inductionOn x fun _ => rfl

/-- A surjective map before both of two linear maps does not change the image under the one of the
inverse image under the other. -/
theorem map_comap_comp_of_surjective {R A B C D : Type*} [Semiring R] [AddCommMonoid A]
    [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid D] [Module R A] [Module R B] [Module R C]
    [Module R D] {s : A →ₗ[R] B} (hs : Function.Surjective s) (f : B →ₗ[R] C) (k : B →ₗ[R] D)
    (L : Submodule R C) : (L.comap (f.comp s)).map (k.comp s) = (L.comap f).map k := by
  rw [Submodule.map_comp, Submodule.comap_comp, Submodule.map_comap_eq_of_surjective hs]

/-- **Exchanged glueing data exist**: the glueing of `S` at `(p, q)` by `c` is its glueing at
`(q, p)` by the inverse of `c`. -/
theorem exists_isExchangedGlueing (G : S.Glueing p q c S') :
    ∃ (c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))) (G' : S.Glueing q p c' S'),
      IsExchangedGlueing G G' := by
  classical
  obtain ⟨c', hmap, hl, hr⟩ := exists_inverse_isGlueingMap G.isGlueingMap
  have hpq : (q : S.surface.carrier) ≠ p := fun h => hmap.1 (Subtype.ext h)
  let σ : S'.surface.carrier → S.surface.carrier :=
    fun y => if y ∈ range G.seam then q else G.collapse y
  have hoff : ∀ y ∉ range G.seam, σ y = G.collapse y := fun y hy => if_neg hy
  have hon : ∀ u, σ (G.seam u) = q := fun u => if_pos (mem_range_self u)
  have hrange : range (G.seam ∘ c') = range G.seam := hl.surjective.range_comp _
  have hnear : ∀ y ∉ range G.seam, G.collapse =ᶠ[𝓝 y] σ := fun y hy =>
    Filter.mem_of_superset (G.isClosed_range_seam.isOpen_compl.mem_nhds hy)
      fun z hz => (hoff z hz).symm
  have hcomp : (fun y => pinchMap (q : S.surface.carrier) p (σ y)) =
      pinchSwap (p : S.surface.carrier) q ∘
        fun y => pinchMap (p : S.surface.carrier) q (G.collapse y) := funext fun y => by
    by_cases hy : y ∈ range G.seam
    · obtain ⟨u, rfl⟩ := hy
      rw [hon, Function.comp_apply, G.collapse_seam]
      exact pinchMap_left_eq_right _ _
    · rw [hoff y hy]
      rfl
  have hcont : Continuous fun y => pinchMap (q : S.surface.carrier) p (σ y) :=
    hcomp ▸ (pinchSwap _ _).continuous.comp G.continuous_pinch
  refine ⟨c', ⟨hmap, G.seam ∘ c', σ, G.injective_seam.comp hr.injective, fun u => hon _, ?_, ?_,
    ?_, ?_, hcont, fun y => ?_, ?_, ?_⟩, hl, fun u => congrArg G.seam (hl u), hoff⟩
  · rw [hrange, pair_comm]
    exact G.bijOn_collapse.congr fun y hy => (hoff y hy).symm
  · rw [hrange]
    exact G.contMDiffOn_collapse.congr hoff
  · rw [hrange]
    exact fun y hy => (G.preservesAt_collapse y hy).congr_of_eventuallyEq (hnear y hy)
  · obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hdir, hΨ, hseam, hpos, hneg⟩ :=
      G.exists_polar
    have hAb : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) P 0) := by
      have h : ⇑(mfderiv (𝓡 2) (𝓡 2) P 0) = ⇑A := funext fun v => (hA v).symm
      rw [h]
      exact A.bijective
    obtain ⟨ε₁, hε₁, h₁⟩ := exists_polar_ne hP hAb
    obtain ⟨ε₂, hε₂, h₂⟩ := exists_polar_ne_of_ne hQ.continuous (x := (p : S.surface.carrier))
      (hQ0 ▸ hpq)
    have hoff' : ∀ y, G.collapse y ≠ p → σ y = G.collapse y := fun y hy =>
      hoff y fun h => hy ((G.mem_range_seam_iff y).1 h)
    refine ⟨Q, P, B, A, fun x => Ψ (-x), min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), hQ, hQ0, hB,
      hP, hP0, hA, fun θ => ?_, fun θ => ?_, fun θ => ?_, fun r θ hr hrε => ?_,
      fun r θ hrε hr => ?_⟩
    · rw [← hl (Module.Ray.map A (planeRay (-θ))), hdir, neg_neg]
    · refine IsLocalDiffeomorphAt.comp (𝓡 2) S'.surface.carrier
        ((ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ).toDiffeomorph.isLocalDiffeomorph _) ?_
      have h := hΨ (-θ)
      rwa [← neg_zero, ← Prod.neg_mk] at h
    · show Ψ (-(0, θ)) = G.seam (c' _)
      rw [Prod.neg_mk, neg_zero, hseam, ← hl (Module.Ray.map A (planeRay (-θ))), hdir, neg_neg]
    · have hr' := lt_min_iff.1 hrε
      have hr'' := lt_min_iff.1 hr'.2
      have h := hneg (-r) (-θ) (neg_lt_neg hr'.1) (neg_lt_zero.2 hr)
      rw [neg_neg, neg_neg] at h
      show σ (Ψ (-r, -θ)) = _
      rw [hoff' _ (h ▸ h₂ r θ hr hr''.2), h]
    · have hr' := lt_min_iff.1 (neg_lt.1 hrε)
      have hr'' := lt_min_iff.1 hr'.2
      have h := hpos (-r) (-θ) (neg_pos.2 hr) hr'.1
      show σ (Ψ (-r, -θ)) = _
      rw [hoff' _ (h ▸ hP0 ▸ h₁ (-r) (-θ) (neg_pos.2 hr) hr''.1), h]
  · rw [hrange, G.mem_points_iff]
    exact and_congr_right fun hy => by rw [hoff y hy]
  · intro y x hyx
    have hy : (y : S'.surface.carrier) ∉ range G.seam := ((G.mem_points_iff y).1 y.2).1
    obtain ⟨D, hD, hDr⟩ := G.ray_eq y x ((hoff y hy).symm.trans hyx)
    exact ⟨D, fun v => (hD v).trans (by rw [(hnear y hy).mfderiv_eq]; rfl), hDr⟩
  · have hinv : (singularCohomologyB.map ℤ ℤ 1 (pinchSwap (p : S.surface.carrier) q)).comp
        (singularCohomologyB.map ℤ ℤ 1 (pinchSwap (q : S.surface.carrier) p)) =
          LinearMap.id := by
      rw [← singularCohomologyB.map_comp, pinchSwap_comp_pinchSwap, singularCohomologyB.map_id]
    have hq : (⟨fun y => pinchMap (q : S.surface.carrier) p (σ y), hcont⟩ :
        C(S'.surface.carrier, Pinch (q : S.surface.carrier) p)) =
          (pinchSwap (p : S.surface.carrier) q).comp
            ⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :=
      ContinuousMap.ext fun y => congrFun hcomp y
    have hπ : singularCohomologyB.map ℤ ℤ 1 (pinchMap (q : S.surface.carrier) p) =
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q)).comp
          (singularCohomologyB.map ℤ ℤ 1 (pinchSwap (p : S.surface.carrier) q)) := by
      rw [← singularCohomologyB.map_comp, pinchSwap_comp]
    have hs : Function.Surjective
        (singularCohomologyB.map ℤ ℤ 1 (pinchSwap (p : S.surface.carrier) q)) :=
      fun x => ⟨singularCohomologyB.map ℤ ℤ 1 (pinchSwap (q : S.surface.carrier) p) x,
        LinearMap.congr_fun hinv x⟩
    rw [hq, singularCohomologyB.map_comp, hπ, map_comap_comp_of_surjective hs]
    exact G.lagrangian_eq

namespace IsExchangedGlueing

variable {G : S.Glueing p q c S'} {G' : S.Glueing q p c' S'}

/-- The glueing map of the exchanged data is also a right inverse. -/
theorem rightInverse (h : IsExchangedGlueing G G') : Function.RightInverse c' c := by
  obtain ⟨d, -, hl, hr⟩ := exists_inverse_isGlueingMap G.isGlueingMap
  exact fun u => by rw [← hr u, h.1]

/-- The seams of exchanged glueing data are one circle. -/
theorem range_seam (h : IsExchangedGlueing G G') : range G'.seam = range G.seam := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨c' u, by rw [← h.2.1, h.rightInverse u]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨c u, h.2.1 u⟩

/-- Exchanging the two points is symmetric. -/
protected theorem symm (h : IsExchangedGlueing G G') : IsExchangedGlueing G' G :=
  ⟨h.rightInverse, fun u => by rw [← h.2.1, h.rightInverse u], fun y hy =>
    (h.2.2 y (by rwa [← h.range_seam])).symm⟩

/-- The labels `μ` and `μ̂` at the two points for the one order are the labels `μ̂` and `μ` for the
other. -/
theorem label_eq {Λ : Type} [LabelSet Λ] (h : IsExchangedGlueing G G') (l : S'.points → Λ)
    (μ : Λ) : G'.label l (LabelSet.dual μ) = G.label l μ := funext fun x => by
  by_cases hp : x = p
  · rw [hp, G.label_left, G'.label_right, LabelSet.dual_dual]
  by_cases hq : x = q
  · rw [hq, G.label_right, G'.label_left]
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hp hq
  rw [G.label_collapse l μ y x hy, G'.label_collapse l _ y x
    ((h.2.2 y ((G.mem_points_iff y).1 y.2).1).trans hy)]

end IsExchangedGlueing

end FurtherNotions

end
