/-
The ring in the join of a cylinder.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeNeck

/-!
# The ring in the join

The join of the cylinder over a three-manifold consists of the complement of the slits and of the
product of a surface and the punctured plane.  In polar coordinates the second part is a cylinder
over the product of the surface and the circle.

## Main results

* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.preservesAt_right`: the second part is oriented
  like the tubes.
* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.exists_ring`: polar coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Topology Function Real Manifold
open Manifold3 (realLine IsMappingTorusMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' K Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] [IsManifold (𝓡 3) ∞ K]
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]

variable {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oK : Manifold.Orientation (𝓡 3) K}
  {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}
  {q : S × ℝ → K} {e : K ≃ₜ S × Circle}

omit [IsManifold (𝓡 2) ∞ S] in
/-- The second part of the join is the crosswise map. -/
theorem IsCylinderJoin.apply_eq_cross (h : IsCylinderJoin o oZ u i r t) {x : S × ℂ} (hx : x.2 ≠ 0)
    (hx1 : ‖x.2‖ ≠ 1) : r x = i (cross (collarTube u) x) := by
  rw [cross]
  split_ifs with h1
  · exact h.apply_eq_inl x.1 x.2 h1
  · exact h.apply_eq_inr x.1 x.2 hx (lt_of_le_of_ne (not_lt.1 h1) hx1)

/-- The second part of the join is oriented like the tubes. -/
theorem IsCylinderJoin.preservesAt_right (hΨ : IsCrossing oS o o' u v Ψ)
    (h : IsCylinderJoin o oZ u i r t)
    {oP : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℂ)) (S × ℂ)}
    (hoP : (realLine.prod (oS.prod realLine)).Preserves oP (planeProd (𝓡 2) S).symm)
    {x : S × ℂ} (hx : x.2 ≠ 0) : oP.PreservesAt oZ r x := by
  have hΦ := isTubePair_collarTube hΨ.isReglued.isOpenEmbedding_source hΨ.source_inl hΨ.source_inr
  have key {x : S × ℂ} (hx : x.2 ≠ 0) (hx1 : ‖x.2‖ ≠ 1) : oP.PreservesAt oZ r x := by
    have h1 : cross (collarTube u) x ∈ i.source := by
      rw [h.source_left]
      exact cross_notMem hΦ hx hx1
    have h2 := (h.preservesAt_left _ h1).comp (preservesAt_cross hΦ
      (preserves_collar hoP hΨ.source_inl hΨ.preserves_inl)
      (preserves_collar hoP hΨ.source_inr hΨ.preserves_inr) hx hx1)
      ((h.contMDiffOn_left.contMDiffAt (i.open_source.mem_nhds h1)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_cross hΦ hx hx1).mdifferentiableAt (by simp))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_ne hx,
      continuous_snd.norm.continuousAt.eventually_ne hx1] with y hy hy1
    exact (h.apply_eq_cross hy hy1).symm
  by_cases hx1 : ‖x.2‖ = 1
  swap
  · exact key hx hx1
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (isLocalDiffeomorphAt_of_symm_contMDiffOn r h.contMDiffOn_right h.contMDiffOn_symm_right
      (h.source_right ▸ hx)) ?_
  have h1 : Filter.Tendsto (fun a : ℝ => (x.1, (a : ℂ) * x.2)) (𝓝[>] 1) (𝓝 x) := by
    refine Filter.Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ ?_) nhdsWithin_le_nhds
    simp
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha : 1 < a := ha
  refine key (mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) hx) ?_
  rw [norm_mul, hx1, mul_one, Complex.norm_real, norm_of_nonneg (by linarith)]
  exact ha.ne'

/-- The product of the surface and the punctured plane is a cylinder over the product of the surface
and the circle. -/
theorem IsCylinderJoin.exists_ring (hΨ : IsCrossing oS o o' u v Ψ)
    (h : IsCylinderJoin o oZ u i r t) (hq : IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q)
    (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * π * x)))) :
    ∃ c : OpenPartialHomeomorph (ℝ × K) Z, c.source = univ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c c.source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c.symm c.target ∧
      (∀ q, (realLine.prod oK).PreservesAt oZ c q) ∧
      ∀ q, c q = r ((e q.2).1, (exp (2 * π * q.1) : ℝ) * (e q.2).2) := by
  obtain ⟨oP, hoP⟩ := exists_orientation_prod_plane oS
  let N (p : ℝ × K) : Z := r ((e p.2).1, (exp (2 * π * p.1) : ℝ) * (e p.2).2)
  have h0 (p : ℝ × K) : ((exp (2 * π * p.1) : ℝ) * (e p.2).2 : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (exp_pos _).ne') (Circle.coe_ne_zero _)
  have hN (p : ℝ × K) := isLocalDiffeomorphAt_polar (p := p) hoP hq he (N := N) (fun _ => rfl)
    (isLocalDiffeomorphAt_of_symm_contMDiffOn r h.contMDiffOn_right h.contMDiffOn_symm_right
      (h.source_right ▸ h0 p)) (h.preservesAt_right hΨ hoP (h0 p))
  have hinj : InjOn N univ := fun p _ p' _ hp => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (r.injOn (h.source_right ▸ h0 p) (h.source_right ▸ h0 p') hp)
    have h3 := congrArg norm h2
    have h4 := congrArg direction h2
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos _).le,
      exp_eq_exp, mul_right_inj' two_pi_pos.ne'] at h3
    simp only [direction_real_mul (exp_pos _)] at h4
    exact Prod.ext h3 (e.injective (Prod.ext h1 h4))
  rcases isEmpty_or_nonempty K with hK | hK
  · have hZ : IsEmpty Z := ⟨fun z => hK.false (e.symm ((r.symm z).1, 1))⟩
    exact ⟨(Homeomorph.empty).toOpenPartialHomeomorph, rfl, fun p => isEmptyElim p,
      fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  · obtain ⟨c, h1, -, h3, h4, h5⟩ := exists_openPartialHomeomorph_of_injOn isOpen_univ hinj
      fun p _ => (hN p).1
    exact ⟨c, h1, h4, h5, fun p => h3 ▸ (hN p).2, fun p => congrFun h3 p⟩

end FurtherProofs.InstantonKnot.Join
