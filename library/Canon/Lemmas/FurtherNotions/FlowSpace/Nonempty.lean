/-
Every word-hyperbolic group has a flow space.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.BoundaryRays
import Canon.Lemmas.FurtherNotions.FlowSpace.GromovProjection
import Canon.Lemmas.FurtherNotions.FlowSpace.OrbitMetric
import Canon.Lemmas.FurtherNotions.FlowSpace.RayOrbit
import Canon.Lemmas.FurtherNotions.FlowSpace.WordMetric
import Canon.FurtherNotions.AnosovFlow.FlowSpace

/-!
# Existence of flow spaces

The space of pairs of distinct points at infinity times the real line, on which the group acts
through a cocycle that measures how far an element moves along the line between the two points, is
a flow space of a word-hyperbolic group.  The exchange of the two points reverses the flow.

## Main results

* `FurtherNotions.FlowSpace.nonempty`: a word-hyperbolic group has a flow space.
-/

open Set Filter Topology
open DehnFilling (wordMetric)

universe u

namespace FurtherNotions.FlowSpace

variable {G : Type u} [Group G] {S : Set G}

/-- **Existence of flow spaces.**  A word-hyperbolic group has a flow space, whichever finite
generating set the word metric is taken from. -/
theorem nonempty (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) : Nonempty (FlowSpace.{u, u} S) := by
  let _ := wordMetric hSg
  obtain ⟨δ, hδ⟩ := exists_isHyperbolicMetric hG hS hSg
  obtain ⟨Z, _, _, _, _, ι, κ, hZ⟩ := hδ.exists_twinCompactification
  obtain ⟨ψ, χ, R₁, R₂, h𝓌⟩ := hZ.exists_weights hδ
  have hd (g h : G) : dist g h = FockGoncharov.wordLength S (g⁻¹ * h) := by
    rw [← dist_one_eq_wordLength hSg, ← SimpleGraph.dist_mulCayley_eq_dist_one hSg]
    rfl
  obtain ⟨Φ, hΦ1, hΦ⟩ := hZ.exists_homeomorph hδ hd
  obtain ⟨X, _, _, _, _, e, R, hR, hRg, he1, he2, hfin, ⟨L, C, hLC⟩, K, hK, hKc, c, hc⟩ :=
    h𝓌.exists_space
  let Ψ : lines ι κ ≃ₜ {p : GromovBoundary S × GromovBoundary S // p.1 ≠ p.2} :=
    { toFun q := ⟨(Φ.symm ⟨q.1.2, q.2.2.1⟩, Φ.symm ⟨q.1.1, q.2.1⟩), fun h => q.2.2.2
        (congrArg Subtype.val (Φ.symm.injective h)).symm⟩
      invFun p := ⟨(Φ p.1.2, Φ p.1.1), (Φ p.1.2).2, (Φ p.1.1).2, fun h =>
        p.2 (Φ.injective (Subtype.ext h)).symm⟩
      left_inv q := by simp
      right_inv p := by simp
      continuous_toFun := Continuous.subtype_mk
        ((Φ.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).prodMk
          (Φ.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _))) _
      continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  have he2' : ∀ (g : G) x, (e (g • x)).2 = (e x).2 - oddShift ι ψ χ 1 g⁻¹ (e x).1 := fun g x => by
    rw [← he2, inv_inv]
  -- the orbit of `u` is near the translates of `u` by a ray near the elements that it meets
  have near : ∀ (u : X) (r : GeodesicRay S) (D : ℝ) (P : ℝ → Prop),
      (∀ t, P t → ∀ g : G, g⁻¹ • e.symm ((e u).1, t + (e u).2) ∈ K → ∃ n, dist g (r.1 n) ≤ D) →
      ∃ D', ∀ t, P t → ∃ n, dist (e.symm ((e u).1, t + (e u).2)) (r.1 n • u) ≤ D' := by
    intro u r D P h
    obtain ⟨g₀, hg₀⟩ := hKc u
    refine ⟨D + dist 1 g₀ + c, fun t ht => ?_⟩
    obtain ⟨g, hg⟩ := hKc (e.symm ((e u).1, t + (e u).2))
    obtain ⟨n, hn⟩ := h t ht g hg
    have h1 := hc g (r.1 n * g₀) _ _ hg hg₀
    have h2 := hδ.dist_mul (r.1 n) 1 g₀
    rw [smul_inv_smul, mul_smul, smul_inv_smul] at h1
    rw [mul_one] at h2
    exact ⟨n, by linarith [(abs_le.1 h1).2, dist_triangle g (r.1 n) (r.1 n * g₀)]⟩
  obtain ⟨ε, hε, T, hT⟩ := exists_bounds (hK.image e.continuous)
  refine ⟨{
    finite := hS
    closure_eq_top := hSg
    Point := X
    exists_fourPoint := hδ.exists_fourPoint hKc hc
    properlyDiscontinuousSMul := ⟨fun {A B} hA hB => (hfin _ (hA.union hB)).subset ?_⟩
    compactSpace := ⟨?_⟩
    exists_dist_smul_le u := ?_
    flow :=
      { toFun t x := e.symm ((e x).1, t + (e x).2)
        cont' := by fun_prop
        map_add' s t x := by simp [add_assoc]
        map_zero' x := by simp }
    flow_smul t g x := e.injective (Prod.ext (Subtype.ext ?_) ?_)
    reverse := R
    reverse_reverse u := e.injective (by rw [hR, hR, reversal_reversal])
    reverse_smul := hRg
    reverse_flow t u := e.injective ?_
    ends := fun u => Ψ (e u).1
    isQuotientMap_ends := ?_
    ends_eq_ends_iff := fun u v => ⟨fun h => ⟨(e v).2 - (e u).2, e.injective ?_⟩, ?_⟩
    ends_smul := fun g u =>
      Prod.ext (Φ.injective (Subtype.ext ?_)) (Φ.injective (Subtype.ext ?_))
    isQuasiIsometricEmbedding_flow := fun u => ⟨max 1 L, |C|, ?_⟩
    exists_dist_le_of_nonneg := ?_
    exists_dist_le_of_nonpos := ?_ }⟩
  · rintro g ⟨_, ⟨x, hx, rfl⟩, hgx⟩
    exact ⟨x, Or.inl hx, Or.inr hgx⟩
  · convert! hK.image (continuous_quotient_mk' (s := MulAction.orbitRel G X))
    refine (eq_univ_of_forall fun x => ?_).symm
    induction x using Quotient.inductionOn with
    | h x =>
      obtain ⟨g, hg⟩ := hKc x
      exact ⟨_, hg, Quotient.sound ⟨g⁻¹, rfl⟩⟩
  · obtain ⟨C, hC⟩ := hδ.exists_abs_dist_smul_sub_le hKc hc u
    refine ⟨1, C, fun g => ?_⟩
    have h1 := abs_le.1 (hC g)
    rw [hd, inv_one, one_mul] at h1
    constructor <;> linarith
  · change ((e (e.symm ((e (g • x)).1, _))).1 : Z × Z) = (e (g • e.symm ((e x).1, _))).1
    rw [he1, e.apply_symm_apply, e.apply_symm_apply, he1]
  · change (e (e.symm (_, t + (e (g • x)).2))).2 = (e (g • e.symm (_, t + (e x).2))).2
    rw [he2', e.apply_symm_apply, he2', e.apply_symm_apply, add_sub_assoc]
  · change e (R (e.symm ((e u).1, t + (e u).2))) = e (e.symm ((e (R u)).1, -t + (e (R u)).2))
    rw [hR, e.apply_symm_apply, e.apply_symm_apply, hR]
    exact Prod.ext rfl (neg_add _ _)
  · exact Ψ.isQuotientMap.comp
      ((isOpenMap_fst.isQuotientMap continuous_fst Prod.fst_surjective).comp e.isQuotientMap)
  · change e (e.symm ((e u).1, _)) = e v
    rw [e.apply_symm_apply, Ψ.injective h, sub_add_cancel]
  · rintro ⟨t, rfl⟩
    change Ψ (e u).1 = Ψ (e (e.symm ((e u).1, _))).1
    rw [e.apply_symm_apply]
  · change (Φ (Φ.symm _) : Z) = Φ (g • Φ.symm _)
    rw [hΦ1, Φ.apply_symm_apply, Φ.apply_symm_apply]
    exact congrArg Prod.snd (he1 g u)
  · change (Φ (Φ.symm _) : Z) = Φ (g • Φ.symm _)
    rw [hΦ1, Φ.apply_symm_apply, Φ.apply_symm_apply]
    exact congrArg Prod.fst (he1 g u)
  · refine ⟨le_max_left _ _, abs_nonneg C, fun s t => ?_, fun s t => ?_⟩
    all_goals
      have h1 := hLC (e.symm ((e u).1, s + (e u).2)) (e.symm ((e u).1, t + (e u).2)) (by simp)
      simp only [e.apply_symm_apply, add_sub_add_right_eq_sub] at h1
      have h2 := le_abs_self C
      have h3 := le_max_left 1 L
    · change _ ≤ dist (e.symm ((e u).1, s + (e u).2)) (e.symm ((e u).1, t + (e u).2))
      rw [sub_le_iff_le_add, inv_mul_le_iff₀ (by linarith), Real.dist_eq]
      nlinarith [le_max_right 1 L, abs_nonneg C,
        dist_nonneg (x := e.symm ((e u).1, s + (e u).2)) (y := e.symm ((e u).1, t + (e u).2))]
    · refine h1.1.trans ?_
      rw [Real.dist_eq]
      nlinarith [abs_nonneg (s - t)]
  · intro u r hr
    have h1 : Tendsto (ι ∘ r.1) atTop (𝓝 (e u).1.1.2) := by
      have := (hΦ r).1
      rwa [hr, show (Ψ (e u).1).1.1 = Φ.symm ⟨(e u).1.1.2, (e u).1.2.2.1⟩ from rfl,
        Φ.apply_symm_apply] at this
    obtain ⟨D, hD⟩ := h𝓌.exists_near_ray_front (dist_ray hd r) (e u).1.2 h1 hε
      (T - (e u).2)
    refine near u r D (0 ≤ ·) fun t ht g hg => ?_
    have h2 := hT _ (mem_image_of_mem e hg)
    rw [he2, he1, e.apply_symm_apply] at h2
    exact hD g h2.1 (by linarith [(abs_le.1 h2.2).2])
  · intro u r hr
    have h1 : Tendsto (ι ∘ r.1) atTop (𝓝 (e u).1.1.1) := by
      have := (hΦ r).1
      rwa [hr, show (Ψ (e u).1).1.2 = Φ.symm ⟨(e u).1.1.1, (e u).1.2.1⟩ from rfl,
        Φ.apply_symm_apply] at this
    obtain ⟨D, hD⟩ := h𝓌.exists_near_ray_back (dist_ray hd r) (e u).1.2 h1 hε
      (T + (e u).2)
    refine near u r D (· ≤ 0) fun t ht g hg => ?_
    have h2 := hT _ (mem_image_of_mem e hg)
    rw [he2, he1, e.apply_symm_apply] at h2
    exact hD g h2.1 (by linarith [(abs_le.1 h2.2).1])

end FurtherNotions.FlowSpace
