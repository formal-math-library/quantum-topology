/-
The topology of a double cover of the ball branched along a surface.
-/
import Canon.Lemmas.BranchedCover.EvenlyCovered
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Manifold.BranchedDoubleCoverBall
import Mathlib.Topology.Homotopy.Lifting

/-!
# The topology of a branched double cover of the ball

A double cover of the ball branched along a properly embedded surface `B'` is a covering with two
sheets off `B'`, has one point over each point of `B'`, and has no section over the rest of a
neighbourhood of a point of `B'`: in the chart at that point a small loop round `B'` lifts to half
a turn.  A map into the compact covering space is continuous at a point as soon as its composite
with the projection is and its cluster values there are the value.

## Main definitions

* `Knot.GordonLitherland.IsBranchedCover B' π`: these topological properties.

## Main results

* `Manifold.IsBranchedDoubleCoverOfBall.isBranchedCover`.
* `Knot.GordonLitherland.IsBranchedCover.tendsto_lift`: the criterion.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Knot.GordonLitherland

variable {M : Type*} [TopologicalSpace M]

/-- The map `π` has the topological properties of a double cover of the closed ball branched
along `B'`. -/
structure IsBranchedCover (B' : Set E4) (π : M → E4) : Prop where
  /-- The projection is continuous. -/
  continuous : Continuous π
  /-- Its image is the ball. -/
  range_eq : range π = closedBall 0 1
  /-- Off `B'` it is a covering. -/
  isCoveringMap : IsCoveringMap ((closedBall (0 : E4) 1 \ B').restrictPreimage π)
  /-- Off `B'` it has two sheets. -/
  natCard_fiber : ∀ y ∈ closedBall (0 : E4) 1 \ B', Nat.card (π ⁻¹' {y}) = 2
  /-- Over `B'` it has one. -/
  eq_of_mem : ∀ q q', π q ∈ B' → π q' = π q → q' = q
  /-- Near a point of `B'` it has no section off `B'`. -/
  not_exists_section : ∀ x ∈ B', ∀ N ∈ 𝓝 x,
    ¬∃ s : E4 → M, ContinuousOn s (N ∩ (closedBall 0 1 \ B')) ∧
      ∀ y ∈ N ∩ (closedBall 0 1 \ B'), π (s y) = y

/-- The square root of a circle winding once does not close up. -/
theorem not_exists_continuousOn_sq_eq_exp {r : ℝ} (hr : r ≠ 0) :
    ¬∃ w : ℝ → ℂ, ContinuousOn w (Icc 0 (2 * Real.pi)) ∧ w (2 * Real.pi) = w 0 ∧
      ∀ t ∈ Icc 0 (2 * Real.pi), w t ^ 2 = (r : ℂ) * Complex.exp (t * Complex.I) := by
  rintro ⟨w, hw, hper, hsq⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.2 (by positivity)
  have h1 : (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := right_mem_Icc.2 (by positivity)
  set g : ℝ → ℂ := fun t => w t * Complex.exp (-(t / 2 : ℂ) * Complex.I) with hg
  have hgc : ContinuousOn g (Icc 0 (2 * Real.pi)) :=
    hw.mul (Continuous.continuousOn (by fun_prop))
  have hg2 : ∀ t ∈ Icc 0 (2 * Real.pi), g t ^ 2 = r := by
    intro t ht
    rw [hg, mul_pow, hsq t ht, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    rw [show (t : ℂ) * Complex.I + ((2 : ℕ) : ℂ) * (-(t / 2 : ℂ) * Complex.I) = 0 by
        push_cast; ring,
      Complex.exp_zero, mul_one]
  have hor : ∀ t ∈ Icc 0 (2 * Real.pi), g t = g 0 ∨ g t = -g 0 := fun t ht =>
    sq_eq_sq_iff_eq_or_eq_neg.1 ((hg2 t ht).trans (hg2 0 h0).symm)
  have hne : g 0 ≠ 0 := fun h => by
    have := hg2 0 h0
    rw [h, zero_pow two_ne_zero] at this
    exact hr (Complex.ofReal_eq_zero.1 this.symm)
  have hconst := isPreconnected_Icc.constant_of_mapsTo (T := ({g 0, -g 0} : Set ℂ))
    (Set.toFinite _).isDiscrete hgc (fun t ht => by simpa using hor t ht) h1 h0
  have e : g (2 * Real.pi) = -g 0 := by
    have h2 : -(((2 * Real.pi : ℝ) : ℂ) / 2) * Complex.I = -(Real.pi * Complex.I) := by
      push_cast
      ring
    simp only [hg, hper, h2, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  rw [e] at hconst
  exact hne (CharZero.eq_neg_self_iff.1 hconst.symm)

namespace IsBranchedCover

variable {B' : Set E4} {π : M → E4}

/-- The values are in the ball. -/
theorem mem_closedBall (h : IsBranchedCover B' π) (q : M) : π q ∈ closedBall (0 : E4) 1 :=
  h.range_eq ▸ mem_range_self q

/-- Every point of the ball is a value. -/
theorem exists_eq (h : IsBranchedCover B' π) {y : E4} (hy : y ∈ closedBall (0 : E4) 1) :
    ∃ q, π q = y := by
  rwa [← h.range_eq] at hy

/-- A map into the covering space converges to `q` when its composite converges to the image of
`q` and `q` is its only cluster value over that point. -/
theorem tendsto_lift [CompactSpace M] (h : IsBranchedCover B' π) {Z : Type*} {l : Filter Z}
    {g : Z → M} {q : M} (hπ : Tendsto (π ∘ g) l (𝓝 (π q)))
    (huniq : ∀ q', π q' = π q → MapClusterPt q' l g → q' = q) : Tendsto g l (𝓝 q) := by
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun _ => trivial)
    fun q' _ hq' => huniq q' ?_ hq'
  obtain ⟨u, hu, hu'⟩ := mapClusterPt_iff_ultrafilter.1 hq'
  exact tendsto_nhds_unique ((h.continuous.tendsto q').comp hu') (hπ.mono_left hu)

/-- Over the branch set a map is continuous when its composite is. -/
theorem tendsto_lift_of_mem [CompactSpace M] (h : IsBranchedCover B' π) {Z : Type*}
    {l : Filter Z} {g : Z → M} {q : M} (hq : π q ∈ B')
    (hπ : Tendsto (π ∘ g) l (𝓝 (π q))) : Tendsto g l (𝓝 q) :=
  h.tendsto_lift hπ fun q' h1 _ => h.eq_of_mem q q' hq h1

end IsBranchedCover

end Knot.GordonLitherland

namespace Manifold.IsBranchedDoubleCoverOfBall

open Knot.GordonLitherland

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M] {o : Orientation (𝓡∂ 4) M} {π : M → E4} {F : Set E4}

/-- The squaring map has one preimage at a point of the plane. -/
theorem eq_of_normalSquare_eq {v w : E4} (hw : w 2 = 0 ∧ w 3 = 0)
    (h : normalSquare v = w) : v = w := by
  have e0 : v 0 = w 0 := by simpa [normalSquare] using congrArg (· 0) h
  have e1 : v 1 = w 1 := by simpa [normalSquare] using congrArg (· 1) h
  have e2 : v 2 ^ 2 - v 3 ^ 2 = w 2 := by simpa [normalSquare] using congrArg (· 2) h
  have e3 : 2 * v 2 * v 3 = w 3 := by simpa [normalSquare] using congrArg (· 3) h
  rw [hw.1] at e2
  rw [hw.2] at e3
  have h2 : v 2 = 0 := by
    rcases mul_eq_zero.1 e3 with h | h
    · linarith
    · rw [h] at e2
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have h3 : v 3 = 0 := by
    rw [h2] at e2
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  ext k
  fin_cases k
  exacts [e0, e1, h2.trans hw.1.symm, h3.trans hw.2.symm]

/-- A branched double cover of the ball has the topological properties. -/
theorem isBranchedCover (h : IsBranchedDoubleCoverOfBall o π F) : IsBranchedCover F π := by
  obtain ⟨hT2, hcomp, hsmooth, hrange, -, hcov, -, hchart⟩ := h
  have hc : Continuous π := hsmooth.continuous
  have hball : ∀ q, π q ∈ closedBall (0 : E4) 1 := fun q => hrange ▸ mem_range_self q
  have hrest : ∀ x : ↥(closedBall (0 : E4) 1 \ F),
      IsEvenlyCovered ((closedBall (0 : E4) 1 \ F).restrictPreimage π) x (Fin 2) := by
    intro x
    obtain ⟨hI, V, hxV, hV, -, Hm, hH⟩ := hcov ⟨x, x.2.1⟩ x.2.2
    set j : ↥(closedBall (0 : E4) 1 \ F) → ↥(closedBall (0 : E4) 1) := fun z => ⟨z, z.2.1⟩
    have hj : Continuous j := by fun_prop
    have key : ∀ p : ↥V × Fin 2, π (Hm.symm p).1.1 = p.1.1.1 := fun p => by
      have e := congrArg Subtype.val (hH (Hm.symm p))
      rw [Homeomorph.apply_symm_apply] at e
      exact e.symm
    refine ⟨hI, j ⁻¹' V, hxV, hV.preimage hj,
      (hV.preimage hj).preimage hc.restrictPreimage, ?_, fun e => ?_⟩
    · exact
        { toFun := fun e => (⟨(closedBall (0 : E4) 1 \ F).restrictPreimage π e.1, e.2⟩,
            (Hm ⟨⟨e.1.1, hball _⟩, e.2⟩).2)
          invFun := fun p => ⟨⟨(Hm.symm (⟨j p.1.1, p.1.2⟩, p.2)).1.1, by
              rw [mem_preimage, key]
              exact p.1.1.2⟩, by
              rw [mem_preimage, mem_preimage]
              have hk := key (⟨j p.1.1, p.1.2⟩, p.2)
              refine (congrArg (· ∈ V) (Subtype.ext ?_ : _ = j p.1.1)).mpr p.1.2
              exact hk⟩
          left_inv := fun e => by
            apply Subtype.ext
            apply Subtype.ext
            have e1 : Hm ⟨⟨e.1.1, hball _⟩, e.2⟩ =
                (⟨j ((closedBall (0 : E4) 1 \ F).restrictPreimage π e.1), e.2⟩,
                  (Hm ⟨⟨e.1.1, hball _⟩, e.2⟩).2) := Prod.ext (Subtype.ext (hH _)) rfl
            exact congrArg (fun p => p.1.1) ((Homeomorph.symm_apply_eq Hm).2 e1.symm)
          right_inv := fun p => by
            have hk : (Hm.symm (⟨j p.1.1, p.1.2⟩, p.2)).1.1 ∈
                π ⁻¹' (closedBall (0 : E4) 1 \ F) := by
              rw [mem_preimage, key]
              exact p.1.1.2
            refine Prod.ext (Subtype.ext (Subtype.ext (?_ :
              ((closedBall (0 : E4) 1 \ F).restrictPreimage π ⟨_, hk⟩ : E4) = p.1.1.1))) ?_
            · exact key (⟨j p.1.1, p.1.2⟩, p.2)
            exact (congrArg Prod.snd (Homeomorph.apply_symm_apply Hm (⟨j p.1.1, p.1.2⟩, p.2)) :)
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
    · rfl
  refine ⟨hc, hrange, fun x => (hrest x).to_isEvenlyCovered_preimage, fun y hy => ?_,
    fun q q' hq hqq => ?_, ?_⟩
  · have := (hrest ⟨y, hy⟩).natCard_fiber
    rw [Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin] at this
    rw [← this]
    exact Nat.card_congr
      { toFun := fun q =>
          ⟨⟨q.1, by rw [mem_preimage, (q.2 : π q.1 = y)]; exact hy⟩, Subtype.ext q.2⟩
        invFun := fun q => ⟨q.1.1, congrArg Subtype.val q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · obtain ⟨φ, -, hxs, -, hφF, e, -, hes, -, heq⟩ := hchart _ hq
    have hq1 : q ∈ e.source := by rw [hes]; exact hxs
    have hq2 : q' ∈ e.source := by rw [hes, mem_preimage, hqq]; exact hxs
    have hplane := (hφF ▸ mem_image_of_mem φ (show π q ∈ φ.source ∩ F from ⟨hxs, hq⟩) :
      φ (π q) ∈ φ.target ∩ _).2.2
    apply (e.extend (𝓡∂ 4)).injOn (by simpa using hq2) (by simpa using hq1)
    rw [eq_of_normalSquare_eq hplane (heq q hq1).symm,
      eq_of_normalSquare_eq hplane ((heq q' hq2).symm.trans (congrArg φ hqq))]
  · rintro x hx N hN ⟨s, hs, hsπ⟩
    obtain ⟨φ, -, hxs, hφB, hφF, e, -, hes, -, heq⟩ := hchart x hx
    set a := φ x with ha
    obtain ⟨-, ha0, ha2, ha3⟩ :=
      (hφF ▸ mem_image_of_mem φ (show x ∈ φ.source ∩ F from ⟨hxs, hx⟩) : a ∈ φ.target ∩ _)
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (φ.open_target.mem_nhds (φ.map_source hxs))
      ((φ.continuousAt_symm (φ.map_source hxs)).preimage_mem_nhds (by rwa [φ.left_inv hxs])))
    set L : ℝ → E4 := fun t => !₂[a 0, a 1, ε / 2 * Real.cos t, ε / 2 * Real.sin t] with hL
    have hLN : ∀ t, L t ∈ φ.target ∩ φ.symm ⁻¹' N := fun t => hεN (by
      have hd : dist (L t) a = ε / 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
        simp [hL, ha2, ha3, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]
        rw [Real.sqrt_sq (by positivity), abs_of_pos hε]
      rw [mem_ball, hd]
      linarith)
    have hLt := fun t => (hLN t).1
    have hΓ : ∀ t, φ.symm (L t) ∈ φ.source ∧
        φ.symm (L t) ∈ N ∩ (closedBall (0 : E4) 1 \ F) := by
      intro t
      refine ⟨φ.map_target (hLt t), (hLN t).2, ?_⟩
      obtain ⟨z, ⟨hz, hzB⟩, he⟩ : L t ∈ φ '' (φ.source ∩ closedBall 0 1) := by
        rw [hφB]
        exact ⟨hLt t, by simpa [hL] using ha0⟩
      rw [← he, φ.left_inv hz]
      refine ⟨hzB, fun hzF => ?_⟩
      obtain ⟨-, -, h2, h3⟩ :=
        (hφF ▸ mem_image_of_mem φ (show z ∈ φ.source ∩ F from ⟨hz, hzF⟩) : φ z ∈ φ.target ∩ _)
      rw [he] at h2 h3
      simp [hL] at h2 h3
      have h4 := Real.cos_sq_add_sin_sq t
      rw [h2.resolve_left hε.ne', h3.resolve_left hε.ne'] at h4
      norm_num at h4
    have hΓc : Continuous fun t => φ.symm (L t) :=
      φ.continuousOn_symm.comp_continuous (by fun_prop) hLt
    have hsrc : ∀ t, s (φ.symm (L t)) ∈ e.source := fun t => by
      rw [hes, mem_preimage, hsπ _ (hΓ t).2]
      exact (hΓ t).1
    have hEc : Continuous fun t => e.extend (𝓡∂ 4) (s (φ.symm (L t))) :=
      (e.continuousOn_extend (I := 𝓡∂ 4)).comp_continuous
        (hs.comp_continuous hΓc fun t => (hΓ t).2) (fun t => by simpa using hsrc t)
    refine not_exists_continuousOn_sq_eq_exp (half_pos hε).ne' ⟨fun t =>
      ⟨e.extend (𝓡∂ 4) (s (φ.symm (L t))) 2, e.extend (𝓡∂ 4) (s (φ.symm (L t))) 3⟩,
      Continuous.continuousOn ?_, ?_, fun t _ => ?_⟩
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (((EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).continuous.comp hEc).prodMk
          ((EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).continuous.comp hEc))
    · have eL : L (2 * Real.pi) = L 0 := by simp [hL]
      simp only [eL]
    · have hk := heq _ (hsrc t)
      rw [hsπ _ (hΓ t).2, φ.right_inv (hLt t)] at hk
      have h2 := congrArg (fun v : E4 => v 2) hk
      have h3 := congrArg (fun v : E4 => v 3) hk
      simp [hL, normalSquare] at h2 h3
      apply Complex.ext
      · simp [sq, Complex.exp_ofReal_mul_I_re]
        linear_combination -h2
      · simp [sq, Complex.exp_ofReal_mul_I_im]
        linear_combination -h3

end Manifold.IsBranchedDoubleCoverOfBall
