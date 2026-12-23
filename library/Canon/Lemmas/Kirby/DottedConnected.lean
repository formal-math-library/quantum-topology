/-
Manifolds presented by framed links with dotted components are connected.
-/
import Canon.Lemmas.Kirby.DottedCircleChart
import Canon.Lemmas.Topology.DiffOfCollar

/-!
# Connectedness of the manifolds presented by links with dotted components

The unit disc without finitely many disjoint open discs is connected: the discs are removed one
after the other, and removing a disc does not disconnect, because the points near the disc lie
in an annulus around it, which is connected.  Hence the hollow ball of a configuration of discs
is connected, the hollowed trace is connected, as a union of the hollow ball and of handles that
meet it, and a manifold presented by a framed link with dotted components is connected.

## Main results

* `Kirby.IsDotConfiguration.isPreconnected_hollowDisc`,
  `Kirby.IsDotConfiguration.isPreconnected_hollowBall`: the disc with holes and the hollow ball
  of a configuration are connected.
* `Kirby.Trace.isPreconnected_hollow`: the hollowed trace is connected.
* `Kirby.IsDottedPresentation.connectedSpace`: a manifold presented by a framed link with dotted
  components is connected.
-/

open scoped Manifold ContDiff
open Metric Set Topology

namespace Kirby

/-- The closed unit disc of `ℂ` without the open discs of radius `ε` about the points of `S`. -/
def hollowDisc (S : Set ℂ) (ε : ℝ) : Set ℂ := {w | ‖w‖ ≤ 1 ∧ ∀ a ∈ S, ε ≤ ‖w - a‖}

/-- A closed annulus of `ℂ` is connected. -/
theorem isPreconnected_annulus (a : ℂ) (r R : ℝ) :
    IsPreconnected {w : ℂ | r ≤ ‖w - a‖ ∧ ‖w - a‖ ≤ R} := by
  by_cases hr : 0 ≤ r
  · have h : {w : ℂ | r ≤ ‖w - a‖ ∧ ‖w - a‖ ≤ R} =
        (fun x : ℝ × ℝ => a + (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)) ''
          (Icc r R ×ˢ univ) := by
      ext w
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(‖w - a‖, Complex.arg (w - a)), ⟨⟨h1, h2⟩, mem_univ _⟩, ?_⟩
        simp only
        rw [Complex.norm_mul_exp_arg_mul_I]
        ring
      · rintro ⟨x, ⟨⟨h1, h2⟩, -⟩, rfl⟩
        have h0 : 0 ≤ x.1 := hr.trans h1
        simp only [mem_ofPred_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg h0, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨h1, h2⟩
    rw [h]
    refine IsPreconnected.image ((convex_Icc r R).isPreconnected.prod isPreconnected_univ) _
      (Continuous.continuousOn ?_)
    fun_prop
  · have h : {w : ℂ | r ≤ ‖w - a‖ ∧ ‖w - a‖ ≤ R} = closedBall a R := by
      ext w
      simp only [mem_ofPred_eq, mem_closedBall, dist_eq_norm]
      exact ⟨fun h => h.2, fun h => ⟨(not_le.1 hr).le.trans (norm_nonneg _), h⟩⟩
    rw [h]
    exact (convex_closedBall a R).isPreconnected

/-- The unit disc without the open discs of a configuration is connected. -/
theorem IsDotConfiguration.isPreconnected_hollowDisc {S : Set ℂ} {ε : ℝ}
    (h : IsDotConfiguration S ε) : IsPreconnected (hollowDisc S ε) := by
  obtain ⟨hfin, hε, hin, hsep⟩ := h
  induction S, hfin using Set.Finite.induction_on with
  | empty =>
    have h0 : hollowDisc ∅ ε = closedBall 0 1 := by
      ext w
      simp [hollowDisc]
    rw [h0]
    exact (convex_closedBall 0 1).isPreconnected
  | @insert a S ha hS ih =>
    have hX := ih (fun b hb => hin b (mem_insert_of_mem a hb))
      (fun b hb c hc => hsep b (mem_insert_of_mem a hb) c (mem_insert_of_mem a hc))
    have hpos : ∀ b ∈ S, 0 < ‖a - b‖ - 2 * ε := fun b hb =>
      sub_pos.2 (hsep a (mem_insert a S) b (mem_insert_of_mem a hb)
        fun hab => ha (hab ▸ hb))
    obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ S, δ ≤ ‖a - b‖ - 2 * ε := by
      have := hS.to_subtype
      rcases isEmpty_or_nonempty S with hι | hι
      · exact ⟨1, one_pos, fun b hb => (hι.false ⟨b, hb⟩).elim⟩
      · obtain ⟨b₀, hb₀⟩ := Finite.exists_min fun b : S => ‖a - (b : ℂ)‖ - 2 * ε
        exact ⟨_, hpos b₀ b₀.2, fun b hb => hb₀ ⟨b, hb⟩⟩
    have ha1 := hin a (mem_insert a S)
    set ε' : ℝ := ε + min δ (1 - ‖a‖ - ε) with hε'
    have hmin : 0 < min δ (1 - ‖a‖ - ε) := lt_min hδ (by linarith)
    have hεε' : ε < ε' := by linarith
    have hε'1 : ‖a‖ + ε' ≤ 1 := by
      have := min_le_right δ (1 - ‖a‖ - ε)
      linarith
    have hε'δ : ε' ≤ ε + δ := by
      have := min_le_left δ (1 - ‖a‖ - ε)
      linarith
    have heq : hollowDisc (insert a S) ε = hollowDisc S ε \ ball a ε := by
      ext w
      simp only [hollowDisc, mem_ofPred_eq, mem_insert_iff, forall_eq_or_imp, mem_sdiff, mem_ball,
        dist_eq_norm, not_lt]
      tauto
    rw [heq]
    refine hX.diff_of_collar (O := ball a ε') isOpen_ball ?_
      (isPreconnected_annulus a ε ε') ?_ ?_
    · exact (closure_ball_subset_closedBall).trans (closedBall_subset_ball hεε')
    · rintro w ⟨h1, h2⟩
      refine ⟨⟨?_, fun b hb => ?_⟩, ?_⟩
      · calc ‖w‖ = ‖(w - a) + a‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
          _ ≤ 1 := by linarith
      · have h3 := hδS b hb
        have h4 : ‖a - b‖ ≤ ‖w - a‖ + ‖w - b‖ := by
          calc ‖a - b‖ = ‖(w - b) - (w - a)‖ := by ring_nf
            _ ≤ ‖w - b‖ + ‖w - a‖ := norm_sub_le _ _
            _ = ‖w - a‖ + ‖w - b‖ := add_comm _ _
        linarith
      · rw [mem_ball, dist_eq_norm, not_lt]
        exact h1
    · rintro w ⟨hw1, -⟩
      rw [mem_ball, dist_eq_norm] at hw1
      by_cases hw : ‖w - a‖ < ε
      · exact Or.inl (by rwa [mem_ball, dist_eq_norm])
      · exact Or.inr ⟨not_lt.1 hw, hw1.le⟩

/-- The point of the unit ball of `ℝ⁴ = ℂ²` over the point `w` of the unit disc whose first
complex coordinate is `√(1 - |w|²) ζ`. -/
noncomputable def overDisc (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[√(1 - ‖q.2‖ ^ 2) * q.1.re, √(1 - ‖q.2‖ ^ 2) * q.1.im, q.2.re, q.2.im]

/-- The map `overDisc` is continuous. -/
theorem continuous_overDisc : Continuous overDisc := by
  have h : Continuous fun q : ℂ × ℂ => √(1 - ‖q.2‖ ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.norm.pow 2))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h.mul (Complex.continuous_re.comp continuous_fst)
  · exact h.mul (Complex.continuous_im.comp continuous_fst)
  · exact Complex.continuous_re.comp continuous_snd
  · exact Complex.continuous_im.comp continuous_snd

/-- The hollow ball is the image of the product of the unit disc and the hollow disc. -/
theorem hollowBall_eq_image (S : Set ℂ) (ε : ℝ) :
    hollowBall S ε = overDisc '' (closedBall (0 : ℂ) 1 ×ˢ hollowDisc S ε) := by
  ext p
  constructor
  · rintro ⟨hp, hS⟩
    have h1 : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
    rw [DottedCircle.norm_sq_eq] at h1
    have h2 : 0 ≤ 1 - ‖secondCoord p‖ ^ 2 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have h3 := Real.sq_sqrt h2
    have h4 := Real.sqrt_nonneg (1 - ‖secondCoord p‖ ^ 2)
    refine ⟨(⟨p 0 / √(1 - ‖secondCoord p‖ ^ 2), p 1 / √(1 - ‖secondCoord p‖ ^ 2)⟩,
      secondCoord p), ⟨?_, (norm_secondCoord_le p).trans hp, hS⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have h5 : ‖(⟨p 0 / √(1 - ‖secondCoord p‖ ^ 2),
          p 1 / √(1 - ‖secondCoord p‖ ^ 2)⟩ : ℂ)‖ ^ 2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq, div_pow, div_pow, h3, ← add_div]
        exact div_le_one_of_le₀ (by linarith) h2
      nlinarith [norm_nonneg (⟨p 0 / √(1 - ‖secondCoord p‖ ^ 2),
        p 1 / √(1 - ‖secondCoord p‖ ^ 2)⟩ : ℂ)]
    · by_cases h0 : √(1 - ‖secondCoord p‖ ^ 2) = 0
      · have h6 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
        have h7 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
        ext i
        fin_cases i
        · change √(1 - ‖secondCoord p‖ ^ 2) * (p 0 / √(1 - ‖secondCoord p‖ ^ 2)) = p 0
          rw [h0, h6]
          simp
        · change √(1 - ‖secondCoord p‖ ^ 2) * (p 1 / √(1 - ‖secondCoord p‖ ^ 2)) = p 1
          rw [h0, h7]
          simp
        · rfl
        · rfl
      · ext i
        fin_cases i
        · exact mul_div_cancel₀ _ h0
        · exact mul_div_cancel₀ _ h0
        · rfl
        · rfl
  · rintro ⟨⟨ζ, w⟩, ⟨hζ, hw1, hwS⟩, rfl⟩
    have hsc : secondCoord (overDisc (ζ, w)) = w := rfl
    refine ⟨?_, fun a ha => by rw [hsc]; exact hwS a ha⟩
    have h2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h3 := Real.sq_sqrt h2
    have h4 : ‖ζ‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 hζ
      nlinarith [norm_nonneg ζ]
    rw [Complex.sq_norm, Complex.normSq_apply] at h4
    have h5 : ‖overDisc (ζ, w)‖ ^ 2 ≤ 1 := by
      rw [DottedCircle.norm_sq_eq, hsc]
      change (√(1 - ‖w‖ ^ 2) * ζ.re) ^ 2 + (√(1 - ‖w‖ ^ 2) * ζ.im) ^ 2 + ‖w‖ ^ 2 ≤ 1
      rw [mul_pow, mul_pow, h3]
      nlinarith
    nlinarith [norm_nonneg (overDisc (ζ, w))]

/-- The hollow ball of a configuration of discs is connected. -/
theorem IsDotConfiguration.isPreconnected_hollowBall {S : Set ℂ} {ε : ℝ}
    (h : IsDotConfiguration S ε) : IsPreconnected (hollowBall S ε) := by
  rw [hollowBall_eq_image]
  exact ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod h.isPreconnected_hollowDisc).image _
    continuous_overDisc.continuousOn

namespace Trace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- If the attaching maps take their values in the hollow ball and the hollow ball is connected
and not empty, the hollowed trace is connected: it is the union of the image of the hollow ball
and of the handles, each of which meets that image. -/
theorem isPreconnected_hollow (S : Set ℂ) (ε : ℝ)
    (ht : ∀ i p, ((t i p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε)
    (hS : IsPreconnected (hollowBall S ε)) (hne : (hollowBall S ε).Nonempty) :
    IsPreconnected (hollow t S ε) := by
  obtain ⟨p₀, hp₀⟩ := hne
  set H' : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {p | (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε} with hH'
  have hH : IsPreconnected H' := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have h : Subtype.val '' H' = hollowBall S ε := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hp
        exact ⟨⟨p, mem_closedBall_zero_iff.2 hp.1⟩, hp, rfl⟩
    rw [h]
    exact hS
  have hB : IsPreconnected (ball t '' H') := hH.image _ (continuous_ball t).continuousOn
  have hx₀ : ball t ⟨p₀, mem_closedBall_zero_iff.2 hp₀.1⟩ ∈ ball t '' H' :=
    ⟨⟨p₀, mem_closedBall_zero_iff.2 hp₀.1⟩, hp₀, rfl⟩
  have hconn : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  have h2 : ∀ i, IsPreconnected (ball t '' H' ∪ range (handle t i)) := fun i => by
    refine IsPreconnected.union
      (ball t ⟨t i (1, 0), sphere_subset_closedBall (t i (1, 0)).2⟩)
      ⟨⟨t i (1, 0), sphere_subset_closedBall (t i (1, 0)).2⟩, ht i (1, 0), rfl⟩ ?_ hB
      (isPreconnected_range (continuous_handle t i))
    rw [ball_tube t i 1 0]
    exact mem_range_self _
  have h3 : hollow t S ε =
      ⋃₀ (insert (ball t '' H') (range fun i => ball t '' H' ∪ range (handle t i))) := by
    rw [hollow_eq_image t S ε ht]
    ext x
    simp only [mem_image, mem_union, mem_range, mem_sUnion, mem_insert_iff]
    constructor
    · rintro ⟨y, (⟨p, hp, rfl⟩ | ⟨⟨i, q⟩, rfl⟩), rfl⟩
      · exact ⟨_, Or.inl rfl, p, hp, rfl⟩
      · exact ⟨_, Or.inr ⟨i, rfl⟩, Or.inr ⟨q, rfl⟩⟩
    · rintro ⟨s, (rfl | ⟨i, rfl⟩), hx⟩
      · obtain ⟨p, hp, rfl⟩ := hx
        exact ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, rfl⟩
      · rcases hx with ⟨p, hp, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, rfl⟩
        · exact ⟨Sum.inr (i, q), Or.inr ⟨(i, q), rfl⟩, rfl⟩
  rw [h3]
  refine isPreconnected_sUnion (ball t ⟨p₀, mem_closedBall_zero_iff.2 hp₀.1⟩) _ ?_ ?_
  · rintro s (rfl | ⟨i, rfl⟩)
    · exact hx₀
    · exact Or.inl hx₀
  · rintro s (rfl | ⟨i, rfl⟩)
    · exact hB
    · exact h2 i

end Trace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {d : Set (Fin n)}

/-- A manifold presented by a framed link with dotted components is connected: it is the image
of the hollowed trace, or the union of this image and of the image of a hollow ball, which are
connected and meet. -/
theorem IsDottedPresentation.connectedSpace (h : IsDottedPresentation L d W o) :
    ConnectedSpace W := by
  have hne := h.nonempty
  obtain ⟨-, T, c, ε, m, f, hS, hf, hd, -, φ, g, η, hφ, -, -, -, -, -, -, hW⟩ := h
  have hX : IsPreconnected (Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε) :=
    Trace.isPreconnected_hollow _ _ _ (fun j p => attachingMap_mem_hollowBall T
      (fun i hi => (hd i hi).2) (by rw [← mem_compl_iff, ← hf]; exact mem_range_self j) p)
      hS.isPreconnected_hollowBall ⟨_, hS.single_mem_hollowBall⟩
  have := isPreconnected_iff_preconnectedSpace.1 hX
  have huniv : IsPreconnected (univ : Set W) := by
    rcases hW with ⟨hun, -⟩ | ⟨-, S', ε', ψ, hS', hψ, hun, -, hin, -⟩
    · rw [← hun]
      exact isPreconnected_range hφ.continuous
    · have := isPreconnected_iff_preconnectedSpace.1 hS'.isPreconnected_hollowBall
      have hmeet : (range φ ∩ range ψ).Nonempty := by
        rw [hin]
        refine ⟨ψ ⟨_, hS'.single_mem_hollowBall⟩, ⟨_, hS'.single_mem_hollowBall⟩, ?_, rfl⟩
        exact ⟨hS'.single_mem_hollowBall, Or.inl (by simp)⟩
      rw [← hun]
      exact IsPreconnected.union' hmeet (isPreconnected_range hφ.continuous)
        (isPreconnected_range hψ.continuous)
  have : PreconnectedSpace W := ⟨huniv⟩
  exact ⟨hne⟩

end Kirby
