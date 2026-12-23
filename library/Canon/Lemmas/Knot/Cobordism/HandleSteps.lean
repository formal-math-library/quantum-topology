/-
The handles of a birth, of a death and of the model saddle.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.Cobordism.SaddleCobordism

/-!
# The handles of the elementary cobordisms

A birth adds one round circle to the link, so it changes the number of components by one and is
not the trace of a family of links; neither is a death.  In the model saddle
`Knot.saddleCobordism` the time is, near the point `(0, 0, 0, 1 / 2)`, a function on the
horizontal plane with a nondegenerate critical point of index one: the surface attaches a band.

* `Knot.Link.eq_add_one_of_carrier_eq_union_circle`: a round circle away from a link adds one
  component to it.
* `Knot.not_isTrace_of_ne`: a cobordism between links with different numbers of components is
  not a trace.
* `Knot.mem_saddleCarrier_iff_time_eq`, `Knot.exists_time_lt_and_gt_saddleCarrier`: the critical
  point of the time on the model saddle.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The round circle with centre `c` and radius `b` at the height `a` over the plane is the range
of its parametrization by the angle. -/
theorem range_horizontalCircle (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (Set.range fun θ : ℝ =>
        (!₂[c 0 + b * Real.cos θ, c 1 + b * Real.sin θ, a] : EuclideanSpace ℝ (Fin 3))) =
      {x | x 2 = a ∧ ‖Diagram.vertProj x - c‖ = b} := by
  ext x
  have hn : ∀ y : EuclideanSpace ℝ (Fin 3), ‖Diagram.vertProj y - c‖ = b ↔
      (y 0 - c 0) ^ 2 + (y 1 - c 1) ^ 2 = b ^ 2 := fun y => by
    rw [← sq_eq_sq₀ (norm_nonneg _) hb, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Diagram.vertProj]
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨by simp, (hn _).2 ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination b ^ 2 * Real.cos_sq_add_sin_sq θ
  · rintro ⟨hx2, hx⟩
    let z : ℂ := ⟨x 0 - c 0, x 1 - c 1⟩
    have hz : ‖z‖ = b := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hb, Complex.sq_norm, Complex.normSq_mk, ← (hn x).1 hx]
      ring
    refine ⟨z.arg, ?_⟩
    ext i
    fin_cases i
    · simpa [hz, z] using congrArg (c 0 + ·) (Complex.norm_mul_cos_arg z)
    · simpa [hz, z] using congrArg (c 1 + ·) (Complex.norm_mul_sin_arg z)
    · simp [hx2]

/-- A link whose image is the image of a link with `n` components and a round circle away from
it has `n + 1` components. -/
theorem Link.eq_add_one_of_carrier_eq_union_circle {n m : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (c : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hb : 0 < b)
    (heq : L'.carrier = L.carrier ∪ {x | x 2 = a ∧ ‖Diagram.vertProj x - c‖ = b})
    (hd : Disjoint L.carrier {x | x 2 = a ∧ ‖Diagram.vertProj x - c‖ = b}) :
    m = n + 1 := by
  have hW := range_horizontalCircle c a hb.le
  have hcont : Continuous fun θ : ℝ =>
      (!₂[c 0 + b * Real.cos θ, c 1 + b * Real.sin θ, a] : EuclideanSpace ℝ (Fin 3)) := by
    fun_prop
  have hper : Function.Periodic (fun θ : ℝ =>
      (!₂[c 0 + b * Real.cos θ, c 1 + b * Real.sin θ, a] : EuclideanSpace ℝ (Fin 3)))
      (2 * Real.pi) := fun θ => by simp
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 3) |
      x 2 = a ∧ ‖Diagram.vertProj x - c‖ = b} := by
    rw [← hW, ← hper.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image hcont).isClosed
  have h := FinitePieces.card_connectedComponents_union (C := fun i => Set.range (L i))
    L.isConnected_range (fun i => (L.isCompact_range i).isClosed) L.pairwise_disjoint_range
    (hW ▸ _root_.isConnected_range hcont) hcl
    (fun i => hd.mono_left (Set.subset_iUnion (fun j => Set.range (L j)) i))
  rw [Nat.card_fin] at h
  rw [← L'.card_connectedComponents_carrier, heq]
  exact h

/-- A cobordism between links with different numbers of components is not the trace of a family
of links. -/
theorem not_isTrace_of_ne {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
    (hne : F.n ≠ G.n) {E : LinkCobordism F.link G.link}
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) : ¬ IsTrace F G E Φ e :=
  fun _ => hne (by simpa using Fintype.card_congr e)

/-- Near the point `(0, 0, 0, 1 / 2)` the model saddle is the graph of the time over the
horizontal plane, and the time has there the value `1 / 2` plus a positive multiple of
`x₁² - 4 x₀²` up to terms of higher order: a critical point of index one. -/
theorem mem_saddleCarrier_iff_time_eq {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : (x 1) ^ 2 ≤ 1 / 4) (ht : t ∈ Set.Icc (7 / 16 : ℝ) (9 / 16)) :
    (x, t) ∈ saddleCarrier ↔ x 2 = 0 ∧
      t - 1 / 2 = 15 / 8 * ((x 1) ^ 2 - 16 * (x 0) ^ 2 / (4 - (x 1) ^ 2)) / (1 - (x 1) ^ 2) := by
  refine and_congr_right fun _ => ?_
  have h4 : (4 - (x 1) ^ 2) ≠ 0 := by linarith [hx]
  have h1 : (1 - (x 1) ^ 2) ≠ 0 := by linarith [hx]
  show x 0 ^ 2 = saddleProfile (x 1) t ↔ _
  rw [saddleProfile, saddleTime_of_mem ht.1 ht.2, saddleBump_of_sq_le hx]
  field_simp
  constructor <;> intro h <;> linarith

/-- Every neighbourhood of the point `(0, 0, 0, 1 / 2)` contains points of the model saddle at
earlier and at later times, so the time has neither a minimum nor a maximum there on the
surface. -/
theorem exists_time_lt_and_gt_saddleCarrier {U : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hU : U ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ))) :
    (∃ p ∈ U ∩ saddleCarrier, p.2 < 1 / 2) ∧ ∃ p ∈ U ∩ saddleCarrier, 1 / 2 < p.2 := by
  let f : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun u => (!₂[u, 0, 0], 1 / 2 - 15 / 2 * u ^ 2)
  let g : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun u => (!₂[0, u, 0], 1 / 2 + 15 / 8 * u ^ 2 / (1 - u ^ 2))
  have h00 : (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i; fin_cases i <;> simp
  have hf : Filter.Tendsto f (𝓝 0) (𝓝 ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ))) := by
    have : ContinuousAt f 0 := by fun_prop
    simpa [ContinuousAt, f, h00] using this
  have hg : Filter.Tendsto g (𝓝 0) (𝓝 ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ))) := by
    have : ContinuousAt g 0 := by
      refine ContinuousAt.prodMk (by fun_prop) (continuousAt_const.add ?_)
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa [ContinuousAt, g, h00] using this
  have hsmall : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ^ 2 < 1 / 200 ∧ u ≠ 0 := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and eventually_mem_nhdsWithin
    have : Filter.Tendsto (fun u : ℝ => u ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ))
    exact this.eventually_lt_const (by norm_num)
  constructor
  · obtain ⟨u, hu, hs, hu0⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (hf.eventually_mem hU)).and hsmall).exists
    have hpos : 0 < u ^ 2 := by positivity
    refine ⟨f u, ⟨hu, (mem_saddleCarrier_iff_time_eq (by simp) ?_).2 ?_⟩, ?_⟩
    · constructor <;> linarith
    · refine ⟨by simp, ?_⟩
      simp
      ring
    · simp only [f]
      linarith
  · obtain ⟨u, hu, hs, hu0⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (hg.eventually_mem hU)).and hsmall).exists
    have hpos : 0 < u ^ 2 := by positivity
    have h1 : (199 : ℝ) / 200 < 1 - u ^ 2 := by linarith
    have hq : 0 < 15 / 8 * u ^ 2 / (1 - u ^ 2) := by positivity
    refine ⟨g u, ⟨hu, (mem_saddleCarrier_iff_time_eq ?_ ?_).2 ?_⟩, ?_⟩
    · simp
      linarith
    · have : 15 / 8 * u ^ 2 / (1 - u ^ 2) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      constructor <;> linarith
    · exact ⟨by simp, by simp⟩
    · simp only [g]
      linarith

end Knot
