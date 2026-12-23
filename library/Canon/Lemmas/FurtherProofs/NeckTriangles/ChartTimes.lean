/-
A holomorphic triangle in its two charts of the strip.
-/
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts
import Canon.Lemmas.FloerAnalysis.LINK.InnerSquares
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.HolomorphicIn
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Pinch
import Canon.Lemmas.FurtherProofs.NeckTriangles.GoodPoints

/-!
# A triangle in its charts

In each of the two charts of the strip a holomorphic triangle is continuous on the closed strip,
solves the equation of its family in the open one and meets the diagonal at few times.  It meets the
divisor of a point of an open set as often as in the disc, at most as often as the multiplicity of
its class says, when it is holomorphic there or has a single component in that set.

## Main results

* `FurtherProofs.NeckTriangles.finite_setOf_not_nodup_triangle`: the times on the diagonal.
* `FurtherProofs.NeckTriangles.triangle_in_chart`: the triangle in a chart.
* `FurtherProofs.NeckTriangles.finite_and_ncard_le_of_component`: the count in the disc.
* `FurtherProofs.NeckTriangles.finite_and_ncard_cornerForm_le`: the count in a chart.
-/

open Complex Filter Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

open FamilySpace (Family)

section Count

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {x y v : SymmetricProductSpace D.Surface D.d}

/-- **The count.**  A triangle that at each time with the point `p` of `U` off the circles either
has its value in the open set `V` where it is holomorphic or has in `U` a single component meets the
divisor of `p` at finitely many points of the disc, no more than the multiplicity of its class. -/
theorem finite_and_ncard_le_of_component {V : Set (SymmetricProductSpace D.Surface D.d)}
    (hV : IsOpen V) {φ : OpenPartialHomeomorph D.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) {U : Set D.Surface} (hU : IsOpen U)
    (hUc : U ⊆ φ.source) {p : D.Surface} (hpU : p ∈ U) (hp : p ∉ ⋃ a, familySet D.curve a)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u) {n : ℤ}
    (hn : IsTriangleMultiplicity p (Quot.mk _ ⟨u, hW⟩ : TriangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v) n)
    (hhol : Bubble.IsHolomorphicIn V u)
    (hcomp : ∀ z ∈ ball (0 : ℂ) 1, p ∈ points (diskExtension u z) →
      diskExtension u z ∈ V ∨ IsSingleComponent φ U (diskExtension u) z) :
    {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.Finite ∧
      ({z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.ncard : ℤ) ≤ n := by
  obtain ⟨G, hG, hGl, hwind⟩ := (isTriangleMultiplicity_mk_iff (D.notMem_circle hp i)
    (D.notMem_circle hp j) (D.notMem_circle hp l) hW).1 hn
  refine Polygon.finite_and_ncard_le_of_local_factor (fun z hz => ?_) hG hGl
    (fun z hz h0 hpz => ?_) hwind
  · rintro ⟨q, ⟨k, hk⟩, hq⟩
    exact (triangle_boundary_off (D.notMem_circle hp i) (D.notMem_circle hp j)
      (D.notMem_circle hp l) hW).2 z (mem_sphere_zero_iff_norm.2 hz) q
      (by rw [hq, diskExtension, dif_pos z.2]) k hk
  · rcases hcomp z hz hpz with hzV | hc
    · exact Polygon.exists_analytic_factor
        (J := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin D.d → ℂ)) hV
        (fun _ _ _ _ _ => rfl) hhol.contMDiffOn hhol.equation hG hGl hz h0 hzV
    · exact hc.exists_analytic_factor hφ hU hUc hpU hpz hG hGl hz h0

end Count

/-- A map of the disc meets a divisor in a chart at most as often as in the disc. -/
theorem finite_and_ncard_cornerForm_le {S : Type*} [TopologicalSpace S] {d : ℕ}
    {f : ℂ → SymmetricProductSpace S d} {r : ℂ} (hr : ‖r‖ = 1) {p : S} {k : ℕ}
    (h : {z ∈ ball (0 : ℂ) 1 | p ∈ points (f z)}.Finite ∧
      {z ∈ ball (0 : ℂ) 1 | p ∈ points (f z)}.ncard ≤ k) :
    {z ∈ Pinch.openStrip | p ∈ points (cornerForm r f z)}.Finite ∧
      {z ∈ Pinch.openStrip | p ∈ points (cornerForm r f z)}.ncard ≤ k := by
  set κ : ℝ × ℝ → ℂ := fun z => discChart r (z.1 + z.2 * I) with hκ
  have hinj : InjOn κ {z ∈ Pinch.openStrip | p ∈ points (cornerForm r f z)} :=
    fun z hz w hw hzw => by
      exact (discCoord_discChart hr hz.1).symm.trans
        ((congrArg (discCoord r) hzw).trans (discCoord_discChart hr hw.1))
  have hmaps : MapsTo κ {z ∈ Pinch.openStrip | p ∈ points (cornerForm r f z)}
      {z ∈ ball (0 : ℂ) 1 | p ∈ points (f z)} := fun z hz =>
    ⟨mem_ball_zero_iff.2 (norm_discChart_lt hr (by rw [re_coord]; exact hz.1.1)), hz.2⟩
  exact ⟨Set.Finite.of_finite_image (h.1.subset hmaps.image_subset) hinj,
    (ncard_le_ncard_of_injOn κ hmaps hinj h.1).trans h.2⟩

section Chart

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  {x y v : SymmetricProductSpace D.Surface D.d}
  {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)

include hfam hu in
/-- A triangle has equal points at finitely many times. -/
theorem finite_setOf_not_nodup_triangle :
    {z ∈ ball (0 : ℂ) 1 | ¬ (points (diskExtension u z)).Nodup}.Finite := by
  obtain ⟨hV, hdiag, -, -⟩ := Δ.data_conditions
  obtain ⟨hW, -, hsm, hhol⟩ := hu
  have hoff : ∀ (m : Fin N) (q : SymmetricProductSpace D.Surface D.d),
      q ∈ torus (range ∘ D.curve m) → (points q).Nodup := fun m q hq =>
    nodup_points_of_notMem hdiag fun hqV =>
      disjoint_left.1 (Δ.disjoint_closure m) (subset_closure hqV) hq
  refine finite_diagonalPreimage_of_nodup_sphere hV hdiag (fun z hz => ?_) hsm
    fun z hz hzV => (hhol z hz).trans ((hfam.2.1 z
      (mem_puncturedTriangle_of_mem_ball hz)).1.2.2.1 0 (left_mem_Icc.2 zero_le_one) _ hzV _)
  rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
  rcases le_total 0 z.re with hre | hre
  · exact hoff _ _ (hW.2.2.2.1 _ hz hre)
  · rcases le_total z.im 0 with him | him
    exacts [hoff _ _ (hW.2.2.2.2.1 _ hz hre him), hoff _ _ (hW.2.2.2.2.2 _ hz hre him)]

include hfam hu in
/-- **The triangle in a chart.** -/
theorem triangle_in_chart {r : ℂ} (hr : ‖r‖ = 1) :
    ContinuousOn (cornerForm r (diskExtension u)) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      IsStripSolution univ univ (fun p => J (discChart r (p.1 + p.2 * I))) Pinch.openStrip
        (cornerForm r (diskExtension u)) ∧
      {z ∈ Pinch.openStrip | ¬ (points (cornerForm r (diskExtension u) z)).Nodup}.Countable := by
  obtain ⟨-, -, hsm, hhol⟩ := id hu
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (x : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x), J z x (J z x w) = -w := fun z hz =>
    (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hκ : ∀ p ∈ Pinch.openStrip, discChart r (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 := fun p hp =>
    mem_ball_zero_iff.2 (norm_discChart_lt hr (by rw [re_coord]; exact hp.1))
  refine ⟨StripDisc.continuousOn_diskExtension.comp (fun p hp =>
      (contDiffAt_discChart_coord hp.1).continuousAt.continuousWithinAt) fun p hp =>
      mem_closedBall_zero_iff.2 (norm_discChart_le hr (re_coord_mem hp)),
    ⟨isOpen_Ioo.prod isOpen_univ, hsm.comp (fun p hp =>
      (contDiffAt_discChart_coord hp.2.1).contDiffWithinAt.contMDiffWithinAt) fun p hp =>
        hκ p hp.1, fun p hp => mfderiv_cornerForm_equation hr hsq hsm hhol hp.2.1,
      fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩, ?_⟩
  refine MapsTo.countable_of_injOn
    (t := {z ∈ ball (0 : ℂ) 1 | ¬ (points (diskExtension u z)).Nodup})
    (f := fun p : ℝ × ℝ => discChart r (p.1 + p.2 * I)) (fun p hp => ⟨hκ p hp.1, hp.2⟩)
    (fun z hz w hw hzw => ?_) (finite_setOf_not_nodup_triangle Δ hfam hu).countable
  exact (discCoord_discChart hr hz.1).symm.trans
    ((congrArg (discCoord r) hzw).trans (discCoord_discChart hr hw.1))

end Chart

end FurtherProofs.NeckTriangles

end
