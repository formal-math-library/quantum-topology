/-
The sides of a surface with a tube through the neck between two balls.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.Feet
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckCoordinates

/-!
# The sides of a surface with a tube

Two components of a link are joined through the neck of a three-manifold, and the surface of a
diagram gets a tube there.  Both sides of the surface are treated alike, each with its sign.

## Main definitions

* `FurtherNotions.KnotFloer.IsNeckSide i G b σ A W A' W'`: one side before and after.

## Main results

* `FurtherNotions.KnotFloer.IsNeckSurface.isNeckSide_lower`, `.isNeckSide_upper`: the two sides.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis FloerAnalysis.Link FurtherProofs.RibbonDiagrams

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M N : Canon.ClosedOrientedManifold 3} {l : ℕ}
  {i : N.carrier → M.carrier} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M.carrier (l + 1)} {L' : Knot.Link (𝓡 3) N.carrier l}

/-- One side of a surface and of the surface with the tube: the sides `A` and `A'` with their
interiors `W` and `W'`, with the sign `σ` of the first coordinate in the balls and in the neck. -/
structure IsNeckSide (i : N.carrier → M.carrier)
    (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier)
    (b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier) (σ : ℝ) (A W : Set M.carrier)
    (A' W' : Set N.carrier) : Prop where
  sq_eq : σ ^ 2 = 1
  nonneg : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, b j y ∈ A → 0 ≤ σ * y 0
  mem : ∀ y ∉ G '' ({0} ×ˢ univ), i y ∈ A → y ∈ A'
  mem_interior : ∀ y ∉ G '' ({0} ×ˢ univ), i y ∈ W → y ∈ W'
  neck_mem : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    0 ≤ σ * v.1 0 → G (t, v) ∈ A'
  middle_mem : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, 0 < σ * v.1 0 → G (0, v) ∈ W'

variable {k : ℕ} {P : LinkPointed k} {m : Bool → Fin k} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}
  {E : PointedDiagram} {f : OpenPartialHomeomorph P.D.Surface E.Surface}
  {ν : ℝ × Circle → E.Surface} {V : Set N.carrier} {e' : E.Surface → N.carrier}

/-- The points of the neck in the side. -/
theorem IsNeckSurface.neck_mem_iff (hS : IsNeckSurface i G f ν U e V e') (h : IsNeck i G b)
    (hflat : HasFlatFeet P U e b m) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : G (t, v) ∈ V ↔ v.1 0 < 0 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact hS.middle_mem_iff v
  obtain ⟨j, hb, hj⟩ := h.exists_apply ht ht0 v
  rw [hS.mem_iff _ (h.notMem_middle ht ht0 v), hj, hflat.ball_mem j _ hb]
  simp [mul_neg_iff, ht0, (abs_nonneg t).not_gt]

/-- A direction in the plane is that of a point of the tube. -/
theorem IsNeckSurface.exists_tube (hS : IsNeckSurface i G f ν U e V e') {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv : v.1 0 = 0) :
    ∃ u, e' (ν (t, u)) = G (t, v) := by
  have h1 := norm_eq_of_mem_sphere v
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hv, Real.sqrt_eq_one] at h1
  refine ⟨⟨⟨v.1 1, v.1 2⟩, mem_sphere_zero_iff_norm.2 ?_⟩, hS.apply_tube t ht _ v ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    simpa [sq] using h1
  · ext k
    fin_cases k <;> simp [hv]

/-- **The lower side.** -/
theorem IsNeckSurface.isNeckSide_lower (hS : IsNeckSurface i G f ν U e V e') (h : IsNeck i G b)
    (hflat : HasFlatFeet P U e b m) (hV : range e' ⊆ frontier V) :
    IsNeckSide i G b (-1) (closure U) U (closure V) V := by
  refine ⟨by norm_num, fun j y hy hU => ?_, fun y hy hU => ?_,
    fun y hy hU => (hS.mem_iff y hy).2 hU, fun t ht v hv => ?_,
    fun v hv => (hS.middle_mem_iff v).2 (by linarith)⟩
  · by_contra h0
    have h1 : ∀ᶠ x in 𝓝 (b j y), x ∉ U := by
      rw [← (h.isLocalDiffeomorphAt_ball j hy).map_nhds_eq', eventually_map]
      have h2 : ∀ᶠ z : E3 in 𝓝 y, 0 < z 0 :=
        (by fun_prop : Continuous fun z : E3 => z 0).continuousAt.eventually
          (lt_mem_nhds (by linarith))
      filter_upwards [h2, isOpen_ball.mem_nhds hy] with z hz hz1 hU
      exact hz.not_gt ((hflat.ball_mem j z hz1).1 hU)
    exact (mem_closure_iff_frequently.1 hU) h1
  · refine mem_closure_iff_frequently.2 ?_
    have h1 := mem_closure_iff_frequently.1 hU
    rw [← h.map_nhds hy, frequently_map] at h1
    exact (h1.and_eventually (h.isClosed_middle.isOpen_compl.mem_nhds hy)).mono fun z hz =>
      (hS.mem_iff z hz.2).2 hz.1
  · rcases (show v.1 0 ≤ 0 by linarith).eq_or_lt with h0 | h0
    · obtain ⟨u, hu⟩ := hS.exists_tube ht h0
      exact frontier_subset_closure (hV ⟨_, hu⟩)
    · exact subset_closure ((hS.neck_mem_iff h hflat ht v).2 h0)

/-- **The upper side.** -/
theorem IsNeckSurface.isNeckSide_upper (hS : IsNeckSurface i G f ν U e V e') (h : IsNeck i G b)
    (hflat : HasFlatFeet P U e b m) : IsNeckSide i G b 1 Uᶜ (closure U)ᶜ Vᶜ (closure V)ᶜ := by
  refine ⟨by norm_num, fun j y hy hU => ?_, fun y hy hU hV => hU ((hS.mem_iff y hy).1 hV),
    fun y hy hU hV => hU ?_, fun t ht v hv hV => ?_, fun v hv hV => ?_⟩
  · rw [one_mul]
    exact not_lt.1 fun h0 => hU ((hflat.ball_mem j y hy).2 h0)
  · refine mem_closure_iff_frequently.2 ?_
    rw [← h.map_nhds hy, frequently_map]
    exact ((mem_closure_iff_frequently.1 hV).and_eventually
      (h.isClosed_middle.isOpen_compl.mem_nhds hy)).mono fun z hz => (hS.mem_iff z hz.2).1 hz.1
  · exact ((hS.neck_mem_iff h hflat ht v).1 hV).not_ge (by linarith)
  · have ht : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
    rw [mem_closure_iff_frequently, ← (h.isLocalDiffeomorphAt ht v).map_nhds_eq',
      frequently_map] at hV
    have h2 : ∀ᶠ q : ℝ × sphere (0 : E3) 1 in 𝓝 (0, v), 0 < q.2.1 0 :=
      (by fun_prop : Continuous fun q : ℝ × sphere (0 : E3) 1 => q.2.1 0).continuousAt.eventually
        (lt_mem_nhds (by linarith))
    obtain ⟨q, hq, hq1, hq2⟩ := (hV.and_eventually (h2.and
      (prod_mem_nhds (isOpen_Ioo.mem_nhds ht) univ_mem))).exists
    exact hq1.not_gt ((hS.neck_mem_iff h hflat hq2.1 q.2).1 hq)

end FurtherNotions.KnotFloer
