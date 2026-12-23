/-
A sphere that waits until another circle is born.
-/
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Delayed
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Sphere

/-!
# Spheres that wait

A circle that is born and dies sweeps out a sphere.  The sphere may come before or after the birth
of another circle beside it.

## Main result

* `FurtherNotions.presentIsotopic_of_delayed`: the two movies present isotopic cobordisms between
  tangles.
-/

open BarNatan Diagram Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-- **A delayed sphere.**  In a tangle diagram without crossings a circle is born and dies again,
and then one is born that stays.  Or the one that stays is born first, and then a circle is born
beside it and dies again.  Both movies present the same cobordism between tangles: a sphere may
wait. -/
theorem presentIsotopic_of_delayed {s : List Bool} {X X₁ X₂ : OrientedTangleDiagram s}
    (hX : X.numCrossings = 0) {t : TangleStep X X₁} {t' : TangleStep X₁ X} {u : TangleStep X₁ X₂}
    {u' : TangleStep X₂ X₁} (ht : t.interaction = some ⟨[], _, _, .birth true⟩)
    (ht' : t'.interaction = some ⟨[], _, _, .death true⟩)
    (hu : u.interaction = some ⟨[], _, _, .birth true⟩)
    (hu' : u'.interaction = some ⟨[], _, _, .death true⟩)
    (hk : ∀ v v', t'.Keeps v' v ↔ t.Keeps v v') (hk' : ∀ v v', u'.Keeps v' v ↔ u.Keeps v v')
    (hr : ∃ r, ∀ l, X₂.left l ≠ r ∧ X₂.sides l = s(X₂.left l, r)) :
    PresentIsotopic ((((TangleMovie.nil X).snoc t).snoc t').snoc t)
      ((((TangleMovie.nil X).snoc t).snoc u).snoc u') := by
  intro E M M' hM hM'
  obtain ⟨r₀, G₀, hG₀⟩ := exists_grown_of_birth ht
  obtain ⟨r₁, H₀, hH₀⟩ := exists_grown_of_birth hu
  obtain rfl := eq_region_of_sides G₀ H₀ hr
  obtain ⟨G, hGr, hG⟩ := exists_grown_fill E G₀ hG₀
  obtain ⟨H, -, hH⟩ := exists_grown_fill E H₀ hH₀
  -- a frame with room for two circles
  obtain ⟨Z, C, hC, hCr⟩ := exists_showsRegions_closedBall (E.fill X)
    ((fillAssembly E X).innerRegion ⟨0, r₀⟩) 10
  let c : EuclideanSpace ℝ (Fin 2) := !₂[5, 0]
  have hc : ‖c‖ = 5 := by simp [c, EuclideanSpace.norm_eq]
  have h2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ Metric.closedBall 0 10 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have h2' : Metric.closedBall c 2 ⊆ Metric.closedBall 0 10 :=
    Metric.closedBall_subset_closedBall' (by rw [dist_zero_right, hc]; norm_num)
  -- a circle around the origin, one around `c`, and the former beside the latter
  obtain ⟨K, hap, D, B, hD, -, hB⟩ := G.exists_birth hC (h2.trans hCr)
  obtain ⟨K', hap', D', B', hD', hDr, hB'⟩ := G.exists_birth hC (h2'.trans hCr)
  have hr' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆
      D' ((fillAssembly E X₁).innerRegion ⟨0, G₀.region r₀⟩) := by
    refine (subset_sdiff.2 ⟨h2.trans hCr, Metric.closedBall_disjoint_closedBall ?_⟩).trans
      ((congrArg D' (hGr r₀).symm).trans (hDr _)).superset
    rw [dist_zero_left, hc]
    norm_num
  obtain ⟨K'', hap'', D'', B'', hD'', -, hB''⟩ := H.exists_birth hD' hr'
  -- the levels of the three births
  have hL : HasTwoLevels Z.link B c id fun _ => 0 := hasTwoLevels_of_birth hB
  have hL' : HasTwoLevels Z.link B' c (fun _ => 0) id := fun x t =>
    (hB' x t).trans (or_congr_right (or_iff_right (not_isLevel_zero x)).symm)
  have hL'' : HasTwoLevels Z.link B'' c id fun _ => 1 := fun x t => by
    rw [hasTwoLevels_of_birth (c := c) hB'' x t, ← B'.mem_carrier_one, hL' x 1,
      or_iff_left (not_isLevel_zero _), or_iff_right (not_isLevel_zero _), or_assoc]
    exact or_congr_right or_comm
  have hZ : ∀ x, x ∈ Z.link.carrier ↔
      x ∈ Z.link.carrier ∨ IsLevel (capProfile 0) x ∨ IsLevel (capProfile 0) (x - toR3 c) :=
    fun x => (B.mem_carrier_zero x).symm.trans (hL x 0)
  -- the first movie
  have hA : ShowsLevels M Z (K'.beside G.codeUnion Z hap') Z.link c (thenStill 3 0 sphereTime)
      bornTime := by
    cases hM with | snoc hM _ ρ₃ τ₃ ρ₃' hρ₃ hτ₃ hρ₃' hK₃ =>
    cases hM with | snoc hM _ ρ₂ τ₂ ρ₂' hρ₂ hτ₂ hρ₂' hK₂ =>
    cases hM with | snoc hM _ ρ₁ τ₁ ρ₁' hρ₁ hτ₁ hρ₁' hK₁ =>
    cases hM
    obtain ⟨e₁, q₁, π₁, h₁, rfl⟩ := exists_relabel ρ₁ hρ₁
    obtain ⟨e₂, q₂, π₂, h₂, rfl⟩ := exists_relabel ρ₂ hρ₂
    obtain ⟨e₃, q₃, π₃, h₃, rfl⟩ := exists_relabel ρ₃ hρ₃
    have k1 := ShowsLevels.birth G hC (h2.trans hCr) hD hB (hτ₁.1.trans ht) hρ₁'
      (fun v v' => (hK₁ v v').trans (hG v v')) (showsLevels_single h₁ hZ) hL
    have k2 := ShowsLevels.death G hC (h2.trans hCr) hD hB (hτ₂.1.trans ht') hρ₂'
      (fun v v' => (hK₂ v v').trans ((share_swap E hk v' v).trans (hG v' v)))
      (k1.relabel ⟨D, hD⟩ h₂ fun x => (B.mem_carrier_one x).symm.trans (hL x 1))
      fun x t => hL x (1 - t)
    have k3 := ShowsLevels.birth G hC (h2'.trans hCr) hD' hB' (hτ₃.1.trans ht) hρ₃'
      (fun v v' => (hK₃ v v').trans (hG v v')) (k2.relabel ⟨C, hC⟩ h₃ hZ) hL'
    simp only [id, sub_zero, sub_self, inTurn_const] at k3
    exact k3
  -- the second movie
  have hA' : ShowsLevels M' Z (K'.beside G.codeUnion Z hap') Z.link c sphereTime
      (thenStill 6 1 bornTime) := by
    cases hM' with | snoc hM _ ρ₃ τ₃ ρ₃' hρ₃ hτ₃ hρ₃' hK₃ =>
    cases hM with | snoc hM _ ρ₂ τ₂ ρ₂' hρ₂ hτ₂ hρ₂' hK₂ =>
    cases hM with | snoc hM _ ρ₁ τ₁ ρ₁' hρ₁ hτ₁ hρ₁' hK₁ =>
    cases hM
    obtain ⟨e₁, q₁, π₁, h₁, rfl⟩ := exists_relabel ρ₁ hρ₁
    obtain ⟨e₂, q₂, π₂, h₂, rfl⟩ := exists_relabel ρ₂ hρ₂
    obtain ⟨e₃, q₃, π₃, h₃, rfl⟩ := exists_relabel ρ₃ hρ₃
    have k1 := ShowsLevels.birth G hC (h2'.trans hCr) hD' hB' (hτ₁.1.trans ht) hρ₁'
      (fun v v' => (hK₁ v v').trans (hG v v')) (showsLevels_single h₁ hZ) hL'
    have k2 := ShowsLevels.birth H hD' hr' hD'' hB'' (hτ₂.1.trans hu) hρ₂'
      (fun v v' => (hK₂ v v').trans (hH v v'))
      (k1.relabel ⟨D', hD'⟩ h₂ fun x => (B'.mem_carrier_one x).symm.trans (hL' x 1)) hL''
    have k3 := ShowsLevels.death H hD' hr' hD'' hB'' (hτ₃.1.trans hu') hρ₃'
      (fun v v' => (hK₃ v v').trans ((share_swap E hk' v' v).trans (hH v' v)))
      (k2.relabel ⟨D'', hD''⟩ h₃ fun x => (B''.mem_carrier_one x).symm.trans (hL'' x 1))
      fun x t => hL'' x (1 - t)
    simp only [id, sub_zero, sub_self, inTurn_const] at k3
    exact k3
  -- the disc
  have hX₁ : X₁.numCrossings = 0 := (Fin.equiv_iff_eq.1 ⟨G₀.cross⟩).symm.trans hX
  have hdisc : IsDiscAround Z (innerCrossings E X) (Metric.closedBall 0 10) :=
    ⟨exists_image_closedBall_eq (by norm_num), fun x => iff_of_false
      (fun h => hC.diagram_notMem _ _ (hCr h)) (notMem_innerCrossings hX E x)⟩
  have hdisc' : IsDiscAround (K'.beside G.codeUnion Z hap') (innerCrossings E X₁)
      (Metric.closedBall 0 10) := by
    refine ⟨exists_image_closedBall_eq (by norm_num), fun x => iff_of_false ?_
      (notMem_innerCrossings hX₁ E x)⟩
    obtain ⟨x, rfl⟩ := G.cross.surjective x
    exact fun h => hC.diagram_notMem _ _ (hCr
      ((Frame.beside_dartPoint_inr G.codeUnion K' Z hap' (x, 0)).symm ▸ h))
  obtain ⟨W, N, σ, J, S, i1, i2, i3, i4⟩ := hA
  obtain ⟨W', N', σ', J', S', j1, j2, j3, j4⟩ := hA'
  exact ⟨N.snoc σ, N'.snoc σ', _, Z, _, S, S', J, J', i1, j1, hdisc, hdisc', ⟨C, hC⟩, ⟨D', hD'⟩, i2,
    i3, j2, j3, isotopicOver_of_delayed (fun x hx h => hC.link_notMem hx (hCr h)) i4 j4⟩

end FurtherNotions
