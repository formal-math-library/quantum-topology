/-
Closed sums over twisted surfaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.HandleBand
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SewnHandles

/-!
# Closed sums over twisted surfaces

Two halves over surfaces with a hole have a closed sum over the sewn surface.  If the line over the
second surface turns once and the translations turn along a handle, this is a twisted surface, and
there are odd tori over a band of closed curves.

## Main definition

* `FurtherProofs.InstantonKnot.HasTwistedSum L R g`: the halves `L` and `R` have a closed sum over
  a twisted surface of genus `g`, with odd tori over a band.

## Main results

* `FurtherProofs.InstantonKnot.hasTwistedSum_left`, `hasTwistedSum_right`, `hasTwistedSum_both`:
  one of the two surfaces, or both, are tori with a hole.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold Function Metric BoundaryCoordinates FurtherProofs.PropertyP HeegaardFloer

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {hg : IsLineField (𝓡 2) g}
  {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [RiemannSurface Y] {m n : ℕ} {c : BoundaryCoordinates X m} {i : Fin m}
  {d : BoundaryCoordinates Y n} {j : Fin n} {r : ℝ}
  [MeasurableSpace (holedSurface c i × FlatTorus 2)] [BorelSpace (holedSurface c i × FlatTorus 2)]
  [MeasurableSpace (holedSurface d j × FlatTorus 2)] [BorelSpace (holedSurface d j × FlatTorus 2)]

/-- The halves `L` and `R` have a closed sum over a twisted surface of genus `k`, with odd tori over
a band of closed curves. -/
def HasTwistedSum
    (L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) 1)
    (R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d j × FlatTorus 2) (lineSlice hg) (-1)) (k : ℕ) :
    Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℝ, ℂ) ∞ B)
    (_ : T2Space B) (_ : MeasurableSpace (B × FlatTorus 2)) (_ : BorelSpace (B × FlatTorus 2))
    (Z : ClosedSum (𝓘(ℝ, ℂ).prod (𝓡 2)) (B × FlatTorus 2) L R) (γ : ℝ × FlatTorus 1 → B)
    (Q : B → Matrix (Fin 2) (Fin 2) ℂ) (f : B → FlatTorus 2),
    Z.IsProduct γ Q f ∧ IsTwistedSurface 𝓘(ℝ, ℂ) Q f k ∧ Z.HasOddBand

theorem closedBall_exp_subset (hr : r ≤ 1 / 16) :
    closedBall (0 : ℂ) (Real.exp (3 * r)) ⊆ ball 0 2 :=
  closedBall_subset_ball ((exp_three_mul_lt hr).trans (by norm_num))

section Left

variable {S : HoledMetric originCoordinates 0 r 1} {S' : HoledMetric d j r (-1)}
  [MeasurableSpace (holedSurface originCoordinates 0 × FlatTorus 2)]
  [BorelSpace (holedSurface originCoordinates 0 × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface originCoordinates 0 × FlatTorus 2) (lineSlice hg) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d j × FlatTorus 2) (lineSlice hg) (-1)}
  {Q : holedSurface d j → Matrix (Fin 2) (Fin 2) ℂ}

/-- **The closed sum** of a torus with a hole and a surface without handles along which the line is
translated. -/
theorem hasTwistedSum_left {x₀ : FlatTorus 2} (hx₀ : IsLineOf (𝓡 2) {x₀} g) (hr : 0 < r)
    (hr' : r ≤ 1 / 16) (hd : ball 0 2 ⊆ (d.coord j).target) {k : ℕ} (hY : Surface.IsOfType Y k 0 0)
    (hL : S.IsHalf (fun _ => .single 0 0 1) handleShift L) (hR : S'.IsHalf Q (fun _ => 0) R)
    (hQ : S'.IsCollarLine Q) : HasTwistedSum L R (1 + k) := by
  obtain ⟨γ, h⟩ := isJoined_conformalSewing hr S S' ((closedBall_exp_subset hr').trans hd)
  have : RiemannSurface (ConformalSewing originCoordinates 0 d j) :=
    (ConformalSewing.sewnSurface originCoordinates 0 d j).2
  let _ : MeasurableSpace (ConformalSewing originCoordinates 0 d j × FlatTorus 2) := borel _
  have : BorelSpace (ConformalSewing originCoordinates 0 d j × FlatTorus 2) := ⟨rfl⟩
  obtain ⟨Z, Q₀, f₀, hZ, ha, ha', hl, -⟩ := h.exists_closedSum hL hR
  have ht : Surface.IsOfType AngleTorus 1 0 0 := Surface.isOfType_torus
  refine ⟨_, _, _, inferInstance, inferInstance, _, inferInstance, Z, γ, Q₀, f₀, hZ,
    h.isTwistedSurface (FloerAnalysis.Stab.isOfType_conformalSewing ht hY _ _ _ _) hZ.isLineField
      (fun x => (ha x).1) (fun y => (hZ.apply_neck 0 y (by norm_num)).1) (fun y => (ha' y).1) hQ
      hZ.contMDiff (N := 0) (b := fun _ x => ConformalSewing.toLeft.symm (x : AngleTorus))
      (fun _ => isHoledTorus_toLeft_symm hd) (fun _ x z h => congrArg _ h) (fun _ x => (ha x).2)
      (fun x hx => ?_) (fun k l h => (h (Subsingleton.elim (α := Fin 1) k l)).elim)
      fun t ht _ => S'.exists_map_half_eq_left hr hr' hd ht,
    hZ.hasOddBand hx₀ hr hr' h.isLocalDiffeomorph_left h.injective_left (S := S)
      (fun x _ y _ => (ha x).1.trans (ha y).1.symm) (fun x => (ha x).2) hL.frame_eq
      (fun n => (Z.neck n).isNeckHalf_left.toIsIdentification)
      (fun q (hq : 0 < q.1) => by linarith) hl⟩
  obtain hx' | ⟨y, rfl⟩ | ⟨y, rfl⟩ := h.mem_range_or x
  exacts [(hx 0 hx').elim, (ha' y).2, (hZ.apply_neck 0 y (by norm_num)).2]

end Left

section Right

variable {S : HoledMetric c i r 1} {S' : HoledMetric originCoordinates 0 r (-1)}
  [MeasurableSpace (holedSurface originCoordinates 0 × FlatTorus 2)]
  [BorelSpace (holedSurface originCoordinates 0 × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface originCoordinates 0 × FlatTorus 2) (lineSlice hg)
    (-1)} {Q : holedSurface originCoordinates 0 → Matrix (Fin 2) (Fin 2) ℂ}

/-- **The closed sum** of such a surface and a torus with a hole. -/
theorem hasTwistedSum_right {x₀ : FlatTorus 2} (hx₀ : IsLineOf (𝓡 2) {x₀} g) (hr : 0 < r)
    (hr' : r ≤ 1 / 16) (hc : ball 0 2 ⊆ (c.coord i).target) {k : ℕ} (hX : Surface.IsOfType X k 0 0)
    (hL : S.IsHalf (fun _ => .single 0 0 1) (fun _ => 0) L) (hR : S'.IsHalf Q handleShift R)
    (hQ : S'.IsCollarLine Q) : HasTwistedSum L R (k + 1) := by
  obtain ⟨γ, h⟩ := isJoined_conformalSewing hr S S' ((closedBall_exp_subset hr').trans
    ball_subset_originCoord_target)
  have : RiemannSurface (ConformalSewing c i originCoordinates 0) :=
    (ConformalSewing.sewnSurface c i originCoordinates 0).2
  let _ : MeasurableSpace (ConformalSewing c i originCoordinates 0 × FlatTorus 2) := borel _
  have : BorelSpace (ConformalSewing c i originCoordinates 0 × FlatTorus 2) := ⟨rfl⟩
  obtain ⟨Z, Q₀, f₀, hZ, ha, ha', -, hl⟩ := h.exists_closedSum hL hR
  have ht : Surface.IsOfType AngleTorus 1 0 0 := Surface.isOfType_torus
  refine ⟨_, _, _, inferInstance, inferInstance, _, inferInstance, Z, γ, Q₀, f₀, hZ,
    h.isTwistedSurface (FloerAnalysis.Stab.isOfType_conformalSewing hX ht _ _ _ _) hZ.isLineField
      (fun x => (ha x).1) (fun y => (hZ.apply_neck 0 y (by norm_num)).1) (fun y => (ha' y).1) hQ
      hZ.contMDiff (N := 0) (b := fun _ x => ConformalSewing.toRight.symm (x : AngleTorus))
      (fun _ => isHoledTorus_toRight_symm hc) (fun _ x z h => congrArg _ h) (fun _ x => (ha' x).2)
      (fun x hx => ?_) (fun k l h => (h (Subsingleton.elim (α := Fin 1) k l)).elim)
      fun t ht _ => (S'.exists_map_half_eq_right hr hr' ht).imp fun s hs => ⟨hs.1, congrArg _ hs.2⟩,
    hZ.hasOddBand hx₀ hr hr' h.isLocalDiffeomorph_right h.injective_right (S := S')
      (fun x hx y hy => ((ha' x).1.trans (hQ.apply_of_notMem x hx)).trans
        ((ha' y).1.trans (hQ.apply_of_notMem y hy)).symm) (fun x => (ha' x).2) hR.frame_eq
      (fun n => (Z.neck n).isNeckHalf_right.toIsIdentification)
      (fun q (hq : q.1 < 0) => by linarith) hl⟩
  obtain ⟨x, rfl⟩ | hx' | ⟨y, rfl⟩ := h.mem_range_or x
  exacts [(ha x).2, (hx 0 hx').elim, (hZ.apply_neck 0 y (by norm_num)).2]

end Right

/-! ### Two tori -/

private theorem im_add_ne {w : ℂ} (hw : w ∈ gluingRing) (n : ℤ) : w.im + n ≠ 1 / 2 := fun h => by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((le_max_right |w.re| |w.im|).trans_lt (max_lt_of_mem_gluingRing hw))
  have h3 : (0 : ℝ) < n := by linarith
  have h4 : (n : ℝ) < 1 := by linarith
  exact absurd (Int.add_one_le_iff.2 (by exact_mod_cast h3 : 0 < n))
    (not_le.2 (by exact_mod_cast h4))

/-- The coordinates of the second torus. -/
private def secondTorus (z : ℂ) : SewnTori := ConformalSewing.toRight.symm (PropertyP.torusMap z)

/-- The middle circles of the two tori are apart. -/
private theorem middle_notMem (t : ℝ) : secondTorus ⟨t, 1 / 2⟩ ∉ upperTorus '' holedPlane ∧
    upperTorus ⟨t, 1 / 2⟩ ∉ secondTorus '' holedPlane := by
  have h0 (z : ℂ) : secondTorus z = lowerTorus (conj z) := by
    rw [lowerTorus, Complex.conj_conj, secondTorus]
  have h1 := (mk_half_mem_holedPlane t).2
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨w, hw, m, n, m', n', -, h2⟩ := (isDoubleTorus_sewnTori.eq_iff z _ hz
      (conj_mem_holedPlane h1)).1 (h.trans (h0 _))
    refine im_add_ne (ringInversion_mem hw) (n' + 1) ?_
    have h3 : -(1 / 2) = (ringInversion w).im + n' := congrArg Complex.im h2
    push_cast
    linarith
  · rintro ⟨z, hz, h⟩
    obtain ⟨w, hw, m, n, m', n', h2, -⟩ := (isDoubleTorus_sewnTori.eq_iff _ _ h1
      (conj_mem_holedPlane hz)).1 (h.symm.trans (h0 z))
    exact im_add_ne hw n (congrArg Complex.im h2).symm

section Both

variable {S : HoledMetric originCoordinates 0 r 1} {S' : HoledMetric originCoordinates 0 r (-1)}
  [MeasurableSpace (holedSurface originCoordinates 0 × FlatTorus 2)]
  [BorelSpace (holedSurface originCoordinates 0 × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface originCoordinates 0 × FlatTorus 2) (lineSlice hg) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface originCoordinates 0 × FlatTorus 2) (lineSlice hg)
    (-1)} {Q : holedSurface originCoordinates 0 → Matrix (Fin 2) (Fin 2) ℂ}

/-- **The closed sum** of two tori with a hole. -/
theorem hasTwistedSum_both {x₀ : FlatTorus 2} (hx₀ : IsLineOf (𝓡 2) {x₀} g) (hr : 0 < r)
    (hr' : r ≤ 1 / 16) (hL : S.IsHalf (fun _ => .single 0 0 1) handleShift L)
    (hR : S'.IsHalf Q handleShift R) (hQ : S'.IsCollarLine Q) : HasTwistedSum L R 2 := by
  have h0 := ball_subset_originCoord_target
  obtain ⟨γ, h⟩ := isJoined_conformalSewing hr S S' ((closedBall_exp_subset hr').trans h0)
  let _ : MeasurableSpace (SewnTori × FlatTorus 2) := borel _
  have : BorelSpace (SewnTori × FlatTorus 2) := ⟨rfl⟩
  obtain ⟨Z, Q₀, f₀, hZ, ha, ha', hl, -⟩ := h.exists_closedSum hL hR
  let a (x : AngleTorus) : SewnTori := ConformalSewing.toLeft.symm x
  let a' (x : AngleTorus) : SewnTori := ConformalSewing.toRight.symm x
  refine ⟨_, _, _, inferInstance, inferInstance, _, inferInstance, Z, γ, Q₀, f₀, hZ,
    h.isTwistedSurface isOfType_sewnTori hZ.isLineField (fun x => (ha x).1)
      (fun y => (hZ.apply_neck 0 y (by norm_num)).1) (fun y => (ha' y).1) hQ hZ.contMDiff (N := 1)
      (b := ![fun x => a x, fun x => a' x]) (p := ![upperTorus, secondTorus])
      (Fin.forall_fin_two.2 ⟨isHoledTorus_upperTorus, isHoledTorus_toRight_symm h0⟩)
      (Fin.forall_fin_two.2 ⟨fun x z h => congrArg a h, fun x z h => congrArg a' h⟩)
      (Fin.forall_fin_two.2 ⟨fun x => (ha x).2, fun x => (ha' x).2⟩) (fun x hx => ?_)
      (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => (h rfl).elim, fun _ t =>
        (middle_notMem t).1⟩, Fin.forall_fin_two.2 ⟨fun _ t => (middle_notMem t).2,
          fun h => (h rfl).elim⟩⟩)
      fun t ht => Fin.forall_fin_two.2 ⟨S'.exists_map_half_eq_left hr hr' h0 ht,
        (S'.exists_map_half_eq_right hr hr' ht).imp fun s hs => ⟨hs.1, congrArg a' hs.2⟩⟩,
    hZ.hasOddBand hx₀ hr hr' h.isLocalDiffeomorph_left h.injective_left (S := S)
      (fun x _ y _ => (ha x).1.trans (ha y).1.symm) (fun x => (ha x).2) hL.frame_eq
      (fun n => (Z.neck n).isNeckHalf_left.toIsIdentification)
      (fun q (hq : 0 < q.1) => by linarith) hl⟩
  obtain hx' | hx' | ⟨y, rfl⟩ := h.mem_range_or x
  exacts [(hx 0 hx').elim, (hx 1 hx').elim, (hZ.apply_neck 0 y (by norm_num)).2]

end Both

end FurtherProofs.InstantonKnot
