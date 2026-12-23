/-
The crossings and charts of the capped diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.Capping
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Charts
import Canon.Lemmas.FloerTheory.DiagonalPiece.Code
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.Arcs

/-!
# The crossings and charts of the capped diagram

The crossings of the capped diagram are the points of the picture other than the crossing of the
axes and the crossings of the diagram other than the puncture.  Their charts are the charts of the
picture and the charts of the code reflected, shrunk and carried to the sewn surface.

## Main definitions

* `FloerTheory.BorderedUniqueness.cappedPoint`: the crossings.
* `FloerTheory.BorderedUniqueness.IsCappedCharts`: the charts.

## Main results

* `FloerTheory.BorderedUniqueness.exists_cappedCharts`: they exist.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open BorderedFloer.CurvePairing
open FloerTheory.DiagonalPiece (oldPoint newPoint point)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : AnalyticBorderedDiagram torusCircle} {m : ℕ} {p₀ : Fin m} {pt₀ : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {push : M → M}
  {a : Fin (H.alphaCount + 1) → Circle → M} {b : Fin (H.alphaCount + 1 + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ}
  {cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {N : Circle × ℝ → M}

/-- The number of a point of the picture other than the crossing of the axes, the crossing of the
loops being the extra point. -/
def piecePoint (p₀ : Fin m) : PicturePoint → Fin (m + 8) :=
  Sum.elim newPoint fun _ => oldPoint p₀

theorem piecePoint_inl (q : Path) : piecePoint p₀ (Sum.inl q) = newPoint q :=
  rfl

theorem piecePoint_inr_zero : piecePoint p₀ (Sum.inr 0) = oldPoint p₀ :=
  rfl

/-- Every crossing is one of the picture or an old one. -/
theorem piecePoint_cases (p₀ : Fin m) (z : Fin (m + 8)) :
    (∃ P, P ≠ Sum.inr 1 ∧ z = piecePoint p₀ P) ∨ ∃ p, p ≠ p₀ ∧ z = oldPoint p := by
  rcases DiagonalPiece.point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · by_cases hp : p = p₀
    · exact Or.inl ⟨Sum.inr 0, by decide, by rw [hp]; rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  · exact Or.inl ⟨Sum.inl q, by simp, rfl⟩

/-- The crossings of the capped diagram. -/
def cappedPoint (φ : ℝ × ℝ → M) (e : H.Surface → M) (push : M → M) (p₀ : Fin m)
    (pt₀ : Fin m → H.Surface) (z : Fin (m + 8)) : M :=
  Sum.elim (fun p => if p = p₀ then push (φ (pushOut (chartMap (Sum.inr 0) 0)))
      else push (e (pt₀ p)))
    (fun q => push (φ (pushOut (chartMap (Sum.inl q) 0)))) (point.symm z)

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace M] in
/-- A crossing of the picture. -/
theorem cappedPoint_piece {P : PicturePoint} (hP : P ≠ Sum.inr 1) :
    cappedPoint φ e push p₀ pt₀ (piecePoint p₀ P) = push (φ (pushOut (chartMap P 0))) := by
  rcases P with q | i
  · simp [cappedPoint, piecePoint, newPoint]
  · obtain rfl : i = 0 := by
      by_contra h
      exact hP (congrArg Sum.inr (by omega))
    simp [cappedPoint, piecePoint, oldPoint]

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace M] in
/-- An old crossing. -/
theorem cappedPoint_old {p : Fin m} (hp : p ≠ p₀) :
    cappedPoint φ e push p₀ pt₀ (oldPoint p) = push (e (pt₀ p)) := by
  simp [cappedPoint, oldPoint, hp]

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The picture's side of the seam at a point of the boundary. -/
theorem pictureSide_apply (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) (x : ℝ × ℝ) :
    push (boundaryMap φ pushOut (φ x)) = push (φ (pushOut x)) :=
  congrArg push (boundaryMap_apply hφ (fun _ _ h => isTranslate_pushOut h) x)

/-- The charts `cc` at the crossings of the capped diagram: those of the picture on the one side
of the seam, those `c` of the code reflected on the other, shrunk and carried over. -/
structure IsCappedCharts (φ : ℝ × ℝ → M) (e : H.Surface → M) (push : M → M) (p₀ : Fin m)
    (c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ)
    (cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ)
    (cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (N : Circle × ℝ → M)
    (cc : Fin (m + 8) → OpenPartialHomeomorph
      (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ) : Prop where
  /-- The charts are onto the disc. -/
  target : ∀ z, (cc z).target = ball 0 1
  /-- The crossings of the picture. -/
  piece : ∀ P, P ≠ Sum.inr 1 → ∃ (f : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ) (ε : ℝ),
    f.target = ball 0 1 ∧
    (∀ z ∈ ball (0 : ℂ) 1, ((f.symm z : (𝓡∂ 3).boundary M) : M) = φ (chartMap P z)) ∧
    IsCarried (fun y => push (boundaryMap φ pushOut y)) (centre cT) f ε (cc (piecePoint p₀ P))
  /-- The old crossings. -/
  old : ∀ p, p ≠ p₀ → ∃ (d : OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (ε : ℝ),
    d.target = ball 0 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, d.symm z = (c p).symm (mirror z)) ∧
    IsCarried (push ∘ e) (centre cH) d ε (cc (oldPoint p))

variable (hK : IsCapping φ o e Hα Hβ turn Κ push a b l (c p₀) cT cH N)

include hK

/-- **The charts of the capped diagram exist.** -/
theorem exists_cappedCharts (hc : ∀ p, (c p).target = ball 0 1)
    (hne : ∀ p, p ≠ p₀ → centre (c p) ≠ centre (c p₀)) :
    ∃ cc, IsCappedCharts φ e push p₀ c cT cH N cc := by
  classical
  have hφ := hK.bordered
  have hP : ∀ P : PicturePoint, P ≠ Sum.inr 1 → ∃ (f : OpenPartialHomeomorph
      ((𝓡∂ 3).boundary M) ℂ) (ε : ℝ) (g : OpenPartialHomeomorph
      (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ),
      f.target = ball 0 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ((f.symm z : (𝓡∂ 3).boundary M) : M) = φ (chartMap P z)) ∧
      g.target = ball 0 1 ∧
      IsCarried (fun y => push (boundaryMap φ pushOut y)) (centre cT) f ε g := fun P hP => by
    obtain ⟨f, hf, hfe⟩ := exists_torusChart hφ (f := chartMap P)
      (continuous_chartMap P).continuousOn fun z hz w hw h => chartMap_injective hz hw h
    have h0 : centre f ≠ centre cT := by
      rw [hK.centre_left, centre, hfe 0 (mem_ball_self one_pos), Ne,
        apply_eq_iff_isTranslate hφ, ← show chartMap (Sum.inr 1) 0 = 0 by simp [chartMap_inr_one]]
      exact fun h => hP (point_unique h)
    obtain ⟨ε, g, hε, hg, hge⟩ := hK.seam.exists_chart_left hf h0
    exact ⟨f, ε, g, hf, hfe, hg, hε, hge⟩
  have hp : ∀ p, p ≠ p₀ → ∃ (d : OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (ε : ℝ)
      (g : OpenPartialHomeomorph
        (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ),
      d.target = ball 0 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, d.symm z = (c p).symm (mirror z)) ∧
      g.target = ball 0 1 ∧ IsCarried (push ∘ e) (centre cH) d ε g := fun p hp => by
    let d := (c p).trans mirror.toOpenPartialHomeomorph
    have hd : d.target = ball 0 1 := by
      ext z
      simp [d, hc p, show mirror.symm z = mirror z from rfl, norm_mirror]
    have hde : ∀ z, d.symm z = (c p).symm (mirror z) := fun z => rfl
    have h0 : centre d ≠ centre cH := by
      rw [hK.mirror_right.2.1, centre, hde, show mirror 0 = 0 by simp [mirror]]
      exact hne p hp
    have := hK.seam.symm.exists_chart_left hd h0
    rw [IsSeam.sewn_symm] at this
    obtain ⟨ε, g, hε, hg, hge⟩ := this
    exact ⟨d, ε, g, hd, fun z _ => hde z, hg, hε, hge⟩
  choose fP εP gP hP using hP
  choose dp εp gp hp using hp
  refine ⟨fun z => Sum.elim (fun p => if h : p = p₀ then gP (Sum.inr 0) (by decide) else gp p h)
    (fun q => gP (Sum.inl q) (by simp)) (point.symm z), ⟨fun z => ?_, fun P hP' => ?_,
    fun p hp' => ?_⟩⟩
  · rcases point.symm z with p | q
    · by_cases h : p = p₀
      · simpa [h] using (hP (Sum.inr 0) (by decide)).2.2.1
      · simpa [h] using (hp p h).2.2.1
    · simpa using (hP (Sum.inl q) (by simp)).2.2.1
  · obtain ⟨h1, h2, -, h4⟩ := hP P hP'
    refine ⟨fP P hP', εP P hP', h1, h2, ?_⟩
    rcases P with q | i
    · simpa [piecePoint, newPoint] using h4
    · obtain rfl : i = 0 := by
        by_contra h
        exact hP' (congrArg Sum.inr (by omega))
      simpa [piecePoint, oldPoint] using h4
  · obtain ⟨h1, h2, -, h4⟩ := hp p hp'
    exact ⟨dp p hp', εp p hp', h1, h2, by simpa [oldPoint, hp'] using h4⟩

variable {cc : Fin (m + 8) → OpenPartialHomeomorph
  (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ}

/-- The charts are centred at the crossings. -/
theorem IsCappedCharts.centre_eq (hcc : IsCappedCharts φ e push p₀ c cT cH N cc)
    (hpt : ∀ p, centre (c p) = pt₀ p) (z : Fin (m + 8)) :
    centre (cc z) = cappedPoint φ e push p₀ pt₀ z := by
  rcases piecePoint_cases p₀ z with ⟨P, hP, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨f, ε, -, hfe, hf⟩ := hcc.piece P hP
    rw [hf.centre_eq.1, centre, hfe 0 (mem_ball_self one_pos), cappedPoint_piece hP]
    exact pictureSide_apply hK.bordered _
  · obtain ⟨d, ε, -, hde, hd⟩ := hcc.old p hp
    rw [hd.centre_eq.1, centre, hde 0 (mem_ball_self one_pos), cappedPoint_old hp,
      show mirror 0 = 0 by simp [mirror]]
    exact congrArg (push ∘ e) (hpt p)

end FloerTheory.BorderedUniqueness
