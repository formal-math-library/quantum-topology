/-
Lemmas only: the order of the generators of a model of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.RectangleEnds
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExact
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLevels

/-!
# The triangular order of a model quadruple

In a model of the surgery triangle the generators of the middle pair are ordered by their levels
and, within a level, by their kinds.  Every disc, triangle or rectangle of multiplicity zero at the
basepoint then goes down in this order, except the triangles from a generator to its copy.  Only
existence of the curve is used, so the order serves counts with any coefficients (Ozsváth and
Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
proof of Theorem 9.12).

## Main results

* `FloerTheory.SignedRectangles.exists_modelOrder`: the order.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {M : MultiDiagram 4} {Δ : MultiAnalyticData M} {e : ℕ}
  {c : Fin e → Circle → M.Surface} {Q K : Set M.Surface} {circ : M.Surface → Fin M.d}
  {lo hi : M.Surface → ℝ} {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}
  (H : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g) [Subsingleton (Fin M.k)] (m : Fin M.k)
  {A : ∀ i j, M.Generator i j → ℚ} (hA : M.IsLevelSystem z A)
include H hA

/-- The readings at the ends of a rigid triangle of multiplicity zero that does not lower the
levels lie in the same windows. -/
theorem level_lt_or_windows_of_levelTriangle {j l : Fin 4} (hj : 0 < j) (hjl : j < l)
    {Jab Jbc Jac : M.PathOn} {T : ℝ} {L : M.FamilyOn}
    (hfam : IsTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T L)
    {x : M.Generator 0 j} {y : M.Generator j l} {v : M.Generator 0 l}
    (t : MinusTriangle.LevelTriangle (M.curve 0) (M.curve j) (M.curve l) (M.w m) L x y v 0) :
    A 0 l v < A 0 j x + A j l y ∨ ∃ s s' : Fin M.d → ℝ,
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) = x.1 ∧
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s' k))) = v.1 ∧
      SameWindows (circleSet (M.curve 0) ∩ circleSet c) circ lo hi s s' := by
  have hfree : IsWFreeTriangle M.w t.1.1.1 := fun m' k => by
    obtain rfl := Subsingleton.elim m' m
    exact ⟨fun hk => (existsUnique_isTriangleMultiplicity (M.w_notMem_circle' _ 0)
      (M.w_notMem_circle' _ j) (M.w_notMem_circle' _ l) t.1.1.1).unique hk t.2, fun hk => hk ▸ t.2⟩
  obtain ⟨f, hf, -, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hfam hfree t.1.2.2
  have hoff : ∀ p ∈ z, ∀ i, p ∉ circleSet (M.curve i) := fun p hp i h =>
    H.notMem p hp (mem_iUnion.2 ⟨i, h⟩)
  have hnn' : ∀ p ∈ z, 0 ≤ f p := fun p hp =>
    hnn p ⟨⟨trivial, fun h => h.elim (hoff p hp 0) (hoff p hp j)⟩, hoff p hp l⟩
  have hlev := hA.2 0 j l hj hjl x y v t.1.1.1 hfree f fun p hp =>
    (hmult p (hoff p hp 0) (hoff p hp j) (hoff p hp l) _).2 rfl
  rcases (Finset.sum_nonneg hnn').lt_or_eq with hpos | hzero
  · have : (0 : ℚ) < ∑ p ∈ z, (f p : ℚ) := by exact_mod_cast hpos
    exact Or.inl (by linarith)
  obtain ⟨s, s', hs, hs', hjump⟩ := hf.lower
  have hD : Disjoint (circleSet (M.curve j) ∪ circleSet (M.curve l)) K :=
    (H.miss j hj.ne').union_left (H.miss l (hj.trans hjl).ne')
  have hconst : ∀ u ∈ (univ \ (circleSet (M.curve 0) ∪ circleSet c)) \
      (circleSet (M.curve j) ∪ circleSet (M.curve l)),
      ∀ w ∈ connectedComponentIn ((univ \ (circleSet (M.curve 0) ∪ circleSet c)) \
        (circleSet (M.curve j) ∪ circleSet (M.curve l))) u, f w = f u := by
    have hsub : ∀ w ∈ (univ \ (circleSet (M.curve 0) ∪ circleSet c)) \
        (circleSet (M.curve j) ∪ circleSet (M.curve l)),
        w ∈ (univ \ (circleSet (M.curve 0) ∪ circleSet (M.curve j))) \ circleSet (M.curve l) := by
      simp only [Set.mem_sdiff, mem_union, mem_univ, true_and]
      tauto
    exact fun u hu w hw => hf.const u (hsub u hu) w (connectedComponentIn_mono u hsub hw)
  exact Or.inr ⟨s, s', hs, hs', windowCount_eq_of_eq_zero H.isFarData
    ((isClosed_circleSet_curve j).union (isClosed_circleSet_curve l)) hD hconst
    (fun k a ha _ => hjump k a ha)
    fun w hw => eq_zero_on_far H.isFarData H.subset H.meets hD hconst hnn' hzero.symm hw⟩

/-- The readings at the ends of a disc of index one and multiplicity zero that does not lower the
levels lie in the same windows. -/
theorem level_lt_or_windows_of_levelDisc {j : Fin 4} (hj : 0 < j) {J : M.PathOn}
    (hJ : (Δ.pairData 0 j hj.ne).IsPath J) {x y : M.Generator 0 j}
    (t : DiscLevels.LevelDisc (M.curve 0) (M.curve j) (M.w m) J x y 0) :
    A 0 j y < A 0 j x ∨ ∃ s s' : Fin M.d → ℝ,
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) = x.1 ∧
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s' k))) = y.1 ∧
      SameWindows (circleSet (M.curve 0) ∩ circleSet c) circ lo hi s s' := by
  have hfree : IsWFree (range ∘ M.curve 0) (range ∘ M.curve j) M.w t.1.1.1 := fun m' k => by
    obtain rfl := Subsingleton.elim m' m
    exact ⟨fun hk => (CLS.existsUnique_hasClassMultiplicity (M.w_notMem_circle' _ 0)
      (M.w_notMem_circle' _ j) t.1.1.1).unique hk t.2, fun hk => hk ▸ t.2⟩
  obtain ⟨-, u, hu, -⟩ := t.1.2
  have hac : ∀ (i : Fin 4) k, IsClosed (range (M.curve i k)) := fun i k =>
    (isCompact_range ((M.isCurveFamily_curve i).continuous k)).isClosed
  set P := (Δ.pairData 0 j hj.ne).toNearlySymmetricData
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := P.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (hac 0) (hac j) P.meetsEveryRegion hV hBV
    hJ.2.1 hu
  have hoff : ∀ p ∈ z, p ∈ offCurves (range ∘ M.curve 0) (range ∘ M.curve j) := fun p hp => by
    have h := H.notMem p hp
    simp only [mem_iUnion, not_exists] at h
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨h 0, h j⟩
  have hnn' : ∀ p ∈ z, 0 ≤ f p := fun p hp => hpos p (hoff p hp)
  have hlev := hA.1 0 j hj x y t.1.1.1 hfree f fun p hp => (hf p (hoff p hp) _).2 rfl
  rcases (Finset.sum_nonneg hnn').lt_or_eq with hlt | hzero
  · have : (0 : ℚ) < ∑ p ∈ z, (f p : ℚ) := by exact_mod_cast hlt
    exact Or.inl (by linarith)
  obtain ⟨s, s', -, -, hs, hs', -, -, hjump, -⟩ :=
    exists_boundary_jumps (M.isCurveFamily_curve 0) (M.isCurveFamily_curve j) hf
  have hconst : ∀ u ∈ (univ \ (circleSet (M.curve 0) ∪ circleSet c)) \ circleSet (M.curve j),
      ∀ w ∈ connectedComponentIn ((univ \ (circleSet (M.curve 0) ∪ circleSet c)) \
        circleSet (M.curve j)) u, f w = f u := by
    intro u hu w hw
    refine hf.eq_of_mem_connectedComponentIn (hac 0) (hac j)
      (fun h => h.elim (fun h => hu.1.2 (Or.inl h)) hu.2) (connectedComponentIn_mono u ?_ hw)
    exact fun w hw h => h.elim (fun h => hw.1.2 (Or.inl h)) hw.2
  exact Or.inr ⟨s, s', hs, hs', windowCount_eq_of_eq_zero H.isFarData (isClosed_circleSet_curve j)
    (H.miss j hj.ne') hconst (fun k a ha _ => hjump k a fun i hi => ha (mem_iUnion.2 ⟨i, hi⟩))
    fun w hw => eq_zero_on_far H.isFarData H.subset H.meets (H.miss j hj.ne') hconst hnn'
      hzero.symm hw⟩

omit hA

/-- **The triangular order of a model.**  At multiplicity zero the triangles of the two maps go
down away from the copies, the discs of the middle pair go down from the second kind to the first,
and the rectangles, at the two tops, from the first kind to the second. -/
theorem exists_modelOrder :
    ∃ r : M.Generator 0 1 ⊕ M.Generator 0 3 → M.Generator 0 1 ⊕ M.Generator 0 3 → Prop,
      IsStrictOrder _ r ∧
      (∀ (Jab Jbc Jac : M.PathOn) (T : ℝ) (L : M.FamilyOn),
        IsTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
            Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T L →
        ∀ x x' : M.Generator 0 1, x' ≠ x →
          Nonempty (MinusTriangle.LevelTriangle (M.curve 0) (M.curve 1) (M.curve 2) (M.w m) L
            x θ (g (Sum.inl x')) 0) → r (Sum.inl x') (Sum.inl x)) ∧
      (∀ (Jab Jbc Jac : M.PathOn) (T : ℝ) (L : M.FamilyOn),
        IsTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 2) (range ∘ M.curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T L →
        ∀ y y' : M.Generator 0 3, y' ≠ y →
          Nonempty (MinusTriangle.LevelTriangle (M.curve 0) (M.curve 2) (M.curve 3) (M.w m) L
            (g (Sum.inr y)) θ' y' 0) → r (Sum.inr y') (Sum.inr y)) ∧
      (∀ J : M.PathOn, (Δ.pairData 0 2 (by decide)).IsPath J →
        ∀ (x : M.Generator 0 1) (y : M.Generator 0 3),
          Nonempty (DiscLevels.LevelDisc (M.curve 0) (M.curve 2) (M.w m) J (g (Sum.inr y))
            (g (Sum.inl x)) 0) → r (Sum.inl x) (Sum.inr y)) ∧
      ∀ (P : Fin 4 → M.PathOn) (σ : ℝ → ℝ) (Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace M.Surface M.d,
          TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q),
        IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr →
        ∀ (x : M.Generator 0 1) (y : M.Generator 0 3),
          (∃ t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x θ θ' y,
            HasRectangleWinding (M.w m) t.1.1 0) → r (Sum.inr y) (Sum.inl x) := by
  obtain ⟨A, hA, hrect⟩ := M.exists_isLevelSystem_rectangles H.notMem H.vanishes
  let κ : M.Generator 0 1 ⊕ M.Generator 0 3 → ℚ ×ₗ ℕ :=
    fun u => toLex (A 0 2 (g u), Sum.elim (fun _ => 1) (fun _ => 0) u)
  refine ⟨fun u v => κ u < κ v,
    { irrefl := fun u => lt_irrefl (κ u), trans := fun u v w => lt_trans }, ?_, ?_, ?_, ?_⟩
  · rintro Jab Jbc Jac T L hL x x' hne ⟨t⟩
    refine Prod.Lex.left _ _ (lt_of_lt_of_eq ?_ (H.level₁ A hA x).symm)
    refine (level_lt_or_windows_of_levelTriangle H m hA (by decide) (by decide) hL
      t).resolve_right ?_
    rintro ⟨s, s', hs, hs', hw⟩
    exact hne (Sum.inl_injective
      (H.eq_of_sameWindows (x := Sum.inl x) (y := Sum.inl x') hs hs' hw)).symm
  · rintro Jab Jbc Jac T L hL y y' hne ⟨t⟩
    refine Prod.Lex.left _ _ ?_
    have h := (level_lt_or_windows_of_levelTriangle H m hA (by decide) (by decide) hL
      t).resolve_right (by
        rintro ⟨s, s', hs, hs', hw⟩
        exact hne (Sum.inr_injective (H.eq_of_sameWindows (x := Sum.inr y') (y := Sum.inr y) hs' hs
          fun p hp => (hw p hp).symm)))
    rw [H.level₂ A hA] at h
    show A 0 2 (g (Sum.inr y')) < A 0 2 (g (Sum.inr y))
    rw [H.level₂ A hA, H.level₂ A hA]
    linarith
  · rintro J hJ x y ⟨t⟩
    refine Prod.Lex.left _ _ ((level_lt_or_windows_of_levelDisc H m hA (by decide) hJ
      t).resolve_right ?_)
    rintro ⟨s, s', hs, hs', hw⟩
    obtain ⟨s₁, hs₁⟩ := exists_reading x
    refine Sum.inl_ne_inr (H.eq_of_sameWindows (x := Sum.inl x) (y := Sum.inr y) hs₁ hs
      fun p hp => ?_)
    rw [H.windows (Sum.inl x) s₁ s' hs₁ hs' p hp, hw p hp]
  · rintro P σ Jr hJr x y ⟨t, ht⟩
    have hle := hrect 0 1 2 3 (by decide) (by decide) (by decide) x θ θ' y t.1.1
      (fun m' => Subsingleton.elim m m' ▸ ht) fun p hp k hk =>
      Δ.winding_nonneg_of_rectangle_member hJr (by decide) (by decide) (by decide) (by decide)
        t.2.2 (H.notMem p hp) hk
    rcases lt_or_eq_of_le (show A 0 2 (g (Sum.inr y)) ≤ A 0 2 (g (Sum.inl x)) by
      rw [H.level₁ A hA, H.level₂ A hA]; linarith) with h | h
    · exact Prod.Lex.left _ _ h
    · show toLex (A 0 2 (g (Sum.inr y)), (0 : ℕ)) < toLex (A 0 2 (g (Sum.inl x)), (1 : ℕ))
      rw [h]
      exact Prod.Lex.right _ zero_lt_one

end FloerTheory.SignedRectangles

end
