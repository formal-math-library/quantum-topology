import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SpiralTriangles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenBlock
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenRigidity

/-!
# The face of the risen generators

A class of triangles of index zero without negative multiplicity from one risen generator to the
generator near another differs from the small triangle of that one by a class of discs of index
zero that is not negative at finitely many test points.  These classes order the risen generators
of a torsion part, and a triangle from a generator to the one near it has the multiplicities of
the small triangle, so vanishes where it does.  So, as the small triangle counts odd, the matrix
of the twisted triangle map between them has ones on the diagonal and is triangular: its
determinant is a unit (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, Section 9, the proof of the exact sequence).

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.eventually_risenFace`:
  the face. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FloerTheory.AbsoluteGrading (IsTorsionAt)

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- **The face.** Near the complex structure, the twisted triangle map from the risen generators
of a torsion part to the generators near them is unitriangular. -/
theorem IsWinding.eventually_risenFace (hw : F.IsWinding n h) (hn : n ≠ 0) (hd : 0 < d)
    {j : Fin k} (hj : j ∈ A) {ψ : ℝ} (hψ : ∀ q, ∀ m : ℤ,
      F.windBand A n q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower)
    {x₀ : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator}
    (hx₀ : IsTorsionAt _ x₀)
    (hmono : ∀ (c : F.GeneratorIndex A n) (x : ℝ) (l : ℤ),
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
      hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c ∈
          part _ x₀ →
      ∀ u ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise x l),
        deriv (F.windAngle n h j) u < 0)
    (hinj : ∀ (c c' : F.GeneratorIndex A n) (x : ℝ) (l l' : ℤ),
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
      c'.1.2 (F.idx j) = Crossing.wound j Piece.rise x l' →
      hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c ∈
          part _ x₀ →
      hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c' ∈
          part _ x₀ →
      c.1.1 = c'.1.1 → (∀ q, q ≠ F.idx j → c.1.2 q = c'.1.2 q) → l = l') :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (hs : F.IsThetaShift A j n h η ψ)
      (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
      (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ),
      (hs.triple hd hA hA').IsAdmissible →
      ∀ θ : (hs.triple hd hA hA').Generator 1 2, θ.1 = F.thetaPoint A j n h ψ →
      ∃ D : F.GeneratorIndex A n → Set (hs.triple hd hA hA').Surface,
        (∀ (c : F.GeneratorIndex A n) (x : ℝ) (l : ℤ),
          c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
          hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c ∈
              part _ x₀ →
          ∀ (g : (hs.triple hd hA hA').Generator 0 1) (g' : (hs.triple hd hA hA').Generator 0 2),
            g.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) →
            g'.1 = SymmetricProductSpace.mk (fun q =>
              F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
                (if q = F.idx j then Crossing.straight x else c.1.2 q)) →
            ∀ Δ : MultiAnalyticData (hs.triple hd hA hA'),
              HasOddCountAt Δ 0 1 2 g.1 θ.1 g'.1 (D c)) ∧
        ∀ K : ℂ → ∀ y : SymmetricProductSpace (hs.triple hd hA hA').Surface
            (hs.triple hd hA hA').d,
            TangentSpace 𝓘(ℝ, Fin (hs.triple hd hA hA').d → ℂ) y →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (hs.triple hd hA hA').d → ℂ) y,
          (∀ (g : (hs.triple hd hA hA').Generator 0 1) (g' : (hs.triple hd hA hA').Generator 0 2)
            (t : MinusTriangle.RigidTriangles (range ∘ (hs.triple hd hA hA').curve 0)
              (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) K
              g.1 θ.1 g'.1),
            ∀ w ∉ ⋃ b, familySet (hs.triple hd hA hA').curve b, ∀ m : ℤ,
              IsTriangleMultiplicity w t.1.1 m → 0 ≤ m) →
          (∀ (c : F.GeneratorIndex A n) (x : ℝ) (l : ℤ),
            c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
            hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c ∈
                part _ x₀ →
            ∀ (g : (hs.triple hd hA hA').Generator 0 1)
              (g' : (hs.triple hd hA hA').Generator 0 2),
              g.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) →
              g'.1 = SymmetricProductSpace.mk (fun q =>
                F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
                  (if q = F.idx j then Crossing.straight x else c.1.2 q)) →
              Odd (trianglesVanishingAt (hs.triple hd hA hA') 0 1 2 K g.1 θ.1 g'.1
                (D c)).ncard) →
          ∀ P : ∀ x y v, TriangleClass (torus (range ∘ (hs.triple hd hA hA').curve 0))
              (torus (range ∘ (hs.triple hd hA hA').curve 1))
              (torus (range ∘ (hs.triple hd hA hA').curve 2)) x y v → Prop,
          (∀ x v (e : TriangleClass (torus (range ∘ (hs.triple hd hA hA').curve 0))
              (torus (range ∘ (hs.triple hd hA hA').curve 1))
              (torus (range ∘ (hs.triple hd hA hA').curve 2)) x θ.1 v),
            IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
              (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) e 0 →
            P x θ.1 v e) →
          ∀ {L : ℕ} (p : Fin L → (hs.triple hd hA hA').Surface),
          (∀ i, p i ∈ range F.turnLeft ∪ range F.turnRight) →
          ∀ {R : Type} [CommRing R] [CharP R 2] (u : Fin L → R) {ι : Type} [Fintype ι]
            [DecidableEq ι] (c : ι → F.GeneratorIndex A n), Injective c →
          ∀ (x : ι → ℝ) (l : ι → ℤ),
          (∀ i, (c i).1.2 (F.idx j) = Crossing.wound j Piece.rise (x i) (l i)) →
          (∀ i, hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
            (c i) ∈ part _ x₀) →
          ∀ (g : ι → (hs.triple hd hA hA').Generator 0 1)
            (g' : ι → (hs.triple hd hA hA').Generator 0 2),
          (∀ i, (g i).1 = SymmetricProductSpace.mk
            (fun q => F.crossingPoint A n h q ((c i).1.2 q))) →
          (∀ i, (g' i).1 = SymmetricProductSpace.mk (fun q =>
            F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
              (if q = F.idx j then Crossing.straight (x i) else (c i).1.2 q))) →
          IsUnit (Matrix.of fun i i' => ∑ᶠ t : Selected ((hs.triple hd hA hA').curve 0)
              ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) K P (g i') θ (g' i),
            Weighted.triangleWeight u ((hs.triple hd hA hA').curve 0)
              ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) p K t.1).det := by
  classical
  have hh := hw.isSmallTranslate
  have : Finite (F.GeneratorIndex A n) :=
    have := (hh.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).finite_generator
    Finite.of_equiv _ (hh.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).symm
  set G := hh.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) with hG
  -- the test points
  obtain ⟨Zt, hZtf, hZto, hZtj, hZtper, hrigid⟩ := hw.exists_testPoints hn hj
  obtain ⟨δ, ρ, Ln, hLf, hLo, hbox⟩ := hh.exists_lensPoints A j hψ
  set Z : Set X := Zt ∪ Ln with hZ
  set W : Set X := insert F.z (Z ∪ (range F.turnLeft ∪ range F.turnRight)) with hWdef
  have hWA : ∀ w ∈ W, w ∉ circleSet F.lower ∪ circleSet (F.family A n h) := by
    rintro w (rfl | (hw' | hw') | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hw.z_notMem A, disjoint_left.1 hZto hw', (hLo w hw').1, (hw.turn_notMem hn A i).1,
      (hw.turn_notMem hn A i).2]
  have hZj : ∀ (c : F.GeneratorIndex A n) (x : ℝ) (l : ℤ),
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
      Disjoint Z (F.dual j '' {p | p.2 ∈ uIcc (-3 / 4)
        (F.crossingHeight n h j Piece.rise x l)}) := by
    intro c x l hc
    refine disjoint_union_left.2 ⟨hZtj c x l hc, disjoint_left.2 fun w hwL => ?_⟩
    rintro ⟨p, hp, e⟩
    obtain ⟨-, -, hxI, hxP, hl⟩ := hc ▸ c.2 (F.idx j)
    obtain ⟨⟨h₁, h₂⟩, -⟩ := hh.crossingHeight_spec hxI hxP hl
    simp only [Piece.lo, Piece.hi] at h₁ h₂
    exact (hLo w hwL).2 p (_root_.abs_lt.2
      ⟨lt_of_lt_of_le (lt_min (by norm_num) (by linarith)) hp.1,
        lt_of_le_of_lt hp.2 (max_lt (by norm_num) (by linarith))⟩) e
  have hdual : ∀ (c : F.GeneratorIndex A n) (x : ℝ) (l : ℤ),
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
      ∀ w ∈ W, ∀ s, F.dual j (s, -3 / 4) ≠ w := by
    rintro c x l hc w (rfl | hwZ | ⟨i, rfl⟩ | ⟨i, rfl⟩) s e
    · exact F.z_notMem_dual j (s, -3 / 4) (by norm_num) e
    · exact disjoint_left.1 (hZj c x l hc) hwZ ⟨(s, -3 / 4), left_mem_uIcc, e⟩
    all_goals
      obtain rfl := F.dual_disjoint j i (s, -3 / 4) (_, -17 / 20) (by norm_num) (by norm_num) e
      have := ((F.isBand_dual j).injective (s, -3 / 4) (_, -17 / 20) (by norm_num) (by norm_num)
        e).1
      norm_num at this
  have hZf : Z.Finite := hZtf.union hLf
  -- what holds for small shifts
  have hev₁ : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q, 2 * |η| < ρ q :=
    eventually_all.2 fun q => ((continuous_abs (G := ℝ)).const_mul 2).tendsto' 0 0 (by simp)
      |>.eventually (gt_mem_nhds (hbox q).1.2.2.1)
  have hev₂ : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ w ∈ W, ∀ q, ∀ s r, |r| < 1 → |r - h q s| ≤ 2 * |η| →
      F.windBand A n q (s, r) ≠ w :=
    (eventually_all_finite ((hZf.union ((finite_range _).union (finite_range _))).insert _)).2
      fun w hwW => eventually_all.2 fun q =>
        hh.eventually_notMem_strip fun e => hWA w hwW (Or.inr (mem_iUnion.2 ⟨q, e⟩))
  have hev₃ := eventually_all.2 fun c : F.GeneratorIndex A n =>
    show ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x l, c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
      G c ∈ part _ x₀ → ∀ (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
      (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
      (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ),
      (hs.triple hd hA hA').IsAdmissible →
      ∀ (g : (hs.triple hd hA hA').Generator 0 1) (θ : (hs.triple hd hA hA').Generator 1 2)
        (g' : (hs.triple hd hA hA').Generator 0 2),
        g.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) →
        θ.1 = F.thetaPoint A j n h ψ →
        g'.1 = SymmetricProductSpace.mk (fun q =>
          F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
            (if q = F.idx j then Crossing.straight x else c.1.2 q)) →
        ∃ e : (hs.triple hd hA hA').TriClass g θ g',
          IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
            (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) e 0 ∧
          IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) F.z e 0 ∧
          (∀ i, IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) (F.turnLeft i) e 0 ∧
            IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) (F.turnRight i) e 0) ∧
          (∀ p ∈ Z, IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) p e 0) ∧
          ∀ Δ : MultiAnalyticData (hs.triple hd hA hA'),
            HasOddCountAt Δ 0 1 2 g.1 θ.1 g'.1
              {p | (∀ m, p ∉ circleSet ((hs.triple hd hA hA').curve m)) ∧
                IsTriangleMultiplicity p e 0}
    from by
      by_cases hc : ∃ x l, c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l ∧ G c ∈ part _ x₀
      · obtain ⟨x, l, hc, hm⟩ := hc
        filter_upwards [hh.eventually_exists_spiralClass hj hψ c hc (hmono c x l hc hm) hZf
          (disjoint_left.2 fun w hwZ hm' => hWA w (Or.inr (Or.inl hwZ)) (Or.inr hm'))
          (hZj c x l hc)] with η hη x' l' hc' _
        obtain ⟨-, -, rfl, rfl⟩ := Crossing.wound.inj (hc.symm.trans hc')
        exact hη
      · exact Eventually.of_forall fun η x l hc' hm => absurd ⟨x, l, hc', hm⟩ hc
  filter_upwards [hev₁.filter_mono nhdsWithin_le_nhds, hev₂.filter_mono nhdsWithin_le_nhds, hev₃]
    with η hη₁ hη₂ hspiral hs hA hA' hadm θ hθ
  obtain ⟨θ, hθmem⟩ := θ
  obtain rfl : θ = F.thetaPoint A j n h ψ := hθ
  simp only
  have hb : ∀ q s, |h q s| + 2 * |η| ≤ 1 := fun q s => by linarith [hη₁ q, (hbox q).1.2.2.2 s]
  -- the points of `W` are off the circles and the strips
  have hWoff : ∀ (c : F.GeneratorIndex A n) (x : ℝ) (l : ℤ),
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l → ∀ w ∈ W,
      (∀ i, w ∉ range (F.lower i)) ∧ (∀ i, w ∉ range (F.family A n h i)) ∧
      (∀ i, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i)) ∧
      ∀ q, q ≠ F.idx j → ∀ s r, |r - h q s| ≤ 2 * |η| → F.windBand A n q (s, r) ≠ w := by
    intro c x l hc w hwW
    have hstrip : ∀ q s r, |r - h q s| ≤ 2 * |η| → F.windBand A n q (s, r) ≠ w := fun q s r hr =>
      hη₂ w hwW q s r
        (by linarith [hη₁ q, (hbox q).1.2.2.2 s, abs_sub_abs_le_abs_sub r (h q s)]) hr
    exact ⟨fun i e => hWA w hwW (Or.inl (mem_iUnion.2 ⟨i, e⟩)),
      fun i e => hWA w hwW (Or.inr (mem_iUnion.2 ⟨i, e⟩)),
      hs.notMem_erase_of_notMem_strip (hdual c x l hc w hwW) fun q _ => hstrip q,
      fun q _ => hstrip q⟩
  -- the small triangles
  have hD : ∀ c : F.GeneratorIndex A n, ∃ Dc : Set X, ∀ (x : ℝ) (l : ℤ),
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l → G c ∈ part _ x₀ →
      ∀ (g : (hs.triple hd hA hA').Generator 0 1) (g' : (hs.triple hd hA hA').Generator 0 2),
        g.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) →
        g'.1 = SymmetricProductSpace.mk (fun q =>
          F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
            (if q = F.idx j then Crossing.straight x else c.1.2 q)) →
        (∀ Δ : MultiAnalyticData (hs.triple hd hA hA'),
            HasOddCountAt Δ 0 1 2 g.1 (F.thetaPoint A j n h ψ) g'.1 Dc) ∧ W ⊆ Dc ∧
        ∃ e₀ : (hs.triple hd hA hA').TriClass g ⟨_, hθmem⟩ g',
          IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
            (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) e₀ 0 ∧
          ∀ w ∈ Dc, (∀ i, w ∉ range (F.lower i)) ∧ (∀ i, w ∉ range (F.family A n h i)) ∧
            (∀ i, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i)) ∧
            IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) w e₀ 0 := by
    intro c
    by_cases hex : ∃ (x : ℝ) (l : ℤ) (g : (hs.triple hd hA hA').Generator 0 1)
        (g' : (hs.triple hd hA hA').Generator 0 2),
        c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l ∧ G c ∈ part _ x₀ ∧
        g.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) ∧
        g'.1 = SymmetricProductSpace.mk (fun q =>
          F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
            (if q = F.idx j then Crossing.straight x else c.1.2 q))
    · obtain ⟨x, l, g, g', hc, hm, hg, hg'⟩ := hex
      obtain ⟨e, he, hez, het, heZ, hodd⟩ :=
        hspiral c x l hc hm hs hd hA hA' hadm g ⟨_, hθmem⟩ g' hg rfl hg'
      refine ⟨{p : (hs.triple hd hA hA').Surface |
        (∀ m, p ∉ circleSet ((hs.triple hd hA hA').curve m)) ∧ IsTriangleMultiplicity p e 0},
        fun x₁ l₁ hc₁ _ g₁ g₁' hg₁ hg₁' => ?_⟩
      obtain ⟨-, -, rfl, rfl⟩ := Crossing.wound.inj (hc.symm.trans hc₁)
      obtain rfl : g₁ = g := Subtype.ext (hg₁.trans hg.symm)
      obtain rfl : g₁' = g' := Subtype.ext (hg₁'.trans hg'.symm)
      refine ⟨hodd, fun w hwW => ⟨fun m => ?_, ?_⟩, e, he, fun p hp =>
        ⟨fun i hi => hp.1 0 (mem_iUnion.2 ⟨i, hi⟩), fun i hi => hp.1 1 (mem_iUnion.2 ⟨i, hi⟩),
          fun i hi => hp.1 2 (mem_iUnion.2 ⟨i, hi⟩), hp.2⟩⟩
      · obtain ⟨h₁, h₂, h₃, -⟩ := hWoff c x l hc w hwW
        fin_cases m <;> intro hm' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm'
        exacts [h₁ i hi, h₂ i hi, h₃ i hi]
      · rcases hwW with rfl | hwZ | ⟨i, rfl⟩ | ⟨i, rfl⟩
        exacts [hez, heZ w hwZ, (het i).1, (het i).2]
    · exact ⟨∅, fun x l hc hm g g' hg hg' => absurd ⟨x, l, g, g', hc, hm, hg, hg'⟩ hex⟩
  choose Dc hDc using hD
  refine ⟨Dc, fun c x l hc hm g g' hg hg' => (hDc c x l hc hm g g' hg hg').1,
    fun K hpos hodd P hP L p hp R _ _ u ι _ _ c hcinj x l hc hm gg g' hg hg' => ?_⟩
  rcases isEmpty_or_nonempty ι with _ | hne
  · rw [Matrix.det_isEmpty]
    exact isUnit_one
  have htor : ∀ i, IsTorsionAt _ (G (c i)) := fun i => (isGradedSet_part hx₀).isTorsionAt (hm i)
  obtain rfl : gg = fun i => ⟨(G (c i)).1, (G (c i)).2⟩ := funext fun i => Subtype.ext (hg i)
  set g : ι → (hs.triple hd hA hA').Generator 0 1 := fun i => ⟨(G (c i)).1, (G (c i)).2⟩
  have ha := F.isCurveFamily_lower
  have hB := hh.isCurveFamily A
  have hab := hh.crosses_lower_family A
  have hself : ∀ a (φ : WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.family A n h)) ((G (c a)).1 : SymmetricProductSpace X d) (G (c a)).1)
      (H : X → ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ 0 →
      IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ H → (∀ w ∈ Z, 0 ≤ H w) →
      ∀ w ∉ circleSet F.lower ∪ circleSet (F.family A n h), H w = 0 :=
    fun a φ H hφ hH h0 => hZtper H (hw.isPeriodicDomain_of_selfClass hd (htor a) hφ hH)
      fun w hwt => h0 w (Or.inl hwt)
  rw [hs.det_eq_one_of_vanishing hd hA hA' hθmem g g' ?hconn (Z := Z) (W := W)
    (fun w hwZ => Or.inr (Or.inl hwZ)) ?hW hb
    (fun q => ⟨(hbox q).1, (hbox q).2.1, fun hq s r hs' hr => Or.inr ((hbox q).2.2 hq s r hs' hr)⟩)
    (fun q => by linarith [hη₁ q, abs_nonneg η]) hself ?hanti (D := fun a => Dc (c a))
    (fun a => (hDc (c a) (x a) (l a) (hc a) (hm a) (g a) (g' a) (hg a) (hg' a)).2.1)
    (fun a => (hDc (c a) (x a) (l a) (hc a) (hm a) (g a) (g' a) (hg a) (hg' a)).2.2)
    (fun a b => hpos (g a) (g' b))
    (fun a => hodd (c a) (x a) (l a) (hc a) (hm a) (g a) (g' a) (hg a) (hg' a)) hP
    (fun i => Or.inr (Or.inr (hp i))) u]
  · exact isUnit_one
  case hconn =>
    intro a b
    obtain ⟨na, hna⟩ := hm a
    obtain ⟨nb, hnb⟩ := hm b
    obtain ⟨φ₀, -⟩ := hna.symm.trans hnb
    exact ⟨φ₀⟩
  case hW =>
    intro w hwW
    obtain ⟨i⟩ : Nonempty ι := hne
    exact hWoff (c i) (x i) (l i) (hc i) w hwW
  case hanti =>
    intro a b φ H φ' H' hφ hH hH0 hφ' hH' hH0'
    have hsum := hself a _ _ ((isMaslovIndex_juxtapose ha hB hab (G (c a)).2 (G (c b)).2
      (G (c a)).2 hφ hφ' 0).2 (by simp)) (isDomain_juxtapose (G (c a)).2 (G (c b)).2 (G (c a)).2
      hH hH') fun w hwZ => add_nonneg (hH0 w hwZ) (hH0' w hwZ)
    obtain ⟨hσ, hq, hx⟩ := hrigid (c a) (c b) (x a) (x b) (l a) (l b) (hc a) (hc b) φ H hH
      fun w hwt => by
        have := hsum w (disjoint_left.1 hZto hwt)
        change H w + H' w = 0 at this
        linarith [hH0 w (Or.inl hwt), hH0' w (Or.inl hwt)]
    have hl := hinj (c a) (c b) (x a) (l a) (l b) (hc a) (hx ▸ hc b) (hm a) (hm b) hσ hq
    refine hcinj (Subtype.ext (Prod.ext hσ (funext fun q => ?_)))
    rcases eq_or_ne q (F.idx j) with rfl | hq'
    exacts [by rw [hc a, hc b, hx, hl], hq q hq']

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
