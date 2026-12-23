/-
Lemmas only: the small triangles at the translates of a thin slide.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.Antichain
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.Regions
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.RegionUnits

/-!
# The small triangles of a thin slide

Let the bands of the frame miss finitely many guard points, as in a narrow frame.  For small
parameters a generator, the rising zeros and its translate are the corners of small regions in the
bands, so they bound a class of index zero that vanishes at these points and at the basepoints,
and outside the regions the guard keeps comparable triangle domains equal: near the complex
structure one triangle of multiplicity zero is left (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 9.2).

## Main results

* `FloerTheory.Slide.exists_smallTriangles`: the small triangles.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsDiagramFamily)
open FarFloer.Signs (SlideFrame IsThinParam IsThinTranslates thinFamily thinTop thinBottom
  thinCorners moveTriple)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K}

/-- **The small triangles.**  For small parameters a generator, the rising zeros and its translate
bound a class of index zero with multiplicity zero at the guard and the basepoints, and have small
triangles when the translate is guarded. -/
theorem exists_smallTriangles {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcor : Disjoint (thinCorners B) (circleSet a)) {Q : Set D.Surface} (hQ : Q.Finite)
    (hQc : ∀ y ∈ Q, ∀ l, y ∉ range (B.coreCurve l))
    (hQarc : Disjoint Q (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft))
    (hQa : Disjoint Q (circleSet a)) (hQs : ∀ l (q : ℝ × ℝ), |q.2| < 1 → B.shell l q ∉ Q)
    (hwK : range D.w ⊆ K) :
    ∃ U : D.Surface → Set D.Surface, (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, U p ∈ 𝓝 p) ∧
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
        ∀ (hc : IsDiagramFamily D (thinFamily B ν η)) (hbc : Crosses B.coreCurve (thinFamily B ν η))
          (hac : Crosses a (thinFamily B ν η))
          (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅)
          (Kw : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
          (V : D.Surface → Set D.Surface) (T T' : D.Surface → D.Surface),
          IsThinTranslates B ν η a Kw circ lo hi V T T' →
          (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, V p ⊆ U p) →
          ∀ (pos : Fin D.d → D.Surface), (∀ c, pos c ∈ range (a c)) →
          ∀ (x : (moveTriple ha hcore hc hab hbc hac h3).Generator 0 1),
            x.1 = SymmetricProductSpace.mk pos →
          ∀ (θ : (moveTriple ha hcore hc hab hbc hac h3).Generator 1 2),
            θ.1 = SymmetricProductSpace.mk (thinTop B ν η) →
          ∀ y : (moveTriple ha hcore hc hab hbc hac h3).Generator 0 2,
            y.1 = SymmetricProductSpace.mk (T ∘ pos) →
            (∀ (W : Set D.Surface) (Gac : Set ((moveTriple ha hcore hc hab hbc hac h3).pair 0 2
              (by decide)).Generator), W ⊆ range D.w →
              HasLoopGuard ((moveTriple ha hcore hc hab hbc hac h3).pair 0 2 (by decide)) W Q Gac →
              y ∈ Gac → TriangleLevels.HasSmallTriangles x θ y) ∧
              ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
                  (torus (range ∘ thinFamily B ν η)) x.1 θ.1 y.1) (g : D.Surface → ℤ),
                IsTriangleIndex (range ∘ a) (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) ψ 0 ∧
                HS.IsTriangleMultiplicities a B.coreCurve (thinFamily B ν η) ψ g ∧
                ∀ p ∈ range D.w ∪ Q, g p = 0 := by
  have ha' : IsCurveFamily a :=
    Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint
  have hb' : IsCurveFamily B.coreCurve :=
    Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint
  obtain ⟨U, hU, hev⟩ := exists_translateRegions ha' ha.isSmoothEmbedding hb' hab haA hcor
  refine ⟨U, hU, ?_⟩
  obtain ⟨ν₀, hν₀, hzone⟩ := exists_offZone hQ hQc hQarc
  filter_upwards [hev, eventually_hasTriangleAntichain haA ha hQ hQc hQarc hQa hwK,
    Ioo_mem_nhdsGT hν₀] with ν h1 h2 hν
  filter_upwards [h1, h2, hzone ν hν] with η ⟨P, _, hreg⟩ ⟨_, hanti⟩ hz
  refine ⟨P, fun hc hbc hac h3 Kw circ lo hi V T T' H hV pos hpos x hx θ hθ y hyT => ?_⟩
  obtain ⟨p₀, hp₀, he⟩ := (hx ▸ x.2.2 :
    SymmetricProductSpace.mk pos ∈ torus (range ∘ B.coreCurve))
  obtain ⟨σ, rfl⟩ := (mk_fibres _ _).1 he
  obtain ⟨Kr, E, Φ, Ψ, χ, hR, hdisj, h2nd, h3rd, hvert, hclosed, hbot, havoid⟩ :=
    hreg Kw circ lo hi V T T' H hV _ σ fun c => ⟨hpos c, hp₀ (σ c)⟩
  have hQw : ∀ l (q : ℝ × ℝ), |q.2| < 1 → B.shell l q ∉ range D.w ∪ Q := fun l q hq h =>
    h.elim (fun h => B.isBandFamily_shell.notMem l q hq (hwK h)) (hQs l q hq)
  have hmiss := havoid _ hQw
  have hx' : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I) :=
    hx.trans (congrArg _ (funext fun k => (hvert k).1.symm))
  have hθ' : θ.1 = SymmetricProductSpace.mk fun k => Ψ k (-1) :=
    hθ.trans ((FloerAnalysis.Transport.mk_comp_perm (thinTop B ν η) σ).symm.trans
      (congrArg _ (funext fun k => (hvert k).2.2.symm)))
  have hy' : y.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I :=
    hyT.trans (congrArg _ (funext fun k => (hvert k).2.1.symm))
  refine ⟨fun W Gac hW hguard hy => ⟨σ, Kr, E, Φ, Ψ, χ, hR, hdisj, h2nd, h3rd, hx', hθ', hy',
    fun m k h => disjoint_left.1 hmiss (mem_iUnion.2 ⟨k, h⟩) (Or.inl (mem_range_self m)),
    hanti hcore hc hab hbc hac h3 W Gac hW hguard _ hclosed hbot
      (hmiss.mono_right subset_union_right) x θ y hy⟩, ?_⟩
  -- the class of the regions
  set O : Set D.Surface :=
    (⋃ i, familySet (moveTriple ha hcore hc hab hbc hac h3).curve i)ᶜ \ ⋃ k, Kr k with hO
  have hOd : (⋃ k, Kr k)ᶜ ⊆ closure O := by
    rw [hO, sdiff_eq, inter_comm]
    exact (moveTriple ha hcore hc hab hbc hac h3).dense_compl_curves.open_subset_closure_inter
      hclosed.isOpen_compl
  have hcirc : ∀ {q}, q ∈ O → ∀ i k,
      q ∉ range ((moveTriple ha hcore hc hab hbc hac h3).curve i k) :=
    fun hq i k hk => hq.1 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, hk⟩⟩)
  obtain ⟨u, hu, -, hindex, hzero, -⟩ := HS.exists_translateTriangle ha' hb'
    ((moveTriple ha hcore hc hab hbc hac h3).isCurveFamily_curve 2) σ hR hdisj
    (fun k q hq h => h.imp (fun h => h2nd k ⟨h, hq⟩) fun h => h3rd k ⟨h, hq⟩) hx' hθ' hy' hOd
    (fun q hq h => by
      rcases h with (h | h) | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exacts [hcirc hq 0 k hk, hcirc hq 1 k hk, hcirc hq 2 k hk])
    fun q hq k hk => hq.2 (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities (Quot.mk _ ⟨u, hu⟩ :
    TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
      (torus (range ∘ thinFamily B ν η)) x.1 θ.1 y.1)
  refine ⟨_, g, hindex, hg, fun p hp => ?_⟩
  by_cases hpT : p ∈ ⋃ i, familySet (moveTriple ha hcore hc hab hbc hac h3).curve i
  · exfalso
    obtain ⟨i, hi⟩ := mem_iUnion.1 hpT
    obtain ⟨k, hk⟩ := mem_iUnion.1 hi
    rcases hp with ⟨m, rfl⟩ | hp
    · exact (moveTriple ha hcore hc hab hbc hac h3).w_notMem m i hi
    · fin_cases i
      · exact disjoint_left.1 hQa hp (mem_iUnion.2 ⟨k, hk⟩)
      · exact hQc p hp k hk
      · exact (hz P).1 hp (Or.inr (mem_iUnion.2 ⟨k, hk⟩))
  · have hpO : p ∈ O := ⟨hpT, fun h => disjoint_left.1 hmiss h hp⟩
    exact (existsUnique_isTriangleMultiplicity (hcirc hpO 0) (hcirc hpO 1) (hcirc hpO 2)
      _).unique (hg p (hcirc hpO 0) (hcirc hpO 1) (hcirc hpO 2)) (hzero p hpO)

end FloerTheory.Slide

end
