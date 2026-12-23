import Canon.Lemmas.FloerApplications.Signs.Slide.BandWindows
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCensus
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCommon
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.NarrowFrame
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.Separation
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.SmallTriangles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Slide.Proofs.PairClasses

/-!
# The geometry of a thin slide beside guards

Fix the windows at the crossings of the circles and take a frame so narrow that its bands miss
their far points and the guard.  Then for small parameters the triple of the thin slide has no
triple point, the loops at the rising zeros vanish at these points, generators with one label are
the translates and whole pairs, both have classes that vanish at the points (small triangles and
rectangles), and the points tell the generators apart (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 9.2).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Slide.exists_thinSlideGeometry`: the geometry.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

open FloerAnalysis.Isotopy (IsDiagramFamily)

open FloerAnalysis.FlavourLevels (IsClassClosed)

open FarFloer.Signs (SlideFrame IsThinParam IsThinTranslates thinFamily thinTop thinCorners
  moveTriple)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Slide

open _root_.FloerTheory _root_.FloerTheory.Slide

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K}

/-- The generators with one label split like all generators when the pairs are unbroken. -/
theorem exists_labelEquiv {X Y E : Type} [Finite E] (e : X ⊕ (E ⊕ E) ≃ Y) {G : Set X} {G' : Set Y}
    (hG : ∀ x, x ∈ G ↔ e (.inl x) ∈ G')
    (hE : ∀ m, e (.inr (.inl m)) ∈ G' ↔ e (.inr (.inr m)) ∈ G') :
    ∃ (E' : Type) (_ : Finite E') (ι : E' → E) (e' : ↥G ⊕ (E' ⊕ E') ≃ ↥G'), Injective ι ∧
      (∀ x, (e' (.inl x)).1 = e (.inl x.1)) ∧
      (∀ m, (e' (.inr (.inl m))).1 = e (.inr (.inl (ι m)))) ∧
      ∀ m, (e' (.inr (.inr m))).1 = e (.inr (.inr (ι m))) := by
  classical
  refine ⟨{m // e (.inr (.inl m)) ∈ G'}, inferInstance, Subtype.val,
    Equiv.ofBijective (Sum.elim (fun x => ⟨e (.inl x.1), (hG x.1).1 x.2⟩)
      (Sum.elim (fun m => ⟨e (.inr (.inl m.1)), m.2⟩)
        fun m => ⟨e (.inr (.inr m.1)), (hE m.1).1 m.2⟩)) ⟨?_, ?_⟩,
    Subtype.val_injective, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · rintro (x | m | m) (x' | m' | m') h <;>
      simp_all [Subtype.ext_iff, e.injective.eq_iff]
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    rcases z with x | m | m
    · exact ⟨.inl ⟨x, (hG x).2 hy⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨m, hy⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨m, (hE m).2 hy⟩), rfl⟩

/-- **The geometry of a thin slide beside guards**: for a narrow frame and small parameters, the
rising zeros with their loops, the antichains, the translates and pairs with one label, their
classes, and points that tell the generators apart. -/
theorem exists_thinSlideGeometry {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcor : Disjoint (thinCorners B) (circleSet a)) {Q : Set D.Surface} (hQ : Q.Finite)
    (hQK : Q ⊆ K) (hQa : Disjoint Q (circleSet a)) (hwK : range D.w ⊆ K) :
    ∃ B' : SlideFrame D.Surface D.d K, (B'.kept = B.kept ∧ B'.slid = B.slid ∧ B'.shape = B.shape ∧
      B'.chart = B.chart ∧ B'.coreCurve = B.coreCurve) ∧
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B' ν η ∧
        ∀ (hcore' : IsDiagramFamily D B'.coreCurve) (hc : IsDiagramFamily D (thinFamily B' ν η)),
          ∃ (hab' : Crosses a B'.coreCurve) (hbc : Crosses B'.coreCurve (thinFamily B' ν η))
            (hac : Crosses a (thinFamily B' ν η))
            (h3 : circleSet a ∩ circleSet B'.coreCurve ∩ circleSet (thinFamily B' ν η) = ∅)
            (θ : (moveTriple ha hcore' hc hab' hbc hac h3).Generator 1 2)
            (Qs : Set D.Surface),
            θ.1 = SymmetricProductSpace.mk (thinTop B' ν η) ∧ Qs.Finite ∧ Q ⊆ Qs ∧
            range D.w ⊆ Qs ∧
            (∀ p ∈ Qs, ∀ i k, p ∉ range ((moveTriple ha hcore' hc hab' hbc hac h3).curve i k)) ∧
            (∀ n : Fin D.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ B'.coreCurve))
                (torus (range ∘ thinFamily B' ν η)) θ.1 θ.1) (f : D.Surface → ℤ),
              IsDomain (range ∘ B'.coreCurve) (range ∘ thinFamily B' ν η) φ f ∧
              IsMaslovIndex (range ∘ B'.coreCurve) (range ∘ thinFamily B' ν η) φ 0 ∧
              (∀ p ∈ Qs, f p = 0) ∧
              ∀ k t, (∀ j, B'.coreCurve k (Circle.exp t) ∉ range (thinFamily B' ν η j)) →
                HasJump f (B'.coreCurve k) t (n k)) ∧
            ∀ (W : Set D.Surface)
              (G : Set ((moveTriple ha hcore' hc hab' hbc hac h3).Generator 0 1))
              (G' : Set ((moveTriple ha hcore' hc hab' hbc hac h3).Generator 0 2)),
              W ⊆ range D.w →
              HasLoopGuard ((moveTriple ha hcore' hc hab' hbc hac h3).pair 0 2 (by decide))
                W Q G' →
              IsClassClosed ((moveTriple ha hcore' hc hab' hbc hac h3).pair 0 2 (by decide)) G' →
              (∀ (x : (moveTriple ha hcore' hc hab' hbc hac h3).Generator 0 1)
                (y : (moveTriple ha hcore' hc hab' hbc hac h3).Generator 0 2),
                Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ B'.coreCurve))
                  (torus (range ∘ thinFamily B' ν η)) x.1 θ.1 y.1) → (x ∈ G ↔ y ∈ G')) →
              (∀ x, ∀ y ∈ G', TriangleLevels.HasTriangleAntichain ∅ x θ y) ∧
              ∃ (E : Type) (_ : Finite E) (e : ↥G ⊕ (E ⊕ E) ≃ ↥G'),
                (∀ x, TriangleLevels.HasSmallTriangles x.1 θ (e (.inl x)).1 ∧
                  ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ B'.coreCurve))
                      (torus (range ∘ thinFamily B' ν η)) x.1.1 θ.1 (e (.inl x)).1.1)
                    (g : D.Surface → ℤ),
                    IsTriangleIndex (range ∘ a) (range ∘ B'.coreCurve)
                      (range ∘ thinFamily B' ν η) ψ 0 ∧
                    HS.IsTriangleMultiplicities a B'.coreCurve (thinFamily B' ν η) ψ g ∧
                    ∀ p ∈ Qs, g p = 0) ∧
                (∀ m, ∃ (β : WhitneyClass (torus (range ∘ a))
                    (torus (range ∘ thinFamily B' ν η)) (e (.inr (.inl m))).1.1
                    (e (.inr (.inr m))).1.1) (g : D.Surface → ℤ),
                  IsDomain (range ∘ a) (range ∘ thinFamily B' ν η) β g ∧
                  IsMaslovIndex (range ∘ a) (range ∘ thinFamily B' ν η) β 1 ∧
                  (∀ p ∈ Qs, g p = 0) ∧
                  Cells.HasNoFlatDomainsBelow
                    ((moveTriple ha hcore' hc hab' hbc hac h3).pair 0 2 (by decide)) g ∧
                  IsPolygonDomain (range ∘ a) (range ∘ thinFamily B' ν η) 2
                    (e (.inr (.inl m))).1.1 (e (.inr (.inr m))).1.1 g) ∧
                ∀ (y y' : ↥G ⊕ E) (φ : WhitneyClass (torus (range ∘ a))
                    (torus (range ∘ thinFamily B' ν η)) (e (Sum.map id Sum.inr y)).1.1
                    (e (Sum.map id Sum.inr y')).1.1) (g : D.Surface → ℤ),
                  IsDomain (range ∘ a) (range ∘ thinFamily B' ν η) φ g →
                  (∀ p ∈ Qs, g p = 0) → y = y' := by
  classical
  have ha' : IsCurveFamily a :=
    Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint
  have hb' : IsCurveFamily B.coreCurve :=
    Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint
  set σ := segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft with hσ
  have hKc : ∀ y ∈ K, ∀ l, y ∉ range (B.coreCurve l) := fun y hy l hl => by
    obtain ⟨t, rfl⟩ := (B.range_coreCurve l).subset hl
    exact B.isBandFamily_shell.notMem l _ (by simp) hy
  have hKarc : ∀ y ∈ K, y ∉ B.chart '' σ := fun y hy ⟨z, hz, e⟩ =>
    disjoint_left.1 B.disjoint_avoid
      (mem_image_of_mem _ (FarFloer.Signs.segment_subset_window B hz)) (e ▸ hy)
  -- windows, fixed before the frame
  obtain ⟨Qw, Kw, circ, lo, hi, ch, q, U, side, -, hfar, hUo, hσU, haU, hKU, -⟩ :=
    FarFloer.Signs.exists_bandWindows (B := B) ha' hb' hab haA finite_empty (empty_subset _)
  set X := circleSet a ∩ circleSet B.coreCurve with hX
  have hXfin : X.Finite := FloerAnalysis.finite_curves_inter ha' hb' hab
  set Qs := Q ∪ range D.w ∪ ⋃ p ∈ X, range (q p) with hQs
  have hQsfin : Qs.Finite :=
    (hQ.union (finite_range _)).union (hXfin.biUnion fun p _ => finite_range _)
  have hmid : ∀ {y}, y ∈ ⋃ p ∈ X, range (q p) → y ∈ Qw := fun {y} hy => by
    obtain ⟨p, hp, j, rfl⟩ := mem_iUnion₂.1 hy
    exact (hfar.quarter p hp j).2
  have hQsc : ∀ y ∈ Qs, ∀ l, y ∉ range (B.coreCurve l) := by
    rintro y ((hy | hy) | hy) l
    · exact hKc y (hQK hy) l
    · exact hKc y (hwK hy) l
    · exact fun h => (hfar.off (hmid hy)).2 (Or.inr (mem_iUnion.2 ⟨l, h⟩))
  have hQsarc : Disjoint Qs (B.chart '' σ) := disjoint_left.2 <| by
    rintro y ((hy | hy) | hy)
    · exact hKarc y (hQK hy)
    · exact hKarc y (hwK hy)
    · exact fun h => disjoint_left.1 hKU (image_mono hσU h) (hfar.subset (hmid hy))
  have hQsa : Disjoint Qs (circleSet a) := disjoint_left.2 <| by
    rintro y ((hy | hy) | hy) h
    · exact disjoint_left.1 hQa hy h
    · obtain ⟨m, rfl⟩ := hy
      exact ha.w_notMem m h
    · exact (hfar.off (hmid hy)).2 (Or.inl h)
  obtain ⟨B', e₁, e₂, e₃, e₄, -, e₅, e₆, hmiss⟩ := exists_narrowFrame B hQsfin.isClosed
    fun l => disjoint_left.2 fun y hy hy' => hQsc y hy' l hy
  refine ⟨B', ⟨e₁, e₂, e₃, e₄, e₅⟩, ?_⟩
  rw [← e₅] at hfar hab hb' hcore hQsc hX
  rw [← e₆] at hcor
  simp only [hσ, ← e₃, ← e₄] at haA hQsarc hσU haU hKU
  obtain ⟨N, hN, hsmall⟩ := exists_smallTriangles (B := B') ha hcore hab haA hcor hQsfin hQsc
    hQsarc hQsa hmiss hwK
  obtain ⟨lev, N', hN', hlev, ν₃, hν₃, hpairs⟩ := exists_pairClasses B' ha hcore hab haA hwK
    hQsfin hQsc hQsarc
  obtain ⟨ν₁, hν₁, htrans⟩ := FarFloer.Signs.exists_thinTranslates (B := B') ha'
    ha.isSmoothEmbedding hab hUo hσU haU hfar hKU (W := fun p => N p ∩ N' p)
    fun p hp => inter_mem (hN p hp) (hN' p hp)
  obtain ⟨ν₂, hν₂, hzone⟩ := exists_offZone (B := B') hQsfin hQsc hQsarc
  obtain ⟨_, -, hzeros⟩ := exists_translateRegions ha' ha.isSmoothEmbedding hb' hab haA hcor
  filter_upwards [hsmall, hzeros, eventually_hasTriangleAntichain haA ha hQsfin hQsc hQsarc hQsa
    hwK, Ioo_mem_nhdsGT hν₁, Ioo_mem_nhdsGT hν₂, Ioo_mem_nhdsGT hν₃, self_mem_nhdsWithin]
    with ν hs ht hanti hν₁' hν₂' hν₃' hν0
  filter_upwards [hs, ht, hanti, htrans ν hν₁', hzone ν hν₂', hpairs ν hν₃',
    FarFloer.Signs.eventually_disjoint_thinFamily (B := B')
      (FloerAnalysis.finite_curves_inter ha' hb' hab) inter_subset_right
      (hcor.mono_right inter_subset_left) (mem_Ioi.1 hν0)]
    with η ⟨P, hsm⟩ ⟨_, htop, _⟩ ⟨_, han⟩ ⟨_, T, T', H⟩ hz hpc hd
  refine ⟨P, fun hcore' hc => ?_⟩
  obtain ⟨hO, hpants, hband⟩ := hz P
  have hbc := FarFloer.Signs.crosses_core_thinFamily P
  have h3 := disjoint_iff_inter_eq_empty.1 (hd P)
  set θ : (moveTriple ha hcore' hc hab hbc H.crosses h3).Generator 1 2 :=
    ⟨SymmetricProductSpace.mk (thinTop B' ν η), ⟨thinTop B' ν η, fun l => (htop l).1, rfl⟩,
      ⟨thinTop B' ν η, fun l => (htop l).2, rfl⟩⟩
  refine ⟨hab, hbc, H.crosses, h3, θ, Qs, rfl, hQsfin, fun p hp => Or.inl (Or.inl hp),
    fun p hp => Or.inl (Or.inr hp), fun p hp i k hk => ?_,
    fun n => (exists_loop_thin P hcore' hc (θ := θ.1) θ.2.1 θ.2.2 hO hpants hband n).1,
    fun W G G' hW hguard hclosed hlabel => ?_⟩
  · fin_cases i
    · exact disjoint_left.1 hQsa hp (mem_iUnion.2 ⟨k, hk⟩)
    · exact hQsc p hp k hk
    · exact hO hp (Or.inr (mem_iUnion.2 ⟨k, hk⟩))
  have hguard' := HasLoopGuard.mono
    (D := (moveTriple ha hcore' hc hab hbc H.crosses h3).pair 0 2 (by decide)) (Q' := Qs)
    Subset.rfl (fun p hp => Or.inl (Or.inl hp)) hguard
  refine ⟨fun x y hy => han hcore' hc hab hbc H.crosses h3 W G' hW hguard' ∅ isClosed_empty
    (fun _ h => h) (empty_disjoint _) x θ y hy, ?_⟩
  obtain ⟨E, hE, pos, j₀, j₁, e, par, par', -, hpos, hposx, hpair, hel, her₀, her₁, hpar, hpar',
    hwin, hinj, -, -⟩ := FarFloer.Signs.exists_thinPairs P ha' hb' hab hfar H
    (fun u v => lev u < lev v) fun u hu v hv hne => ⟨fun h h' => lt_asymm h h',
      fun h => lt_of_le_of_ne (not_lt.1 h) fun h' => hne (hlev hu hv h')⟩
  have hT := fun x => hsm hc hbc H.crosses h3 Kw circ lo hi _ T T' H
    (fun _ _ => inter_subset_left) (pos (.inl x)) (fun c => (hpos (.inl x) c).1) x (hposx x).symm θ
    rfl (e (.inl x)) (hel x)
  have H' : IsThinTranslates B' ν η a Kw circ lo hi N' T T' := H.mono fun _ => inter_subset_right
  have hβ : ∀ m, ∃ (β : WhitneyClass (torus (range ∘ a)) (torus (range ∘ thinFamily B' ν η))
      (e (.inr (.inl m))).1 (e (.inr (.inr m))).1) (g : D.Surface → ℤ),
      IsDomain (range ∘ a) (range ∘ thinFamily B' ν η) β g ∧
      IsMaslovIndex (range ∘ a) (range ∘ thinFamily B' ν η) β 1 ∧ (∀ p ∈ K ∪ Qs, g p = 0) ∧
      Cells.HasNoFlatDomainsBelow
        ((moveTriple ha hcore' hc hab hbc H.crosses h3).pair 0 2 (by decide)) g ∧
      IsPolygonDomain (range ∘ a) (range ∘ thinFamily B' ν η) 2 (e (.inr (.inl m))).1
        (e (.inr (.inr m))).1 g := fun m =>
    hpc Kw circ lo hi T T' H' hc H.crosses (pos (.inr m)) (j₀ m) (j₁ m) (hpair m).1
      ⟨mem_iUnion.2 ⟨_, (hpos (.inr m) _).1⟩, (hpair m).2.1⟩
      ⟨mem_iUnion.2 ⟨_, (hpos (.inr m) _).1⟩, (hpair m).2.2.1⟩ (hpair m).2.2.2
      (e (.inr (.inl m))) (e (.inr (.inr m))) (her₀ m) (her₁ m)
  obtain ⟨E', hE', ι, e', hι, he₁, he₂, he₃⟩ := exists_labelEquiv e (G := G) (G' := G')
    (fun x => hlabel x (e (.inl x)) ((hT x).2.elim fun ψ _ => ⟨ψ⟩))
    fun m => hclosed (e (.inr (.inl m))) (e (.inr (.inr m))) ((hβ m).elim fun β _ => ⟨β⟩)
  have hval : ∀ y : ↥G ⊕ E', (e' (Sum.map id Sum.inr y)).1 =
      e (Sum.map id Sum.inr (Sum.map Subtype.val ι y)) := by
    rintro (x | m)
    exacts [he₁ x, he₃ m]
  have hs : ∀ y : ↥G ⊕ E', SymmetricProductSpace.mk
      (fun k => a k (Circle.exp (par' (Sum.map Subtype.val ι y) k))) =
        (e' (Sum.map id Sum.inr y)).1.1 := fun y =>
    (hpar' _).trans (congrArg Subtype.val (hval y).symm)
  refine ⟨E', hE', e', fun x => ⟨?_, ?_⟩, fun m => ?_, fun y y' φ g hg hzero => ?_⟩
  · have h : e (.inl x.1) ∈ G' := by rw [← he₁ x]; exact (e' (.inl x)).2
    have h' := (hT x.1).1 W G' hW hguard' h
    rwa [← he₁ x] at h'
  · have h := (hT x.1).2
    rw [← he₁ x] at h
    obtain ⟨ψ, g, h1, h2, h3'⟩ := h
    exact ⟨ψ, g, h1, h2, fun p hp => h3' p (Or.inr hp)⟩
  · have h := hβ (ι m)
    rw [← he₂ m, ← he₃ m] at h
    obtain ⟨β, g, h1, h2, h3', h4⟩ := h
    exact ⟨β, g, h1, h2, fun p hp => h3' p (Or.inr hp), h4⟩
  refine (Subtype.val_injective.sumMap hι) (hinj _ _ fun p hp => ?_)
  refine ((hwin _ p hp).symm.trans ?_).trans (hwin _ p hp)
  exact windowCount_eq_of_domain_eq_zero hfar ha'
    (Diag.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjoint) H.disjoint hg
    (fun p' hp' j => hzero _ (Or.inr (mem_iUnion₂.2 ⟨p', hX.symm ▸ hp', j, rfl⟩))) (hs y)
    (hs y') hp

end FurtherProofs.DInvariant.FloerTheory.Slide

end
