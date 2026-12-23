/-
Triangles of a glued diagram that end over a chord-free generator of the left piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Shielded
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.TriangleCollapse
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk

/-!
# Shielded generators and triangles

Take a third family that misses a compact set of the left piece and the neck which is off one of
the two families of a glued diagram, as small translates of that family do on the left.  It has
windows at the crossings of the left piece.  A non-negative triangle domain free of the basepoint
whose last vertex has in these windows the points of a shielded generator starts over a shielded
generator and vanishes at given neck points.

## Main results

* `FloerTheory.BorderedUniqueness.IsShielded.exists_triangle_threshold`: translates of upper circles.
* `FloerTheory.BorderedUniqueness.IsShielded.exists_lower_triangle_threshold`: of lower circles.
-/

open scoped Manifold Topology
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis BorderedFloer
open BorderedFloer.Gluing Manifold3 FloerTheory.BorderedPairing
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

open Classical in
/-- The points of a generator as an unordered tuple. -/
theorem exists_tuple {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
    (x : H.Generator) : ∃ T : SymmetricProductSpace H.Surface H.genus,
      ∀ p, ((points T).count p : ℤ) = if p ∈ x.1 then 1 else 0 := by
  choose g hg hu using fun j => x.2.2.1 j
  refine ⟨SymmetricProductSpace.mk g, fun p => ?_⟩
  rw [DomainBoundary.count_points_mk]
  have hinj : Function.Injective g := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.1 hne) (hg i).2 (hij ▸ (hg j).2)
  split_ifs with h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 h).2
    rw [Finset.card_eq_one.2 ⟨j, Finset.ext fun i => ?_⟩, Nat.cast_one]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hi => hinj (hi.trans (hu j p ⟨h, hj⟩)), ?_⟩
    rintro rfl
    exact (hu _ p ⟨h, hj⟩).symm
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => h (by
      rw [← hi]; exact (hg i).1)), Nat.cast_zero]

open Classical in
/-- Corners read in charts with the β-circles as real axes are corners of the reverse order. -/
theorem hasCornerJumps_of_swap {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} {n : H.Surface → ℤ} {x y : H.Generator}
    (h : ∀ p ∈ H.alphaSet ∩ H.betaSet, ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ,
      IsStraightening 1 p Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ H.betaSet ↔ (Ψ z).im = 0) ∧ (z ∈ H.alphaSet ↔ (Ψ z).re = 0)) ∧
      CornerChart.alternatingSum n (CornerChart.onUniv Ψ) =
        (if p ∈ y.1 then 1 else 0) - if p ∈ x.1 then 1 else 0) :
    IndexAdditivity.HasCornerJumps n x y := by
  obtain ⟨Tx, hx⟩ := exists_tuple x
  obtain ⟨Ty, hy⟩ := exists_tuple y
  have hc : DomainBoundary.HasCorners H.betaSet H.alphaSet n Ty Tx := fun p hp => by
    obtain ⟨Ψ, hΨ, hax, hsum⟩ := h p ⟨hp.2, hp.1⟩
    exact ⟨Ψ, hΨ, hax, by rw [hsum, hx, hy]⟩
  intro p hp
  obtain ⟨Ψ, hΨ, hax, hsum⟩ := hc.swap p hp
  refine ⟨Ψ, hΨ, hax, ?_⟩
  rw [hsum, hx, hy, Set.indicator_apply, Set.indicator_apply, Pi.one_apply]

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

open Classical in
/-- **A triangle of a glued diagram seen on the left.**  The two families `a`, `b` are the curves
of the glued diagram, with the traces `A`, `B` on the left. -/
theorem exists_threshold {d : ℕ} {a b : Fin d → Circle → GluedSurface L H} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (hcurves : circleSet a ∪ circleSet b =
      circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))
    {A B : Set L.Surface}
    (hA : ∀ p ∉ L.endChart.symm '' ball 0 (1 / 2), (left L H p ∈ circleSet a ↔ p ∈ A))
    (hB : ∀ p ∉ L.endChart.symm '' ball 0 (1 / 2), (left L H p ∈ circleSet b ↔ p ∈ B))
    (hAB : A ∪ B = L.alphaSet ∪ L.betaSet) (hAB' : A ∩ B = L.alphaSet ∩ L.betaSet)
    {M : Set (ℝ × ℝ)} (hM : M.Finite) (hMem : ∀ m ∈ M, m.1 ∈ Ioo (1 / 16 : ℝ) 1 ∧
      ∃ j, InSector (neckAngle L H · m.1) j m.2) :
    ∃ (K : Set (GluedSurface L H)) (V : L.Surface → Set (GluedSurface L H)), IsCompact K ∧
      K ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        {q | ∃ r ∈ Ioo (1 / 16 : ℝ) 1, ∃ θ, q = neckAt L H r θ} ∧
      Disjoint K (circleSet b) ∧
      (∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (V p) ∧ left L H p ∈ V p ∧
        V p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
        ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (V p) → p' = p) ∧
      ∀ C, IsClosed C → Disjoint C K → ∀ f : GluedSurface L H → ℤ,
        (∀ u ∈ (circleSet a ∪ circleSet b ∪ C)ᶜ,
          ∀ u' ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ C)ᶜ u, f u' = f u) →
        ∀ x v : SymmetricProductSpace (GluedSurface L H) d,
          HS.HasEdgeJumps f a (circleSet b ∪ C) x v →
          (∀ q ∈ points x, q ∈ circleSet b) → (∀ q ∈ points v, q ∈ C) →
          ∃ n : L.Surface → ℤ,
            (∀ p ∉ L.alphaSet ∪ L.betaSet,
              ∀ p' ∈ connectedComponentIn (L.alphaSet ∪ L.betaSet)ᶜ p, n p' = n p) ∧
            (∀ p ∉ L.alphaSet ∪ L.betaSet,
              ∃ q ∈ (circleSet a ∪ circleSet b ∪ C)ᶜ, n p = f q) ∧
            f (gluedBasepoint L H) = n (L.sectorPoint 0) ∧
            (∀ m ∈ M, ∃ j, f (neckAt L H m.1 m.2) = n (L.sectorPoint j)) ∧
            ∀ p ∈ L.alphaSet ∩ L.betaSet, ∃ Ψ : OpenPartialHomeomorph L.Surface ℂ,
              IsStraightening 1 p Ψ ∧
              (∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0)) ∧
              CornerChart.alternatingSum n (CornerChart.onUniv Ψ) =
                (if left L H p ∈ points x then 1 else 0) -
                  if ∃ q ∈ points v, q ∈ V p then 1 else 0 := by
  -- the marks with their sectors and paths to the half radius
  choose! sec hsec using fun m hm => (hMem m hm).2
  set M' : Set ((ℝ × ℝ) × Fin (4 * 1 + 1)) := insert ((1 / 4, 0), 0) ((fun m => (m, sec m)) '' M)
    with hM'
  have hM'mem : ∀ m ∈ M', m.1.1 ∈ Ioo (1 / 16 : ℝ) 1 ∧
      InSector (neckAngle L H · m.1.1) m.2 m.1.2 := by
    rintro m (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [Real.pi_pos], le_rfl⟩, fun q =>
        ⟨fun h => absurd h (by simp), fun _ => (neckAngle_mem L H q _).2⟩⟩
    · exact ⟨(hMem m hm).1, hsec m hm⟩
  choose! φ hφc hφr hφ using fun m (hm : m ∈ M') => exists_sector_path L H (hM'mem m hm).2
  set P : (ℝ × ℝ) × Fin (4 * 1 + 1) → Set (GluedSurface L H) := fun m =>
    (fun s => neckAt L H s (φ m s)) '' uIcc m.1.1 (1 / 2) with hP
  have hsub : ∀ m ∈ M', ∀ s ∈ uIcc m.1.1 (1 / 2), s ∈ Ioo (1 / 16 : ℝ) 1 := fun m hm s hs =>
    ⟨(lt_min (hM'mem m hm).1.1 (by norm_num)).trans_le hs.1,
      hs.2.trans_lt (max_lt (hM'mem m hm).1.2 (by norm_num))⟩
  have hPoff : ∀ m ∈ M', P m ⊆ (circleSet a ∪ circleSet b)ᶜ := by
    rintro m hm _ ⟨s, hs, rfl⟩ h
    exact neckAt_notMem L H (hsub m hm s hs) (hφ m hm s) (hcurves.le h)
  set half : (ℝ × ℝ) × Fin (4 * 1 + 1) → L.Surface := fun m =>
    L.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((φ m (1 / 2) : ℂ) * Complex.I)) with hhalf
  have hhoff : ∀ m ∈ M', half m ∉ L.alphaSet ∪ L.betaSet := fun m hm => by
    rw [← hAB, mem_union, ← hA _ (halfPoint_notMem L _), ← hB _ (halfPoint_notMem L _)]
    exact hPoff m hm ⟨1 / 2, right_mem_uIcc, rfl⟩
  have hM'fin : M'.Finite := (hM.image _).insert _
  obtain ⟨K, V, hKc, hKsub, hKb, hV, hcol⟩ := exists_collapse (isPieceOf_left L H) ha
    hb hab hA hB hAB hAB' (hM'fin.image half) (forall_mem_image.2 hhoff)
  refine ⟨K ∪ ⋃ m ∈ M', P m, V, hKc.union (hM'fin.isCompact_biUnion fun m hm =>
    isCompact_uIcc.image_of_continuousOn
      ((continuousOn_neckAt L H (hφc m hm)).mono (hsub m hm))),
    union_subset_union hKsub (iUnion₂_subset ?_), ?_, hV, ?_⟩
  · rintro m hm _ ⟨s, hs, rfl⟩
    exact ⟨s, hsub m hm s hs, _, rfl⟩
  · exact disjoint_union_left.2 ⟨hKb, disjoint_iUnion₂_left.2 fun m hm =>
      disjoint_left.2 fun q hq h => hPoff m hm hq (.inr h)⟩
  intro C hC hCK f hconst x v hj hxb hvC
  obtain ⟨n, hn, hnval, hnE, hnP⟩ := hcol _ hC (hCK.mono_right subset_union_left) f hconst x v
    hj hxb hvC
  have hneck : ∀ m ∈ M', f (neckAt L H m.1.1 m.1.2) = n (L.sectorPoint m.2) := by
    intro m hm
    have hPsub : P m ⊆ (circleSet a ∪ circleSet b ∪ C)ᶜ := fun q hq =>
      not_or.2 ⟨hPoff m hm hq,
        disjoint_right.1 hCK (.inr (mem_iUnion₂.2 ⟨m, hm, hq⟩))⟩
    have hmid : neckAt L H (1 / 2) (φ m (1 / 2)) ∈ P m := ⟨1 / 2, right_mem_uIcc, rfl⟩
    rw [hconst _ (hPsub hmid) _ ((isPreconnected_uIcc.image _
      ((continuousOn_neckAt L H (hφc m hm)).mono (hsub m hm))).subset_connectedComponentIn hmid
        hPsub ⟨m.1.1, left_mem_uIcc, congrArg _ (hφr m hm)⟩),
      ← (apply_inSector L hn (r := 1 / 2) ⟨by norm_num, by norm_num⟩
        ((inSector_neck_left L H (by norm_num)).1 (hφ m hm (1 / 2)))).2,
      hnE _ (mem_image_of_mem half hm), radialPush_of_notMem L (halfPoint_notMem L _)]
    rfl
  exact ⟨n, hn, hnval, hneck ((1 / 4, 0), 0) (mem_insert _ _),
    fun m hm => ⟨_, hneck (m, sec m) (mem_insert_of_mem _ ⟨m, hm, rfl⟩)⟩, hnP⟩

variable {A : Type*} {eL : A → L.Generator}

/-- **Triangles of an upper move over a shielded generator.**  For finitely many points `M` of the
sectors of the neck there are a compact set and windows at the left crossings such that, for a
third family missing the set, a non-negative triangle domain free of the basepoint, its last
vertex meeting just the windows of a shielded generator, starts over a shielded generator and
vanishes on `M`. -/
theorem IsShielded.exists_triangle_threshold (hL : IsShielded L eL) {M : Set (ℝ × ℝ)}
    (hM : M.Finite) (hMem : ∀ m ∈ M, m.1 ∈ Ioo (1 / 16 : ℝ) 1 ∧
      ∃ j, InSector (neckAngle L H · m.1) j m.2) :
    ∃ (K : Set (GluedSurface L H)) (V : L.Surface → Set (GluedSurface L H)), IsCompact K ∧
      K ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        {q | ∃ r ∈ Ioo (1 / 16 : ℝ) 1, ∃ θ, q = neckAt L H r θ} ∧
      Disjoint K (circleSet (gluedBased L H).upper) ∧
      (∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (V p) ∧ left L H p ∈ V p ∧
        V p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
        ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (V p) → p' = p) ∧
      ∀ c : Fin (gluedBased L H).d → Circle → GluedSurface L H, IsClosed (circleSet c) →
        Disjoint (circleSet c) K → ∀ (z : (gluedBased L H).Generator) (x : L.Generator)
        (x' : H.Generator), IsGluedPair L H z x x' → ∀ v (f : GluedSurface L H → ℤ),
        (∀ u ∈ (univ \ (circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper)) \
            circleSet c, ∀ u' ∈ connectedComponentIn ((univ \ (circleSet (gluedBased L H).lower ∪
              circleSet (gluedBased L H).upper)) \ circleSet c) u, f u' = f u) →
        HS.HasEdgeJumps (S := (gluedBased L H).Surface) f (gluedBased L H).lower
          (circleSet (gluedBased L H).upper ∪ circleSet c) z.1 v →
        (∀ q ∉ circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper ∪ circleSet c,
          0 ≤ f q) →
        f (gluedBasepoint L H) = 0 → (∀ q ∈ points v, q ∈ circleSet c) → ∀ a' : A,
        (∀ p ∈ L.alphaSet ∩ L.betaSet, (∃ q ∈ points v, q ∈ V p) ↔ p ∈ (eL a').1) →
          x ∈ range eL ∧ ∀ m ∈ M, f (neckAt L H m.1 m.2) = 0 := by
  classical
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  let D := gluedDiagram L H hd
  have hl : circleSet D.lower = circleSet (lowerCircle L H) := circleSet_lower_eq L H hd
  have hu : circleSet D.upper = circleSet (upperCircle L H) := circleSet_upper_eq L H hd
  have he : IsPieceOf L (left L H) (circleSet D.lower) (circleSet D.upper) :=
    hl ▸ hu ▸ isPieceOf_left L H
  obtain ⟨K, V, hKc, hKsub, hKb, hV, hthr⟩ := exists_threshold (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (congrArg₂ (· ∪ ·) hl hu)
    he.mem_lower he.mem_upper rfl rfl hM hMem
  refine ⟨K, V, hKc, hKsub, hKb, hV,
    fun c hc hcK z x x' hz v f hconst hjump hpos hbp hvc a' hwin => ?_⟩
  have hzb : ∀ q ∈ points z.1, q ∈ circleSet D.upper := by
    obtain ⟨t, ht, htz⟩ := z.2.2
    intro q hq
    rw [← htz, SymmetricProductSpace.mem_points_mk] at hq
    obtain ⟨i, rfl⟩ := hq
    exact mem_iUnion.2 ⟨i, ht i⟩
  have e : (circleSet D.lower ∪ circleSet D.upper ∪ circleSet c)ᶜ =
      (univ \ (circleSet D.lower ∪ circleSet D.upper)) \ circleSet c := by ext; simp
  obtain ⟨n, hn, hval, hbase, hneck, hnP⟩ := hthr _ hc hcK f (e ▸ hconst) z.1 v hjump hzb hvc
  have h0 : n (L.sectorPoint 0) = 0 := hbase.symm.trans hbp
  have hpd : Boundedness.IsPositiveDomain L x (eL a') n :=
    { eq_on_regions := hn
      nonneg := fun p hp => by
        obtain ⟨q, hq, hnq⟩ := hval p hp
        exact hnq ▸ hpos q hq
      baseRay := fun q hq => (apply_baseRay L hn hq).trans h0
      corners := fun p hp => by
        obtain ⟨Ψ, hΨ, hax, hsum⟩ := hnP p hp
        refine ⟨Ψ, hΨ, hax, ?_⟩
        rw [hsum, Set.indicator_apply, Set.indicator_apply, Pi.one_apply]
        congr 1
        · exact if_congr (left_mem_points_iff L H hd z hz hp) rfl rfl
        · exact if_congr (hwin p hp) rfl rfl }
  obtain ⟨hx, hzero⟩ := hL x a' n hpd
  exact ⟨hx, fun m hm => (hneck m hm).elim fun j hj => hj.trans (hzero j)⟩

/-- **Triangles of a lower move over a shielded generator.**  The same with the third family
missing a compact set off the lower circles: the triangle has first the new lower circles, then
the old, then the upper ones, and ends over the shielded generator between the first and last. -/
theorem IsShielded.exists_lower_triangle_threshold (hL : IsShielded L eL) {M : Set (ℝ × ℝ)}
    (hM : M.Finite) (hMem : ∀ m ∈ M, m.1 ∈ Ioo (1 / 16 : ℝ) 1 ∧
      ∃ j, InSector (neckAngle L H · m.1) j m.2) :
    ∃ (K : Set (GluedSurface L H)) (V : L.Surface → Set (GluedSurface L H)), IsCompact K ∧
      K ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        {q | ∃ r ∈ Ioo (1 / 16 : ℝ) 1, ∃ θ, q = neckAt L H r θ} ∧
      Disjoint K (circleSet (gluedBased L H).lower) ∧
      (∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (V p) ∧ left L H p ∈ V p ∧
        V p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
        ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (V p) → p' = p) ∧
      ∀ c : Fin (gluedBased L H).d → Circle → GluedSurface L H, IsClosed (circleSet c) →
        Disjoint (circleSet c) K → ∀ (z : (gluedBased L H).Generator) (x : L.Generator)
        (x' : H.Generator), IsGluedPair L H z x x' → ∀ θ v (f : GluedSurface L H → ℤ),
        HS.IsTriangleDomain (S := (gluedBased L H).Surface) c (gluedBased L H).lower
          (gluedBased L H).upper θ z.1 v f →
        (∀ q ∉ circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper ∪ circleSet c,
          0 ≤ f q) →
        f (gluedBasepoint L H) = 0 → (∀ q ∈ points v, q ∈ circleSet c) → ∀ a' : A,
        (∀ p ∈ L.alphaSet ∩ L.betaSet, (∃ q ∈ points v, q ∈ V p) ↔ p ∈ (eL a').1) →
          x ∈ range eL ∧ ∀ m ∈ M, f (neckAt L H m.1 m.2) = 0 := by
  classical
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  let D := gluedDiagram L H hd
  have hl : circleSet D.lower = circleSet (lowerCircle L H) := circleSet_lower_eq L H hd
  have hu : circleSet D.upper = circleSet (upperCircle L H) := circleSet_upper_eq L H hd
  have he : IsPieceOf L (left L H) (circleSet D.lower) (circleSet D.upper) :=
    hl ▸ hu ▸ isPieceOf_left L H
  obtain ⟨K, V, hKc, hKsub, hKb, hV, hthr⟩ := exists_threshold (a := D.upper) (b := D.lower)
    D.isCurveFamily_upper D.isCurveFamily_lower (Duality.crosses_symm D.crosses)
    ((union_comm _ _).trans (congrArg₂ (· ∪ ·) hl hu))
    he.mem_upper he.mem_lower (union_comm _ _) (inter_comm _ _) hM hMem
  refine ⟨K, V, hKc, hKsub, hKb, hV, fun c hc hcK z x x' hz θ v f hf hpos hbp hvc a' hwin => ?_⟩
  have hzb : ∀ q ∈ points z.1, q ∈ circleSet D.lower := by
    obtain ⟨t, ht, htz⟩ := z.2.1
    intro q hq
    rw [← htz, SymmetricProductSpace.mem_points_mk] at hq
    obtain ⟨i, rfl⟩ := hq
    exact mem_iUnion.2 ⟨i, ht i⟩
  -- the edge along the upper circles runs backwards, so the negated domain has it forwards
  obtain ⟨s, t, hs, ht, hjump⟩ := hf.third
  have hj : HS.HasEdgeJumps (S := D.Surface) (fun q => -f q) D.upper
      (circleSet D.lower ∪ circleSet c) z.1 v :=
    ⟨t, s, ht, hs, fun k φ hk => by
      filter_upwards [hjump k φ fun h => hk h.symm] with ε hε
      rw [crossCount_swap, ← hε]
      ring⟩
  have e : (circleSet D.upper ∪ circleSet D.lower ∪ circleSet c)ᶜ =
      (univ \ (circleSet c ∪ circleSet D.lower)) \ circleSet D.upper := Set.ext fun q =>
    ⟨fun h => ⟨⟨mem_univ _, fun h' => h (h'.elim (fun hc => .inr hc) fun hl => .inl (.inr hl))⟩,
      fun hu => h (.inl (.inl hu))⟩,
    fun h h' => h'.elim (fun h' => h'.elim h.2 fun hl => h.1.2 (.inr hl))
      fun hc => h.1.2 (.inl hc)⟩
  obtain ⟨n, hn, hval, hbase, hneck, hnP⟩ := hthr _ hc hcK (fun q => -f q)
    (fun q hq q' hq' => congrArg Neg.neg (hf.const q (e.le hq) q'
      ((congrArg (connectedComponentIn · q) e).le hq')))
    z.1 v hj hzb hvc
  have h0 : n (L.sectorPoint 0) = 0 := by rw [← hbase, hbp, neg_zero]
  have hn' : ∀ p ∉ L.alphaSet ∪ L.betaSet,
      ∀ p' ∈ connectedComponentIn (L.alphaSet ∪ L.betaSet)ᶜ p, -n p' = -n p := fun p hp p' hp' =>
    congrArg Neg.neg (hn p hp p' hp')
  have hpd : Boundedness.IsPositiveDomain L x (eL a') fun p => -n p :=
    { eq_on_regions := hn'
      nonneg := fun p hp => by
        obtain ⟨q, hq, hnq⟩ := hval p hp
        rw [hnq, neg_neg]
        exact hpos q fun h => hq (h.imp_left Or.symm)
      baseRay := fun q hq => by rw [apply_baseRay L hn hq, h0, neg_zero]
      corners := hasCornerJumps_of_swap fun p hp => by
        obtain ⟨Ψ, hΨ, hax, hsum⟩ := hnP p hp
        refine ⟨Ψ, hΨ, hax, ?_⟩
        rw [show CornerChart.alternatingSum (fun p => -n p) (CornerChart.onUniv Ψ) =
          -CornerChart.alternatingSum n (CornerChart.onUniv Ψ) by
            simp only [CornerChart.alternatingSum]; ring, hsum, neg_sub]
        congr 1
        · exact if_congr (hwin p hp) rfl rfl
        · exact if_congr (left_mem_points_iff L H hd z hz hp) rfl rfl }
  obtain ⟨hx, hzero⟩ := hL x a' _ hpd
  refine ⟨hx, fun m hm => ?_⟩
  obtain ⟨j, hj'⟩ := hneck m hm
  have := hzero j
  linarith

end FloerTheory.BorderedUniqueness

end
