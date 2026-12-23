/-
Flat tangles of planar handlebodies exist.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredFraming
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCollars
import Canon.Lemmas.Skein.BandLift

/-!
# The existence of flat tangles

In a planar handlebody every choice of diagrams on the edges of the coloured graph, with circles
round some of its holes at different levels above it, is the system of the middle lines of a flat
tangle.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_flatTangle`: curves in the surface with
  bands are the middle lines of a flat tangle.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_collaredTangle`: flat tangles with given
  diagrams.
* `FurtherTheorems.GraphLikeBasis.exists_isFlatVector`: flat vectors exist.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter Skein FurtherTheory.ColouredRelExists

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {ρ : F → ℝ}

/-- Without ends the bands of a system of curves are closed. -/
theorem exists_isBandFamily {N C : Set F} {K : Fin 0 → ℝ × ℝ → F} (h : HasCollaredBands N C K) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F), IsBandFamily (𝓡 2) b ∧
      (∀ i s t, |t| ≤ 1 → b i (s, t) ∈ interior N) ∧ C = {x | ∃ i s, b i (s, 0) = x} := by
  obtain ⟨n, m, b, a, τ, -, -, hp, rfl, -⟩ := h
  have hm : IsEmpty (Fin m) := ⟨fun j => (τ (j, false)).elim0⟩
  exact ⟨n, b, hp.1, hp.2.1, by simp⟩

/-- **The circle round a loop** of a graph in a region has a flat band. -/
theorem IsGraphRegion.exists_circle (hρ : IsGraphRegion G ρ) (o : Manifold.Orientation (𝓡 2) F)
    {e : Fin nE} (he : G.ends e false = G.ends e true) :
    ∃ (D : ∀ e', TemperleyLiebB.Diagram ((Pi.single e 1 : Fin nE → ℕ) e') _) (Z : Set F) (n : ℕ)
      (b : Fin n → ℝ × ℝ → F), G.IsTangleState (Pi.single e 1) D Z ∧ IsBandFamily (𝓡 2) b ∧
        (∀ i s t, |t| ≤ 1 → 0 < ρ (b i (s, t))) ∧ Z = {x | ∃ i s, b i (s, 0) = x} := by
  have hsum : ∀ v, ∑ h ∈ G.halfEdges v, (Pi.single e 1 : Fin nE → ℕ) h.1 =
      if G.ends e true = v then 2 else 0 := fun v => by
    rw [StripGraph.halfEdges, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_eq_single e
      fun e' he' => by simp [he'], Fintype.sum_bool, he, Pi.single_eq_same]
    split_ifs <;> rfl
  have hmem : ∀ b, (e, b) ∉ G.pointEnds := fun b hb => by
    have h1 := (Finset.mem_filter.1 hb).2
    have h2 : G.ends e b = G.ends e true := by cases b <;> simp [he]
    have h3 := Finset.card_le_one.1 h1.le (e, false)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, he.trans h2.symm⟩) (e, true)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.symm⟩)
    simp at h3
  obtain ⟨Z, hZ, hb⟩ := hρ.exists_isTangleState o (colour := Pi.single e 1) (k := 0)
    (fun v _ => by rw [hsum]; split_ifs <;> simp)
    (fun v _ h hh => by
      rw [hsum]
      rcases eq_or_ne h.1 e with h1 | h1
      · have h2 : G.ends e true = v := by
          rw [← (Finset.mem_filter.1 hh).2, h1]
          cases h.2 <;> simp [he]
        simp [h1, h2]
      · simp [h1])
    (fun _ => TemperleyLiebB.Diagram.id _) (K := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun h hh l => by
      have h1 : h.1 ≠ e := fun h1 => hmem h.2 (by rwa [← h1])
      have h2 := l.pos
      simp [h1] at h2)
  obtain ⟨n, b, hb, hbi, hZb⟩ := exists_isBandFamily hb
  exact ⟨_, Z, n, b, hZ, hb, fun i s t ht =>
    (mem_interior_iff_pos hρ.contMDiff hρ.regular).1 (hbi i s t ht), hZb⟩

/-- Finitely many circles find room at different levels. -/
theorem exists_levels_lt {ι : Type*} [Finite ι] {c : ι → ℝ} (hc : ∀ q, 0 < c q) :
    ∃ h : ι → ℝ, Injective h ∧ ∀ q, 0 < h q ∧ h q ^ 2 < c q := by
  obtain ⟨ε, hε, hεc⟩ := Pi.exists_forall_pos_add_lt hc
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hd : 0 < min ε 1 := lt_min hε one_pos
  have hpos : ∀ q, (0 : ℝ) < (e q : ℕ) + 1 := fun q => Nat.cast_add_one_pos _
  refine ⟨fun q => min ε 1 / ((e q : ℕ) + 1), fun q q' h => e.injective (Fin.ext ?_), fun q =>
    ⟨div_pos hd (hpos q), ?_⟩⟩
  · have h1 : ((e q : ℕ) : ℝ) + 1 = (e q' : ℕ) + 1 :=
      inv_injective (mul_left_cancel₀ hd.ne' (by simpa [div_eq_mul_inv] using h))
    exact_mod_cast add_right_cancel h1
  · have h1 : min ε 1 / ((e q : ℕ) + 1) ≤ min ε 1 :=
      div_le_self hd.le (by linarith [(Nat.cast_nonneg (e q : ℕ) : (0 : ℝ) ≤ _)])
    have h2 := hεc q
    rw [zero_add] at h2
    nlinarith [div_pos hd (hpos q), min_le_left ε 1, min_le_right ε 1]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- **Bands at different levels** of a thickened surface. -/
theorem exists_bands_at_levels {ι : Type*} [Finite ι] {N : ι → ℕ}
    {b : ∀ q, Fin (N q) → ℝ × ℝ → F} (hb : ∀ q, IsBandFamily (𝓡 2) (b q)) {h : ι → ℝ}
    (hh : Injective h) : ∃ (M : ℕ) (B : Fin M → ℝ × ℝ → F × ℝ),
      IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) B ∧ (∀ i, ∃ q k, ∀ p, B i p = (b q k p, h q)) ∧
        ∀ q k, ∃ i, ∀ p, B i p = (b q k p, h q) := by
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ q, Fin (N q))
  have key : ∀ x y : Σ q, Fin (N q), ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → h x.1 = h y.1 →
      b x.1 x.2 (s, t) = b y.1 y.2 (s', t') → x = y ∧ t = t' ∧ ∃ k : ℤ, s' = s + k := by
    rintro ⟨q, k⟩ ⟨q', k'⟩ s t s' t' ht ht' hq he
    obtain rfl := hh hq
    obtain ⟨rfl, h1⟩ := (hb q).2.2.2.1 k k' s t s' t' ht ht' he
    exact ⟨rfl, h1⟩
  refine ⟨M, fun i p => (b (e.symm i).1 (e.symm i).2 p, h (e.symm i).1), ⟨fun i => ?_, fun i s t =>
    ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' he => ?_, fun i s t ht => ?_⟩, fun i =>
    ⟨_, _, fun p => rfl⟩, fun q k => ⟨e ⟨q, k⟩, fun p => congrArg
      (fun x : Σ q, Fin (N q) => ((b x.1 x.2 p, h x.1) : F × ℝ)) (e.symm_apply_apply _)⟩⟩
  · exact ((hb _).1 _).prodMk contMDiff_const
  · exact Prod.ext ((hb _).2.1 _ s t) rfl
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun p => (b (e.symm i).1 (e.symm i).2 p, h (e.symm i).1)) (s, t) _ :=
      (((hb _).1 _).mdifferentiable (by simp) (s, t)).hasMFDerivAt.prodMk
        (hasMFDerivAt_const (h (e.symm i).1) (s, t))
    rw [h1.mfderiv]
    exact fun v w hvw => (hb _).2.2.1 _ s t ht (congrArg Prod.fst hvw)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    exact (key _ _ s t s' t' ht ht' h2 h1).imp_left fun h => e.symm.injective h
  · exact BoundarylessManifold.isInteriorPoint

variable {S E : ExtendedSurface} {P : BandedPoints S} {o : Manifold.Orientation (𝓡 2) F}
  {point : Fin nV → ℕ} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

omit [T2Space F] in
/-- A planar handlebody is embedded by a map which is a local diffeomorphism off the boundary. -/
theorem IsFlatPresentation.isLocalDiffeomorphAt (hκ : IsFlatPresentation G o point P H κ)
    {w : H.toBordismB.carrier} (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ w :=
  (hκ.preserves w).isLocalDiffeomorphAt hw (Eventually.of_forall fun y => hκ.contMDiff y)

omit [T2Space F] in
/-- **A rectangle of the surface lifts** to the level zero of the handlebody when its ends follow
the collar. -/
theorem IsFlatPresentation.exists_arc [IsEmpty E.surface.carrier]
    (hκ : IsFlatPresentation G o point P H κ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1) {a : ℝ × ℝ → F}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ a bandRect)
    (had : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) a bandRect p))
    (hpos : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 → 0 < ρ (a p)) {γ : Bool → ℝ → S.surface.carrier}
    (hγ : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ e) (Icc (-1) 1)) {v : Bool → ℝ}
    (hv : ∀ e, 0 ≤ v e) {δ : ℝ} (hδ : 0 < δ) (hend : ∀ e, ∀ p ∈ bandRect, p.1 < δ →
      (endGerm a e p, 0) = κ (productEnd H.toBordismB.outCollar (γ e) (v e) p)) :
    ∃ a' : ℝ × ℝ → H.toBordismB.carrier,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ a' bandRect ∧
      (∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) a' bandRect p)) ∧
      ∀ p ∈ bandRect, κ (a' p) = (a p, 0) := by
  have hbd : H.toBordismB.outCollar '' {q | Manifold.halfLineCoord q.1 = 0} =
      (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := by
    have h1 : ∀ s, H.toBordismB.inCollar '' s = ∅ := fun s =>
      eq_empty_of_forall_notMem fun _ ⟨q, _⟩ => isEmptyElim q.2
    rw [H.toBordismB.boundary_eq, h1, empty_union]
    rfl
  refine FurtherNotions.PointAction.exists_lift_rect (a := fun p => (a p, 0)) hκ.injective
    hκ.contMDiff H.toBordismB.isCollarMap_outCollar (fun w hw => hκ.isLocalDiffeomorphAt
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => hw (hbd.superset h)))
    (ha.prodMk contMDiffOn_const) (fun p hp => ?_) (fun p hp h0 h1 => ?_) hγ hv hδ
    fun e p hp hpδ => ?_
  · have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun p => (a p, (0 : ℝ))) bandRect p =
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) a bandRect p).prod
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun _ => (0 : ℝ)) bandRect p) :=
      mfderivWithin_prodMk ((ha p hp).mdifferentiableWithinAt (by simp))
        mdifferentiableWithinAt_const (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
    rw [h1]
    exact fun v w hvw => had p hp (congrArg Prod.fst hvw)
  · have h2 : ((a p, 0) : F × ℝ) ∈ range κ := hr.superset (by simpa using (hpos p hp h0 h1).le)
    obtain ⟨w, hw⟩ := h2
    refine ⟨w, ?_, hw⟩
    rw [hbd]
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 ((hint w).2 ?_)
    simpa [hw] using hpos p hp h0 h1
  · rw [← hend e p hp hpδ, endGerm_apply, endGerm_apply]

/-- **Flat tangles.**  The curves of a graph, which have bands along the collar of the handlebody,
and finitely many systems of circles with bands, at different levels above them, are the middle
lines of a tangle with horizontal bands. -/
theorem IsFlatPresentation.exists_flatTangle [IsEmpty E.surface.carrier]
    (hκ : IsFlatPresentation G o point P H κ) (hρ : IsGraphRegion G ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1) {C : Set F} {l : ℝ}
    (hl : 0 < l) (hflat : ∀ j, ∀ q ∈ bandRect,
      (κ (productEnd H.toBordismB.outCollar (P.cable j) l q)).2 = 0)
    (hC : HasCollaredBands {x | 0 ≤ ρ x} C
      fun j q => (κ (productEnd H.toBordismB.outCollar (P.cable j) l q)).1)
    {ι : Type*} [Finite ι] {Z : ι → Set F} (hZ : ∀ q, ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F),
      IsBandFamily (𝓡 2) b ∧ (∀ i s t, |t| ≤ 1 → 0 < ρ (b i (s, t))) ∧
        Z q = {x | ∃ i s, b i (s, 0) = x}) :
    ∃ (h : ι → ℝ) (T K : Set H.toBordismB.carrier), Injective h ∧ (∀ q, 0 < h q) ∧
      IsCollaredFraming P H.toBordismB.outCollar T K ∧
      κ '' K = C ×ˢ {0} ∪ ⋃ q, Z q ×ˢ {h q} ∧ κ '' T ⊆ univ ×ˢ insert 0 (range h) := by
  obtain ⟨n₀, m, b₀, a, τ, c, δ, ⟨hb₀, hb₀i, ha, had, hai, hba, haN, -, -⟩, rfl, hτ, hc, hδ,
    hend⟩ := hC
  have hin : ∀ x, x ∈ interior {x | 0 ≤ ρ x} ↔ 0 < ρ x := fun x =>
    mem_interior_iff_pos hρ.contMDiff hρ.regular
  have hapos : ∀ j, ∀ p ∈ bandRect, 0 < ρ (a j p) ↔ ¬ (p.1 = 0 ∨ p.1 = 1) := fun j p hp => by
    rw [← (haN j p hp).2, regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty,
      inter_empty, union_empty, frontier, Set.mem_sdiff, hin, not_and, not_not]
    exact ⟨fun h _ => h, fun h => h (subset_closure (haN j p hp).1)⟩
  -- the closed bands at their levels
  have hcl : ∀ q : Option ι, ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F), IsBandFamily (𝓡 2) b ∧
      (∀ i s t, |t| ≤ 1 → 0 < ρ (b i (s, t))) ∧
      q.elim {x | ∃ i s, b₀ i (s, 0) = x} Z = {x | ∃ i s, b i (s, 0) = x} ∧
      (q = none → ∀ i s t, |t| ≤ 1 → ∀ j, ∀ p ∈ bandRect, b i (s, t) ≠ a j p) := by
    rintro (_ | q)
    · exact ⟨n₀, b₀, hb₀, fun i s t ht => (hin _).1 (hb₀i i s t ht), rfl,
        fun _ i s t ht j p hp => hba i j s t ht p hp⟩
    · obtain ⟨n, b, h1, h2, h3⟩ := hZ q
      exact ⟨n, b, h1, h2, h3, fun h => absurd h (by simp)⟩
  choose N b hb hbpos hbY hbne using hcl
  have hcq : ∀ q : ι, ∃ c > 0, ∀ i s t, |t| ≤ 1 → c ≤ ρ (b (some q) i (s, t)) := fun q => by
    have h1 : IsCompact (bandSet (b (some q))) := by
      rw [bandSet_eq_iUnion]
      exact isCompact_iUnion fun i => (hb _).isCompact_band i
    obtain ⟨c, hc, h2⟩ := h1.exists_forall_le' hρ.contMDiff.continuous.continuousOn (a := 0) (by
      rintro _ ⟨i, s, t, ht, rfl⟩
      exact hbpos _ i s t ht)
    exact ⟨c, hc, fun i s t ht => h2 _ ⟨i, s, t, ht, rfl⟩⟩
  choose w hw hwρ using hcq
  obtain ⟨h, hh, hhw⟩ := exists_levels_lt hw
  let lev : Option ι → ℝ := fun q => q.elim 0 h
  have hlev : Injective lev := by
    rintro (_ | q) (_ | q') he
    exacts [rfl, absurd he (hhw q').1.ne, absurd he (hhw q).1.ne', congrArg some (hh he)]
  have hlevρ : ∀ q i s t, |t| ≤ 1 → lev q ^ 2 < ρ (b q i (s, t)) := by
    rintro (_ | q) i s t ht
    · simpa [lev] using hbpos none i s t ht
    · exact (hhw q).2.trans_le (hwρ q i s t ht)
  obtain ⟨M, B, hB, hB1, hB2⟩ := exists_bands_at_levels hb hlev
  obtain ⟨b', hb', hb'κ⟩ := hB.exists_lift hκ.injective
    ((𝓡∂ (2 + 1)).isOpen_interior (n := ∞) (by simp)) (fun w hw => hκ.isLocalDiffeomorphAt hw)
    fun i s t ht => by
      obtain ⟨q, k, hqk⟩ := hB1 i
      rw [hqk]
      obtain ⟨w, hw⟩ := hr.superset (show (b q k (s, t), lev q) ∈ {q : F × ℝ | q.2 ^ 2 ≤ ρ q.1}
        from (hlevρ q k s t ht).le)
      exact ⟨w, (hint w).2 (by rw [hw]; exact hlevρ q k s t ht), hw⟩
  -- the arcs
  have hend' : ∀ j e, ∀ p ∈ bandRect, p.1 ≤ δ → (endGerm (a j) e p, 0) = κ (productEnd
      H.toBordismB.outCollar (P.cable (τ (j, e))) (l * c (j, e)) p) := fun j e p hp hpδ => by
    obtain ⟨h1, h2⟩ := hend (j, e) p hp hpδ
    rw [show productEnd H.toBordismB.outCollar (P.cable (τ (j, e))) (l * c (j, e)) p =
      productEnd H.toBordismB.outCollar (P.cable (τ (j, e))) l (c (j, e) * p.1, p.2) by
        rw [productEnd, productEnd, mul_assoc]]
    exact Prod.ext h2 (hflat _ (c (j, e) * p.1, p.2)
      ⟨⟨mul_nonneg (hc _).le hp.1.1, h1⟩, hp.2⟩).symm
  choose a' ha' ha'd ha'κ using fun j => hκ.exists_arc hr hint (ha j) (had j)
    (fun p hp h0 h1 => (hapos j p hp).2 (not_or.2 ⟨h0.ne', h1.ne⟩))
    (γ := fun e => P.cable (τ (j, e))) (fun e => P.contMDiffOn_cable _)
    (v := fun e => l * c (j, e)) (fun e => (mul_pos hl (hc _)).le) hδ
    fun e p hp hpδ => hend' j e p hp hpδ.le
  have hgerm : ∀ j e, ∀ p ∈ bandRect, p.1 ≤ δ → endGerm (a' j) e p = productEnd
      H.toBordismB.outCollar (P.cable (τ (j, e))) (l * c (j, e)) p := fun j e p hp hpδ =>
    hκ.injective (by
      rw [← hend' j e p hp hpδ, endGerm_apply, endGerm_apply, ha'κ j _ (endFlip_mem hp)])
  have hends : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j (0, t) = H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable (τ (j, false)) (-t)) ∧
      a' j (1, t) = H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable (τ (j, true)) t) :=
    fun j t ht => by
      have h1 := hgerm j false (0, -t) ⟨by simp, neg_le_neg ht.2, neg_le.1 ht.1⟩ hδ.le
      have h2 := hgerm j true (0, t) ⟨by simp, ht⟩ hδ.le
      rw [endGerm_false, neg_neg, productEnd_zero] at h1
      rw [endGerm_true, sub_zero, productEnd_zero] at h2
      exact ⟨h1, h2⟩
  have hsys : IsBandSystem (𝓡∂ (2 + 1)) b' a' := by
    refine ⟨hb', ha', ha'd, fun j j' p hp p' hp' he => hai j j' p hp p' hp' (congrArg Prod.fst
      ((ha'κ j p hp).symm.trans ((congrArg κ he).trans (ha'κ j' p' hp')))), fun j p hp => ?_,
      disjoint_left.2 ?_⟩
    · have h1 := hint (a' j p)
      rw [ha'κ j p hp, zero_pow two_ne_zero, hapos j p hp] at h1
      rw [← not_iff_not, ← h1]
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).symm
    · rintro _ ⟨i, s, t, ht, rfl⟩ hx
      obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 hx
      obtain ⟨q, k, hqk⟩ := hB1 i
      have h1 := congrArg κ he
      rw [ha'κ j p hp, hb'κ i s t ht, hqk] at h1
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
      exact hbne q (hlev (a₁ := q) (a₂ := none) h3.symm) k s t ht j p hp h2.symm
  have hparam : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)) b' a' :=
    hsys.isRelLinkParam_univ (fun j => ⟨_, _, hends j⟩) fun i => by
      obtain ⟨⟨j, e⟩, rfl⟩ := hτ.2 i
      have h1 := hends j 0 (by norm_num)
      rw [neg_zero] at h1
      cases e
      exacts [⟨j, Or.inl h1.1⟩, ⟨j, Or.inr h1.2⟩]
  refine ⟨h, _, _, hh, fun q => (hhw q).1, ⟨_, _, b', a', δ, hparam, rfl, rfl, hδ, fun j e =>
    ⟨_, _, mul_pos hl (hc (j, e)), hgerm j e⟩⟩, ?_, ?_⟩
  · ext ⟨x, y⟩
    constructor
    · rintro ⟨_, ⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩, he⟩
      · obtain ⟨q, k, hqk⟩ := hB1 i
        rw [hb'κ i s 0 (by simp), hqk] at he
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        have h1 := (hbY q).superset ⟨k, s, rfl⟩
        cases q with
        | none => exact Or.inl ⟨Or.inl h1, rfl⟩
        | some q => exact Or.inr (mem_iUnion.2 ⟨q, h1, rfl⟩)
      · rw [ha'κ j (s, 0) ⟨⟨h0, h1⟩, by norm_num⟩] at he
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        exact Or.inl ⟨Or.inr ⟨j, s, h0, h1, rfl⟩, rfl⟩
    · have key : ∀ q, x ∈ q.elim {x | ∃ i s, b₀ i (s, 0) = x} Z → (x, lev q) ∈
          κ '' {x | (∃ i s, b' i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a' j (s, 0) = x} :=
        fun q hx => by
          obtain ⟨k, s, rfl⟩ := (hbY q).subset hx
          obtain ⟨i, hi⟩ := hB2 q k
          exact ⟨_, Or.inl ⟨i, s, rfl⟩, by rw [hb'κ i s 0 (by simp), hi]⟩
      rintro (⟨hx | ⟨j, s, h0, h1, rfl⟩, rfl⟩ | hx)
      · exact key none hx
      · exact ⟨_, Or.inr ⟨j, s, h0, h1, rfl⟩, ha'κ j (s, 0) ⟨⟨h0, h1⟩, by norm_num⟩⟩
      · obtain ⟨q, hx, rfl⟩ := mem_iUnion.1 hx
        exact key (some q) hx
  · rintro _ ⟨_, ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩, rfl⟩
    · obtain ⟨q, k, hqk⟩ := hB1 i
      rw [hb'κ i s t ht, hqk]
      cases q with
      | none => exact ⟨mem_univ _, Or.inl rfl⟩
      | some q => exact ⟨mem_univ _, Or.inr ⟨q, rfl⟩⟩
    · rw [ha'κ j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩]
      exact ⟨mem_univ _, Or.inl rfl⟩

/-- **Flat tangles with given diagrams.**  In a planar handlebody every choice of diagrams on the
edges of the coloured graph, with circles round its loops, is the system of the middle lines of a
flat tangle whose bands run along the collar. -/
theorem IsFlatPresentation.exists_collaredTangle [IsEmpty E.surface.carrier]
    (hκ : IsFlatPresentation G o point P H κ) {g : ℕ} {loop : Fin g → Fin nE}
    (hloop : ∀ i, G.ends (loop i) false = G.ends (loop i) true) {colour : Fin nE → ℕ}
    (hpoint : ∀ h ∈ G.pointEnds, colour h.1 = point (G.ends h.1 h.2))
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, colour h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * colour h.1 ≤ ∑ h' ∈ G.halfEdges v, colour h'.1)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) {n : Fin g → ℕ}
    (s : Finset (Σ i, Fin (n i))) :
    ∃ (C : Set F) (Z : (Σ i, Fin (n i)) → Set F) (l : (Σ i, Fin (n i)) → ℝ)
      (T K : Set H.toBordismB.carrier), IsCollaredFraming P H.toBordismB.outCollar T K ∧
      G.IsTangleState colour D C ∧
      (∀ q ∈ s, 0 < l q ∧ ∃ D', G.IsTangleState (Pi.single (loop q.1) 1) D' (Z q)) ∧ InjOn l s ∧
      κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q} ∧ κ '' T ⊆ univ ×ˢ insert 0 (l '' s) := by
  classical
  obtain ⟨ρ, hρ, hr, hint⟩ := hκ.exists_isGraphRegion
  obtain ⟨C, l, hl, hflat, hCs, hC⟩ := hκ.exists_isTangleState hρ hr hint hpoint heven hadm D
  choose D' Z m b hZ hb hbρ hZb using fun i => hρ.exists_circle o (hloop i)
  obtain ⟨h, T, K, hh, hpos, hK, hKκ, hTκ⟩ := hκ.exists_flatTangle hρ hr hint hl hflat hC
    (ι := {q // q ∈ s}) (Z := fun q => Z q.1.1) fun q => ⟨_, _, hb _, hbρ _, hZb _⟩
  let lev : (Σ i, Fin (n i)) → ℝ := fun q => if hq : q ∈ s then h ⟨q, hq⟩ else 0
  have hlev : ∀ q (hq : q ∈ s), lev q = h ⟨q, hq⟩ := fun q hq => dif_pos hq
  refine ⟨C, fun q => Z q.1, lev, T, K, hK, hCs, fun q hq => ⟨hlev q hq ▸ hpos _, _, hZ _⟩,
    fun q hq q' hq' he => ?_, ?_, ?_⟩
  · rw [hlev q hq, hlev q' hq'] at he
    exact congrArg Subtype.val (hh he)
  · rw [hKκ, iUnion_subtype]
    exact congrArg _ (iUnion₂_congr fun q hq => by rw [hlev q hq])
  · refine hTκ.trans (prod_mono le_rfl (insert_subset_insert ?_))
    rintro _ ⟨q, rfl⟩
    exact ⟨q.1, q.2, hlev q.1 q.2⟩

/-- **Flat vectors exist.**  In a planar handlebody every choice of diagrams on the edges of the
coloured graph, with circles round its loops, is the system of the middle lines of a flat tangle. -/
theorem exists_isFlatVector [IsEmpty E.surface.carrier] (hκ : IsFlatPresentation G o point P H κ)
    {g : ℕ} {loop : Fin g → Fin nE} (hloop : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    {colour : Fin nE → ℕ} (hpoint : ∀ h ∈ G.pointEnds, colour h.1 = point (G.ends h.1 h.2))
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, colour h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * colour h.1 ≤ ∑ h' ∈ G.halfEdges v, colour h'.1)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) {n : Fin g → ℕ}
    (s : Finset (Σ i, Fin (n i))) (p : ℕ) (A : ℂˣ) :
    ∃ w : PointStateSpace p A P, IsFlatVector G loop H κ colour D s w := by
  obtain ⟨C, Z, l, T, K, h, hC, hZ, hl, hK, hT⟩ :=
    hκ.exists_collaredTangle hloop hpoint heven hadm D s
  exact ⟨_, C, Z, l, T, K, h.isTangle, hC, hZ, hl, h.isTangle.isRelFramingOf h.isRelFramingOf, hK,
    hT, rfl⟩

end FurtherTheorems.GraphLikeBasis
