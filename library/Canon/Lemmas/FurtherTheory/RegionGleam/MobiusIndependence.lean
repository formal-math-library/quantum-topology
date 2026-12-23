/-
The number of Möbius circles does not depend on the line field.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.BoundarySwaps
import Canon.Lemmas.FurtherTheory.RegionGleam.GleamIndependence

/-!
# Independence of the Möbius circles

Over the boundary of a cut-open surface the pairs lie on the other two sheets, and the change
between two charts exchanges the two sides of the sheet or keeps them, whatever the pairs.  So a
boundary circle has a continuous choice of one point of each pair for all line fields or for none.

## Main definitions and results

* `FurtherTheory.RegionGleam.HasSelection`: a continuous choice of one of the two points.
* `FurtherTheory.RegionGleam.IsLiftedOn`: continuous lifts of the pairs.
* `FurtherTheory.RegionGleam.TriangleCharts.hasSelection`: a choice for one system of pairs over a
  boundary circle gives one for another.
* `FurtherTheory.RegionGleam.mobiusCount_eq`: two line fields of a region are Möbius bands over
  equally many boundary circles.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

section Selection

variable {V F D : Type*} [TopologicalSpace V] [TopologicalSpace F]

/-- Over `Q` the short pairs have a continuous choice of one of their points. -/
def HasSelection (P : V → ℝ → Sym2 F) (Q : Set V) : Prop :=
  ∃ δ > (0 : ℝ), ∃ a : V × ℝ → F, ContinuousOn a (Q ×ˢ Ioc 0 δ) ∧
    ∀ y ∈ Q, ∀ s ∈ Ioc (0 : ℝ) δ, a (y, s) ∈ P y s

/-- Over `A` the pairs up to the time `ε` are two continuous points, everywhere different. -/
structure IsLiftedOn (P : V → ℝ → Sym2 F) (A : Set V) (ε : ℝ) (α β : V × ℝ → F) : Prop where
  fst : ContinuousOn α (A ×ˢ Ioc 0 ε)
  snd : ContinuousOn β (A ×ˢ Ioc 0 ε)
  eq : ∀ p ∈ A ×ˢ Ioc 0 ε, P p.1 p.2 = s(α p, β p)
  ne : ∀ p ∈ A ×ˢ Ioc 0 ε, α p ≠ β p

/-- Lifts for a shorter time. -/
theorem IsLiftedOn.mono {P : V → ℝ → Sym2 F} {A : Set V} {ε t : ℝ} {α β : V × ℝ → F}
    (h : IsLiftedOn P A ε α β) (ht : t ≤ ε) : IsLiftedOn P A t α β := by
  have hs : A ×ˢ Ioc 0 t ⊆ A ×ˢ Ioc 0 ε := prod_mono subset_rfl (Ioc_subset_Ioc_right ht)
  exact ⟨h.fst.mono hs, h.snd.mono hs, fun p hp => h.eq p (hs hp), fun p hp => h.ne p (hs hp)⟩

/-- A continuous choice passes from one system of pairs to another when both have lifts over the
same finitely many pieces which agree at the same points common to two pieces. -/
theorem HasSelection.of_matched [T2Space F] [Finite D] {P P' : V → ℝ → Sym2 F} {Q : Set V}
    {A : D → Set V} (hA : ∀ d, IsClosed (A d)) (hAp : ∀ d, IsPreconnected (A d))
    (hQ : Q = ⋃ d, A d) {α β α' β' : D → V × ℝ → F} {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ d, IsLiftedOn P (A d) ε (α d) (β d)) (hP' : ∀ d, IsLiftedOn P' (A d) ε (α' d) (β' d))
    (hm : ∀ d e, ∀ z ∈ A d, z ∈ A e → ∀ s ∈ Ioc (0 : ℝ) ε,
      (α d (z, s) = α e (z, s) ↔ α' d (z, s) = α' e (z, s)))
    (h : HasSelection P Q) : HasSelection P' Q := by
  classical
  obtain ⟨δ, hδ, a, ha, ham⟩ := h
  have hAQ : ∀ d, A d ⊆ Q := fun d => hQ ▸ subset_iUnion A d
  rcases isEmpty_or_nonempty D with hD | hD
  · have hQe : Q = ∅ := by simp [hQ]
    exact ⟨δ, hδ, a, ha, by simp [hQe]⟩
  set t := min δ ε
  have ht : 0 < t := lt_min hδ hε
  replace ha : ContinuousOn a (Q ×ˢ Ioc 0 t) :=
    ha.mono (prod_mono subset_rfl (Ioc_subset_Ioc_right (min_le_left _ _)))
  replace hP := fun d => (hP d).mono (min_le_right δ ε)
  replace hP' := fun d => (hP' d).mono (min_le_right δ ε)
  have hmem : ∀ d, ∀ p ∈ A d ×ˢ Ioc 0 t, a p = α d p ∨ a p = β d p := fun d p hp => by
    have := ham p.1 (hAQ d hp.1) p.2 ⟨hp.2.1, hp.2.2.trans (min_le_left _ _)⟩
    rw [(hP d).eq p hp] at this
    exact Sym2.mem_iff.1 this
  -- over each piece the choice is one of the two lifts
  have hcase : ∀ d, (∀ p ∈ A d ×ˢ Ioc 0 t, a p = α d p) ∨ ∀ p ∈ A d ×ˢ Ioc 0 t, a p = β d p :=
    fun d => (eq_or_swap ((hAp d).prod isPreconnected_Ioc) (hP d).fst (hP d).snd (α' := a)
      (β' := fun p => if a p = α d p then β d p else α d p)
      (ha.mono (prod_mono (hAQ d) subset_rfl)) (fun p hp => by
        rcases hmem d p hp with e | e
        · simp [e]
        · simp [e, ((hP d).ne p hp).symm, Sym2.eq_swap]) (hP d).ne).imp
      (fun h p hp => (h p hp).1) fun h p hp => (h p hp).1
  let c : D → V × ℝ → F := fun d => if ∀ p ∈ A d ×ˢ Ioc 0 t, a p = α d p then α' d else β' d
  have hc : ∀ d, ContinuousOn (c d) (A d ×ˢ Ioc 0 t) := fun d => by
    by_cases hd : ∀ p ∈ A d ×ˢ Ioc 0 t, a p = α d p
    · simp only [c, if_pos hd]; exact (hP' d).fst
    · simp only [c, if_neg hd]; exact (hP' d).snd
  have hval : ∀ d, ∀ p ∈ A d ×ˢ Ioc 0 t,
      a p = α d p ∧ c d p = α' d p ∨ a p = β d p ∧ c d p = β' d p := fun d p hp => by
    by_cases hd : ∀ p ∈ A d ×ˢ Ioc 0 t, a p = α d p
    · exact .inl ⟨hd p hp, by simp only [c, if_pos hd]⟩
    · exact .inr ⟨(hcase d).resolve_left hd p hp, by simp only [c, if_neg hd]⟩
  have hglue : ∀ d e, ∀ p ∈ A d ×ˢ Ioc 0 t, p ∈ A e ×ˢ Ioc 0 t → c d p = c e p := by
    intro d e p hd he
    have h1 := Sym2.eq_iff.1 (((hP d).eq p hd).symm.trans ((hP e).eq p he))
    have h2 := Sym2.eq_iff.1 (((hP' d).eq p hd).symm.trans ((hP' e).eq p he))
    have h3 := hm d e p.1 hd.1 he.1 p.2 ⟨hd.2.1, hd.2.2.trans (min_le_right _ _)⟩
    have n1 := (hP d).ne p hd
    have n2 := (hP e).ne p he
    rcases hval d p hd with ⟨a1, c1⟩ | ⟨a1, c1⟩ <;> rcases hval e p he with ⟨a2, c2⟩ | ⟨a2, c2⟩ <;>
      rw [c1, c2]
    · exact h3.1 (a1.symm.trans a2)
    · exact (h2.resolve_left fun h => n2 ((h3.2 h.1).symm.trans (a1.symm.trans a2))).1
    · exact (h2.resolve_left fun h => n1 ((h3.2 h.1).trans (a2.symm.trans a1))).2
    · exact (h2.resolve_right fun h => (h1.resolve_right fun h' =>
        n2 (h'.2.symm.trans (a1.symm.trans a2))).elim fun h' _ => (hP' e).ne p he
          ((h3.1 h').symm.trans h.1)).2
  choose! d hd using fun z (hz : z ∈ Q) => mem_iUnion.1 (hQ ▸ hz)
  refine ⟨t, ht, fun p => c (d p.1) p, fun p hp => ?_, fun y hy s hs => ?_⟩
  · have hsub : Q ×ˢ Ioc (0 : ℝ) t ⊆ ⋃ d, A d ×ˢ Ioc (0 : ℝ) t := fun p' hp' =>
      mem_iUnion.2 ⟨d p'.1, hd _ hp'.1, hp'.2⟩
    refine ContinuousWithinAt.mono ?_ hsub
    rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro e
    by_cases hpe : p.1 ∈ A e
    · exact ((hc e p ⟨hpe, hp.2⟩).congr (fun p' hp' => hglue _ _ _ ⟨hd _ (hAQ e hp'.1), hp'.2⟩ hp')
        (hglue _ _ _ ⟨hd _ hp.1, hp.2⟩ ⟨hpe, hp.2⟩)).tendsto
    · have hnot : p ∉ closure (A e ×ˢ Ioc (0 : ℝ) t) := fun h' => by
        rw [closure_prod_eq, (hA e).closure_eq] at h'
        exact hpe h'.1
      rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hnot]
      exact tendsto_bot
  · have hp : (y, s) ∈ A (d y) ×ˢ Ioc 0 t := ⟨hd y hy, hs⟩
    rw [(hP' (d y)).eq (y, s) hp]
    rcases hval (d y) _ hp with h' | h'
    · exact h'.2 ▸ Sym2.mem_mk_left _ _
    · exact h'.2 ▸ Sym2.mem_mk_right _ _

/-- A continuous choice is carried back along a continuous map. -/
theorem HasSelection.comp {V' : Type*} [TopologicalSpace V'] {P : V → ℝ → Sym2 F}
    {P' : V' → ℝ → Sym2 F} {Q : Set V} {Q' : Set V'} {φ : V' → V} (h : HasSelection P Q)
    (hφ : ContinuousOn φ Q') (hm : MapsTo φ Q' Q) (he : ∀ y ∈ Q', P' y = P (φ y)) :
    HasSelection P' Q' := by
  obtain ⟨δ, hδ, a, ha, hmem⟩ := h
  exact ⟨δ, hδ, fun p => a (φ p.1, p.2),
    ha.comp ((hφ.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
      fun p hp => ⟨hm hp.1, hp.2⟩,
    fun y hy s hs => he y hy ▸ hmem (φ y) (hm hy) s hs⟩

end Selection

/-- Two different sides meet in common ends only. -/
theorem mem_inter_of_sides {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    {K : SimplicialComplex ℝ V} {d e : Finset V} (hd : d ∈ K.faces) (he : e ∈ K.faces)
    (h2 : d.card = 2) (h2' : e.card = 2) (hne : d ≠ e) {z : V}
    (hz : z ∈ convexHull ℝ (d : Set V)) (hz' : z ∈ convexHull ℝ (e : Set V)) : z ∈ d ∩ e := by
  have h := K.inter_subset_convexHull hd he ⟨hz, hz'⟩
  rw [← Finset.coe_inter] at h
  have hcard : (d ∩ e).card ≤ 1 := by
    by_contra hgt
    have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : d ∩ e ⊆ d) (by omega)
    exact hne (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h1) (by omega))
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (le_antisymm hcard
    (Finset.card_pos.2 (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨z, h⟩))))
  rw [hp, Finset.coe_singleton, convexHull_singleton] at h
  exact hp ▸ Finset.mem_singleton.2 h

namespace TriangleCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {J : Type*}
  {P : J → (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {c : J → (Fin k → ℝ) → ℝ}
  {v y : Fin k → ℝ} {t t' : Finset (Fin k → ℝ)} (TC : TriangleCharts ω X C f P S c)

/-- At a boundary vertex common to two triangles the first lifts agree for one system of pairs
when they do for another. -/
theorem eventually_fst_eq_iff (h : IsCutSurface X (regionAt X x₀) C f)
    (hP : ∀ j, ∀ z ∈ (C.boundary 2).space,
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z)
    (ht : t ∈ TC.triangles) (ht' : t' ∈ TC.triangles) (hv : v ∈ t) (hv' : v ∈ t')
    (hB : v ∈ (C.boundary 2).space) (i j : J) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (TC.chart t (TC.fst i t (v, s)) = TC.chart t' (TC.fst i t' (v, s)) ↔
      TC.chart t (TC.fst j t (v, s)) = TC.chart t' (TC.fst j t' (v, s))) := by
  classical
  obtain ⟨hf, h3⟩ := TC.mem_triangles.1 ht
  obtain ⟨hf', h3'⟩ := TC.mem_triangles.1 ht'
  have hc := TC.isChart t hf h3
  have hc' := TC.isChart t' hf' h3'
  have hN : v ∈ TC.domain t :=
    (TC.near t hf h3 t hf h3 ⟨v, hv, hv⟩).1 (subset_convexHull ℝ _ hv)
  have hN' : v ∈ TC.domain t' :=
    (TC.near t' hf' h3' t' hf' h3' ⟨v, hv', hv'⟩).1 (subset_convexHull ℝ _ hv')
  obtain ⟨η, hη, hmatch⟩ := hc.exists_sidesMatch hc' h hN hN' hB
  have key : ∀ l, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (TC.chart t (TC.fst l t (v, s)) = TC.chart t' (TC.fst l t' (v, s)) ↔ η = 1) := by
    intro l
    have hl := TC.lift t hf h3 ⟨v, hv, hB⟩ l
    obtain ⟨δ₀, hδ₀, hd⟩ := exists_not_isDiag_near (hP l v hB)
    obtain ⟨δ, hδ, hlab⟩ := hc.exists_labels hc' h hl (TC.lift t' hf' h3' ⟨v, hv', hB⟩ l)
      (hc.mem_nhds v hN) (hc'.mem_nhds v hN') hN hN' hB (eq_or_eq_neg_of_abs_eq hη) hmatch hδ₀ hd
    filter_upwards [Ioc_mem_nhdsGT hδ, Ioc_mem_nhdsGT hl.pos, Ioc_mem_nhdsGT hδ₀]
      with s hs hsl hs₀
    have hne : TC.chart t (TC.fst l t (v, s)) ≠ TC.chart t (TC.snd l t (v, s)) := fun e =>
      mem_of_mem_nhdsWithin (hc.subset hN) hd s hs₀ <| by
        rw [hl.eq v hN s hsl]
        exact Sym2.mk_isDiag_iff.2 e
    rcases hlab s hs with ⟨e, e1, -⟩ | ⟨e, e1, -⟩
    · simp [e, e1]
    · simp only [e, e1, hne, false_iff]
      norm_num
  filter_upwards [key i, key j] with s h1 h2
  rw [h1, h2]

include TC in
/-- Over a circle of the boundary a continuous choice for one system of pairs gives one for
another. -/
theorem hasSelection (h : IsCutSurface X (regionAt X x₀) C f)
    (hP : ∀ j, ∀ z ∈ (C.boundary 2).space,
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z) (i j : J)
    (hs : HasSelection (P i) (connectedComponentIn (C.boundary 2).space y)) :
    HasSelection (P j) (connectedComponentIn (C.boundary 2).space y) := by
  classical
  set B := (C.boundary 2).space
  set Q := connectedComponentIn B y
  let D := {d : boundarySides TC.isSurface //
    convexHull ℝ ((d : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) ⊆ Q}
  let A : D → Set (Fin k → ℝ) := fun d => convexHull ℝ ((d.1 : Finset (Fin k → ℝ)) : Set _)
  have hQB : Q ⊆ B := connectedComponentIn_subset _ _
  have hside : ∀ d : D, ((d.1 : Finset (Fin k → ℝ)) ∈ (TC.K.boundary 2).faces) ∧
      (d.1 : Finset (Fin k → ℝ)).card = 2 := fun d => mem_boundarySides.1 d.1.2
  -- the triangle at a side
  have hex : ∀ d : D, ∃ t ∈ TC.triangles, (d.1 : Finset (Fin k → ℝ)) ⊆ t := fun d => by
    obtain ⟨⟨-, u, hu, heu, hu2, huniq⟩, he2⟩ := hside d
    obtain ⟨w, ⟨hw, hew, hw3⟩, -⟩ := huniq
    exact ⟨w, TC.mem_triangles.2 ⟨hw, hw3⟩, heu.trans hew⟩
  choose t ht hdt using hex
  have hvB : ∀ d : D, ∀ v ∈ (d.1 : Finset (Fin k → ℝ)), v ∈ B := fun d v hv =>
    hQB (d.2 (subset_convexHull ℝ _ hv))
  have htB : ∀ d : D, ∃ v ∈ t d, v ∈ B := fun d => by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (lt_of_lt_of_eq two_pos (hside d).2.symm)
    exact ⟨v, hdt d hv, hvB d v hv⟩
  choose ε hε hα hβ heq using fun (l : J) (d : D) => TC.exists_lift_manifold (ht d) (htB d) l
  have hAt : ∀ d, A d ⊆ convexHull ℝ ((t d : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := fun d =>
    convexHull_mono (Finset.coe_subset.2 (hdt d))
  have hAc : ∀ d, IsClosed (A d) := fun d =>
    ((d.1 : Finset (Fin k → ℝ)).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hBc : IsCompact B := h.isCompact_space.of_isClosed_subset (isClosed_boundary h)
    fun z hz => IsCutSurface.boundary_subset hz
  have hdiag := fun l => eventually_not_isDiag hBc (fun z hz => IsCutSurface.boundary_subset hz)
    (hP l)
  -- a common time
  obtain ⟨τ, hτ, hτs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_all.2 fun d : D => Eventually.and (Ioc_mem_nhdsGT (hε i d))
      (Ioc_mem_nhdsGT (hε j d))).and (((hdiag i).and (hdiag j)).and
        (eventually_all.2 fun d : D => eventually_all.2 fun e : D =>
          ((d.1 : Finset (Fin k → ℝ)) ∩ e.1).eventually_all.2 fun v hv =>
            TC.eventually_fst_eq_iff h hP (ht d) (ht e) (hdt d (Finset.mem_inter.1 hv).1)
              (hdt e (Finset.mem_inter.1 hv).2) (hvB d v (Finset.mem_inter.1 hv).1) i j)))
  have hlift : ∀ l, (∀ d, ∀ s ∈ Ioc 0 τ, s ∈ Ioc 0 (ε l d)) →
      (∀ s ∈ Ioc 0 τ, ∀ z ∈ B, ¬(P l z s).IsDiag) → ∀ d,
        IsLiftedOn (P l) (A d) τ (TC.chart (t d) ∘ TC.fst l (t d))
          (TC.chart (t d) ∘ TC.snd l (t d)) := fun l hl hd d => by
    have hsub : A d ×ˢ Ioc 0 τ ⊆ convexHull ℝ ((t d : Finset (Fin k → ℝ)) : Set _) ×ˢ
        Ioc 0 (ε l d) := prod_mono (hAt d) (hl d)
    have he : ∀ p ∈ A d ×ˢ Ioc 0 τ, P l p.1 p.2 = s((TC.chart (t d) ∘ TC.fst l (t d)) p,
        (TC.chart (t d) ∘ TC.snd l (t d)) p) := fun p hp =>
      heq l d p.1 (hsub hp).1 p.2 (hsub hp).2
    exact ⟨(hα l d).mono hsub, (hβ l d).mono hsub, he, fun p hp e =>
      hd p.2 hp.2 p.1 (hQB (d.2 hp.1)) (he p hp ▸ Sym2.mk_isDiag_iff.2 e)⟩
  refine hs.of_matched hAc (fun d => (convex_convexHull ℝ _).isPreconnected) ?_ hτ
    (hlift i (fun d s hs => ((hτs hs).1 d).1) fun s hs => (hτs hs).2.1.1)
    (hlift j (fun d s hs => ((hτs hs).1 d).2) fun s hs => (hτs hs).2.1.2) fun d e z hz hz' s hs => ?_
  · refine subset_antisymm (fun z hz => ?_) (iUnion_subset fun d => d.2)
    obtain ⟨r, ⟨-, u, hu, hru, hu2, huniq⟩, hzr⟩ :=
      mem_space_iff.1 (TC.boundary_eq ▸ hQB hz : z ∈ (TC.K.boundary 2).space)
    have hus : u ∈ boundarySides TC.isSurface :=
      mem_boundarySides.2 ⟨⟨hu, u, hu, subset_rfl, hu2, huniq⟩, hu2⟩
    have hzu : z ∈ convexHull ℝ (u : Set (Fin k → ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 hru) hzr
    refine mem_iUnion.2 ⟨⟨⟨u, hus⟩, ?_⟩, hzu⟩
    show _ ⊆ connectedComponentIn B y
    rw [connectedComponentIn_eq hz]
    exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hzu fun w hw =>
      TC.boundary_eq.subset (mem_space_iff.2 ⟨u, (mem_boundarySides.1 hus).1, hw⟩)
  · rcases eq_or_ne d e with rfl | hne
    · simp
    · exact (hτs hs).2.2 d e z (mem_inter_of_sides (hside d).1.1 (hside e).1.1 (hside d).2
        (hside e).2 (fun e' => hne (Subtype.ext (Subtype.ext e'))) hz hz')

end TriangleCharts

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E} {x₀ : E}

section Over

variable {L L' : RegionLineField ω X D} {φ : (Fin L.ambientDim → ℝ) → Fin L'.ambientDim → ℝ}
  {ψ : (Fin L'.ambientDim → ℝ) → Fin L.ambientDim → ℝ}

/-- Circles of the boundary are carried to circles of the boundary. -/
theorem IsOver.image_component (h : IsOver L L' φ ψ) {y : Fin L.ambientDim → ℝ}
    (hy : y ∈ (L.surface.boundary 2).space) :
    φ '' connectedComponentIn (L.surface.boundary 2).space y =
      connectedComponentIn (L'.surface.boundary 2).space (φ y) := by
  have hB : (L.surface.boundary 2).space ⊆ L.surface.space := fun z hz =>
    IsCutSurface.boundary_subset hz
  have hB' : (L'.surface.boundary 2).space ⊆ L'.surface.space := fun z hz =>
    IsCutSurface.boundary_subset hz
  have hm : MapsTo φ (L.surface.boundary 2).space (L'.surface.boundary 2).space := fun z hz =>
    (h.boundary z (hB hz)).1 hz
  have hm' : MapsTo ψ (L'.surface.boundary 2).space (L.surface.boundary 2).space := fun z hz =>
    (h.boundary _ (h.mapsTo_inv (hB' hz))).2 (by rwa [h.invOn.2 (hB' hz)])
  have hsub := connectedComponentIn_subset (L.surface.boundary 2).space y
  have hsub' := connectedComponentIn_subset (L'.surface.boundary 2).space (φ y)
  refine subset_antisymm ?_ fun z hz => ⟨ψ z, ?_, h.invOn.2 (hB' (hsub' hz))⟩
  · exact (isPreconnected_connectedComponentIn.image φ
      (h.cont.mono (hsub.trans hB))).subset_connectedComponentIn
        (mem_image_of_mem φ (mem_connectedComponentIn hy)) (hm.mono_left hsub).image_subset
  · exact (isPreconnected_connectedComponentIn.image ψ
      (h.cont_inv.mono (hsub'.trans hB'))).subset_connectedComponentIn
        ⟨φ y, mem_connectedComponentIn (hm hy), h.invOn.1 (hB hy)⟩
        (hm'.mono_left hsub').image_subset (mem_image_of_mem ψ hz)

/-- A line field carried to another surface has as many Möbius circles. -/
theorem mobiusCount_pullBack (h : IsOver L L' φ ψ) :
    (pullBack h).mobiusCount = L'.mobiusCount := by
  have hsub : ∀ y, connectedComponentIn (L.surface.boundary 2).space y ⊆ L.surface.space :=
    fun y z hz => IsCutSurface.boundary_subset (connectedComponentIn_subset _ _ hz)
  refine Set.ncard_congr (fun K _ => φ '' K) ?_ ?_ ?_
  · rintro _ ⟨⟨y, hy, rfl⟩, hK⟩
    refine ⟨⟨φ y, (h.boundary y (IsCutSurface.boundary_subset hy)).1 hy, h.image_component hy⟩,
      fun hs => hK ?_⟩
    exact HasSelection.comp hs (h.cont.mono (hsub y)) (mapsTo_image φ _) fun _ _ => rfl
  · rintro _ _ ⟨⟨y, hy, rfl⟩, -⟩ ⟨⟨z, hz, rfl⟩, -⟩ he
    exact (h.bijOn.injOn.image_eq_image_iff (hsub y) (hsub z)).1 he
  · rintro _ ⟨⟨y, hy, rfl⟩, hK⟩
    have hyC : y ∈ L'.surface.space := IsCutSurface.boundary_subset hy
    have hyB : ψ y ∈ (L.surface.boundary 2).space :=
      (h.boundary _ (h.mapsTo_inv hyC)).2 (by rwa [h.invOn.2 hyC])
    have he := h.image_component hyB
    rw [h.invOn.2 hyC] at he
    refine ⟨_, ⟨⟨ψ y, hyB, rfl⟩, fun hs => hK ?_⟩, he⟩
    rw [← he]
    refine HasSelection.comp hs (h.cont_inv.mono ((h.mapsTo.mono_left (hsub _)).image_subset)) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rwa [h.invOn.1 (hsub _ hz)]
    · rintro _ ⟨z, hz, rfl⟩
      show _ = L'.pair (φ (ψ (φ z)))
      rw [h.invOn.1 (hsub _ hz)]

end Over

/-- Two line fields given on one cut-open surface have a continuous choice over the same circles of
the boundary. -/
theorem hasSelection_iff (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) {k : ℕ} {C : SimplicialComplex ℝ (Fin k → ℝ)}
    {f : (Fin k → ℝ) → E} (h : IsCutSurface X (regionAt X x₀) C f)
    {P₁ P₂ : (Fin k → ℝ) → ℝ → Sym2 E} {S₁ S₂ : Finset (Fin k → ℝ)} {i₁ i₂ : (Fin k → ℝ) → ℝ}
    (hS₁ : ↑S₁ ⊆ C.space \ (C.boundary 2).space) (hS₂ : ↑S₂ ⊆ C.space \ (C.boundary 2).space)
    (hP₁ : ∀ z ∈ C.space, z ∉ S₁ →
      IsPushOffAt W.space X C.space (C.boundary 2).space f P₁ z)
    (hP₂ : ∀ z ∈ C.space, z ∉ S₂ →
      IsPushOffAt W.space X C.space (C.boundary 2).space f P₂ z)
    (hi₁ : ∀ z ∈ S₁, HasIndexAt ω X C.space (C.boundary 2).space f P₁ S₁ z (i₁ z))
    (hi₂ : ∀ z ∈ S₂, HasIndexAt ω X C.space (C.boundary 2).space f P₂ S₂ z (i₂ z))
    (y : Fin k → ℝ) :
    HasSelection P₁ (connectedComponentIn (C.boundary 2).space y) ↔
      HasSelection P₂ (connectedComponentIn (C.boundary 2).space y) := by
  classical
  let P : Bool → (Fin k → ℝ) → ℝ → Sym2 E := fun j => if j then P₁ else P₂
  have hP : ∀ j, ∀ z ∈ C.space, z ∉ S₁ ∪ S₂ →
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z := by
    intro j z hz hzS
    rw [Finset.mem_union, not_or] at hzS
    cases j
    exacts [hP₂ z hz hzS.2, hP₁ z hz hzS.1]
  have hS : ↑(S₁ ∪ S₂) ⊆ C.space \ (C.boundary 2).space := by simpa using And.intro hS₁ hS₂
  obtain ⟨TC⟩ := exists_triangleCharts (P := P) (ω := ω) (c := fun j x =>
    if j then (if x ∈ S₁ then i₁ x else 0) else if x ∈ S₂ then i₂ x else 0)
    hW hX h hS hP fun j x hx => by
      cases j
      · exact hasExponentAt_ite h hP₂ hi₂ (hS hx).2
      · exact hasExponentAt_ite h hP₁ hi₁ (hS hx).2
  have hB : ∀ j, ∀ z ∈ (C.boundary 2).space,
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z :=
    fun j z hz => hP j z (IsCutSurface.boundary_subset hz) fun hzS => (hS hzS).2 hz
  exact ⟨TC.hasSelection h hB true false, TC.hasSelection h hB false true⟩

/-- **The Möbius circles do not depend on the line field.** -/
theorem mobiusCount_eq (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (L L' : RegionLineField ω X (regionAt X x₀)) :
    L.mobiusCount = L'.mobiusCount := by
  obtain ⟨φ, ψ, ho⟩ := exists_over regionAt_subset L L'
  rw [← mobiusCount_pullBack ho]
  refine congrArg Set.ncard (Set.ext fun K => and_congr_right fun ⟨y, _, hK⟩ => not_congr ?_)
  rw [hK]
  exact hasSelection_iff hW hX (isCutSurface L) L.singular_interior (pullBack ho).singular_interior
    L.isPushOffAt (pullBack ho).isPushOffAt L.hasIndexAt (pullBack ho).hasIndexAt y

end FurtherTheory.RegionGleam

end
