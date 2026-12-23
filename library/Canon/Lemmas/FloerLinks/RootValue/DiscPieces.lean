/-
The facets of a piece of discs between webs of thickness one.
-/
import Canon.Lemmas.FloerLinks.OneLine.Walls
import Canon.Lemmas.FloerLinks.RootValue.Entries
import Canon.Lemmas.FloerLinks.RootValue.NoBinding

/-!
# Pieces of discs have thickness one

A foam that realises a piece of discs between webs of thickness one has no binding, and a facet
without a triangle outside or at an end would be a closed surface in a disc.  So every facet
reaches an end and has thickness one.  If moreover every segment of the lower web is linked along
the web to one outside the disc, whose wall reaches the same segment above, every facet reaches
the top.

## Main results

* `FloerLinks.RootValue.reachesEnds_of_discs`, `FloerLinks.RootValue.thickness_of_discs`.
* `FloerLinks.RootValue.exists_topSide_of_discs`: every facet reaches the top.
-/

open GlFoam GlFoam.Triangulation FoamCat FloerLinks.Trace Set

namespace FloerLinks.RootValue

variable {Γ Γ' : PlaneWeb} {N : ℕ} {U : Set (ℝ × ℝ)} {P : LocalTerm N} {W : FoamBetween Γ Γ'}

/-- A realised piece has walls outside. -/
theorem hasWalls_of_isRealizedBy (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hW : P.IsRealizedBy U W) : OneLine.HasWalls U W :=
  ⟨hU.convex, hUc, hW.2.1, hW.2.2.1⟩

/-- A triangle that leaves the disc lies in the facet over a segment below. -/
theorem exists_bottomSide_of_out (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hW : P.IsRealizedBy U W) {t : Fin W.numTriangles} (ht : ∃ i, (W.vertex t i).1 ∉ U) :
    ∃ e, (∃ s ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U) ∧
      W.toFoam.facet t = W.toFoam.facet (W.bottomSide e).1 := by
  have hwalls := hasWalls_of_isRealizedBy hU hUc hW
  obtain ⟨y, hy, hv, e, q, rfl, hq, hout⟩ := closure_nonempty_iff.1
    ⟨_, OneLine.mem_closure_wallPoints hwalls hU ht (subset_convexHull ℝ _ (mem_range_self 0))⟩
  exact ⟨e, ⟨q.1, hq.1, hout⟩, OneLine.facet_eq_bottomSide hwalls hq hout hv hy⟩

/-- **Every facet reaches an end.** -/
theorem reachesEnds_of_discs (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hP : ∀ x ∈ P.support,
      Nonempty (connectedComponentIn P.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hW : P.IsRealizedBy U W) (hΓ : ∀ e, Γ.thickness e = 1) : ReachesEnds W := by
  classical
  intro g
  obtain ⟨t₀, rfl⟩ := Quot.exists_rep g
  by_contra hno
  push Not at hno
  obtain ⟨hb, ht⟩ := hno
  have h := IsSpatial.of_isEmbedded W.embedded
  -- the triangles of the facet are inside and off both planes
  have hin : ∀ t, W.toFoam.facet t = W.toFoam.facet t₀ → ∀ i, (W.vertex t i).1 ∈ U := fun t e i =>
    by_contra fun hi => by
      obtain ⟨e', -, he'⟩ := exists_bottomSide_of_out hU hUc hW ⟨i, hi⟩
      exact hb e' (he'.symm.trans e)
  have hplanes : ∀ t, W.toFoam.facet t = W.toFoam.facet t₀ →
      ∀ k, (W.vertex t k).2 ≠ 0 ∧ (W.vertex t k).2 ≠ 1 := fun t e k => ⟨fun hk => by
      obtain ⟨e', -, he'⟩ := W.exists_segment_of_bottom t k hk
      exact hb e' (he'.symm.trans e), fun hk => by
      obtain ⟨e', -, he'⟩ := W.exists_segment_of_top t k hk
      exact ht e' (he'.symm.trans e)⟩
  have hhull : ∀ t, W.toFoam.facet t = W.toFoam.facet t₀ →
      convexHull ℝ (range (W.vertex t)) ⊆ P.support := fun t e => hull_subset_support hW (hin t e)
  set x := W.vertex t₀ 0
  have hx : x ∈ P.support := hhull t₀ rfl (subset_convexHull ℝ _ (mem_range_self 0))
  obtain ⟨φ, hφc, hφi⟩ := exists_planeMap hP hx
  set C := connectedComponentIn P.support x with hC
  let A := Finset.univ.filter fun t => W.toFoam.facet t = W.toFoam.facet t₀ ∧
    convexHull ℝ (range (W.vertex t)) ⊆ C
  have hmem : ∀ t, W.toFoam.facet t = W.toFoam.facet t₀ →
      ∀ y ∈ convexHull ℝ (range (W.vertex t)), y ∈ C → convexHull ℝ (range (W.vertex t)) ⊆ C :=
    fun t e y hy hyC => by
      rw [hC, connectedComponentIn_eq hyC]
      exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hy (hhull t e)
  have ht₀ : t₀ ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hmem t₀ rfl x
    (subset_convexHull ℝ _ (mem_range_self 0)) (mem_connectedComponentIn hx)⟩
  have hsub : (⋃ t ∈ A, convexHull ℝ (range (W.vertex t))) ⊆ C :=
    iUnion₂_subset fun t ht => (Finset.mem_filter.1 ht).2.2
  refine false_of_closed_sheets h A ⟨t₀, ht₀⟩ (fun t htA k => ?_) (hφc.mono hsub) (hφi.mono hsub)
  obtain ⟨-, hte, htC⟩ := Finset.mem_filter.1 htA
  have hk : (t, k) ∈ sidesAlong W.vertex (t, k) := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hnb : ¬ IsBoundary W.vertex (t, k) := fun hb' => by
    rcases W.boundary_mem_planes _ hb' with ⟨a, -⟩ | ⟨a, -⟩
    exacts [(hplanes t hte k).1 a, (hplanes t hte k).2 a]
  have hreg : Triangulation.IsRegular W.vertex (t, k) := by
    have h1 := not_isBinding_of_discs hU hP hW hΓ (t, k)
    have h2 := W.sides_le (t, k)
    have h3 : 0 < (sidesAlong W.vertex (t, k)).card := Finset.card_pos.2 ⟨_, hk⟩
    unfold Triangulation.IsRegular IsBinding IsBoundary at *
    omega
  obtain ⟨s, hs, hne⟩ := Finset.exists_mem_ne (show 1 < (sidesAlong W.vertex (t, k)).card by
    rw [hreg]; norm_num) (t, k)
  have hedge := (Finset.mem_filter.1 hs).2
  refine ⟨s, hs, hne, ?_⟩
  have hts : t ≠ s.1 := fun e => hne (h.side_ext (s := (t, k)) hedge e.symm)
  have hfac : W.toFoam.facet s.1 = W.toFoam.facet t₀ := by
    rw [← hte]
    exact (Quot.sound ⟨hts, k, s.2, hedge.symm, hreg⟩).symm
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hfac, ?_⟩
  have hts' : W.vertex t k ∈ range (W.vertex s.1) := by
    rcases Sym2.eq_iff.1 hedge with ⟨a, -⟩ | ⟨-, a⟩
    exacts [⟨_, a⟩, ⟨_, a⟩]
  exact hmem _ hfac _ (subset_convexHull ℝ _ hts') (htC (subset_convexHull ℝ _ (mem_range_self k)))

/-- **Thickness one.** -/
theorem thickness_of_discs (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hP : ∀ x ∈ P.support,
      Nonempty (connectedComponentIn P.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hW : P.IsRealizedBy U W) (hΓ : ∀ e, Γ.thickness e = 1) (hΓ' : ∀ e, Γ'.thickness e = 1)
    (g : Facet W.vertex) : W.thickness g = 1 := by
  rcases reachesEnds_of_discs hU hUc hP hW hΓ g with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact (W.bottomSide_spec e).2.2.trans (hΓ e)
  · exact (W.topSide_spec e).2.2.trans (hΓ' e)

/-- Segments of the lower web with a common end carry one facet. -/
theorem facet_bottomSide_eq (hno : ∀ s, ¬ IsBinding W.vertex s) {e e' : Fin Γ.numEdges}
    {p : ℝ × ℝ} (he : Γ.tail e = p ∨ Γ.head e = p) (he' : Γ.tail e' = p ∨ Γ.head e' = p) :
    W.toFoam.facet (W.bottomSide e).1 = W.toFoam.facet (W.bottomSide e').1 := by
  classical
  obtain ⟨ε, hε, fan, hfan, hcov⟩ := W.lower_collar
  choose _hth r hr using hfan
  have hbot : ∀ e, W.toFoam.facet (fan (e, 0)) = W.toFoam.facet (W.bottomSide e).1 := by
    intro e
    have e₀ := hr e 0 0
    have e₁ := hr e 0 1
    rw [zero_add] at e₀
    rw [add_comm] at e₁
    have ht : tail W.vertex (fan (e, 0), r e 0) = (Γ.head e, 0) := e₀
    have hh : head W.vertex (fan (e, 0), r e 0) = (Γ.tail e, 0) := e₁
    obtain ⟨e', he'⟩ := (FoamBetween.exists_bottomSide W).choose_spec.2.1 (fan (e, 0), r e 0)
      (by rw [ht]) (by rw [hh])
    obtain rfl : e' = e := Γ.eq_of_ends (by
      have h₁ := (W.bottomSide_spec e').1
      have h₂ := (W.bottomSide_spec e').2.1
      rw [show W.bottomSide e' = (fan (e, 0), r e 0) from he'.symm, ht] at h₁
      rw [show W.bottomSide e' = (fan (e, 0), r e 0) from he'.symm, hh] at h₂
      simp only [Prod.mk.injEq, and_true] at h₁ h₂
      rw [h₁, h₂])
    exact congrArg W.toFoam.facet (congrArg Prod.fst he')
  -- the upright triangle of a segment over the point
  have side : ∀ e, Γ.tail e = p ∨ Γ.head e = p → ∃ s : Fin W.numTriangles × Fin 3,
      edge W.vertex s = s(((p, 0) : (ℝ × ℝ) × ℝ), (p, ε)) ∧
        W.toFoam.facet s.1 = W.toFoam.facet (W.bottomSide e).1 := by
    intro e h
    have adj := facet_collar_side (F := W.toFoam) (a := Γ.head) (b := Γ.tail)
      (fun _ => Sym2.eq_swap) (ne_of_lt hε.1) fan r hr hcov e p
    rcases h with h | h
    · refine ⟨(fan (e, 1), r e 1), ?_, (adj 1 (Or.inl ⟨rfl, h.symm⟩)).trans (hbot e)⟩
      have e₀ := hr e 1 0
      have e₁ := hr e 1 1
      rw [zero_add] at e₀
      rw [add_comm] at e₁
      simp only [edge, tail, head, e₀, e₁]
      simp [collarFan, h]
    · refine ⟨(fan (e, 3), r e 3), ?_, (adj 3 (Or.inr ⟨rfl, h.symm⟩)).trans (hbot e)⟩
      have e₀ := hr e 3 0
      have e₁ := hr e 3 1
      rw [zero_add] at e₀
      rw [add_comm] at e₁
      simp only [edge, tail, head, e₀, e₁]
      simp [collarFan, h, Sym2.eq_swap]
  obtain ⟨s, hs, hsf⟩ := side e he
  obtain ⟨s', hs', hsf'⟩ := side e' he'
  rw [← hsf, ← hsf']
  rcases eq_or_ne s.1 s'.1 with h | h
  · rw [h]
  refine Quot.sound ⟨h, s.2, s'.2, hs.trans hs'.symm,
    (?_ : Triangulation.IsRegular W.vertex s)⟩
  have h2 : 2 ≤ (sidesAlong W.vertex s).card := Finset.one_lt_card.2
    ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, s',
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'.trans hs.symm⟩, fun e => h (congrArg Prod.fst e)⟩
  have h3 := W.sides_le s
  have h4 := hno s
  unfold Triangulation.IsRegular IsBinding at *
  omega

/-- A wall over a segment outside reaches the same segment above. -/
theorem facet_bottomSide_eq_topSide (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hW : P.IsRealizedBy U W) {e : Fin Γ.numEdges} {e₁ : Fin Γ'.numEdges}
    (ht : Γ'.tail e₁ = Γ.tail e) (hh : Γ'.head e₁ = Γ.head e) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hout : AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U) :
    W.toFoam.facet (W.bottomSide e).1 = W.toFoam.facet (W.topSide e₁).1 := by
  have hwalls := hasWalls_of_isRealizedBy hU hUc hW
  have hfin : {z : ℝ | OneLine.wallPoint (Γ.tail e) (Γ.head e) (s, z) ∈
      range fun p : Fin W.numTriangles × Fin 3 => W.vertex p.1 p.2}.Finite :=
    (Set.finite_range _).preimage (f := fun z => OneLine.wallPoint (Γ.tail e) (Γ.head e) (s, z))
      fun z _ z' _ h => (Prod.ext_iff.1 h).2
  obtain ⟨z, hz, hzv⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff hfin).nonempty
  have hmem : OneLine.wallPoint (Γ.tail e) (Γ.head e) (s, z) ∈ foamSupport W := hW.2.2.1
    ⟨⟨mem_iUnion.2 ⟨e, by rw [segment_eq_image_lineMap]; exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩,
      hout⟩, Ioo_subset_Icc_self hz⟩
  obtain ⟨t, htm⟩ := mem_iUnion.1 hmem
  have hv : ∀ u k, OneLine.wallPoint (Γ.tail e) (Γ.head e) (s, z) ≠ W.vertex u k :=
    fun u k h => hzv ⟨(u, k), h.symm⟩
  exact (OneLine.facet_eq_bottomSide hwalls (q := (s, z)) ⟨hs, hz⟩ hout hv htm).symm.trans
    (OneLine.facet_eq_topSide hwalls ht hh (q := (s, z)) ⟨hs, hz⟩ hout hv htm)

/-- Two segments follow each other. -/
def Follows (Γ : PlaneWeb) (e e' : Fin Γ.numEdges) : Prop :=
  Γ.head e = Γ.tail e' ∨ Γ.head e' = Γ.tail e

/-- **Every facet reaches the top**, if each segment below is linked to one outside the disc and
those outside are segments above as well. -/
theorem exists_topSide_of_discs (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hP : ∀ x ∈ P.support,
      Nonempty (connectedComponentIn P.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hW : P.IsRealizedBy U W) (hΓ : ∀ e, Γ.thickness e = 1)
    (hsame : ∀ e, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) →
      ∃ e₁, Γ'.tail e₁ = Γ.tail e ∧ Γ'.head e₁ = Γ.head e)
    (hlink : ∀ e, ∃ e', Relation.ReflTransGen (Follows Γ) e e' ∧
      (Γ.tail e' ∉ U ∨ Γ.head e' ∉ U))
    (g : Facet W.vertex) : ∃ e, W.toFoam.facet (W.topSide e).1 = g := by
  rcases reachesEnds_of_discs hU hUc hP hW hΓ g with ⟨e, rfl⟩ | h
  swap
  · exact h
  obtain ⟨e', hpath, hout⟩ := hlink e
  have key : ∀ {b}, Relation.ReflTransGen (Follows Γ) e b →
      W.toFoam.facet (W.bottomSide e).1 = W.toFoam.facet (W.bottomSide b).1 := fun hb => by
    induction hb with
    | refl => rfl
    | tail _ hstep ih =>
      refine ih.trans ?_
      rcases hstep with h | h
      · exact facet_bottomSide_eq (not_isBinding_of_discs hU hP hW hΓ) (Or.inr rfl) (Or.inl h.symm)
      · exact facet_bottomSide_eq (not_isBinding_of_discs hU hP hW hΓ) (Or.inl rfl) (Or.inr h)
  have hfac := key hpath
  obtain ⟨e₁, ht, hh⟩ := hsame e' hout
  -- a point of the segment off the disc
  have hopen : IsOpen {s : ℝ | AffineMap.lineMap (Γ.tail e') (Γ.head e') s ∉ U} :=
    hUc.isOpen_compl.preimage AffineMap.lineMap_continuous
  obtain ⟨s, hs, hsU⟩ : ∃ s ∈ Ioo (0 : ℝ) 1,
      AffineMap.lineMap (Γ.tail e') (Γ.head e') s ∉ U := by
    obtain ⟨c, hc, hcU⟩ : ∃ c ∈ closure (Ioo (0 : ℝ) 1),
        AffineMap.lineMap (Γ.tail e') (Γ.head e') c ∉ U := by
      rw [closure_Ioo zero_ne_one]
      rcases hout with h | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using h⟩
    obtain ⟨s, h₁, h₂⟩ := mem_closure_iff.1 hc _ hopen hcU
    exact ⟨s, h₂, h₁⟩
  exact ⟨e₁, (hfac.trans (facet_bottomSide_eq_topSide hU hUc hW ht hh hs hsU)).symm⟩

end FloerLinks.RootValue
