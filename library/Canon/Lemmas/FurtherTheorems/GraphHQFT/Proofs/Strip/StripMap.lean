/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Isotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Corners
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetMap

/-!
# Other coordinates on the sheets of a ribbon graph

The triangles of the sheets are moved by bijections of the strips that agree along the middles of
the arcs and of the coupons.  There is an isotopy of the sheets from the old triangles to the new
ones.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.region`: the exterior of a ribbon graph as a region.
* `FurtherTheory.GraphHQFT.RibbonGraph.StripMap`: bijections of the strips.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.StripMap.nonempty_rimIsotopy_of_boundary`: the isotopy, if
  the bijections are fixed where arcs end on the boundary of the manifold.
* `FurtherTheory.GraphHQFT.RibbonGraph.StripMap.nonempty_rimIsotopy`: for a graph without free ends.
-/

open Set Function RibbonGraphB
open FurtherTheorems.GraphHQFT (Region)
open FieldTheoryResults.CutOpen (edge edge_mem)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff unitInterval

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) {X : Type v'} [TopologicalSpace X] {x : X}

/-- **The exterior of a ribbon graph as a region** with triangles. -/
def region (g : C(↥Γ.supportᶜ, X)) (η : ∀ q, Path (g q) x) {ι : Type}
    (tri : ι → C(stdSimplex ℝ (Fin 3), W.W)) : Region X x where
  around := W
  carrier := Γ.exterior
  graph := Γ.support
  map := g
  path := η
  Index := ι
  face := tri

/-- **Bijections of the strips** in their coordinates, which keep the corners and agree where strips
meet. -/
structure StripMap where
  /-- The bijection of the strip between the middle of an arc and the middle of a coupon. -/
  map : Fin Γ.arcs × Bool → ℝ × ℝ → ℝ × ℝ
  continuousOn : ∀ h, ContinuousOn (map h) stripBox
  bijOn : ∀ h, BijOn (map h) stripBox stripBox
  map_corner : ∀ h (s z : Bool), map h (level s, outward z) = (level s, outward z)
  block_eq : ∀ a b : Γ.Flank, ∀ p ∈ stripBox, ∀ q ∈ stripBox,
    block a (p.1, 0, p.2) = block b (q.1, 0, q.2) →
      block a ((map a.1 p).1, 0, (map a.1 p).2) = block b ((map b.1 q).1, 0, (map b.1 q).2)

variable {Γ}

theorem outward_mem (b : Bool) : outward b ∈ Icc (-1 : ℝ) 1 := by
  cases b <;> norm_num [outward]

/-- The moved triangles of the sheets. -/
def StripMap.face (A : Γ.StripMap) (ρ : Γ.Flank → Bool) (a : Γ.Flank × Bool) :
    C(stdSimplex ℝ (Fin 3), W.W) where
  toFun q := sheet a.1 (A.map a.1.1 (∑ i, q i • corner (ρ a.1) a.2 i))
  continuous_toFun := ((continuousOn_sheet a.1).comp (A.continuousOn _)
    (A.bijOn _).mapsTo).comp_continuous (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) fun q =>
        ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
          fun i _ => corner_mem _ _ i

/-- The isotopies of the strips.  A side of a strip that the bijection fixes stays fixed. -/
theorem StripMap.exists_isotopy (A : Γ.StripMap) :
    ∃ F : Fin Γ.arcs × Bool → I → ℝ × ℝ → ℝ × ℝ,
      (∀ h, Continuous fun p : I × ℝ × ℝ => F h p.1 p.2) ∧ (∀ u, Γ.KeepsStrips fun h => F h u) ∧
        (∀ h p, F h 0 p = p) ∧ (∀ h, EqOn (F h 1) (A.map h) stripBox) ∧
          ∀ h e, (∀ ζ ∈ Icc (-1 : ℝ) 1, A.map h (level e, ζ) = (level e, ζ)) →
            ∀ u, ∀ ζ ∈ Icc (-1 : ℝ) 1, F h u (level e, ζ) = (level e, ζ) := by
  choose F hc hb h₀ h₁ hl using fun h => exists_stripIsotopy (A.continuousOn h) (A.bijOn h)
    (A.map_corner h)
  refine ⟨F, hc, fun u => ⟨fun h => ((hc h).comp (Continuous.prodMk_right u)).continuousOn,
    fun h => hb h u, fun h e z => ?_, fun a b e he ζ hζ => ?_⟩, h₀, h₁, fun h e he u ζ hζ => ?_⟩
  · rw [hl h u e _ (outward_mem z), A.map_corner, sub_self, mul_zero, add_zero]
  · have hm : (level e, ζ) ∈ stripBox := ⟨level_mem _, hζ⟩
    have h₂ := A.block_eq a b _ hm _ hm (he ζ hζ)
    have h₃ := (block_eq_block (mem_box_of_mem_stripBox ((A.bijOn a.1).mapsTo hm))
      (mem_box_of_mem_stripBox ((A.bijOn b.1).mapsTo hm)) h₂).1
    rw [hl a.1 u e ζ hζ, hl b.1 u e ζ hζ, (Prod.ext_iff.1 h₃).2]
  · rw [hl h u e ζ hζ, he ζ hζ, sub_self, mul_zero, add_zero]

/-- The corners of the triangles of a strip. -/
theorem vertex_sum_corner (rises near : Bool) (i : Fin 3) :
    ∑ j, stdSimplex.vertex (S := ℝ) i j • corner rises near j = corner rises near i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The corners of the sheets are not on the graph. -/
theorem sheet_corner_notMem (a : Γ.Flank) (e z : Bool) :
    sheet a (level e, outward z) ∉ Γ.support := by
  have hz : outward z ≠ 0 := by cases z <;> norm_num [outward]
  have hm : ((0, outward z) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨by norm_num, outward_mem z⟩
  rw [sheet_outward]
  rcases block_mem_support a (level_mem e) with h | h
  · exact fun h' => hz ((h _ hm).1 h')
  · exact fun h' => hz (congrArg Prod.snd ((h _ hm).1 h'))

/-- A constant path between equal points. -/
theorem exists_constant {M : Type*} [TopologicalSpace M] {g : C(M, X)} (η : ∀ q, Path (g q) x)
    {w w' : M} (h : w' = w) : ∃ p : Path w w', (∀ t, p t = w) ∧
      (η w).Homotopic ((p.map g.continuous).trans (η w')) := by
  subst h
  exact ⟨.refl _, fun _ => rfl, (Path.Homotopic.refl_trans _).symm⟩

/-- The ends of arcs on coupons. -/
theorem exists_leg_iff {a : Fin Γ.arcs × Bool} :
    (∃ l : Γ.Leg, l.tip = a) ↔ ∃ c top, a ∈ Γ.legs c top := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l.1, l.2.1, List.get_mem _ _⟩
  · rintro ⟨c, top, h⟩
    obtain ⟨i, hi⟩ := List.get_of_mem h
    exact ⟨⟨c, top, i⟩, hi⟩

/-- The box of an arc meets the boundary of the manifold at the free ends of the arc. -/
theorem armBlock_mem_boundary_iff {a : Γ.Flank} {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    armBlock a p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ (¬ ∃ l : Γ.Leg, l.tip = a.1) ∧ p.1 = 1 := by
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc a.1.1
  have hm := arm_mem_box a hp
  refine (H _ ⟨hU hm, fun _ => hm.2.1.1, fun _ => hm.2.1.2⟩).2.1.trans ?_
  rw [exists_leg_iff]
  push Not
  constructor
  · rintro ⟨e, he, h⟩
    have h : (AffineMap.lineMap (1 / 2) (level a.1.2) p.1 : ℝ) = level e := h
    have h₀ := hp.1.1
    have h₁ := hp.1.2
    have h₂ : e = a.1.2 ∧ p.1 = 1 := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] at h
      revert h
      cases e <;> cases a.1.2 <;> simp only [level] <;> norm_num <;> intro h <;> linarith
    exact ⟨fun c top hc => he c top (by rwa [h₂.1]), h₂.2⟩
  · rintro ⟨h, h₁⟩
    exact ⟨a.1.2, h, by rw [h₁, AffineMap.lineMap_apply_one]⟩

/-- **The sheets meet the boundary** of the manifold where their arcs end on it. -/
theorem sheet_mem_boundary_iff {a : Γ.Flank} {p : ℝ × ℝ} (hp : p ∈ stripBox) :
    sheet a p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ (¬ ∃ l : Γ.Leg, l.tip = a.1) ∧ p.1 = 1 := by
  have hb : (p.1, edge p.2) ∈ box := ⟨hp.1, edge_mem hp.2⟩
  change block a (p.1, edge p.2) ∈ _ ↔ _
  by_cases hl : ∃ l : Γ.Leg, l.tip = a.1
  swap
  · rw [block_free hl]
    exact armBlock_mem_boundary_iff hb
  refine iff_of_false (fun h => ?_) fun h => h.1 hl
  rcases block_cases a hb with ⟨s, hs, -, e⟩ | ⟨l, -, s, hs, -, e⟩
  · rw [e] at h
    exact ((armBlock_mem_boundary_iff (p := (s, edge p.2)) ⟨hs, hb.2⟩).1 h).1 hl
  · rw [show block a (p.1, edge p.2) = _ from e _ hb.2.1 _ hb.2.2] at h
    obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon l.1
    have hm := (seat_mem l.sectors (l.2, a.2 != l.2.1) (p := (s, edge p.2)) ⟨hs, hb.2⟩).2
    obtain ⟨_, h, -⟩ := (H _ ⟨hU hm, fun h => h.elim, fun h => h.elim⟩).2.1.1 h
    exact h

/-- **The isotopy of the sheets**, which fixes the boundary of the manifold. -/
theorem exists_sheetIsotopy {F : Fin Γ.arcs × Bool → I → ℝ × ℝ → ℝ × ℝ}
    (hc : ∀ h, Continuous fun p : I × ℝ × ℝ => F h p.1 p.2) (hF : ∀ u, Γ.KeepsStrips fun h => F h u)
    (hfree : ∀ h, (¬ ∃ l : Γ.Leg, l.tip = h) → ∀ u, ∀ ζ ∈ Icc (-1 : ℝ) 1, F h u (1, ζ) = (1, ζ))
    {S : Set W.W} (hS : ∀ a : Γ.Flank, ∀ p ∈ stripBox, sheet a p ∈ S)
    (hS' : ∀ q ∈ S, (∃ a : Γ.Flank, ∃ p ∈ stripBox, sheet a p = q) ∨
      q ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    ∃ m : C(I × S, S), (∀ u, Bijective fun q => m (u, q)) ∧
      (∀ u (a : Γ.Flank) p (hp : p ∈ stripBox),
        (m (u, ⟨sheet a p, hS a p hp⟩) : W.W) = sheet a (F a.1 u p)) ∧
          ∀ u (q : S), (q : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W → m (u, q) = q := by
  have hfix : ∀ u (a : Γ.Flank), ∀ p ∈ stripBox, (sheet a p ∈ (𝓡∂ (2 + 1)).boundary W.W ∨
      sheet a (F a.1 u p) ∈ (𝓡∂ (2 + 1)).boundary W.W) → F a.1 u p = p := by
    intro u a p hp h
    rcases h with h | h
    · obtain ⟨h₁, h₂⟩ := (sheet_mem_boundary_iff hp).1 h
      rw [show p = (1, p.2) from Prod.ext h₂ rfl]
      exact hfree _ h₁ _ _ hp.2
    · have hm := ((hF u).bijOn a.1).mapsTo hp
      obtain ⟨h₁, h₂⟩ := (sheet_mem_boundary_iff hm).1 h
      have h₃ : F a.1 u p = (1, (F a.1 u p).2) := Prod.ext h₂ rfl
      have h₄ := hfree _ h₁ u _ hm.2
      rw [← h₃] at h₄
      exact ((hF u).bijOn a.1).injOn hm hp h₄
  let B : Set S := {q | (q : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W}
  have hB : IsClosed B := ((𝓡∂ (2 + 1)).isClosed_boundary (M := W.W) (n := ∞) (by simp)).preimage
    continuous_subtype_val
  let π : C(((_ : Γ.Flank) × (I × stripBox)) ⊕ (I × B), I × S) :=
    ⟨Sum.elim (fun z => (z.2.1, ⟨sheet z.1 z.2.2, hS _ _ z.2.2.2⟩)) fun z => (z.1, z.2),
      (continuous_sigma fun a => continuous_fst.prodMk (((continuousOn_sheet a).comp_continuous
        (continuous_subtype_val.comp continuous_snd) fun z => z.2.2).subtype_mk _)).sumElim
          (by fun_prop)⟩
  let Φ : C(((_ : Γ.Flank) × (I × stripBox)) ⊕ (I × B), S) :=
    ⟨Sum.elim (fun z => ⟨sheet z.1 (F z.1.1 z.2.1 z.2.2),
        hS _ _ (((hF z.2.1).bijOn _).mapsTo z.2.2.2)⟩) fun z => z.2,
      (continuous_sigma fun a => ((continuousOn_sheet a).comp_continuous ((hc a.1).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
          fun z => ((hF z.1).bijOn _).mapsTo z.2.2).subtype_mk _).sumElim (by fun_prop)⟩
  have : CompactSpace stripBox := isCompact_iff_compactSpace.1 isCompact_stripBox
  have hπ : Topology.IsQuotientMap π := by
    refine IsClosedMap.isQuotientMap (IsClosedMap.sumElim (Continuous.isClosedMap
      (π.continuous.comp continuous_inl)) (Topology.IsClosedEmbedding.prodMap .id
        hB.isClosedEmbedding_subtypeVal).isClosedMap) π.continuous fun ⟨u, q⟩ => ?_
    rcases hS' q q.2 with ⟨a, p, hp, h⟩ | h
    · exact ⟨.inl ⟨a, u, p, hp⟩, Prod.ext rfl (Subtype.ext h)⟩
    · exact ⟨.inr (u, ⟨q, h⟩), rfl⟩
  have hfac : FactorsThrough Φ π := by
    have key : ∀ (a : Γ.Flank) (p : stripBox) (u u' : I) (q : B),
        π (.inl ⟨a, u, p⟩) = π (.inr (u', q)) → Φ (.inl ⟨a, u, p⟩) = Φ (.inr (u', q)) := by
      intro a p u u' q h
      have h' : sheet a p = ((q : S) : W.W) := congrArg (fun z => (z.2 : W.W)) h
      exact Subtype.ext ((congrArg (sheet a) (hfix u a p p.2 (.inl (h' ▸ q.2)))).trans h')
    rintro (⟨a, u, p⟩ | ⟨u, q⟩) (⟨b, u', p'⟩ | ⟨u', q'⟩) h
    · obtain rfl : u = u' := congrArg Prod.fst h
      exact Subtype.ext (((hF u).sheet_eq_iff p.2 p'.2).2 (congrArg (fun z => (z.2 : W.W)) h))
    · exact key a p u u' q' h
    · exact (key b p' u' u q h.symm).symm
    · exact congrArg Prod.snd h
  obtain ⟨m, hs, hb⟩ : ∃ m : C(I × S, S), (∀ u (a : Γ.Flank) p (hp : p ∈ stripBox),
      (m (u, ⟨sheet a p, hS a p hp⟩) : W.W) = sheet a (F a.1 u p)) ∧
        ∀ u (q : S), (q : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W → m (u, q) = q := by
    have hmap : ∀ z, hπ.lift Φ hfac (π z) = Φ z := DFunLike.congr_fun (hπ.lift_comp Φ hfac)
    exact ⟨hπ.lift Φ hfac, fun u a p hp => congrArg Subtype.val (hmap (.inl ⟨a, u, p, hp⟩)),
      fun u q hq => hmap (.inr (u, ⟨q, hq⟩))⟩
  refine ⟨m, fun u => ⟨fun q q' h => ?_, fun q => ?_⟩, hs, hb⟩
  · have key : ∀ (a : Γ.Flank) p (hp : p ∈ stripBox) (q : S),
        (q : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W →
          m (u, ⟨sheet a p, hS a p hp⟩) = m (u, q) → sheet a p = q := by
      intro a p hp q hq h
      rw [hb u q hq] at h
      have h' := (hs u a p hp).symm.trans (congrArg Subtype.val h)
      rwa [hfix u a p hp (.inr (h' ▸ hq))] at h'
    obtain ⟨q, hq⟩ := q
    obtain ⟨q', hq'⟩ := q'
    refine Subtype.ext ?_
    rcases hS' q hq with ⟨a, p, hp, rfl⟩ | h₁ <;> rcases hS' q' hq' with ⟨b, p', hp', rfl⟩ | h₂
    · exact ((hF u).sheet_eq_iff hp hp').1
        ((hs u a p hp).symm.trans ((congrArg Subtype.val h).trans (hs u b p' hp')))
    · exact key a p hp ⟨q', hq'⟩ h₂ h
    · exact (key b p' hp' ⟨q, hq⟩ h₁ h.symm).symm
    · exact congrArg Subtype.val ((hb u ⟨q, hq⟩ h₁).symm.trans (h.trans (hb u ⟨q', hq'⟩ h₂)))
  · obtain ⟨q, hq⟩ := q
    rcases hS' q hq with ⟨a, p, hp, rfl⟩ | h
    · obtain ⟨p', hp', h'⟩ := ((hF u).bijOn a.1).surjOn hp
      exact ⟨⟨sheet a p', hS a p' hp'⟩, Subtype.ext ((hs u a p' hp').trans (congrArg (sheet a) h'))⟩
    · exact ⟨⟨q, hq⟩, hb u ⟨q, hq⟩ h⟩

/-- **The isotopy of the triangles of the sheets** that fixes triangles on the boundary of the
manifold. -/
theorem StripMap.nonempty_rimIsotopy_of_boundary (A : Γ.StripMap)
    (hA : ∀ h, (¬ ∃ l : Γ.Leg, l.tip = h) → ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map h (1, ζ) = (1, ζ))
    (ρ : Γ.Flank → Bool) (g : C(↥Γ.supportᶜ, X)) (η : ∀ q, Path (g q) x) {ι : Type}
    {tri tri' : ι → C(stdSimplex ℝ (Fin 3), W.W)}
    (h₁ : ∀ a : Γ.Flank × Bool, ∃ i, tri i = sheetFace a.1 (ρ a.1) a.2)
    (h₂ : ∀ i, (∃ a : Γ.Flank × Bool, tri i = sheetFace a.1 (ρ a.1) a.2 ∧ tri' i = A.face ρ a) ∨
      tri' i = tri i ∧ (∀ q, tri i q ∈ (𝓡∂ (2 + 1)).boundary W.W) ∧
        ∀ l, tri i (stdSimplex.vertex l) ∉ Γ.support) :
    Nonempty ((Γ.region g η tri).RimIsotopy tri' η) := by
  obtain ⟨F, hc, hF, hF₀, hF₁, hFe⟩ := A.exists_isotopy
  set P := Γ.region g η tri
  have hsum : ∀ (a : Γ.Flank × Bool) (q : stdSimplex ℝ (Fin 3)),
      ∑ i, q i • corner (ρ a.1) a.2 i ∈ stripBox := fun a q =>
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
      fun i _ => corner_mem (ρ a.1) a.2 i
  have hS : ∀ a : Γ.Flank, ∀ p ∈ stripBox, sheet a p ∈ P.rim := fun a p hp => by
    obtain ⟨near, q, rfl⟩ := exists_corner_sum (ρ a) hp
    obtain ⟨i, hi⟩ := h₁ (a, near)
    exact mem_iUnion.2 ⟨i, q, DFunLike.congr_fun hi q⟩
  have hS' : ∀ q ∈ P.rim, (∃ a : Γ.Flank, ∃ p ∈ stripBox, sheet a p = q) ∨
      q ∈ (𝓡∂ (2 + 1)).boundary W.W := fun q hq => by
    obtain ⟨i, q', rfl⟩ := mem_iUnion.1 hq
    rcases h₂ i with ⟨a, hi, -⟩ | ⟨-, hi, -⟩
    · exact .inl ⟨a.1, _, hsum a q', (DFunLike.congr_fun hi q').symm⟩
    · exact .inr (hi q')
  obtain ⟨m, hm, hs, hb⟩ := exists_sheetIsotopy hc hF (fun h hh => hFe h true (hA h hh)) hS hS'
  refine ⟨⟨m, fun q => ?_, hm, fun i q => ?_, fun i l => Region.RimIsotopy.exists_way_of_eq ?_⟩⟩
  · obtain ⟨q, hq⟩ := q
    rcases hS' q hq with ⟨a, p, hp, rfl⟩ | h
    · exact Subtype.ext ((hs 0 a p hp).trans (congrArg (sheet a) (hF₀ a.1 p)))
    · exact hb 0 ⟨q, hq⟩ h
  · rcases h₂ i with ⟨a, hi, hi'⟩ | ⟨hi, hi', -⟩
    · have hq : P.rimFace i q = ⟨sheet a.1 _, hS a.1 _ (hsum a q)⟩ :=
        Subtype.ext (DFunLike.congr_fun hi q)
      rw [hi', hq]
      exact (congrArg (sheet a.1) (hF₁ a.1.1 (hsum a q)).symm).trans (hs 1 a.1 _ (hsum a q)).symm
    · exact (DFunLike.congr_fun hi q).trans
        (congrArg Subtype.val (hb 1 (P.rimFace i q) (hi' q))).symm
  · -- the vertices do not move
    obtain ⟨h₃, h₄, h₅⟩ : tri' i (stdSimplex.vertex l) = tri i (stdSimplex.vertex l) ∧
        tri i (stdSimplex.vertex l) ∉ Γ.support ∧
          ∀ t, m (t, P.rimFace i (stdSimplex.vertex l)) = P.rimFace i (stdSimplex.vertex l) := by
      rcases h₂ i with ⟨a, hi, hi'⟩ | ⟨hi, hi', hn⟩
      · obtain ⟨e, z, he⟩ : ∃ e z, corner (ρ a.1) a.2 l = (level e, outward z) := ⟨_, _, rfl⟩
        have hv := (vertex_sum_corner (ρ a.1) a.2 l).trans he
        have hv' : tri i (stdSimplex.vertex l) = sheet a.1 (level e, outward z) :=
          (DFunLike.congr_fun hi _).trans (congrArg (sheet a.1) hv)
        have hp : ((level e, outward z) : ℝ × ℝ) ∈ stripBox := ⟨level_mem _, outward_mem _⟩
        refine ⟨?_, hv' ▸ sheet_corner_notMem _ _ _, fun t => ?_⟩
        · rw [hi', hv']
          exact (congrArg (fun p => sheet a.1 (A.map a.1.1 p)) hv).trans
            (congrArg (sheet a.1) (A.map_corner _ _ _))
        · rw [show P.rimFace i (stdSimplex.vertex l) = ⟨_, hS a.1 _ hp⟩ from Subtype.ext hv']
          exact Subtype.ext ((hs t a.1 _ hp).trans
            (congrArg (sheet a.1) ((hF t).map_corner _ _ _)))
      · exact ⟨DFunLike.congr_fun hi _, hn l, fun t => hb t _ (hi' _)⟩
    obtain ⟨p, hp, hp'⟩ := exists_constant η (w := ⟨_, h₄⟩) (w' := ⟨_, h₃.symm ▸ h₄⟩)
      (Subtype.ext h₃)
    exact ⟨h₄, h₃.symm ▸ h₄, p, fun t => (congrArg Subtype.val (hp t)).trans
      (congrArg Subtype.val (h₅ t)).symm, hp'⟩

/-- **The isotopy of the sheets**, for a graph without free ends. -/
theorem StripMap.nonempty_rimIsotopy (A : Γ.StripMap)
    (hE : ∀ h : Fin Γ.arcs × Bool, ∃ l : Γ.Leg, l.tip = h) (ρ : Γ.Flank → Bool)
    (g : C(↥Γ.supportᶜ, X)) (η : ∀ q, Path (g q) x) :
    Nonempty ((Γ.region g η fun a : Γ.Flank × Bool =>
      sheetFace a.1 (ρ a.1) a.2).RimIsotopy (A.face ρ) η) :=
  A.nonempty_rimIsotopy_of_boundary (fun h hh => (hh (hE h)).elim) ρ g η (fun a => ⟨a, rfl⟩)
    fun a => .inl ⟨a, rfl, rfl⟩

end FurtherTheory.GraphHQFT.RibbonGraph

end
