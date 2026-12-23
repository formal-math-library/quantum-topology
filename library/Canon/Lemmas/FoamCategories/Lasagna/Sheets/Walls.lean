/-
The sheets of membranes and of straight pieces of foam.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.Stacks
import Canon.Lemmas.FloerLinks.Reidemeister.StraightPieces

/-!
# Sheets of membranes

If the segments of two webs inside a disc run along roads, as many as their thickness, then the
piece of a membrane between them is made of walls over the roads, and the membrane belongs to as
many sheets as its thickness.  A straight piece is made of the walls alone.

* `FoamCat.IsRouted`: the segments of a web inside a set run along roads.
* `FoamCat.IsPolygonShaped.hasRun`: the sheets of a membrane.
* `FoamCat.hasRun_downFoam`: the sheets of a straight piece.
* `FoamCat.isPreconnected_wallSheet`, `FoamCat.reaches_up_wallSheet`,
  `FoamCat.reaches_down_wallSheet`: conditions at the height of the membrane.
-/

namespace FoamCat

open GlFoam FloerLinks

variable {n : ℕ} {P : Set ((Fin 3 → Space) × ℕ)}

/-- **Sheets made of blocks.**  If every triangle lies in a block, with a point in no other block,
and has the thickness of the block, then the sheets that are unions of blocks have the blocks in
common that they both have. -/
theorem tiledPart_blocks {ι : Type*} {X : ι → Set Space} {k : ι → ℕ} {B : Fin n → Set ι}
    (hP : ∀ p ∈ P, ∃ b, convexHull ℝ (Set.range p.1) ⊆ X b ∧ p.2 = k b ∧
      ∃ m ∈ convexHull ℝ (Set.range p.1), ∀ b', m ∈ X b' → b' = b)
    (hX : ∀ b, ∀ x ∈ X b, ∃ p ∈ P, x ∈ convexHull ℝ (Set.range p.1) ∧
      convexHull ℝ (Set.range p.1) ⊆ X b)
    (hk : ∀ b, k b = {i | b ∈ B i}.ncard) :
    (∀ p ∈ P, p.2 = {i | convexHull ℝ (Set.range p.1) ⊆ ⋃ b ∈ B i, X b}.ncard) ∧
      ∀ i j, tiledPart P ((⋃ b ∈ B i, X b) ∩ ⋃ b ∈ B j, X b) = ⋃ b ∈ B i ∩ B j, X b := by
  have key : ∀ p ∈ P, ∃ b, convexHull ℝ (Set.range p.1) ⊆ X b ∧ p.2 = k b ∧
      ∀ i, convexHull ℝ (Set.range p.1) ⊆ ⋃ b ∈ B i, X b ↔ b ∈ B i := fun p hp => by
    obtain ⟨b, hb, hk, m, hm, huniq⟩ := hP p hp
    refine ⟨b, hb, hk, fun i => ⟨fun h => ?_, fun h => hb.trans (Set.subset_biUnion_of_mem h)⟩⟩
    obtain ⟨b', hb', hm'⟩ := Set.mem_iUnion₂.1 (h hm)
    exact huniq b' hm' ▸ hb'
  refine ⟨fun p hp => ?_, fun i j => subset_antisymm (Set.iUnion₂_subset ?_)
    (Set.iUnion₂_subset fun b hb x hx => ?_)⟩
  · obtain ⟨b, -, hpk, hiff⟩ := key p hp
    rw [hpk, hk]
    simp only [hiff]
  · rintro p ⟨hp, hsub⟩
    obtain ⟨b, hb, -, hiff⟩ := key p hp
    exact hb.trans (Set.subset_biUnion_of_mem (u := X)
      ⟨(hiff i).1 (hsub.trans Set.inter_subset_left),
        (hiff j).1 (hsub.trans Set.inter_subset_right)⟩)
  · obtain ⟨p, hp, hxp, hsub⟩ := hX b x hx
    exact Set.mem_iUnion₂.2 ⟨p, ⟨hp, Set.subset_inter (hsub.trans (Set.subset_biUnion_of_mem hb.1))
      (hsub.trans (Set.subset_biUnion_of_mem hb.2))⟩, hxp⟩

/-- The segments of the web in the set run along the roads `t i`: each is in as many as its
thickness, every road is connected and not empty, and two roads meet only in common segments. -/
structure IsRouted (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) (t : Fin n → Set ((ℝ × ℝ) × (ℝ × ℝ))) :
    Prop where
  /-- The roads consist of segments of the web in the set. -/
  exists_edge : ∀ i, ∀ s ∈ t i, ∃ e, Γ.tail e ∈ U ∧ Γ.head e ∈ U ∧ s = (Γ.tail e, Γ.head e)
  /-- A segment is in as many roads as its thickness. -/
  thickness : ∀ e, Γ.tail e ∈ U → Γ.head e ∈ U →
    Γ.thickness e = {i | (Γ.tail e, Γ.head e) ∈ t i}.ncard
  /-- The roads are connected. -/
  connected : ∀ i, IsConnected (road (t i))
  /-- Two roads meet only where they run together. -/
  meet : ∀ i j, road (t i) ∩ road (t j) ⊆ road (t i ∩ t j)

/-- The segments of the web in the set. -/
abbrev InnerEdge (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Type :=
  {e : Fin Γ.numEdges // Γ.tail e ∈ U ∧ Γ.head e ∈ U}

/-- The middle of a segment of a web is on no other. -/
theorem eq_of_middle_mem {Γ : PlaneWeb} {e e' : Fin Γ.numEdges}
    (h : Γ.segmentMiddle e ∈ segment ℝ (Γ.tail e') (Γ.head e')) : e' = e := by
  by_contra hne
  have hm : Γ.segmentMiddle e ∈ openSegment ℝ (Γ.tail e) (Γ.head e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      simp only [PlaneWeb.segmentMiddle]; module⟩
  rcases (Γ.meet e e' (Ne.symm hne) ⟨openSegment_subset_segment ℝ _ _ hm, h⟩).1 with q | q <;>
    rw [q] at hm
  exacts [Γ.tail_ne_head e (left_mem_openSegment_iff.1 hm),
    Γ.tail_ne_head e (right_mem_openSegment_iff.1 hm)]

/-- Common segments of roads times a set of heights, as a union of walls. -/
theorem biUnion_walls {U : Set (ℝ × ℝ)} {Γ : PlaneWeb} {t : Fin n → Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (ht : IsRouted U Γ t) (I : Set ℝ) (i j : Fin n) :
    (⋃ e ∈ {e : InnerEdge U Γ | (Γ.tail e, Γ.head e) ∈ t i ∩ t j},
      segment ℝ (Γ.tail e) (Γ.head e) ×ˢ I) = road (t i ∩ t j) ×ˢ I := by
  ext ⟨x, h⟩
  simp only [road, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, hx, hh⟩
    exact ⟨⟨_, he, hx⟩, hh⟩
  · rintro ⟨⟨s, hs, hx⟩, hh⟩
    obtain ⟨e, h₁, h₂, rfl⟩ := ht.exists_edge i s hs.1
    exact ⟨⟨e, h₁, h₂⟩, hs, hx, hh⟩

/-- The fan of triangles about `C` over the sides of the polygon `P`. -/
def polygonFan {l : ℕ} [NeZero l] (P : Fin l → ℝ × ℝ) (C : ℝ × ℝ) : Set (ℝ × ℝ) :=
  ⋃ j, convexHull ℝ (Set.range ![P j, P (j + 1), C])

/-- The fan is connected and has the corners of the polygon. -/
theorem isPreconnected_polygonFan {l : ℕ} [NeZero l] (P : Fin l → ℝ × ℝ) (C : ℝ × ℝ) :
    IsPreconnected (polygonFan P C) ∧ ∀ j, P j ∈ polygonFan P C :=
  ⟨isPreconnected_iUnion ⟨C, Set.mem_iInter.2 fun _ => subset_convexHull ℝ _ ⟨2, rfl⟩⟩
      fun _ => (convex_convexHull ℝ _).isPreconnected,
    fun j => Set.mem_iUnion.2 ⟨j, subset_convexHull ℝ _ ⟨0, rfl⟩⟩⟩

/-- The walls over the segments `t` up to height one half, those over `t'` from there on, and the
set `F` at height one half. -/
def wallSheet (t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))) (F : Set (ℝ × ℝ)) : Set Space :=
  road t ×ˢ Set.Icc (0 : ℝ) (1 / 2) ∪ road t' ×ˢ Set.Icc (1 / 2 : ℝ) 1 ∪ F ×ˢ {(1 / 2 : ℝ)}

/-- The bottom of walls. -/
theorem mem_wallSheet_zero {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F : Set (ℝ × ℝ)} {x : ℝ × ℝ} :
    (x, (0 : ℝ)) ∈ wallSheet t t' F ↔ x ∈ road t := by
  norm_num [wallSheet]

/-- The top of walls. -/
theorem mem_wallSheet_one {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F : Set (ℝ × ℝ)} {x : ℝ × ℝ} :
    (x, (1 : ℝ)) ∈ wallSheet t t' F ↔ x ∈ road t' := by
  norm_num [wallSheet]

/-- Walls are connected at every height if they are at height one half. -/
theorem isConnected_slice_wallSheet {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F : Set (ℝ × ℝ)}
    (ht : IsConnected (road t)) (ht' : IsConnected (road t'))
    (hF : IsConnected (road t ∪ road t' ∪ F)) {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    IsConnected {x | (x, h) ∈ wallSheet t t' F} := by
  rcases lt_trichotomy h (1 / 2) with k | rfl | k
  · convert ht using 1
    ext x
    have e₁ : h ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hh.1, k.le⟩
    have e₂ : h ∉ Set.Icc (1 / 2 : ℝ) 1 := fun q => not_le.2 k q.1
    simp only [wallSheet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, e₁, e₂,
      Set.mem_singleton_iff, k.ne, and_true, and_false, or_false]
  · convert hF using 1
    ext x
    norm_num [wallSheet]
  · convert ht' using 1
    ext x
    have e₁ : h ∉ Set.Icc (0 : ℝ) (1 / 2) := fun q => not_le.2 k q.2
    have e₂ : h ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨k.le, hh.2⟩
    simp only [wallSheet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, e₁, e₂,
      Set.mem_singleton_iff, k.ne', and_true, and_false, or_false, false_or]

/-- A point of walls is joined in them to the one at height one half. -/
theorem exists_vertical {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F : Set (ℝ × ℝ)} {x : Space}
    (hx : x ∈ wallSheet t t' F) : x.1 ∈ road t ∪ road t' ∪ F ∧
      ∃ K ⊆ wallSheet t t' F, IsPreconnected K ∧ x ∈ K ∧ (x.1, 1 / 2) ∈ K := by
  rcases hx with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩
  · exact ⟨.inl (.inl h₁), {x.1} ×ˢ Set.Icc (0 : ℝ) (1 / 2),
      fun y hy => .inl (.inl ⟨(show y.1 = x.1 from hy.1) ▸ h₁, hy.2⟩),
      isPreconnected_singleton.prod isPreconnected_Icc, ⟨rfl, h₂⟩, rfl, by norm_num⟩
  · exact ⟨.inl (.inr h₁), {x.1} ×ˢ Set.Icc (1 / 2 : ℝ) 1,
      fun y hy => .inl (.inr ⟨(show y.1 = x.1 from hy.1) ▸ h₁, hy.2⟩),
      isPreconnected_singleton.prod isPreconnected_Icc, ⟨rfl, h₂⟩, rfl, by norm_num⟩
  · have e : x = (x.1, 1 / 2) := Prod.ext rfl h₂
    exact ⟨.inr h₁, {x}, Set.singleton_subset_iff.2 (.inr ⟨h₁, h₂⟩), isPreconnected_singleton,
      rfl, e.symm⟩

/-- What walls have at height one half. -/
theorem prod_subset_wallSheet {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F K : Set (ℝ × ℝ)}
    (hK : K ⊆ road t ∪ road t' ∪ F) : K ×ˢ {(1 / 2 : ℝ)} ⊆ wallSheet t t' F := by
  rintro ⟨x, z⟩ ⟨hx, rfl : z = 1 / 2⟩
  exact (hK hx).imp (Or.imp (fun h => ⟨h, by norm_num⟩) fun h => ⟨h, by norm_num⟩) fun h => ⟨h, rfl⟩

/-- Walls are connected if they are at height one half. -/
theorem isPreconnected_wallSheet {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F : Set (ℝ × ℝ)}
    (h : IsPreconnected (road t ∪ road t' ∪ F)) : IsPreconnected (wallSheet t t' F) := by
  have key := isPreconnected_union_of_joined (E := wallSheet t t' F)
    (h.prod (isPreconnected_singleton (x := (1 / 2 : ℝ)))) fun x hx => by
      obtain ⟨hH, K, hK, cK, hxK, hmid⟩ := exists_vertical hx
      exact ⟨K, hK, cK, hxK, _, hmid, hH, rfl⟩
  rwa [Set.union_eq_self_of_subset_right (prod_subset_wallSheet subset_rfl)] at key

/-- Walls reach up if at height one half every point is joined to one of the upper walls. -/
theorem reaches_up_wallSheet {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F : Set (ℝ × ℝ)}
    (h : ∀ x ∈ road t ∪ road t' ∪ F, ∃ K ⊆ road t ∪ road t' ∪ F, IsPreconnected K ∧ x ∈ K ∧
      (K ∩ road t').Nonempty) : Reaches 1 (wallSheet t t' F) := by
  intro x hx
  obtain ⟨hH, V, hV, cV, hxV, hmid⟩ := exists_vertical hx
  obtain ⟨K, hK, cK, hxK, y, hyK, hy⟩ := h _ hH
  refine ⟨V ∪ K ×ˢ {(1 / 2 : ℝ)} ∪ {y} ×ˢ Set.Icc (1 / 2 : ℝ) 1,
    Set.union_subset (Set.union_subset hV (prod_subset_wallSheet hK)) fun z hz =>
      .inl (.inr ⟨(show z.1 = y from hz.1) ▸ hy, hz.2⟩), ?_, .inl (.inl hxV),
    (y, 1), .inr ⟨rfl, by norm_num⟩, rfl⟩
  have hVK : IsPreconnected (V ∪ K ×ˢ {(1 / 2 : ℝ)}) :=
    cV.union _ hmid (show _ ∈ K ×ˢ _ from ⟨hxK, rfl⟩) (cK.prod isPreconnected_singleton)
  exact hVK.union (y, 1 / 2) (.inr ⟨hyK, rfl⟩) (show _ ∈ _ ×ˢ _ from ⟨rfl, by norm_num⟩)
    (isPreconnected_singleton.prod isPreconnected_Icc)

/-- Walls reach down if at height one half every point is joined to one of the lower walls. -/
theorem reaches_down_wallSheet {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F : Set (ℝ × ℝ)}
    (h : ∀ x ∈ road t ∪ road t' ∪ F, ∃ K ⊆ road t ∪ road t' ∪ F, IsPreconnected K ∧ x ∈ K ∧
      (K ∩ road t).Nonempty) : Reaches 0 (wallSheet t t' F) := by
  intro x hx
  obtain ⟨hH, V, hV, cV, hxV, hmid⟩ := exists_vertical hx
  obtain ⟨K, hK, cK, hxK, y, hyK, hy⟩ := h _ hH
  refine ⟨V ∪ K ×ˢ {(1 / 2 : ℝ)} ∪ {y} ×ˢ Set.Icc (0 : ℝ) (1 / 2),
    Set.union_subset (Set.union_subset hV (prod_subset_wallSheet hK)) fun z hz =>
      .inl (.inl ⟨(show z.1 = y from hz.1) ▸ hy, hz.2⟩), ?_, .inl (.inl hxV),
    (y, 0), .inr ⟨rfl, by norm_num⟩, rfl⟩
  have hVK : IsPreconnected (V ∪ K ×ˢ {(1 / 2 : ℝ)}) :=
    cV.union _ hmid (show _ ∈ K ×ˢ _ from ⟨hxK, rfl⟩) (cK.prod isPreconnected_singleton)
  exact hVK.union (y, 1 / 2) (.inr ⟨hyK, rfl⟩) (show _ ∈ _ ×ˢ _ from ⟨rfl, by norm_num⟩)
    (isPreconnected_singleton.prod isPreconnected_Icc)

/-- Walls meet in walls if they do at height one half. -/
theorem inter_wallSheet_subset {s s' t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F G H : Set (ℝ × ℝ)}
    (ht : road s ∩ road t ⊆ road (s ∩ t)) (ht' : road s' ∩ road t' ⊆ road (s' ∩ t'))
    (hF : (road s ∪ road s' ∪ F) ∩ (road t ∪ road t' ∪ G) ⊆ road (s ∩ t) ∪ road (s' ∩ t') ∪ H) :
    wallSheet s s' F ∩ wallSheet t t' G ⊆ wallSheet (s ∩ t) (s' ∩ t') H := by
  rintro ⟨x, h⟩ ⟨hx, hx'⟩
  rcases lt_trichotomy h (1 / 2) with k | rfl | k
  · have low : ∀ {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F : Set (ℝ × ℝ)}, (x, h) ∈ wallSheet t t' F →
        x ∈ road t ∧ h ∈ Set.Icc (0 : ℝ) (1 / 2) := fun q =>
      q.elim (fun q => q.elim id fun q => absurd q.2.1 (not_le.2 k)) fun q => absurd q.2 k.ne
    exact .inl (.inl ⟨ht ⟨(low hx).1, (low hx').1⟩, (low hx).2⟩)
  · exact prod_subset_wallSheet subset_rfl
      ⟨hF ⟨(exists_vertical hx).1, (exists_vertical hx').1⟩, rfl⟩
  · have high : ∀ {t t' : Set ((ℝ × ℝ) × (ℝ × ℝ))} {F : Set (ℝ × ℝ)}, (x, h) ∈ wallSheet t t' F →
        x ∈ road t' ∧ h ∈ Set.Icc (1 / 2 : ℝ) 1 := fun q =>
      q.elim (fun q => q.elim (fun q => absurd q.2.2 (not_le.2 k)) id) fun q => absurd q.2 k.ne'
    exact .inl (.inr ⟨ht' ⟨(high hx).1, (high hx').1⟩, (high hx).2⟩)

/-- A triangle renumbered has the same points. -/
theorem range_add (v : Fin 3 → Space) (r : Fin 3) : (Set.range fun i => v (i + r)) = Set.range v :=
  (Equiv.addRight r).surjective.range_comp v

/-- The points of a triangle of the membrane. -/
theorem hull_membrane (A B C : ℝ × ℝ) :
    convexHull ℝ (Set.range ![(A, (1 / 2 : ℝ)), (B, 1 / 2), (C, 1 / 2)]) =
      convexHull ℝ (Set.range ![A, B, C]) ×ˢ {(1 / 2 : ℝ)} := by
  have e : Set.range ![(A, (1 / 2 : ℝ)), (B, 1 / 2), (C, 1 / 2)] =
      Set.range ![A, B, C] ×ˢ {(1 / 2 : ℝ)} := by
    ext ⟨x, z⟩
    simp [Prod.ext_iff, or_and_right, eq_comm]
  rw [e, convexHull_prod, convexHull_singleton]

namespace IsPolygonShaped

variable {l k : ℕ} [NeZero l] {U : Set (ℝ × ℝ)} {Γ Γ' : PlaneWeb} {W : FoamBetween Γ Γ'}
  {Q : Fin l → ℝ × ℝ} {C : ℝ × ℝ}

/-- The triangles of a membrane foam inside are those of walls over segments inside and those of
the membrane. -/
theorem hull_cases (hW : IsPolygonShaped W Q C k) (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ)
    (hΓ' : IsClearOutside U Γ') {p : (Fin 3 → Space) × ℕ} (hp : p ∈ localPieces U W) :
    (∃ (e : InnerEdge U Γ) (j : Fin 4), convexHull ℝ (Set.range p.1) =
        convexHull ℝ (Set.range (collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) j)) ∧
        p.2 = Γ.thickness e) ∨
      (∃ (e : InnerEdge U Γ') (j : Fin 4), convexHull ℝ (Set.range p.1) =
        convexHull ℝ (Set.range (collarFan (Γ'.tail e) (Γ'.head e) 1 (1 / 2) j)) ∧
        p.2 = Γ'.thickness e) ∨
      ∃ j, convexHull ℝ (Set.range p.1) =
        convexHull ℝ (Set.range ![Q j, Q (j + 1), C]) ×ˢ {(1 / 2 : ℝ)} ∧ p.2 = k := by
  obtain ⟨φ, hφ⟩ := hW.exists_numbering
  obtain ⟨t, r, hall, h₁, h₂⟩ := hp
  obtain ⟨t, rfl⟩ := φ.surjective t
  rw [h₁, range_add, h₂, (hφ t).1, (hφ t).2]
  rw [(hφ t).1] at hall
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonVertex_lower] at hall ⊢
    rw [polygonLabel_lower]
    exact .inl
      ⟨⟨e, (fan_dichotomy hU (hΓ e) (Or.inr ⟨rfl, rfl⟩) 0 (1 / 2) j).1.1 hall⟩, j, rfl, rfl⟩
  · rw [polygonVertex_upper] at hall ⊢
    rw [polygonLabel_upper]
    exact .inr (.inl
      ⟨⟨e, (fan_dichotomy hU (hΓ' e) (Or.inl ⟨rfl, rfl⟩) 1 (1 / 2) j).1.1 hall⟩, j, rfl, rfl⟩)
  · rw [polygonVertex_membrane, polygonLabel_membrane]
    exact .inr (.inr ⟨j, hull_membrane _ _ _, rfl⟩)

/-- The triangles of walls over segments inside and those of a membrane inside are triangles of the
foam inside. -/
theorem exists_mem (hW : IsPolygonShaped W Q C k) (hU : Convex ℝ U) (hQ : ∀ j, Q j ∈ U)
    (hC : C ∈ U) :
    (∀ (e : InnerEdge U Γ) (j : Fin 4), ∃ p ∈ localPieces U W, convexHull ℝ (Set.range p.1) =
        convexHull ℝ (Set.range (collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) j))) ∧
      (∀ (e : InnerEdge U Γ') (j : Fin 4), ∃ p ∈ localPieces U W, convexHull ℝ (Set.range p.1) =
        convexHull ℝ (Set.range (collarFan (Γ'.tail e) (Γ'.head e) 1 (1 / 2) j))) ∧
      ∀ j, ∃ p ∈ localPieces U W, convexHull ℝ (Set.range p.1) =
        convexHull ℝ (Set.range ![Q j, Q (j + 1), C]) ×ˢ {(1 / 2 : ℝ)} := by
  obtain ⟨φ, hφ⟩ := hW.exists_numbering
  have mem : ∀ t, (∀ i, (polygonVertex Γ Γ' Q C t i).1 ∈ U) → ∃ p ∈ localPieces U W,
      convexHull ℝ (Set.range p.1) = convexHull ℝ (Set.range (polygonVertex Γ Γ' Q C t)) :=
    fun t ht => ⟨(fun i => W.vertex (φ t) (i + 0), W.thickness (W.toFoam.facet (φ t))),
      ⟨φ t, 0, by rwa [(hφ t).1], rfl, rfl⟩, by rw [range_add (W.vertex (φ t)), (hφ t).1]⟩
  refine ⟨fun e j => ?_, fun e j => ?_, fun j => ?_⟩
  · obtain ⟨p, hp, e'⟩ := mem (polygonLower Γ Γ' l (e, j)) fun i => by
      rw [polygonVertex_lower]
      exact hU.segment_subset e.2.2 e.2.1 (collarFan_mem_segment _ _ _ _ j i)
    exact ⟨p, hp, by rw [e', polygonVertex_lower]⟩
  · obtain ⟨p, hp, e'⟩ := mem (polygonUpper Γ Γ' l (e, j)) fun i => by
      rw [polygonVertex_upper]
      exact hU.segment_subset e.2.1 e.2.2 (collarFan_mem_segment _ _ _ _ j i)
    exact ⟨p, hp, by rw [e', polygonVertex_upper]⟩
  · obtain ⟨p, hp, e'⟩ := mem (polygonMembrane Γ Γ' j) fun i => by
      rw [polygonVertex_membrane]
      fin_cases i
      exacts [hQ j, hQ (j + 1), hC]
    exact ⟨p, hp, by rw [e', polygonVertex_membrane, hull_membrane]⟩

/-- **A membrane foam is made of sheets** as soon as the segments inside run along roads and its
membrane belongs to as many sheets as its thickness. -/
theorem hasRun (hW : IsPolygonShaped W Q C k) (hU : Convex ℝ U) (hQ : ∀ j, Q j ∈ U) (hC : C ∈ U)
    (hΓ : IsClearOutside U Γ) (hΓ' : IsClearOutside U Γ')
    {t t' : Fin n → Set ((ℝ × ℝ) × (ℝ × ℝ))} (ht : IsRouted U Γ t) (ht' : IsRouted U Γ' t')
    {A : Set (Fin n)} (hA : A.ncard = k) (hCt : ∀ i, C ∉ road (t i) ∪ road (t' i))
    (hmid : ∀ i, IsConnected (road (t i) ∪ road (t' i) ∪ {x ∈ polygonFan Q C | i ∈ A}))
    (hmeet : ∀ i j, (road (t i) ∪ road (t' i) ∪ {x ∈ polygonFan Q C | i ∈ A}) ∩
      (road (t j) ∪ road (t' j) ∪ {x ∈ polygonFan Q C | j ∈ A}) ⊆
        road (t i ∩ t j) ∪ road (t' i ∩ t' j) ∪ {x ∈ polygonFan Q C | i ∈ A ∧ j ∈ A})
    {q : Set Space → Prop} (hq : ∀ i j, q (wallSheet (t i ∩ t j) (t' i ∩ t' j)
      {x ∈ polygonFan Q C | i ∈ A ∧ j ∈ A})) :
    HasRun (localPieces U W) t t' q := by
  let X : InnerEdge U Γ ⊕ InnerEdge U Γ' ⊕ Unit → Set Space :=
    Sum.elim (fun e => segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Set.Icc (0 : ℝ) (1 / 2))
      (Sum.elim (fun e => segment ℝ (Γ'.tail e) (Γ'.head e) ×ˢ Set.Icc (1 / 2 : ℝ) 1)
        fun _ => polygonFan Q C ×ˢ {(1 / 2 : ℝ)})
  let K : InnerEdge U Γ ⊕ InnerEdge U Γ' ⊕ Unit → ℕ :=
    Sum.elim (fun e => Γ.thickness e) (Sum.elim (fun e => Γ'.thickness e) fun _ => k)
  let B : Fin n → Set (InnerEdge U Γ ⊕ InnerEdge U Γ' ⊕ Unit) := fun i =>
    {b | Sum.elim (fun e : InnerEdge U Γ => (Γ.tail e, Γ.head e) ∈ t i)
      (Sum.elim (fun e : InnerEdge U Γ' => (Γ'.tail e, Γ'.head e) ∈ t' i) fun _ => i ∈ A) b}
  have hunion : ∀ i j, (⋃ b ∈ B i ∩ B j, X b) = wallSheet (t i ∩ t j) (t' i ∩ t' j)
      {x ∈ polygonFan Q C | i ∈ A ∧ j ∈ A} := fun i j => by
    rw [wallSheet, ← biUnion_walls ht, ← biUnion_walls ht']
    ext ⟨x, z⟩
    simp only [Set.mem_iUnion, Sum.exists, exists_prop, Set.mem_union, Set.mem_prod,
      Set.mem_ofPred_eq, X, B, Sum.elim_inl, Sum.elim_inr, Set.mem_inter_iff, or_assoc,
      exists_const]
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    tauto
  have hC₁ : ∀ e : InnerEdge U Γ, C ∉ segment ℝ (Γ.tail e) (Γ.head e) := fun e he => by
    have hpos := Γ.thickness_pos e
    rw [ht.thickness e e.2.1 e.2.2] at hpos
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    exact hCt i (.inl (Set.mem_iUnion₂.2 ⟨_, hi, he⟩))
  have hC₂ : ∀ e : InnerEdge U Γ', C ∉ segment ℝ (Γ'.tail e) (Γ'.head e) := fun e he => by
    have hpos := Γ'.thickness_pos e
    rw [ht'.thickness e e.2.1 e.2.2] at hpos
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    exact hCt i (.inr (Set.mem_iUnion₂.2 ⟨_, hi, he⟩))
  have apex : ∀ (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4),
      ((1 / 2 : ℝ) • (a + b), (z + z') / 2) ∈ convexHull ℝ (Set.range (collarFan a b z z' j)) :=
    fun a b z z' j => subset_convexHull ℝ _ ⟨2, by fin_cases j <;> rfl⟩
  have hp : ∀ p ∈ localPieces U W, ∃ b, convexHull ℝ (Set.range p.1) ⊆ X b ∧ p.2 = K b ∧
      ∃ m ∈ convexHull ℝ (Set.range p.1), ∀ b', m ∈ X b' → b' = b := fun p hp => by
    rcases hW.hull_cases hU hΓ hΓ' hp with ⟨e, j, he, hk⟩ | ⟨e, j, he, hk⟩ | ⟨j, he, hk⟩ <;>
      rw [he]
    · refine ⟨.inl e, fun x hx => ?_, hk, _, apex _ _ _ _ j, ?_⟩
      · obtain ⟨h₁, h₂⟩ := wall_proj hx
        exact ⟨by rwa [segment_symm], by rwa [← segment_eq_Icc (by norm_num)]⟩
      · rintro (e' | e' | -) ⟨h₁, h₂⟩
        · rw [add_comm] at h₁
          exact congrArg _ (Subtype.ext (eq_of_middle_mem h₁))
        · norm_num at h₂
        · norm_num at h₂
    · refine ⟨.inr (.inl e), fun x hx => ?_, hk, _, apex _ _ _ _ j, ?_⟩
      · obtain ⟨h₁, h₂⟩ := wall_proj hx
        exact ⟨h₁, by rwa [← segment_eq_Icc (by norm_num), segment_symm]⟩
      · rintro (e' | e' | -) ⟨h₁, h₂⟩
        · norm_num at h₂
        · exact congrArg (fun e => Sum.inr (Sum.inl e)) (Subtype.ext (eq_of_middle_mem h₁))
        · norm_num at h₂
    · refine ⟨.inr (.inr ()), Set.prod_mono (Set.subset_iUnion (fun j =>
        convexHull ℝ (Set.range ![Q j, Q (j + 1), C])) j) subset_rfl, hk, (C, 1 / 2),
        ⟨subset_convexHull ℝ _ ⟨2, rfl⟩, rfl⟩, ?_⟩
      rintro (e' | e' | -) ⟨h₁, h₂⟩
      exacts [absurd h₁ (hC₁ e'), absurd h₁ (hC₂ e'), rfl]
  have hx : ∀ b, ∀ x ∈ X b, ∃ p ∈ localPieces U W, x ∈ convexHull ℝ (Set.range p.1) ∧
      convexHull ℝ (Set.range p.1) ⊆ X b := by
    obtain ⟨m₁, m₂, m₃⟩ := hW.exists_mem hU hQ hC
    rintro (e | e | -) x ⟨h₁, h₂⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ.head e) (Γ.tail e) 0
        (1 / 2) ⟨by rwa [segment_symm], by rwa [segment_eq_Icc (by norm_num)]⟩)
      obtain ⟨p, hp, he⟩ := m₁ e j
      refine ⟨p, hp, he ▸ hj, he ▸ fun y hy => ?_⟩
      obtain ⟨h₁, h₂⟩ := wall_proj hy
      exact ⟨by rwa [segment_symm], by rwa [← segment_eq_Icc (by norm_num)]⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ'.tail e) (Γ'.head e) 1
        (1 / 2) ⟨h₁, by rwa [segment_symm, segment_eq_Icc (by norm_num)]⟩)
      obtain ⟨p, hp, he⟩ := m₂ e j
      refine ⟨p, hp, he ▸ hj, he ▸ fun y hy => ?_⟩
      obtain ⟨h₁, h₂⟩ := wall_proj hy
      exact ⟨h₁, by rwa [← segment_eq_Icc (by norm_num), segment_symm]⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h₁
      obtain ⟨p, hp, he⟩ := m₃ j
      exact ⟨p, hp, he ▸ ⟨hj, h₂⟩, he ▸ Set.prod_mono (Set.subset_iUnion (fun j =>
        convexHull ℝ (Set.range ![Q j, Q (j + 1), C])) j) subset_rfl⟩
  obtain ⟨hth, hcommon⟩ := tiledPart_blocks (B := B) hp hx (by
    rintro (e | e | -)
    exacts [ht.thickness e e.2.1 e.2.2, ht'.thickness e e.2.1 e.2.2, hA.symm])
  have self : ∀ i, (⋃ b ∈ B i, X b) =
      wallSheet (t i) (t' i) {x ∈ polygonFan Q C | i ∈ A} := fun i => by
    simpa only [Set.inter_self, and_self] using hunion i i
  have common : ∀ i j, (⋃ b ∈ B i, X b) ∩ (⋃ b ∈ B j, X b) = ⋃ b ∈ B i ∩ B j, X b := fun i j => by
    refine subset_antisymm ?_ (Set.subset_inter (Set.biUnion_subset_biUnion_left fun _ h => h.1)
      (Set.biUnion_subset_biUnion_left fun _ h => h.2))
    rw [self, self, hunion]
    exact inter_wallSheet_subset (ht.meet i j) (ht'.meet i j) (hmeet i j)
  refine ⟨fun i => ⋃ b ∈ B i, X b, ⟨fun p h => ?_, hth, fun i j => ?_, fun i h hh => ?_⟩,
    fun i j => ?_⟩
  · obtain ⟨b, hb, -⟩ := hp p h
    refine hb.trans ?_
    rcases b with e | e | -
    · exact fun y hy => ⟨hy.2.1, hy.2.2.trans (by norm_num)⟩
    · exact fun y hy => ⟨le_trans (by norm_num) hy.2.1, hy.2.2⟩
    · rintro y ⟨-, hy : y.2 = 1 / 2⟩
      exact ⟨by rw [hy]; norm_num, by rw [hy]; norm_num⟩
  · rw [hcommon, common]
  · rw [self]
    exact isConnected_slice_wallSheet (ht.connected i) (ht'.connected i) (hmid i) hh
  · rw [common, hunion]
    exact ⟨fun x => mem_wallSheet_zero, fun x => mem_wallSheet_one, hq i j⟩

end IsPolygonShaped

section Straight

variable {U : Set (ℝ × ℝ)} {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
  (h : IsSubdivision Γ Γ' parent)
  (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e'))
include hends

/-- A triangle of a straight foam lies over one segment, with the middle of it and its thickness. -/
theorem exists_thickness_downFoam (t : Fin h.downFoam.numTriangles) : ∃ e,
    (∀ i, (h.downFoam.vertex t i).1 ∈ segment ℝ (Γ.tail e) (Γ.head e)) ∧
      (h.downFoam.vertex t 2).1 = Γ.segmentMiddle e ∧
      h.downFoam.thickness (h.downFoam.toFoam.facet t) = Γ.thickness e := by
  obtain ⟨e, hseg, hmid, -⟩ := exists_segment_downFoam h hends t
  refine ⟨e, hseg, hmid, ?_⟩
  obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  have hv : h.downFoam.vertex (subdivisionCell Γ Γ' u) =
      ![rimTail Γ Γ' false u, rimHead Γ Γ' false u, fanApex Γ Γ' false (cellFan Γ Γ' parent u)] :=
    subdivisionVertex_cell (parent := parent) (rev := false) u
  rw [hv] at hmid
  show subdivisionLabel Γ Γ' (subdivisionCell Γ Γ' u) = _
  have here : ∀ f, (fanApex Γ Γ' false (cellFan Γ Γ' parent u)).1 = Γ.segmentMiddle f → f = e :=
    fun f hf => Γ.segmentMiddle_injective (hf.symm.trans hmid)
  rcases u with ⟨f, l⟩ | ⟨f, l⟩ | ⟨f, l⟩ | f
  · obtain rfl := here f (by simp [cellFan, fanApex, PlaneWeb.segmentMiddle])
    simp [subdivisionLabel]
  · obtain rfl := here (parent f) (by simp [cellFan, fanApex, PlaneWeb.segmentMiddle, hends])
    simp [subdivisionLabel, h.thickness_eq]
  · obtain rfl := here f (by simp [cellFan, fanApex, PlaneWeb.segmentMiddle])
    simp [subdivisionLabel]
  · obtain rfl := here (parent f) (by simp [cellFan, fanApex, PlaneWeb.segmentMiddle])
    simp [subdivisionLabel, h.thickness_eq]

/-- **A straight foam is made of sheets**, the walls over the roads along which its segments run. -/
theorem hasRun_downFoam (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ)
    {t : Fin n → Set ((ℝ × ℝ) × (ℝ × ℝ))} (ht : IsRouted U Γ t) {q : Set Space → Prop}
    (hq : ∀ i j, q (road (t i ∩ t j) ×ˢ Set.Icc (0 : ℝ) 1)) :
    HasRun (localPieces U h.downFoam) t t q := by
  set W := h.downFoam with hW
  let X : InnerEdge U Γ → Set Space := fun e =>
    segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Set.Icc (0 : ℝ) 1
  let B : Fin n → Set (InnerEdge U Γ) := fun i => {e | (Γ.tail e, Γ.head e) ∈ t i}
  have hunion : ∀ i j, (⋃ b ∈ B i ∩ B j, X b) = road (t i ∩ t j) ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun i j => biUnion_walls ht _ i j
  have wall : ∀ s, ∃ e, convexHull ℝ (Set.range (W.vertex s)) ⊆
      segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Set.Icc (0 : ℝ) 1 ∧
      (W.vertex s 2).1 = Γ.segmentMiddle e ∧ W.thickness (W.toFoam.facet s) = Γ.thickness e := by
    intro s
    obtain ⟨e, hseg, hmid, hl⟩ := exists_thickness_downFoam h hends s
    refine ⟨e, convexHull_min ?_ ((convex_segment _ _).prod (convex_Icc _ _)), hmid, hl⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨hseg i, W.mem_slab _ (Finset.mem_image.2 ⟨(s, i), Finset.mem_univ _, rfl⟩)⟩
  have hp : ∀ p ∈ localPieces U W, ∃ b, convexHull ℝ (Set.range p.1) ⊆ X b ∧
      p.2 = Γ.thickness b ∧ ∃ m ∈ convexHull ℝ (Set.range p.1), ∀ b', m ∈ X b' → b' = b := by
    rintro p ⟨s, r, hall, h₁, h₂⟩
    obtain ⟨e, hsub, hmid, hl⟩ := wall s
    obtain ⟨e₀, -, hmid₀, hiff⟩ := exists_segment_downFoam_iff h hends hU hΓ s
    obtain rfl := Γ.segmentMiddle_injective (hmid₀.symm.trans hmid)
    rw [h₁, range_add, h₂]
    exact ⟨⟨e₀, hiff.1 hall⟩, hsub, hl, W.vertex s 2, subset_convexHull ℝ _ ⟨2, rfl⟩,
      fun e' he' => Subtype.ext (eq_of_middle_mem (hmid ▸ he'.1))⟩
  have hx : ∀ b, ∀ x ∈ X b, ∃ p ∈ localPieces U W, x ∈ convexHull ℝ (Set.range p.1) ∧
      convexHull ℝ (Set.range p.1) ⊆ X b := by
    intro e
    have closed : IsClosed (⋃ s ∈ {s | convexHull ℝ (Set.range (W.vertex s)) ⊆ X e},
        convexHull ℝ (Set.range (W.vertex s))) := ((Set.toFinite _).isCompact_biUnion fun s _ =>
      (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
    have inner : openSegment ℝ (Γ.tail e) (Γ.head e) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        ⋃ s ∈ {s | convexHull ℝ (Set.range (W.vertex s)) ⊆ X e},
          convexHull ℝ (Set.range (W.vertex s)) := by
      rintro ⟨y, w⟩ ⟨hy, hw⟩
      have hys := openSegment_subset_segment ℝ _ _ hy
      have hmem : (y, w) ∈ foamSupport W := by
        rw [hW, foamSupport_downFoam_renaming h hends]
        exact ⟨Set.mem_iUnion.2 ⟨e, hys⟩, hw⟩
      obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hmem
      obtain ⟨e', hsub, -⟩ := wall s
      obtain rfl : e' = e := by
        by_contra hne
        rcases (Γ.meet e e' (Ne.symm hne) ⟨hys, (hsub hs).1⟩).1 with q | q <;> subst q
        exacts [Γ.tail_ne_head e (left_mem_openSegment_iff.1 hy),
          Γ.tail_ne_head e (right_mem_openSegment_iff.1 hy)]
      exact Set.mem_iUnion₂.2 ⟨s, hsub, hs⟩
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 (closure_minimal inner closed (by
      rw [closure_prod_eq, closure_openSegment, isClosed_Icc.closure_eq]
      exact hx))
    refine ⟨(fun i => W.vertex s (i + 0), W.thickness (W.toFoam.facet s)), ⟨s, 0, fun i =>
      hU.segment_subset e.2.1 e.2.2 (hs (subset_convexHull ℝ _ ⟨i, rfl⟩)).1, rfl, rfl⟩, ?_, ?_⟩ <;>
      rw [range_add (W.vertex s)]
    exacts [hxs, hs]
  obtain ⟨hth, hcommon⟩ := tiledPart_blocks (B := B) hp hx fun e => ht.thickness e e.2.1 e.2.2
  have self : ∀ i, (⋃ b ∈ B i, X b) = road (t i) ×ˢ Set.Icc (0 : ℝ) 1 := fun i => by
    simpa only [Set.inter_self] using hunion i i
  have common : ∀ i j, (⋃ b ∈ B i, X b) ∩ (⋃ b ∈ B j, X b) = ⋃ b ∈ B i ∩ B j, X b := fun i j => by
    refine subset_antisymm ?_ (Set.subset_inter (Set.biUnion_subset_biUnion_left fun _ h => h.1)
      (Set.biUnion_subset_biUnion_left fun _ h => h.2))
    rw [self, self, hunion]
    exact fun x hx => ⟨ht.meet i j ⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  refine ⟨fun i => ⋃ b ∈ B i, X b, ⟨fun p h => ?_, hth, fun i j => ?_, fun i z hz => ?_⟩,
    fun i j => ?_⟩
  · obtain ⟨b, hb, -⟩ := hp p h
    exact fun y hy => (hb hy).2
  · rw [hcommon, common]
  · rw [self]
    convert ht.connected i using 1
    ext x
    exact and_iff_left hz
  · rw [common, hunion]
    exact ⟨fun x => and_iff_left (by norm_num), fun x => and_iff_left (by norm_num), hq i j⟩

end Straight

end FoamCat
