/-
Slab foams with their vertices renamed by a bijection of the plane.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamAssoc
import Canon.Lemmas.LinkPoly.FoamEvaluation.EvaluationIso
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarStar
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs

/-!
# Renamed slab foams

A slab foam only remembers which vertices are equal, except near the two planes, where it is the
product of its webs and turns by the right hand.  So a bijection of the plane that takes the
segments of one web to those of another, middle to middle, and keeps the orders of the segments
at the vertices takes slab foams with the one web at an end to slab foams with the other, however
it moves the rest.

* `GlFoam.PlaneWeb.IsRenaming`: the condition on the two webs.
* `GlFoam.DecoratedFoam.mapVertices`: a decorated foam with its vertices moved by an injection.
* `GlFoam.SlabFoam.rename`: the renamed slab foam.
-/

namespace GlFoam

open Triangulation

/-- A bijection of the plane applied at every height. -/
def planeMap (π : ℝ × ℝ ≃ ℝ × ℝ) : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ :=
  π.prodCongr (Equiv.refl ℝ)

/-- The bijection moves the plane and keeps the heights. -/
@[simp]
theorem planeMap_apply (π : ℝ × ℝ ≃ ℝ × ℝ) (v : (ℝ × ℝ) × ℝ) : planeMap π v = (π v.1, v.2) :=
  rfl

namespace PlaneWeb

/-- The bijection `π` of the plane takes the segments of `Γ` onto those of `Γ'`, middle to middle,
with their thicknesses, and at every point keeps the cyclic order of three segments. -/
structure IsRenaming (π : ℝ × ℝ ≃ ℝ × ℝ) (Γ Γ' : PlaneWeb) : Prop where
  /-- Every segment is taken to one. -/
  exists_image : ∀ e, ∃ e', Γ'.tail e' = π (Γ.tail e) ∧ Γ'.head e' = π (Γ.head e) ∧
    Γ'.thickness e' = Γ.thickness e
  /-- Every segment comes from one. -/
  exists_preimage : ∀ e', ∃ e, Γ'.tail e' = π (Γ.tail e) ∧ Γ'.head e' = π (Γ.head e) ∧
    Γ'.thickness e' = Γ.thickness e
  /-- Middles go to middles. -/
  middle : ∀ e, π (Γ.segmentMiddle e) = (1 / 2 : ℝ) • (π (Γ.tail e) + π (Γ.head e))
  /-- Three segments at a point keep their cyclic order. -/
  order : ∀ (p : ℝ × ℝ) (a b c : Γ.SegmentsAt p), a ≠ b → b ≠ c → c ≠ a →
    (TurnsLeft (Γ.farEnd a - p) (Γ.farEnd b - p) (Γ.farEnd c - p) ↔
      TurnsLeft (π (Γ.farEnd a) - π p) (π (Γ.farEnd b) - π p) (π (Γ.farEnd c) - π p))

variable {π : ℝ × ℝ ≃ ℝ × ℝ} {Γ Γ' : PlaneWeb}

/-- The empty web is taken to itself. -/
theorem isRenaming_empty (π : ℝ × ℝ ≃ ℝ × ℝ) : IsRenaming π empty empty where
  exists_image e := e.elim0
  exists_preimage e := e.elim0
  middle e := e.elim0
  order _ a := a.1.elim0

/-- The far end of the image of a segment at a point is the image of the far end. -/
theorem farEnd_image {p : ℝ × ℝ} (a : Γ.SegmentsAt p) (a' : Γ'.SegmentsAt (π p))
    (ht : Γ'.tail a'.1 = π (Γ.tail a.1)) (hh : Γ'.head a'.1 = π (Γ.head a.1)) :
    Γ'.farEnd a' = π (Γ.farEnd a) := by
  unfold farEnd
  simp only [ht, hh, π.injective.eq_iff]
  split_ifs <;> rfl

namespace IsRenaming

variable (h : IsRenaming π Γ Γ')

include h

/-- A renaming read backwards. -/
theorem symm : IsRenaming π.symm Γ' Γ where
  exists_image e' := by
    obtain ⟨e, ht, hh, hth⟩ := h.exists_preimage e'
    exact ⟨e, by simp [ht], by simp [hh], hth.symm⟩
  exists_preimage e := by
    obtain ⟨e', ht, hh, hth⟩ := h.exists_image e
    exact ⟨e', by simp [ht], by simp [hh], hth.symm⟩
  middle e' := by
    obtain ⟨e, ht, hh, -⟩ := h.exists_preimage e'
    rw [ht, hh, Equiv.symm_apply_apply, Equiv.symm_apply_apply, segmentMiddle, ht, hh, ← h.middle,
      Equiv.symm_apply_apply, segmentMiddle]
  order p' a' b' c' hab hbc hca := by
    obtain ⟨p, rfl⟩ := π.surjective p'
    have key : ∀ x' : Γ'.SegmentsAt (π p), ∃ x : Γ.SegmentsAt p,
        Γ'.tail x'.1 = π (Γ.tail x.1) ∧ Γ'.head x'.1 = π (Γ.head x.1) := fun x' => by
      obtain ⟨e, ht, hh, -⟩ := h.exists_preimage x'.1
      refine ⟨⟨e, ?_⟩, ht, hh⟩
      exact x'.2.imp (fun hx => π.injective (ht.symm.trans hx))
        fun hx => π.injective (hh.symm.trans hx)
    obtain ⟨a, a₁, a₂⟩ := key a'
    obtain ⟨b, b₁, b₂⟩ := key b'
    obtain ⟨c, c₁, c₂⟩ := key c'
    have hne : ∀ {x y : Γ.SegmentsAt p} {x' y' : Γ'.SegmentsAt (π p)},
        Γ'.tail x'.1 = π (Γ.tail x.1) → Γ'.head x'.1 = π (Γ.head x.1) →
        Γ'.tail y'.1 = π (Γ.tail y.1) → Γ'.head y'.1 = π (Γ.head y.1) → x' ≠ y' → x ≠ y := by
      rintro x y x' y' x₁ x₂ y₁ y₂ hne rfl
      exact hne (Subtype.ext (Γ'.eq_of_ends (by rw [x₁, x₂, y₁, y₂])))
    simp only [farEnd_image a a' a₁ a₂, farEnd_image b b' b₁ b₂, farEnd_image c c' c₁ c₂,
      Equiv.symm_apply_apply]
    exact (h.order p a b c (hne a₁ a₂ b₁ b₂ hab) (hne b₁ b₂ c₁ c₂ hbc)
      (hne c₁ c₂ a₁ a₂ hca)).symm

end IsRenaming

end PlaneWeb

/-- An injective map of the vertices is a map of triangulations. -/
theorem isTransport_map {α β : Type} {T : ℕ} (vertex : Fin T → Fin 3 → α)
    (next : Fin T × Fin 3 → Fin T × Fin 3) {φ : α → β} (hφ : Function.Injective φ) :
    IsTransport vertex next (fun t k => φ (vertex t k)) next id φ :=
  ⟨Function.injective_id, hφ, fun _ _ => rfl, fun _ => rfl⟩

namespace DecoratedFoam

variable {α β : Type} [DecidableEq α] [DecidableEq β] (F : DecoratedFoam α) {φ : α → β}
  (hφ : Function.Injective φ)

include hφ in
/-- Moved vertices leave the sides along the edges as they are. -/
theorem sidesAlong_mapVertices (s : Fin F.numTriangles × Fin 3) :
    sidesAlong (fun t k => φ (F.vertex t k)) s = sidesAlong F.vertex s := by
  ext x
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (isTransport_map F.vertex F.prev hφ).edge_map_eq_iff x s

include hφ in
/-- Moved vertices leave the thick sides as they are. -/
theorem isThick_mapVertices (s : Fin F.numTriangles × Fin 3) :
    IsThick (fun t k => φ (F.vertex t k)) F.prev s ↔ IsThick F.vertex F.prev s := by
  simp only [IsThick, IsBinding, F.sidesAlong_mapVertices hφ, tail, ne_eq, hφ.eq_iff]

include hφ in
/-- Moved vertices leave the joined triangles as they are. -/
theorem regularAdj_mapVertices (t t' : Fin F.numTriangles) :
    RegularAdj (fun t k => φ (F.vertex t k)) t t' ↔ RegularAdj F.vertex t t' := by
  refine and_congr_right fun _ => exists₂_congr fun k k' => and_congr ?_ ?_
  · exact (isTransport_map F.vertex F.prev hφ).edge_map_eq_iff (t, k) (t', k')
  · rw [Triangulation.IsRegular, Triangulation.IsRegular, F.sidesAlong_mapVertices hφ]

/-- The facet that a moved facet comes from. -/
def unmapFacet : Facet (fun t k => φ (F.vertex t k)) → Facet F.vertex :=
  Quot.map id fun _ _ h => (F.regularAdj_mapVertices hφ _ _).1 h

/-- A decorated foam with its vertices moved by an injection. -/
noncomputable def mapVertices : DecoratedFoam β where
  numTriangles := F.numTriangles
  vertex t k := φ (F.vertex t k)
  prev := F.prev
  vertex_injective t := hφ.comp (F.vertex_injective t)
  triangle_injective t t' h := F.triangle_injective (Finset.image_injective hφ (by
    simp only [Finset.image_image]
    exact h))
  sides_le s := by
    rw [F.sidesAlong_mapVertices hφ]
    exact F.sides_le s
  regular_opposite s s' hne he hr := congrArg φ (F.regular_opposite s s' hne
    (((isTransport_map F.vertex F.prev hφ).edge_map_eq_iff s' s).1 he)
    (by rwa [Triangulation.IsRegular, F.sidesAlong_mapVertices hφ] at hr))
  prev_of_not_binding s hs := F.prev_of_not_binding s
    (by rwa [IsBinding, F.sidesAlong_mapVertices hφ] at hs)
  prev_of_binding s hs := by
    rw [IsBinding, F.sidesAlong_mapVertices hφ] at hs
    obtain ⟨he, hne⟩ := F.prev_of_binding s hs
    exact ⟨((isTransport_map F.vertex F.prev hφ).edge_map_eq_iff _ s).2 he, hne⟩
  exists_thick s hs := by
    simp only [F.isThick_mapVertices hφ]
    exact F.exists_thick s (by rwa [IsBinding, F.sidesAlong_mapVertices hφ] at hs)
  thickness f := F.thickness (F.unmapFacet hφ f)
  thickness_pos f := F.thickness_pos _
  flow s hs := F.flow s ((F.isThick_mapVertices hφ s).1 hs)
  link v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact (isTransport_map F.vertex F.prev hφ).link_map (fun t' _ => ⟨t', rfl⟩)
      (F.link _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩))
  compatible v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact (isTransport_map F.vertex F.prev hφ).compatible_map (fun t' _ => ⟨t', rfl⟩)
      (F.compatible _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩))
  decoration f := F.decoration (F.unmapFacet hφ f)

end DecoratedFoam

/-- The thick sides along an edge that leaves a collar stand upright, and the third vertices of
the three triangles there are the middles of three different segments of the web. -/
theorem exists_upright_of_thick {F : Foam ((ℝ × ℝ) × ℝ)} {Γ : PlaneWeb}
    (fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles) (a b : Fin Γ.numEdges → ℝ × ℝ)
    (hab : ∀ e, (a e = Γ.tail e ∧ b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e))
    {z z' : ℝ} (hz : z ≠ z')
    (hfan : ∀ e j, ∃ r, ∀ k, F.vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan) {s : F.Side}
    (hs : IsThick F.vertex F.prev s) {p : ℝ × ℝ} (hp : (p, z) ∈ edge F.vertex s) :
    ∃ e₁ e₂ e₃ : Γ.SegmentsAt p, e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₃ ≠ e₁ ∧
      edge F.vertex s = s((p, z), (p, z')) ∧
      F.vertex s.1 (s.2 + 2) = (Γ.segmentMiddle e₁.1, (z + z') / 2) ∧
      F.vertex (F.prev s).1 ((F.prev s).2 + 2) = (Γ.segmentMiddle e₂.1, (z + z') / 2) ∧
      F.vertex (F.prev (F.prev s)).1 ((F.prev (F.prev s)).2 + 2) =
        (Γ.segmentMiddle e₃.1, (z + z') / 2) := by
  classical
  obtain ⟨top, side, hst⟩ := exists_isCollarStar fan a b hab hz hfan hcover p
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hp
  have hcard : (sidesAlong F.vertex s).card = 3 := hs.1
  rw [card_sidesAlong_eq F.vertex_injective hw] at hcard
  have hwne : w ≠ (p, z) := by
    intro e
    subst e
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := Sym2.eq_iff.1 hw <;>
      exact absurd (F.vertex_injective s.1 (h₁.trans h₂.symm)) (by omega)
  -- the other end is the tip
  obtain rfl : w = (p, z') := by
    by_contra hne
    obtain ⟨h₁, h₂⟩ := mem_range_of_edge hw
    have hx : ∀ t, (p, z) ∈ Set.range (F.vertex t) → w ∈ Set.range (F.vertex t) →
        ∃ x, (t = top x ∨ t = side x) ∧
          (w = (Γ.segmentMiddle x.1, (z + z') / 2) ∨ w = (Γ.farEnd x, z)) := by
      intro t ht htw
      obtain ⟨x, rfl | rfl⟩ := hst.exhaust t ht
      · rw [hst.range_top] at htw
        rcases htw with h | h | h
        exacts [absurd h hwne, ⟨x, Or.inl rfl, Or.inl h⟩, ⟨x, Or.inl rfl, Or.inr h⟩]
      · rw [hst.range_side] at htw
        rcases htw with h | h | h
        exacts [absurd h hwne, ⟨x, Or.inr rfl, Or.inl h⟩, absurd h hne]
    obtain ⟨e, -, he⟩ := hx _ h₁ h₂
    have hsmall : ∃ t₁ t₂, ∀ t, (p, z) ∈ Set.range (F.vertex t) ∧ w ∈ Set.range (F.vertex t) →
        t = t₁ ∨ t = t₂ := by
      refine ⟨top e, side e, fun t ⟨ht, htw⟩ => ?_⟩
      obtain ⟨x, hx, hxw⟩ := hx t ht htw
      obtain rfl : x = e := by
        rcases hxw with h | h <;> rcases he with h' | h' <;> have h'' := h.symm.trans h'
        · exact Subtype.ext (Γ.segmentMiddle_injective (congrArg Prod.fst h''))
        · exact absurd (congrArg Prod.snd h'') fun h₃ => hz (by linarith)
        · exact absurd (congrArg Prod.snd h'') fun h₃ => hz (by linarith)
        · exact Γ.farEnd_injective (congrArg Prod.fst h'')
      exact hx
    obtain ⟨t₁, t₂, ht⟩ := hsmall
    have hle : Nat.card {t // (p, z) ∈ Set.range (F.vertex t) ∧ w ∈ Set.range (F.vertex t)} ≤
        ({t₁, t₂} : Finset (Fin F.numTriangles)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card fun t h => ?_
      simpa using ht t (Finset.mem_filter.1 h).2
    have := (Finset.card_le_two (a := t₁) (b := t₂))
    omega
  -- the three sides
  have hthird : ∀ x : F.Side, edge F.vertex x = edge F.vertex s → ∃ e : Γ.SegmentsAt p,
      x.1 = side e ∧ F.vertex x.1 (x.2 + 2) = (Γ.segmentMiddle e.1, (z + z') / 2) := by
    intro x hx
    obtain ⟨e, he⟩ := (hst.both_iff _).1 (mem_range_of_edge (hx.trans hw))
    refine ⟨e, he, ?_⟩
    have hd : ∀ f : Bool, dartPoint F.vertex (x, f) = (p, z) →
        IsDartAt F.vertex (side e) (p, z) (p, z') (x, f) := fun f hf => ⟨he, hf, hx.trans hw⟩
    rcases Sym2.eq_iff.1 (hx.trans hw) with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact hst.apex_eq (hd true h₁)
    · exact hst.apex_eq (hd false h₂)
  obtain ⟨n₁, n₂, n₃, -⟩ := Foam.sidesAlong_of_binding hs.1
  have d₁ := Foam.edge_prev hs.1
  have d₂ := (Foam.edge_prev (Foam.isBinding_prev hs.1)).trans d₁
  obtain ⟨e₁, t₁, v₁⟩ := hthird s rfl
  obtain ⟨e₂, t₂, v₂⟩ := hthird _ d₁
  obtain ⟨e₃, t₃, v₃⟩ := hthird _ d₂
  have hdiff : ∀ {x y : F.Side} {e : Γ.SegmentsAt p}, edge F.vertex x = edge F.vertex y →
      x.1 = side e → y.1 = side e → x = y := by
    rintro ⟨t, k⟩ ⟨t', k'⟩ e hxy (rfl : t = _) (rfl : t' = _)
    rw [side_unique F.vertex_injective hxy]
  exact ⟨e₁, e₂, e₃, fun h => n₁ (hdiff d₁ t₂ (h ▸ t₁)),
    fun h => n₃ (hdiff (d₂.trans d₁.symm) t₃ (h ▸ t₂)), fun h => n₂ (hdiff d₂ t₃ (h ▸ t₁)),
    hw, v₁, v₂, v₃⟩

namespace SlabFoam

variable {π : ℝ × ℝ ≃ ℝ × ℝ} {Γ₀ Γ₁ Δ₀ Δ₁ : PlaneWeb}

/-- A bijection that takes the middle of two points to the middle of their images takes the fan
between them to the fan between the images. -/
theorem planeMap_collarFan {a b : ℝ × ℝ}
    (hm : π ((1 / 2 : ℝ) • (a + b)) = (1 / 2 : ℝ) • (π a + π b)) (z z' : ℝ) (j : Fin 4)
    (k : Fin 3) : planeMap π (collarFan a b z z' j k) = collarFan (π a) (π b) z z' j k := by
  fin_cases j <;> fin_cases k <;> first | rfl | exact Prod.ext hm rfl

/-- A collar over a web goes to a collar over the renamed web. -/
theorem collar_rename {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {th : Fin T → ℕ}
    {Γ Δ : PlaneWeb} (hΓ : PlaneWeb.IsRenaming π Γ Δ)
    (fan : Fin Γ.numEdges × Fin 4 → Fin T) {z z' : ℝ} (flip : Bool)
    (hfan : ∀ e j, th (fan (e, j)) = Γ.thickness e ∧ ∃ r, ∀ k, vertex (fan (e, j)) (k + r) =
      collarFan (cond flip (Γ.head e) (Γ.tail e)) (cond flip (Γ.tail e) (Γ.head e)) z z' j k)
    (hcover : ∀ t k, (vertex t k).2 = z → t ∈ Set.range fan) :
    ∃ fan' : Fin Δ.numEdges × Fin 4 → Fin T,
      (∀ e j, th (fan' (e, j)) = Δ.thickness e ∧ ∃ r, ∀ k,
        planeMap π (vertex (fan' (e, j)) (k + r)) =
        collarFan (cond flip (Δ.head e) (Δ.tail e)) (cond flip (Δ.tail e) (Δ.head e)) z z' j k) ∧
      ∀ t k, (planeMap π (vertex t k)).2 = z → t ∈ Set.range fan' := by
  choose src hsrc using hΓ.exists_preimage
  refine ⟨fun x => fan (src x.1, x.2), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨ht, hh, hth⟩ := hsrc e
    obtain ⟨h₁, r, hr⟩ := hfan (src e) j
    refine ⟨h₁.trans hth.symm, r, fun k => ?_⟩
    rw [hr]
    have hm := hΓ.middle (src e)
    rw [PlaneWeb.segmentMiddle] at hm
    cases flip <;> simp only [cond_true, cond_false, ht, hh]
    · exact planeMap_collarFan hm z z' j k
    · refine planeMap_collarFan ?_ z z' j k
      rw [add_comm, hm, add_comm]
  · obtain ⟨⟨e, j⟩, rfl⟩ := hcover t k hk
    obtain ⟨e', ht, hh, -⟩ := hΓ.exists_image e
    refine ⟨(e', j), ?_⟩
    obtain ⟨ht', hh', -⟩ := hsrc e'
    show fan (src e', j) = fan (e, j)
    rw [Γ.eq_of_ends (e := src e') (e' := e) (by
      rw [π.injective (ht'.symm.trans ht), π.injective (hh'.symm.trans hh)])]

/-- At a thick side that leaves a collar the renamed foam keeps the right-hand order. -/
theorem rightHandOrder_rename {F : Foam ((ℝ × ℝ) × ℝ)} {Γ Δ : PlaneWeb}
    (hΓ : PlaneWeb.IsRenaming π Γ Δ) (fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles)
    (a b : Fin Γ.numEdges → ℝ × ℝ)
    (hab : ∀ e, (a e = Γ.tail e ∧ b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e))
    {z z' : ℝ} (hz : z ≠ z')
    (hfan : ∀ e j, ∃ r, ∀ k, F.vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan) {s : F.Side}
    (hs : IsThick F.vertex F.prev s) {p : ℝ × ℝ} (hp : (p, z) ∈ edge F.vertex s)
    (ho : RightHandOrder (tail F.vertex s - head F.vertex s)
      (F.vertex s.1 (s.2 + 2) - head F.vertex s)
      (F.vertex (F.prev s).1 ((F.prev s).2 + 2) - head F.vertex s)
      (F.vertex (F.prev (F.prev s)).1 ((F.prev (F.prev s)).2 + 2) - head F.vertex s)) :
    RightHandOrder (planeMap π (tail F.vertex s) - planeMap π (head F.vertex s))
      (planeMap π (F.vertex s.1 (s.2 + 2)) - planeMap π (head F.vertex s))
      (planeMap π (F.vertex (F.prev s).1 ((F.prev s).2 + 2)) - planeMap π (head F.vertex s))
      (planeMap π (F.vertex (F.prev (F.prev s)).1 ((F.prev (F.prev s)).2 + 2)) -
        planeMap π (head F.vertex s)) := by
  obtain ⟨e₁, e₂, e₃, n₁, n₂, n₃, he, v₁, v₂, v₃⟩ :=
    exists_upright_of_thick fan a b hab hz hfan hcover hs hp
  have hmid : ∀ e : Γ.SegmentsAt p,
      Γ.segmentMiddle e.1 - p = (1 / 2 : ℝ) • (Γ.farEnd e - p) ∧
        π (Γ.segmentMiddle e.1) - π p = (1 / 2 : ℝ) • (π (Γ.farEnd e) - π p) := by
    intro e
    rw [hΓ.middle]
    unfold PlaneWeb.farEnd PlaneWeb.segmentMiddle
    split_ifs with h
    · rw [h]; constructor <;> module
    · rw [e.2.resolve_left h]; constructor <;> module
  have order : ∀ x y w : Γ.SegmentsAt p, x ≠ y → y ≠ w → w ≠ x →
      (TurnsLeft (Γ.segmentMiddle x.1 - p) (Γ.segmentMiddle y.1 - p) (Γ.segmentMiddle w.1 - p) ↔
        TurnsLeft (π (Γ.segmentMiddle x.1) - π p) (π (Γ.segmentMiddle y.1) - π p)
          (π (Γ.segmentMiddle w.1) - π p)) := by
    intro x y w h₁ h₂ h₃
    simp only [(hmid _).1, (hmid _).2, turnsLeft_smul (by norm_num : (0 : ℝ) < 1 / 2)]
    exact hΓ.order p x y w h₁ h₂ h₃
  have hv : ∀ (m q : ℝ × ℝ) (c w : ℝ), ((m, c) : (ℝ × ℝ) × ℝ) - (q, w) = (m - q, c - w) :=
    fun _ _ _ _ => rfl
  rw [v₁, v₂, v₃] at ho ⊢
  rcases Sym2.eq_iff.1 he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
  · rw [ht, hh, hv, hv, hv, hv, sub_self, Prod.zero_eq_mk,
      rightHandOrder_upright (sub_ne_zero.2 (by first | exact hz | exact hz.symm))] at ho
    simp only [ht, hh, planeMap_apply, hv, sub_self, Prod.zero_eq_mk]
    rw [rightHandOrder_upright (sub_ne_zero.2 (by first | exact hz | exact hz.symm))]
    split_ifs at ho ⊢
    · exact (order e₁ e₂ e₃ n₁ n₂ n₃).1 ho
    · exact (order e₁ e₃ e₂ n₃.symm n₂.symm n₁.symm).1 ho

/-- A slab foam with its vertices renamed, from the renamed bottom web to the renamed top web. -/
noncomputable def rename (F : SlabFoam Γ₀ Γ₁) (h₀ : PlaneWeb.IsRenaming π Γ₀ Δ₀)
    (h₁ : PlaneWeb.IsRenaming π Γ₁ Δ₁) : SlabFoam Δ₀ Δ₁ where
  toDecoratedFoam := F.toDecoratedFoam.mapVertices (planeMap π).injective
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact F.height_mem t k
  lower_collar := by
    obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.lower_collar
    obtain ⟨fan', h', hc'⟩ := collar_rename (th := fun t => F.thickness (F.toFoam.facet t)) h₀ fan
      true hfan hcover
    exact ⟨ε, hε, fan', h', hc'⟩
  upper_collar := by
    obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.upper_collar
    obtain ⟨fan', h', hc'⟩ := collar_rename (th := fun t => F.thickness (F.toFoam.facet t)) h₁ fan
      false hfan hcover
    exact ⟨ε, hε, fan', h', hc'⟩
  boundary_mem_planes s hs := F.boundary_mem_planes s (by
    rwa [IsBoundary,
      show sidesAlong (F.toDecoratedFoam.mapVertices (planeMap π).injective).vertex s =
        sidesAlong F.vertex s from
          F.toDecoratedFoam.sidesAlong_mapVertices (planeMap π).injective s] at hs)
  rightHand s hs hv := by
    have hs' := (F.toDecoratedFoam.isThick_mapVertices (planeMap π).injective s).1 hs
    obtain ⟨v, hv, hh⟩ := hv
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ edge F.vertex s, planeMap π w = v := by
      rw [show edge (F.toDecoratedFoam.mapVertices (planeMap π).injective).vertex s =
        (edge F.vertex s).map (planeMap π) from rfl, Sym2.mem_map] at hv
      exact hv
    have ho := F.rightHand s hs' ⟨w, hw, hh⟩
    obtain ⟨q, c⟩ := w
    rcases hh with rfl | rfl
    · obtain ⟨ε, ⟨hε, -⟩, fan, hfan, hcover⟩ := F.lower_collar
      exact rightHandOrder_rename h₀ fan Γ₀.head Γ₀.tail (fun _ => Or.inr ⟨rfl, rfl⟩)
        (show (0 : ℝ) ≠ ε from hε.ne) (fun e j => (hfan e j).2) hcover hs' hw ho
    · obtain ⟨ε, ⟨hε, -⟩, fan, hfan, hcover⟩ := F.upper_collar
      exact rightHandOrder_rename h₁ fan Γ₁.tail Γ₁.head (fun _ => Or.inl ⟨rfl, rfl⟩)
        (show (1 : ℝ) ≠ 1 - ε by linarith) (fun e j => (hfan e j).2) hcover hs' hw ho

end SlabFoam

end GlFoam
