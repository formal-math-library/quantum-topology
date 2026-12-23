/-
Slab foams turned upside down.
-/
import Canon.Lemmas.FurtherTheory.MembraneVariants
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMirror

/-!
# Slab foams turned upside down

A slab foam from `Γ` to `Γ'`, reflected in the middle plane and with its triangles oriented the
other way, is one from `Γ'` to `Γ`.  Its colourings are the same, with the same surfaces, and the
positive arcs run backwards.

* `FoamCat.overturned`: the foam turned upside down.
* `FoamCat.turnedFoam`: a foam between webs turned upside down lies in space again.
* `FoamCat.openCircleCount_upended`: the circles are the same.
-/

open GlFoam Triangulation FurtherTheory.Membrane

namespace FoamCat

section Backwards

variable {α : Type} {T : ℕ} (vertex : Fin T → Fin 3 → α)

/-- The triangles with their vertices in the opposite order. -/
def backwards (t : Fin T) (k : Fin 3) : α := vertex t (-k)

/-- The place of a side when its triangle is read backwards. -/
def sideBack : Fin T × Fin 3 ≃ Fin T × Fin 3 where
  toFun s := (s.1, -s.2 - 1)
  invFun s := (s.1, -s.2 - 1)
  left_inv s := by simp
  right_inv s := by simp

@[simp]
theorem sideBack_sideBack (s : Fin T × Fin 3) : sideBack (sideBack s) = s :=
  sideBack.left_inv s

@[simp]
theorem sideBack_fst (s : Fin T × Fin 3) : (sideBack s).1 = s.1 := rfl

@[simp]
theorem tail_backwards (s : Fin T × Fin 3) :
    tail (backwards vertex) (sideBack s) = head vertex s := by
  simp [tail, head, backwards, sideBack, add_comm]

@[simp]
theorem head_backwards (s : Fin T × Fin 3) :
    head (backwards vertex) (sideBack s) = tail vertex s := by
  simp [tail, head, backwards, sideBack]

@[simp]
theorem edge_backwards (s : Fin T × Fin 3) :
    edge (backwards vertex) (sideBack s) = edge vertex s := by
  rw [edge, tail_backwards, head_backwards, Sym2.eq_swap, edge]

/-- The vertices of a triangle are the same. -/
@[simp]
theorem range_backwards (t : Fin T) : Set.range (backwards vertex t) = Set.range (vertex t) :=
  (Equiv.neg (Fin 3)).surjective.range_comp (vertex t)

/-- The neighbours of a vertex are the same. -/
theorem neighbours_backwards (v : α) : neighbours (backwards vertex) v = neighbours vertex v := by
  ext w
  exact ⟨fun ⟨s, h⟩ => ⟨sideBack s, by
      rw [← h, ← edge_backwards vertex (sideBack s), sideBack_sideBack]⟩,
    fun ⟨s, h⟩ => ⟨sideBack s, by rw [edge_backwards, h]⟩⟩

/-- The link of a vertex is the same. -/
def linkBackwards (v : α) : linkGraph vertex v ≃g linkGraph (backwards vertex) v where
  toEquiv := Equiv.setCongr (neighbours_backwards vertex v).symm
  map_rel_iff' := by simp [linkGraph, Subtype.ext_iff]

/-- An end of a side when its triangle is read backwards. -/
def dartBack : (Fin T × Fin 3) × Bool ≃ (Fin T × Fin 3) × Bool :=
  sideBack.prodCongr Equiv.boolNot

@[simp]
theorem dartBack_apply (d : (Fin T × Fin 3) × Bool) : dartBack d = (sideBack d.1, !d.2) := rfl

/-- The ends of the sides are the same. -/
theorem dartPoint_backwards (d : (Fin T × Fin 3) × Bool) :
    dartPoint (backwards vertex) (dartBack d) = dartPoint vertex d := by
  obtain ⟨s, b⟩ := d
  cases b <;> simp [dartPoint]

/-- Triangles are crossed in the same way. -/
theorem otherCorner_dartBack (d : (Fin T × Fin 3) × Bool) :
    otherCorner (dartBack d) = dartBack (otherCorner d) := by
  obtain ⟨⟨t, k⟩, b⟩ := d
  cases b <;> simp [otherCorner, sideBack, sub_eq_add_neg, add_comm]

variable [DecidableEq α]

@[simp]
theorem card_sidesAlong_backwards (s : Fin T × Fin 3) :
    (sidesAlong (backwards vertex) (sideBack s)).card = (sidesAlong vertex s).card := by
  refine (Finset.card_equiv sideBack fun x => ?_).symm
  simp [sidesAlong]

/-- Bindings stay bindings. -/
theorem isBinding_backwards (s : Fin T × Fin 3) :
    IsBinding (backwards vertex) (sideBack s) ↔ IsBinding vertex s := by
  rw [IsBinding, card_sidesAlong_backwards, IsBinding]

/-- Regular sides stay regular. -/
theorem isRegular_backwards (s : Fin T × Fin 3) :
    Triangulation.IsRegular (backwards vertex) (sideBack s) ↔ Triangulation.IsRegular vertex s := by
  rw [Triangulation.IsRegular, card_sidesAlong_backwards, Triangulation.IsRegular]

/-- The boundary stays. -/
theorem isBoundary_backwards (s : Fin T × Fin 3) :
    IsBoundary (backwards vertex) (sideBack s) ↔ IsBoundary vertex s := by
  rw [IsBoundary, card_sidesAlong_backwards, IsBoundary]

/-- The neighbours of a triangle in its facet are the same. -/
theorem regularAdj_backwards (t t' : Fin T) :
    RegularAdj (backwards vertex) t t' ↔ RegularAdj vertex t t' := by
  refine and_congr_right fun _ => ⟨fun ⟨k, k', h, hr⟩ => ?_, fun ⟨k, k', h, hr⟩ => ?_⟩
  · refine ⟨-k - 1, -k' - 1, ?_, ?_⟩
    · have e := edge_backwards vertex (t, -k - 1)
      have e' := edge_backwards vertex (t', -k' - 1)
      simp [sideBack] at e e'
      rw [← e, ← e', h]
    · have e := isRegular_backwards vertex (t, -k - 1)
      simp [sideBack] at e
      exact e.1 hr
  · refine ⟨-k - 1, -k' - 1, ?_, ?_⟩
    · have e := edge_backwards vertex (t, k)
      have e' := edge_backwards vertex (t', k')
      simp only [sideBack, Equiv.coe_fn_mk] at e e'
      rw [e, e', h]
    · exact (isRegular_backwards vertex (t, k)).2 hr

end Backwards

section Foam

variable {α : Type} [DecidableEq α] (F : Foam α)

/-- The cyclic orders of a foam whose triangles are read backwards. -/
def prevBack (s : Fin F.numTriangles × Fin 3) : Fin F.numTriangles × Fin 3 :=
  sideBack (F.prev (F.prev (sideBack s)))

@[simp]
theorem prevBack_sideBack (s : Fin F.numTriangles × Fin 3) :
    prevBack F (sideBack s) = sideBack (F.prev (F.prev s)) := by
  rw [prevBack, sideBack_sideBack]

/-- Two steps back. -/
theorem prevBack_prevBack (s : Fin F.numTriangles × Fin 3) :
    prevBack F (prevBack F (sideBack s)) = sideBack (F.prev s) := by
  rw [prevBack_sideBack, prevBack_sideBack, turned_turned]

/-- Thick sides stay thick. -/
theorem isThick_backwards (s : Fin F.numTriangles × Fin 3) :
    IsThick (backwards F.vertex) (prevBack F) (sideBack s) ↔ IsThick F.vertex F.prev s := by
  unfold IsThick
  rw [isBinding_backwards, prevBack_prevBack, prevBack_sideBack, tail_backwards, tail_backwards,
    tail_backwards]
  refine and_congr_right fun hs => ?_
  have ends : ∀ x, edge F.vertex x = edge F.vertex s →
      (head F.vertex x ≠ head F.vertex s ↔ tail F.vertex x ≠ tail F.vertex s) := fun x hx => by
    have h₁ : tail F.vertex s ≠ head F.vertex s := fun e =>
      absurd (F.vertex_injective _ e) (by simp)
    rcases Sym2.eq_iff.1 hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exacts [⟨fun h => absurd rfl h, fun h => absurd rfl h⟩, ne_comm]
  rw [ends _ ((F.prev_of_binding _ (binding_prev F hs)).1.trans (F.prev_of_binding _ hs).1),
    ends _ (F.prev_of_binding _ hs).1]
  exact and_comm

/-- The turns are the same. -/
theorem turnsTo_backwards (d d' : (Fin F.numTriangles × Fin 3) × Bool) :
    TurnsTo (backwards F.vertex) (prevBack F) (dartBack d) (dartBack d') ↔
      TurnsTo F.vertex F.prev d d' := by
  obtain ⟨s, b⟩ := d
  obtain ⟨s', b'⟩ := d'
  unfold TurnsTo
  rw [dartPoint_backwards, dartPoint_backwards]
  simp only [dartBack_apply, edge_backwards, isBinding_backwards, isBoundary_backwards,
    isThick_backwards, turned_turned, prevBack_sideBack, sideBack.injective.eq_iff, ne_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr (forall_congr' fun _ => ?_)
    Iff.rfl
  cases b <;> simp <;> tauto

/-- The regions of the sphere about a vertex are the same. -/
def faceBackwards (v : α) : LinkFace F.vertex F.prev v ≃
    LinkFace (backwards F.vertex) (prevBack F) v :=
  Quot.congr (dartBack.subtypeEquiv fun d => by rw [dartPoint_backwards]) fun d d' => by
    show TurnsTo F.vertex F.prev (otherCorner d.1) d'.1 ↔
      TurnsTo (backwards F.vertex) (prevBack F) (otherCorner (dartBack d.1)) (dartBack d'.1)
    rw [otherCorner_dartBack, turnsTo_backwards]

/-- The facet that a facet comes from when the triangles are read backwards. -/
def facetBack : Facet (backwards F.vertex) → Facet F.vertex :=
  Quot.map id fun _ _ h => (regularAdj_backwards F.vertex _ _).1 h

/-- A foam with its triangles read backwards, so that its facets are oriented the other way. -/
def reversedFoam : Foam α where
  numTriangles := F.numTriangles
  vertex := backwards F.vertex
  prev := prevBack F
  vertex_injective t := (F.vertex_injective t).comp neg_injective
  triangle_injective t t' h := F.triangle_injective (Finset.coe_injective (by
    have h' := congrArg (fun s : Finset α => (s : Set α)) h
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_backwards] using h'))
  sides_le s := by
    obtain ⟨s, rfl⟩ := sideBack.surjective s
    rw [card_sidesAlong_backwards]
    exact F.sides_le s
  regular_opposite s s' hne he hr := by
    obtain ⟨s, rfl⟩ := sideBack.surjective s
    obtain ⟨s', rfl⟩ := sideBack.surjective s'
    rw [edge_backwards, edge_backwards] at he
    rw [isRegular_backwards] at hr
    rw [tail_backwards, head_backwards]
    exact (F.regular_opposite s' s (fun e => hne (congrArg _ e.symm)) he.symm (by
      rwa [Triangulation.IsRegular, sidesAlong, he])).symm
  prev_of_not_binding s hs := by
    obtain ⟨s, rfl⟩ := sideBack.surjective s
    rw [isBinding_backwards] at hs
    rw [prevBack_sideBack, F.prev_of_not_binding s hs, F.prev_of_not_binding s hs]
  prev_of_binding s hs := by
    obtain ⟨s, rfl⟩ := sideBack.surjective s
    rw [isBinding_backwards] at hs
    obtain ⟨he, hne, h3⟩ := F.prev_of_binding s hs
    rw [prevBack_prevBack, prevBack_sideBack, edge_backwards, edge_backwards, prevBack_sideBack,
      h3]
    exact ⟨(F.prev_of_binding _ (binding_prev F hs)).1.trans he,
      fun e => hne (by rw [← congrArg F.prev (sideBack.injective e), h3]), rfl⟩
  exists_thick s hs := by
    obtain ⟨s, rfl⟩ := sideBack.surjective s
    rw [isBinding_backwards] at hs
    rw [prevBack_prevBack, prevBack_sideBack, isThick_backwards, isThick_backwards,
      isThick_backwards]
    exact (F.exists_thick s hs).imp_right Or.symm
  thickness f := F.thickness (facetBack F f)
  thickness_pos f := F.thickness_pos _
  flow s hs := by
    obtain ⟨s, rfl⟩ := sideBack.surjective s
    rw [prevBack_prevBack, prevBack_sideBack]
    exact (F.flow s ((isThick_backwards F s).1 hs)).trans (add_comm _ _)
  link v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact (F.link _ (Finset.mem_image.2 ⟨(t, -k), Finset.mem_univ _, rfl⟩)).imp
      (.of_iso (linkBackwards F.vertex _)) (.of_iso (linkBackwards F.vertex _))
  compatible v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    have h := F.compatible _ (Finset.mem_image.2 ⟨(t, -k), Finset.mem_univ _, rfl⟩)
    unfold IsCompatibleAt at h ⊢
    rw [neighbours_backwards, ← Nat.card_congr (faceBackwards F _)]
    refine h.trans (congrArg (fun s => s + 2) (congrArg Finset.card (Finset.filter_congr
      fun t' _ => ?_)))
    exact (Equiv.neg (Fin 3)).exists_congr_left

end Foam

/-- Reading the triangles backwards in the reflected slab keeps the Euler characteristics. -/
theorem eulerChar_turnOver {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (A : Finset (Fin T)) :
    eulerChar (fun t k => turnOver (backwards vertex t k)) A = eulerChar vertex A := by
  have h₁ : ((A ×ˢ Finset.univ).image fun s =>
      tail (fun t k => turnOver (backwards vertex t k)) s) =
      ((A ×ˢ Finset.univ).image fun s => tail vertex s).image turnOver := by
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨⟨t, k⟩, ht, rfl⟩
      exact ⟨(t, -k), ht, rfl⟩
    · rintro ⟨⟨t, k⟩, ht, rfl⟩
      exact ⟨(t, -k), ht, congrArg (fun k => turnOver (vertex t k)) (neg_neg k)⟩
  have h₂ : ((A ×ˢ Finset.univ).image fun s =>
      edge (fun t k => turnOver (backwards vertex t k)) s) =
      ((A ×ˢ Finset.univ).image fun s => edge vertex s).image (Sym2.map turnOver) := by
    have e : ∀ s, edge (fun t k => turnOver (backwards vertex t k)) (sideBack s) =
        (edge vertex s).map turnOver := fun s =>
      congrArg (Sym2.map turnOver) (edge_backwards vertex s)
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨sideBack s, hs, by rw [← e, sideBack_sideBack]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨sideBack s, hs, e s⟩
  unfold eulerChar
  rw [h₁, h₂, Finset.card_image_of_injective _ turnOver_injective,
    Finset.card_image_of_injective _ (Sym2.map.injective turnOver_injective)]

section Slab

variable (F : DecoratedFoam ((ℝ × ℝ) × ℝ))

/-- A decorated foam with its facets oriented the other way and the cyclic orders kept. -/
noncomputable def reoriented : DecoratedFoam ((ℝ × ℝ) × ℝ) where
  toFoam := reversedFoam (turned F.toFoam)
  decoration f := F.decoration (facetBack (turned F.toFoam) f)

/-- A decorated foam in the slab turned upside down: reflected in the middle plane, its facets
oriented the other way. -/
noncomputable def upended : DecoratedFoam ((ℝ × ℝ) × ℝ) :=
  (reoriented F).mapVertices turnOver_injective

/-- A side upside down. -/
def upendedSide : Fin F.numTriangles × Fin 3 ≃ Fin (upended F).numTriangles × Fin 3 :=
  sideBack

/-- The cyclic orders are the same. -/
theorem upended_prev (s : Fin F.numTriangles × Fin 3) :
    (upended F).prev (upendedSide F s) = upendedSide F (F.prev s) := by
  show sideBack (F.prev (F.prev (F.prev (F.prev (sideBack (sideBack s)))))) = sideBack (F.prev s)
  rw [sideBack_sideBack, turned_turned]

/-- Sides start where they ended. -/
theorem upended_tail (s : Fin F.numTriangles × Fin 3) :
    tail (upended F).vertex (upendedSide F s) = turnOver (head F.vertex s) :=
  congrArg turnOver (tail_backwards F.vertex s)

/-- Sides end where they started. -/
theorem upended_head (s : Fin F.numTriangles × Fin 3) :
    head (upended F).vertex (upendedSide F s) = turnOver (tail F.vertex s) :=
  congrArg turnOver (head_backwards F.vertex s)

/-- The vertices opposite to the sides. -/
theorem upended_third (s : Fin F.numTriangles × Fin 3) :
    (upended F).vertex (upendedSide F s).1 ((upendedSide F s).2 + 2) =
      turnOver (F.vertex s.1 (s.2 + 2)) := by
  show turnOver (F.vertex s.1 (-(-s.2 - 1 + 2))) = _
  rw [show ∀ k : Fin 3, -(-k - 1 + 2) = k + 2 by decide]

/-- Thick sides stay thick. -/
theorem isThick_upended (s : Fin F.numTriangles × Fin 3) :
    IsThick (upended F).vertex (upended F).prev (upendedSide F s) ↔ IsThick F.vertex F.prev s :=
  ((reoriented F).isThick_mapVertices turnOver_injective _).trans
    ((isThick_backwards (turned F.toFoam) s).trans (isThick_turned F.toFoam s))

/-- The sides along an edge are as many. -/
theorem card_sidesAlong_upended (s : Fin F.numTriangles × Fin 3) :
    (sidesAlong (upended F).vertex (upendedSide F s)).card = (sidesAlong F.vertex s).card :=
  (congrArg Finset.card ((reoriented F).sidesAlong_mapVertices turnOver_injective _)).trans
    (card_sidesAlong_backwards F.vertex s)

/-- The fan of a collar read backwards. -/
theorem turnOver_collarFan (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) (k : Fin 3) :
    turnOver (collarFan a b z z' (-j) (1 - k)) = collarFan b a (1 - z) (1 - z') j k := by
  have e : turnOver ((1 / 2 : ℝ) • (a + b), (z + z') / 2) =
      ((1 / 2 : ℝ) • (b + a), (1 - z + (1 - z')) / 2) := by
    rw [add_comm b]
    exact Prod.ext rfl (by show 1 - (z + z') / 2 = _; ring)
  fin_cases j <;> fin_cases k <;> first | rfl | exact e

/-- The turns about an edge are the same upside down. -/
theorem rightHandOrder_turnOver {t h a b c : (ℝ × ℝ) × ℝ}
    (ho : RightHandOrder (t - h) (a - h) (b - h) (c - h)) :
    RightHandOrder (turnOver h - turnOver t) (turnOver a - turnOver t) (turnOver b - turnOver t)
      (turnOver c - turnOver t) := by
  have key : ∀ x y, det3 (turnOver h - turnOver t) (turnOver x - turnOver t)
      (turnOver y - turnOver t) = det3 (t - h) (x - h) (y - h) := fun x y => by
    simp only [det3, turnOver, Prod.fst_sub, Prod.snd_sub]
    ring
  simpa only [RightHandOrder, key] using ho

/-- A collar turned upside down. -/
theorem collar_upended {Δ : PlaneWeb} {a b : Fin Δ.numEdges → ℝ × ℝ} {z z' : ℝ}
    {fan : Fin Δ.numEdges × Fin 4 → Fin F.numTriangles}
    (hfan : ∀ e j, F.thickness (F.toFoam.facet (fan (e, j))) = Δ.thickness e ∧
      ∃ r, ∀ k, F.vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan) :
    ∃ fan' : Fin Δ.numEdges × Fin 4 → Fin (upended F).numTriangles,
      (∀ e j, (upended F).thickness ((upended F).toFoam.facet (fan' (e, j))) = Δ.thickness e ∧
        ∃ r, ∀ k, (upended F).vertex (fan' (e, j)) (k + r) =
          collarFan (b e) (a e) (1 - z) (1 - z') j k) ∧
      ∀ t k, ((upended F).vertex t k).2 = 1 - z → t ∈ Set.range fan' := by
  refine ⟨fun x => fan (x.1, -x.2), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨h, r, hr⟩ := hfan e (-j)
    refine ⟨h, -1 - r, fun k => ?_⟩
    rw [← turnOver_collarFan, ← hr]
    exact congrArg (fun k => turnOver (F.vertex (fan (e, -j)) k)) (by abel)
  · obtain ⟨⟨e, j⟩, rfl⟩ := hcover t (-k) (sub_right_injective hk)
    exact ⟨(e, -j), congrArg (fun j => fan (e, j)) (neg_neg j)⟩

variable {Γ Γ' : PlaneWeb} (W : SlabFoam Γ Γ')

/-- **A slab foam turned upside down.** -/
noncomputable def overturned : SlabFoam Γ' Γ where
  toDecoratedFoam := upended W.toDecoratedFoam
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨h₀, h₁⟩ := W.height_mem t (-k)
    exact ⟨sub_nonneg.2 h₁, sub_le_self _ h₀⟩
  lower_collar := by
    obtain ⟨ε, hε, fan, hfan, hcover⟩ := W.upper_collar
    have h := collar_upended W.toDecoratedFoam hfan hcover
    rw [sub_self, sub_sub_cancel] at h
    exact ⟨ε, hε, h⟩
  upper_collar := by
    obtain ⟨ε, hε, fan, hfan, hcover⟩ := W.lower_collar
    have h := collar_upended W.toDecoratedFoam hfan hcover
    rw [sub_zero] at h
    exact ⟨ε, hε, h⟩
  boundary_mem_planes s hs := by
    obtain ⟨s, rfl⟩ := (upendedSide W.toDecoratedFoam).surjective s
    have h := W.boundary_mem_planes s ((card_sidesAlong_upended W.toDecoratedFoam s).symm.trans hs)
    rw [upended_tail, upended_head]
    show (1 - _ = (0 : ℝ) ∧ 1 - _ = (0 : ℝ)) ∨ (1 - _ = (1 : ℝ) ∧ 1 - _ = (1 : ℝ))
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
  rightHand s hs hv := by
    obtain ⟨s, rfl⟩ := (upendedSide W.toDecoratedFoam).surjective s
    rw [upended_prev, upended_prev, upended_third, upended_third, upended_third, upended_tail,
      upended_head]
    refine rightHandOrder_turnOver (W.rightHand s ((isThick_upended W.toDecoratedFoam s).1 hs) ?_)
    obtain ⟨v, hv, h⟩ := hv
    rw [edge, upended_tail, upended_head, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨_, Sym2.mem_mk_right _ _, h.symm.imp (fun h => by simpa [turnOver] using h)
        fun h => (sub_eq_zero.1 h).symm⟩
    · exact ⟨_, Sym2.mem_mk_left _ _, h.symm.imp (fun h => by simpa [turnOver] using h)
        fun h => (sub_eq_zero.1 h).symm⟩

/-- The points of a triangle upside down. -/
theorem range_upended (t : Fin F.numTriangles) :
    Set.range ((upended F).vertex t) = turnOver '' Set.range (F.vertex t) := by
  rw [← range_backwards F.vertex t, ← Set.range_comp]
  rfl

/-- The points of a set of vertices upside down. -/
theorem convexHull_turnOver (S : Set ((ℝ × ℝ) × ℝ)) :
    convexHull ℝ (turnOver '' S) = turnOver '' convexHull ℝ S := by
  rw [← mirrorAffine_eq, AffineMap.image_convexHull]

/-- A foam that lies in space lies in space upside down. -/
theorem isEmbedded_upended (hF : F.toFoam.IsEmbedded id) : (upended F).toFoam.IsEmbedded id := by
  obtain ⟨-, hA, hI, hO⟩ := hF
  refine ⟨Set.injOn_id _, fun t => ?_, fun t t' => ?_, fun s hs => ?_⟩
  · have h := (hA t).map' mirrorAffine (by rw [mirrorAffine_eq]; exact turnOver_injective)
    rw [mirrorAffine_eq] at h
    exact h.comp_embedding (Equiv.neg (Fin 3)).toEmbedding
  · have h := hI t t'
    simp only [Function.id_comp, Set.image_id] at h ⊢
    change Fin F.numTriangles at t t'
    rw [range_upended F t, range_upended F t', convexHull_turnOver, convexHull_turnOver,
      ← Set.image_inter turnOver_injective, ← Set.image_inter turnOver_injective,
      convexHull_turnOver]
    exact Set.image_mono h
  · obtain ⟨s, rfl⟩ := (upendedSide F).surjective s
    simp only [id]
    rw [upended_prev, upended_prev, upended_third, upended_third, upended_third, upended_tail,
      upended_head]
    exact rightHandOrder_turnOver (hO s ((isThick_upended F s).1 hs))

/-- **A foam between webs turned upside down.** -/
noncomputable def turnedFoam (W : FoamBetween Γ Γ') : FoamBetween Γ' Γ where
  toDecoratedFoam := upended W.toDecoratedFoam
  embedded := isEmbedded_upended W.toDecoratedFoam W.embedded
  mem_slab := (overturned W.toSlab).mem_slab
  lower_collar := (overturned W.toSlab).lower_collar
  upper_collar := (overturned W.toSlab).upper_collar
  boundary_mem_planes := (overturned W.toSlab).boundary_mem_planes

end Slab

section Colouring

variable (F : DecoratedFoam ((ℝ × ℝ) × ℝ)) {N : ℕ}

/-- The facets are the same upside down. -/
def facetUpended : Facet (upended F).vertex ≃ Facet F.vertex :=
  Quot.congr (Equiv.refl _) fun t t' =>
    ((reoriented F).regularAdj_mapVertices turnOver_injective t t').trans
      (regularAdj_backwards F.vertex t t')

/-- The thicknesses are the same upside down. -/
theorem thickness_upended (f : Facet (upended F).vertex) :
    (upended F).thickness f = F.thickness (facetUpended F f) := by
  induction f using Quot.ind
  rfl

/-- A colouring upside down. -/
def colouringUpended : Colouring N F.toFoam ≃ Colouring N (upended F).toFoam where
  toFun c := ⟨fun f => c.1 (facetUpended F f),
    fun f => (c.2.1 _).trans (thickness_upended F f).symm, fun s hs => by
      obtain ⟨s, rfl⟩ := (upendedSide F).surjective s
      rw [upended_prev, upended_prev]
      exact c.2.2 s ((isThick_upended F s).1 hs)⟩
  invFun c := ⟨fun f => c.1 ((facetUpended F).symm f), fun f => by
      rw [c.2.1, thickness_upended, Equiv.apply_symm_apply], fun s hs => by
      have h := c.2.2 _ ((isThick_upended F s).2 hs)
      rw [upended_prev, upended_prev] at h
      exact h⟩
  left_inv c := Subtype.ext (funext fun f => congrArg c.1 ((facetUpended F).apply_symm_apply f))
  right_inv c := Subtype.ext (funext fun f => congrArg c.1 ((facetUpended F).symm_apply_apply f))

variable (c : Colouring N F.toFoam)

/-- The pigments are the same upside down. -/
theorem pigments_upended (t : Fin F.numTriangles) :
    (colouringUpended F c).pigments t = c.pigments t :=
  rfl

/-- The numerators are the same upside down. -/
theorem numerator_upended : (upended F).numerator (colouringUpended F c) = F.numerator c := by
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  let _ : Fintype (Facet (upended F).vertex) := Fintype.ofFinite _
  refine Fintype.prod_equiv (facetUpended F) _ _ fun f => ?_
  induction f using Quot.ind
  rfl

/-- The Euler characteristics are the same upside down. -/
theorem eulerChar_upended (A : Finset (Fin F.numTriangles)) :
    eulerChar (upended F).vertex A = eulerChar F.vertex A :=
  eulerChar_turnOver F.vertex A

/-- The positive sides are the same upside down. -/
def positiveSidesUpended (i j : Fin N) :
    c.PositiveSides i j ≃ (colouringUpended F c).PositiveSides i j :=
  (upendedSide F).subtypeEquiv fun s => by
    unfold Colouring.IsCircleSide Colouring.IsPositiveSide
    rw [isThick_upended, upended_prev, upended_prev]
    exact Iff.rfl

/-- **The circles of an open foam are the same upside down**, the references exchanged. -/
theorem openCircleCount_upended (i j : Fin N) (R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))) :
    (colouringUpended F c).openCircleCount i j R₁ R₀ = c.openCircleCount i j R₀ R₁ := by
  refine (arcCircleCount_congr ((positiveSidesUpended F c i j).sumCongr (Equiv.sumComm _ _))
    turnOver_injective ?_ ?_).trans (arcCircleCount_swap _ _)
  · rintro (x | r | r)
    · exact upended_head F x.1
    · exact Prod.ext rfl (sub_zero 1).symm
    · exact Prod.ext rfl (sub_self 1).symm
  · rintro (x | r | r)
    · exact upended_tail F x.1
    · exact Prod.ext rfl (sub_zero 1).symm
    · exact Prod.ext rfl (sub_self 1).symm

variable {Γ Γ' : PlaneWeb} (W : SlabFoam Γ Γ') (y : Colouring N W.toFoam)

/-- The sides in the upper plane were those in the lower one. -/
theorem topSide_overturned (e : Fin Γ.numEdges) :
    (overturned W).topSide e = upendedSide W.toDecoratedFoam (W.bottomSide e) := by
  have hb := W.bottomSide_spec e
  have ht : tail (overturned W).vertex (upendedSide W.toDecoratedFoam (W.bottomSide e)) =
      (Γ.tail e, 1) :=
    (upended_tail _ _).trans ((congrArg turnOver hb.2.1).trans (Prod.ext rfl (sub_zero 1)))
  have hh : head (overturned W).vertex (upendedSide W.toDecoratedFoam (W.bottomSide e)) =
      (Γ.head e, 1) :=
    (upended_head _ _).trans ((congrArg turnOver hb.1).trans (Prod.ext rfl (sub_zero 1)))
  obtain ⟨e', he'⟩ := (overturned W).exists_topSide.choose_spec.2.1 _ (congrArg Prod.snd ht)
    (congrArg Prod.snd hh)
  have h := (overturned W).topSide_spec e'
  rw [show (overturned W).topSide e' = _ from he'.symm, ht, hh] at h
  obtain rfl : e = e' := Γ.eq_of_ends (by
    rw [(Prod.mk.inj h.1).1, (Prod.mk.inj h.2.1).1])
  exact he'.symm

/-- The sides in the lower plane were those in the upper one. -/
theorem bottomSide_overturned (e : Fin Γ'.numEdges) :
    (overturned W).bottomSide e = upendedSide W.toDecoratedFoam (W.topSide e) := by
  have ht := W.topSide_spec e
  have h₁ : tail (overturned W).vertex (upendedSide W.toDecoratedFoam (W.topSide e)) =
      (Γ'.head e, 0) :=
    (upended_tail _ _).trans ((congrArg turnOver ht.2.1).trans (Prod.ext rfl (sub_self 1)))
  have h₂ : head (overturned W).vertex (upendedSide W.toDecoratedFoam (W.topSide e)) =
      (Γ'.tail e, 0) :=
    (upended_head _ _).trans ((congrArg turnOver ht.1).trans (Prod.ext rfl (sub_self 1)))
  obtain ⟨e', he'⟩ := (SlabFoam.exists_bottomSide (overturned W)).choose_spec.2.1 _
    (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)
  have h := (overturned W).bottomSide_spec e'
  rw [show (overturned W).bottomSide e' = _ from he'.symm, h₁, h₂] at h
  obtain rfl : e = e' := Γ'.eq_of_ends (by
    rw [(Prod.mk.inj h.1).1, (Prod.mk.inj h.2.1).1])
  exact he'.symm

/-- A colouring of a slab foam turned upside down. -/
def colouringOverturned : Colouring N W.toFoam ≃ Colouring N (overturned W).toFoam :=
  colouringUpended W.toDecoratedFoam

/-- The pigments on the upper web were those on the lower one. -/
theorem topPigments_overturned :
    (overturned W).topPigments (colouringOverturned W y) = W.bottomPigments y :=
  funext fun e => (congrArg (fun s : Fin (overturned W).numTriangles × Fin 3 =>
    (colouringOverturned W y).pigments s.1) (topSide_overturned W e)).trans rfl

/-- The pigments on the lower web were those on the upper one. -/
theorem bottomPigments_overturned :
    (overturned W).bottomPigments (colouringOverturned W y) = W.topPigments y :=
  funext fun e => (congrArg (fun s : Fin (overturned W).numTriangles × Fin 3 =>
    (colouringOverturned W y).pigments s.1) (bottomSide_overturned W e)).trans rfl

end Colouring

end FoamCat
