/-
The edges of a piece with standard walls.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.FanCentres
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.FanJunctions
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport

/-!
# The edges of a piece with standard walls

An edge of the piece carries in the triangulation with standard walls the triangles it carries in
the foam, with each wall replaced by a cell in the same half-plane.  The other edges lie in cells
only: spokes of the fans, sides at the levels, and upright steps over ends that the piece does not
reach.  So every edge is that of a foam.

## Main results

* `FloerLinks.TangleMaps.edgeShape_of_foam`: the edges of a foam in space.
* `FloerLinks.TangleMaps.WallFrame.exists_local_side_map`: the triangles along an edge of the
  piece.
* `FloerLinks.TangleMaps.WallFrame.fan_edgeShape`: every edge is that of a foam.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

section General

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

/-- The points of a triangle are the ends of a side and the apex over it. -/
theorem range_eq_side (s : Fin T × Fin 3) :
    range (vertex s.1) = {tail vertex s, head vertex s, vertex s.1 (s.2 + 2)} := by
  ext p
  simp only [mem_range, mem_insert_iff, mem_singleton_iff, tail, head]
  constructor
  · rintro ⟨m, rfl⟩
    rcases (show m = s.2 ∨ m = s.2 + 1 ∨ m = s.2 + 2 by omega) with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- The third point of a triangle with two given ones is determined. -/
theorem eq_of_range_triple {α : Type} {v w p p' : α} (h : ({v, w, p} : Set α) = {v, w, p'})
    (hv : p ≠ v) (hw : p ≠ w) : p = p' := by
  have : p ∈ ({v, w, p'} : Set α) := h ▸ by simp
  simp only [mem_insert_iff, mem_singleton_iff] at this
  exact (this.resolve_left hv).resolve_left hw

/-- The third point of a triangle differs from the two others. -/
theorem third_ne {t : Fin T} (hinj : Function.Injective (vertex t)) {v w p : (ℝ × ℝ) × ℝ}
    (hvw : v ≠ w) (hp : range (vertex t) = {v, w, p}) : p ≠ v ∧ p ≠ w := by
  have hcard : (Finset.univ.image (vertex t)).card = 3 := by
    rw [Finset.card_image_of_injective _ hinj]
    rfl
  have he : Finset.univ.image (vertex t) = ({v, w, p} : Finset _) :=
    Finset.coe_injective (by simpa using hp)
  rw [he] at hcard
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e
  · rw [Finset.insert_comm, Finset.pair_eq_singleton, Finset.pair_comm, Finset.card_pair hvw]
      at hcard
    omega
  · rw [Finset.pair_eq_singleton, Finset.card_pair hvw] at hcard
    omega

/-- **An edge of a foam in space is that of a labelled triangulation in space.** -/
theorem edgeShape_of_foam {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ')
    (s : W.toFoam.Side) :
    EdgeShape W.vertex (fun t => W.thickness (W.toFoam.facet t)) s := by
  classical
  have hpos : 0 < (sidesAlong W.vertex s).card := Finset.card_pos.2 ⟨s, self_mem_sidesAlong s⟩
  have hle := W.sides_le s
  obtain h1 | h2 | h3 : (sidesAlong W.vertex s).card = 1 ∨ (sidesAlong W.vertex s).card = 2 ∨
      (sidesAlong W.vertex s).card = 3 := by omega
  · exact Or.inl ⟨h1, W.boundary_mem_planes s h1⟩
  · obtain ⟨s', hs', hne⟩ : ∃ s' ∈ sidesAlong W.vertex s, s' ≠ s :=
      Finset.exists_mem_ne (by omega) s
    have he : edge W.vertex s' = edge W.vertex s := by simpa [sidesAlong] using hs'
    refine Or.inr (Or.inl ⟨s', ?_, hne.symm, W.regular_opposite s s' hne.symm he h2, ?_⟩)
    · exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset (self_mem_sidesAlong s)
        (Finset.singleton_subset_iff.2 hs')) (by rw [h2, Finset.card_pair hne.symm])).symm
    · refine congrArg W.thickness (Quot.sound ⟨fun e => hne (Prod.ext e ?_), s'.2, s.2, he,
        show Triangulation.IsRegular W.vertex s' by
          rw [Triangulation.IsRegular, sidesAlong_eq_of_mem hs']; exact h2⟩)
      obtain ⟨a, i⟩ := s'
      obtain ⟨b, j⟩ := s
      obtain rfl : a = b := e
      exact side_unique W.vertex_injective he
  obtain ⟨a, hth, hsa⟩ : ∃ a, IsThick W.vertex W.prev a ∧ edge W.vertex a = edge W.vertex s := by
    obtain ⟨e₁, -, -⟩ := W.prev_of_binding s h3
    have hb₁ : IsBinding W.vertex (W.prev s) := by
      rw [IsBinding, sidesAlong_eq_of_mem (by simpa [sidesAlong] using e₁)]; exact h3
    obtain ⟨e₂, -, -⟩ := W.prev_of_binding _ hb₁
    rcases W.exists_thick s h3 with h | h | h
    exacts [⟨_, h, rfl⟩, ⟨_, h, e₁⟩, ⟨_, h, e₂.trans e₁⟩]
  obtain ⟨hb, hp₁, hp₂⟩ := id hth
  obtain ⟨e₁, n₁, c₁⟩ := W.prev_of_binding a hb
  have hb₁ : IsBinding W.vertex (W.prev a) := by
    rw [IsBinding, sidesAlong_eq_of_mem (by simpa [sidesAlong] using e₁)]; exact hb
  obtain ⟨e₂, n₂, -⟩ := W.prev_of_binding _ hb₁
  set b := W.prev a
  set c := W.prev b
  have n₃ : c ≠ a := fun e => n₁ (by rw [e] at c₁; exact c₁)
  have hopp : ∀ {x}, edge W.vertex x = edge W.vertex a → tail W.vertex x ≠ tail W.vertex a →
      tail W.vertex x = head W.vertex a ∧ head W.vertex x = tail W.vertex a := fun hx hne =>
    (Sym2.eq_iff.1 hx).resolve_left fun e => hne e.1
  have hsides : sidesAlong W.vertex a = {a, b, c} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [self_mem_sidesAlong _, by simpa [sidesAlong] using e₁,
        by simpa [sidesAlong] using e₂.trans e₁]
    · rw [show (sidesAlong W.vertex a).card = 3 from hb,
        Finset.card_eq_three.2 ⟨a, b, c, n₁.symm, n₃.symm, n₂.symm, rfl⟩]
  refine exists_rightHandThree hsides ⟨n₁.symm, n₂.symm, n₃.symm⟩ (hopp e₁ hp₁)
    (hopp (e₂.trans e₁) hp₂) (W.flow a hth) (Or.inl ?_) (by simpa [sidesAlong] using hsa.symm)
  exact W.embedded.2.2.2 a hth

/-- **The kind of an edge carried over.**  The sides along two edges correspond, with the ends moved
by a map and the same labels, and with apexes in the same cyclic order. -/
theorem edgeShape_carry {T' : ℕ} {vertex' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ}
    {label : Fin T → ℕ} {label' : Fin T' → ℕ} {s : Fin T × Fin 3} (hs : EdgeShape vertex label s)
    (f : Fin T × Fin 3 → Fin T' × Fin 3) (φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)
    (hinj : ∀ x ∈ sidesAlong vertex s, ∀ y ∈ sidesAlong vertex s, f x = f y → x = y)
    (himage : ∀ x ∈ sidesAlong vertex s,
      sidesAlong vertex' (f x) = (sidesAlong vertex s).image f)
    (htail : ∀ x ∈ sidesAlong vertex s, tail vertex' (f x) = φ (tail vertex x))
    (hhead : ∀ x ∈ sidesAlong vertex s, head vertex' (f x) = φ (head vertex x))
    (hlabel : ∀ x ∈ sidesAlong vertex s, label' (f x).1 = label x.1)
    (hplane : ∀ z, (tail vertex s).2 = z ∧ (head vertex s).2 = z → z = 0 ∨ z = 1 →
      (φ (tail vertex s)).2 = z ∧ (φ (head vertex s)).2 = z)
    (horder : ∀ a ∈ sidesAlong vertex s, ∀ b ∈ sidesAlong vertex s, ∀ c ∈ sidesAlong vertex s,
      RightHandOrder (tail vertex a - head vertex a) (vertex a.1 (a.2 + 2) - head vertex a)
        (vertex b.1 (b.2 + 2) - head vertex a) (vertex c.1 (c.2 + 2) - head vertex a) →
      RightHandOrder (φ (tail vertex a) - φ (head vertex a))
        (vertex' (f a).1 ((f a).2 + 2) - φ (head vertex a))
        (vertex' (f b).1 ((f b).2 + 2) - φ (head vertex a))
        (vertex' (f c).1 ((f c).2 + 2) - φ (head vertex a)))
    {x : Fin T × Fin 3} (hx : x ∈ sidesAlong vertex s) :
    EdgeShape vertex' label' (f x) := by
  rcases hs with ⟨h1, hp⟩ | ⟨s', hs', hne, hopp, hl⟩ | ⟨a, b, c, h3, hm⟩
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
    have hys : s = y := by simpa [hy] using self_mem_sidesAlong (vertex := vertex) s
    have hxs : x = s := by rw [hy, ← hys] at hx; simpa using hx
    subst hxs
    refine Or.inl ⟨?_, ?_⟩
    · rw [himage x hx, hy, Finset.image_singleton, Finset.card_singleton]
    · rw [htail x hx, hhead x hx]
      exact hp.imp (fun h => hplane 0 h (Or.inl rfl)) fun h => hplane 1 h (Or.inr rfl)
  · have hm : s' ∈ sidesAlong vertex s := by rw [hs']; simp
    have hm₀ := self_mem_sidesAlong (vertex := vertex) s
    have hne' : f s ≠ f s' := fun e => hne (hinj s hm₀ s' hm e)
    have hx' := hx
    rw [hs'] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · refine Or.inr (Or.inl ⟨f s', ?_, hne', ?_, ?_⟩)
      · rw [himage x hx, hs', Finset.image_insert, Finset.image_singleton]
      · rw [htail s' hm, hhead x hx, hopp]
      · rw [hlabel s' hm, hlabel x hx, hl]
    · have hback : tail vertex s = head vertex x := by
        have he : edge vertex x = edge vertex s := by simpa [sidesAlong] using hx
        rcases Sym2.eq_iff.1 he with ⟨e, e'⟩ | ⟨-, e⟩
        · exact e.symm.trans (hopp.trans e'.symm)
        · exact e.symm
      refine Or.inr (Or.inl ⟨f s, ?_, hne'.symm, ?_, ?_⟩)
      · rw [himage x hx, hs', Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
      · rw [htail s hm₀, hhead x hx, hback]
      · rw [hlabel s hm₀, hlabel x hx, hl]
  · have hsa : sidesAlong vertex s = {a, b, c} := by
      rw [sidesAlong_eq_of_mem (s := a) (by rw [h3.sides]; simpa using hm), h3.sides]
    have ha : a ∈ sidesAlong vertex s := by rw [hsa]; simp
    have hb : b ∈ sidesAlong vertex s := by rw [hsa]; simp
    have hc : c ∈ sidesAlong vertex s := by rw [hsa]; simp
    have ne : ∀ {p q}, p ∈ sidesAlong vertex s → q ∈ sidesAlong vertex s → p ≠ q → f p ≠ f q :=
      fun hp hq h e => h (hinj _ hp _ hq e)
    refine exists_rightHandThree (a := f a) (b := f b) (c := f c) ?_
      ⟨ne ha hb h3.ne_ab, ne hb hc h3.ne_bc, ne ha hc h3.ne_ac⟩ ?_ ?_ ?_ (Or.inl ?_)
      (by rw [himage a ha]; exact Finset.mem_image_of_mem f hx)
    · rw [himage a ha, hsa, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    · exact ⟨by rw [htail b hb, hhead a ha, h3.tail_b], by rw [hhead b hb, htail a ha, h3.head_b]⟩
    · exact ⟨by rw [htail c hc, hhead a ha, h3.tail_c], by rw [hhead c hc, htail a ha, h3.head_c]⟩
    · rw [hlabel a ha, hlabel b hb, hlabel c hc, h3.flow]
    · rw [htail a ha, hhead a ha]
      exact horder a ha b hb c hc h3.order

/-- **The kind of an edge is kept.**  The sides along two edges correspond, with the same ends and
labels, and with apexes in the same half-planes about every point base. -/
theorem edgeShape_transfer {T' : ℕ} {vertex' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ}
    {label : Fin T → ℕ} {label' : Fin T' → ℕ} {s : Fin T × Fin 3} (hs : EdgeShape vertex label s)
    (f : Fin T × Fin 3 → Fin T' × Fin 3)
    (hinj : ∀ x ∈ sidesAlong vertex s, ∀ y ∈ sidesAlong vertex s, f x = f y → x = y)
    (himage : ∀ x ∈ sidesAlong vertex s,
      sidesAlong vertex' (f x) = (sidesAlong vertex s).image f)
    (htail : ∀ x ∈ sidesAlong vertex s, tail vertex' (f x) = tail vertex x)
    (hhead : ∀ x ∈ sidesAlong vertex s, head vertex' (f x) = head vertex x)
    (hlabel : ∀ x ∈ sidesAlong vertex s, label' (f x).1 = label x.1)
    (hapex : ∀ x ∈ sidesAlong vertex s, ∃ c m : ℝ, 0 < c ∧
      vertex' (f x).1 ((f x).2 + 2) - head vertex s =
        c • (vertex x.1 (x.2 + 2) - head vertex s) + m • (tail vertex s - head vertex s))
    {x : Fin T × Fin 3} (hx : x ∈ sidesAlong vertex s) :
    EdgeShape vertex' label' (f x) := by
  refine edgeShape_carry hs f id hinj himage htail hhead hlabel (fun z h _ => h)
    (fun a ha b hb c hc horder => ?_) hx
  have he : edge vertex a = edge vertex s := by simpa [sidesAlong] using ha
  have base : ∀ y ∈ sidesAlong vertex s, ∃ k m : ℝ, 0 < k ∧
      vertex' (f y).1 ((f y).2 + 2) - head vertex a =
        k • (vertex y.1 (y.2 + 2) - head vertex a) +
          m • (tail vertex a - head vertex a) := by
    intro y hy
    obtain ⟨k, m, hk, e⟩ := hapex y hy
    rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact ⟨k, m, hk, by rw [e₁, e₂]; exact e⟩
    · refine ⟨k, 1 - k - m, hk, ?_⟩
      rw [e₁, e₂]
      linear_combination (norm := module) e
  obtain ⟨ka, ma, hka, ea⟩ := base a ha
  obtain ⟨kb, mb, hkb, eb⟩ := base b hb
  obtain ⟨kc, mc, hkc, ec⟩ := base c hc
  have key : ∀ (p q : (ℝ × ℝ) × ℝ) (k k' m m' : ℝ), 0 < k → 0 < k' →
      (0 < det3 (tail vertex a - head vertex a) (k • p + m • (tail vertex a - head vertex a))
          (k' • q + m' • (tail vertex a - head vertex a)) ↔
        0 < det3 (tail vertex a - head vertex a) p q) := fun p q k k' m m' hk hk' => by
    rw [show det3 (tail vertex a - head vertex a) (k • p + m • (tail vertex a - head vertex a))
        (k' • q + m' • (tail vertex a - head vertex a)) =
        k * k' * det3 (tail vertex a - head vertex a) p q by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring, mul_pos_iff_of_pos_left (mul_pos hk hk')]
  simp only [id]
  rw [ea, eb, ec]
  unfold RightHandOrder at horder ⊢
  rwa [key _ _ _ _ _ _ hka hkb, key _ _ _ _ _ _ hkb hkc, key _ _ _ _ _ _ hkc hka]

/-- Sides along one edge are of one kind. -/
theorem edgeShape_of_mem {label : Fin T → ℕ} {s x : Fin T × Fin 3}
    (hs : EdgeShape vertex label s) (hx : x ∈ sidesAlong vertex s) : EdgeShape vertex label x :=
  edgeShape_transfer hs id (fun _ _ _ _ e => e)
    (fun y hy => by rw [Finset.image_id]; exact sidesAlong_eq_of_mem hy)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => ⟨1, 0, one_pos, by simp⟩) hx

end General

namespace WallFrame

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}

/-- The middle of a segment is no end of a segment. -/
theorem middle_ne_end (g e : Fin Γ.numEdges) :
    Γ.segmentMiddle g ≠ Γ.tail e ∧ Γ.segmentMiddle g ≠ Γ.head e := by
  obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne g
  by_cases hg : g = e
  · subst hg
    exact ⟨g₁, g₂⟩
  have hm : Γ.segmentMiddle g ∈ segment ℝ (Γ.tail g) (Γ.head g) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
  constructor <;> intro he
  · exact (Γ.meet g e hg ⟨hm, he ▸ left_mem_segment ℝ _ _⟩).1.elim g₁ g₂
  · exact (Γ.meet g e hg ⟨hm, he ▸ right_mem_segment ℝ _ _⟩).1.elim g₁ g₂

variable (h : WallFrame U W ε ε')
include h

/-- A rim point of a cell is over an end of its segment. -/
theorem cell_rim_fst (c : FanCell U W ε ε') :
    ((c.2.1.1).1 = Γ.tail c.1.1.1 ∨ (c.2.1.1).1 = Γ.head c.1.1.1) ∧
      ((c.2.1.2).1 = Γ.tail c.1.1.1 ∨ (c.2.1.2).1 = Γ.head c.1.1.1) :=
  ⟨((h.isLayer c.1).side_ends c.2.2).1, ((h.isLayer c.1).side_ends c.2.2).2.1⟩

/-- Two points of a cell over one point are those of its step, over an end. -/
theorem cell_pair (c : FanCell U W ε ε') {v w : (ℝ × ℝ) × ℝ} (hvw : v ≠ w)
    (hv : v ∈ range (cellVertex U W ε ε' c)) (hw : w ∈ range (cellVertex U W ε ε' c))
    (hfst : v.1 = w.1) :
    c.1.1.1 ∈ Γ.segmentsThrough v.1 ∧
      ((c.2.1.1 = v ∧ c.2.1.2 = w) ∨ (c.2.1.1 = w ∧ c.2.1.2 = v)) := by
  obtain ⟨r₁, r₂⟩ := h.cell_rim_fst c
  have hne : ∀ {x : (ℝ × ℝ) × ℝ}, (x.1 = Γ.tail c.1.1.1 ∨ x.1 = Γ.head c.1.1.1) →
      (cellVertex U W ε ε' c 2).1 ≠ x.1 := fun hx e =>
    hx.elim (fun h' => (middle_ne_end _ _).1 (e.trans h'))
      fun h' => (middle_ne_end _ _).2 (e.trans h')
  rw [range_cellVertex] at hv hw
  simp only [mem_insert_iff, mem_singleton_iff] at hv hw
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hvw
    | exact absurd hfst (hne r₁)
    | exact absurd hfst (hne r₂)
    | exact absurd hfst.symm (hne r₁)
    | exact absurd hfst.symm (hne r₂)
    | exact ⟨PlaneWeb.mem_segmentsThrough.2 (r₁.imp Eq.symm Eq.symm), Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨PlaneWeb.mem_segmentsThrough.2 (r₂.imp Eq.symm Eq.symm), Or.inr ⟨rfl, rfl⟩⟩

/-- A step over an end lies in one layer. -/
theorem layer_unique {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p)
    (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U) {l m : Fin 3} {z : ℝ × ℝ}
    (hl : z ∈ layerSteps (localPieces U W) ε ε' p l)
    (hm : z ∈ layerSteps (localPieces U W) ε ε' p m) : l = m := by
  obtain ⟨a₁, a₂, a₃⟩ := (h.layerSteps_isChain he hout l).mem z hl
  obtain ⟨b₁, -, b₃⟩ := (h.layerSteps_isChain he hout m).mem z hm
  rcases lt_trichotomy l m with hlt | rfl | hlt
  · linarith [h.wallLevel_mono hlt]
  · rfl
  · linarith [h.wallLevel_mono hlt]

/-- A cell with both ends of a step over an end is that of the step, turned as its segment. -/
theorem cell_of_step {p : ℝ × ℝ} {l : Fin 3} {z : ℝ × ℝ}
    (hz : z ∈ layerSteps (localPieces U W) ε ε' p l) (hlt : z.1 < z.2) (c : FanCell U W ε ε')
    (hv : (p, z.1) ∈ range (cellVertex U W ε ε' c))
    (hw : (p, z.2) ∈ range (cellVertex U W ε ε' c)) :
    c.1.1.1 ∈ Γ.segmentsThrough p ∧ c.1.2 = l ∧
      ((Γ.tail c.1.1.1 = p ∧ c.2.1 = ((p, z.1), (p, z.2))) ∨
        (Γ.head c.1.1.1 = p ∧ c.2.1 = ((p, z.2), (p, z.1)))) := by
  obtain ⟨hthrough, hcase⟩ := h.cell_pair c (fun e => hlt.ne (congrArg Prod.snd e)) hv hw rfl
  dsimp only at hthrough hcase
  refine ⟨hthrough, ?_⟩
  obtain ⟨⟨⟨g, hg⟩, lc⟩, σ, hσ⟩ := c
  dsimp only at hthrough hcase ⊢
  have hL := h.isLayer (⟨g, hg⟩, lc)
  have hends := Γ.tail_ne_head g
  have hsteps : σ.1.1 = p ∧ σ.2.1 = p := by
    rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] <;> exact ⟨rfl, rfl⟩
  rcases IsLayer.side_cases hσ with rfl | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact absurd (hsteps.1.trans hsteps.2.symm) hends.symm
  · exact absurd (hsteps.1.trans hsteps.2.symm) hends
  · dsimp only at hx hsteps hcase ⊢
    obtain rfl := hsteps.1
    have hx₂ := (hL.left.mem x hx).2.1
    simp only [Prod.mk.injEq, true_and] at hcase
    obtain rfl : z = x := by
      rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact (Prod.ext e₁ e₂).symm
      · linarith
    exact ⟨h.layer_unique (self_mem_segmentsThrough g).1 hg hx hz, Or.inl ⟨rfl, rfl⟩⟩
  · dsimp only at hx hsteps hcase ⊢
    obtain rfl := hsteps.1
    have hx₂ := (hL.right.mem x hx).2.1
    simp only [Prod.mk.injEq, true_and] at hcase
    obtain rfl : z = x := by
      rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · linarith
      · exact (Prod.ext e₂ e₁).symm
    exact ⟨h.layer_unique (self_mem_segmentsThrough g).2 hg hx hz, Or.inr ⟨rfl, rfl⟩⟩

omit h in
/-- A step over an end is that of a cell over each segment that leaves there. -/
theorem exists_cell_of_step {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p)
    (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U) {l : Fin 3} {z : ℝ × ℝ}
    (hz : z ∈ layerSteps (localPieces U W) ε ε' p l) :
    ∃ c : FanCell U W ε ε', c.1.1.1 = e ∧ (p, z.1) ∈ range (cellVertex U W ε ε' c) ∧
      (p, z.2) ∈ range (cellVertex U W ε ε' c) := by
  rcases PlaneWeb.mem_segmentsThrough.1 he with rfl | rfl
  · exact ⟨⟨(⟨e, hout⟩, l), ((Γ.tail e, z.1), (Γ.tail e, z.2)), Or.inl (Or.inr ⟨z, hz, rfl⟩)⟩,
      rfl, ⟨0, rfl⟩, 1, rfl⟩
  · exact ⟨⟨(⟨e, hout⟩, l), ((Γ.head e, z.2), (Γ.head e, z.1)), Or.inr ⟨z, hz, rfl⟩⟩,
      rfl, ⟨1, rfl⟩, 0, rfl⟩

/-- Cells over one segment with one step over an end are one. -/
theorem cell_eq_of_step {p : ℝ × ℝ} {l : Fin 3} {z : ℝ × ℝ}
    (hz : z ∈ layerSteps (localPieces U W) ε ε' p l) (hlt : z.1 < z.2) {c d : FanCell U W ε ε'}
    (he : c.1.1.1 = d.1.1.1)
    (hc : (p, z.1) ∈ range (cellVertex U W ε ε' c) ∧ (p, z.2) ∈ range (cellVertex U W ε ε' c))
    (hd : (p, z.1) ∈ range (cellVertex U W ε ε' d) ∧ (p, z.2) ∈ range (cellVertex U W ε ε' d)) :
    c = d := by
  obtain ⟨-, hl, hs⟩ := h.cell_of_step hz hlt c hc.1 hc.2
  obtain ⟨-, hl', hs'⟩ := h.cell_of_step hz hlt d hd.1 hd.2
  obtain ⟨⟨⟨a, ha⟩, la⟩, σ, hσ⟩ := c
  obtain ⟨⟨⟨b, hb⟩, lb⟩, τ, hτ⟩ := d
  dsimp only at he hl hl' hs hs'
  subst he hl hl'
  rcases hs with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases hs' with ⟨e', rfl⟩ | ⟨e', rfl⟩
  exacts [rfl, absurd (e.trans e'.symm) (Γ.tail_ne_head a),
    absurd (e'.trans e.symm) (Γ.tail_ne_head a), rfl]

/-- Over the end of an inner segment one segment leaves. -/
theorem outer_eq {p : ℝ × ℝ} (hp : p ∈ U) {e g : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) (hg : g ∈ Γ.segmentsThrough p)
    (hgout : Γ.tail g ∉ U ∨ Γ.head g ∉ U) : g = e := by
  classical
  obtain ⟨f, hf⟩ := hin
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rcases PlaneWeb.mem_segmentsThrough.1 he with h' | h' <;> rw [← h']
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  rw [(innerAt_outer h.isArcEnd hp hf hout hpe).2.2] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  refine hg.resolve_right fun hgf => ?_
  subst hgf
  exact hgout.elim (· (Finset.mem_filter.1 hf).2.1) (· (Finset.mem_filter.1 hf).2.2)

/-- Two points of a triangle of the piece over the end of an inner segment span a step. -/
theorem exists_step_of_local {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) {t : Fin W.numTriangles} (ht : IsLocal U W t)
    {v w : (ℝ × ℝ) × ℝ} (hvw : v ≠ w) (hv : v ∈ range (W.vertex t))
    (hw : w ∈ range (W.vertex t)) (hv₁ : v.1 = p) (hw₁ : w.1 = p) :
    ∃ l z, z ∈ layerSteps (localPieces U W) ε ε' p l ∧ z.1 < z.2 ∧
      ((v = (p, z.1) ∧ w = (p, z.2)) ∨ (v = (p, z.2) ∧ w = (p, z.1))) := by
  obtain ⟨i, rfl⟩ := hv
  obtain ⟨j, rfl⟩ := hw
  have main : ∀ {i j : Fin 3}, (W.vertex t i).1 = p → (W.vertex t j).1 = p →
      (W.vertex t i).2 < (W.vertex t j).2 →
      ∃ l z, z ∈ layerSteps (localPieces U W) ε ε' p l ∧ z.1 < z.2 ∧
        W.vertex t i = (p, z.1) ∧ W.vertex t j = (p, z.2) := fun {i j} hi hj hij => by
    rcases h.upright_cases hp he hout hin ht hi hj hij with ⟨a, b⟩ | ⟨a, b⟩ | hmem
    · exact ⟨0, (0, ε), rfl, h.pos, Prod.ext hi a, Prod.ext hj b⟩
    · exact ⟨2, (1 - ε', 1), rfl, show 1 - ε' < (1 : ℝ) by linarith [h.posTop],
        Prod.ext hi a, Prod.ext hj b⟩
    · exact ⟨1, _, Or.inl hmem, hij, Prod.ext hi rfl, Prod.ext hj rfl⟩
  rcases lt_or_gt_of_ne (fun e' => hvw (Prod.ext (hv₁.trans hw₁.symm) e')) with hij | hij
  · obtain ⟨l, z, a, b, c, d⟩ := main hv₁ hw₁ hij
    exact ⟨l, z, a, b, Or.inl ⟨c, d⟩⟩
  · obtain ⟨l, z, a, b, c, d⟩ := main hw₁ hv₁ hij
    exact ⟨l, z, a, b, Or.inr ⟨d, c⟩⟩

/-- Over the end of an inner segment every step is an edge of the piece. -/
theorem exists_local_of_layerStep {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) {l : Fin 3} {z : ℝ × ℝ}
    (hz : z ∈ layerSteps (localPieces U W) ε ε' p l) :
    ∃ t, IsLocal U W t ∧ (p, z.1) ∈ range (W.vertex t) ∧ (p, z.2) ∈ range (W.vertex t) := by
  fin_cases l
  · obtain rfl : z = (0, ε) := hz
    exact (h.exists_collar_upright hp he hout hin).1
  · exact h.exists_local_of_step hp he hout hin hz
  · obtain rfl : z = (1 - ε', 1) := hz
    exact (h.exists_collar_upright hp he hout hin).2

/-- A triangle of the piece and one of the walls have two points in common only over the end of an
inner segment. -/
theorem upright_of_wall {t u : Fin W.numTriangles} (ht : IsLocal U W t) (hu : ¬ IsLocal U W u)
    {v w : (ℝ × ℝ) × ℝ} (hvw : v ≠ w) (hv : v ∈ range (W.vertex t))
    (hw : w ∈ range (W.vertex t)) (hv' : v ∈ range (W.vertex u))
    (hw' : w ∈ range (W.vertex u)) :
    v.1 = w.1 ∧ v.1 ∈ U ∧ (innerAt U Γ v.1).Nonempty ∧
      ∃ e, e ∈ Γ.segmentsThrough v.1 ∧ (Γ.tail e ∉ U ∨ Γ.head e ∉ U) := by
  obtain ⟨i, rfl⟩ := hv
  obtain ⟨j, rfl⟩ := hw
  obtain ⟨k, hk⟩ := exists_side hv' hw' hvw
  have hU : (tail W.vertex (u, k)).1 ∈ U ∧ (head W.vertex (u, k)).1 ∈ U := by
    rcases Sym2.eq_iff.1 hk with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] <;> exact ⟨ht _, ht _⟩
  obtain ⟨hup, -, -⟩ := wall_upright h.walls h.strict (x := (u, k)) hu hU.1 hU.2
  have hfst : (W.vertex t i).1 = (W.vertex t j).1 := by
    rcases Sym2.eq_iff.1 hk with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at hup
    exacts [hup.symm, hup]
  obtain ⟨m, hm⟩ := hv'
  obtain ⟨e, hout, hseg, hall⟩ := h.wall_at hu (i := m) (by rw [hm]; exact ht i)
  rw [hm] at hseg hall
  have hin : (innerAt U Γ (W.vertex t i).1).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 =>
    h.fst_ne_of_isLocal (ht i) (mem_iUnion.2 ⟨e, hseg⟩)
      (h.isArcEnd.notMem_interior hout hseg) h0 ht i rfl
  exact ⟨hfst, ht i, hin, e, (hall hin).1, hout⟩

/-- A triangle of the piece and a cell have two points in common only over the end of an inner
segment. -/
theorem upright_of_cell {t : Fin W.numTriangles} (ht : IsLocal U W t) {c : FanCell U W ε ε'}
    {v w : (ℝ × ℝ) × ℝ} (hv : v ∈ range (W.vertex t))
    (hw : w ∈ range (W.vertex t)) (hv' : v ∈ range (cellVertex U W ε ε' c))
    (hw' : w ∈ range (cellVertex U W ε ε' c)) :
    v.1 = w.1 ∧ v.1 ∈ U ∧ (innerAt U Γ v.1).Nonempty ∧
      c.1.1.1 ∈ Γ.segmentsThrough v.1 := by
  obtain ⟨hvU, hce, hin, -⟩ := h.exists_end_of_mem ht c (subset_convexHull ℝ _ hv)
    (subset_convexHull ℝ _ hv')
  obtain ⟨j, rfl⟩ := hw
  exact ⟨eq_of_mem_outer h.strict h.rim c.1.1.2
    (h.cell_mem_box c (subset_convexHull ℝ _ hv')).1 hvU
    (h.cell_mem_box c (subset_convexHull ℝ _ hw')).1 (ht j), hvU, hin, hce⟩

/-- Over the end of an inner segment an edge of the piece lies in one triangle of the walls and in
one cell, over the segment that leaves there. -/
theorem existsUnique_cell {t : Fin W.numTriangles} (ht : IsLocal U W t) {v w : (ℝ × ℝ) × ℝ}
    (hvw : v ≠ w) (hv : v ∈ range (W.vertex t)) (hw : w ∈ range (W.vertex t))
    (hfst : v.1 = w.1) (hU : v.1 ∈ U) (hin : (innerAt U Γ v.1).Nonempty) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough v.1) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U) :
    (∃! u, ¬ IsLocal U W u ∧ v ∈ range (W.vertex u) ∧ w ∈ range (W.vertex u)) ∧
      ∃! c : FanCell U W ε ε', v ∈ range (cellVertex U W ε ε' c) ∧
        w ∈ range (cellVertex U W ε ε' c) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_side hv hw hvw
    rcases Sym2.eq_iff.1 hk with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · have := h.existsUnique_wall hU he hout hin (s := (t, k)) (by rw [e₁]) (by rw [e₂, hfst])
      rwa [e₁, e₂] at this
    · have := h.existsUnique_wall hU he hout hin (s := (t, k)) (by rw [e₁, hfst]) (by rw [e₂])
      rw [e₁, e₂] at this
      simpa only [and_comm (a := w ∈ _)] using this
  obtain ⟨l, z, hz, hlt, hvwz⟩ :=
    h.exists_step_of_local hU he hout hin ht hvw hv hw rfl hfst.symm
  obtain ⟨c, hce, hc₁, hc₂⟩ := exists_cell_of_step he hout hz
  have key : ∀ {d : FanCell U W ε ε'}, (v ∈ range (cellVertex U W ε ε' d) ∧
      w ∈ range (cellVertex U W ε ε' d)) ↔ (v.1, z.1) ∈ range (cellVertex U W ε ε' d) ∧
        (v.1, z.2) ∈ range (cellVertex U W ε ε' d) := fun {d} => by
    rcases hvwz with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [← e₁, ← e₂]
    · rw [← e₁, ← e₂, and_comm]
  refine ⟨c, key.2 ⟨hc₁, hc₂⟩, fun d hd => ?_⟩
  obtain ⟨-, -, -, hde⟩ := h.upright_of_cell ht hv hw hd.1 hd.2
  exact h.cell_eq_of_step hz hlt
    ((h.outer_eq hU he hout hin hde d.1.1.2).trans hce.symm) (key.1 hd) ⟨hc₁, hc₂⟩

/-- Along an upright edge of the piece the cell is turned and labelled as the wall. -/
theorem cell_side_eq {t : Fin W.numTriangles} (ht : IsLocal U W t) {x : W.toFoam.Side}
    (hx : ¬ IsLocal U W x.1) (hv : tail W.vertex x ∈ range (W.vertex t))
    (hw : head W.vertex x ∈ range (W.vertex t)) {c : FanCell U W ε ε'}
    (hc₁ : tail W.vertex x ∈ range (cellVertex U W ε ε' c))
    (hc₂ : head W.vertex x ∈ range (cellVertex U W ε ε' c)) :
    c.2.1 = (tail W.vertex x, head W.vertex x) ∧
      W.thickness (W.toFoam.facet x.1) = Γ.thickness c.1.1.1 := by
  have hvw : tail W.vertex x ≠ head W.vertex x := Foam.tail_ne_head x
  obtain ⟨hfst, hU, hin, hce⟩ := h.upright_of_cell ht hv hw hc₁ hc₂
  obtain ⟨hrise, hfall, hlabel⟩ := h.wall_side hU hce c.1.1.2 hin hx rfl hfst.symm
  refine ⟨?_, hlabel⟩
  obtain ⟨l, z, hz, hlt, hcase⟩ :=
    h.exists_step_of_local hU hce c.1.1.2 hin ht hvw hv hw rfl hfst.symm
  set p := (tail W.vertex x).1
  rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at hc₁ hrise hfall ⊢ <;>
    rw [e₂] at hc₂ hrise hfall ⊢ <;> dsimp only at hrise hfall
  · rcases (h.cell_of_step hz hlt c hc₁ hc₂).2.2 with ⟨-, es⟩ | ⟨eh, -⟩
    · exact es
    · linarith [hfall eh]
  · rcases (h.cell_of_step hz hlt c hc₂ hc₁).2.2 with ⟨et, -⟩ | ⟨-, es⟩
    · linarith [hrise et]
    · exact es

/-- Along an upright edge the wall and the cell lie in one half-plane. -/
theorem cell_apex {t u : Fin W.numTriangles} (ht : IsLocal U W t) (hu : ¬ IsLocal U W u)
    {c : FanCell U W ε ε'} {v w : (ℝ × ℝ) × ℝ} (hvw : v ≠ w) (hv : v ∈ range (W.vertex t))
    (hw : w ∈ range (W.vertex t)) (hc₁ : v ∈ range (cellVertex U W ε ε' c))
    (hc₂ : w ∈ range (cellVertex U W ε ε' c)) {p p' : (ℝ × ℝ) × ℝ}
    (hp : range (W.vertex u) = {v, w, p}) (hp' : range (cellVertex U W ε ε' c) = {v, w, p'}) :
    ∃ k m : ℝ, 0 < k ∧ p' - v = k • (p - v) + m • (w - v) := by
  obtain ⟨hfst, hU, hin, hce⟩ := h.upright_of_cell ht hv hw hc₁ hc₂
  obtain ⟨-, hcase⟩ := h.cell_pair c hvw hc₁ hc₂ hfst
  have hC : p' = cellVertex U W ε ε' c 2 := by
    refine (eq_of_range_triple (hp'.symm.trans ?_).symm ?_ ?_).symm
    · rw [range_cellVertex]
      rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
      exact Set.insert_comm _ _ _
    all_goals
      intro e
      obtain ⟨r₁, r₂⟩ := h.cell_rim_fst c
      have e' := congrArg Prod.fst e
      rw [cell_centre] at e'
      rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at r₁ <;> rw [e₂] at r₂ <;>
        rcases r₁ with r | r <;> rcases r₂ with r' | r' <;>
          first
          | exact (middle_ne_end _ _).1 (e'.trans r)
          | exact (middle_ne_end _ _).2 (e'.trans r)
          | exact (middle_ne_end _ _).1 (e'.trans r')
          | exact (middle_ne_end _ _).2 (e'.trans r')
  obtain ⟨i, hi⟩ : v ∈ range (W.vertex u) := hp ▸ by simp
  obtain ⟨j, hj⟩ : w ∈ range (W.vertex u) := hp ▸ by simp
  obtain ⟨k, hk⟩ : p ∈ range (W.vertex u) := hp ▸ by simp
  obtain ⟨g, hgout, -, hg⟩ := h.wall_at hu (i := i) (by rw [hi]; exact hU)
  rw [hi] at hg
  obtain ⟨hgt, hcomb⟩ := hg hin
  obtain rfl := h.outer_eq hU hce c.1.1.2 hin hgt hgout
  obtain ⟨a, ha, hka⟩ := hcomb k
  rw [hk] at hka
  obtain ⟨hpv, hpw⟩ := third_ne (W.vertex_injective u) hvw hp
  have hp₁ : p.1 ≠ v.1 := by
    have := third_fst_ne (W := W) (t := u) (i := i) (j := j) (l := k)
      (fun e => hvw (by rw [← hi, ← hj, e])) (fun e => hpv (by rw [← hi, ← hk, e]))
      (fun e => hpw (by rw [← hj, ← hk, e])) (p := v.1) (by rw [hi]) (by rw [hj, hfst])
    rwa [hk] at this
  have ha0 : 0 < a := lt_of_le_of_ne ha fun e => hp₁ (by
    rw [← e, zero_smul] at hka; exact sub_eq_zero.1 hka)
  have hwv : w.2 - v.2 ≠ 0 := sub_ne_zero.2 fun e => hvw (Prod.ext hfst e.symm)
  refine ⟨a⁻¹, ((p'.2 - v.2) - a⁻¹ * (p.2 - v.2)) / (w.2 - v.2), inv_pos.2 ha0, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, hfst.symm, sub_self, smul_zero,
      add_zero, hka, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul, hC, cell_centre]
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hwv]
    ring

/-- The triangles along an edge of the piece, in the foam and with standard walls: they have there
the same sides, labels and half-planes. -/
theorem exists_side_map {t : Fin W.numTriangles} (ht : IsLocal U W t) {v w : (ℝ × ℝ) × ℝ}
    (hvw : v ≠ w) (hv : v ∈ range (W.vertex t)) (hw : w ∈ range (W.vertex t)) :
    ∃ β : {u // v ∈ range (W.vertex u) ∧ w ∈ range (W.vertex u)} ≃
        {u // v ∈ range (fanVertex U W ε ε' u) ∧ w ∈ range (fanVertex U W ε ε' u)},
      (∀ u (hu : IsLocal U W u.1), (β u).1 = fanIndex U W ε ε' (.inl ⟨u.1, hu⟩)) ∧
      (∀ u k, edge W.vertex (u.1, k) = s(v, w) → ∃ k',
        tail (fanVertex U W ε ε') ((β u).1, k') = tail W.vertex (u.1, k) ∧
          head (fanVertex U W ε ε') ((β u).1, k') = head W.vertex (u.1, k)) ∧
      (∀ u, fanLabel U W ε ε' (β u).1 = W.thickness (W.toFoam.facet u.1)) ∧
      ∀ u, ∀ p p' : (ℝ × ℝ) × ℝ, range (W.vertex u.1) = {v, w, p} →
        range (fanVertex U W ε ε' (β u).1) = {v, w, p'} →
        ∃ c m : ℝ, 0 < c ∧ p' - v = c • (p - v) + m • (w - v) := by
  classical
  have wall : ∀ {u}, ¬ IsLocal U W u → v ∈ range (W.vertex u) → w ∈ range (W.vertex u) →
      (∃! u, ¬ IsLocal U W u ∧ v ∈ range (W.vertex u) ∧ w ∈ range (W.vertex u)) ∧
        ∃! c : FanCell U W ε ε', v ∈ range (cellVertex U W ε ε' c) ∧
          w ∈ range (cellVertex U W ε ε' c) := fun hu hv' hw' => by
    obtain ⟨hfst, hU, hin, e, he, hout⟩ := h.upright_of_wall ht hu hvw hv hw hv' hw'
    exact h.existsUnique_cell ht hvw hv hw hfst hU hin he hout
  let g : {u // v ∈ range (W.vertex u) ∧ w ∈ range (W.vertex u)} →
      {u // v ∈ range (fanVertex U W ε ε' u) ∧ w ∈ range (fanVertex U W ε ε' u)} := fun u =>
    if hl : IsLocal U W u.1 then ⟨fanIndex U W ε ε' (.inl ⟨u.1, hl⟩), by
      rw [fanVertex_index]; exact u.2⟩
    else ⟨fanIndex U W ε ε' (.inr (wall hl u.2.1 u.2.2).2.exists.choose), by
      rw [fanVertex_index]; exact (wall hl u.2.1 u.2.2).2.exists.choose_spec⟩
  have gl : ∀ u (hl : IsLocal U W u.1), (g u).1 = fanIndex U W ε ε' (.inl ⟨u.1, hl⟩) :=
    fun u hl => by simp only [g, dif_pos hl]
  have gw : ∀ u, ¬ IsLocal U W u.1 → ∃ c, (g u).1 = fanIndex U W ε ε' (.inr c) ∧
      v ∈ range (cellVertex U W ε ε' c) ∧ w ∈ range (cellVertex U W ε ε' c) := fun u hl =>
    ⟨_, by simp only [g, dif_neg hl], (wall hl u.2.1 u.2.2).2.exists.choose_spec⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun u u' e => ?_, fun u' => ?_⟩
    · have e' := congrArg Subtype.val e
      by_cases hl : IsLocal U W u.1 <;> by_cases hl' : IsLocal U W u'.1
      · rw [gl u hl, gl u' hl'] at e'
        have e₂ := Sum.inl.inj ((fanIndex U W ε ε').injective e')
        exact Subtype.ext (by simpa using e₂)
      · obtain ⟨c, hc, -⟩ := gw u' hl'
        rw [gl u hl, hc] at e'
        exact absurd ((fanIndex U W ε ε').injective e') Sum.inl_ne_inr
      · obtain ⟨c, hc, -⟩ := gw u hl
        rw [gl u' hl', hc] at e'
        exact absurd ((fanIndex U W ε ε').injective e') Sum.inr_ne_inl
      · exact Subtype.ext ((wall hl u.2.1 u.2.2).1.unique ⟨hl, u.2⟩ ⟨hl', u'.2⟩)
    · obtain ⟨u', hu'⟩ := u'
      rcases fanIndex_cases u' with ⟨a, rfl⟩ | ⟨c, rfl⟩
      · rw [fanVertex_index] at hu'
        exact ⟨⟨a.1, hu'⟩, Subtype.ext (gl ⟨a.1, hu'⟩ a.2)⟩
      · rw [fanVertex_index] at hu'
        obtain ⟨hfst, hU, hin, hce⟩ := h.upright_of_cell ht hv hw hu'.1 hu'.2
        obtain ⟨⟨a, ⟨hal, ha⟩, -⟩, hc⟩ := h.existsUnique_cell ht hvw hv hw hfst hU hin hce c.1.1.2
        obtain ⟨d, hd, hd'⟩ := gw ⟨a, ha⟩ hal
        exact ⟨⟨a, ha⟩, Subtype.ext (by rw [hd, hc.unique hd' hu'])⟩
  have ends : ∀ {u k}, edge W.vertex (u, k) = s(v, w) →
      ∀ {S : Set ((ℝ × ℝ) × ℝ)}, v ∈ S → w ∈ S →
        tail W.vertex (u, k) ∈ S ∧ head W.vertex (u, k) ∈ S := fun {u k} hk S a b => by
    rcases Sym2.eq_iff.1 hk with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
    exacts [⟨a, b⟩, ⟨b, a⟩]
  refine ⟨Equiv.ofBijective g hbij, gl, fun u k hk => ?_, fun u => ?_, fun u p p' hp hp' => ?_⟩ <;>
    simp only [Equiv.ofBijective_apply] at * <;> by_cases hl : IsLocal U W u.1
  · exact ⟨k, by rw [gl u hl, tail, fanVertex_index]; rfl,
      by rw [gl u hl, head, fanVertex_index]; rfl⟩
  · obtain ⟨c, hc, hc'⟩ := gw u hl
    obtain ⟨a, b⟩ := ends hk hv hw
    obtain ⟨a', b'⟩ := ends hk hc'.1 hc'.2
    obtain ⟨es, -⟩ := h.cell_side_eq ht (x := (u.1, k)) hl a b a' b'
    exact ⟨0, by rw [hc, tail, fanVertex_index]; exact congrArg Prod.fst es,
      by rw [hc, head, fanVertex_index]; exact congrArg Prod.snd es⟩
  · rw [gl u hl, fanLabel_index]
    rfl
  · obtain ⟨c, hc, hc'⟩ := gw u hl
    obtain ⟨k, hk⟩ := exists_side u.2.1 u.2.2 hvw
    obtain ⟨a, b⟩ := ends hk hv hw
    obtain ⟨a', b'⟩ := ends hk hc'.1 hc'.2
    rw [hc, fanLabel_index]
    exact (h.cell_side_eq ht (x := (u.1, k)) hl a b a' b').2.symm
  · rw [gl u hl, fanVertex_index] at hp'
    obtain ⟨a, b⟩ := third_ne (W.vertex_injective u.1) hvw hp
    obtain rfl := eq_of_range_triple (hp.symm.trans hp') a b
    exact ⟨1, 0, one_pos, by simp⟩
  · obtain ⟨c, hc, hc'⟩ := gw u hl
    rw [hc, fanVertex_index] at hp'
    exact h.cell_apex ht hl hvw hv hw hc'.1 hc'.2 hp hp'

/-- **The triangles along an edge of the piece.** -/
theorem exists_local_side_map {t : Fin W.numTriangles} (ht : IsLocal U W t)
    {v w : (ℝ × ℝ) × ℝ} (hvw : v ≠ w) (hv : v ∈ range (W.vertex t))
    (hw : w ∈ range (W.vertex t)) :
    ∃ β : {u // v ∈ range (W.vertex u) ∧ w ∈ range (W.vertex u)} ≃
        {u // v ∈ range (fanVertex U W ε ε' u) ∧ w ∈ range (fanVertex U W ε ε' u)},
      (∀ u (hu : IsLocal U W u.1), (β u).1 = fanIndex U W ε ε' (.inl ⟨u.1, hu⟩)) ∧
      ∀ u, ∀ p p' : (ℝ × ℝ) × ℝ, range (W.vertex u.1) = {v, w, p} →
        range (fanVertex U W ε ε' (β u).1) = {v, w, p'} →
        ∃ c m : ℝ, 0 < c ∧ p' - v = c • (p - v) + m • (w - v) := by
  obtain ⟨β, h₁, -, -, h₄⟩ := h.exists_side_map ht hvw hv hw
  exact ⟨β, h₁, h₄⟩

/-- An edge of the piece is that of a foam. -/
theorem edgeShape_of_local {t : Fin W.numTriangles} (ht : IsLocal U W t)
    {y : Fin (fanSize U W ε ε') × Fin 3}
    (hv : tail (fanVertex U W ε ε') y ∈ range (W.vertex t))
    (hw : head (fanVertex U W ε ε') y ∈ range (W.vertex t)) :
    EdgeShape (fanVertex U W ε ε') (fanLabel U W ε ε') y := by
  classical
  have hinj := h.fan_vertex_injective
  have hyne : tail (fanVertex U W ε ε') y ≠ head (fanVertex U W ε ε') y := fun e => by
    have := hinj y.1 e
    omega
  obtain ⟨k₀, hk₀⟩ := exists_side hv hw hyne
  set s : W.toFoam.Side := (t, k₀)
  have hvw : head W.vertex s ≠ tail W.vertex s := (Foam.tail_ne_head s).symm
  obtain ⟨β, -, hside, hlabel, hhalf⟩ :=
    h.exists_side_map ht hvw (mem_range_self _) (mem_range_self _)
  have hmem : ∀ x ∈ sidesAlong W.vertex s,
      head W.vertex s ∈ range (W.vertex x.1) ∧ tail W.vertex s ∈ range (W.vertex x.1) :=
    fun x hx => mem_range_of_edge ((by simpa [sidesAlong] using hx :
      edge W.vertex x = edge W.vertex s).trans Sym2.eq_swap)
  choose k hkt hkh using fun x : W.toFoam.Side => fun hx : x ∈ sidesAlong W.vertex s =>
    hside ⟨x.1, hmem x hx⟩ x.2 ((by simpa [sidesAlong] using hx :
      edge W.vertex x = edge W.vertex s).trans Sym2.eq_swap)
  let f : W.toFoam.Side → Fin (fanSize U W ε ε') × Fin 3 := fun x =>
    if hx : x ∈ sidesAlong W.vertex s then ((β ⟨x.1, hmem x hx⟩).1, k x hx) else y
  have ft : ∀ x ∈ sidesAlong W.vertex s, tail (fanVertex U W ε ε') (f x) = tail W.vertex x :=
    fun x hx => by simp only [f, dif_pos hx]; exact hkt x hx
  have fh : ∀ x ∈ sidesAlong W.vertex s, head (fanVertex U W ε ε') (f x) = head W.vertex x :=
    fun x hx => by simp only [f, dif_pos hx]; exact hkh x hx
  have fe : ∀ x ∈ sidesAlong W.vertex s,
      edge (fanVertex U W ε ε') (f x) = edge W.vertex s := fun x hx => by
    rw [show edge (fanVertex U W ε ε') (f x) = edge W.vertex x by
      simp only [edge, ft x hx, fh x hx]]
    simpa [sidesAlong] using hx
  have finj : ∀ x ∈ sidesAlong W.vertex s, ∀ x' ∈ sidesAlong W.vertex s, f x = f x' → x = x' :=
    fun x hx x' hx' e => by
      have e' := congrArg Prod.fst e
      simp only [f, dif_pos hx, dif_pos hx'] at e'
      have h₁ : x.1 = x'.1 := congrArg Subtype.val (β.injective (Subtype.ext e'))
      refine Prod.ext h₁ ?_
      obtain ⟨a, i⟩ := x
      obtain ⟨b, j⟩ := x'
      obtain rfl : a = b := h₁
      exact side_unique W.vertex_injective ((by simpa [sidesAlong] using hx :
        edge W.vertex (a, i) = edge W.vertex s).trans (by simpa [sidesAlong, eq_comm] using hx'))
  have fsurj : ∀ z, edge (fanVertex U W ε ε') z = edge W.vertex s →
      ∃ x ∈ sidesAlong W.vertex s, f x = z := fun z hz => by
    obtain ⟨h₁, h₂⟩ := mem_range_of_edge (hz.trans Sym2.eq_swap)
    obtain ⟨u, hu⟩ := β.surjective ⟨z.1, h₁, h₂⟩
    obtain ⟨j, hj⟩ := exists_side u.2.1 u.2.2 hvw
    have hx : ((u.1, j) : W.toFoam.Side) ∈ sidesAlong W.vertex s := by
      simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj.trans Sym2.eq_swap
    refine ⟨_, hx, ?_⟩
    have e₁ : (f (u.1, j)).1 = z.1 := by
      simp only [f, dif_pos hx]
      exact congrArg Subtype.val hu
    obtain ⟨a, i⟩ := z
    generalize hq : f (u.1, j) = q at e₁ ⊢
    obtain ⟨b, l⟩ := q
    obtain rfl : b = a := e₁
    refine Prod.ext rfl (side_unique (t := b) hinj ?_)
    rw [← hq, fe _ hx, hz]
  obtain ⟨x, hx, hxy⟩ := fsurj y hk₀.symm
  rw [← hxy]
  refine edgeShape_transfer (edgeShape_of_foam W s) f finj (fun z hz => ?_) ft fh
    (fun z hz => by simp only [f, dif_pos hz]; exact hlabel _) (fun z hz => ?_) hx
  · ext q
    rw [Finset.mem_image, sidesAlong, Finset.mem_filter, fe z hz]
    refine ⟨fun hq => fsurj q hq.2, ?_⟩
    rintro ⟨r, hr, rfl⟩
    exact ⟨Finset.mem_univ _, fe r hr⟩
  · have hrange : ∀ {T : ℕ} {V : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {q : Fin T × Fin 3},
        edge V q = edge W.vertex s →
          range (V q.1) = {head W.vertex s, tail W.vertex s, V q.1 (q.2 + 2)} := by
      intro T V q hq
      rw [range_eq_side]
      rcases Sym2.eq_iff.1 hq with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
      exact Set.insert_comm _ _ _
    have h₁ := hrange (V := W.vertex) (q := z) (by simpa [sidesAlong] using hz)
    have h₂ := hrange (fe z hz)
    refine hhalf ⟨z.1, hmem z hz⟩ _ _ h₁ ?_
    rw [← h₂]
    simp only [f, dif_pos hz]

/-- The sides along one edge in one triangle are one. -/
theorem fan_side_eq {x y : Fin (fanSize U W ε ε') × Fin 3} (h₁ : x.1 = y.1)
    (h₂ : edge (fanVertex U W ε ε') x = edge (fanVertex U W ε ε') y) : x = y := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  obtain rfl : a = b := h₁
  exact Prod.ext rfl (side_unique (t := a) h.fan_vertex_injective h₂)

omit h in
/-- The ends of a side of a cell. -/
theorem cell_ends (c : FanCell U W ε ε') (k : Fin 3) :
    tail (fanVertex U W ε ε') (fanIndex U W ε ε' (.inr c), k) = cellVertex U W ε ε' c k ∧
      head (fanVertex U W ε ε') (fanIndex U W ε ε' (.inr c), k) =
        cellVertex U W ε ε' c (k + 1) := by
  simp [tail, head, fanVertex_index]

/-- A spoke lies in two cells. -/
theorem edgeShape_spoke (c : FanCell U W ε ε') :
    EdgeShape (fanVertex U W ε ε') (fanLabel U W ε ε') (fanIndex U W ε ε' (.inr c), 1) := by
  have hL := h.isLayer c.1
  obtain ⟨τ, hτ, eτ⟩ := hL.exists_succ c.2.2
  set d : FanCell U W ε ε' := ⟨c.1, τ, hτ⟩
  set s : Fin (fanSize U W ε ε') × Fin 3 := (fanIndex U W ε ε' (.inr c), 1)
  set s' : Fin (fanSize U W ε ε') × Fin 3 := (fanIndex U W ε ε' (.inr d), 2)
  have ht : tail (fanVertex U W ε ε') s = c.2.1.2 := (cell_ends c 1).1
  have hh : head (fanVertex U W ε ε') s = cellVertex U W ε ε' c 2 := (cell_ends c 1).2
  have ht' : tail (fanVertex U W ε ε') s' = cellVertex U W ε ε' c 2 := (cell_ends d 2).1
  have hh' : head (fanVertex U W ε ε') s' = c.2.1.2 := (cell_ends d 2).2.trans eτ
  have he : edge (fanVertex U W ε ε') s' = edge (fanVertex U W ε ε') s := by
    simp only [edge, ht, hh, ht', hh', Sym2.eq_swap]
  have hne : s ≠ s' := fun e => by simp [s, s'] at e
  refine Or.inr (Or.inl ⟨s', ?_, hne, ht'.trans hh.symm, ?_⟩)
  · ext q
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hq => ?_, by rintro (rfl | rfl) <;> first | rfl | exact he⟩
    obtain ⟨hm₁, hm₂⟩ := mem_range_of_edge (hq.trans (congrArg₂ (fun a b => s(a, b)) ht hh))
    obtain ⟨⟨y, ν, hν⟩, hx, rfl⟩ := h.centre_cases c hm₂
    rw [hx, fanVertex_index] at hm₁
    simp only [Sum.elim_inr, range_cellVertex, mem_insert_iff, mem_singleton_iff] at hm₁
    rcases hm₁ with e | e | e
    · obtain rfl := hL.eq_of_tail hν hτ (e.symm.trans eτ.symm)
      exact Or.inr (h.fan_side_eq hx (hq.trans he.symm))
    · obtain rfl := hL.eq_of_head hν c.2.2 e.symm
      exact Or.inl (h.fan_side_eq hx hq)
    · exact absurd e.symm (hL.centre_ne c.2.2).2
  · simp only [s, s', fanLabel_index]
    rfl

/-- The cell below. -/
private abbrev bottomCell (e : {e : Fin Γ.numEdges // Γ.tail e ∉ U ∨ Γ.head e ∉ U}) (l : Fin 3) :
    FanCell U W ε ε' :=
  ⟨(e, l), ((Γ.head e.1, wallLevel ε ε' l.castSucc), (Γ.tail e.1, wallLevel ε ε' l.castSucc)),
    Or.inl (Or.inl (Or.inl rfl))⟩

/-- The cell above. -/
private abbrev topCell (e : {e : Fin Γ.numEdges // Γ.tail e ∉ U ∨ Γ.head e ∉ U}) (l : Fin 3) :
    FanCell U W ε ε' :=
  ⟨(e, l), ((Γ.tail e.1, wallLevel ε ε' l.succ), (Γ.head e.1, wallLevel ε ε' l.succ)),
    Or.inl (Or.inl (Or.inr rfl))⟩

/-- A level edge over a segment that leaves the set lies only in cells below or above it. -/
theorem level_side (e : {e : Fin Γ.numEdges // Γ.tail e ∉ U ∨ Γ.head e ∉ U}) (l₀ : Fin 3)
    {u : ℝ} (hu : u = wallLevel ε ε' l₀.castSucc ∨ u = wallLevel ε ε' l₀.succ)
    {q : Fin (fanSize U W ε ε') × Fin 3}
    (hq : edge (fanVertex U W ε ε') q = s((Γ.tail e.1, u), (Γ.head e.1, u))) :
    ∃ l, (u = wallLevel ε ε' l.castSucc ∧ q = (fanIndex U W ε ε' (.inr (bottomCell e l)), 0)) ∨
      (u = wallLevel ε ε' l.succ ∧ q = (fanIndex U W ε ε' (.inr (topCell e l)), 0)) := by
  obtain ⟨hm₁, hm₂⟩ := mem_range_of_edge hq
  have hab := Γ.tail_ne_head e.1
  rcases fanIndex_cases q.1 with ⟨t, ht⟩ | ⟨x, hx⟩
  · rw [ht, fanVertex_index] at hm₁ hm₂
    have hc : (Γ.tail e.1, u) ∈ range (cellVertex U W ε ε'
        (if u = wallLevel ε ε' l₀.castSucc then bottomCell e l₀ else topCell e l₀)) ∧
      (Γ.head e.1, u) ∈ range (cellVertex U W ε ε'
        (if u = wallLevel ε ε' l₀.castSucc then bottomCell e l₀ else topCell e l₀)) := by
      by_cases hb : u = wallLevel ε ε' l₀.castSucc
      · rw [if_pos hb]; subst hb
        exact ⟨⟨1, rfl⟩, 0, rfl⟩
      · rw [if_neg hb]; obtain rfl := hu.resolve_left hb
        exact ⟨⟨0, rfl⟩, 1, rfl⟩
    exact absurd (h.upright_of_cell t.2 hm₁ hm₂ hc.1 hc.2).1 hab
  · rw [hx, fanVertex_index] at hm₁ hm₂
    obtain ⟨⟨g, l⟩, τ, hτ⟩ := x
    have rim : ∀ {a : ℝ × ℝ}, a = Γ.tail e.1 ∨ a = Γ.head e.1 →
        (a, u) ∈ range (cellVertex U W ε ε' ⟨(g, l), τ, hτ⟩) → (a, u) = τ.1 ∨ (a, u) = τ.2 := by
      intro a ha hm
      rw [range_cellVertex] at hm
      simp only [mem_insert_iff, mem_singleton_iff, ← or_assoc] at hm
      refine hm.resolve_right fun e' => ?_
      have e'' := congrArg Prod.fst e'
      rw [cell_centre] at e''
      exact ha.elim (fun ha => (middle_ne_end _ _).1 (e''.symm.trans ha))
        fun ha => (middle_ne_end _ _).2 (e''.symm.trans ha)
    simp only [Sum.elim_inr] at hm₁ hm₂
    have k₁ := rim (Or.inl rfl) hm₁
    have k₂ := rim (Or.inr rfl) hm₂
    have hcase : (τ.1.1 ≠ τ.2.1 ∧ τ.1.2 = u ∧ τ.2.2 = u ∧
        s(Γ.tail e.1, Γ.head e.1) = s(τ.1.1, τ.2.1)) := by
      rcases k₁ with a | a <;> rcases k₂ with b | b
      · exact absurd (congrArg Prod.fst (a.trans b.symm)) hab
      · rw [← a, ← b]; exact ⟨hab, rfl, rfl, rfl⟩
      · rw [← a, ← b]; exact ⟨hab.symm, rfl, rfl, Sym2.eq_swap⟩
      · exact absurd (congrArg Prod.fst (a.trans b.symm)) hab
    obtain ⟨hne, hu₁, -, hends⟩ := hcase
    rcases IsLayer.side_cases hτ with rfl | rfl | ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩
    · obtain rfl : e = g := Subtype.ext (Γ.eq_of_ends (hends.trans Sym2.eq_swap))
      refine ⟨l, Or.inl ⟨hu₁.symm, h.fan_side_eq hx ?_⟩⟩
      rw [hq, edge, (cell_ends _ _).1, (cell_ends _ _).2, ← hu₁]
      exact Sym2.eq_swap
    · obtain rfl : e = g := Subtype.ext (Γ.eq_of_ends hends)
      refine ⟨l, Or.inr ⟨hu₁.symm, h.fan_side_eq hx ?_⟩⟩
      rw [hq, edge, (cell_ends _ _).1, (cell_ends _ _).2, ← hu₁]
      rfl
    · exact absurd rfl hne
    · exact absurd rfl hne

/-- The bottom of a layer is in the lower plane or between two layers. -/
theorem edgeShape_bottom (e : {e : Fin Γ.numEdges // Γ.tail e ∉ U ∨ Γ.head e ∉ U}) (l : Fin 3) :
    EdgeShape (fanVertex U W ε ε') (fanLabel U W ε ε')
      (fanIndex U W ε ε' (.inr (bottomCell e l)), 0) := by
  set s : Fin (fanSize U W ε ε') × Fin 3 := (fanIndex U W ε ε' (.inr (bottomCell e l)), 0)
  have ht : tail (fanVertex U W ε ε') s = (Γ.head e.1, wallLevel ε ε' l.castSucc) :=
    (cell_ends _ _).1
  have hh : head (fanVertex U W ε ε') s = (Γ.tail e.1, wallLevel ε ε' l.castSucc) :=
    (cell_ends _ _).2
  have hall : ∀ {q}, q ∈ sidesAlong (fanVertex U W ε ε') s → ∃ m,
      (wallLevel ε ε' l.castSucc = wallLevel ε ε' m.castSucc ∧
          q = (fanIndex U W ε ε' (.inr (bottomCell e m)), 0)) ∨
        (wallLevel ε ε' l.castSucc = wallLevel ε ε' m.succ ∧
          q = (fanIndex U W ε ε' (.inr (topCell e m)), 0)) := fun {q} hq => by
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact h.level_side e l (Or.inl rfl)
      (hq.trans (by simp only [edge, ht, hh]; exact Sym2.eq_swap))
  have h₁ := h.pos
  have h₂ := h.posTop
  have h₃ := h.room
  have same : ∀ {m : Fin 3}, wallLevel ε ε' l.castSucc = wallLevel ε ε' m.castSucc → m = l := by
    intro m e'
    rcases lt_trichotomy m l with hlt | heq | hlt
    · linarith [h.wallLevel_lt m, h.wallLevel_mono hlt]
    · exact heq
    · linarith [h.wallLevel_lt l, h.wallLevel_mono hlt]
  obtain rfl | ⟨m, hm, hml⟩ : l = 0 ∨ ∃ m : Fin 3, m.succ = l.castSucc ∧ m < l := by
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    exacts [Or.inl rfl, Or.inr ⟨0, rfl, by decide⟩, Or.inr ⟨1, rfl, by decide⟩]
  · refine Or.inl ⟨Finset.card_eq_one.2 ⟨s, Finset.eq_singleton_iff_unique_mem.2
      ⟨self_mem_sidesAlong s, fun q hq => ?_⟩⟩, Or.inl ⟨by rw [ht]; rfl, by rw [hh]; rfl⟩⟩
    obtain ⟨m, ⟨e', hqm⟩ | ⟨e', -⟩⟩ := hall hq
    · rw [hqm, same e']
    · linarith [h.wallLevel_lt m, (h.wallLevel_mem m.castSucc).1,
        show wallLevel ε ε' (0 : Fin 3).castSucc = 0 from rfl]
  · set s' : Fin (fanSize U W ε ε') × Fin 3 := (fanIndex U W ε ε' (.inr (topCell e m)), 0)
    have ht' : tail (fanVertex U W ε ε') s' = (Γ.tail e.1, wallLevel ε ε' l.castSucc) := by
      rw [← hm]; exact (cell_ends _ _).1
    have hh' : head (fanVertex U W ε ε') s' = (Γ.head e.1, wallLevel ε ε' l.castSucc) := by
      rw [← hm]; exact (cell_ends _ _).2
    have hne : s ≠ s' := fun e' => Γ.tail_ne_head e.1 (by
      have := congrArg (fun q => (tail (fanVertex U W ε ε') q).1) e'
      rw [ht, ht'] at this
      exact this.symm)
    refine Or.inr (Or.inl ⟨s', ?_, hne, ht'.trans hh.symm, ?_⟩)
    · ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hq => ?_, ?_⟩
      · obtain ⟨n, ⟨e', hqn⟩ | ⟨e', hqn⟩⟩ := hall hq
        · exact Or.inl (by rw [hqn, same e'])
        · refine Or.inr ?_
          rw [← hm] at e'
          rcases lt_trichotomy m n with hlt | rfl | hlt
          · linarith [h.wallLevel_lt n, h.wallLevel_mono hlt]
          · exact hqn
          · linarith [h.wallLevel_lt m, h.wallLevel_mono hlt]
      · rintro (rfl | rfl)
        · exact self_mem_sidesAlong s
        · simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, edge, ht, hh, ht',
            hh', Sym2.eq_swap]
    · simp only [s, s', fanLabel_index]
      rfl

/-- The top of a layer is in the upper plane or the bottom of the next. -/
theorem edgeShape_top (e : {e : Fin Γ.numEdges // Γ.tail e ∉ U ∨ Γ.head e ∉ U}) (l : Fin 3) :
    EdgeShape (fanVertex U W ε ε') (fanLabel U W ε ε')
      (fanIndex U W ε ε' (.inr (topCell e l)), 0) := by
  set s : Fin (fanSize U W ε ε') × Fin 3 := (fanIndex U W ε ε' (.inr (topCell e l)), 0)
  have ht : tail (fanVertex U W ε ε') s = (Γ.tail e.1, wallLevel ε ε' l.succ) :=
    (cell_ends _ _).1
  have hh : head (fanVertex U W ε ε') s = (Γ.head e.1, wallLevel ε ε' l.succ) :=
    (cell_ends _ _).2
  obtain rfl | ⟨m, hm⟩ : l = 2 ∨ ∃ m : Fin 3, m.castSucc = l.succ := by
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    exacts [Or.inr ⟨1, rfl⟩, Or.inr ⟨2, rfl⟩, Or.inl rfl]
  · refine Or.inl ⟨Finset.card_eq_one.2 ⟨s, Finset.eq_singleton_iff_unique_mem.2
      ⟨self_mem_sidesAlong s, fun q hq => ?_⟩⟩, Or.inr ⟨by rw [ht]; rfl, by rw [hh]; rfl⟩⟩
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨n, ⟨e', -⟩ | ⟨e', hqn⟩⟩ := h.level_side e 2 (Or.inr rfl)
      (hq.trans (by simp only [edge, ht, hh]))
    · linarith [h.wallLevel_lt n, (h.wallLevel_mem n.succ).2,
        show wallLevel ε ε' (2 : Fin 3).succ = 1 from rfl]
    · rw [hqn]
      rcases lt_or_eq_of_le (show n ≤ 2 by omega) with hlt | rfl
      · linarith [h.wallLevel_lt 2, h.wallLevel_mono hlt]
      · rfl
  · refine edgeShape_of_mem (h.edgeShape_bottom e m) ?_
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [edge, edge, ht, hh, (cell_ends _ _).1, (cell_ends _ _).2, ← hm]
    exact Sym2.eq_swap

/-- An upright step over an end: the segments meet along it as they meet there, unless it is an
edge of the piece. -/
theorem edgeShape_upright {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p)
    (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U) {l : Fin 3} {z : ℝ × ℝ}
    (hz : z ∈ layerSteps (localPieces U W) ε ε' p l) {q : Fin (fanSize U W ε ε') × Fin 3}
    (hq : edge (fanVertex U W ε ε') q = s((p, z.1), (p, z.2))) :
    EdgeShape (fanVertex U W ε ε') (fanLabel U W ε ε') q := by
  classical
  obtain ⟨-, hlt, -⟩ := (h.layerSteps_isChain he hout l).mem z hz
  have hpq : ((p, z.1) : (ℝ × ℝ) × ℝ) ≠ (p, z.2) := fun e' => hlt.ne (congrArg Prod.snd e')
  by_cases hloc : ∃ t, IsLocal U W t ∧ (p, z.1) ∈ range (W.vertex t) ∧ (p, z.2) ∈ range (W.vertex t)
  · obtain ⟨t, ht, h₁, h₂⟩ := hloc
    rcases Sym2.eq_iff.1 hq with ⟨a, b⟩ | ⟨a, b⟩ <;>
      exact h.edgeShape_of_local ht (by rw [a]; assumption) (by rw [b]; assumption)
  have hnone : p ∈ U → innerAt U Γ p = ∅ := fun hp => Finset.not_nonempty_iff_eq_empty.1
    fun hin => hloc (h.exists_local_of_layerStep hp he hout hin hz)
  have hall : ∀ g ∈ Γ.segmentsThrough p, Γ.tail g ∉ U ∨ Γ.head g ∉ U := fun g hg => by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have hp : p ∈ U := (PlaneWeb.mem_segmentsThrough.1 hg).elim (fun e' => e' ▸ hcon.1)
      fun e' => e' ▸ hcon.2
    have : g ∈ innerAt U Γ p := Finset.mem_filter.2 ⟨hg, hcon⟩
    rw [hnone hp] at this
    exact Finset.notMem_empty g this
  choose cell hcell hc₁ hc₂ using fun g (hg : g ∈ Γ.segmentsThrough p) =>
    exists_cell_of_step hg (hall g hg) hz
  have horient : ∀ g (hg : g ∈ Γ.segmentsThrough p), (cell g hg).1.2 = l ∧
      ((Γ.tail g = p ∧ (cell g hg).2.1 = ((p, z.1), (p, z.2))) ∨
        (Γ.head g = p ∧ (cell g hg).2.1 = ((p, z.2), (p, z.1)))) := fun g hg => by
    obtain ⟨-, a, b⟩ := h.cell_of_step hz hlt _ (hc₁ g hg) (hc₂ g hg)
    exact ⟨a, b.imp (fun x => ⟨(congrArg Γ.tail (hcell g hg)).symm.trans x.1, x.2⟩)
      fun x => ⟨(congrArg Γ.head (hcell g hg)).symm.trans x.1, x.2⟩⟩
  -- the cells over the segments at the point, one triangle for each segment
  let V : Fin Γ.numEdges → Fin 3 → (ℝ × ℝ) × ℝ := fun g =>
    if hg : g ∈ Γ.segmentsThrough p then cellVertex U W ε ε' (cell g hg) else fun _ => (p, z.1)
  let f : Fin Γ.numEdges × Fin 3 → Fin (fanSize U W ε ε') × Fin 3 := fun x =>
    if hg : x.1 ∈ Γ.segmentsThrough p then (fanIndex U W ε ε' (.inr (cell x.1 hg)), x.2) else q
  have hV : ∀ g ∈ Γ.segmentsThrough p, ∀ k, fanVertex U W ε ε' (f (g, k)).1 = V g ∧
      (f (g, k)).2 = k ∧ fanLabel U W ε ε' (f (g, k)).1 = Γ.thickness g := fun g hg k => by
    simp only [f, V, dif_pos hg, fanVertex_index, fanLabel_index, Sum.elim_inr, hcell g hg,
      and_self]
  have hedge : ∀ g ∈ Γ.segmentsThrough p, edge V (g, 0) = s((p, z.1), (p, z.2)) := fun g hg => by
    have hV₀ : V g = cellVertex U W ε ε' (cell g hg) := dif_pos hg
    simp only [edge, tail, head, hV₀]
    rcases (horient g hg).2 with ⟨-, b⟩ | ⟨-, b⟩
    · exact congrArg (fun σ : _ × _ => s(σ.1, σ.2)) b
    · exact (congrArg (fun σ : _ × _ => s(σ.1, σ.2)) b).trans Sym2.eq_swap
  have hsides : ∀ g ∈ Γ.segmentsThrough p,
      sidesAlong V (g, 0) = (Γ.segmentsThrough p).image fun g => (g, 0) := fun g hg => by
    ext ⟨a, i⟩
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq, hedge g hg]
    refine ⟨fun hx => ?_, fun ⟨b, hb, hba, hi⟩ => by subst hba hi; exact hedge b hb⟩
    obtain ⟨h₁, h₂⟩ := mem_range_of_edge hx
    by_cases ha : a ∈ Γ.segmentsThrough p
    · refine ⟨a, ha, rfl, ?_⟩
      have hf : ∀ k, edge (fanVertex U W ε ε') (fanIndex U W ε ε' (.inr (cell a ha)), k) =
          edge V (a, k) := fun k => by
        simp only [edge, tail, head, fanVertex_index, V, dif_pos ha, Sum.elim_inr]
      exact congrArg Prod.snd (h.fan_side_eq (x := (fanIndex U W ε ε' (.inr (cell a ha)), 0))
        (y := (fanIndex U W ε ε' (.inr (cell a ha)), i)) rfl
        (by rw [hf, hf, hx, hedge a ha]))
    · obtain ⟨k, hk⟩ := h₂
      simp only [V, dif_neg ha] at hk
      exact absurd hk hpq
  have hsolve : ∀ x : Fin (fanSize U W ε ε') × Fin 3,
      edge (fanVertex U W ε ε') x = s((p, z.1), (p, z.2)) →
      ∃ g ∈ Γ.segmentsThrough p, f (g, 0) = x := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_range_of_edge hx
    rcases fanIndex_cases x.1 with ⟨t, ht⟩ | ⟨d, hd⟩
    · rw [ht, fanVertex_index] at h₁ h₂
      exact absurd ⟨t.1, t.2, h₁, h₂⟩ hloc
    · rw [hd, fanVertex_index] at h₁ h₂
      obtain ⟨hg, -, -⟩ := h.cell_of_step hz hlt d h₁ h₂
      refine ⟨_, hg, h.fan_side_eq ?_ ?_⟩
      · simp only [f, dif_pos hg]
        rw [hd, h.cell_eq_of_step hz hlt (hcell _ hg) ⟨hc₁ _ hg, hc₂ _ hg⟩ ⟨h₁, h₂⟩]
      · rw [hx, ← hedge _ hg]
        obtain ⟨a, b, -⟩ := hV _ hg 0
        simp only [edge, tail, head, a, b]
  obtain ⟨g₀, hg₀, hgq⟩ := hsolve q hq
  rw [← hgq]
  have hV₁ : ∀ x ∈ sidesAlong V (g₀, 0), x.1 ∈ Γ.segmentsThrough p ∧ x.2 = 0 := fun x hx => by
    rw [hsides g₀ hg₀, Finset.mem_image] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨hg, rfl⟩
  have hfst : ∀ x ∈ sidesAlong V (g₀, 0), tail (fanVertex U W ε ε') (f x) = tail V x ∧
      head (fanVertex U W ε ε') (f x) = head V x := fun x hx => by
    obtain ⟨a, b, -⟩ := hV _ (hV₁ x hx).1 x.2
    simp only [tail, head, Prod.mk.eta] at a b ⊢
    exact ⟨by rw [a, b], by rw [a, b]⟩
  refine edgeShape_transfer (label := Γ.thickness) ?_ f ?_ ?_ (fun x hx => (hfst x hx).1)
    (fun x hx => (hfst x hx).2) (fun x hx => (hV _ (hV₁ x hx).1 x.2).2.2)
    (fun x hx => ⟨1, 0, one_pos, ?_⟩) (self_mem_sidesAlong _)
  · refine edgeShape_vertical Γ hlt.ne (fun g => (g, 0))
      (fun a b e' => congrArg Prod.fst e') ?_ ?_ ?_ (fun g hg => rfl) hsides hg₀
      (zc := (wallLevel ε ε' l.castSucc + wallLevel ε ε' l.succ) / 2)
    · intro g hgp
      have hg := PlaneWeb.mem_segmentsThrough.2 (Or.inl hgp)
      rcases (horient g hg).2 with ⟨-, b⟩ | ⟨b, -⟩
      · have hV₀ : V g = cellVertex U W ε ε' (cell g hg) := dif_pos hg
        simp only [tail, head, hV₀]
        exact ⟨congrArg Prod.fst b, congrArg Prod.snd b⟩
      · exact absurd (hgp.trans b.symm) (Γ.tail_ne_head g)
    · intro g hgp
      have hg := PlaneWeb.mem_segmentsThrough.2 (Or.inr hgp)
      rcases (horient g hg).2 with ⟨b, -⟩ | ⟨-, b⟩
      · exact absurd (b.trans hgp.symm) (Γ.tail_ne_head g)
      · have hV₀ : V g = cellVertex U W ε ε' (cell g hg) := dif_pos hg
        simp only [tail, head, hV₀]
        exact ⟨congrArg Prod.fst b, congrArg Prod.snd b⟩
    · intro g hg
      have hV₀ : V g = cellVertex U W ε ε' (cell g hg) := dif_pos hg
      simp only [hV₀, show (0 : Fin 3) + 2 = 2 from rfl, cell_centre, hcell g hg,
        (horient g hg).1]
      rfl
  · intro x hx y hy e'
    obtain ⟨ha, ha'⟩ := hV₁ x hx
    obtain ⟨hb, hb'⟩ := hV₁ y hy
    refine Prod.ext ?_ (ha'.trans hb'.symm)
    simp only [f, dif_pos ha, dif_pos hb, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
      Sum.inr.injEq] at e'
    rw [← hcell _ ha, ← hcell _ hb, e'.1]
  · intro x hx
    ext y
    have hex : edge (fanVertex U W ε ε') (f x) = s((p, z.1), (p, z.2)) := by
      rw [show edge (fanVertex U W ε ε') (f x) = edge V x by
        simp only [edge, hfst x hx], ← hedge g₀ hg₀]
      simpa [sidesAlong] using hx
    rw [Finset.mem_image, sidesAlong, Finset.mem_filter, hex]
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := hsolve y hy.2
      exact ⟨(g, 0), by rw [hsides g₀ hg₀]; exact Finset.mem_image_of_mem _ hg, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [show edge (fanVertex U W ε ε') (f r) = edge V r by
        simp only [edge, hfst r hr], ← hedge g₀ hg₀]
      simpa [sidesAlong] using hr
  · obtain ⟨a, b, -⟩ := hV _ (hV₁ x hx).1 x.2
    simp only [Prod.mk.eta] at a b
    rw [a, b]
    simp

/-- **Every edge is that of a foam.** -/
theorem fan_edgeShape (s : Fin (fanSize U W ε ε') × Fin 3) :
    EdgeShape (fanVertex U W ε ε') (fanLabel U W ε ε') s := by
  obtain ⟨t, k⟩ := s
  rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩
  · exact h.edgeShape_of_local u.2 (by simp [tail, fanVertex_index])
      (by simp [head, fanVertex_index])
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · obtain ⟨⟨e, l⟩, σ, hσ⟩ := c
    rcases IsLayer.side_cases hσ with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact h.edgeShape_bottom e l
    · exact h.edgeShape_top e l
    · exact h.edgeShape_upright (self_mem_segmentsThrough e.1).1 e.2 hz
        (by simp only [edge, (cell_ends _ _).1, (cell_ends _ _).2]; rfl)
    · exact h.edgeShape_upright (self_mem_segmentsThrough e.1).2 e.2 hz
        (by simp only [edge, (cell_ends _ _).1, (cell_ends _ _).2]; exact Sym2.eq_swap)
  · exact h.edgeShape_spoke c
  · obtain ⟨τ, hτ, eτ⟩ := (h.isLayer c.1).exists_pred c.2.2
    refine edgeShape_of_mem (h.edgeShape_spoke ⟨c.1, τ, hτ⟩) ?_
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, edge, (cell_ends _ _).1,
      (cell_ends _ _).2]
    exact Sym2.eq_swap.trans (congrArg (fun v => s(v, cellVertex U W ε ε' c 2)) eτ.symm)

end WallFrame

end FloerLinks.TangleMaps

end
