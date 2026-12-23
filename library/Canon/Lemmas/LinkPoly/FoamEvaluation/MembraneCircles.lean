/-
The circles of two pigments in a coloured membrane foam.
-/
import Canon.LinkPoly.FoamEvaluation.Membrane
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition

/-!
# Circles in membrane foams

The circles of two pigments run along the edges at which one facet has the first and not the
second and another the second and not the first.  In a membrane foam whose walls have the colours
of the two webs these edges stand over the points of the webs at which two segments part the
pigments, or are sides of the quadrilateral.

* `GlFoam.Parted`: some of the sets part two pigments.
* `GlFoam.Colouring.exists_circleSide_iff`: circle sides along an edge.
* `GlFoam.Colouring.membrane_circleSide_cases`: the circle edges of a membrane foam.
-/

namespace GlFoam

open Triangulation

/-- Among the sets one has the first pigment and not the second, and one the second and not the
first. -/
def Parted {N : ℕ} (S : Set (Finset (Fin N))) (i j : Fin N) : Prop :=
  (∃ s ∈ S, i ∈ s ∧ j ∉ s) ∧ ∃ s ∈ S, j ∈ s ∧ i ∉ s

/-- The pigments on the segments at a point of a web. -/
def PlaneWeb.coloursAt {N : ℕ} (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N)) (p : ℝ × ℝ) :
    Set (Finset (Fin N)) :=
  {s | ∃ e, (Γ.tail e = p ∨ Γ.head e = p) ∧ γ e = s}

/-- The pigments that meet at a side of the quadrilateral of a membrane: those of the segments
on it and that of the membrane. -/
def sideColours {N : ℕ} {Γ Γ' : PlaneWeb} (γ : Fin Γ.numEdges → Finset (Fin N))
    (γ' : Fin Γ'.numEdges → Finset (Fin N)) (a : Fin N) (p q : ℝ × ℝ) : Set (Finset (Fin N)) :=
  {s | (∃ e, s(Γ.tail e, Γ.head e) = s(p, q) ∧ γ e = s) ∨
    (∃ e, s(Γ'.tail e, Γ'.head e) = s(p, q) ∧ γ' e = s) ∨ s = {a}}

namespace Colouring

variable {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (c : Colouring N F) {i j : Fin N}

/-- A circle runs along an edge if and only if the facets there part the two pigments. -/
theorem exists_circleSide_iff (s : F.Side) :
    (∃ t, c.IsCircleSide i j t ∧ edge F.vertex t = edge F.vertex s) ↔
      Parted {S | ∃ x ∈ sidesAlong F.vertex s, c.pigments x.1 = S} i j := by
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨a, b, ha, hb, hai, hbj, -⟩ := c.mem_parts_of_circleSide ht
    simp only [only, Finset.mem_filter, Finset.mem_univ, true_and] at hai hbj
    exact ⟨⟨_, ⟨a, Foam.mem_sidesAlong.2 (ha.trans he), rfl⟩, hai⟩,
      ⟨_, ⟨b, Foam.mem_sidesAlong.2 (hb.trans he), rfl⟩, hbj⟩⟩
  · rintro ⟨⟨_, ⟨u, hu, rfl⟩, hui, huj⟩, ⟨_, ⟨v, hv, rfl⟩, hvj, hvi⟩⟩
    rw [Foam.mem_sidesAlong] at hu hv
    have hne : c.pigments u.1 ≠ c.pigments v.1 := fun e => hvi (e ▸ hui)
    have hb : IsBinding F.vertex u := by
      have h3 := F.sides_le u
      have h2 : ¬ Triangulation.IsRegular F.vertex u := fun hr =>
        hne (c.pigments_eq_of_regular hr (hv.trans hu.symm)).symm
      have h1 : 1 < (sidesAlong F.vertex u).card :=
        Finset.one_lt_card.2 ⟨u, Foam.mem_sidesAlong_self u, v,
          Foam.mem_sidesAlong.2 (hv.trans hu.symm), fun e => hne (e ▸ rfl)⟩
      unfold Triangulation.IsRegular at h2
      unfold IsBinding
      omega
    obtain ⟨t, ⟨ht, hte⟩, -⟩ := Foam.existsUnique_thick hb
    refine ⟨t, ⟨ht, ?_⟩, hte.trans hu⟩
    have hm : ∀ x, edge F.vertex x = edge F.vertex u →
        x = t ∨ x = F.prev t ∨ x = F.prev (F.prev t) := fun x hx => by
      have := Foam.mem_sidesAlong.2 (hx.trans hte.symm)
      rw [(Foam.sidesAlong_of_binding ht.1).2.2.2] at this
      simpa using this
    have hi := c.mem_pigments_thick ht i
    have hj := c.mem_pigments_thick ht j
    rcases hm u rfl with rfl | rfl | rfl <;> rcases hm v (hv.trans hu.symm) with rfl | rfl | rfl <;>
      tauto

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} {h : IsSquareStep Γ Γ' P}
  (y : Colouring N (membraneFoam h)) {γ : Fin Γ.numEdges → Finset (Fin N)}
  {γ' : Fin Γ'.numEdges → Finset (Fin N)} {a : Fin N}
  (hl : ∀ e l, y.pigments (membraneFan Γ Γ' (Sum.inl e) l) = γ e)
  (hu : ∀ e l, y.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inl e)) l) = γ' e)
  (hm : ∀ l, y.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) l) = {a})

include hl in
/-- The colours along a vertical edge over a point of the lower web. -/
theorem colours_lowerVertical {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p) :
    {S | ∃ x ∈ sidesAlong (membraneFoam h).vertex (lowerVertical Γ Γ' p e),
      y.pigments x.1 = S} = Γ.coloursAt γ p := by
  have hmem : ∀ x : (membraneFoam h).Side,
      x ∈ sidesAlong (membraneFoam h).vertex (lowerVertical Γ Γ' p e) ↔
        ∃ b ∈ Γ.segmentsThrough p, lowerVertical Γ Γ' p b = x := fun x =>
    (Finset.ext_iff.1 (sidesAlong_lowerVertical h he) x).trans Finset.mem_image
  ext S
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (hmem x).1 hx
    exact ⟨b, PlaneWeb.mem_segmentsThrough.1 hb, (hl b _).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, (hmem _).2 ⟨b, PlaneWeb.mem_segmentsThrough.2 hb, rfl⟩, hl b _⟩

include hu in
/-- The colours along a vertical edge under a point of the upper web. -/
theorem colours_upperVertical {p : ℝ × ℝ} {e : Fin Γ'.numEdges}
    (he : e ∈ Γ'.segmentsThrough p) :
    {S | ∃ x ∈ sidesAlong (membraneFoam h).vertex (upperVertical Γ Γ' p e),
      y.pigments x.1 = S} = Γ'.coloursAt γ' p := by
  have hmem : ∀ x : (membraneFoam h).Side,
      x ∈ sidesAlong (membraneFoam h).vertex (upperVertical Γ Γ' p e) ↔
        ∃ b ∈ Γ'.segmentsThrough p, upperVertical Γ Γ' p b = x := fun x =>
    (Finset.ext_iff.1 (sidesAlong_upperVertical h he) x).trans Finset.mem_image
  ext S
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (hmem x).1 hx
    exact ⟨b, PlaneWeb.mem_segmentsThrough.1 hb, (hu b _).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, (hmem _).2 ⟨b, PlaneWeb.mem_segmentsThrough.2 hb, rfl⟩, hu b _⟩

include hl hu hm in
/-- The colours along a side of the quadrilateral. -/
theorem colours_quadSide (k : Fin 4) :
    {S | ∃ x ∈ sidesAlong (membraneFoam h).vertex (rimSide Γ Γ' (Sum.inr (Sum.inr ())) k),
      y.pigments x.1 = S} = sideColours γ γ' a (P k) (P (k + 1)) := by
  ext S
  obtain ⟨z, hz⟩ := h.exists_segment k
  have hmem := mem_sidesAlong_middle h (i := Sum.inr (Sum.inr ())) (j := k) ⟨z, rfl, rfl⟩
    (by simpa [fanCorner] using hz.symm)
  have hdir : ∀ x, s(unionTail Γ Γ' x, unionHead Γ Γ' x) = s(P k, P (k + 1)) ↔
      unionTail Γ Γ' x = unionTail Γ Γ' z ∧ unionHead Γ Γ' x = unionHead Γ Γ' z := fun x => by
    rw [← hz, Sym2.eq_iff]
    exact or_iff_left (h.not_against x z)
  have hmem' : ∀ x : (membraneFoam h).Side,
      x ∈ sidesAlong (membraneFoam h).vertex (rimSide Γ Γ' (Sum.inr (Sum.inr ())) k) ↔ _ := hmem
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (hmem' x).1 hx with ⟨e, he₁, he₂, rfl⟩ | ⟨e, he₁, he₂, rfl⟩ | ⟨l, -, rfl⟩
    · exact Or.inl ⟨e, (hdir (Sum.inl e)).2 ⟨he₁, he₂⟩, (hl e 2).symm⟩
    · exact Or.inr (Or.inl ⟨e, (hdir (Sum.inr e)).2 ⟨he₁, he₂⟩, (hu e 2).symm⟩)
    · exact Or.inr (Or.inr (hm l))
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl)
    · obtain ⟨h₁, h₂⟩ := (hdir (Sum.inl e)).1 he
      exact ⟨_, (hmem' _).2 (Or.inl ⟨e, h₁, h₂, rfl⟩), hl e 2⟩
    · obtain ⟨h₁, h₂⟩ := (hdir (Sum.inr e)).1 he
      exact ⟨_, (hmem' _).2 (Or.inr (Or.inl ⟨e, h₁, h₂, rfl⟩)), hu e 2⟩
    · exact ⟨_, (hmem' _).2 (Or.inr (Or.inr ⟨k, hz.symm, rfl⟩)), hm k⟩

include hl hu hm in
/-- The circle edges of a coloured membrane foam. -/
theorem membrane_circleSide_cases {s : (membraneFoam h).Side} (hs : y.IsCircleSide i j s) :
    (∃ p, edge (membraneFoam h).vertex s = s((p, (0 : ℝ)), (p, 1 / 2)) ∧
      Parted (Γ.coloursAt γ p) i j) ∨
    (∃ p, edge (membraneFoam h).vertex s = s((p, (1 : ℝ)), (p, 1 / 2)) ∧
      Parted (Γ'.coloursAt γ' p) i j) ∨
    ∃ k, edge (membraneFoam h).vertex s = s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2)) ∧
      Parted (sideColours γ γ' a (P k) (P (k + 1))) i j := by
  have hP := (y.exists_circleSide_iff s).1 ⟨s, hs, rfl⟩
  have hb : IsBinding (membraneVertex Γ Γ' P) s := hs.1.1
  rcases membraneFan_edge_cases h s with ⟨s', hs', hne, -⟩ | ⟨f, l, rfl, hall⟩
  · unfold IsBinding at hb
    rw [hs', Finset.card_pair hne] at hb
    omega
  have vlow : ∀ p, ∀ e ∈ Γ.segmentsThrough p, rimSide Γ Γ' f l = lowerVertical Γ Γ' p e →
      edge (membraneFoam h).vertex (rimSide Γ Γ' f l) = s((p, (0 : ℝ)), (p, 1 / 2)) ∧
        Parted (Γ.coloursAt γ p) i j := by
    intro p e he hr
    rw [hr] at hP ⊢
    rw [y.colours_lowerVertical hl he] at hP
    refine ⟨?_, hP⟩
    show edge (membraneVertex Γ Γ' P) _ = _
    rw [lowerVertical, edge, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1]
    by_cases hp : Γ.tail e = p
    · simp [fanCorner, hp]
    · simp [fanCorner, hp, (PlaneWeb.mem_segmentsThrough.1 he).resolve_left hp]
  have vupp : ∀ p, ∀ e ∈ Γ'.segmentsThrough p, rimSide Γ Γ' f l = upperVertical Γ Γ' p e →
      edge (membraneFoam h).vertex (rimSide Γ Γ' f l) = s((p, (1 : ℝ)), (p, 1 / 2)) ∧
        Parted (Γ'.coloursAt γ' p) i j := by
    intro p e he hr
    rw [hr] at hP ⊢
    rw [y.colours_upperVertical hu he] at hP
    refine ⟨?_, hP⟩
    show edge (membraneVertex Γ Γ' P) _ = _
    rw [upperVertical, edge, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1]
    by_cases hp : Γ'.tail e = p
    · simp [fanCorner, hp]
    · simp [fanCorner, hp, (PlaneWeb.mem_segmentsThrough.1 he).resolve_left hp]
  have middle : ∀ x, s(fanCorner Γ Γ' P f l, fanCorner Γ Γ' P f (l + 1)) =
      s((unionTail Γ Γ' x, (1 / 2 : ℝ)), (unionHead Γ Γ' x, 1 / 2)) →
      ∃ k, edge (membraneFoam h).vertex (rimSide Γ Γ' f l) =
          s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2)) ∧
        Parted (sideColours γ γ' a (P k) (P (k + 1))) i j := by
    intro x hx
    have hmem := mem_sidesAlong_middle h ⟨x, rfl, rfl⟩ hx
    obtain ⟨k, hk, hkm⟩ : ∃ k, s(P k, P (k + 1)) = s(unionTail Γ Γ' x, unionHead Γ Γ' x) ∧
        rimSide Γ Γ' (Sum.inr (Sum.inr ())) k ∈
          sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' f l) := by
      by_contra hno
      push Not at hno
      obtain ⟨u, v, w, huv, huw, hvw, he⟩ := Finset.card_eq_three.1 hb
      have key : ∀ z ∈ sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' f l),
          (∃ e, Γ.tail e = unionTail Γ Γ' x ∧ Γ.head e = unionHead Γ Γ' x ∧
            z = rimSide Γ Γ' (Sum.inl e) 2) ∨
          ∃ e, Γ'.tail e = unionTail Γ Γ' x ∧ Γ'.head e = unionHead Γ Γ' x ∧
            z = rimSide Γ Γ' (Sum.inr (Sum.inl e)) 2 := fun z hz => by
        rcases (hmem z).1 hz with h₁ | h₁ | ⟨k, hk, rfl⟩
        exacts [Or.inl h₁, Or.inr h₁, absurd hz (hno k hk)]
      have mine : ∀ z : Fin (membraneSize Γ Γ') × Fin 3, z = u ∨ z = v ∨ z = w →
          z ∈ sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' f l) := fun z hz => by
        rw [he]; simpa using hz
      rcases key u (mine u (Or.inl rfl)) with ⟨e, a₁, a₂, rfl⟩ | ⟨e, a₁, a₂, rfl⟩ <;>
        rcases key v (mine v (Or.inr (Or.inl rfl))) with ⟨e', b₁, b₂, rfl⟩ | ⟨e', b₁, b₂, rfl⟩ <;>
        rcases key w (mine w (Or.inr (Or.inr rfl))) with ⟨d, c₁, c₂, rfl⟩ | ⟨d, c₁, c₂, rfl⟩ <;>
        first
          | exact huv (by rw [(Γ.eq_of_ends (by rw [a₁, a₂, b₁, b₂]) : e = e')])
          | exact huw (by rw [(Γ.eq_of_ends (by rw [a₁, a₂, c₁, c₂]) : e = d)])
          | exact hvw (by rw [(Γ.eq_of_ends (by rw [b₁, b₂, c₁, c₂]) : e' = d)])
          | exact huv (by rw [(Γ'.eq_of_ends (by rw [a₁, a₂, b₁, b₂]) : e = e')])
          | exact huw (by rw [(Γ'.eq_of_ends (by rw [a₁, a₂, c₁, c₂]) : e = d)])
          | exact hvw (by rw [(Γ'.eq_of_ends (by rw [b₁, b₂, c₁, c₂]) : e' = d)])
    refine ⟨k, ?_, ?_⟩
    · refine (Foam.mem_sidesAlong (F := membraneFoam h).1 hkm).symm.trans ?_
      show edge (membraneVertex Γ Γ' P) _ = _
      rw [edge, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1]
      rfl
    · rw [← y.colours_quadSide hl hu hm k]
      exact Eq.mpr (congrArg (fun T => Parted {S | ∃ x ∈ T, y.pigments x.1 = S} i j)
        (Foam.sidesAlong_congr (F := membraneFoam h)
          (Foam.mem_sidesAlong (F := membraneFoam h).1 hkm))) hP
  rcases f with e | e | u
  · obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    · unfold IsBinding at hb
      rw [sidesAlong_bottom h, Finset.card_singleton] at hb
      omega
    · exact Or.inl ⟨Γ.tail e, vlow _ e (PlaneWeb.mem_segmentsThrough.2 (Or.inl rfl))
        (by simp [lowerVertical])⟩
    · exact Or.inr (Or.inr (middle (Sum.inl e) (by simp [fanCorner, unionTail, unionHead])))
    · exact Or.inl ⟨Γ.head e, vlow _ e (PlaneWeb.mem_segmentsThrough.2 (Or.inr rfl))
        (by simp [lowerVertical, Γ.tail_ne_head e])⟩
  · obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    · unfold IsBinding at hb
      rw [sidesAlong_top h, Finset.card_singleton] at hb
      omega
    · exact Or.inr (Or.inl ⟨Γ'.head e, vupp _ e (PlaneWeb.mem_segmentsThrough.2 (Or.inr rfl))
        (by simp [upperVertical, Γ'.tail_ne_head e])⟩)
    · exact Or.inr (Or.inr (middle (Sum.inr e) (by simp [fanCorner, unionTail, unionHead])))
    · exact Or.inr (Or.inl ⟨Γ'.tail e, vupp _ e (PlaneWeb.mem_segmentsThrough.2 (Or.inl rfl))
        (by simp [upperVertical])⟩)
  · refine Or.inr (Or.inr ⟨l, ?_, ?_⟩)
    · show edge (membraneVertex Γ Γ' P) _ = _
      rw [edge, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1]
      rfl
    · rw [← y.colours_quadSide hl hu hm l]
      exact hP

include hl in
/-- A circle runs over every point at which the lower web parts the pigments. -/
theorem exists_circleSide_lowerVertical {p : ℝ × ℝ} (hp : Parted (Γ.coloursAt γ p) i j) :
    ∃ s, y.IsCircleSide i j s ∧
      edge (membraneFoam h).vertex s = s((p, (0 : ℝ)), (p, 1 / 2)) := by
  obtain ⟨_, ⟨e, he, -⟩, -⟩ := hp.1
  have hm := PlaneWeb.mem_segmentsThrough.2 he
  obtain ⟨t, ht, hte⟩ := (y.exists_circleSide_iff _).2
    ((y.colours_lowerVertical hl hm).symm ▸ hp)
  refine ⟨t, ht, hte.trans ?_⟩
  show edge (membraneVertex Γ Γ' P) _ = _
  rw [lowerVertical, edge, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1]
  by_cases hp' : Γ.tail e = p
  · simp [fanCorner, hp']
  · simp [fanCorner, hp', he.resolve_left hp']

include hu in
/-- A circle runs under every point at which the upper web parts the pigments. -/
theorem exists_circleSide_upperVertical {p : ℝ × ℝ} (hp : Parted (Γ'.coloursAt γ' p) i j) :
    ∃ s, y.IsCircleSide i j s ∧
      edge (membraneFoam h).vertex s = s((p, (1 : ℝ)), (p, 1 / 2)) := by
  obtain ⟨_, ⟨e, he, -⟩, -⟩ := hp.1
  have hm := PlaneWeb.mem_segmentsThrough.2 he
  obtain ⟨t, ht, hte⟩ := (y.exists_circleSide_iff _).2
    ((y.colours_upperVertical hu hm).symm ▸ hp)
  refine ⟨t, ht, hte.trans ?_⟩
  show edge (membraneVertex Γ Γ' P) _ = _
  rw [upperVertical, edge, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1]
  by_cases hp' : Γ'.tail e = p
  · simp [fanCorner, hp']
  · simp [fanCorner, hp', he.resolve_left hp']

include hl hu hm in
/-- A circle runs along every side of the quadrilateral at which the pigments part. -/
theorem exists_circleSide_quadSide {k : Fin 4}
    (hk : Parted (sideColours γ γ' a (P k) (P (k + 1))) i j) :
    ∃ s, y.IsCircleSide i j s ∧
      edge (membraneFoam h).vertex s = s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2)) := by
  obtain ⟨t, ht, hte⟩ := (y.exists_circleSide_iff _).2
    ((y.colours_quadSide hl hu hm k).symm ▸ hk)
  refine ⟨t, ht, hte.trans ?_⟩
  show edge (membraneVertex Γ Γ' P) _ = _
  rw [edge, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1]
  rfl

end Colouring

end GlFoam
