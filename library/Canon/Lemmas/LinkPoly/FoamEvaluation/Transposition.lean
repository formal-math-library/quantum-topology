import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleCount
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleLocal
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.Selection
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegularAlongDiagonal

/-!
# Symmetry of the evaluation of closed foams

Exchanging two neighbouring pigments in a colouring exchanges the two variables in its value, so
the evaluation is fixed by all permutations of the variables.

* `GlFoam.Colouring.eulerChar_bichrome`: the Euler characteristics of the three surfaces of two
  pigments and of their common part.
* `GlFoam.Colouring.circles_eq_cycles_emod_two`: the common part has the parity of the circles.
* `GlFoam.Colouring.eulerChar_kempePart_emod_two`: the same inside a union of components of a
  bichrome surface.
* `GlFoam.Colouring.denominator_permute_swap`: the effect of a transposition on the denominator.
* `GlFoam.DecoratedFoam.permuteVars_evaluation`: the evaluation is fixed by every permutation of
  the variables.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

variable {α : Type} [DecidableEq α]

namespace Colouring

variable {N : ℕ} {F : Foam α} (c : Colouring N F)

/-- The triangles with both pigments. -/
def common (i j : Fin N) : Finset (Fin F.numTriangles) :=
  Finset.univ.filter fun t => i ∈ c.pigments t ∧ j ∈ c.pigments t

/-- The triangles with `i` and without `j`. -/
def only (i j : Fin N) : Finset (Fin F.numTriangles) :=
  Finset.univ.filter fun t => i ∈ c.pigments t ∧ j ∉ c.pigments t

/-- The selection of a monochrome surface. -/
theorem selection_indicator (i : Fin N) :
    Foam.IsUnitCycle.selection F (c.indicator i) = c.monochrome i := by
  ext t
  simp [Foam.IsUnitCycle.selection, monochrome, indicator]

/-- The Euler characteristic of a monochrome surface is even. -/
theorem even_eulerChar_monochrome (hF : F.IsClosed) (i : Fin N) :
    Even (eulerChar F.vertex (c.monochrome i)) := by
  rw [← c.selection_indicator]
  exact Foam.IsUnitCycle.even_eulerChar hF (c.isUnitCycle_indicator i)

/-- A thin side of a binding off the circles of two pigments has the pigments of the thick one:
`p₁`, `q₁` say which of them it carries, `p₂`, `q₂` which the other thin side. -/
theorem thin_pattern {p₁ p₂ q₁ q₂ : Prop} (hp : p₁ → ¬p₂) (hq : q₁ → ¬q₂) (hor : p₁ ∨ q₁)
    (hno : ¬((p₁ ∧ q₂) ∨ (q₁ ∧ p₂))) : (p₁ ↔ p₁ ∨ p₂) ∧ (q₁ ↔ q₁ ∨ q₂) := by
  by_cases h1 : p₁ <;> by_cases h2 : q₁ <;> simp_all

/-- Along an edge that has sides in two of the three parts `i` only, `j` only and both, the edge
lies on a circle of the two pigments. -/
theorem exists_circleSide_of_edge (hF : F.IsClosed) {i j : Fin N} {r r' : F.Side}
    (he : edge F.vertex r' = edge F.vertex r)
    (hr : i ∈ c.pigments r.1 ∨ j ∈ c.pigments r.1)
    (hr' : i ∈ c.pigments r'.1 ∨ j ∈ c.pigments r'.1)
    (hne : ¬((i ∈ c.pigments r.1 ↔ i ∈ c.pigments r'.1) ∧
      (j ∈ c.pigments r.1 ↔ j ∈ c.pigments r'.1))) :
    ∃ s, c.IsCircleSide i j s ∧ edge F.vertex s = edge F.vertex r := by
  rcases hF.regular_or_binding r with h | h
  · rw [c.pigments_eq_of_regular h he] at hne
    exact absurd ⟨Iff.rfl, Iff.rfl⟩ hne
  · obtain ⟨d, ⟨hd, hde⟩, -⟩ := Foam.existsUnique_thick h
    refine ⟨d, ⟨hd, ?_⟩, hde⟩
    have hmem : ∀ x : F.Side, edge F.vertex x = edge F.vertex r →
        x = d ∨ x = F.prev d ∨ x = F.prev (F.prev d) := fun x hx => by
      have := Foam.mem_sidesAlong.2 (hx.trans hde.symm)
      rw [(Foam.sidesAlong_of_binding hd.1).2.2.2] at this
      simpa using this
    have hi := c.mem_pigments_thick hd i
    have hj := c.mem_pigments_thick hd j
    have hdi : i ∈ c.pigments (F.prev d).1 → i ∉ c.pigments (F.prev (F.prev d)).1 :=
      fun h => Finset.disjoint_left.1 (c.disjoint_pigments_thin hd) h
    have hdj : j ∈ c.pigments (F.prev d).1 → j ∉ c.pigments (F.prev (F.prev d)).1 :=
      fun h => Finset.disjoint_left.1 (c.disjoint_pigments_thin hd) h
    by_contra hno
    have same : ∀ x : F.Side, edge F.vertex x = edge F.vertex r →
        i ∈ c.pigments x.1 ∨ j ∈ c.pigments x.1 →
        (i ∈ c.pigments x.1 ↔ i ∈ c.pigments d.1) ∧ (j ∈ c.pigments x.1 ↔ j ∈ c.pigments d.1) := by
      intro x hx hor
      rcases hmem x hx with rfl | rfl | rfl
      · exact ⟨Iff.rfl, Iff.rfl⟩
      · rw [hi, hj]
        exact thin_pattern hdi hdj hor hno
      · rw [hi, hj, or_comm (a := i ∈ c.pigments (F.prev d).1),
          or_comm (a := j ∈ c.pigments (F.prev d).1)]
        exact thin_pattern (fun h h' => hdi h' h) (fun h h' => hdj h' h) hor
          fun h => hno (h.symm.imp And.symm And.symm)
    obtain ⟨h1, h2⟩ := same r rfl hr
    obtain ⟨h3, h4⟩ := same r' he hr'
    exact hne ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- The cell classification at a vertex: a vertex in two of the three parts is on a circle. -/
theorem exists_circleSide_of_vertex (hF : F.IsClosed) {i j : Fin N} {w : Fin F.numTriangles → ℤ}
    (hw : F.IsUnitCycle w) (P : Fin F.numTriangles → Prop)
    (hP : ∀ t, w t ≠ 0 → (i ∈ c.pigments t ∨ j ∈ c.pigments t))
    (hsep : ∀ t t', w t ≠ 0 → w t' ≠ 0 → P t → ¬ P t' →
      ¬((i ∈ c.pigments t ↔ i ∈ c.pigments t') ∧ (j ∈ c.pigments t ↔ j ∈ c.pigments t')))
    {s s' : F.Side} (hs : w s.1 ≠ 0) (hs' : w s'.1 ≠ 0) (hP1 : P s.1) (hP2 : ¬ P s'.1)
    (hv : tail F.vertex s = tail F.vertex s') :
    ∃ d, c.IsCircleSide i j d ∧
      (tail F.vertex d = tail F.vertex s ∨ head F.vertex d = tail F.vertex s) := by
  classical
  let a : {t // w t ≠ 0} × Fin 3 := (⟨s.1, hs⟩, if 0 < w s.1 then s.2 else -s.2)
  let b : {t // w t ≠ 0} × Fin 3 := (⟨s'.1, hs'⟩, if 0 < w s'.1 then s'.2 else -s'.2)
  let q := Foam.IsUnitCycle.orientedVertex F w
  have ha : q a.1 a.2 = tail F.vertex s := by
    simp only [q, a, Foam.IsUnitCycle.orientedVertex, tail]
    split_ifs <;> simp
  have hb : q b.1 b.2 = tail F.vertex s := by
    rw [hv]
    simp only [q, b, Foam.IsUnitCycle.orientedVertex, tail]
    split_ifs <;> simp
  have hab : Relation.EqvGen (CornerAdj q) a b :=
    Foam.IsUnitCycle.link_connected hF hw a b (ha.trans hb.symm)
  by_contra hno
  have key : ∀ x y : {t // w t ≠ 0} × Fin 3, CornerAdj q x y → q x.1 x.2 = tail F.vertex s →
      (P x.1.1 ↔ P y.1.1) := by
    intro x y hxy hx
    by_contra hne
    -- sides of the two triangles along the common edge
    have side : ∀ (z : {t // w t ≠ 0} × Fin 3) (u : α),
        q z.1 (z.2 + 1) = u ∨ q z.1 (z.2 + 2) = u →
        ∃ r : F.Side, r.1 = z.1.1 ∧ edge F.vertex r = s(q z.1 z.2, u) := by
      rintro ⟨t, k⟩ u (rfl | rfl)
      · refine ⟨Foam.IsUnitCycle.underlyingSide F w (t, k), rfl, ?_⟩
        rw [Foam.edge_eq_dir w]
        exact congrArg (fun z : α × α => s(z.1, z.2))
          (Foam.IsUnitCycle.triSide_orientedVertex (t, k)).symm
      · refine ⟨Foam.IsUnitCycle.underlyingSide F w (t, k + 2), rfl, ?_⟩
        rw [Foam.edge_eq_dir w]
        refine (congrArg (fun z : α × α => s(z.1, z.2))
          (Foam.IsUnitCycle.triSide_orientedVertex (t, k + 2)).symm).trans ?_
        simp [triSide, q, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, Sym2.eq_swap]
    obtain ⟨u, h1, h2⟩ : ∃ u, (q x.1 (x.2 + 1) = u ∨ q x.1 (x.2 + 2) = u) ∧
        (q y.1 (y.2 + 1) = u ∨ q y.1 (y.2 + 2) = u) := by
      rcases hxy.2 with h | h | h | h
      exacts [⟨_, Or.inl rfl, Or.inl h.symm⟩, ⟨_, Or.inl rfl, Or.inr h.symm⟩,
        ⟨_, Or.inr rfl, Or.inl h.symm⟩, ⟨_, Or.inr rfl, Or.inr h.symm⟩]
    obtain ⟨r, hr1, hr⟩ := side x u h1
    obtain ⟨r', hr1', hr'⟩ := side y u h2
    rw [← hxy.1] at hr'
    have hrne : ¬((i ∈ c.pigments r.1 ↔ i ∈ c.pigments r'.1) ∧
        (j ∈ c.pigments r.1 ↔ j ∈ c.pigments r'.1)) := by
      rw [hr1, hr1']
      by_cases hPx : P x.1.1
      · exact hsep _ _ x.1.2 y.1.2 hPx fun h => hne ⟨fun _ => h, fun _ => hPx⟩
      · have hPy : P y.1.1 := by
          by_contra h
          exact hne ⟨fun e => absurd e hPx, fun e => absurd e h⟩
        exact fun h => hsep _ _ y.1.2 x.1.2 hPy hPx ⟨h.1.symm, h.2.symm⟩
    obtain ⟨d, hd, hde⟩ := c.exists_circleSide_of_edge hF (hr'.trans hr.symm)
      (by rw [hr1]; exact hP _ x.1.2) (by rw [hr1']; exact hP _ y.1.2) hrne
    refine hno ⟨d, hd, ?_⟩
    have hm : tail F.vertex s ∈ edge F.vertex d := by
      rw [hde, hr, ← hx]; exact Sym2.mem_mk_left _ _
    exact (Sym2.mem_iff.1 hm).imp Eq.symm Eq.symm
  have iff : ∀ {x y}, Relation.EqvGen (CornerAdj q) x y → q x.1 x.2 = tail F.vertex s →
      (P x.1.1 ↔ P y.1.1) := by
    intro x y h
    induction h with
    | rel x y h => exact key x y h
    | refl x => exact fun _ => Iff.rfl
    | symm x y h ih => exact fun hy => (ih ((start_eq_of_eqvGen_cornerAdj h).symm.trans hy)).symm
    | trans x y z h1 _ ih1 ih2 =>
      exact fun hx => (ih1 hx).trans (ih2 ((start_eq_of_eqvGen_cornerAdj h1).trans hx))
  exact hP2 ((iff hab ha).1 hP1)

/-- The facts on the circles of two pigments at a vertex: at most one enters, at most one leaves,
and one leaves where one enters. -/
structure CirclesLocal (i j : Fin N) : Prop where
  head_inj : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
    head F.vertex s = head F.vertex s' → s = s'
  tail_inj : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
    tail F.vertex s = tail F.vertex s' → s = s'
  step : ∀ s, c.IsCircleSide i j s → ∃ s', c.IsCircleSide i j s' ∧
    head F.vertex s' = tail F.vertex s
  positive : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
    head F.vertex s' = tail F.vertex s →
    (c.IsPositiveSide i j s ↔ c.IsPositiveSide i j s')

/-- In a closed foam every two pigments have these properties. -/
theorem circlesLocal (hF : F.IsClosed) (i j : Fin N) : c.CirclesLocal i j where
  head_inj _ _ hs hs' h := c.circleSide_eq_of_point_eq hF false hs hs' h
  tail_inj _ _ hs hs' h := c.circleSide_eq_of_point_eq hF true hs hs' h
  step _ hs := c.exists_circleSide_succ hF hs
  positive _ _ hs hs' he := c.isPositiveSide_succ_iff hF hs hs' he

/-- The circle sides lie in all three parts. -/
theorem mem_parts_of_circleSide {i j : Fin N} {s : F.Side} (hs : c.IsCircleSide i j s) :
    ∃ a b : F.Side, edge F.vertex a = edge F.vertex s ∧ edge F.vertex b = edge F.vertex s ∧
      a.1 ∈ c.only i j ∧ b.1 ∈ c.only j i ∧ s.1 ∈ c.common i j := by
  have e1 := Foam.edge_prev hs.1.1
  have e2 := (Foam.edge_prev (Foam.isBinding_prev hs.1.1)).trans e1
  have hdi : i ∈ c.pigments (F.prev s).1 → i ∉ c.pigments (F.prev (F.prev s)).1 :=
      fun h => Finset.disjoint_left.1 (c.disjoint_pigments_thin hs.1) h
  have hdj : j ∈ c.pigments (F.prev s).1 → j ∉ c.pigments (F.prev (F.prev s)).1 :=
      fun h => Finset.disjoint_left.1 (c.disjoint_pigments_thin hs.1) h
  have hi := c.mem_pigments_thick hs.1 i
  have hj := c.mem_pigments_thick hs.1 j
  simp only [only, common, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hs.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, _, e1, e2, ⟨h1, fun h => hdj h h2⟩, ⟨h2, hdi h1⟩, hi.2 (Or.inl h1),
      hj.2 (Or.inr h2)⟩
  · exact ⟨_, _, e2, e1, ⟨h2, hdj h1⟩, ⟨h1, fun h => hdi h h2⟩, hi.2 (Or.inr h2),
      hj.2 (Or.inl h1)⟩

/-- The Euler characteristics of the surfaces of two pigments: the bichrome surface counts as the
two monochrome ones less twice their common part. -/
theorem eulerChar_bichrome (hF : F.IsClosed) {i j : Fin N} (hL : c.CirclesLocal i j) :
    eulerChar F.vertex (c.bichrome i j) =
      eulerChar F.vertex (c.monochrome i) + eulerChar F.vertex (c.monochrome j) -
        2 * eulerChar F.vertex (c.common i j) := by
  classical
  let A := c.only i j
  let B := c.only j i
  let C := c.common i j
  let O : Finset F.Side := Finset.univ.filter fun s => c.IsCircleSide i j s
  -- counting the images of the sides of a union of parts
  have count : ∀ {β : Type} [DecidableEq β] (f : F.Side → β),
      (∀ x, ((x ∈ (A ×ˢ Finset.univ).image f ∧ x ∈ (C ×ˢ Finset.univ).image f) ∨
        (x ∈ (B ×ˢ Finset.univ).image f ∧ x ∈ (C ×ˢ Finset.univ).image f) ∨
        (x ∈ (A ×ˢ Finset.univ).image f ∧ x ∈ (B ×ˢ Finset.univ).image f)) →
          x ∈ O.image f) →
      (∀ x ∈ O.image f, x ∈ (A ×ˢ Finset.univ).image f ∧ x ∈ (B ×ˢ Finset.univ).image f ∧
        x ∈ (C ×ˢ Finset.univ).image f) →
      ((((c.bichrome i j) ×ˢ Finset.univ).image f).card : ℤ) =
        (((c.monochrome i) ×ˢ Finset.univ).image f).card +
          (((c.monochrome j) ×ˢ Finset.univ).image f).card -
          2 * ((C ×ˢ Finset.univ).image f).card + (O.image f).card := by
    intro β _ f h1 h2
    have u1 : c.bichrome i j = A ∪ B := by
      ext t; simp [A, B, bichrome, only]; tauto
    have u2 : c.monochrome i = A ∪ C := by
      ext t; simp [A, C, monochrome, only, common]; tauto
    have u3 : c.monochrome j = B ∪ C := by
      ext t; simp [B, C, monochrome, only, common]; tauto
    rw [u1, u2, u3]
    simp only [Finset.union_product, Finset.image_union]
    set a := (A ×ˢ Finset.univ).image f with ha
    set b := (B ×ˢ Finset.univ).image f with hb
    set d := (C ×ˢ Finset.univ).image f with hd
    set o := O.image f with ho
    have i1 : a ∩ b = o := by
      ext x
      rw [Finset.mem_inter]
      exact ⟨fun h => h1 x (Or.inr (Or.inr h)), fun h => ⟨(h2 x h).1, (h2 x h).2.1⟩⟩
    have i2 : a ∩ d = o := by
      ext x
      rw [Finset.mem_inter]
      exact ⟨fun h => h1 x (Or.inl h), fun h => ⟨(h2 x h).1, (h2 x h).2.2⟩⟩
    have i3 : b ∩ d = o := by
      ext x
      rw [Finset.mem_inter]
      exact ⟨fun h => h1 x (Or.inr (Or.inl h)), fun h => (h2 x h).2⟩
    have c1 := Finset.card_union_add_card_inter a b
    have c2 := Finset.card_union_add_card_inter a d
    have c3 := Finset.card_union_add_card_inter b d
    rw [i1] at c1
    rw [i2] at c2
    rw [i3] at c3
    omega
  have parts : ∀ t, (t ∈ A → i ∈ c.pigments t ∧ j ∉ c.pigments t) ∧
      (t ∈ B → j ∈ c.pigments t ∧ i ∉ c.pigments t) ∧
      (t ∈ C → i ∈ c.pigments t ∧ j ∈ c.pigments t) := by
    intro t; simp [A, B, C, only, common]
  have hE : ∀ x, x ∈ O.image (fun s => edge F.vertex s) →
      x ∈ (A ×ˢ Finset.univ).image (fun s => edge F.vertex s) ∧
      x ∈ (B ×ˢ Finset.univ).image (fun s => edge F.vertex s) ∧
      x ∈ (C ×ˢ Finset.univ).image (fun s => edge F.vertex s) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a, b, ea, eb, h1, h2, h3⟩ := c.mem_parts_of_circleSide (Finset.mem_filter.1 hs).2
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨⟨a, h1, ea⟩, ⟨b, h2, eb⟩, s, h3, rfl⟩
  have cE := count (fun s => edge F.vertex s) (by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hx
    obtain ⟨r, r', he, rfl, hr, hr', hne⟩ : ∃ r r' : F.Side,
        edge F.vertex r' = edge F.vertex r ∧ edge F.vertex r = x ∧
        (i ∈ c.pigments r.1 ∨ j ∈ c.pigments r.1) ∧ (i ∈ c.pigments r'.1 ∨ j ∈ c.pigments r'.1) ∧
        ¬((i ∈ c.pigments r.1 ↔ i ∈ c.pigments r'.1) ∧
          (j ∈ c.pigments r.1 ↔ j ∈ c.pigments r'.1)) := by
      rcases hx with ⟨⟨r, h1, e1⟩, r', h2, e2⟩ | ⟨⟨r, h1, e1⟩, r', h2, e2⟩ |
        ⟨⟨r, h1, e1⟩, r', h2, e2⟩
      · have := (parts r.1).1 h1; have := (parts r'.1).2.2 h2
        exact ⟨r, r', e2.trans e1.symm, e1, by tauto, by tauto, by tauto⟩
      · have := (parts r.1).2.1 h1; have := (parts r'.1).2.2 h2
        exact ⟨r, r', e2.trans e1.symm, e1, by tauto, by tauto, by tauto⟩
      · have := (parts r.1).1 h1; have := (parts r'.1).2.1 h2
        exact ⟨r, r', e2.trans e1.symm, e1, by tauto, by tauto, by tauto⟩
    obtain ⟨s, hs, hse⟩ := c.exists_circleSide_of_edge hF he hr hr' hne
    exact Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, hse⟩) hE
  have tailOfMem : ∀ (S : Finset (Fin F.numTriangles)) (r : F.Side) (v : α), r.1 ∈ S →
      v ∈ edge F.vertex r → v ∈ (S ×ˢ Finset.univ).image (fun s => tail F.vertex s) := by
    intro S r v hr hv
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact ⟨r, hr, rfl⟩
    · exact ⟨(r.1, r.2 + 1), hr, rfl⟩
  have cV := count (fun s => tail F.vertex s) (by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hx
    have fin : (∃ d, c.IsCircleSide i j d ∧ (tail F.vertex d = x ∨ head F.vertex d = x)) →
        x ∈ O.image fun s => tail F.vertex s := by
      rintro ⟨d, hd, h | h⟩
      · exact Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, h⟩
      · choose nx hnx1 hnx2 using hL.step
        let f : {s // c.IsCircleSide i j s} → {s // c.IsCircleSide i j s} :=
          fun s => ⟨nx s.1 s.2, hnx1 s.1 s.2⟩
        have hinj : Function.Injective f := fun s s' e => by
          refine Subtype.ext (hL.tail_inj _ _ s.2 s'.2 ?_)
          rw [← hnx2 s.1 s.2, ← hnx2 s'.1 s'.2]
          exact congrArg (fun z : {s // c.IsCircleSide i j s} => head F.vertex z.1) e
        obtain ⟨e, he⟩ := Finite.injective_iff_surjective.1 hinj ⟨d, hd⟩
        refine Finset.mem_image.2 ⟨e.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, e.2⟩, ?_⟩
        rw [← hnx2 e.1 e.2, show nx e.1 e.2 = d from congrArg Subtype.val he, h]
    refine fin ?_
    rcases hx with ⟨⟨r, h1, e1⟩, r', h2, e2⟩ | ⟨⟨r, h1, e1⟩, r', h2, e2⟩ |
      ⟨⟨r, h1, e1⟩, r', h2, e2⟩
    · have p1 := (parts r.1).1 h1; have p2 := (parts r'.1).2.2 h2
      rw [← e1]
      refine c.exists_circleSide_of_vertex hF (c.isUnitCycle_indicator i)
        (fun t => j ∉ c.pigments t) (fun t ht => Or.inl (by simpa [indicator] using ht))
        (fun t t' _ _ h h' => by tauto) (s := r) (s' := r') ?_ ?_ p1.2 (by tauto)
        (e1.trans e2.symm)
      · simp [indicator, p1]
      · simp [indicator, p2]
    · have p1 := (parts r.1).2.1 h1; have p2 := (parts r'.1).2.2 h2
      rw [← e1]
      refine c.exists_circleSide_of_vertex hF (c.isUnitCycle_indicator j)
        (fun t => i ∉ c.pigments t) (fun t ht => Or.inr (by simpa [indicator] using ht))
        (fun t t' _ _ h h' => by tauto) (s := r) (s' := r') ?_ ?_ p1.2 (by tauto)
        (e1.trans e2.symm)
      · simp [indicator, p1]
      · simp [indicator, p2]
    · have p1 := (parts r.1).1 h1; have p2 := (parts r'.1).2.1 h2
      rw [← e1]
      refine c.exists_circleSide_of_vertex hF (c.isUnitCycle_sub i j)
        (fun t => i ∈ c.pigments t) (fun t ht => ?_)
        (fun t t' _ _ h h' => by tauto) (s := r) (s' := r') ?_ ?_ p1.1 p2.2 (e1.trans e2.symm)
      · by_contra h
        simp only [not_or] at h
        simp [indicator, h.1, h.2] at ht
      · simp [indicator, p1]
      · simp [indicator, p2]) (by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a, b, ea, eb, h1, h2, h3⟩ := c.mem_parts_of_circleSide (Finset.mem_filter.1 hs).2
    exact ⟨tailOfMem A a _ h1 (by rw [ea]; exact Sym2.mem_mk_left _ _),
      tailOfMem B b _ h2 (by rw [eb]; exact Sym2.mem_mk_left _ _),
      tailOfMem C s _ h3 (Sym2.mem_mk_left _ _)⟩)
  have hcard : (O.image fun s => tail F.vertex s).card = (O.image fun s => edge F.vertex s).card := by
    rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · intro s hs s' hs' e
      rw [Finset.mem_coe, Finset.mem_filter] at hs hs'
      obtain ⟨d, -, huniq⟩ := Foam.existsUnique_thick hs.2.1.1
      exact (huniq s ⟨hs.2.1, rfl⟩).trans (huniq s' ⟨hs'.2.1, e.symm⟩).symm
    · intro s hs s' hs' e
      rw [Finset.mem_coe, Finset.mem_filter] at hs hs'
      exact hL.tail_inj s s' hs.2 hs'.2 e
  have hT : ((c.bichrome i j).card : ℤ) =
      (c.monochrome i).card + (c.monochrome j).card - 2 * C.card := by
    have k1 : (c.bichrome i j).card + 2 * C.card =
        (c.monochrome i).card + (c.monochrome j).card := by
      simp only [bichrome, monochrome, C, common, Finset.card_filter, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h1 : i ∈ c.pigments t <;> by_cases h2 : j ∈ c.pigments t <;> simp [h1, h2]
    omega
  unfold eulerChar
  rw [cE, cV, hT, hcard]
  ring

/-- The common part of two monochrome surfaces has the parity of the number of circles of the two
pigments, positive in one order or the other. -/
theorem circles_eq_cycles_emod_two (hF : F.IsClosed) {i j : Fin N} (hL : c.CirclesLocal i j) :
    eulerChar F.vertex (c.common i j) % 2 =
      ((c.positiveCircleCount i j + c.positiveCircleCount j i : ℕ) : ℤ) % 2 := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm {s // c.IsCircleSide i j s},
      ∀ x, head F.vertex (σ x).1 = tail F.vertex x.1 :=
    exists_successor_perm (E := {s // c.IsCircleSide i j s})
      (s := fun x => head F.vertex x.1) (t := fun x => tail F.vertex x.1)
      (fun x y e => Subtype.ext (hL.tail_inj _ _ x.2 y.2 e))
      fun x => by
        obtain ⟨s', hs', e⟩ := hL.step _ x.2
        exact ⟨⟨s', hs'⟩, e⟩
  have hdir : ∀ s : F.Side, i ∈ c.pigments s.1 →
      F.dirTail (c.indicator i) s = tail F.vertex s ∧
        F.dirHead (c.indicator i) s = head F.vertex s := fun s hs => by
    simp [Foam.dirTail, Foam.dirHead, indicator, hs]
  have hiff : ∀ s, Foam.IsUnitCycle.IsPartBoundary F (c.common i j) s ↔ c.IsCircleSide i j s := by
    intro s
    constructor
    · rintro ⟨hs, honly⟩
      have hs' := hs
      simp only [common, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
      obtain ⟨r, hne, hr0, he, -, -, -⟩ :=
        Foam.IsUnitCycle.exists_partner hF (c.isUnitCycle_indicator i) (s := s)
          (by simp [indicator, hs'.1])
      have hri : i ∈ c.pigments r.1 := by simpa [indicator] using hr0
      have hrj : j ∉ c.pigments r.1 := fun hj =>
        hne (honly r he (by simp [common, hri, hj]))
      obtain ⟨d, hd, hde⟩ := c.exists_circleSide_of_edge hF he (Or.inl hs'.1) (Or.inl hri)
        (fun h => hrj (h.2.1 hs'.2))
      obtain rfl := honly d hde (c.mem_parts_of_circleSide hd).choose_spec.choose_spec.2.2.2.2
      exact hd
    · intro hs
      obtain ⟨a, b, ea, eb, h1, h2, h3⟩ := c.mem_parts_of_circleSide hs
      refine ⟨h3, fun r he hr => ?_⟩
      have hm := Foam.mem_sidesAlong.2 he
      rw [(Foam.sidesAlong_of_binding hs.1.1).2.2.2] at hm
      simp only [common, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hdi : i ∈ c.pigments (F.prev s).1 → i ∉ c.pigments (F.prev (F.prev s)).1 :=
      fun h => Finset.disjoint_left.1 (c.disjoint_pigments_thin hs.1) h
      have hdj : j ∈ c.pigments (F.prev s).1 → j ∉ c.pigments (F.prev (F.prev s)).1 :=
      fun h => Finset.disjoint_left.1 (c.disjoint_pigments_thin hs.1) h
      have hor := hs.2
      rcases hm with rfl | rfl | rfl
      · rfl
      all_goals exact absurd hr (by tauto)
  rw [Foam.IsUnitCycle.eulerChar_emod_two_part hF (c.isUnitCycle_indicator i) (c.common i j)
    (fun t ht => by simp [common] at ht; simp [indicator, ht.1])
    (fun s s' hs hs' e => ?_) (fun s s' hs hs' e => ?_)]
  · rw [c.positiveCircleCount_add_swap hL.head_inj hL.tail_inj hL.step hL.positive σ hσ]
    refine congrArg (fun n : ℕ => (n : ℤ) % 2) ?_
    have hQ := card_quot_meet_eq_card_cycles
      (s := fun x : {s // c.IsCircleSide i j s} => head F.vertex x.1)
      (t := fun x => tail F.vertex x.1)
      (fun x y e => Subtype.ext (hL.head_inj _ _ x.2 y.2 e))
      (fun x y e => Subtype.ext (hL.tail_inj _ _ x.2 y.2 e)) σ hσ
      (fun x y => ∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1)
      (fun x y ⟨v, hx, hy⟩ => ⟨v, (Sym2.mem_iff.1 hx).symm.imp Eq.symm Eq.symm,
        (Sym2.mem_iff.1 hy).symm.imp Eq.symm Eq.symm⟩)
      (fun x => ⟨tail F.vertex x.1, Sym2.mem_mk_left _ _, hσ x ▸ Sym2.mem_mk_right _ _⟩)
    rw [← hQ]
    exact Nat.card_congr (Quot.congr (Equiv.subtypeEquivRight hiff) fun _ _ => Iff.rfl)
  · have h1 := (Finset.mem_filter.1 hs.1).2.1
    have h2 := (Finset.mem_filter.1 hs'.1).2.1
    rw [(hdir s h1).1, (hdir s' h2).1] at e
    exact hL.tail_inj s s' ((hiff s).1 hs) ((hiff s').1 hs') e
  · have h1 := (Finset.mem_filter.1 hs.1).2.1
    have h2 := (Finset.mem_filter.1 hs'.1).2.1
    rw [(hdir s h1).2, (hdir s' h2).2] at e
    exact hL.head_inj s s' ((hiff s).1 hs) ((hiff s').1 hs') e

/-- In a union of components of the bichrome surface of two pigments, the part with the first
pigment has the parity of the number of circles inside, given by a successor permutation. -/
theorem eulerChar_kempePart_emod_two (hF : F.IsClosed) {a b : Fin N}
    {A : Finset (Fin F.numTriangles)} (hA : c.IsKempeClosed a b A)
    (σ : Equiv.Perm {s // c.IsCircleSide a b s ∧ (F.prev s).1 ∈ A})
    (hσ : ∀ x, head F.vertex (σ x).1 = tail F.vertex x.1) :
    eulerChar F.vertex (A.filter fun t => a ∈ c.pigments t) % 2 =
      (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) : ℤ) % 2 := by
  classical
  have hL := c.circlesLocal hF a b
  let w : Fin F.numTriangles → ℤ := fun t => if t ∈ A then c.pairWeight a b t else 0
  have hwA : ∀ t, w t ≠ 0 ↔ t ∈ A := fun t => by
    simp only [w]
    split_ifs with h
    · simp [pairWeight_ne_zero.2 (hA.1 h), h]
    · simp [h]
  -- bichrome sides along one edge lie in `A` together
  have mem_of_edge : ∀ x y : F.Side, edge F.vertex y = edge F.vertex x → x.1 ∈ A →
      y.1 ∈ c.bichrome a b → y.1 ∈ A := by
    intro x y he hx hy
    rcases Foam.ends_of_edge_eq he with ⟨h, -⟩ | ⟨h, -⟩
    · exact hA.2 _ hx _ hy y.2 x.2 h
    · exact hA.2 _ hx _ hy y.2 (x.2 + 1) h
  have near : ∀ x y : F.Side, edge F.vertex y = edge F.vertex x → x.1 ∈ A →
      w y.1 = c.pairWeight a b y.1 := fun x y he hx => by
    by_cases hy : y.1 ∈ A
    · simp [w, hy]
    · by_cases h0 : c.pairWeight a b y.1 = 0
      · simp [w, h0]
      · exact absurd (mem_of_edge x y he hx (pairWeight_ne_zero.1 h0)) hy
  have hw : F.IsUnitCycle w := by
    have hP : F.IsUnitCycle (c.pairWeight a b) := c.isUnitCycle_sub a b
    refine { regular := fun s s' h he => ?_, binding := fun s hs => ?_, bound := fun t => ?_ }
    · by_cases hs : s.1 ∈ A
      · rw [near s s' he hs, near s s rfl hs, hP.regular s s' h he]
      · by_cases hs' : s'.1 ∈ A
        · rw [near s' s' rfl hs', near s' s he.symm hs', hP.regular s s' h he]
        · simp [w, hs, hs']
    · have e1 := Foam.edge_prev hs.1
      have e2 := (Foam.edge_prev (Foam.isBinding_prev hs.1)).trans e1
      by_cases h : ∃ x : F.Side, edge F.vertex x = edge F.vertex s ∧ x.1 ∈ A
      · obtain ⟨x, he, hx⟩ := h
        rw [near x s he.symm hx, near x _ (e1.trans he.symm) hx, near x _ (e2.trans he.symm) hx,
          hP.binding s hs]
      · simp only [not_exists, not_and] at h
        simp [w, h s rfl, h _ e1, h _ e2]
    · simp only [w]
      split_ifs
      · exact hP.bound t
      · simp
  set P := A.filter fun t => a ∈ c.pigments t with hPdef
  have hPmem : ∀ t, t ∈ P ↔ t ∈ A ∧ a ∈ c.pigments t ∧ b ∉ c.pigments t := fun t => by
    simp only [hPdef, Finset.mem_filter]
    refine ⟨fun h => ⟨h.1, h.2, fun hb => ?_⟩, fun h => ⟨h.1, h.2.1⟩⟩
    exact (mem_bichrome c a b).1 (hA.1 h.1) ⟨fun _ => hb, fun _ => h.2⟩
  -- a boundary side of the part belongs to one circle side
  have hcirc : ∀ s, Foam.IsUnitCycle.IsPartBoundary F P s →
      ∃ d, c.IsCircleSide a b d ∧ (F.prev d).1 ∈ A ∧ edge F.vertex d = edge F.vertex s ∧
        tail F.vertex s = head F.vertex d ∧ head F.vertex s = tail F.vertex d := by
    rintro s ⟨hs, honly⟩
    obtain ⟨hsA, hsa, hsb⟩ := (hPmem _).1 hs
    obtain ⟨r, hne, hr0, he, -, -, -⟩ :=
      Foam.IsUnitCycle.exists_partner hF hw (s := s) ((hwA _).2 hsA)
    have hrA := (hwA _).1 hr0
    have hra : a ∉ c.pigments r.1 := fun h => hne (honly r he (Finset.mem_filter.2 ⟨hrA, h⟩))
    have hrb : b ∈ c.pigments r.1 := by
      have := (mem_bichrome c a b).1 (hA.1 hrA)
      tauto
    obtain ⟨d, hd, hde⟩ :=
      c.exists_circleSide_of_edge hF he (Or.inl hsa) (Or.inr hrb) fun h => hra (h.1.1 hsa)
    have e1 := (Foam.edge_prev hd.1.1).trans hde
    refine ⟨d, hd, mem_of_edge s _ e1 hsA ?_, hde, ?_⟩
    · rw [mem_bichrome]
      rcases hd.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => Finset.disjoint_left.1 (c.disjoint_pigments_thin hd.1) (h.1 h1) h2
      · exact fun h => Finset.disjoint_left.1 (c.disjoint_pigments_thin hd.1) (h.2 h1) h2
    · have hm := Foam.mem_sidesAlong.2 hde.symm
      rw [(Foam.sidesAlong_of_binding hd.1.1).2.2.2] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      obtain ⟨a1, a2, b1, b2⟩ := Foam.ends_of_thick hd.1
      rcases hm with rfl | rfl | rfl
      · exact absurd (c.mem_parts_of_circleSide hd).choose_spec.choose_spec.2.2.2.2
          (by simp [common, hsb])
      · exact ⟨a1, a2⟩
      · exact ⟨b1, b2⟩
  rw [Foam.IsUnitCycle.eulerChar_emod_two_part hF hw P (fun t ht => (hwA _).2 ((hPmem t).1 ht).1)
    (fun s s' hs hs' e => ?_) (fun s s' hs hs' e => ?_)]
  · choose d hd1 hd2 hd3 hd4 hd5 using hcirc
    have hinj : ∀ s s' hs hs', d s hs = d s' hs' → s = s' := fun s s' hs hs' h =>
      (hs.2 s' (by rw [← hd3 s hs, ← hd3 s' hs', h]) hs'.1).symm
    let e : {s // Foam.IsUnitCycle.IsPartBoundary F P s} ≃
        {s // c.IsCircleSide a b s ∧ (F.prev s).1 ∈ A} :=
      Equiv.ofBijective (fun s => ⟨d s.1 s.2, hd1 _ _, hd2 _ _⟩)
        ⟨fun s s' h => Subtype.ext (hinj _ _ _ _ (congrArg Subtype.val h :)), fun x => by
          obtain ⟨u, v, eu, ev, hu, hv, -⟩ := c.mem_parts_of_circleSide x.2.1
          simp only [only, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          have hub : u.1 ∈ c.bichrome a b := (mem_bichrome c a b).2 fun h => hu.2 (h.1 hu.1)
          have huA : u.1 ∈ A := mem_of_edge (F.prev x.1) u
            (eu.trans (Foam.edge_prev x.2.1.1.1).symm) x.2.2 hub
          have hb : Foam.IsUnitCycle.IsPartBoundary F P u := by
            refine ⟨Finset.mem_filter.2 ⟨huA, hu.1⟩, fun r he hr => ?_⟩
            obtain ⟨hrA, hra, -⟩ := (hPmem _).1 hr
            obtain ⟨r', hne, hr0, he', -, -, huniq⟩ :=
              Foam.IsUnitCycle.exists_partner hF hw (s := u) ((hwA _).2 huA)
            rcases huniq r he ((hwA _).2 hrA) with h | h
            · exact h
            · have hvA : v.1 ∈ A := mem_of_edge u v (ev.trans eu.symm) huA
                ((mem_bichrome c a b).2 fun h => hv.2 (h.2 hv.1))
              rcases huniq v (ev.trans eu.symm) ((hwA _).2 hvA) with h' | h'
              · exact absurd (h' ▸ hu.1) hv.2
              · rw [h, ← h'] at hra
                exact absurd hra hv.2
          refine ⟨⟨u, hb⟩, Subtype.ext ?_⟩
          obtain ⟨q, -, hq⟩ := Foam.existsUnique_thick x.2.1.1.1
          exact (hq _ ⟨(hd1 u hb).1, (hd3 u hb).trans eu⟩).trans (hq _ ⟨x.2.1.1, rfl⟩).symm⟩
    refine congrArg (fun n : ℕ => (n : ℤ) % 2) ?_
    rw [← c.card_quot_meet_circleSides (fun s => (F.prev s).1 ∈ A) hL.head_inj hL.tail_inj σ hσ]
    exact Nat.card_congr (Quot.congr e fun x y => by
      show (∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1) ↔
        ∃ v, v ∈ edge F.vertex (d x.1 x.2) ∧ v ∈ edge F.vertex (d y.1 y.2)
      rw [hd3, hd3])
  · obtain ⟨d, h1, -, h3, h4, -⟩ := hcirc s hs
    obtain ⟨d', h1', -, h3', h4', -⟩ := hcirc s' hs'
    have hpos : ∀ x, Foam.IsUnitCycle.IsPartBoundary F P x → 0 < w x.1 := fun x hx => by
      obtain ⟨k1, k2, k3⟩ := (hPmem _).1 hx.1
      simp [w, k1, pairWeight, indicator, k2, k3]
    simp only [Foam.dirTail, hpos s hs, hpos s' hs', if_true] at e
    have := hL.head_inj d d' h1 h1' (by rw [← h4, ← h4', e])
    exact (hs.2 s' (by rw [← h3, ← h3', this]) hs'.1).symm
  · obtain ⟨d, h1, -, h3, -, h5⟩ := hcirc s hs
    obtain ⟨d', h1', -, h3', -, h5'⟩ := hcirc s' hs'
    have hpos : ∀ x, Foam.IsUnitCycle.IsPartBoundary F P x → 0 < w x.1 := fun x hx => by
      obtain ⟨k1, k2, k3⟩ := (hPmem _).1 hx.1
      simp [w, k1, pairWeight, indicator, k2, k3]
    simp only [Foam.dirHead, hpos s hs, hpos s' hs', if_true] at e
    have := hL.tail_inj d d' h1 h1' (by rw [← h5, ← h5', e])
    exact (hs.2 s' (by rw [← h3, ← h3', this]) hs'.1).symm

/-- A colouring with its pigments renamed. -/
def permute (π : Equiv.Perm (Fin N)) : Colouring N F :=
  ⟨fun f => (c.1 f).map π.toEmbedding, fun f => by rw [Finset.card_map, c.2.1],
    fun s hs => by rw [← Finset.map_union, c.2.2 s hs]⟩

/-- Membership in the pigments of a renamed colouring. -/
theorem mem_pigments_permute (π : Equiv.Perm (Fin N)) (t : Fin F.numTriangles) (i : Fin N) :
    i ∈ (c.permute π).pigments t ↔ π.symm i ∈ c.pigments t := by
  simp [pigments, permute, Finset.mem_map_equiv]

/-- Renaming pigments as a permutation of the colourings. -/
def permuteEquiv (π : Equiv.Perm (Fin N)) : Colouring N F ≃ Colouring N F where
  toFun c := c.permute π
  invFun c := c.permute π.symm
  left_inv c := Subtype.ext (funext fun f => by ext x; simp [permute, Finset.mem_map_equiv])
  right_inv c := Subtype.ext (funext fun f => by ext x; simp [permute, Finset.mem_map_equiv])

/-- The monochrome surfaces of a renamed colouring. -/
theorem monochrome_permute (π : Equiv.Perm (Fin N)) (i : Fin N) :
    (c.permute π).monochrome i = c.monochrome (π.symm i) := by
  ext t; simp [monochrome, mem_pigments_permute]

/-- The bichrome surfaces of a renamed colouring. -/
theorem bichrome_permute (π : Equiv.Perm (Fin N)) (i j : Fin N) :
    (c.permute π).bichrome i j = c.bichrome (π.symm i) (π.symm j) := by
  ext t; simp [bichrome, mem_pigments_permute]

/-- The positive circles of a renamed colouring. -/
theorem positiveCircleCount_permute (π : Equiv.Perm (Fin N)) (i j : Fin N) :
    (c.permute π).positiveCircleCount i j = c.positiveCircleCount (π.symm i) (π.symm j) := by
  have h1 : (c.permute π).IsCircleSide i j = c.IsCircleSide (π.symm i) (π.symm j) := by
    funext s; simp [IsCircleSide, mem_pigments_permute]
  have h2 : (c.permute π).IsPositiveSide i j = c.IsPositiveSide (π.symm i) (π.symm j) := by
    funext s; simp [IsPositiveSide, mem_pigments_permute]
  unfold positiveCircleCount circleGraph
  rw [h1, h2]

end Colouring

namespace DecoratedFoam

variable (F : DecoratedFoam α)

/-- Renaming the pigments renames the variables of the numerator. -/
theorem numerator_permute {N : ℕ} (c : Colouring N F.toFoam) (π : Equiv.Perm (Fin N)) :
    F.numerator (c.permute π) = MvPolynomial.rename π (F.numerator c) := by
  unfold numerator
  rw [map_prod]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [MvPolynomial.rename_rename]
  set e := (c.1 f).orderEmbOfFin (c.2.1 f)
  set e' := ((c.permute π).1 f).orderEmbOfFin ((c.permute π).2.1 f)
  have hr : ∀ k, ∃ l, π (e l) = e' k := fun k => by
    have hk : e' k ∈ (c.permute π).1 f := Finset.orderEmbOfFin_mem _ _ k
    have : π.symm (e' k) ∈ c.1 f := by
      simpa [Colouring.permute, Finset.mem_map_equiv] using hk
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (c.1 f) (c.2.1 f)] at this
    obtain ⟨l, hl⟩ := this
    exact ⟨l, by rw [show e l = π.symm (e' k) from hl, Equiv.apply_symm_apply]⟩
  choose g hg using hr
  have hgi : Function.Injective g := fun a b e1 => e'.injective (by rw [← hg, ← hg, e1])
  let ρ : Equiv.Perm (Fin (F.thickness f)) :=
    Equiv.ofBijective g (Finite.injective_iff_bijective.1 hgi)
  have : (e' : Fin (F.thickness f) → Fin N) = (π ∘ e) ∘ ρ := funext fun k => (hg k).symm
  show MvPolynomial.rename e' (F.decoration f).1 = MvPolynomial.rename (π ∘ e) (F.decoration f).1
  conv_lhs => rw [this, ← MvPolynomial.rename_rename, (F.decoration f).2 ρ]

/-- An exchange of neighbours reverses one ordered pair only. -/
theorem lt_swap_iff {n : ℕ} (k : Fin n) {i j : Fin (n + 1)} (hij : i < j) :
    (Equiv.swap k.castSucc k.succ i < Equiv.swap k.castSucc k.succ j) ↔
      ¬ (i = k.castSucc ∧ j = k.succ) := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hij ⊢
  split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ]) <;> omega

/-- Reindexing a product over increasing pairs along an exchange of neighbours. -/
theorem prod_pairs_swap {n : ℕ} {M : Type*} [CommMonoid M] (k : Fin n)
    (f : Fin (n + 1) → Fin (n + 1) → M) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2),
        f (Equiv.swap k.castSucc k.succ p.1) (Equiv.swap k.castSucc k.succ p.2)) *
        f k.castSucc k.succ =
      (∏ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2), f p.1 p.2) *
        f k.succ k.castSucc := by
  set a := k.castSucc with ha
  set b := k.succ with hb
  set π := Equiv.swap a b
  set S := Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2) with hS
  have hab : a < b := Fin.castSucc_lt_succ
  have hp : (a, b) ∈ S := by simp [hS, hab]
  rw [← Finset.mul_prod_erase S _ hp, ← Finset.mul_prod_erase S (fun p => f p.1 p.2) hp]
  simp only [π, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hmove : ∀ p ∈ S.erase (a, b), (π p.1, π p.2) ∈ S.erase (a, b) := by
    rintro ⟨i, j⟩ h
    simp only [Finset.mem_erase, hS, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Prod.mk.injEq] at h ⊢
    refine ⟨fun e => ?_, (lt_swap_iff k h.2).2 h.1⟩
    have e1 : i = b := by rw [← Equiv.swap_apply_self a b i, e.1]; exact Equiv.swap_apply_left a b
    have e2 : j = a := by rw [← Equiv.swap_apply_self a b j, e.2]; exact Equiv.swap_apply_right a b
    rw [e1, e2] at h
    exact absurd h.2 hab.le.not_gt
  have he : (∏ p ∈ S.erase (a, b), f (π p.1) (π p.2)) = ∏ p ∈ S.erase (a, b), f p.1 p.2 :=
    Finset.prod_nbij' (fun p => (π p.1, π p.2)) (fun p => (π p.1, π p.2)) hmove hmove
      (fun p _ => by simp [π]) (fun p _ => by simp [π]) (fun p _ => rfl)
  rw [he]
  ac_rfl

/-- Exchanging two neighbouring pigments in a colouring exchanges the two variables in the
denominator and multiplies it by the sign to half the Euler characteristic of their bichrome
surface. -/
theorem _root_.GlFoam.Colouring.denominator_permute_swap {n : ℕ} {G : Foam α}
    (c : Colouring (n + 1) G) (k : Fin n) :
    permuteVars (Equiv.swap k.castSucc k.succ) c.denominator *
        (-1) ^ (eulerChar G.vertex (c.bichrome k.castSucc k.succ) / 2) =
      (c.permute (Equiv.swap k.castSucc k.succ)).denominator := by
  set a := k.castSucc with ha
  set b := k.succ with hb
  set π := Equiv.swap a b with hπ
  set S := Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2)
  let e : Fin (n + 1) → Fin (n + 1) → ℤ := fun i j => eulerChar G.vertex (c.bichrome i j) / 2
  let D : Fin (n + 1) → Fin (n + 1) → FractionRing (MvPolynomial (Fin (n + 1)) ℤ) :=
    fun i j => algebraMap (MvPolynomial (Fin (n + 1)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 1)) ℤ)) (MvPolynomial.X i - MvPolynomial.X j)
  have hab : a < b := Fin.castSucc_lt_succ
  have hDne : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j hij => diagonal_ne_zero hij
  have hD : ∀ i j, permuteVars π (D i j) = D (π i) (π j) := fun i j => permuteVars_diagonal π i j
  show permuteVars π c.denominator * (-1) ^ e a b = (c.permute π).denominator
  have h1 : (c.permute π).denominator = ∏ p ∈ S, D p.1 p.2 ^ e (π p.1) (π p.2) := by
    unfold Colouring.denominator
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [c.bichrome_permute, hπ, Equiv.symm_swap]
  have h2 : permuteVars π c.denominator = ∏ p ∈ S, D (π p.1) (π p.2) ^ e p.1 p.2 := by
    unfold Colouring.denominator
    rw [map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_zpow₀]
    exact congrArg (fun z => z ^ e p.1 p.2) (hD p.1 p.2)
  have h3 := prod_pairs_swap k fun i j => D i j ^ e (π i) (π j)
  have hππ : ∀ i, π (π i) = i := Equiv.swap_apply_self a b
  have hπa : π a = b := Equiv.swap_apply_left a b
  have hπb : π b = a := Equiv.swap_apply_right a b
  simp only [← ha, ← hb, ← hπ, hππ, hπa, hπb] at h3
  rw [h1, h2]
  have hsymm : e b a = e a b := by simp only [e, c.bichrome_comm a b]
  have hneg : D b a = -1 * D a b := by simp only [D, neg_one_mul, ← map_neg, neg_sub]
  rw [hsymm, hneg, mul_zpow] at h3
  refine mul_right_cancel₀ (zpow_ne_zero (e a b) (hDne a b hab.ne)) ?_
  rw [mul_assoc, mul_comm ((-1 : FractionRing (MvPolynomial (Fin (n + 1)) ℤ)) ^ e a b)]
  have hsq : ((-1 : FractionRing (MvPolynomial (Fin (n + 1)) ℤ)) ^ e a b) *
      (-1) ^ e a b = 1 := by rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  linear_combination ((-1 : FractionRing (MvPolynomial (Fin (n + 1)) ℤ)) ^ e a b) * h3 +
    (∏ p ∈ S, D p.1 p.2 ^ e (π p.1) (π p.2)) * D a b ^ e a b * hsq

/-- **The transposition lemma.** Exchanging two neighbouring pigments exchanges the two variables
in the value of a colouring. -/
theorem colourValue_permute_swap {n : ℕ} (hF : F.toFoam.IsClosed)
    (c : Colouring (n + 1) F.toFoam) (k : Fin n) :
    permuteVars (Equiv.swap k.castSucc k.succ) (F.colourValue c) =
      F.colourValue (c.permute (Equiv.swap k.castSucc k.succ)) := by
  set a := k.castSucc with ha
  set b := k.succ with hb
  set π := Equiv.swap a b with hπ
  set S := Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2)
  let e : Fin (n + 1) → Fin (n + 1) → ℤ := fun i j => eulerChar F.vertex (c.bichrome i j) / 2
  let x : Fin (n + 1) → ℤ := fun i => eulerChar F.vertex (c.monochrome i) / 2
  let th : Fin (n + 1) → Fin (n + 1) → ℤ := fun i j => (c.positiveCircleCount i j : ℤ)
  let D : Fin (n + 1) → Fin (n + 1) → FractionRing (MvPolynomial (Fin (n + 1)) ℤ) :=
    fun i j => algebraMap (MvPolynomial (Fin (n + 1)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 1)) ℤ)) (MvPolynomial.X i - MvPolynomial.X j)
  have hab : a < b := Fin.castSucc_lt_succ
  have hDne : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j hij => diagonal_ne_zero hij
  have hD : ∀ i j, permuteVars π (D i j) = D (π i) (π j) := fun i j => permuteVars_diagonal π i j
  -- the denominator
  have hQ : permuteVars π c.denominator * (-1) ^ e a b = (c.permute π).denominator :=
    c.denominator_permute_swap k
  -- the numerator
  have hP : permuteVars π (algebraMap (MvPolynomial (Fin (n + 1)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 1)) ℤ)) (F.numerator c)) =
      algebraMap _ _ (F.numerator (c.permute π)) := by
    rw [permuteVars_algebraMap, F.numerator_permute]
  -- the sign
  have hs : (c.permute π).sign = c.sign + (x a - x b) + (th b a - th a b) := by
    have h1 : ∀ i, eulerChar F.vertex ((c.permute π).monochrome i) / 2 = x (π i) := fun i => by
      rw [c.monochrome_permute, hπ, Equiv.symm_swap]
    have h2 : ∀ i j, ((c.permute π).positiveCircleCount i j : ℤ) = th (π i) (π j) :=
      fun i j => by rw [c.positiveCircleCount_permute, hπ, Equiv.symm_swap]
    have k1 : ∑ i : Fin (n + 1), ((i : ℕ) + 1 : ℤ) * x (π i) =
        (∑ i : Fin (n + 1), ((i : ℕ) + 1 : ℤ) * x i) + (x a - x b) := by
      have : ∀ i : Fin (n + 1), ((i : ℕ) + 1 : ℤ) * x (π i) = ((i : ℕ) + 1 : ℤ) * x i +
          ((if i = a then ((i : ℕ) + 1 : ℤ) * (x b - x a) else 0) +
            (if i = b then ((i : ℕ) + 1 : ℤ) * (x a - x b) else 0)) := by
        intro i
        simp only [hπ, Equiv.swap_apply_def]
        split_ifs <;> subst_vars <;> first | ring1 | simp_all
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [ha, hb]
      ring
    have k2 := prod_pairs_swap (M := Multiplicative ℤ) k fun i j => Multiplicative.ofAdd (th i j)
    rw [← ofAdd_sum, ← ofAdd_sum, ← ofAdd_add, ← ofAdd_add] at k2
    have k2' := Multiplicative.ofAdd.injective k2
    simp only [← ha, ← hb, ← hπ] at k2'
    unfold Colouring.sign
    simp only [h1, h2]
    show (∑ i : Fin (n + 1), ((i : ℕ) + 1 : ℤ) * x (π i)) + ∑ p ∈ S, th (π p.1) (π p.2) =
      (∑ i : Fin (n + 1), ((i : ℕ) + 1 : ℤ) * x i) + (∑ p ∈ S, th p.1 p.2) + (x a - x b) + (th b a - th a b)
    rw [k1]
    linarith [k2']
  obtain ⟨m, hm⟩ : Even ((c.permute π).sign - c.sign - e a b) := by
    obtain ⟨u, hu⟩ := c.even_eulerChar_monochrome hF a
    obtain ⟨v, hv⟩ := c.even_eulerChar_monochrome hF b
    have hL := c.circlesLocal hF a b
    have h5 := c.eulerChar_bichrome hF hL
    have h6 := c.circles_eq_cycles_emod_two hF hL
    rw [Nat.cast_add] at h6
    rw [hs, Int.even_iff]
    simp only [e, x, th]
    omega
  unfold colourValue
  rw [map_mul, map_div₀, map_zpow₀, map_neg, map_one, hP, ← hQ]
  have hneg : ((-1 : FractionRing (MvPolynomial (Fin (n + 1)) ℤ)) ^ (c.permute π).sign) =
      (-1) ^ c.sign * (-1) ^ e a b := by
    rw [← zpow_add₀ (by simp), show (c.permute π).sign = c.sign + e a b + (m + m) by omega,
      zpow_add₀ (by simp), show m + m = 2 * m from le_antisymm (le_rfl.trans_eq (two_mul _).symm)
          ((two_mul _).trans_le le_rfl), zpow_mul]
    simp
  rw [hneg, div_mul_eq_div_div, mul_assoc]
  congr 1
  field_simp

/-- **Symmetry of the evaluation.**  The evaluation of a closed foam is fixed by all permutations
of the variables. -/
theorem permuteVars_evaluation {n : ℕ} (hF : F.toFoam.IsClosed)
    (π : Equiv.Perm (Fin (n + 1))) :
    permuteVars π (F.evaluation (n + 1)) = F.evaluation (n + 1) := by
  refine permuteVars_eq_self_of_adjacent (fun k => ?_) π
  unfold evaluation
  rw [map_sum, Finset.sum_congr rfl fun c _ => F.colourValue_permute_swap hF c k]
  exact (Colouring.permuteEquiv (Equiv.swap k.castSucc k.succ)).sum_comp
    F.colourValue

end DecoratedFoam

end GlFoam
