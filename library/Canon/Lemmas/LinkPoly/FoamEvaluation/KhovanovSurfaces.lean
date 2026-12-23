/-
The facets of a closed foam as surfaces.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovCurves
import Canon.Lemmas.LinkPoly.FoamEvaluation.SurfaceRestrict

/-!
# Facets as surfaces

A facet of a closed foam is a compact oriented surface whose boundary runs along the singular
curves, and Euler characteristics of unions of facets add up, as two facets meet only in singular
curves.

## Main results

* `KhovanovFoam.IsComplex.isTriangleSurface`: a facet is a surface with boundary.
* `KhovanovFoam.IsComplex.eulerChar_union`: Euler characteristics add up.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

/-- A set of triangles is a union of facets when with one of two triangles along a regular edge it
contains the other. -/
def IsFacetUnion (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (A : Finset (Fin T)) : Prop :=
  ∀ s, IsRegular vertex s → (s.1 ∈ A ↔ (opposite vertex s).1 ∈ A)

namespace IsComplex

variable (h : IsComplex vertex) (hc : ∀ s, ¬ IsBoundary vertex s)
include h hc

/-- A set of corners, given by the sides that start there, that contains with a corner those
across its regular sides contains a corner with a singular side that starts there, or all corners
at a vertex where it has one. -/
theorem exists_isBinding_or_forall_mem (S : Finset (Fin T × Fin 3))
    (hS : ∀ s, IsRegular vertex s →
      (s ∈ S ↔ ((opposite vertex s).1, (opposite vertex s).2 + 1) ∈ S))
    {a : Fin T × Fin 3} (ha : a ∈ S) :
    (∃ r ∈ S, IsBinding vertex r ∧ tail vertex r = tail vertex a) ∨
      ∀ b, tail vertex b = tail vertex a → b ∈ S := by
  classical
  by_cases hno : ∃ r ∈ S, IsBinding vertex r ∧ tail vertex r = tail vertex a
  · exact .inl hno
  refine .inr ?_
  have e2 : ∀ s : Fin T × Fin 3, ((s.1, s.2 + 2 + 1) : Fin T × Fin 3) = s := fun s => by
    rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
  -- no singular side ends at a corner of the set either
  have hno' : ∀ s, (s.1, s.2 + 1) ∈ S → head vertex s = tail vertex a → ¬ IsBinding vertex s := by
    intro s hs hv hb
    have key := h.card_ending_eq_card_starting hc (Finset.univ.filter fun q =>
      (q.1, q.2 + 1) ∈ S ∧ head vertex q = tail vertex a) (fun q hq => by
        have h1 : head vertex (opposite vertex (q.1, q.2 + 1)) = head vertex q := h.head_opposite hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]
        rw [hS _ hq])
    have hpos : 0 < ((Finset.univ.filter fun q : Fin T × Fin 3 => (q.1, q.2 + 1) ∈ S ∧
        head vertex q = tail vertex a).filter fun q => IsBinding vertex q).card :=
      Finset.card_pos.2 ⟨s, by simp [hs, hv, hb]⟩
    rw [key] at hpos
    obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hno ⟨_, hq.1.1, hq.2, hq.1.2⟩
  have hreg : ∀ s, ¬ IsBinding vertex s → IsRegular vertex s := fun s hs =>
    (h.isRegular_or_isBinding hc s).resolve_right hs
  -- two different sides along a regular edge are opposite
  have hopp : ∀ s s' : Fin T × Fin 3, IsRegular vertex s → edge vertex s' = edge vertex s →
      tail vertex s' ≠ tail vertex s → s' = opposite vertex s := fun s s' hs he hne =>
    ((opposite_spec hs).2.2 s' he).resolve_left fun e => hne (by rw [e])
  have hsame : ∀ s s' : Fin T × Fin 3, IsRegular vertex s → edge vertex s' = edge vertex s →
      tail vertex s' = tail vertex s → s' = s := fun s s' hs he hte =>
    ((opposite_spec hs).2.2 s' he).resolve_right fun e => h.tail_ne_head s (by
      rw [← h.tail_opposite hs, ← e, hte])
  -- the set is closed under passing from a corner to another one along a common edge
  have step : ∀ x y : Fin T × Fin 3, tail vertex x = tail vertex a → CornerAdj vertex x y →
      x ∈ S → y ∈ S := by
    intro x y hx ⟨he, hxy⟩ hmem
    have hxr : IsRegular vertex x := hreg x fun hb => hno ⟨x, hmem, hb, hx⟩
    have hxe : head vertex (x.1, x.2 + 2) = tail vertex x := congrArg (tail vertex) (e2 x)
    have hye : head vertex (y.1, y.2 + 2) = tail vertex y := congrArg (tail vertex) (e2 y)
    have hxr' : IsRegular vertex (x.1, x.2 + 2) := hreg _
      (hno' _ (by simpa only [e2] using hmem) (hxe.trans hx))
    have he' : tail vertex x = tail vertex y := he
    rcases hxy with h1 | h1 | h1 | h1
    · have h1' : head vertex x = head vertex y := h1
      rwa [hsame x y hxr (by rw [edge, edge, he', h1']) he'.symm]
    · have h1' : head vertex x = tail vertex (y.1, y.2 + 2) := h1
      have := hopp x (y.1, y.2 + 2) hxr (by rw [edge, edge, hye, ← he', ← h1', Sym2.eq_swap])
        (by rw [← h1']; exact (h.tail_ne_head x).symm)
      have h2 := (hS x hxr).1 hmem
      rw [← this] at h2
      simpa only [e2] using h2
    · have h1' : tail vertex (x.1, x.2 + 2) = head vertex y := h1
      have h3 := hopp (x.1, x.2 + 2) y hxr' (by rw [edge, edge, hxe, h1', he', Sym2.eq_swap])
        (by rw [h1']; exact h.tail_ne_head y)
      rw [h3, hS _ ((isRegular_congr (opposite_spec hxr').2.1).2 hxr'), opposite_opposite hxr']
      simpa only [e2] using hmem
    · have h1' : tail vertex (x.1, x.2 + 2) = tail vertex (y.1, y.2 + 2) := h1
      have h3 := hsame (x.1, x.2 + 2) (y.1, y.2 + 2) hxr'
        (by rw [edge, edge, hxe, hye, h1', he']) h1'.symm
      have h4 : y = x := by
        have := congrArg (fun q : Fin T × Fin 3 => (q.1, q.2 + 1)) h3
        simpa only [e2] using this
      rwa [h4]
  intro b hb
  have hab := h.link_connected a b hb.symm
  have key : ∀ x y, Relation.EqvGen (CornerAdj vertex) x y → tail vertex x = tail vertex a →
      (x ∈ S ↔ y ∈ S) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      intro hx
      refine ⟨step x y hx hxy, step y x (hxy.1.symm.trans hx) ⟨hxy.1.symm, ?_⟩⟩
      rcases hxy.2 with h1 | h1 | h1 | h1
      · exact .inl h1.symm
      · exact .inr (.inr (.inl h1.symm))
      · exact .inr (.inl h1.symm)
      · exact .inr (.inr (.inr h1.symm))
    | refl x => exact fun _ => Iff.rfl
    | symm x y hxy ih =>
      exact fun hx => (ih ((start_eq_of_eqvGen_cornerAdj hxy).symm.trans hx)).symm
    | trans x y z hxy _ ih1 ih2 =>
      exact fun hx => (ih1 hx).trans (ih2 ((start_eq_of_eqvGen_cornerAdj hxy).trans hx))
  exact (key a b hab rfl).1 ha

/-- Where a union of facets meets another triangle, it has a side along the singular edge that
starts there. -/
theorem exists_isBinding {A : Finset (Fin T)} (hA : IsFacetUnion vertex A) {a b : Fin T × Fin 3}
    (ha : a.1 ∈ A) (hb : b.1 ∉ A) (hab : tail vertex b = tail vertex a) :
    ∃ r, r.1 ∈ A ∧ IsBinding vertex r ∧ tail vertex r = tail vertex a := by
  classical
  rcases h.exists_isBinding_or_forall_mem hc (Finset.univ.filter fun s => s.1 ∈ A)
    (fun s hs => by simpa using hA s hs) (a := a) (by simpa using ha) with ⟨r, hr, hr'⟩ | hall
  · exact ⟨r, by simpa using hr, hr'⟩
  · exact absurd (by simpa using hall b hab) hb

/-- The Euler characteristics of two unions of facets without common triangle add up. -/
theorem eulerChar_union {A B : Finset (Fin T)} (hA : IsFacetUnion vertex A)
    (hB : IsFacetUnion vertex B) (hAB : Disjoint A B) :
    eulerChar vertex (A ∪ B) = eulerChar vertex A + eulerChar vertex B := by
  classical
  have hAB' := Finset.disjoint_left.1 hAB
  have hV := Finset.card_union_add_card_inter ((A ×ˢ Finset.univ).image fun s => tail vertex s)
    ((B ×ˢ Finset.univ).image fun s => tail vertex s)
  have hE := Finset.card_union_add_card_inter ((A ×ˢ Finset.univ).image fun s => edge vertex s)
    ((B ×ˢ Finset.univ).image fun s => edge vertex s)
  have key : (((A ×ˢ Finset.univ).image fun s => tail vertex s) ∩
      ((B ×ˢ Finset.univ).image fun s => tail vertex s)).card =
      (((A ×ˢ Finset.univ).image fun s => edge vertex s) ∩
      ((B ×ˢ Finset.univ).image fun s => edge vertex s)).card := by
    have hex : ∀ v ∈ ((A ×ˢ Finset.univ).image fun s => tail vertex s) ∩
        ((B ×ˢ Finset.univ).image fun s => tail vertex s),
        ∃ r, r.1 ∈ A ∧ IsBinding vertex r ∧ tail vertex r = v ∧
          ∃ r', r'.1 ∈ B ∧ IsBinding vertex r' ∧ tail vertex r' = v := by
      intro v hv
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        and_true] at hv
      obtain ⟨⟨a, ha, rfl⟩, b, hb, hab⟩ := hv
      obtain ⟨r, hr, hrb, hrt⟩ := h.exists_isBinding hc hA ha (fun hb' => hAB' hb' hb) hab
      obtain ⟨r', hr', hrb', hrt'⟩ := h.exists_isBinding hc hB hb (hAB' ha) hab.symm
      exact ⟨r, hr, hrb, hrt, r', hr', hrb', hrt'.trans hab⟩
    choose r h1 h2 h3 r' h4 h5 h6 using hex
    refine Finset.card_bij (fun v hv => edge vertex (r v hv)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨⟨r v hv, h1 v hv, rfl⟩, r' v hv, h4 v hv, ?_⟩
      have ht : tail vertex (r' v hv) = tail vertex (r v hv) := (h6 v hv).trans (h3 v hv).symm
      rw [edge, edge, ht, h.singular_out _ _ (h5 v hv) (h2 v hv) ht]
    · intro v hv w hw he
      rw [← h3 v hv, ← h3 w hw]
      exact h.singular_parallel _ _ he (h2 w hw)
    · intro e he
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        and_true] at he
      obtain ⟨⟨s, hs, rfl⟩, s', hs', hss⟩ := he
      have hb : IsBinding vertex s := by
        refine (h.isRegular_or_isBinding hc s).resolve_left fun hr => ?_
        have h7 := (hA s hr).1 hs
        rcases (opposite_spec hr).2.2 s' hss with e | e
        · exact hAB' hs (e ▸ hs')
        · exact hAB' h7 (e ▸ hs')
      have hv : tail vertex s ∈ ((A ×ˢ Finset.univ).image fun s => tail vertex s) ∩
          ((B ×ˢ Finset.univ).image fun s => tail vertex s) := by
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          and_true]
        exact ⟨⟨s, hs, rfl⟩, s', hs', h.singular_parallel _ _ hss hb⟩
      refine ⟨tail vertex s, hv, ?_⟩
      rw [edge, edge, h3 _ hv, h.singular_out _ _ (h2 _ hv) hb (h3 _ hv)]
  rw [eulerChar, eulerChar, eulerChar, Finset.union_product, Finset.image_union,
    Finset.image_union, Finset.card_union_of_disjoint hAB]
  push_cast
  omega

omit hc in
theorem eq_of_tail_eq {s s' : Fin T × Fin 3} (hs : IsRegular vertex s)
    (he : edge vertex s' = edge vertex s) (ht : tail vertex s' = tail vertex s) : s' = s :=
  ((opposite_spec hs).2.2 s' he).resolve_right fun e => h.tail_ne_head s (by
    rw [← h.tail_opposite hs, ← e, ht])

omit h hc in
theorem mem_facetTriangles {f : Facet vertex} {t : Fin T} :
    t ∈ facetTriangles vertex f ↔ facetOf vertex t = f := by
  simp [facetTriangles]

omit h hc in
theorem isFacetUnion_facetTriangles (f : Facet vertex) :
    IsFacetUnion vertex (facetTriangles vertex f) := fun s hs => by
  rw [mem_facetTriangles, mem_facetTriangles, facetOf_opposite hs]

/-- A side of a facet has no side of the facet against it exactly when it is singular. -/
theorem isBoundarySide_iff {f : Facet vertex}
    (x : facetTriangles vertex f × Fin 3) :
    IsBoundarySide (fun t : facetTriangles vertex f => vertex t) x ↔
      IsBinding vertex ((x.1 : Fin T), x.2) := by
  constructor
  · intro hx
    refine (h.isRegular_or_isBinding hc _).resolve_left fun hr => ?_
    have hm : (opposite vertex ((x.1 : Fin T), x.2)).1 ∈ facetTriangles vertex f :=
      (isFacetUnion_facetTriangles f _ hr).1 x.1.2
    exact hx (⟨_, hm⟩, (opposite vertex ((x.1 : Fin T), x.2)).2)
      (Prod.ext (h.tail_opposite hr) (h.head_opposite hr))
  · intro hb y hy
    have h1 : tail vertex ((y.1 : Fin T), y.2) = head vertex ((x.1 : Fin T), x.2) :=
      congrArg Prod.fst hy
    have h2 : head vertex ((y.1 : Fin T), y.2) = tail vertex ((x.1 : Fin T), x.2) :=
      congrArg Prod.snd hy
    have he : edge vertex ((y.1 : Fin T), y.2) = edge vertex ((x.1 : Fin T), x.2) := by
      rw [edge, edge, h1, h2, Sym2.eq_swap]
    exact h.tail_ne_head _ ((h.singular_parallel _ _ he hb).symm.trans h1)

omit h hc in
/-- Two sides of a facet along one singular edge are the same. -/
theorem eq_of_edge_eq {l : Fin T → Fin 3} (hl : IsColouring vertex l) {s s' : Fin T × Fin 3}
    (hb : IsBinding vertex s) (he : edge vertex s' = edge vertex s)
    (hf : facetOf vertex s'.1 = facetOf vertex s.1) : s' = s :=
  hl.eq_of_isBinding he hb (hl.eq_of_facetOf_eq hf)

/-- A facet of a closed foam is a compact oriented surface. -/
theorem isTriangleSurface {l : Fin T → Fin 3} (hl : IsColouring vertex l) (f : Facet vertex) :
    IsTriangleSurface fun t : facetTriangles vertex f => vertex t := by
  have hsub : ∀ x y : facetTriangles vertex f × Fin 3,
      (((x.1 : Fin T), x.2) : Fin T × Fin 3) = ((y.1 : Fin T), y.2) → x = y := fun x y e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  have hfac : ∀ x y : facetTriangles vertex f × Fin 3,
      facetOf vertex (x.1 : Fin T) = facetOf vertex (y.1 : Fin T) := fun x y =>
    (mem_facetTriangles.1 x.1.2).trans (mem_facetTriangles.1 y.1.2).symm
  refine ⟨fun x => h.tail_ne_head ((x.1 : Fin T), x.2), fun x y hxy => ?_, fun x y hx hy he => ?_,
    fun x y hx hy he => ?_, fun a b hab => ?_⟩
  · have h1 : tail vertex ((x.1 : Fin T), x.2) = tail vertex ((y.1 : Fin T), y.2) :=
      congrArg Prod.fst hxy
    have h2 : head vertex ((x.1 : Fin T), x.2) = head vertex ((y.1 : Fin T), y.2) :=
      congrArg Prod.snd hxy
    have he : edge vertex ((x.1 : Fin T), x.2) = edge vertex ((y.1 : Fin T), y.2) := by
      rw [edge, edge, h1, h2]
    refine hsub _ _ ?_
    rcases h.isRegular_or_isBinding hc ((y.1 : Fin T), y.2) with hr | hb
    · exact h.eq_of_tail_eq hr he h1
    · exact eq_of_edge_eq hl hb he (hfac x y)
  · have hx' := (h.isBoundarySide_iff hc x).1 hx
    have hy' := (h.isBoundarySide_iff hc y).1 hy
    have h1 : tail vertex ((x.1 : Fin T), x.2) = tail vertex ((y.1 : Fin T), y.2) := he
    exact hsub _ _ (eq_of_edge_eq hl hy'
      (by rw [edge, edge, h1, h.singular_out _ _ hx' hy' h1]) (hfac x y))
  · have hx' := (h.isBoundarySide_iff hc x).1 hx
    have hy' := (h.isBoundarySide_iff hc y).1 hy
    have h1 : head vertex ((x.1 : Fin T), x.2) = head vertex ((y.1 : Fin T), y.2) := he
    exact hsub _ _ (eq_of_edge_eq hl hy'
      (by rw [edge, edge, h1, h.singular_in _ _ hx' hy' h1]) (hfac x y))
  · classical
    -- the corners of the facet connected with a given one
    have hreach : ∀ a : facetTriangles vertex f × Fin 3,
        (∃ r : facetTriangles vertex f × Fin 3, Relation.EqvGen
          (CornerAdj fun t : facetTriangles vertex f => vertex t) a r ∧
            IsBinding vertex ((r.1 : Fin T), r.2) ∧
            tail vertex ((r.1 : Fin T), r.2) = tail vertex ((a.1 : Fin T), a.2)) ∨
        ∀ b : facetTriangles vertex f × Fin 3,
          tail vertex ((b.1 : Fin T), b.2) = tail vertex ((a.1 : Fin T), a.2) →
          Relation.EqvGen (CornerAdj fun t : facetTriangles vertex f => vertex t) a b := by
      intro a
      have hS : ∀ s, IsRegular vertex s → ((∃ hs : s.1 ∈ facetTriangles vertex f, Relation.EqvGen
          (CornerAdj fun t : facetTriangles vertex f => vertex t) a (⟨s.1, hs⟩, s.2)) ↔
          ∃ hs : (opposite vertex s).1 ∈ facetTriangles vertex f, Relation.EqvGen
            (CornerAdj fun t : facetTriangles vertex f => vertex t) a
              (⟨(opposite vertex s).1, hs⟩, (opposite vertex s).2 + 1)) := by
        intro s hs
        have hm := isFacetUnion_facetTriangles f s hs
        have hadj : ∀ (h1 : s.1 ∈ facetTriangles vertex f)
            (h2 : (opposite vertex s).1 ∈ facetTriangles vertex f),
            CornerAdj (fun t : facetTriangles vertex f => vertex t) (⟨s.1, h1⟩, s.2)
              (⟨(opposite vertex s).1, h2⟩, (opposite vertex s).2 + 1) := fun h1 h2 =>
          ⟨(h.head_opposite hs).symm, .inr (.inl (by
            show head vertex s = vertex (opposite vertex s).1 ((opposite vertex s).2 + 1 + 2)
            rw [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
            exact (h.tail_opposite hs).symm))⟩
        exact ⟨fun ⟨h1, h2⟩ => ⟨hm.1 h1, h2.trans _ _ _ (.rel _ _ (hadj h1 (hm.1 h1)))⟩,
          fun ⟨h1, h2⟩ => ⟨hm.2 h1, h2.trans _ _ _ (.symm _ _ (.rel _ _ (hadj (hm.2 h1) h1)))⟩⟩
      rcases h.exists_isBinding_or_forall_mem hc (Finset.univ.filter fun s =>
        ∃ hs : s.1 ∈ facetTriangles vertex f, Relation.EqvGen
          (CornerAdj fun t : facetTriangles vertex f => vertex t) a (⟨s.1, hs⟩, s.2))
        (fun s hs => by simpa using hS s hs) (a := ((a.1 : Fin T), a.2)) (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a.1.2, .refl _⟩) with ⟨r, hr, hr'⟩ | hall
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        obtain ⟨hrf, hr⟩ := hr
        exact .inl ⟨(⟨r.1, hrf⟩, r.2), hr, hr'⟩
      · refine .inr fun b hb => ?_
        have := hall _ hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.2
    have hab' : tail vertex ((a.1 : Fin T), a.2) = tail vertex ((b.1 : Fin T), b.2) := hab
    rcases hreach a with ⟨r, hr, hrb, hrt⟩ | hall
    · rcases hreach b with ⟨q, hq, hqb, hqt⟩ | hall
      · have ht : tail vertex ((r.1 : Fin T), r.2) = tail vertex ((q.1 : Fin T), q.2) :=
          hrt.trans (hab'.trans hqt.symm)
        have : r = q := hsub _ _ (eq_of_edge_eq hl hqb
          (by rw [edge, edge, ht, h.singular_out _ _ hrb hqb ht]) (hfac r q))
        exact hr.trans _ _ _ (this ▸ hq.symm)
      · exact (hall a hab').symm
    · exact hall b hab'.symm

end IsComplex

end KhovanovFoam
