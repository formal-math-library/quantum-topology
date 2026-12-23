import Canon.Bridge.Proofs.Export.Knot.ArcPatterns
import Canon.Lemmas.Links2.Proofs.NormalPattern.Complex

/-!
# Patterns on complexes of tetrahedra are patterns of arcs

A pattern of the proofs on a complex of tetrahedra is a pattern of arcs on the triangles of its
simplicial complex: the same points, joined by the same arcs. The two differ only in the partner
that is recorded where there is no arc. Their weights, their numbers of points on an edge and the
condition of being reduced agree.

## Main results

* `Published2.Links.NormalPattern.toArcPattern`, a surjection, and
  `Published2.Links.NormalPattern.toArcPattern_eq_iff`.
* `Published2.Links.NormalPattern.weight_eq`, `Published2.Links.NormalPattern.count_eq`,
  `Published2.Links.NormalPattern.isReduced_iff`.
-/

open Finset Canon.TetraComplex Export

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V}

/-- The points on the rim of a triangle are the incidences of a pattern. -/
theorem isRimPoint_iff {P : K.Pattern} {F : Finset V} {x : Finset V × ℤ} :
    IsRimPoint (toComplex K) P.pts F x ↔ P.IsIncidence F x := by
  rw [Pattern.IsIncidence, mem_triangles_iff]
  exact and_assoc.symm

/-- On the rim of a triangle both notions order the points in the same way. -/
theorem rimPlace_lt_iff {P : K.Pattern} {F : Finset V} {x y : Finset V × ℤ}
    (hx : P.IsIncidence F x) (hy : P.IsIncidence F y) :
    rimPlace F x < rimPlace F y ↔ rimKey F x < rimKey F y := by
  have hF := (isRimPoint_iff.2 hx).2.1
  rw [rimPlace_eq_rimKey hF hx.2.2 (P.card_fst hx.2.1),
    rimPlace_eq_rimKey hF hy.2.2 (P.card_fst hy.2.1)]

open Classical in
/-- A pattern on a complex of tetrahedra as a pattern of arcs on its simplicial complex, with the
same points and the same arcs. -/
noncomputable def toArcPattern (P : K.Pattern) : ArcPattern (toComplex K) where
  points := P.pts
  edge_mem x hx := (mem_edges_iff K).1 (P.mem_edges x hx)
  partner F x := if P.IsIncidence F x then P.partner F x else x
  partner_mem F x hx := by
    have hi := isRimPoint_iff.1 hx
    rw [if_pos hi]
    exact isRimPoint_iff.2 hi.partner
  partner_ne F x hx := by
    have hi := isRimPoint_iff.1 hx
    rw [if_pos hi]
    exact hi.partner_ne
  partner_partner F x hx := by
    have hi := isRimPoint_iff.1 hx
    rw [if_pos hi, if_pos hi.partner, hi.partner_partner]
  partner_eq_self F x hx := if_neg fun hi => hx (isRimPoint_iff.2 hi)
  not_crossing F x z hx hz h₁ h₂ := by
    have hx := isRimPoint_iff.1 hx
    have hz := isRimPoint_iff.1 hz
    rw [if_pos hx] at h₂ ⊢
    rw [if_pos hz]
    rw [rimPlace_lt_iff hx hz] at h₁
    rw [rimPlace_lt_iff hz hx.partner] at h₂
    rw [rimPlace_lt_iff hx hz.partner, rimPlace_lt_iff hz.partner hx.partner]
    have hzx : z ≠ x := fun h => lt_irrefl _ (h ▸ h₁)
    have hzp : z ≠ P.partner F x := fun h => lt_irrefl _ (h ▸ h₂)
    have ne : ∀ {y w}, P.IsIncidence F y → P.IsIncidence F w → y ≠ w → rimKey F y ≠ rimKey F w :=
      fun {y w} hy hw hne he => hne (rimKey_inj (isRimPoint_iff.2 hx).2.1 hy.2.2
        (P.card_fst hy.2.1) hw.2.2 (P.card_fst hw.2.1) he)
    have h := P.noncrossing F hx.1 x hx.2.1 hx.2.2 z hz.2.1 hz.2.2 hzx hzp
    simp only [before] at h
    have h' := ((ArcPattern.crossing_iff (ne hz hx hzx) (ne hz hx.partner hzp)
      (ne hz.partner hx fun h => hzp (by rw [← h, hz.partner_partner]))
      (ne hz.partner hx.partner fun h => hzx (hz.partner_inj hx h))).1 h).1 (Or.inl ⟨h₁, h₂⟩)
    exact h'.resolve_right fun hh => lt_asymm (h₁.trans h₂) (hh.1.trans hh.2)

/-- The arcs of the pattern of arcs are those of the pattern. -/
theorem partner_toArcPattern {P : K.Pattern} {F : Finset V} {x : Finset V × ℤ}
    (hx : P.IsIncidence F x) : (toArcPattern P).partner F x = P.partner F x :=
  if_pos hx

/-- A pattern of arcs is determined by its points and its arcs. -/
private theorem arcPattern_ext {L : PreAbstractSimplicialComplex V} {A B : ArcPattern L}
    (hpts : A.points = B.points) (hpart : A.partner = B.partner) : A = B := by
  obtain ⟨p, _, f, _⟩ := A
  obtain ⟨q, _, g, _⟩ := B
  obtain rfl : p = q := hpts
  obtain rfl : f = g := hpart
  rfl

/-- Two patterns give the same pattern of arcs exactly when they have the same points and the same
arcs; they may differ in the partner of a point in a triangle that does not contain it. -/
theorem toArcPattern_eq_iff {P Q : K.Pattern} : toArcPattern P = toArcPattern Q ↔
    P.pts = Q.pts ∧ ∀ F x, P.IsIncidence F x → P.partner F x = Q.partner F x := by
  constructor
  · intro h
    have hp : P.pts = Q.pts := congrArg ArcPattern.points h
    refine ⟨hp, fun F x hx => ?_⟩
    have hx' : Q.IsIncidence F x := ⟨hx.1, hp ▸ hx.2.1, hx.2.2⟩
    rw [← partner_toArcPattern hx, ← partner_toArcPattern hx', h]
  · rintro ⟨hp, h⟩
    have hi : ∀ F x, P.IsIncidence F x ↔ Q.IsIncidence F x := fun F x => by
      rw [Pattern.IsIncidence, Pattern.IsIncidence, hp]
    refine arcPattern_ext hp (funext fun F => funext fun x => ?_)
    by_cases hx : P.IsIncidence F x
    · rw [partner_toArcPattern hx, partner_toArcPattern ((hi F x).1 hx), h F x hx]
    · exact (if_neg hx).trans (if_neg fun h => hx ((hi F x).2 h)).symm

/-- **Patterns agree.** Every pattern of arcs on the simplicial complex comes from a pattern on the
complex of tetrahedra. -/
theorem toArcPattern_surjective : Function.Surjective (toArcPattern (K := K)) := by
  intro A
  have hr : ∀ {F x}, F ∈ K.triangles → x ∈ A.points → x.1 ⊆ F →
      IsRimPoint (toComplex K) A.points F x := fun hF hx hxF => by
    rw [mem_triangles_iff] at hF
    exact ⟨hF.1, hF.2, hx, hxF⟩
  have key : ∀ {F y}, IsRimPoint (toComplex K) A.points F y → rimPlace F y = rimKey F y :=
    fun h => rimPlace_eq_rimKey h.2.1 h.2.2.2 (A.edge_mem _ h.2.2.1).2
  have ne : ∀ {F y w}, IsRimPoint (toComplex K) A.points F y →
      IsRimPoint (toComplex K) A.points F w → y ≠ w → rimPlace F y ≠ rimPlace F w :=
    fun hy hw hne he => hne (rimKey_inj hy.2.1 hy.2.2.2 (A.edge_mem _ hy.2.2.1).2 hw.2.2.2
      (A.edge_mem _ hw.2.2.1).2 (by rwa [← key hy, ← key hw]))
  let P : K.Pattern :=
    { pts := A.points
      partner := A.partner
      mem_edges := fun x hx => (mem_edges_iff K).2 (A.edge_mem x hx)
      partner_mem := fun F hF x hx hxF => (A.partner_mem F x (hr hF hx hxF)).2.2.1
      partner_subset := fun F hF x hx hxF => (A.partner_mem F x (hr hF hx hxF)).2.2.2
      partner_partner := fun F hF x hx hxF => A.partner_partner F x (hr hF hx hxF)
      partner_ne := fun F hF x hx hxF => A.partner_ne F x (hr hF hx hxF)
      noncrossing := fun F hF x hx hxF z hz hzF hzx hzp => by
        have hx := hr hF hx hxF
        have hz := hr hF hz hzF
        have hpx := A.partner_mem F x hx
        have hpz := A.partner_mem F z hz
        have inside : ∀ {w}, IsRimPoint (toComplex K) A.points F w →
            (rimPlace F x < rimPlace F w ∧ rimPlace F w < rimPlace F (A.partner F x) ∨
              rimPlace F (A.partner F x) < rimPlace F w ∧ rimPlace F w < rimPlace F x) →
            (rimPlace F x < rimPlace F (A.partner F w) ∧
                rimPlace F (A.partner F w) < rimPlace F (A.partner F x) ∨
              rimPlace F (A.partner F x) < rimPlace F (A.partner F w) ∧
                rimPlace F (A.partner F w) < rimPlace F x) := by
          rintro w hw (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
          · exact Or.inl (A.not_crossing F x w hx hw h₁ h₂)
          · have := A.not_crossing F _ w hpx hw h₁ (by rwa [A.partner_partner F x hx])
            exact Or.inr (by rwa [A.partner_partner F x hx] at this)
        simp only [before, ← key hx, ← key hz, ← key hpx, ← key hpz]
        exact (ArcPattern.crossing_iff (ne hz hx hzx) (ne hz hpx hzp)
          (ne hpz hx fun h => hzp (by rw [← h, A.partner_partner F z hz]))
          (ne hpz hpx fun h => hzx (by
            rw [← A.partner_partner F z hz, h, A.partner_partner F x hx]))).2
          ⟨inside hz, fun h => by simpa [A.partner_partner F z hz] using inside hpz h⟩ }
  refine ⟨P, arcPattern_ext rfl (funext fun F => funext fun x => ?_)⟩
  by_cases hx : P.IsIncidence F x
  · exact if_pos hx
  · exact (if_neg hx).trans (A.partner_eq_self F x fun h => hx (isRimPoint_iff.1 h)).symm

/-- **Weights agree.** -/
theorem weight_eq (P : K.Pattern) : P.weight = (toArcPattern P).weight :=
  rfl

/-- **The numbers of points on an edge agree.** -/
theorem count_eq (P : K.Pattern) (e : Finset V) : P.count e = (toArcPattern P).count e :=
  rfl

/-- **Reduced patterns agree.** A pattern on a complex of tetrahedra is reduced exactly when its
pattern of arcs is: each curve that the arcs form on a tetrahedron meets each edge at most once. -/
theorem isReduced_iff (P : K.Pattern) : P.IsReduced ↔ (toArcPattern P).IsReduced := by
  rw [Pattern.isReduced_iff_eqvGen]
  have hrel : ∀ t : Finset V, (fun a b : Finset V × ℤ => a ∈ P.pts ∧
      ∃ F ∈ K.triangles, F ⊆ t ∧ a.1 ⊆ F ∧ P.partner F a = b) =
      fun a b => ∃ F, F ⊆ t ∧ IsRimPoint (toComplex K) (toArcPattern P).points F a ∧
        (toArcPattern P).partner F a = b := by
    intro t
    funext a b
    refine propext ⟨fun ⟨ha, F, hF, hFt, haF, he⟩ => ?_, fun ⟨F, hFt, hr, he⟩ => ?_⟩
    · have hi : P.IsIncidence F a := ⟨hF, ha, haF⟩
      exact ⟨F, hFt, isRimPoint_iff.2 hi, (partner_toArcPattern hi).trans he⟩
    · have hi : P.IsIncidence F a := isRimPoint_iff.1 hr
      exact ⟨hi.2.1, F, hi.1, hFt, hi.2.2, (partner_toArcPattern hi).symm.trans he⟩
  simp only [hrel, ArcPattern.IsReduced, ArcPattern.OnSameCurve, mem_tets_iff]
  exact ⟨fun H t ht h4 x hx y hy hxt hxy he => H t ⟨ht, h4⟩ x hx y hy hxt (he ▸ hxt) hxy he,
    fun H t ht x hx y hy hxt _ hxy he => H t ht.1 ht.2 x hx y hy hxt hxy he⟩

end Published2.Links.NormalPattern
