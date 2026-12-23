/-
The points of a link on the edges of a link picture that presents it.
-/
import Canon.Lemmas.Kontsevich.Link.Blocks
import Canon.Lemmas.Kontsevich.Invariance.EdgeChords

/-!
# The edges of a link picture on the link

A link picture presents a Morse link through pictures of its components, a numbering of their
edges and, for each component, a choice of parameters of its critical points.  With such a
choice every edge of the link picture is an arc of one component, and at each height of the edge
there is one point of this arc.  The horizontal chords of the link at a regular level are the
pairs of these points.

Everything about one edge is read off the picture of its component, for which the facts are in
`Canon.Lemmas.Kontsevich.Invariance.EdgeArcs` and `Canon.Lemmas.Kontsevich.Invariance.EdgeChords`.

## Main definitions

* `LinkPicture.PresentsBy`: the link picture presents the link by given pictures of the
  components, a numbering of their edges and critical parameters.
* `Kontsevich.LinkInvariance.edgePoint`: the point of an edge at a height, as a point of the
  circles of parameters.
* `Kontsevich.LinkInvariance.edgeChord`: the chord of the link that joins the points of two
  edges at a height.

## Main results

* `LinkPicture.presents_iff`: a link picture presents a link exactly when it presents it by
  some data.
* `LinkPicture.IsAssembly.footCoord_apply`: the artificial foot of a chord on an edge of an
  assembly is its foot in the picture of the component of the edge.
* `LinkPicture.PresentsBy.edgePoint_injective`: different edges have different points at a
  height.
* `LinkPicture.PresentsBy.isChord_edgeChord`: the points of two different edges form a chord.
* `LinkPicture.PresentsBy.exists_edgeChord_of_isChord`: at a regular level every chord is one of
  them.
* `LinkPicture.PresentsBy.edgeChord_injective`: different pairs of edges give different chords.
-/

open ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-! ### Assemblies -/

namespace LinkPicture.IsAssembly

variable {M : LinkPicture k} {P : Fin k → Picture} {φ : (Σ i, Fin (P i).c) ≃ Fin M.c}

/-- The artificial foot of a chord on an edge of an assembly is its foot in the picture of the
component, moved to the place of the edge. -/
theorem footCoord_apply (hA : M.IsAssembly P φ) (x : Σ i, Fin (P i).c) (m j : ℕ) :
    footCoord M.up M.rank m j (φ x) = Invariance.footCoord (P x.1).up m j x.2 := by
  unfold footCoord Invariance.footCoord
  rw [hA.rank_apply, hA.up]

end LinkPicture.IsAssembly

/-! ### Presentations with chosen data -/

/-- The link picture `M` presents the link `L` by the pictures `P i` of the components, the
numbering `φ` of their edges and the critical parameters `s i` of the components: `M` is the
assembly of the `P i` along `φ`, and `P i` presents the component `i` of `L` with the critical
parameters `s i`. -/
structure LinkPicture.PresentsBy (M : LinkPicture k) (L : Link3 k) (P : Fin k → Picture)
    (φ : (Σ i, Fin (P i).c) ≃ Fin M.c) (s : ∀ i, Fin ((P i).c + 1) → ℝ) : Prop where
  /-- The link picture is made of the pictures of the components. -/
  assembly : M.IsAssembly P φ
  /-- The picture of a component presents it with its critical parameters. -/
  presents : ∀ i, (P i).PresentsBy (L.component i) (s i)

/-- A link picture presents a link exactly when it presents it by some pictures of the
components, some numbering of their edges and some critical parameters. -/
theorem LinkPicture.presents_iff {M : LinkPicture k} {L : Link3 k} :
    M.Presents L ↔ ∃ (P : Fin k → Picture) (φ : (Σ i, Fin (P i).c) ≃ Fin M.c)
      (s : ∀ i, Fin ((P i).c + 1) → ℝ), M.PresentsBy L P φ s := by
  constructor
  · rintro ⟨P, φ, hA, hP⟩
    choose s hs using fun i => Picture.presents_iff.1 (hP i)
    exact ⟨P, φ, s, hA, hs⟩
  · rintro ⟨P, φ, s, hA, hs⟩
    exact ⟨P, φ, hA, fun i => Picture.presents_iff.2 ⟨s i, hs i⟩⟩

/-- The point of height `t` of the edge `e` of a link picture, as a point of the circles of
parameters of the link: the number of the component of the edge and the parameter in `[0, 2π)`
of the point of height `t` on the arc of the edge. -/
def edgePoint (L : Link3 k) {M : LinkPicture k} (P : Fin k → Picture)
    (φ : (Σ i, Fin (P i).c) ≃ Fin M.c) (s : ∀ i, Fin ((P i).c + 1) → ℝ) (e : Fin M.c)
    (t : ℝ) : Fin k × ℝ :=
  ((φ.symm e).1,
    toIcoMod Real.two_pi_pos 0 (edgeParam (L.component (φ.symm e).1) (s (φ.symm e).1)
      (φ.symm e).2 t))

/-- The horizontal chord of the link at the height `t` that joins the points of the edges `q.1`
and `q.2`, the smaller point first, for the order in which the points of an earlier component
come first and the points of one component come by increasing parameter. -/
def edgeChord (L : Link3 k) {M : LinkPicture k} (P : Fin k → Picture)
    (φ : (Σ i, Fin (P i).c) ≃ Fin M.c) (s : ∀ i, Fin ((P i).c + 1) → ℝ)
    (q : Fin M.c × Fin M.c) (t : ℝ) : (Fin k × ℝ) × (Fin k × ℝ) :=
  if toLex (edgePoint L P φ s q.1 t) < toLex (edgePoint L P φ s q.2 t) then
    (edgePoint L P φ s q.1 t, edgePoint L P φ s q.2 t)
  else (edgePoint L P φ s q.2 t, edgePoint L P φ s q.1 t)

section

variable (L : Link3 k) {M : LinkPicture k} (P : Fin k → Picture)
  (φ : (Σ i, Fin (P i).c) ≃ Fin M.c) (s : ∀ i, Fin ((P i).c + 1) → ℝ)

/-- The point of an edge of an assembly is the point of the edge of the picture of its
component. -/
theorem edgePoint_apply (x : Σ i, Fin (P i).c) (t : ℝ) :
    edgePoint L P φ s (φ x) t =
      (x.1, (Invariance.edgePoint (L.component x.1) (s x.1) x.2 t).2) := by
  unfold edgePoint
  rw [Equiv.symm_apply_apply]
  rfl

/-- The parameter of the point of an edge lies in `[0, 2π)`. -/
theorem edgePoint_mem (e : Fin M.c) (t : ℝ) :
    0 ≤ (edgePoint L P φ s e t).2 ∧ (edgePoint L P φ s e t).2 < 2 * Real.pi := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0
    (edgeParam (L.component (φ.symm e).1) (s (φ.symm e).1) (φ.symm e).2 t)
  rw [zero_add] at h
  exact ⟨h.1, h.2⟩

/-- The chord of a pair of edges is made of the points of the two edges, in one of the two
orders. -/
theorem edgeChord_eq_or (e f : Fin M.c) (t : ℝ) :
    edgeChord L P φ s (e, f) t = (edgePoint L P φ s e t, edgePoint L P φ s f t) ∨
      edgeChord L P φ s (e, f) t = (edgePoint L P φ s f t, edgePoint L P φ s e t) := by
  unfold edgeChord
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end

namespace LinkPicture.PresentsBy

variable {L : Link3 k} {M : LinkPicture k} {P : Fin k → Picture}
  {φ : (Σ i, Fin (P i).c) ≃ Fin M.c} {s : ∀ i, Fin ((P i).c + 1) → ℝ}

/-- The heights of an edge are those of the edge of the picture of its component. -/
theorem alive_iff (hP : M.PresentsBy L P φ s) (e : Fin M.c) (t : ℝ) :
    M.Alive e t ↔ (P (φ.symm e).1).Alive (φ.symm e).2 t := by
  rw [← hP.assembly.alive_iff, Equiv.apply_symm_apply]

/-- The point of an edge at one of its heights has that height. -/
theorem height_edgePoint (hP : M.PresentsBy L P φ s) {e : Fin M.c} {t : ℝ}
    (he : M.Alive e t) :
    L.height (edgePoint L P φ s e t).1 (edgePoint L P φ s e t).2 = t :=
  (hP.presents (φ.symm e).1).height_edgePoint ((hP.alive_iff e t).1 he)

/-- The points of two edges at a common height are the same only if the edges are. -/
theorem edgePoint_injective (hP : M.PresentsBy L P φ s) {e f : Fin M.c} {t : ℝ}
    (he : M.Alive e t) (hf : M.Alive f t)
    (h : edgePoint L P φ s e t = edgePoint L P φ s f t) : e = f := by
  have hx := (hP.alive_iff e t).1 he
  have hy := (hP.alive_iff f t).1 hf
  have key : ∀ x y : Σ i, Fin (P i).c, (P x.1).Alive x.2 t → (P y.1).Alive y.2 t →
      edgePoint L P φ s (φ x) t = edgePoint L P φ s (φ y) t → x = y := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ha hb hab
    rw [edgePoint_apply, edgePoint_apply] at hab
    obtain rfl : i = j := congrArg Prod.fst hab
    have h1 : (Invariance.edgePoint (L.component i) (s i) a t).2 =
        (Invariance.edgePoint (L.component i) (s i) b t).2 := (Prod.mk.inj hab).2
    have h2 : a = b := (hP.presents i).edgePoint_injective ha hb (Prod.ext rfl h1)
    rw [h2]
  have h3 := key (φ.symm e) (φ.symm f) hx hy (by simpa using h)
  simpa using congrArg φ h3

/-- The points of two different edges at a common height are joined by a chord of the link. -/
theorem isChord_edgeChord (hP : M.PresentsBy L P φ s) {e f : Fin M.c} (hef : e ≠ f) {t : ℝ}
    (he : M.Alive e t) (hf : M.Alive f t) :
    integral.IsChord L t (edgeChord L P φ s (e, f) t) := by
  have hne : toLex (edgePoint L P φ s e t) ≠ toLex (edgePoint L P φ s f t) := fun h =>
    hef (hP.edgePoint_injective he hf (toLex.injective h))
  unfold edgeChord
  split_ifs with hlt
  · exact ⟨edgePoint_mem L P φ s e t, edgePoint_mem L P φ s f t, hP.height_edgePoint he,
      hP.height_edgePoint hf, hlt⟩
  · exact ⟨edgePoint_mem L P φ s f t, edgePoint_mem L P φ s e t, hP.height_edgePoint hf,
      hP.height_edgePoint he, lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)⟩

/-- A point of the link at a regular level is the point of an edge that has this height. -/
theorem exists_edgePoint_eq (hP : M.PresentsBy L P φ s) {t : ℝ}
    (ht : integral.IsRegularLevel L t) {p : Fin k × ℝ}
    (hp : 0 ≤ p.2 ∧ p.2 < 2 * Real.pi) (hh : L.height p.1 p.2 = t) :
    ∃ e : Fin M.c, M.Alive e t ∧ edgePoint L P φ s e t = p := by
  obtain ⟨i, a⟩ := p
  have hK := hP.presents i
  obtain ⟨e, n, hn⟩ := hK.exists_mem_Ioo_of_deriv_ne_zero (ht.2 i a hh)
  have hper : (L.component i).height 0 (a + n * (2 * Real.pi)) = t := by
    have h := ((L.component i).periodic_height 0).int_mul n a
    rw [h]
    exact hh
  have hal : (P i).Alive e t := by
    have h := hK.alive_height hn
    rwa [hper] at h
  refine ⟨φ ⟨i, e⟩, (hP.assembly.alive_iff ⟨i, e⟩ t).2 hal, ?_⟩
  have h1 : edgeParam (L.component i) (s i) e t = a + n * (2 * Real.pi) := by
    have h := hK.edgeParam_height hn
    rwa [hper] at h
  have h2 : toIcoMod Real.two_pi_pos 0 (a + n * (2 * Real.pi)) = a := by
    have h3 : a + n * (2 * Real.pi) = a + n • (2 * Real.pi) := by simp
    rw [h3, toIcoMod_add_zsmul]
    exact (toIcoMod_eq_self Real.two_pi_pos).2 ⟨hp.1, by simpa using hp.2⟩
  rw [edgePoint_apply]
  show (i, toIcoMod Real.two_pi_pos 0 (edgeParam (L.component i) (s i) e t)) = (i, a)
  rw [h1, h2]

/-- Every chord of the link at a regular level joins the points of two edges. -/
theorem exists_edgeChord_of_isChord (hP : M.PresentsBy L P φ s) {t : ℝ}
    (ht : integral.IsRegularLevel L t) {q : (Fin k × ℝ) × (Fin k × ℝ)}
    (hq : integral.IsChord L t q) :
    ∃ e f : Fin M.c, e < f ∧ M.Alive e t ∧ M.Alive f t ∧
      q = edgeChord L P φ s (e, f) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  obtain ⟨e, he, hpe⟩ := hP.exists_edgePoint_eq ht h1 h3
  obtain ⟨f, hf, hpf⟩ := hP.exists_edgePoint_eq ht h2 h4
  have hne : e ≠ f := by
    rintro rfl
    rw [hpe] at hpf
    rw [hpf] at h5
    exact lt_irrefl _ h5
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨e, f, h, he, hf, ?_⟩
    rw [edgeChord, hpe, hpf, if_pos h5]
  · refine ⟨f, e, h, hf, he, ?_⟩
    rw [edgeChord, hpe, hpf, if_neg (not_lt.2 h5.le)]

/-- A chord determines the pair of edges that it joins. -/
theorem edgeChord_injective (hP : M.PresentsBy L P φ s) {e f e' f' : Fin M.c} {t : ℝ}
    (hef : e < f) (hef' : e' < f') (he : M.Alive e t) (hf : M.Alive f t) (he' : M.Alive e' t)
    (hf' : M.Alive f' t) (h : edgeChord L P φ s (e, f) t = edgeChord L P φ s (e', f') t) :
    e = e' ∧ f = f' := by
  have key : (e = e' ∧ f = f') ∨ (e = f' ∧ f = e') := by
    rcases edgeChord_eq_or L P φ s e f t with h1 | h1 <;>
      rcases edgeChord_eq_or L P φ s e' f' t with h2 | h2 <;>
      rw [h1, h2] at h
    · exact Or.inl ⟨hP.edgePoint_injective he he' (congrArg Prod.fst h),
        hP.edgePoint_injective hf hf' (congrArg Prod.snd h)⟩
    · exact Or.inr ⟨hP.edgePoint_injective he hf' (congrArg Prod.fst h),
        hP.edgePoint_injective hf he' (congrArg Prod.snd h)⟩
    · exact Or.inr ⟨hP.edgePoint_injective he hf' (congrArg Prod.snd h),
        hP.edgePoint_injective hf he' (congrArg Prod.fst h)⟩
    · exact Or.inl ⟨hP.edgePoint_injective he he' (congrArg Prod.snd h),
        hP.edgePoint_injective hf hf' (congrArg Prod.fst h)⟩
  rcases key with h1 | h1
  · exact h1
  · rw [h1.1, h1.2] at hef
    exact absurd hef (not_lt.2 hef'.le)

end LinkPicture.PresentsBy

end LinkInvariance

end Kontsevich

end
