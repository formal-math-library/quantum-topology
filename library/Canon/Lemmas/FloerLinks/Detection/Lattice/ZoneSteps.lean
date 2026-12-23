/-
Lemmas only: the steps by which the squares of a split region are entered.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitPasses
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitSampled
import Canon.Lemmas.FloerLinks.Detection.Lattice.MiddleReach
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineReach

/-!
# Steps into a split region

In a split of a sampled layout the squares with a side in a collared region are entered along
three steps: between neighbouring subsquares of one face, in the direction in which tongues pass
there; across a subedge between two faces of one sign, both ways, as no new square is at a
subedge; and at a subedge between faces of both signs, where both are entries.
-/

open Grid.Cubical Relation
open FloerLinks.Detection (edgeSquare sidePlane edgeSquare_injective)

namespace FloerLinks.Lattice.Layout

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {c₁ : Vertex}
  {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- The square is one of the split layout and is entered within the old region. -/
def IsEnteredSquare (L : Layout) (M : ℕ) (slab : Finset Vertex) (above : Vertex → Bool)
    (S : Finset Vertex) (next : Equiv.Perm Vertex) (c₁ : Vertex) (f : Square) : Prop :=
  ∃ hf : f ∈ (L.split M slab above).squares,
    (L.refined M).IsEnteredWithin (L.split M slab above) S next c₁ ⟨f, hf⟩

/-- A pass to a square with a side in the region enters it. -/
theorem IsEnteredSquare.tail {f g : Square} (h : L.IsEnteredSquare M slab above S next c₁ f)
    {hf : f ∈ (L.split M slab above).squares} {hg : g ∈ (L.split M slab above).squares}
    (hp : (L.split M slab above).Passes S next ⟨f, hf⟩ ⟨g, hg⟩)
    (ht : (L.refined M).Touches c₁ g) : L.IsEnteredSquare M slab above S next c₁ g := by
  obtain ⟨hf', t₀, t₁, e₀, he, hpath⟩ := h
  exact ⟨hg, t₀, t₁, e₀, he, ReflTransGen.tail hpath ⟨hp, ht⟩⟩

/-- An entry is entered. -/
theorem IsEnteredSquare.of_isEntry {t : (L.refined M).squares}
    (h : (L.refined M).IsEntry S next c₁ t) :
    L.IsEnteredSquare M slab above S next c₁ (t : Square) :=
  ⟨mem_split_of_mem t.2, t, _, rfl, h, .refl⟩

/-- A square of a sampled layout has one side in an open region. -/
theorem IsSampledAt.not_sameRegion_not {L : Layout} (h : L.IsSampledAt K S next) {c : Vertex}
    (hc : c ∉ K) {s : Square} (hs : s ∈ L.squares) {up : Bool}
    (hup : SameRegion L.sheets c (s.cubeOn up)) : ¬SameRegion L.sheets c (s.cubeOn !up) := by
  intro hnot
  obtain ⟨u, hu⟩ := h.side ⟨s, hs⟩
  rcases Bool.eq_or_eq_not u up with rfl | rfl
  exacts [hc (h.regions _ _ hup.symm hu), hc (h.regions _ _ hnot.symm hu)]

/-- Where two squares are opposite and no other is, the edge is off the curve. -/
theorem IsSampledAt.curveChain_eq_zero {L : Layout} (h : L.IsSampledAt K S next)
    {s t : L.squares} {u v : Vertex} (hs : L.edgeValue s u v ≠ 0)
    (ht : L.edgeValue t u v = -L.edgeValue s u v) : curveChain S next u v = 0 := by
  by_contra hc
  obtain ⟨t₀, t₁, -, -, e₀, e₁, hall⟩ := h.knot u v hc
  rcases hall s hs with rfl | rfl <;>
    rcases hall t (ht.trans_ne (neg_ne_zero.2 hs)) with rfl | rfl <;> omega

variable (hM : 0 < M) (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
  (h : (L.refined M).IsSampledAt K S next)

include hM hslab hc₁ h

/-- **Between neighbours in a face** the second is entered with the first, and the square between
their cubes with it, where both cubes are in the slab or off it or the first sees that square
with the sign of the face. -/
theorem IsEnteredSquare.next_of_cond {s f g : Square} {up : Bool} (hs : s ∈ L.sheets)
    (hfg : IsNextSubsquare M s f g) (hup : SameRegion (L.refined M).sheets c₁ (f.cubeOn up))
    (hcond : (f.cubeOn up ∈ slab ↔ g.cubeOn up ∈ slab) ∨
      (f.cubeOn up ∉ slab ∧ g.cubeOn up ∈ slab ∧ above (f.cubeOn up) = (L.neg s == up)) ∨
      (f.cubeOn up ∈ slab ∧ g.cubeOn up ∉ slab ∧ above (g.cubeOn up) = !(L.neg s == up)))
    (hf : L.IsEnteredSquare M slab above S next c₁ f) :
    L.IsEnteredSquare M slab above S next c₁ g ∧
      (¬(f.cubeOn up ∈ slab ↔ g.cubeOn up ∈ slab) → ∃ n w, n ∉ (L.refined M).sheets ∧
        n.cubeOn w = f.cubeOn up ∧ n.cubeOn (!w) = g.cubeOn up ∧
        L.IsEnteredSquare M slab above S next c₁ n) := by
  have hsubs : IsSubsquare M s f ∧ IsSubsquare M s g := by
    obtain ⟨i, j, i', j', hi, hj, hi', hj', rfl, rfl, -⟩ := hfg
    exact ⟨(isSubsquare_iff_exists_subsquareAt hM).2 ⟨i, j, hi, hj, rfl⟩,
      (isSubsquare_iff_exists_subsquareAt hM).2 ⟨i', j', hi', hj', rfl⟩⟩
  have hupg : SameRegion (L.refined M).sheets c₁ (g.cubeOn up) := by
    refine hup.trans ((sameRegion_refined_iff hM).2 ?_)
    rw [hsubs.1.coarseCube_cubeOn hM up, hsubs.2.coarseCube_cubeOn hM up]
    exact .refl
  obtain ⟨P, a, q, b, rfl, rfl⟩ := exists_edgeSquare_of_isNextSubsquare hfg
  have hoff : ¬OnCoarse M a (sidePlane P !q) := fun hon => by
    have h₁ := ((isSubsquare_edgeSquare_iff hM s q b).1 hsubs.1).2
    have h₂ := ((isSubsquare_edgeSquare_iff hM s q (!b)).1 hsubs.2).2
    simp only [hon, decide_true, Bool.and_true] at h₁ h₂
    have := edgeSquare_injective (a₁ := (q, b)) (a₂ := (q, !b)) (h₁.symm.trans h₂)
    simp at this
  have hmem : edgeSquare P a q b ∈ (L.refined M).squares ∧
      edgeSquare P a q (!b) ∈ (L.refined M).squares :=
    ⟨(mem_refined hM _).2 ⟨s, hs, hsubs.1⟩, (mem_refined hM _).2 ⟨s, hs, hsubs.2⟩⟩
  have hneg : (L.refined M).neg (edgeSquare P a q b) = L.neg s ∧
      (L.refined M).neg (edgeSquare P a q (!b)) = L.neg s :=
    ⟨(refined_keep hM hsubs.1).1, (refined_keep hM hsubs.2).1⟩
  have hold : ∀ b', edgeSquare P a (!q) b' ∉ (L.refined M).squares :=
    edgeSquare_notMem_refined hM hoff
  have hout : ∀ b', (edgeSquare P a q b').cubeOn (!up) ∉ slab := fun b' hin => by
    have key := hslab _ hin
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    exacts [h.not_sameRegion_not hc₁ hmem.1 hup key, h.not_sameRegion_not hc₁ hmem.2 hupg key]
  have hcurve : curveChain S next a (P.normal.translate a) = 0 := by
    refine h.curveChain_eq_zero (s := ⟨_, hmem.1⟩) (t := ⟨_, hmem.2⟩) ?_ ?_
    · rw [edgeValue_edgeSquare, hneg.1]
      cases q <;> cases b <;> split <;> simp
    · rw [edgeValue_edgeSquare, edgeValue_edgeSquare, hneg.2, hneg.1]
      cases q <;> cases b <;> simp
  rw [← hneg.1] at hcond
  obtain ⟨hpass, hnew⟩ := passes_split_of_flat (slab := slab) (above := above) (S := S)
    (next := next) hmem.1 hmem.2 (hneg.2.trans hneg.1.symm) hold hout hcurve hcond
  refine ⟨hf.tail hpass ⟨up, hupg⟩, fun hne => ?_⟩
  have hcubes : (edgeSquare P a (!q) (!up)).cubeOn (!b) = (edgeSquare P a q b).cubeOn up ∧
      (edgeSquare P a (!q) (!up)).cubeOn b = (edgeSquare P a q !b).cubeOn up := by
    simp only [Detection.cubeOn_edgeSquare]
    cases q <;> cases b <;> simp
  have hn : edgeSquare P a (!q) (!up) ∈ (L.split M slab above).squares :=
    mem_split.2 (.inr (by
      rw [Ne, decide_eq_decide]
      obtain ⟨e₁, e₂⟩ := hcubes
      cases b <;> simp only [Bool.not_false, Bool.not_true] at e₁ e₂ <;> rw [e₁, e₂]
      exacts [hne, fun hiff => hne hiff.symm]))
  exact ⟨_, !b, hold _, hcubes.1, by rw [Bool.not_not]; exact hcubes.2,
    hf.tail (hnew hn) ⟨!b, by rw [hcubes.1]; exact hup⟩⟩

variable (hcol : (L.refined M).IsCollaredAt S next c₁)
  (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
    SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
      ¬IsExposed (L.refined M).sheets v a p →
        (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))

omit hslab hM hc₁ in
include hcol in
/-- **At a subedge between faces of both signs** both are entered. -/
theorem IsEnteredSquare.of_suture {s t : (L.refined M).squares} {u v : Vertex} (hne : s ≠ t)
    (hs : (L.refined M).edgeValue s u v ≠ 0)
    (ht : (L.refined M).edgeValue t u v = (L.refined M).edgeValue s u v)
    (hfs : (L.refined M).Faces c₁ s) :
    L.IsEnteredSquare M slab above S next c₁ (s : Square) := by
  refine .of_isEntry ?_
  by_cases hc : curveChain S next u v = 0
  · obtain ⟨r, r', -, hr, hrr, hall⟩ := h.edges u v s hc hs
    obtain ⟨x, hx⟩ : ∃ x, (L.refined M).edgeValue x u v = -(L.refined M).edgeValue s u v := by
      by_cases h₁ : (L.refined M).edgeValue r u v = -(L.refined M).edgeValue s u v
      · exact ⟨r, h₁⟩
      by_cases h₂ : (L.refined M).edgeValue r u v = (L.refined M).edgeValue s u v
      · exact ⟨r', hrr.trans (congrArg Neg.neg h₂)⟩
      exfalso
      have hoff : ∀ y, (L.refined M).edgeValue y u v = (L.refined M).edgeValue s u v →
          y ≠ r ∧ y ≠ r' := fun y hy =>
        ⟨fun e => h₂ (e ▸ hy), fun e => h₁ (by rw [e, hrr] at hy; omega)⟩
      have ht0 : (L.refined M).edgeValue t u v ≠ 0 := ht.trans_ne hs
      obtain ⟨hsr, hsr'⟩ := hoff s rfl
      obtain ⟨htr, htr'⟩ := hoff t ht
      rcases (hall s hs hsr hsr').2 t ht0 with e | e | e
      exacts [htr e, htr' e, hne e.symm]
    exact hcol.isEntry h hc hne hs ht hx hfs
  · exact ⟨hfs, .inl ⟨u, v, hc, hs⟩⟩

include hcol hline in
/-- **Across a subedge between faces of one sign** each is entered with the other. -/
theorem IsEnteredSquare.across_subedge {P : Plane} {a : Vertex}
    (hon : ∀ q, OnCoarse M a (sidePlane P q)) {s t : (L.refined M).squares}
    (hs : (L.refined M).edgeValue s a (P.normal.translate a) ≠ 0)
    (ht : (L.refined M).edgeValue t a (P.normal.translate a) =
      -(L.refined M).edgeValue s a (P.normal.translate a))
    (hfs : (L.refined M).Faces c₁ s) (hft : (L.refined M).Faces c₁ t)
    (hent : L.IsEnteredSquare M slab above S next c₁ (s : Square)) :
    L.IsEnteredSquare M slab above S next c₁ (t : Square) := by
  set L' := L.split M slab above
  set v := P.normal.translate a
  have hkey : ∀ x : (L.refined M).squares,
      L'.edgeValue ⟨x, mem_split_of_mem x.2⟩ a v = (L.refined M).edgeValue x a v := fun x => by
    have hneg : L'.neg (x : Square) = (L.refined M).neg x := split_neg_of_mem x.2
    simp [edgeValue, Detection.edgeSign, orientation, hneg]
  have hold : ∀ x : L'.squares, L'.edgeValue x a v ≠ 0 → (x : Square) ∈ (L.refined M).squares := by
    intro x hx
    by_contra hn
    obtain ⟨qn, bn, en⟩ := Detection.exists_edgeSquare (right_ne_zero_of_mul hx)
    obtain ⟨qt, bt, et⟩ := Detection.exists_edgeSquare (right_ne_zero_of_mul hs)
    exact (exists_plane_of_old hM hslab hc₁ h hline (P := P) (a := a) (qn := qn) (bn := bn)
      (qt := qt) (bt := bt) (above := above) (en.symm ▸ x.2) (en.symm ▸ hn)
      (et.symm ▸ s.2)).2.2.1 (hon qn)
  refine hent.tail (hf := mem_split_of_mem s.2) (hg := mem_split_of_mem t.2)
    (passes_of_pair (h.curveChain_eq_zero hs ht) ((hkey s).trans_ne hs) ?_ fun x hx => ?_) hft
  · rw [hkey, hkey, ht]
  rw [hkey] at hx
  have hxm := hold x (hx.trans_ne hs)
  by_contra hne
  push Not at hne
  have hxv : (L.refined M).edgeValue ⟨x, hxm⟩ a v = (L.refined M).edgeValue s a v :=
    (hkey ⟨x, hxm⟩).symm.trans hx
  have := hcol.noCorner a v s t ⟨x, hxm⟩ (h.curveChain_eq_zero hs ht)
    (fun e => hne.1 (Subtype.ext (congrArg Subtype.val e :)))
    (fun e => hne.2 (Subtype.ext (congrArg Subtype.val e :))) (hxv.trans_ne hs) hs
    (ht.trans_ne (neg_ne_zero.2 hs)) hfs hft
  omega

end FloerLinks.Lattice.Layout
