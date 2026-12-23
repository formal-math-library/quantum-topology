/-
Lemmas only: splitting acute sheets along sampled colours.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Sector
import Canon.Lemmas.FloerLinks.Detection.Sampling.Unate

/-!
# Tame colourings at a vertex

At a vertex of old sheets the cubes are coloured, say by the side of a sampled function, and the
squares between neighbours of different colours become new sheets.  The colouring is *tame* if in
each old sector and on each axis each colour reaches old sheets and the other colours from one
side only.  Then the new sheets are acute and each colour of an old sector is one new sector.

A sampled set of cubes that is unate at the vertex gives a tame colouring, as soon as it does not
change across an axis in a sector that reaches old sheets on that axis.

## Main results

* `FloerLinks.Lattice.IsTameColouring.isAcuteAt`: tame splits keep acuteness.
* `FloerLinks.Lattice.IsTameColouring.sameSector_iff`: the new sectors.
* `FloerLinks.Lattice.isTameColouring_of_isUnateAt`: the criterion from sampling.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

variable {α : Type*} {sheets sheets' : Set Square} {v : Vertex} {colour : Octant → α}
  {o o' : Octant}

/-- In each sector and on each axis each colour has a side beyond which it neither reaches a
sheet nor changes. -/
def IsTameColouring (sheets : Set Square) (v : Vertex) (colour : Octant → α) : Prop :=
  ∀ o p, ∃ t : Bool, ∀ a, SameSector sheets v o a → colour a = colour o → a.side p ≠ t →
    ¬IsExposed sheets v a p ∧ colour (a.flip p) = colour a

namespace IsTameColouring

variable (h : IsTameColouring sheets v colour)

include h

/-- **A tame split keeps the sheets acute.** -/
theorem isAcuteAt (hsplit : IsSplitAt sheets sheets' v colour) : IsAcuteAt sheets' v := by
  refine isAcuteAt_split hsplit fun o => ?_
  choose d hd using h o
  refine ⟨d, fun a p hs hc ha => ?_⟩
  by_contra hne
  obtain ⟨he, hsame⟩ := hd p a hs hc hne
  exact ha.elim he fun hch => hch hsame

/-- A move towards the side of a colour stays in the new sector. -/
theorem exists_move (hsplit : IsSplitAt sheets sheets' v colour) (o : Octant) (p : Plane) :
    ∃ t : Bool, ∀ a, SameSector sheets v o a → colour a = colour o →
      ∃ b, b.side p = t ∧ (∀ q, q ≠ p → b.side q = a.side q) ∧ SameSector sheets v o b ∧
        colour b = colour o ∧ SameSector sheets' v a b := by
  obtain ⟨t, ht⟩ := h o p
  refine ⟨t, fun a hs hc => ?_⟩
  by_cases hat : a.side p = t
  · exact ⟨a, hat, fun _ _ => rfl, hs, hc, .refl⟩
  obtain ⟨he, hsame⟩ := ht a hs hc hat
  refine ⟨a.flip p, ?_, fun q hq => a.side_flip_of_ne hq, hs.trans (SameSector.flip he),
    hsame.trans hc, SameSector.flip ?_⟩
  · rw [Octant.side_flip_self]
    cases hb : a.side p <;> cases t <;> simp_all
  · rw [hsplit]
    exact not_or.2 ⟨he, fun hne => hne hsame⟩

/-- **Each colour of a sector is one sector of the split sheets.** -/
theorem sameSector_iff (hsplit : IsSplitAt sheets sheets' v colour) :
    SameSector sheets' v o o' ↔ SameSector sheets v o o' ∧ colour o' = colour o := by
  refine ⟨hsplit.sameSector, fun ⟨hs, hc⟩ => ?_⟩
  obtain ⟨t₁, h₁⟩ := h.exists_move hsplit o .yz
  obtain ⟨t₂, h₂⟩ := h.exists_move hsplit o .xz
  obtain ⟨t₃, h₃⟩ := h.exists_move hsplit o .xy
  have main : ∀ a, SameSector sheets v o a → colour a = colour o →
      SameSector sheets' v a (t₁, t₂, t₃) := by
    intro a ha hac
    obtain ⟨b, hb, -, hbs, hbc, rb⟩ := h₁ a ha hac
    obtain ⟨c, hc', hc'', hcs, hcc, rc⟩ := h₂ b hbs hbc
    obtain ⟨d, hd, hd', -, -, rd⟩ := h₃ c hcs hcc
    have e : d = (t₁, t₂, t₃) := Octant.ext_side fun p => by
      cases p
      · exact hd
      · exact (hd' _ (by decide)).trans hc'
      · exact (hd' _ (by decide)).trans ((hc'' _ (by decide)).trans hb)
    exact e ▸ (rb.trans rc).trans rd
  exact (main o .refl rfl).trans (main o' hs hc).symm

/-- A colour that meets another one in its sector reaches a new sheet. -/
theorem exists_isExposed (hsplit : IsSplitAt sheets sheets' v colour)
    (hs : SameSector sheets v o o') (hne : colour o' ≠ colour o) :
    ∃ a p, SameSector sheets' v o a ∧ ¬IsExposed sheets v a p ∧ IsExposed sheets' v a p ∧
      colour (a.flip p) ≠ colour o := by
  suffices ∀ b, SameSector sheets v o b → colour b = colour o ∨ ∃ a p, SameSector sheets' v o a ∧
      ¬IsExposed sheets v a p ∧ IsExposed sheets' v a p ∧ colour (a.flip p) ≠ colour o from
    (this o' hs).resolve_left hne
  intro b hb
  induction hb with
  | refl => exact .inl rfl
  | @tail a b ha hab ih =>
    obtain ⟨p, hp, rfl⟩ := hab
    rcases ih with ih | ih
    · by_cases hc : colour (a.flip p) = colour o
      · exact .inl hc
      · exact .inr ⟨a, p, (h.sameSector_iff hsplit).2 ⟨ha, ih⟩, hp,
          (hsplit a p).2 (.inr fun e => hc (e.trans ih)), hc⟩
    · exact .inr ih

end IsTameColouring

section Sampling

/-- The octant cubes are the cubes round the vertex. -/
theorem octantCube_eq_cubeAround (v : Vertex) (o : Octant) : octantCube v o = cubeAround v o := by
  obtain ⟨a, b, c⟩ := o
  cases a <;> cases b <;> cases c <;> simp [octantCube, cubeAround, cubeCorner]

/-- An octant cube has the vertex as a corner. -/
theorem hasCorner_octantCube (v : Vertex) (o : Octant) : HasCorner (octantCube v o) v :=
  octantCube_eq_cubeAround v o ▸ hasCorner_cubeAround v o

/-- From the lower side the neighbour across the plane is the shifted cube. -/
theorem shift_octantCube (v : Vertex) (p : Plane) (ho : o.side p = false) :
    p.shift (octantCube v o) = octantCube v (o.flip p) := by
  have e := cubeOn_octantFace v o p
  have e' := cubeOn_octantFace v (o.flip p) p
  rw [octantFace_flip, Octant.side_flip_self, ho] at e'
  rw [ho] at e
  rw [← e, ← e']
  have hpl : (octantFace v o p).plane = p := by cases p <;> rfl
  ext <;> simp [Plane.shift, Square.cubeOn, Vertex.translate, hpl]

/-- Cubes of a unate set leave it on each axis from one side only. -/
theorem side_eq_of_isUnateAt {P : Set Vertex} (hP : IsUnateAt P v) {a b : Octant} {p : Plane}
    (ha : octantCube v a ∈ P) (ha' : octantCube v (a.flip p) ∉ P) (hb : octantCube v b ∈ P)
    (hb' : octantCube v (b.flip p) ∉ P) : a.side p = b.side p := by
  suffices key : ∀ {a b : Octant}, a.side p = false → b.side p = true → octantCube v a ∈ P →
      octantCube v (a.flip p) ∉ P → octantCube v b ∈ P → octantCube v (b.flip p) ∉ P → False by
    cases h₁ : a.side p <;> cases h₂ : b.side p <;> first
      | rfl
      | exact (key h₁ h₂ ha ha' hb hb').elim
      | exact (key h₂ h₁ hb hb' ha ha').elim
  intro a b h₁ h₂ ha ha' hb hb'
  have hb'' : p.shift (octantCube v (b.flip p)) = octantCube v b := by
    rw [shift_octantCube v p (by rw [Octant.side_flip_self, h₂]; rfl), Octant.flip_flip]
  refine hP p (octantCube v a) (octantCube v (b.flip p)) (hasCorner_octantCube v a) ?_
    (hasCorner_octantCube v _) ?_ ha ?_ hb' ?_
  · rw [shift_octantCube v p h₁]; exact hasCorner_octantCube v _
  · rw [hb'']; exact hasCorner_octantCube v _
  · rw [shift_octantCube v p h₁]; exact ha'
  · rw [hb'']; exact hb

open Classical in
/-- **Sampling gives tame colourings.**  In each sector the colour is that of a set of cubes,
unate at the vertex, which does not change across an axis on which the sector reaches sheets. -/
theorem isTameColouring_of_isUnateAt (ha : IsAcuteAt sheets v) {colour : Octant → Bool}
    (hP : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧
      ∀ a, SameSector sheets v o a → (colour a = true ↔ octantCube v a ∈ P))
    (hconst : ∀ o p, IsExposed sheets v o p → ∀ a, SameSector sheets v o a →
      ¬IsExposed sheets v a p → colour (a.flip p) = colour a) :
    IsTameColouring sheets v colour := by
  intro o p
  by_cases he : ∃ a, SameSector sheets v o a ∧ IsExposed sheets v a p
  · obtain ⟨b, hb, heb⟩ := he
    refine ⟨b.side p, fun a hs _ hne => ?_⟩
    have hn : ¬IsExposed sheets v a p := fun h => hne (ha a b p (hs.symm.trans hb) h heb)
    exact ⟨hn, hconst b p heb a (hb.symm.trans hs) hn⟩
  obtain ⟨P, hPu, hPc⟩ := hP o
  have hn : ∀ a, SameSector sheets v o a → ¬IsExposed sheets v a p := fun a hs h => he ⟨a, hs, h⟩
  obtain ⟨Q, hQu, hQc⟩ : ∃ Q : Set Vertex, IsUnateAt Q v ∧
      ∀ a, SameSector sheets v o a → (colour a = colour o ↔ octantCube v a ∈ Q) := by
    cases hc : colour o with
    | true => exact ⟨P, hPu, fun a hs => hPc a hs⟩
    | false =>
      refine ⟨Pᶜ, hPu.compl, fun a hs => ?_⟩
      rw [Set.mem_compl_iff, ← hPc a hs]
      cases colour a <;> simp
  by_cases hch : ∃ b, SameSector sheets v o b ∧ colour b = colour o ∧ colour (b.flip p) ≠ colour o
  · obtain ⟨b, hb, hbc, hbp⟩ := hch
    refine ⟨b.side p, fun a hs hac hne => ⟨hn a hs, ?_⟩⟩
    by_contra hfl
    have hs' := hs.trans (SameSector.flip (hn a hs))
    have hb' := hb.trans (SameSector.flip (hn b hb))
    exact hne (side_eq_of_isUnateAt hQu ((hQc a hs).1 hac)
      (fun h => hfl (((hQc _ hs').2 h).trans hac.symm)) ((hQc b hb).1 hbc)
      (fun h => hbp ((hQc _ hb').2 h)))
  · refine ⟨true, fun a hs hac _ => ⟨hn a hs, ?_⟩⟩
    by_contra hfl
    exact hch ⟨a, hs, hac, fun h => hfl (h.trans hac.symm)⟩

end Sampling

end FloerLinks.Lattice
