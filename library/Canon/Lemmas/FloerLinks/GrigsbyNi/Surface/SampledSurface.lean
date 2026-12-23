/-
Lemmas only: the first level of a sampled chain is a surface of squares.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.BothSigns
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinalSectors
import Canon.Lemmas.FloerLinks.Detection.Tongue.Layered
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.LevelSurface

/-!
# The first level of a sampled chain

At an edge of the first level of a sampled chain there are two squares of opposite signs, or one
on the curve.  A loop of them at a vertex that leaves out another square of the level is the link of
an octant or of two neighbouring octants, in which some sector sees one sign.  So there is none at a
vertex of the curve, and off the curve there are not two.

## Main results

* `FloerLinks.GrigsbyNi.isLevelSurface_of_isSampledChain`
* `FloerLinks.GrigsbyNi.isLevelSurface_of_path`: so pushes from a sampled chain end in one.
-/

open Grid.Cubical

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection
open FloerLinks.Lattice (octantFace IsExposed SameSector)

/-- The third plane. -/
def thirdPlane : Plane → Plane → Plane
  | .xy, .xz => .yz
  | .xz, .xy => .yz
  | .xy, .yz => .xz
  | .yz, .xy => .xz
  | _, _ => .xy

/-- The third plane differs from two different ones and turns them oppositely. -/
theorem thirdPlane_ne : ∀ {p q : Plane}, p ≠ q → p ≠ thirdPlane p q ∧ q ≠ thirdPlane p q ∧
    planeTurn (thirdPlane p q) q = -planeTurn (thirdPlane p q) p := by
  intro p q
  cases p <;> cases q <;> decide

/-- There are only three planes. -/
theorem eq_of_ne_ne : ∀ {a b c p : Plane}, a ≠ b → a ≠ c → b ≠ c → p = a ∨ p = b ∨ p = c := by
  intro a b c p
  cases a <;> cases b <;> cases c <;> cases p <;> decide

/-- The opposite octant. -/
def opposite (o : Lattice.Octant) : Lattice.Octant := (!o.1, !o.2.1, !o.2.2)

/-- The opposite octant lies on the other side of every plane. -/
theorem side_opposite (o : Lattice.Octant) (p : Plane) : (opposite o).side p = !o.side p := by
  cases p <;> rfl

/-- A face is given by the two sides in its plane. -/
theorem octantFace_eq_iff {v : Vertex} {a b : Lattice.Octant} {p : Plane} :
    octantFace v a p = octantFace v b p ↔ ∀ r, r ≠ p → a.side r = b.side r := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  constructor
  · intro h r hr
    cases p <;> cases r <;>
      simp [octantFace, Vertex.ext_iff, Lattice.Octant.side] at h hr ⊢ <;>
      revert h <;> cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
        simp
  · intro h
    have h₁ := h .xy
    have h₂ := h .xz
    have h₃ := h .yz
    cases p <;> simp [Lattice.Octant.side] at h₁ h₂ h₃ <;> subst_vars <;> rfl

variable {ι : Type*} {sq : ι → Square} {a : TongueState ι} {v : Vertex} {B : Finset ι}

/-- The squares hold a loop at the vertex: none has a side there of its own, and two at one side
are the only ones of the level there and run opposite. -/
def IsLoopAt (sq : ι → Square) (a : TongueState ι) (v : Vertex) (B : Finset ι) : Prop :=
  (∀ t ∈ B, a.lev t = 0 ∧ v ∈ squareVertices (sq t)) ∧
    ∀ t ∈ B, ∀ w, (sq t).boundary v w ≠ 0 → ∃ r ∈ B, r ≠ t ∧ (sq r).boundary v w ≠ 0 ∧
      edgeSign sq a.τ r v w = -edgeSign sq a.τ t v w ∧
        ∀ e, a.lev e = 0 → (sq e).boundary v w ≠ 0 → e = t ∨ e = r

/-- Every square at a vertex is a face of an octant there. -/
theorem exists_eq_octantFace {t : ι} (h : v ∈ squareVertices (sq t)) :
    ∃ o : Lattice.Octant, sq t = octantFace v o (sq t).plane :=
  let ⟨o, ho, _⟩ := exists_octantFace_eq (mem_squareVertices.1 h) true
  ⟨o, ho.symm⟩

/-- A face has a side on each axis in its plane. -/
theorem boundary_face_ne_zero {t : ι} {o : Lattice.Octant} {p r : Plane}
    (ht : sq t = octantFace v o p) (hr : p ≠ r) :
    (sq t).boundary v (axisStep v r (o.side r)) ≠ 0 := by
  rw [ht]
  rcases boundary_octantFace_units (v := v) hr o with h | h <;> rw [h] <;> norm_num

/-- A square that is no member of a loop shares no side at the vertex with a member. -/
theorem IsLoopAt.side_ne (hB : IsLoopAt sq a v B) {x t : ι} (hx : a.lev x = 0) (hxB : x ∉ B)
    (htB : t ∈ B) {o o' : Lattice.Octant} {p q r : Plane} (hxf : sq x = octantFace v o p)
    (htf : sq t = octantFace v o' q) (hp : p ≠ r) (hq : q ≠ r) : o'.side r ≠ o.side r := by
  intro he
  obtain ⟨s, hs, -, -, -, hall⟩ := hB.2 t htB _ (boundary_face_ne_zero htf hq)
  rcases hall x hx (he ▸ boundary_face_ne_zero hxf hp) with e | e
  · exact hxB (e ▸ htB)
  · exact hxB (e ▸ hs)

/-- The two members at a side see the same side of the surface. -/
theorem IsLoopAt.view_eq (hsq : Function.Injective sq) (hB : IsLoopAt sq a v B) {t s : ι}
    (ht : t ∈ B) (hs : s ∈ B) {o o' : Lattice.Octant} {p q r : Plane} (hp : p ≠ r) (hq : q ≠ r)
    (htf : sq t = octantFace v o p) (hsf : sq s = octantFace v o' q) (hr : o.side r = o'.side r)
    (hne : octantFace v o p ≠ octantFace v o' q)
    (hturn : octantOrientation o' * planeTurn r q = -(octantOrientation o * planeTurn r p)) :
    (o.side p == (sq t).negSide (a.τ t)) = (o'.side q == (sq s).negSide (a.τ s)) := by
  obtain ⟨e, -, -, -, hopp, hall⟩ := hB.2 t ht _ (boundary_face_ne_zero htf hp)
  obtain rfl : s = e := (hall s (hB.1 s hs).1 (hr ▸ boundary_face_ne_zero hsf hq)).resolve_left
    fun h => hne (by rw [← htf, ← hsf, h])
  rw [side_beq_negSide hp htf, side_beq_negSide hq hsf, ← hr, hopp, mul_assoc, mul_assoc, hturn,
    neg_mul_neg]

/-- A loop that has two faces of an octant at an axis of a third plane that it also has sees one
side of the surface in all three. -/
theorem IsLoopAt.seesOneSign_of_triangle (hsq : Function.Injective sq) (hB : IsLoopAt sq a v B)
    {o : Lattice.Octant} (h : ∀ p, ∃ t ∈ B, sq t = octantFace v o p) :
    SeesOneSign sq a.τ v o ∧ ∀ o', SameSector (Set.range sq) v o o' → o' = o := by
  have hsec : ∀ o', SameSector (Set.range sq) v o o' → o' = o := fun o' ho' => by
    induction ho' with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      obtain ⟨p, hp, -⟩ := hstep
      obtain ⟨t, -, ht⟩ := h p
      exact absurd ⟨t, ht⟩ hp
  choose T hTB hT using h
  have hv : ∀ p q, (o.side p == (sq (T p)).negSide (a.τ (T p))) =
      (o.side q == (sq (T q)).negSide (a.τ (T q))) := fun p q => by
    rcases eq_or_ne p q with rfl | hpq
    · rfl
    obtain ⟨h₁, h₂, h₃⟩ := thirdPlane_ne hpq
    refine hB.view_eq hsq (hTB p) (hTB q) h₁ h₂ (hT p) (hT q) rfl
      (fun e => hpq (by simpa [Lattice.plane_octantFace] using congrArg Square.plane e)) ?_
    rw [h₃]
    ring
  refine ⟨⟨o.side .xy == (sq (T .xy)).negSide (a.τ (T .xy)), fun o' p t ho' ht => ?_⟩, hsec⟩
  obtain rfl := hsec o' ho'
  obtain rfl : t = T p := hsq (ht.trans (hT p).symm)
  exact hv p .xy

/-- **A loop beside another square of the level is a triangle or gives a sector of one sign**: the
triangle at an octant, or a loop round two neighbouring ones. -/
theorem IsLoopAt.classify (hsq : Function.Injective sq) (hB : IsLoopAt sq a v B) (hne : B.Nonempty)
    {x : ι} (hx : a.lev x = 0) (hxB : x ∉ B) {o₀ : Lattice.Octant} {p₀ : Plane}
    (hxf : sq x = octantFace v o₀ p₀) :
    (∃ o, ∀ p, ∃ t ∈ B, sq t = octantFace v o p) ∨
      ((∀ q, q ≠ p₀ → ∀ ε, ∃ t ∈ B, ∃ o', sq t = octantFace v o' q ∧ o'.side p₀ = ε ∧
          ∀ r, r ≠ q → r ≠ p₀ → o'.side r ≠ o₀.side r) ∧
        ∃ o p, IsExposed (Set.range sq) v o p ∧ SeesOneSign sq a.τ v o) := by
  classical
  set o := (opposite o₀).flip p₀ with ho
  have hopp : ∀ r, r ≠ p₀ → o.side r ≠ o₀.side r := fun r hr => by
    rw [ho, Lattice.Octant.side_flip_of_ne _ hr, side_opposite]
    cases o₀.side r <;> simp
  have hflip : ∀ r, r ≠ p₀ → (o.flip p₀).side r = o.side r := fun r hr =>
    Lattice.Octant.side_flip_of_ne _ hr
  -- every member is a face of one of the two octants
  have hcover : ∀ t ∈ B, (sq t = octantFace v o p₀) ∨ ∃ q, q ≠ p₀ ∧
      (sq t = octantFace v o q ∨ sq t = octantFace v (o.flip p₀) q) := fun t ht => by
    obtain ⟨a', ha'⟩ := exists_eq_octantFace (hB.1 t ht).2
    set q := (sq t).plane
    have hside : ∀ r, r ≠ q → r ≠ p₀ → a'.side r = o.side r := fun r h₁ h₂ => by
      have h₃ := hB.side_ne hx hxB ht hxf ha' (Ne.symm h₂) (Ne.symm h₁)
      have h₄ := hopp r h₂
      revert h₃ h₄
      cases a'.side r <;> cases o.side r <;> cases o₀.side r <;> decide
    rcases eq_or_ne q p₀ with hq | hq
    · exact .inl (ha'.trans (by rw [hq]; exact octantFace_eq_iff.2 fun r h => hside r (hq ▸ h) h))
    refine .inr ⟨q, hq, ?_⟩
    by_cases hp : a'.side p₀ = o.side p₀
    · refine .inl (ha'.trans (octantFace_eq_iff.2 fun r hr => ?_))
      rcases eq_or_ne r p₀ with rfl | hr'
      exacts [hp, hside r hr hr']
    · refine .inr (ha'.trans (octantFace_eq_iff.2 fun r hr => ?_))
      rcases eq_or_ne r p₀ with rfl | hr'
      · rw [Lattice.Octant.side_flip_self]
        revert hp
        cases a'.side r <;> cases o.side r <;> decide
      · rw [hflip r hr', hside r hr hr']
  obtain ⟨q₁, q₂, h₁, h₂, h12⟩ : ∃ q₁ q₂ : Plane, q₁ ≠ p₀ ∧ q₂ ≠ p₀ ∧ q₁ ≠ q₂ := by
    cases p₀
    exacts [⟨.xz, .yz, by decide⟩, ⟨.xy, .yz, by decide⟩, ⟨.xy, .xz, by decide⟩]
  have hplanes : ∀ p, p = p₀ ∨ p = q₁ ∨ p = q₂ := fun p => eq_of_ne_ne h₁.symm h₂.symm h12
  have hdist : ∀ {a b : Lattice.Octant} {p q : Plane}, p ≠ q →
      octantFace v a p ≠ octantFace v b q := fun h e =>
    h (by simpa [Lattice.plane_octantFace] using congrArg Square.plane e)
  let In : Lattice.Octant → Plane → Prop := fun b q => ∃ t ∈ B, sq t = octantFace v b q
  -- the partner of a member at a side
  have hpartner : ∀ {b : Lattice.Octant} {q r : Plane}, In b q → q ≠ r → ∃ b' q', In b' q' ∧
      q' ≠ r ∧ b'.side r = b.side r ∧ octantFace v b' q' ≠ octantFace v b q ∧
        ((q' = p₀ ∧ b' = o) ∨ (q' ≠ p₀ ∧ (b' = o ∨ b' = o.flip p₀))) := by
    rintro b q r ⟨t, ht, htf⟩ hqr
    obtain ⟨e, he, het, heb, -, -⟩ := hB.2 t ht _ (boundary_face_ne_zero htf hqr)
    obtain ⟨b'', hb'', hbp, hbe⟩ := exists_face_of_boundary_ne_zero heb
    have hne' : octantFace v b'' (sq e).plane ≠ octantFace v b q := fun h =>
      het (hsq (hbe.trans (h.trans htf.symm)))
    have key : ∀ b' q', sq e = octantFace v b' q' →
        In b' q' ∧ q' ≠ r ∧ b'.side r = b.side r ∧ octantFace v b' q' ≠ octantFace v b q := by
      intro b' q' h
      have hpl : (sq e).plane = q' := by rw [h, Lattice.plane_octantFace]
      rw [hpl] at hbp hbe hne'
      have hf : octantFace v b' q' = octantFace v b'' q' := h.symm.trans hbe
      exact ⟨⟨e, he, h⟩, hbp, (octantFace_eq_iff.1 hf r hbp.symm).trans hb'', hf ▸ hne'⟩
    rcases hcover e he with h | ⟨q', hq', h | h⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := key _ _ h
      exact ⟨_, _, k₁, k₂, k₃, k₄, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := key _ _ h
      exact ⟨_, _, k₁, k₂, k₃, k₄, .inr ⟨hq', .inl rfl⟩⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := key _ _ h
      exact ⟨_, _, k₁, k₂, k₃, k₄, .inr ⟨hq', .inr rfl⟩⟩
  -- at the axis of the square outside the loop both faces of an octant or none
  have hside₀ : (o.flip p₀).side p₀ ≠ o.side p₀ := by
    rw [Lattice.Octant.side_flip_self]
    cases o.side p₀ <;> simp
  have hpair : ∀ b, (b = o ∨ b = o.flip p₀) → ∀ q q', q ≠ p₀ → q' ≠ p₀ → In b q → In b q' := by
    intro b hb q q' hq hq' hin
    obtain ⟨b', q'', hin', hqr, hs, hne', hcase⟩ := hpartner hin hq
    rcases hcase with ⟨h, -⟩ | ⟨hq'', hb'⟩
    · exact absurd h hqr
    have hbb : b' = b := by
      rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        first | rfl | exact absurd hs hside₀ | exact absurd hs.symm hside₀
    subst hbb
    rcases eq_or_ne q q' with rfl | hqq
    · exact hin
    have : q'' = q' := by
      have hne'' : q'' ≠ q := fun e => hne' (by rw [e])
      revert hq hq' hqq hq'' hne''
      cases p₀ <;> cases q <;> cases q' <;> cases q'' <;> decide
    exact this ▸ hin'
  -- the middle face
  have hmid : In o p₀ → ∀ q, q ≠ p₀ → In o q ∨ In (o.flip p₀) q := by
    intro hin q hq
    obtain ⟨hp₀r, hqr, -⟩ := thirdPlane_ne (Ne.symm hq)
    obtain ⟨b', q', hin', hq'r, hs, hne', hcase⟩ := hpartner hin hp₀r
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hq', hb'⟩
    · exact absurd rfl hne'
    obtain rfl : q' = q := (eq_of_ne_ne (Ne.symm hq) hp₀r hqr (p := q')).elim
      (fun e => absurd e hq') fun e => e.resolve_right hq'r
    rcases hb' with rfl | rfl
    exacts [.inl hin', .inr hin']
  have hsome : ∀ q, q ≠ p₀ → In o q ∨ In (o.flip p₀) q := by
    obtain ⟨t, ht⟩ := hne
    rcases hcover t ht with h | ⟨q, hq, h | h⟩
    · exact hmid ⟨t, ht, h⟩
    · exact fun q' hq' => .inl (hpair o (.inl rfl) q q' hq hq' ⟨t, ht, h⟩)
    · exact fun q' hq' => .inr (hpair _ (.inr rfl) q q' hq hq' ⟨t, ht, h⟩)
  by_cases hboth : In o q₁ ∧ In (o.flip p₀) q₁
  swap
  · -- one octant: the middle face closes the triangle
    have tri : ∀ b, (b = o ∨ b = o.flip p₀) → In b q₁ →
        ∀ p, ∃ t ∈ B, sq t = octantFace v b p := by
      intro b hb hin p
      rcases hplanes p with rfl | rfl | rfl
      · obtain ⟨hq₁r, hp₀r, -⟩ := thirdPlane_ne h₁
        set r := thirdPlane q₁ p with hr
        obtain ⟨b', q', hin', hq'r, hs, hne', hcase⟩ := hpartner hin hq₁r
        have hm : In o p := by
          rcases hcase with ⟨rfl, rfl⟩ | ⟨hq', hb'⟩
          · exact hin'
          obtain rfl : q' = q₁ := (eq_of_ne_ne h₁ hq₁r hp₀r (p := q')).elim id
            fun e => e.elim (fun e => absurd e hq') fun e => absurd e hq'r
          refine absurd ?_ hboth
          rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
          exacts [absurd rfl hne', ⟨hin, hin'⟩, ⟨hin', hin⟩, absurd rfl hne']
        obtain ⟨t, ht, hte⟩ := hm
        refine ⟨t, ht, ?_⟩
        rcases hb with rfl | rfl
        exacts [hte, hte.trans (Lattice.octantFace_flip v o p).symm]
      · exact hin
      · exact hpair b hb q₁ _ h₁ h₂ hin
    rcases hsome q₁ h₁ with h | h
    · exact .inl ⟨o, tri o (.inl rfl) h⟩
    · exact .inl ⟨o.flip p₀, tri _ (.inr rfl) h⟩
  -- the loop round both octants
  have hall : ∀ b, (b = o ∨ b = o.flip p₀) → ∀ q, q ≠ p₀ → In b q := fun b hb q hq =>
    hpair b hb q₁ q h₁ hq (by rcases hb with rfl | rfl <;> [exact hboth.1; exact hboth.2])
  refine .inr ⟨fun q hq ε => ?_, ?_⟩
  · obtain ⟨b, hb, hbε⟩ : ∃ b, (b = o ∨ b = o.flip p₀) ∧ b.side p₀ = ε := by
      by_cases h : o.side p₀ = ε
      · exact ⟨o, .inl rfl, h⟩
      · refine ⟨o.flip p₀, .inr rfl, ?_⟩
        rw [Lattice.Octant.side_flip_self]
        revert h
        cases o.side p₀ <;> cases ε <;> decide
    obtain ⟨t, ht, hte⟩ := hall b hb q hq
    refine ⟨t, ht, b, hte, hbε, fun r _ hr => ?_⟩
    rcases hb with rfl | rfl
    exacts [hopp r hr, by rw [hflip r hr]; exact hopp r hr]
  have ho' : ∀ b, (b = o ∨ b = o.flip p₀) → ∀ q, q ≠ p₀ → IsExposed (Set.range sq) v b q :=
    fun b hb q hq => let ⟨t, _, hte⟩ := hall b hb q hq; ⟨t, hte⟩
  obtain ⟨t₁, ht₁B, ht₁⟩ := hall o (.inl rfl) q₁ h₁
  set β := (o.side q₁ == (sq t₁).negSide (a.τ t₁))
  have hview : ∀ b, (b = o ∨ b = o.flip p₀) → ∀ q, q ≠ p₀ → ∀ t, sq t = octantFace v b q →
      (b.side q == (sq t).negSide (a.τ t)) = β := by
    have hmem : ∀ {b q t}, (b = o ∨ b = o.flip p₀) → q ≠ p₀ → sq t = octantFace v b q → t ∈ B :=
      fun {b q t} hb hq ht => let ⟨s, hs, hse⟩ := hall b hb q hq; hsq (ht.trans hse.symm) ▸ hs
    have hsame : ∀ {b q q' t t'}, (b = o ∨ b = o.flip p₀) → q ≠ p₀ → q' ≠ p₀ →
        sq t = octantFace v b q → sq t' = octantFace v b q' →
        (b.side q == (sq t).negSide (a.τ t)) = (b.side q' == (sq t').negSide (a.τ t')) := by
      intro b q q' t t' hb hq hq' ht ht'
      rcases eq_or_ne q q' with rfl | hqq
      · rw [hsq (ht.trans ht'.symm)]
      obtain ⟨k₁, k₂, k₃⟩ := thirdPlane_ne hqq
      exact hB.view_eq hsq (hmem hb hq ht) (hmem hb hq' ht') k₁ k₂ ht ht' rfl (hdist hqq)
        (by rw [k₃]; ring)
    rintro b hb q hq t ht
    rcases hb with rfl | rfl
    · exact hsame (.inl rfl) hq h₁ ht ht₁
    obtain ⟨t', ht'B, ht'⟩ := hall _ (.inr rfl) q₁ h₁
    refine (hsame (.inr rfl) hq h₁ ht ht').trans ?_
    obtain ⟨hq₁r, hp₀r, -⟩ := thirdPlane_ne h₁
    refine (hB.view_eq hsq ht₁B ht'B hq₁r hq₁r ht₁ ht' (hflip _ hp₀r.symm).symm
      (fun e => ?_) ?_).symm
    · exact hside₀ (octantFace_eq_iff.1 e.symm p₀ h₁.symm)
    · rw [octantOrientation_flip]
      ring
  have hstep : ∀ b, (b = o ∨ b = o.flip p₀) → ∀ b', Lattice.IsOctantStep (Set.range sq) v b b' →
      ¬ IsExposed (Set.range sq) v o p₀ ∧ (b' = o ∨ b' = o.flip p₀) := by
    rintro b hb b' ⟨p, hp, rfl⟩
    rcases eq_or_ne p p₀ with rfl | hne
    · rcases hb with rfl | rfl
      · exact ⟨hp, .inr rfl⟩
      · exact ⟨fun h => hp (Lattice.isExposed_flip_iff.2 h), .inl (Lattice.Octant.flip_flip _ _)⟩
    · exact absurd (ho' b hb p hne) hp
  have hsector : ∀ b, (b = o ∨ b = o.flip p₀) → ∀ b', SameSector (Set.range sq) v b b' →
      (b' = o ∨ b' = o.flip p₀) ∧ (IsExposed (Set.range sq) v o p₀ → b' = b) := by
    intro b hb b' h
    induction h with
    | refl => exact ⟨hb, fun _ => rfl⟩
    | tail _ hs ih =>
      obtain ⟨h₃, h₄⟩ := hstep _ ih.1 _ hs
      exact ⟨h₄, fun h => absurd h h₃⟩
  by_cases hm : IsExposed (Set.range sq) v o p₀
  · obtain ⟨s, hs⟩ := hm
    obtain ⟨b, hb, hbs⟩ : ∃ b, (b = o ∨ b = o.flip p₀) ∧
        (b.side p₀ == (sq s).negSide (a.τ s)) = β := by
      by_cases h : (o.side p₀ == (sq s).negSide (a.τ s)) = β
      · exact ⟨o, .inl rfl, h⟩
      · refine ⟨o.flip p₀, .inr rfl, ?_⟩
        rw [Lattice.Octant.side_flip_self]
        revert h
        cases o.side p₀ <;> cases (sq s).negSide (a.τ s) <;> cases β <;> decide
    refine ⟨b, q₁, ho' b hb q₁ h₁, β, fun b' p t hbb' ht => ?_⟩
    obtain rfl := (hsector b hb b' hbb').2 ⟨s, hs⟩
    rcases eq_or_ne p p₀ with rfl | hp
    · obtain rfl : t = s := hsq (ht.trans (by
        rcases hb with rfl | rfl <;>
          [exact hs.symm; exact (Lattice.octantFace_flip _ _ _).trans hs.symm]))
      exact hbs
    · exact hview b' hb p hp t ht
  · refine ⟨o, q₁, ho' o (.inl rfl) q₁ h₁, β, fun b' p t hbb' ht => ?_⟩
    obtain ⟨hb', -⟩ := hsector o (.inl rfl) b' hbb'
    rcases eq_or_ne p p₀ with rfl | hp
    · refine absurd ?_ hm
      rcases hb' with rfl | rfl
      exacts [⟨t, ht⟩, Lattice.isExposed_flip_iff.1 ⟨t, ht⟩]
    · exact hview b' hb' p hp t ht

variable [Fintype ι] {lo hi : Vertex}

open Classical in
/-- **The first level of a sampled chain is a surface.** -/
theorem isLevelSurface_of_isSampledChain
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) : IsLevelSurface sq a := by
  have one : ∀ x y, curveChain a.S a.next x y ≠ 0 → ∃ t, a.lev t = 0 ∧
      edgeSign sq a.τ t x y = curveChain a.S a.next x y ∧
        ∀ r, a.lev r = 0 → edgeSign sq a.τ r x y ≠ 0 → r = t := fun x y hxy => by
    obtain ⟨t₀, t₁, h₀, h₁, hs, -, hall⟩ := h.knot x y hxy
    exact ⟨t₀, h₀, hs, fun r hr hrs => (hall r hrs).resolve_right fun e => by
      rw [e, h₁] at hr; omega⟩
  have two : ∀ x y t, curveChain a.S a.next x y = 0 → a.lev t = 0 → edgeSign sq a.τ t x y ≠ 0 →
      ∃ r, r ≠ t ∧ a.lev r = 0 ∧ edgeSign sq a.τ r x y = -edgeSign sq a.τ t x y ∧
        ∀ e, a.lev e = 0 → edgeSign sq a.τ e x y ≠ 0 → e = t ∨ e = r := fun x y t hxy ht hts => by
    obtain ⟨r, r', hl, hr, hr', hrest⟩ := h.edges x y t hxy hts
    have hboth : ∀ e, a.lev e = 0 → edgeSign sq a.τ e x y ≠ 0 → e = r ∨ e = r' :=
      fun e he hes => by
        by_contra hn
        rw [not_or] at hn
        have := (hrest e hes hn.1 hn.2).1
        rw [he] at this
        omega
    rcases hboth t ht hts with rfl | rfl
    · exact ⟨r', fun e => by rw [e] at hr'; omega, hl ▸ ht, hr', hboth⟩
    · exact ⟨r, fun e => by rw [e] at hr'; omega, hl.trans ht, by rw [hr', neg_neg],
        fun e he hes => (hboth e he hes).symm⟩
  refine ⟨one, two, fun v B hB hBv hv => ?_⟩
  by_contra hfree
  push Not at hfree
  have hnz : ∀ t x y, (sq t).boundary x y ≠ 0 → edgeSign sq a.τ t x y ≠ 0 := fun t x y =>
    (edgeSign_ne_zero_iff a.τ t x y).2
  have hloop : IsLoopAt sq a v B := ⟨hBv, fun t ht w hw => by
    obtain ⟨r, hr, hrw, hrt⟩ := hfree t ht w hw
    have hz : curveChain a.S a.next v w = 0 := by
      by_contra hne
      obtain ⟨t₀, -, -, huniq⟩ := one v w hne
      exact hrt ((huniq r (hBv r hr).1 (hnz r v w hrw)).trans
        (huniq t (hBv t ht).1 (hnz t v w hw)).symm)
    obtain ⟨r', -, -, hsign, hall⟩ := two v w t hz (hBv t ht).1 (hnz t v w hw)
    obtain rfl : r = r' := (hall r (hBv r hr).1 (hnz r v w hrw)).resolve_left hrt
    exact ⟨r, hr, hrt, hrw, hsign, fun e he hew => hall e he (hnz e v w hew)⟩⟩
  by_cases hS : v ∈ a.S
  · -- on the curve: the square at the edge to the next vertex is outside the loop
    have hne : curveChain a.S a.next v (a.next v) ≠ 0 := by
      simp [curveChain, hS, h.curve.not_back v hS]
    obtain ⟨x, hx, hxs, huniq⟩ := one v _ hne
    have hxb : (sq x).boundary v (a.next v) ≠ 0 :=
      (edgeSign_ne_zero_iff a.τ x _ _).1 (hxs ▸ hne)
    have hxB : x ∉ B := fun e => by
      obtain ⟨r, hr, hrt, hrw, -, -⟩ := hloop.2 x e _ hxb
      exact hrt (huniq r (hBv r hr).1 (hnz r _ _ hrw))
    obtain ⟨o₀, hxf⟩ := exists_eq_octantFace (mem_squareVertices_of_boundary_ne_zero hxb)
    rcases hloop.classify h.injective hB hx hxB hxf with ⟨o, ho⟩ | ⟨-, o, p, hex, hsees⟩
    · obtain ⟨t, -, ht⟩ := ho .xy
      exact h.onCurve v hS o .xy ⟨t, ht⟩ (hloop.seesOneSign_of_triangle h.injective ho).1
    · exact h.onCurve v hS o p hex hsees
  -- off the curve: the other squares of the level form a second loop
  obtain ⟨x, hx, hxv, hxB⟩ := hv.resolve_left hS
  set P := Finset.univ.filter fun t => a.lev t = 0 ∧ v ∈ squareVertices (sq t) ∧ t ∉ B with hP
  have hmemP : ∀ t, t ∈ P ↔ a.lev t = 0 ∧ v ∈ squareVertices (sq t) ∧ t ∉ B := fun t => by simp [hP]
  have hloopP : IsLoopAt sq a v P :=
    ⟨fun t ht => ⟨((hmemP t).1 ht).1, ((hmemP t).1 ht).2.1⟩, fun t ht w hw => by
    obtain ⟨ht0, -, htB⟩ := (hmemP t).1 ht
    have hz : curveChain a.S a.next v w = 0 := curveChain_eq_zero_of_notMem h.curve (.inl hS)
    obtain ⟨r, hrt, hr0, hsign, hall⟩ := two v w t hz ht0 (hnz t v w hw)
    have hrw : (sq r).boundary v w ≠ 0 := (edgeSign_ne_zero_iff a.τ r v w).1
      (by rw [hsign]; exact neg_ne_zero.2 (hnz t v w hw))
    refine ⟨r, (hmemP r).2 ⟨hr0, mem_squareVertices_of_boundary_ne_zero hrw, fun hrB => ?_⟩, hrt,
      hrw, hsign, fun e he hew => hall e he (hnz e v w hew)⟩
    obtain ⟨r', hr', -, -, -, hall'⟩ := hloop.2 r hrB w hrw
    rcases hall' t ht0 hw with e | e
    · exact hrt e.symm
    · exact htB (e ▸ hr')⟩
  have hxP : x ∈ P := (hmemP x).2 ⟨hx, hxv, hxB⟩
  obtain ⟨o₀, hxf⟩ := exists_eq_octantFace hxv
  set p₀ := (sq x).plane
  rcases hloop.classify h.injective hB hx hxB hxf with ⟨o, ho⟩ | ⟨hskew, -⟩
  · -- two triangles are at opposite octants
    have hside : ∀ t ∈ P, ∀ (b : Lattice.Octant) (p r : Plane), sq t = octantFace v b p → p ≠ r →
        b.side r = (opposite o).side r := fun t ht b p r htf hpr => by
      obtain ⟨r', hr'⟩ : ∃ r', r' ≠ r := by
        cases r
        exacts [⟨.xz, by decide⟩, ⟨.xy, by decide⟩, ⟨.xy, by decide⟩]
      obtain ⟨s, hs, hsf⟩ := ho r'
      have := hloop.side_ne ((hmemP t).1 ht).1 ((hmemP t).1 ht).2.2 hs htf hsf hpr hr'
      rw [side_opposite]
      revert this
      cases o.side r <;> cases b.side r <;> decide
    have hopp : ∀ p, ∃ t ∈ P, sq t = octantFace v (opposite o) p := by
      have hface : ∀ t ∈ P, sq t = octantFace v (opposite o) (sq t).plane := fun t ht => by
        obtain ⟨b, hb⟩ := exists_eq_octantFace ((hmemP t).1 ht).2.1
        exact hb.trans (octantFace_eq_iff.2 fun r hr => hside t ht b _ r hb (Ne.symm hr))
      have hx₀ := hface x hxP
      intro p
      rcases eq_or_ne p p₀ with rfl | hp
      · exact ⟨x, hxP, hx₀⟩
      obtain ⟨k₁, k₂, -⟩ := thirdPlane_ne (Ne.symm hp)
      obtain ⟨r, hr, hrx, hrw, -, -⟩ := hloopP.2 x hxP _ (boundary_face_ne_zero hx₀ k₁)
      obtain ⟨b, -, hbp, hbe⟩ := exists_face_of_boundary_ne_zero hrw
      have hpl : (sq r).plane = p :=
        ((eq_of_ne_ne (Ne.symm hp) k₁ k₂ (p := (sq r).plane)).resolve_left fun e =>
          hrx (h.injective (by rw [hface r hr, hx₀, e]))).resolve_right hbp
      exact ⟨r, hr, by rw [hface r hr, hpl]⟩
    obtain ⟨hsees₁, hsec₁⟩ := hloop.seesOneSign_of_triangle h.injective ho
    obtain ⟨hsees₂, hsec₂⟩ := hloopP.seesOneSign_of_triangle h.injective hopp
    obtain ⟨t, ht⟩ := hB
    obtain ⟨r, o', p', -, -, -, honly⟩ := h.free t v (hBv t ht).2 hS
    have hin : ∀ b, SeesOneSign sq a.τ v b → (∀ c, SameSector (Set.range sq) v b c → c = b) →
        o' = b ∨ o'.flip p' = b := fun b hb hc => (honly b hb).imp (hc o') (hc _)
    have hne2 : ∀ (o : Lattice.Octant) (p : Plane), opposite o ≠ o.flip p ∧ opposite o ≠ o := by
      rintro ⟨i, j, k⟩ p
      cases p <;> cases i <;> cases j <;> cases k <;> decide
    rcases hin o hsees₁ hsec₁ with h₁ | h₁ <;> rcases hin _ hsees₂ hsec₂ with h₂ | h₂
    · exact (hne2 o p').2 (h₂.symm.trans h₁)
    · exact (hne2 o p').1 (by rw [← h₂, h₁])
    · exact (hne2 o p').1 (by rw [← h₂, ← h₁, Lattice.Octant.flip_flip])
    · exact (hne2 o p').2 (h₂.symm.trans h₁)
  · -- a loop round two octants leaves no second loop
    obtain ⟨r, hr⟩ : ∃ r, r ≠ p₀ := by
      cases p₀
      exacts [⟨.xz, by decide⟩, ⟨.xy, by decide⟩, ⟨.xy, by decide⟩]
    obtain ⟨e, he, hex, hew, -, -⟩ := hloopP.2 x hxP _ (boundary_face_ne_zero hxf hr.symm)
    obtain ⟨b, hb, hbp, hbe⟩ := exists_face_of_boundary_ne_zero hew
    refine hex (h.injective (hbe.trans (Eq.trans ?_ hxf.symm)))
    obtain ⟨he0, -, heB⟩ := (hmemP e).1 he
    have hpl : (sq e).plane = p₀ := by
      by_contra hp
      obtain ⟨t, ht, o', htf, hε, -⟩ := hskew r hr (b.side p₀)
      exact hloop.side_ne he0 heB ht hbe htf hp hr hε
    rw [hpl]
    rw [hpl] at hbe hbp
    refine octantFace_eq_iff.2 fun r' hr' => ?_
    rcases eq_or_ne r' r with rfl | hrr
    · exact hb
    obtain ⟨t, ht, o', htf, -, hopp'⟩ := hskew r hr true
    have h₁ := hloop.side_ne he0 heB ht hbe htf hr'.symm hrr.symm
    have h₂ := hopp' r' hrr hr'
    revert h₁ h₂
    cases o'.side r' <;> cases o₀.side r' <;> cases b.side r' <;> decide

open Classical in
/-- **Pushes from a sampled chain end with a surface in level `0`.** -/
theorem isLevelSurface_of_path {b : TongueState ι} {l : List ι}
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hp : IsTonguePath sq a l b) :
    IsLevelSurface sq b :=
  (isLevelSurface_of_isSampledChain h).of_path h.isReady hp

end FloerLinks.GrigsbyNi
