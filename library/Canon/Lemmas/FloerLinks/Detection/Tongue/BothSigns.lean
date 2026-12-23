/-
Lemmas only: pushed squares show both signs to every sector that they meet.
-/
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Coboundary
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSides
import Canon.Lemmas.FloerLinks.Detection.Lattice.SectorPotential
import Canon.Lemmas.FloerLinks.Detection.Tongue.Push

/-!
# Pushes show both signs

A push makes the other squares at its new edges run as the pushed square now does.  Round an
edge two squares of one sector that run alike show it different sides.  So of the squares that a
sector reaches at an acute vertex, the one pushed last shows it another side than the next square
of the sector round its new edge, and the sector sees both signs in the end
(`FloerLinks.Detection.IsTonguePath.not_seesOneSign_of_mem`).

Hence all that a forest of tongues must provide at a vertex, on a rim or off it, with tongues
from one side or from both, is a pushed square in each sector that saw one sign
(`FloerLinks.Detection.IsTonguePath.not_seesOneSign`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace edgeEnd IsExposed SameSector IsAcuteAt Octant)

/-- The value on the edge along an axis at a vertex of the boundary of the face of an octant
there: it does not depend on the vertex. -/
def faceEdgeSign (o : Lattice.Octant) (p a : Plane) : ℤ :=
  (octantFace ⟨0, 0, 0⟩ o p).boundary ⟨0, 0, 0⟩ (edgeEnd ⟨0, 0, 0⟩ o a)

/-- The boundary of a face along an axis at the vertex. -/
theorem boundary_octantFace_edgeEnd (v : Vertex) (o : Lattice.Octant) (p a : Plane) :
    (octantFace v o p).boundary v (edgeEnd v o a) = faceEdgeSign o p a := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨i, j, k⟩ := o
  cases p <;> cases a <;> cases i <;> cases j <;> cases k <;>
    simp [faceEdgeSign, octantFace, edgeEnd, Square.boundary, edgeChain, Square.top,
      Square.middle₁, Square.middle₂, Vertex.ext_iff, sub_eq_add_neg]

/-- A face meets the two axes in its plane. -/
theorem faceEdgeSign_ne_zero : ∀ (o : Lattice.Octant) {p a : Plane}, a ≠ p →
    faceEdgeSign o p a ≠ 0 := by
  rintro ⟨i, j, k⟩ p a h
  cases p <;> cases a <;> first | exact absurd rfl h | (revert i j k; decide)

/-- The negative side of a face is that of its plane. -/
theorem negSide_octantFace (v : Vertex) (o : Lattice.Octant) (p : Plane) (τ : ℤˣ) :
    (octantFace v o p).negSide τ = decide ((τ : ℤ) * p.orientation = -1) := by
  cases p <;> rfl

/-- Round an edge the faces of one sector that run alike show it different sides: the sector
reaches from `o` across the plane `p'` the next face, in the plane `p'`, in the plane `p`, or in
`p'` again. -/
theorem side_ne_of_run_alike {o : Lattice.Octant} {p p' a : Plane} (hp : p' ≠ p) (ha : a ≠ p)
    (ha' : a ≠ p') {o' : Lattice.Octant} {q : Plane}
    (h : o' = o ∧ q = p' ∨ o' = o.flip p' ∧ q = p ∨ o' = (o.flip p').flip p ∧ q = p')
    {τ τ' : ℤˣ} (he : (τ : ℤ) * faceEdgeSign o p a = (τ' : ℤ) * faceEdgeSign o' q a) :
    (o.side p == decide ((τ : ℤ) * p.orientation = -1)) ≠
      (o'.side q == decide ((τ' : ℤ) * q.orientation = -1)) := by
  obtain ⟨i, j, k⟩ := o
  cases p <;> cases p' <;> cases a <;> first
    | exact absurd rfl hp
    | exact absurd rfl ha
    | exact absurd rfl ha'
    | (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Int.units_eq_one_or τ with rfl | rfl <;>
        rcases Int.units_eq_one_or τ' with rfl | rfl <;>
        (revert he; revert i j k; decide))

/-- Two steps round an edge commute. -/
theorem flip_flip_flip (o : Lattice.Octant) {p p' : Plane} (h : p' ≠ p) :
    ((o.flip p').flip p).flip p' = o.flip p := by
  cases p <;> cases p' <;> first | exact absurd rfl h | simp [Lattice.Octant.flip]

/-- Across another plane lies another face. -/
theorem octantFace_flip_ne (v : Vertex) (o : Lattice.Octant) {p p' : Plane} (h : p' ≠ p) :
    octantFace v (o.flip p') p ≠ octantFace v o p := by
  obtain ⟨i, j, k⟩ := o
  cases p <;> cases p' <;> first
    | exact absurd rfl h
    | (cases i <;> cases j <;> cases k <;>
        simp [octantFace, Lattice.Octant.flip, Vertex.ext_iff] <;> omega)

/-- **The next face of a sector round an edge** at an acute vertex: another square with that
edge, which shows the sector another side whenever the two run alike along the edge. -/
theorem exists_next_face {sheets : Set Square} {v : Vertex} (hac : IsAcuteAt sheets v)
    {o : Lattice.Octant} {p a : Plane} (he : IsExposed sheets v o p) (ha : a ≠ p) :
    ∃ o' q, SameSector sheets v o o' ∧ IsExposed sheets v o' q ∧
      octantFace v o' q ≠ octantFace v o p ∧
      (octantFace v o' q).boundary v (edgeEnd v o a) ≠ 0 ∧
      ∀ τ τ' : ℤˣ, (τ : ℤ) * (octantFace v o p).boundary v (edgeEnd v o a) =
          (τ' : ℤ) * (octantFace v o' q).boundary v (edgeEnd v o a) →
        (o.side p == (octantFace v o p).negSide τ) ≠
          (o'.side q == (octantFace v o' q).negSide τ') := by
  obtain ⟨p', hp, ha'⟩ : ∃ p' : Plane, p' ≠ p ∧ a ≠ p' := by
    cases p <;> cases a <;> first
      | exact absurd rfl ha
      | exact ⟨.xy, by decide, by decide⟩
      | exact ⟨.xz, by decide, by decide⟩
      | exact ⟨.yz, by decide, by decide⟩
  suffices ∃ o' q, (o' = o ∧ q = p' ∨ o' = o.flip p' ∧ q = p ∨
      o' = (o.flip p').flip p ∧ q = p') ∧ SameSector sheets v o o' ∧ IsExposed sheets v o' q ∧
      octantFace v o' q ≠ octantFace v o p by
    obtain ⟨o', q, h, hs, hex, hne⟩ := this
    have hend : edgeEnd v o' a = edgeEnd v o a := by
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      · exact Lattice.edgeEnd_flip v o ha'.symm
      · rw [Lattice.edgeEnd_flip _ _ ha.symm, Lattice.edgeEnd_flip v o ha'.symm]
    have hq : a ≠ q := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    refine ⟨o', q, hs, hex, hne, ?_, fun τ τ' heq => ?_⟩
    · rw [← hend, boundary_octantFace_edgeEnd]
      exact faceEdgeSign_ne_zero o' hq
    · rw [boundary_octantFace_edgeEnd, ← hend, boundary_octantFace_edgeEnd] at heq
      rw [negSide_octantFace, negSide_octantFace]
      exact side_ne_of_run_alike hp ha ha' h heq
  by_cases h₁ : IsExposed sheets v o p'
  · exact ⟨o, p', .inl ⟨rfl, rfl⟩, .refl, h₁, fun e => hp <| by
      simpa [Lattice.plane_octantFace] using congrArg Square.plane e⟩
  have s₁ := SameSector.flip h₁
  by_cases h₂ : IsExposed sheets v (o.flip p') p
  · exact ⟨_, p, .inr (.inl ⟨rfl, rfl⟩), s₁, h₂, octantFace_flip_ne v o hp⟩
  have s₂ : SameSector sheets v o ((o.flip p').flip p) := s₁.trans (SameSector.flip h₂)
  by_cases h₃ : IsExposed sheets v ((o.flip p').flip p) p'
  · exact ⟨_, p', .inr (.inr ⟨rfl, rfl⟩), s₂, h₃, fun e => hp <| by
      simpa [Lattice.plane_octantFace] using congrArg Square.plane e⟩
  exact absurd he (hac.sameSector_flip_iff.1 (flip_flip_flip o hp ▸ s₂.trans (SameSector.flip h₃)))

variable {ι : Type*} {sq : ι → Square} {a b : TongueState ι} {l : List ι}

/-- The square lies at the vertex on the boundary of the sector of the octant. -/
def MeetsSector (sq : ι → Square) (v : Vertex) (o : Lattice.Octant) (t : ι) : Prop :=
  ∃ o' p, SameSector (Set.range sq) v o o' ∧ sq t = octantFace v o' p

/-- Signs of squares that are not pushed stay. -/
theorem IsTonguePath.sign_of_notMem_list (hpath : IsTonguePath sq a l b) {r : ι} (hr : r ∉ l) :
    b.τ r = a.τ r := by
  induction hpath with
  | nil a => rfl
  | @cons a b c t u p q l hpush _ ih =>
    simp only [List.mem_cons, not_or] at hr
    rw [ih hr.2, hpush.sign_eq.2 r hr.1]

/-- Of two edges of a pushed square one is new, and there the other squares run as it does
afterwards. -/
theorem IsPush.exists_run_alike {t : ι} {u p q : Vertex} (h : IsPush sq a t u p q b)
    {v w₁ w₂ : Vertex} (h₁ : (sq t).boundary v w₁ ≠ 0) (h₂ : (sq t).boundary v w₂ ≠ 0)
    (hne : w₁ ≠ w₂) :
    ∃ w, (w = w₁ ∨ w = w₂) ∧ ∀ r, r ≠ t → (sq r).boundary v w ≠ 0 →
      edgeSign sq b.τ r v w = edgeSign sq b.τ t v w := by
  have hnz : ∀ {r : ι} {τ : ι → ℤˣ} {x y : Vertex}, (sq r).boundary x y ≠ 0 →
      edgeSign sq τ r x y ≠ 0 := fun hb => mul_ne_zero (Units.ne_zero _) hb
  have hswap : ∀ (r : ι) (τ : ι → ℤˣ) (x y : Vertex),
      edgeSign sq τ r y x = -edgeSign sq τ r x y := fun r τ x y => by
    rw [edgeSign, edgeSign, boundary_swap, mul_neg]
  have key : ∀ w, (sq t).boundary v w ≠ 0 →
      (v = u ∧ w = a.next u ∨ v = a.next u ∧ w = u) ∨
        ∀ r, r ≠ t → (sq r).boundary v w ≠ 0 →
          edgeSign sq b.τ r v w = edgeSign sq b.τ t v w := by
    intro w hw
    have hrun : (∀ r, r ≠ t → (sq r).boundary v w ≠ 0 →
        edgeSign sq a.τ r v w = -edgeSign sq a.τ t v w) →
        ∀ r, r ≠ t → (sq r).boundary v w ≠ 0 →
          edgeSign sq b.τ r v w = edgeSign sq b.τ t v w := fun hold r hr hb => by
      have := hold r hr hb
      simp only [edgeSign, h.sign_eq.1, h.sign_eq.2 r hr, Units.val_neg, neg_mul] at this ⊢
      exact this
    have hfwd := fun hm => hrun fun r hr hb => h.against r v w hr (hnz hb) hm
    have hback : (w = u ∧ v = p) ∨ (w = p ∧ v = q) ∨ (w = q ∧ v = a.next u) →
        ∀ r, r ≠ t → (sq r).boundary v w ≠ 0 →
          edgeSign sq b.τ r v w = edgeSign sq b.τ t v w := fun hm => hrun fun r hr hb => by
      have := h.against r w v hr
        (hnz (by rw [boundary_swap]; exact neg_ne_zero.2 hb)) hm
      rw [hswap r _ v w, hswap t _ v w] at this
      exact neg_injective this
    by_contra hn
    rw [not_or] at hn
    have hc := h.circle v w
    refine hnz (τ := a.τ) hw (hc.trans ?_)
    have hz : ∀ {x y : Vertex}, ¬(v = x ∧ w = y) → ¬(v = y ∧ w = x) →
        edgeChain x y v w = 0 := fun e₁ e₂ => by simp [edgeChain, e₁, e₂]
    rw [hz (fun e => hn.1 (.inl e)) (fun e => hn.1 (.inr e)),
      hz (fun e => hn.2 (hback (.inr (.inr ⟨e.2, e.1⟩))))
        (fun e => hn.2 (hfwd (.inr (.inr e)))),
      hz (fun e => hn.2 (hback (.inr (.inl ⟨e.2, e.1⟩))))
        (fun e => hn.2 (hfwd (.inr (.inl e)))),
      hz (fun e => hn.2 (hback (.inl ⟨e.2, e.1⟩))) (fun e => hn.2 (hfwd (.inl e)))]
    simp
  rcases key w₁ h₁ with h₁' | h₁'
  · rcases key w₂ h₂ with h₂' | h₂'
    · refine absurd ?_ hne
      rcases h₁' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases h₂' with ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩
      exacts [e₂.trans f₂.symm, e₂.trans (f₁.symm.trans (e₁.trans f₂.symm)),
        e₂.trans (f₁.symm.trans (e₁.trans f₂.symm)), e₂.trans f₂.symm]
    · exact ⟨w₂, .inr rfl, h₂'⟩
  · exact ⟨w₁, .inl rfl, h₁'⟩

/-- **A sector with a pushed square sees both signs.**  The square pushed last among those of
the sector shows it another side than the next one round its new edge. -/
theorem IsTonguePath.not_seesOneSign_of_mem (hpath : IsTonguePath sq a l b) {v : Vertex}
    (hac : IsAcuteAt (Set.range sq) v) {o : Lattice.Octant}
    (hmem : ∃ t ∈ l, MeetsSector sq v o t) : ¬SeesOneSign sq b.τ v o := by
  induction hpath with
  | nil a => simp at hmem
  | @cons a b c t u p q l hpush hrest ih =>
    by_cases hl : ∃ t ∈ l, MeetsSector sq v o t
    · exact ih hl
    obtain ⟨r, hr, hrm⟩ := hmem
    rcases List.mem_cons.1 hr with rfl | hr'
    swap
    · exact absurd ⟨r, hr', hrm⟩ hl
    obtain ⟨o₁, p₁, hs₁, hface⟩ := hrm
    have hex : IsExposed (Set.range sq) v o₁ p₁ := ⟨r, hface⟩
    obtain ⟨a₁, a₂, hne₁, hne₂, h12⟩ : ∃ a₁ a₂ : Plane, a₁ ≠ p₁ ∧ a₂ ≠ p₁ ∧ a₁ ≠ a₂ := by
      cases p₁
      exacts [⟨.xz, .yz, by decide⟩, ⟨.xy, .yz, by decide⟩, ⟨.xy, .xz, by decide⟩]
    have hb : ∀ e, e ≠ p₁ → (sq r).boundary v (edgeEnd v o₁ e) ≠ 0 := fun e he => by
      rw [hface, boundary_octantFace_edgeEnd]
      exact faceEdgeSign_ne_zero o₁ he
    have hw : edgeEnd v o₁ a₁ ≠ edgeEnd v o₁ a₂ := by
      obtain ⟨i, j, k⟩ := o₁
      cases a₁ <;> cases a₂ <;> first
        | exact absurd rfl h12
        | (cases i <;> cases j <;> cases k <;> simp [edgeEnd, Vertex.ext_iff])
    obtain ⟨w, hwm, hrun⟩ := hpush.exists_run_alike (hb a₁ hne₁) (hb a₂ hne₂) hw
    obtain ⟨e, hep, rfl⟩ : ∃ e, e ≠ p₁ ∧ w = edgeEnd v o₁ e := by
      rcases hwm with rfl | rfl
      exacts [⟨a₁, hne₁, rfl⟩, ⟨a₂, hne₂, rfl⟩]
    obtain ⟨o₂, q₂, hs₂, ⟨r', hr'⟩, hdiff, hb₂, hside⟩ := exists_next_face hac hex hep
    have hr'r : r' ≠ r := fun e => hdiff (by rw [← hr', e, hface])
    have hmeet : MeetsSector sq v o r' := ⟨o₂, q₂, hs₁.trans hs₂, hr'⟩
    have hkeep : ∀ x, MeetsSector sq v o x → c.τ x = b.τ x := fun x hx =>
      hrest.sign_of_notMem_list fun h => hl ⟨x, h, hx⟩
    have halike := hrun r' hr'r (by rw [hr']; exact hb₂)
    rw [edgeSign, edgeSign, hr', hface] at halike
    rintro ⟨σ, hσ⟩
    refine hside (b.τ r) (b.τ r') halike.symm ?_
    have e₁ := hσ o₁ p₁ r hs₁ hface
    have e₂ := hσ o₂ q₂ r' (hs₁.trans hs₂) hr'
    rw [hkeep r ⟨o₁, p₁, hs₁, hface⟩, hface] at e₁
    rw [hkeep r' hmeet, hr'] at e₂
    exact e₁.trans e₂.symm

/-- **What a forest must provide.**  If each sector at an acute vertex that saw one sign meets a
pushed square, none sees one sign in the end. -/
theorem IsTonguePath.not_seesOneSign (hpath : IsTonguePath sq a l b) {v : Vertex}
    (hac : IsAcuteAt (Set.range sq) v) {o : Lattice.Octant}
    (h : SeesOneSign sq a.τ v o → ∃ t ∈ l, MeetsSector sq v o t) :
    ¬SeesOneSign sq b.τ v o := by
  by_cases hmem : ∃ t ∈ l, MeetsSector sq v o t
  · exact hpath.not_seesOneSign_of_mem hac hmem
  refine fun ⟨σ, hσ⟩ => hmem (h ⟨σ, fun o' p t hs ht => ?_⟩)
  rw [← hσ o' p t hs ht, hpath.sign_of_notMem_list fun hl => hmem ⟨t, hl, o', p, hs, ht⟩]

/-- **A free pushed square covers its vertex** if the two sectors on its sides are the only ones
that saw one sign, as at a point inside a sheet or on a straight rim. -/
theorem IsTonguePath.not_seesOneSign_of_free (hpath : IsTonguePath sq a l b) {v : Vertex}
    (hac : IsAcuteAt (Set.range sq) v) {t : ι} (ht : t ∈ l) {o₀ : Lattice.Octant} {p₀ : Plane}
    (hface : sq t = octantFace v o₀ p₀)
    (honly : ∀ o, SeesOneSign sq a.τ v o →
      SameSector (Set.range sq) v o o₀ ∨ SameSector (Set.range sq) v o (o₀.flip p₀))
    (o : Lattice.Octant) : ¬SeesOneSign sq b.τ v o :=
  hpath.not_seesOneSign hac fun h => ⟨t, ht, (honly o h).elim
    (fun hs => ⟨o₀, p₀, hs, hface⟩)
    (fun hs => ⟨o₀.flip p₀, p₀, hs, by rw [hface, Lattice.octantFace_flip]⟩)⟩

end FloerLinks.Detection
