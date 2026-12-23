/-
The code of a combinatorial Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts
import Canon.Topology.ThreeManifold.HeegaardFloer.EmptyPolygon

/-!
# The code of a pointed Heegaard diagram

In a pointed Heegaard diagram the circles have directions, the arcs have tails and heads, and every
point has a sign and four corners.  A code has four ends at every crossing, in their cyclic order,
and a map `edge` that exchanges the two ends of every arc.  Let the lower circle leave a crossing by
the end `0` and arrive by the end `2`; the sign of the crossing then tells by which of the other two
ends the upper circle leaves.  So every diagram with numbered points has a code, and the regions and
the boundary cycles of the diagram can be read off the corners of the code.

## Main definitions

* `Published2.Links.HeegaardDiagram.IsEdgeMap e edge`: the map `edge` exchanges the ends of the
  arcs.
* `Published2.Links.HeegaardDiagram.cornerRegion e d`: the region of the corner `d`.

## Main statements

* `Published2.Links.HeegaardDiagram.exists_isEdgeMap`: every diagram has a code.
* `Published2.Links.HeegaardDiagram.cornerRegion_faceNext`: the next corner is in the same region.
* `Published2.Links.HeegaardDiagram.sameCycle_of_card_boundaryCycles`: the corners of a region with
  one boundary cycle follow each other.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

namespace Published2.Links.HeegaardDiagram

section Ends

variable {A P : Type*} {ends : A → Option (P × P)}

/-- If every point is the tail of one arc and the head of one arc, the arcs are those from the
points to their images under a permutation. -/
theorem exists_perm_of_ends (ht : ∀ p, ∃! a, ∃ q, ends a = some (p, q))
    (hh : ∀ q, ∃! a, ∃ p, ends a = some (p, q)) :
    ∃ σ : Equiv.Perm P, ∀ p q, σ p = q ↔ ∃ a, ends a = some (p, q) := by
  choose a ha ha' using ht
  choose f hf using ha
  choose b hb hb' using hh
  choose g hg using hb
  have hfa : ∀ p q a, ends a = some (p, q) → f p = q := fun p q a' h => by
    have h1 := hf p
    rw [← ha' p a' ⟨q, h⟩, h] at h1
    simpa using h1.symm
  have hga : ∀ p q a, ends a = some (p, q) → g q = p := fun p q a' h => by
    have h1 := hg q
    rw [← hb' q a' ⟨p, h⟩, h] at h1
    simpa using h1.symm
  exact ⟨⟨f, g, fun p => hga _ _ _ (hf p), fun q => hfa _ _ _ (hg q)⟩,
    fun p q => ⟨fun h => ⟨a p, h ▸ hf p⟩, fun ⟨a', h⟩ => hfa p q a' h⟩⟩

/-- Along a chain of arcs the permutation leads from the first tail to the last one. -/
theorem exists_iterate_of_reflTransGen {σ : Equiv.Perm P}
    (hσ : ∀ p q, σ p = q ↔ ∃ a, ends a = some (p, q)) {a a' : A}
    (h : Relation.ReflTransGen (fun x y => ∃ p q r, ends x = some (p, q) ∧ ends y = some (q, r))
      a a') {p q p' q' : P} (ha : ends a = some (p, q)) (ha' : ends a' = some (p', q')) :
    ∃ k : ℕ, σ^[k] p = p' := by
  induction h generalizing p' q' with
  | refl =>
    rw [ha] at ha'
    exact ⟨0, by simp_all⟩
  | tail _ hbc ih =>
    obtain ⟨x, y, z, h1, h2⟩ := hbc
    obtain ⟨k, hk⟩ := ih h1
    rw [h2] at ha'
    obtain ⟨rfl, rfl⟩ : y = p' ∧ z = q' := by simpa using ha'
    exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]; exact (hσ x y).2 ⟨_, h1⟩⟩

end Ends

variable (D : PointedHeegaardDiagram)

/-- The end by which the upper circle leaves a crossing: a quarter turn counterclockwise from the
end by which the lower circle leaves it if the crossing is positive, and clockwise otherwise. -/
def outEnd (p : D.Point) : ZMod 4 := if D.positive p then 1 else 3

/-- The end by which the upper circle arrives at a crossing. -/
def inEnd (p : D.Point) : ZMod 4 := if D.positive p then 3 else 1

/-- The ends of the upper circle at a crossing are the ends `1` and `3`. -/
theorem outEnd_inEnd (p : D.Point) :
    (∀ j, j = 0 ∨ j = 2 ∨ j = outEnd D p ∨ j = inEnd D p) ∧ outEnd D p ≠ inEnd D p ∧
      outEnd D p + 2 = inEnd D p ∧ inEnd D p + 2 = outEnd D p := by
  unfold outEnd inEnd
  cases D.positive p <;> decide

variable {D} {m : ℕ} (e : D.Point ≃ Fin m)

/-- The region of a corner.  The corner `j` at a crossing lies between the ends `j` and `j + 1`. -/
def cornerRegion (d : Fin m × ZMod 4) : D.Region :=
  D.corner (e.symm d.1) (decide (d.2 = 0 ∨ d.2 = 1))
    (D.positive (e.symm d.1) == decide (d.2 = 1 ∨ d.2 = 2))

/-- The regions of the four corners at a crossing. -/
theorem cornerRegion_apply (p : D.Point) :
    cornerRegion e (e p, 0) = D.corner p true (!D.positive p) ∧
      cornerRegion e (e p, 1) = D.corner p true (D.positive p) ∧
      cornerRegion e (e p, 2) = D.corner p false (D.positive p) ∧
      cornerRegion e (e p, 3) = D.corner p false (!D.positive p) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [cornerRegion, Equiv.symm_apply_apply] <;>
    cases D.positive p <;> rfl

/-- The map `edge` exchanges the ends of the arcs of the diagram `D`, whose points are numbered by
`e`.  The lower circle leaves a crossing by the end `0` and arrives at it by the end `2`. -/
structure IsEdgeMap (edge : Fin m × ZMod 4 → Fin m × ZMod 4) : Prop where
  /-- The arcs of the lower circles. -/
  alpha : ∀ a p q, D.alphaEnds a = some (p, q) → edge (e p, 0) = (e q, 2)
  /-- The arcs of the upper circles. -/
  beta : ∀ b p q, D.betaEnds b = some (p, q) → edge (e p, outEnd D p) = (e q, inEnd D q)
  /-- An arc has two ends. -/
  edge_edge : ∀ d, edge (edge d) = d

/-- Every diagram with numbered points has such a map. -/
theorem exists_isEdgeMap : ∃ edge, IsEdgeMap e edge := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_ends D.alpha_tail D.alpha_head
  obtain ⟨τ, hτ⟩ := exists_perm_of_ends D.beta_tail D.beta_head
  let edge : Fin m × ZMod 4 → Fin m × ZMod 4 := fun d =>
    if d.2 = 0 then (e (σ (e.symm d.1)), 2)
    else if d.2 = 2 then (e (σ.symm (e.symm d.1)), 0)
    else if d.2 = outEnd D (e.symm d.1) then
      (e (τ (e.symm d.1)), inEnd D (τ (e.symm d.1)))
    else (e (τ.symm (e.symm d.1)), outEnd D (τ.symm (e.symm d.1)))
  have hne : ∀ p, (outEnd D p ≠ 0 ∧ outEnd D p ≠ 2) ∧ inEnd D p ≠ 0 ∧ inEnd D p ≠ 2 := fun p => by
    unfold outEnd inEnd
    cases D.positive p <;> decide
  have h0 : ∀ p, edge (e p, 0) = (e (σ p), 2) := fun p => by simp [edge]
  have h2 : ∀ p, edge (e p, 2) = (e (σ.symm p), 0) := fun p => by
    simp [edge, show (2 : ZMod 4) ≠ 0 by decide]
  have hout : ∀ p, edge (e p, outEnd D p) = (e (τ p), inEnd D (τ p)) := fun p => by
    simp [edge, (hne p).1]
  have hin : ∀ p, edge (e p, inEnd D p) = (e (τ.symm p), outEnd D (τ.symm p)) := fun p => by
    simp [edge, (hne p).2, (outEnd_inEnd D p).2.1.symm]
  refine ⟨edge, fun a p q ha => ?_, fun b p q hb => ?_, fun ⟨k, j⟩ => ?_⟩
  · rw [h0, (hσ p q).2 ⟨a, ha⟩]
  · rw [hout, (hτ p q).2 ⟨b, hb⟩]
  · obtain ⟨p, rfl⟩ := e.surjective k
    rcases (outEnd_inEnd D p).1 j with rfl | rfl | rfl | rfl
    · rw [h0, h2, σ.symm_apply_apply]
    · rw [h2, h0, σ.apply_symm_apply]
    · rw [hout, hin, τ.symm_apply_apply]
    · rw [hin, hout, τ.apply_symm_apply]

variable {e} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} (h : IsEdgeMap e edge)
include h

/-- What holds for the two ends of every arc holds for every end and the other end of its arc. -/
theorem IsEdgeMap.induction {motive : Fin m × ZMod 4 → Fin m × ZMod 4 → Prop}
    (hα : ∀ a p q, D.alphaEnds a = some (p, q) → motive (e p, 0) (e q, 2) ∧
      motive (e q, 2) (e p, 0))
    (hβ : ∀ b p q, D.betaEnds b = some (p, q) → motive (e p, outEnd D p) (e q, inEnd D q) ∧
      motive (e q, inEnd D q) (e p, outEnd D p)) (d : Fin m × ZMod 4) : motive d (edge d) := by
  obtain ⟨k, j⟩ := d
  obtain ⟨p, rfl⟩ := e.surjective k
  rcases (outEnd_inEnd D p).1 j with rfl | rfl | rfl | rfl
  · obtain ⟨a, ⟨q, hq⟩, -⟩ := D.alpha_tail p
    rw [h.alpha a p q hq]
    exact (hα a p q hq).1
  · obtain ⟨a, ⟨q, hq⟩, -⟩ := D.alpha_head p
    rw [← h.alpha a q p hq, h.edge_edge, h.alpha a q p hq]
    exact (hα a q p hq).2
  · obtain ⟨b, ⟨q, hq⟩, -⟩ := D.beta_tail p
    rw [h.beta b p q hq]
    exact (hβ b p q hq).1
  · obtain ⟨b, ⟨q, hq⟩, -⟩ := D.beta_head p
    rw [← h.beta b q p hq, h.edge_edge, h.beta b q p hq]
    exact (hβ b q p hq).2

/-- An end and the other end of its arc belong to circles of the same kind, to the same circle, and
are different. -/
theorem IsEdgeMap.isDartCode {circ : Fin m × Bool → Fin (D.g + D.k - 1)}
    (hα : ∀ p, circ (e p, false) = D.alphaOf p) (hβ : ∀ p, circ (e p, true) = D.betaOf p) :
    IsDartCode edge circ := by
  have hcol : ∀ p, endColour (e p, outEnd D p) = true ∧ endColour (e p, inEnd D p) = true :=
    fun p => by
      unfold outEnd inEnd
      cases D.positive p <;> exact ⟨rfl, rfl⟩
  refine ⟨h.edge_edge, h.induction (motive := fun d d' => d' ≠ d) (fun a p q _ => ?_)
    (fun b p q _ => ?_), h.induction (motive := fun d d' => endColour d' = endColour d)
    (fun a p q _ => ⟨rfl, rfl⟩) (fun b p q _ => ?_), h.induction (motive := fun d d' =>
    circ (d'.1, endColour d) = circ (d.1, endColour d)) (fun a p q ha => ?_) (fun b p q hb => ?_),
    fun d k hk => ?_⟩
  · exact ⟨fun hh => (show (2 : ZMod 4) ≠ 0 by decide) (congrArg Prod.snd hh),
      fun hh => (show (0 : ZMod 4) ≠ 2 by decide) (congrArg Prod.snd hh)⟩
  · have hne : (e q, inEnd D q) ≠ (e p, outEnd D p) := fun hh => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hh
      obtain rfl := e.injective h1
      exact (outEnd_inEnd D q).2.1 h2.symm
    exact ⟨hne, hne.symm⟩
  · rw [(hcol q).2, (hcol p).1]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := D.alphaEnds_circle a p q ha
    have key : circ (e q, false) = circ (e p, false) := by rw [hα, hα, h1, h2]
    exact ⟨key, key.symm⟩
  · obtain ⟨h1, h2⟩ := D.betaEnds_circle b p q hb
    have key : circ (e q, true) = circ (e p, true) := by rw [hβ, hβ, h1, h2]
    simp only [(hcol p).1, (hcol q).2]
    exact ⟨key, key.symm⟩
  obtain ⟨k', j⟩ := d
  obtain ⟨p, rfl⟩ := e.surjective k'
  obtain ⟨q, rfl⟩ := e.surjective k
  obtain ⟨σ, hσ⟩ := exists_perm_of_ends D.alpha_tail D.alpha_head
  obtain ⟨τ, hτ⟩ := exists_perm_of_ends D.beta_tail D.beta_head
  have main : ∀ (f : D.Point → Fin m × ZMod 4) (ρ : D.Point → D.Point), (∀ p, (f p).1 = e p) →
      (∀ p, ((edge (f p)).1, (edge (f p)).2 + 2) = f (ρ p)) → (∃ n : ℕ, ρ^[n] p = q) →
        ∃ n : ℕ, ((fun d => ((edge d).1, (edge d).2 + 2))^[n] (f p)).1 = e q :=
    fun f ρ hf hρ ⟨n, hn⟩ => ⟨n, by
      rw [← (Function.Semiconj.iterate_right (fun p => (hρ p).symm) n) p, hf, hn]⟩
  have hσe : ∀ p, edge (e p, 0) = (e (σ p), 2) := fun p =>
    let ⟨a, ha⟩ := (hσ p (σ p)).1 rfl
    h.alpha a p (σ p) ha
  have hτe : ∀ p, edge (e p, outEnd D p) = (e (τ p), inEnd D (τ p)) := fun p =>
    let ⟨b, hb⟩ := (hτ p (τ p)).1 rfl
    h.beta b p (τ p) hb
  have hσr : ∀ p q, D.alphaOf p = D.alphaOf q → ∃ n : ℕ, σ^[n] p = q := fun p q hpq => by
    obtain ⟨a, ha⟩ := (hσ p (σ p)).1 rfl
    obtain ⟨a', ha'⟩ := (hσ q (σ q)).1 rfl
    exact exists_iterate_of_reflTransGen hσ (D.alpha_oneCycle a a' (by
      rw [← (D.alphaEnds_circle a _ _ ha).1, ← (D.alphaEnds_circle a' _ _ ha').1, hpq])) ha ha'
  have hτr : ∀ p q, D.betaOf p = D.betaOf q → ∃ n : ℕ, τ^[n] p = q := fun p q hpq => by
    obtain ⟨b, hb⟩ := (hτ p (τ p)).1 rfl
    obtain ⟨b', hb'⟩ := (hτ q (τ q)).1 rfl
    exact exists_iterate_of_reflTransGen hτ (D.beta_oneCycle b b' (by
      rw [← (D.betaEnds_circle b _ _ hb).1, ← (D.betaEnds_circle b' _ _ hb').1, hpq])) hb hb'
  have hsymm : ∀ ρ : Equiv.Perm D.Point, (∃ n : ℕ, ρ^[n] q = p) → ∃ n : ℕ, ρ.symm^[n] p = q :=
    fun ρ ⟨n, hn⟩ => ⟨n, by rw [← hn]; exact (ρ.left_inv.iterate n) q⟩
  rcases (outEnd_inEnd D p).1 j with rfl | rfl | rfl | rfl
  · refine main (fun p => (e p, 0)) σ (fun _ => rfl) (fun p => ?_) (hσr p q ?_)
    · simp only [hσe]
      rfl
    · rw [← hα, ← hα]
      exact hk.symm
  · refine main (fun p => (e p, 2)) σ.symm (fun _ => rfl) (fun p => ?_) (hsymm σ (hσr q p ?_))
    · have := hσe (σ.symm p)
      rw [σ.apply_symm_apply] at this
      simp only [← this, h.edge_edge, zero_add]
    · rw [← hα, ← hα]
      exact hk
  · refine main (fun p => (e p, outEnd D p)) τ (fun _ => rfl) (fun p => ?_) (hτr p q ?_)
    · simp only [hτe, (outEnd_inEnd D _).2.2.2]
    · rw [(hcol p).1] at hk
      rw [← hβ, ← hβ, hk]
  · refine main (fun p => (e p, inEnd D p)) τ.symm (fun _ => rfl) (fun p => ?_)
      (hsymm τ (hτr q p ?_))
    · have := hτe (τ.symm p)
      rw [τ.apply_symm_apply] at this
      simp only [← this, h.edge_edge, (outEnd_inEnd D _).2.2.1]
    · rw [(hcol p).2] at hk
      rw [← hβ, ← hβ, hk]

/-- The next corner of a corner lies in the same region. -/
theorem cornerRegion_faceNext (d : Fin m × ZMod 4) :
    cornerRegion e (faceNext edge d) = cornerRegion e d := by
  refine h.induction (motive := fun d d' => cornerRegion e (d'.1, d'.2 - 1) = cornerRegion e d)
    (fun a p q ha => ?_) (fun b p q hb => ?_) d
  · obtain ⟨h1, h2, h3, h4⟩ := D.alpha_corner a p q ha
    obtain ⟨p0, -, -, p3⟩ := cornerRegion_apply e p
    obtain ⟨-, q1, q2, -⟩ := cornerRegion_apply e q
    refine ⟨?_, ?_⟩
    · rw [show (2 : ZMod 4) - 1 = 1 from rfl, q1, p0, ← h1, ← h3]
    · rw [show (0 : ZMod 4) - 1 = 3 from rfl, q2, p3, ← h2, ← h4]
  · obtain ⟨h1, h2, h3, h4⟩ := D.beta_corner b p q hb
    obtain ⟨p0, p1, p2, p3⟩ := cornerRegion_apply e p
    obtain ⟨q0, q1, q2, q3⟩ := cornerRegion_apply e q
    unfold outEnd inEnd
    cases hp : D.positive p <;> cases hq : D.positive q <;>
      simp only [hp, hq, Bool.not_true, Bool.not_false] at h1 h2 h3 h4 p0 p1 p2 p3 q0 q1 q2 q3 <;>
      simp only [if_true, if_false, Bool.false_eq_true, show (1 : ZMod 4) - 1 = 0 from rfl,
        show (3 : ZMod 4) - 1 = 2 from rfl, p0, p1, p2, p3, q0, q1, q2, q3, ← h1, ← h2, ← h3, ← h4,
        and_self]

omit h in
/-- The corners at the crossings of a code are the corners at the points of the diagram. -/
noncomputable def cornerEquiv : Fin m × ZMod 4 ≃ D.Point × Bool × Bool :=
  Equiv.ofBijective (fun d => (e.symm d.1, decide (d.2 = 0 ∨ d.2 = 1),
      D.positive (e.symm d.1) == decide (d.2 = 1 ∨ d.2 = 2)))
    ⟨fun ⟨k, j⟩ ⟨k', j'⟩ hd => by
      obtain ⟨hk, hj⟩ := Prod.ext_iff.1 hd
      obtain rfl : k = k' := e.symm.injective hk
      have key : ∀ (b : Bool) (j j' : ZMod 4), (decide (j = 0 ∨ j = 1),
          b == decide (j = 1 ∨ j = 2)) = (decide (j' = 0 ∨ j' = 1), b == decide (j' = 1 ∨ j' = 2)) →
          j = j' := by decide
      exact Prod.ext rfl (key _ _ _ hj), fun ⟨p, s, t⟩ => by
      obtain ⟨k, rfl⟩ := e.symm.surjective p
      obtain ⟨j, hj⟩ : ∃ j : ZMod 4, (decide (j = 0 ∨ j = 1),
          D.positive (e.symm k) == decide (j = 1 ∨ j = 2)) = (s, t) := by
        cases D.positive (e.symm k) <;> revert s t <;> decide
      exact ⟨(k, j), Prod.ext rfl hj⟩⟩

omit h in
variable (e) in
/-- The corner on the left of the start of an arc with a direction, if the arc has ends. -/
def startCorner (d : (D.AlphaArc ⊕ D.BetaArc) × Bool) : Option (Fin m × ZMod 4) :=
  d.1.elim (fun a => (D.alphaEnds a).map fun x => cond d.2 (e x.1, 0) (e x.2, 2))
    fun b => (D.betaEnds b).map fun x => cond d.2 (e x.1, outEnd D x.1) (e x.2, inEnd D x.2)

/-- Where the boundary of a region turns from one arc to another, it goes to the next corner. -/
theorem startCorner_of_boundaryTurn {R : D.Region} {d d'} (hd : D.boundaryTurn R d d') :
    startCorner e d'.1 = (startCorner e d.1).map (faceNext edge) := by
  obtain ⟨⟨d, s⟩, hR⟩ := d
  obtain ⟨⟨d', s'⟩, hR'⟩ := d'
  obtain ⟨hne, p, q, q', h1, h2, h3⟩ := hd
  rcases d with a | b <;> rcases d' with a' | b' <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr,
    ne_eq, not_true, Sum.elim_inl, Sum.elim_inr] at hne h1 h2 h3
  all_goals
    obtain ⟨⟨x, y⟩, hx, hxy⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨⟨x', y'⟩, hx', hxy'⟩ := Option.map_eq_some_iff.1 h2
  · have h4 : startCorner e (Sum.inl a, s) = some (cond s (e x, 0) (e y, 2)) := by
      simp [startCorner, hx]
    have h5 : startCorner e (Sum.inr b', s') = some (e p, cond s 1 3) := by
      simp only [startCorner, Sum.elim_inr, hx', Option.map_some]
      cases hp : D.positive p <;> cases s <;> cases s' <;> simp only [hp] at h3 <;>
        first
        | exact absurd h3 (by decide)
        | (obtain rfl : x' = p := congrArg Prod.fst hxy'
           simp [outEnd, hp])
        | (obtain rfl : y' = p := congrArg Prod.fst hxy'
           simp [inEnd, hp])
    have hα := h.alpha a x y hx
    rw [h4, h5, Option.map_some, faceNext]
    cases s
    · obtain ⟨rfl, rfl⟩ : y = q ∧ x = p := Prod.ext_iff.1 hxy
      rw [cond_false, cond_false, ← hα, h.edge_edge]
      rfl
    · obtain ⟨rfl, rfl⟩ : x = q ∧ y = p := Prod.ext_iff.1 hxy
      rw [cond_true, cond_true, hα]
      rfl
  · have h4 : startCorner e (Sum.inr b, s) =
        some (cond s (e x, outEnd D x) (e y, inEnd D y)) := by simp [startCorner, hx]
    have h5 : startCorner e (Sum.inl a', s') = some (e p, cond s' 0 2) := by
      simp only [startCorner, Sum.elim_inl, hx', Option.map_some]
      cases s'
      · obtain rfl : y' = p := congrArg Prod.fst hxy'
        rfl
      · obtain rfl : x' = p := congrArg Prod.fst hxy'
        rfl
    have hβ := h.beta b x y hx
    rw [h4, h5, h3, Option.map_some, faceNext]
    cases s
    · obtain ⟨rfl, rfl⟩ : y = q ∧ x = p := Prod.ext_iff.1 hxy
      rw [cond_false, ← hβ, h.edge_edge, outEnd]
      cases D.positive x <;> rfl
    · obtain ⟨rfl, rfl⟩ : x = q ∧ y = p := Prod.ext_iff.1 hxy
      rw [cond_true, hβ, inEnd]
      cases D.positive y <;> rfl

/-- Every corner lies on the left of the start of an arc with a direction. -/
theorem exists_startCorner (c : Fin m × ZMod 4) :
    ∃ d : (D.AlphaArc ⊕ D.BetaArc) × Bool, startCorner e d = some c ∧
      d.1.elim (fun a => cond d.2 (D.alphaLeft a) (D.alphaRight a))
        (fun b => cond d.2 (D.betaLeft b) (D.betaRight b)) = cornerRegion e c := by
  refine h.induction (motive := fun c _ => ∃ d : (D.AlphaArc ⊕ D.BetaArc) × Bool,
    startCorner e d = some c ∧ d.1.elim (fun a => cond d.2 (D.alphaLeft a) (D.alphaRight a))
      (fun b => cond d.2 (D.betaLeft b) (D.betaRight b)) = cornerRegion e c)
    (fun a p q ha => ?_) (fun b p q hb => ?_) c
  · obtain ⟨h1, h2, h3, h4⟩ := D.alpha_corner a p q ha
    exact ⟨⟨(Sum.inl a, true), by simp [startCorner, ha],
      h1.trans (cornerRegion_apply e p).1.symm⟩, ⟨(Sum.inl a, false), by simp [startCorner, ha],
      h4.trans (cornerRegion_apply e q).2.2.1.symm⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := D.beta_corner b p q hb
    obtain ⟨p0, p1, p2, p3⟩ := cornerRegion_apply e p
    obtain ⟨q0, q1, q2, q3⟩ := cornerRegion_apply e q
    refine ⟨⟨(Sum.inr b, true), by simp [startCorner, hb], h1.trans ?_⟩,
      ⟨(Sum.inr b, false), by simp [startCorner, hb], h4.trans ?_⟩⟩
    · unfold outEnd
      cases hp : D.positive p <;> simp only [hp, Bool.not_false] at p1 p3 <;>
        simp only [if_true, if_false, Bool.false_eq_true, p1, p3]
    · unfold inEnd
      cases hq : D.positive q <;> simp only [hq, Bool.not_true] at q1 q3 <;>
        simp only [if_true, if_false, Bool.false_eq_true, q1, q3, Bool.not_false, Bool.not_true]

/-- The corners of a region with one boundary cycle are reached from each other by passing to the
next corner. -/
theorem sameCycle_of_card_boundaryCycles {R : D.Region} (hR : Nat.card (D.boundaryCycles R) = 1)
    {σ : Equiv.Perm (Fin m × ZMod 4)} (hσ : ∀ d, σ d = faceNext edge d) {c c' : Fin m × ZMod 4}
    (hc : cornerRegion e c = R) (hc' : cornerRegion e c' = R) : σ.SameCycle c c' := by
  let f : D.boundaryCycles R → Option (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    Quot.lift (fun d => (startCorner e d.1).map (Quotient.mk _)) fun d d' hdd' => by
      rw [startCorner_of_boundaryTurn h hdd']
      cases startCorner e d.1 with
      | none => rfl
      | some x =>
        refine congrArg some (Quotient.sound ?_)
        show σ.SameCycle x (faceNext edge x)
        rw [← hσ]
        exact ⟨1, rfl⟩
  obtain ⟨d, hd, hdR⟩ := exists_startCorner h c
  obtain ⟨d', hd', hdR'⟩ := exists_startCorner h c'
  have : Subsingleton (Quot (D.boundaryTurn R)) := (Nat.card_eq_one_iff_unique.1 hR).1
  have key := congrArg f (Subsingleton.elim (Quot.mk _ ⟨d, hdR.trans hc⟩ : D.boundaryCycles R)
    (Quot.mk _ ⟨d', hdR'.trans hc'⟩))
  have key' : (startCorner e d).map (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) =
    (startCorner e d').map (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) := key
  rw [hd, hd'] at key'
  exact Quotient.exact (Option.some.inj key')

end Published2.Links.HeegaardDiagram
