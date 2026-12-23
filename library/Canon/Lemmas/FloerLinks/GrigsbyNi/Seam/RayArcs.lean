/-
Plane diagrams with numbered meetings with a ray and numbered crossings, and the arcs at them.
-/
import Canon.Lemmas.Diagram.AnnularExists
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.NextPoint
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.StrandCode

/-!
# The arcs at the nodes of a plane diagram with a ray

Let the meetings of a plane diagram with a ray and its crossings be numbered.  In a code marked on
the diagram every parameter point lies on one arc, the arc that contains it or starts there.  It
is constant up to the next crossing, where it ends at the incoming dart.

## Main definitions and results

* `FloerLinks.GrigsbyNi.Seam.IsRayData`: the numbering, with every curve meeting the ray.
* `FloerLinks.GrigsbyNi.Seam.IsArcAt`: the arc at a parameter point, with its uniqueness and
  its two continuation rules.
-/

open Diagram Reidemeister

namespace FloerLinks.GrigsbyNi.Seam

variable {k n m : ℕ}

/-- The period of every curve of a plane diagram. -/
noncomputable def period (k : ℕ) : Fin k → ℝ := fun _ => 2 * Real.pi

/-- Points of the circles are the same for the two ways of saying it. -/
theorem samePoint_iff {x y : Fin k × ℝ} :
    SamePoint (period k) x y ↔ SameParam y.1 x.1 y.2 x.2 := by
  constructor
  · rintro ⟨h, l, hl⟩
    exact ⟨h.symm, l, by rw [hl]; simp [period]⟩
  · rintro ⟨h, l, hl⟩
    exact ⟨h.symm, l, by simp only [period]; linarith⟩

/-- The parameter point of a node. -/
def pos (x : Fin n → Fin k × ℝ) (pt : Fin m → Bool → Fin k × ℝ) : Node n m → Fin k × ℝ :=
  Sum.elim x fun q => pt q.1 q.2

/-- The meetings of `P` with the ray of angle `α` are numbered outwards by `x`, the crossings by
`pt`, with the overcrossing first, and every curve meets the ray. -/
structure IsRayData (P : PlaneDiagram k) (α : ℝ) (x : Fin n → Fin k × ℝ)
    (pt : Fin m → Bool → Fin k × ℝ) : Prop where
  avoid : ∀ i t, P i t ≠ 0
  mono : StrictMono fun j => ‖P (x j).1 (x j).2‖
  ray : ∀ j, ∃ r > 0, P (x j).1 (x j).2 = AnnularPD.rayPoint α r
  hits : ∀ i t, (∃ r > 0, P i t = AnnularPD.rayPoint α r) →
    ∃ j, SameParam i (x j).1 t (x j).2
  transverse : ∀ j, planeDet (deriv (P (x j).1) (x j).2) (P (x j).1 (x j).2) ≠ 0
  off : ∀ j, P (x j).1 (x j).2 ∉ P.crossings
  shadow : ∀ c, P (pt c true).1 (pt c true).2 = P (pt c false).1 (pt c false).2
  branches : ∀ c, ¬ SameParam (pt c true).1 (pt c false).1 (pt c true).2 (pt c false).2
  over : ∀ c, P.IsOver (pt c true).1 (pt c true).2
  bij : Set.BijOn (fun c => P (pt c true).1 (pt c true).2) Set.univ P.crossings
  meets : ∀ i, ∃ j, (x j).1 = i

namespace IsRayData

variable {P : PlaneDiagram k} {α : ℝ} {x : Fin n → Fin k × ℝ} {pt : Fin m → Bool → Fin k × ℝ}

theorem apply_eq (h : IsRayData P α x pt) (c : Fin m) (b : Bool) :
    P (pt c b).1 (pt c b).2 = P (pt c true).1 (pt c true).2 := by
  cases b
  · exact (h.shadow c).symm
  · rfl

theorem mem_crossings (h : IsRayData P α x pt) (c : Fin m) (b : Bool) :
    P (pt c b).1 (pt c b).2 ∈ P.crossings :=
  h.apply_eq c b ▸ h.bij.mapsTo (Set.mem_univ c)

/-- Different nodes are different points of the circles. -/
theorem pos_inj (h : IsRayData P α x pt) (q q' : Node n m)
    (hs : SamePoint (period k) (pos x pt q) (pos x pt q')) : q = q' := by
  have he : P (pos x pt q).1 (pos x pt q).2 = P (pos x pt q').1 (pos x pt q').2 :=
    (P.apply_eq_of_sameParam (samePoint_iff.1 hs)).symm
  rcases q with j | ⟨c, b⟩ <;> rcases q' with j' | ⟨c', b'⟩
  · exact congrArg Sum.inl (h.mono.injective (congrArg norm he))
  · exact absurd (he ▸ h.mem_crossings c' b') (h.off j)
  · exact absurd (he.symm ▸ h.mem_crossings c b) (h.off j')
  · simp only [pos, Sum.elim_inr] at he hs
    rw [h.apply_eq, h.apply_eq c'] at he
    obtain rfl : c = c' := h.bij.injOn (Set.mem_univ c) (Set.mem_univ c') he
    refine congrArg (fun b => Sum.inr (c, b)) ?_
    have hs' := samePoint_iff.1 hs
    cases b <;> cases b' <;> first
      | rfl
      | exact absurd hs' (h.branches c)
      | exact absurd hs'.symm (h.branches c)

/-- A crossing is a node. -/
theorem exists_node (h : IsRayData P α x pt) {i : Fin k} {t : ℝ} (hc : P i t ∈ P.crossings) :
    ∃ c b, SamePoint (period k) (pt c b) (i, t) := by
  obtain ⟨c, -, he⟩ := h.bij.surjOn hc
  rcases P.sameParam_or_sameParam (h.shadow c) he.symm (h.branches c) with h1 | h1
  · exact ⟨c, true, samePoint_iff.2 h1⟩
  · exact ⟨c, false, samePoint_iff.2 h1⟩

end IsRayData

variable {D : PD} {o : D.Orientation} {P : PlaneDiagram k} {comp : D.Dart → Fin k}
  {par : D.Dart → ℝ} {loop : Fin D.loops → Fin k}

/-- The arc at a parameter point: the arc that contains it or starts at it. -/
def IsArcAt (D : PD) (o : D.Orientation) (P : PlaneDiagram k) (comp : D.Dart → Fin k)
    (par : D.Dart → ℝ) (loop : Fin D.loops → Fin k) (y : Fin k × ℝ) (a : D.Edge) : Prop :=
  (∃ d, o.out d = true ∧ a = D.edgeOf d ∧ ∃ θ ≥ 0, SameParam (comp d) y.1 (par d + θ) y.2 ∧
      ∀ τ ∈ Set.Ioc 0 θ, P (comp d) (par d + τ) ∉ P.crossings) ∨
    ∃ l, loop l = y.1 ∧ a = Sum.inr l

/-- The two ends of an arc give one arc. -/
theorem edgeOf_edge_eq (D : PD) (d : D.Dart) : D.edgeOf (D.edge d) = D.edgeOf d :=
  congrArg Sum.inl (Quotient.sound ((D.edgeSetoid_iff _ _).2 (Or.inr (D.edge_edge d).symm)))

theorem apply_add_eq (P : PlaneDiagram k) {i i' : Fin k} {s s' : ℝ} (hs : SameParam i i' s s')
    (u : ℝ) : P i (s + u) = P i' (s' + u) :=
  P.apply_eq_of_sameParam ⟨hs.1, hs.2.choose, by linarith [hs.2.choose_spec]⟩

/-- A curve without crossings carries no dart. -/
theorem comp_ne_loop (hm : D.IsMarking o P comp par)
    (hfree : ∀ l t, P (loop l) t ∉ P.crossings) (d : D.Dart) (l : Fin D.loops) :
    comp d ≠ loop l := fun h => hfree l (par d) (h ▸ hm.mem_crossings d)

/-- **The arc at a parameter point is unique.** -/
theorem IsArcAt.unique (hm : D.IsMarking o P comp par) (hl : Function.Injective loop)
    (hfree : ∀ l t, P (loop l) t ∉ P.crossings) {y : Fin k × ℝ} {a a' : D.Edge}
    (h : IsArcAt D o P comp par loop y a) (h' : IsArcAt D o P comp par loop y a') : a = a' := by
  rcases h with ⟨d, hd, rfl, θ, hθ, hs, hf⟩ | ⟨l, hy, rfl⟩ <;>
    rcases h' with ⟨d', hd', rfl, θ', hθ', hs', hf'⟩ | ⟨l', hy', rfl⟩
  · suffices key : ∀ d d', o.out d = true → o.out d' = true → ∀ θ θ', 0 ≤ θ → θ ≤ θ' →
        SameParam (comp d) (comp d') (par d + θ) (par d' + θ') →
          (∀ τ ∈ Set.Ioc 0 θ', P (comp d') (par d' + τ) ∉ P.crossings) → d' = d by
      rcases le_total θ θ' with hle | hle
      · rw [key d d' hd hd' θ θ' hθ hle (hs.trans hs'.symm) hf']
      · rw [key d' d hd' hd θ' θ hθ' hle (hs'.trans hs.symm) hf]
    intro d d' hd hd' θ θ' hθ hle hs hf'
    obtain ⟨e, l, hl'⟩ := hs
    rcases hle.lt_or_eq with hlt | rfl
    · refine absurd ?_ (hf' (θ' - θ) ⟨sub_pos.2 hlt, by linarith⟩)
      rw [← e, show par d' + (θ' - θ) = par d - (l : ℝ) * (2 * Real.pi) by linarith,
        show P (comp d) (par d - l * (2 * Real.pi)) = P (comp d) (par d) from
          (P.periodic (comp d)).sub_int_mul_eq _]
      exact hm.mem_crossings d
    · rcases hm.eq_or_eq_opp (d := d) (d' := d') ⟨e, l, by linarith⟩ with h1 | h1
      · exact h1
      · rw [h1, o.out_opp, hd] at hd'
        exact absurd hd' Bool.false_ne_true
  · exact absurd (hs.1.trans hy'.symm) (comp_ne_loop hm hfree d l')
  · exact absurd (hs'.1.trans hy.symm) (comp_ne_loop hm hfree d' l)
  · rw [hl (hy.trans hy'.symm)]

/-- **Up to the next crossing the arc stays.** -/
theorem IsArcAt.mono {i : Fin k} {t t' : ℝ} {a : D.Edge}
    (h : IsArcAt D o P comp par loop (i, t) a) (ht : t ≤ t')
    (hno : ∀ u ∈ Set.Ioc t t', P i u ∉ P.crossings) :
    IsArcAt D o P comp par loop (i, t') a := by
  rcases h with ⟨d, hd, rfl, θ, hθ, hs, hf⟩ | hl
  · dsimp only at hs
    refine Or.inl ⟨d, hd, rfl, θ + (t' - t), by linarith,
      ⟨hs.1, hs.2.choose, by linarith [hs.2.choose_spec]⟩, fun τ hτ => ?_⟩
    rcases le_or_gt τ θ with hle | hgt
    · exact hf τ ⟨hτ.1, hle⟩
    · rw [show par d + τ = par d + θ + (τ - θ) by ring, apply_add_eq P hs]
      exact hno _ ⟨by linarith, by linarith [hτ.2]⟩
  · exact Or.inr hl

/-- **An arc ends at the next crossing at the incoming dart.** -/
theorem IsArcAt.exists_dart (hm : D.IsMarking o P comp par)
    (hfree : ∀ l t, P (loop l) t ∉ P.crossings) {i : Fin k} {t t' : ℝ} {a : D.Edge}
    (h : IsArcAt D o P comp par loop (i, t) a) (ht : t < t')
    (hno : ∀ u ∈ Set.Ioo t t', P i u ∉ P.crossings) (hc : P i t' ∈ P.crossings) :
    ∃ d, o.out d = false ∧ a = D.edgeOf d ∧ SameParam (comp d) i (par d) t' := by
  rcases h with ⟨d, hd, rfl, θ, hθ, hs, hf⟩ | ⟨l, hl, -⟩
  · dsimp only at hs
    obtain ⟨δ, hδ, hδs, hδf⟩ := hm.2.2.2.2.2.1 d hd
    set L := θ + (t' - t) with hL
    have hmove : ∀ τ, P (comp d) (par d + τ) = P i (t + (τ - θ)) := fun τ => by
      rw [show par d + τ = par d + θ + (τ - θ) by ring, apply_add_eq P hs]
    have h1 : δ ≤ L := by
      by_contra hlt
      refine hδf L ⟨by linarith, not_le.1 hlt⟩ ?_
      rw [hmove, hL, show t + (θ + (t' - t) - θ) = t' by ring]
      exact hc
    have h2 : L ≤ δ := by
      by_contra hlt
      have hmem : P (comp d) (par d + δ) ∈ P.crossings :=
        P.apply_eq_of_sameParam hδs ▸ hm.mem_crossings _
      rcases le_or_gt δ θ with hle | hgt
      · exact hf δ ⟨hδ, hle⟩ hmem
      · rw [hmove] at hmem
        exact hno _ ⟨by linarith, by linarith [not_le.1 hlt]⟩ hmem
    refine ⟨D.edge d, by rw [o.out_edge, hd]; rfl, (edgeOf_edge_eq D d).symm, hδs.trans ?_⟩
    obtain ⟨e, l, hl⟩ := hs
    exact ⟨e, l, by linarith [le_antisymm h1 h2]⟩
  · exact absurd (hl ▸ hc) (hfree l t')

/-- Every parameter point has an arc. -/
theorem exists_isArcAt (hm : D.IsMarking o P comp par)
    (hloop : ∀ i, (∀ t, P i t ∉ P.crossings) → ∃ l, loop l = i) (i : Fin k) (t : ℝ) :
    ∃ a, IsArcAt D o P comp par loop (i, t) a := by
  by_cases hfr : ∀ s, P i s ∉ P.crossings
  · obtain ⟨l, hl⟩ := hloop i hfr
    exact ⟨_, Or.inr ⟨l, hl, rfl⟩⟩
  push Not at hfr
  by_cases hc : P i t ∈ P.crossings
  · obtain ⟨c, -, he⟩ := hm.2.2.2.2.1.surjOn hc
    obtain ⟨d, hd⟩ : ∃ d, SameParam (comp d) i (par d) t := by
      rcases P.sameParam_or_sameParam (hm.2.1 c).1 he.symm (hm.2.1 c).2 with h1 | h1
      · exact ⟨(c, 0), h1.symm⟩
      · exact ⟨(c, 1), h1.symm⟩
    cases hout : o.out d
    · refine ⟨_, Or.inl ⟨D.opp d, by rw [o.out_opp, hout]; rfl, rfl, 0, le_rfl,
        by simpa [(hm.1 d).1, (hm.1 d).2] using hd, fun τ hτ => absurd hτ (by simp)⟩⟩
    · exact ⟨_, Or.inl ⟨d, hout, rfl, 0, le_rfl, by simpa using hd,
        fun τ hτ => absurd hτ (by simp)⟩⟩
  · obtain ⟨d, hd, hdi, θ, hθ, hs, hf⟩ := hm.exists_arc hc hfr
    exact ⟨_, Or.inl ⟨d, hd, rfl, θ, hθ.le, hs.symm, hf⟩⟩

/-- The arc of the side of a meeting is the arc at the meeting. -/
theorem isArcAt_of_isMeeting {γ : List D.Side} {hγ : D.IsPuncturePath γ} {i : Fin k} {t : ℝ}
    {σ : D.Side} (hσ : AnnularPD.IsMeeting ⟨D, γ, hγ⟩ o P comp par loop i t σ) :
    IsArcAt D o P comp par loop (i, t) (D.sideEdge σ) := by
  rcases σ with d | ⟨l, b⟩
  · obtain ⟨hd, -, θ, hθ, hs, hf⟩ := hσ
    refine Or.inl ⟨_, hd, ?_, θ, hθ.le, hs.symm, hf⟩
    split_ifs
    · rfl
    · exact (edgeOf_edge_eq D d).symm
  · exact Or.inr ⟨l, hσ.1, rfl⟩

end FloerLinks.GrigsbyNi.Seam
