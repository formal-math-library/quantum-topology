/-
Potentials on the tetrahedra of a triangulation with given factors at the faces.
-/
import Canon.Lemmas.KnotResurgence.PotentialHolonomy
import Canon.Lemmas.Links3.ThreeDIndex.EdgeHolonomy

/-!
# Potentials with given factors

Group elements at the faces of an oriented ideal triangulation are the factors of a potential when,
and only when, they multiply to one around every edge.  On the open tetrahedra the potential is one,
on a face it is one from the first side and the factor from the second, and around an edge it is
found by going from wedge to wedge.

## Main results

* `TuraevViro.GluedTetrahedra.PotentialHolonomy.exists_isPotential`
* `TuraevViro.GluedTetrahedra.PotentialHolonomy.IsPotential.deckHolonomy_eq_one`
-/

noncomputable section

open Equiv Published3 SpineCalculus

namespace TuraevViro.GluedTetrahedra.PotentialHolonomy

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G : Type*} [Group G]

/-- The factor at the side through which a wedge is left. -/
def wedgeFactor (deck : T.Face → G) (s : T.Wedge) : G :=
  sideHolonomy deck s.1 (s.2.1 2)

section Wedges

variable (h : T.IsOrientedIdeal) (deck : T.Face → G)

/-- Backwards the factor is inverted. -/
theorem wedgeFactor_reverse_nextWedge (s : T.Wedge) :
    wedgeFactor deck (Wedge.reverse T (nextWedge h s)) = (wedgeFactor deck s)⁻¹ := by
  have h3 : ((Wedge.reverse T (nextWedge h s)).1, (Wedge.reverse T (nextWedge h s)).2.1 2) =
      T.neighbourSide s.1 (s.2.1 2) := by
    rw [← nextWedge_three h s]
    rfl
  rw [wedgeFactor, wedgeFactor, show sideHolonomy deck (Wedge.reverse T (nextWedge h s)).1
      ((Wedge.reverse T (nextWedge h s)).2.1 2) = sideHolonomy deck
        (T.neighbourSide s.1 (s.2.1 2)).1 (T.neighbourSide s.1 (s.2.1 2)).2 from
      congrArg (fun x : T.Tet × Fin 4 => sideHolonomy deck x.1 x.2) h3,
    sideHolonomy, sideHolonomy, neighbourSide]
  generalize T.side.symm (s.1, s.2.1 2) = y
  obtain ⟨f, _ | _⟩ := y <;> simp

/-- The passage to the next wedge, which multiplies by the factor of the side. -/
def passage : Perm (T.Wedge × G) where
  toFun x := (nextWedgePerm h x.1, x.2 * wedgeFactor deck x.1)
  invFun x := ((nextWedgePerm h).symm x.1, x.2 * (wedgeFactor deck ((nextWedgePerm h).symm x.1))⁻¹)
  left_inv x := by simp
  right_inv x := by simp

/-- Repeated passages multiply the factors. -/
theorem passage_pow (x : T.Wedge × G) (n : ℕ) :
    (passage h deck ^ n) x = ((nextWedgePerm h ^ n) x.1, x.2 * ((List.range n).map fun i =>
      sideHolonomy deck ((turnAtEdge T)^[i] (x.1.1, x.1.2.1)).1
        (((turnAtEdge T)^[i] (x.1.1, x.1.2.1)).2 2)).prod) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, List.prod_range_succ, pow_succ', ← mul_assoc,
      IdealShapes.turnAtEdge_iterate h]
    rfl

variable {deck}

/-- A passage that returns to its wedge returns to its group element. -/
theorem passage_pow_eq (hd : ∀ x, deckHolonomy deck x = 1) {x : T.Wedge × G} {n : ℕ}
    (hn : (nextWedgePerm h ^ n) x.1 = x.1) : (passage h deck ^ n) x = x := by
  have hp : (passage h deck)^[wedgePeriod h x.1] x = x := by
    have h' := hd (x.1.1, x.1.2.1)
    rw [deckHolonomy, IdealShapes.minimalPeriod_turnAtEdge h x.1] at h'
    rw [← Perm.coe_pow, passage_pow, h', mul_one, pow_wedgePeriod]
  rw [Perm.coe_pow] at hn ⊢
  exact Function.IsPeriodicPt.trans_dvd hp (Function.IsPeriodicPt.minimalPeriod_dvd hn)

/-- A passage in one direction or the other joins the members of a cycle. -/
theorem sameCycle_fst {x y : T.Wedge × G} (hxy : (passage h deck).SameCycle x y) :
    (nextWedgePerm h).SameCycle x.1 y.1 ∧
      ∃ n : ℕ, (passage h deck ^ n) x = y ∨ (passage h deck ^ n) y = x := by
  obtain ⟨k, hk⟩ := hxy
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast] at hk
    refine ⟨⟨n, ?_⟩, n, Or.inl hk⟩
    rw [← hk, passage_pow, zpow_natCast]
  · rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq] at hk
    refine ⟨Perm.SameCycle.symm ⟨n, ?_⟩, n, Or.inr hk.symm⟩
    rw [hk, passage_pow, zpow_natCast]

/-- A cycle of passages meets every wedge of its cycle. -/
theorem exists_sameCycle {x : T.Wedge × G} {s : T.Wedge} (hs : (nextWedgePerm h).SameCycle x.1 s) :
    ∃ g, (passage h deck).SameCycle x (s, g) := by
  obtain ⟨n, rfl⟩ := hs.exists_nat_pow_eq
  exact ⟨_, n, (congrArg (· x) (zpow_natCast (passage h deck) n)).trans (passage_pow h deck x n)⟩

/-- In a cycle of passages every wedge has one group element. -/
theorem eq_of_sameCycle (hd : ∀ x, deckHolonomy deck x = 1) {x y : T.Wedge × G}
    (hxy : (passage h deck).SameCycle x y) (e : x.1 = y.1) : x = y := by
  obtain ⟨-, n, rfl | rfl⟩ := sameCycle_fst h hxy
  · rw [passage_pow] at e
    exact (passage_pow_eq h hd e.symm).symm
  · rw [passage_pow] at e
    exact passage_pow_eq h hd e

/-- The wedges at one edge are in one cycle or reversed. -/
theorem sameCycle_or_reverse {s s' : T.Wedge} (e : edgeAtWedge s = edgeAtWedge s') :
    (nextWedgePerm h).SameCycle s s' ∨ (nextWedgePerm h).SameCycle s (Wedge.reverse T s') := by
  have he : CuspVertex.edge T (T.vertexAt (Wedge.corner T s)) =
      CuspVertex.edge T (T.vertexAt (Wedge.corner T s')) := e
  rcases CuspVertex.eq_or_opposite he with e | e
  · exact Or.inl (sameCycle_of_vertexAt_eq h e.symm)
  · refine Or.inr (sameCycle_of_vertexAt_eq h ?_)
    have hopp : ∀ v : T.CuspVertex, CuspVertex.opposite T (CuspVertex.opposite T v) = v := by
      rintro ⟨x⟩
      rfl
    rw [← hopp (T.vertexAt (Wedge.corner T s)), ← e]
    rfl

/-- **Values on the wedges** that differ by the factors and do not depend on the direction of the
edge. -/
theorem exists_wedgeValue (hd : ∀ x, deckHolonomy deck x = 1) : ∃ v : T.Wedge → G,
    (∀ s, v (nextWedge h s) = v s * wedgeFactor deck s) ∧ ∀ s, v (Wedge.reverse T s) = v s := by
  have hr : ∀ e : T.Edge, ∃ r : T.Wedge, edgeAtWedge r = e := fun e => by
    obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep e
    obtain ⟨π, hπ, rfl⟩ : ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ leadingEdge π = a :=
      (by decide +kernel : ∀ a : TetEdge, ∃ π : Perm (Fin 4),
        Perm.sign π = 1 ∧ leadingEdge π = a) a
    exact ⟨(t, ⟨π, hπ⟩), rfl⟩
  choose r hr using hr
  let P (s : T.Wedge) (g : G) : Prop :=
    (passage h deck).SameCycle (r (edgeAtWedge s), 1) (s, g) ∨
      (passage h deck).SameCycle (r (edgeAtWedge s), 1) (Wedge.reverse T s, g)
  have hex : ∀ s, ∃ g, P s g := fun s => by
    rcases sameCycle_or_reverse h (hr (edgeAtWedge s)) with hs | hs
    · exact (exists_sameCycle h (x := (r (edgeAtWedge s), 1)) hs).imp fun g => Or.inl
    · exact (exists_sameCycle h (x := (r (edgeAtWedge s), 1)) hs).imp fun g => Or.inr
  have huniq : ∀ s g g', P s g → P s g' → g = g' := fun s g g' hg hg' => by
    rcases hg with hg | hg <;> rcases hg' with hg' | hg'
    · exact congrArg Prod.snd (eq_of_sameCycle h hd (hg.symm.trans hg') rfl)
    · exact absurd (sameCycle_fst h (hg.symm.trans hg')).1 (not_sameCycle_reverse h s)
    · exact absurd (sameCycle_fst h (hg'.symm.trans hg)).1 (not_sameCycle_reverse h s)
    · exact congrArg Prod.snd (eq_of_sameCycle h hd (hg.symm.trans hg') rfl)
  choose v hv using hex
  refine ⟨v, fun s => huniq (nextWedge h s) _ _ (hv _) ?_, fun s => huniq _ _ _ (hv _) ?_⟩
  · have e : edgeAtWedge (nextWedge h s) = edgeAtWedge s := edgeAtWedge_nextWedge h s
    simp only [P, e]
    refine (hv s).imp (fun hs => ?_) fun hs => ?_
    · exact Perm.sameCycle_apply_right.2 hs
    · refine Perm.sameCycle_apply_right.1 ?_
      refine hs.trans (Eq.sameCycle (Prod.ext (nextWedge_reverse_nextWedge h s).symm ?_) _)
      show v s = v s * wedgeFactor deck s * wedgeFactor deck (Wedge.reverse T (nextWedge h s))
      rw [wedgeFactor_reverse_nextWedge, mul_inv_cancel_right]
  · have e : edgeAtWedge (Wedge.reverse T s) = edgeAtWedge s :=
      congrArg (T.edge s.1) ((by decide +kernel : ∀ π : Perm (Fin 4),
        leadingEdge (π * (swap 0 1 * swap 2 3)) = leadingEdge π) _)
    simp only [P, e, Wedge.reverse_reverse]
    exact (hv s).symm

end Wedges

/-- The point `p` lies on the edge of the wedge `s`. -/
def OnWedge (p : Point T) (s : T.Wedge) : Prop :=
  s.1 = p.1 ∧ p.2.1 (s.2.1 2) = 0 ∧ p.2.1 (s.2.1 3) = 0

/-- A point has at most two coordinates zero, as the corners are cut off. -/
theorem OnWedge.eq_or_eq {p : Point T} {s : T.Wedge} (hs : OnWedge p s) (h : T.IsOrientedIdeal)
    {a : Fin 4} (ha : p.2.1 a = 0) : a = s.2.1 2 ∨ a = s.2.1 3 := by
  obtain ⟨i, rfl⟩ := s.2.1.surjective a
  have h1 : ∑ i, p.2.1 (s.2.1 i) = 1 := (Equiv.sum_comp s.2.1 p.2.1).trans p.2.2.1.2
  rw [Fin.sum_univ_four, hs.2.1, hs.2.2] at h1
  have h2 : ∀ j, p.2.1 (s.2.1 j) ≤ 2 / 3 := fun j => p.2.2.2 _ (h.1 _ _)
  have h3 := h2 0
  have h4 := h2 1
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at ha
    linarith
  · simp only [Fin.mk_one, Fin.isValue] at ha
    linarith
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A point of an edge lies on one wedge, up to reversal. -/
theorem OnWedge.eq_or_reverse {p : Point T} {s s' : T.Wedge} (hs : OnWedge p s)
    (h : T.IsOrientedIdeal) (hs' : OnWedge p s') : s' = s ∨ s' = Wedge.reverse T s := by
  have key : ∀ π π' : Perm (Fin 4), Perm.sign π = 1 → Perm.sign π' = 1 → (π' 2 = π 2 ∨ π' 2 = π 3) →
      (π' 3 = π 2 ∨ π' 3 = π 3) → π' = π ∨ π' = π * (swap 0 1 * swap 2 3) := by decide +kernel
  exact (key _ _ s.2.2 s'.2.2 (hs.eq_or_eq h hs'.2.1) (hs.eq_or_eq h hs'.2.2)).imp
    (fun e => Prod.ext (hs'.1.trans hs.1.symm) (Subtype.ext e))
    fun e => Prod.ext (hs'.1.trans hs.1.symm) (Subtype.ext e)

/-- Two coordinates of a point that are zero give a wedge. -/
theorem exists_onWedge {p : Point T} {a b : Fin 4} (hab : a ≠ b) (ha : p.2.1 a = 0)
    (hb : p.2.1 b = 0) : ∃ s, OnWedge p s ∧ s.2.1 2 = a ∧ s.2.1 3 = b := by
  obtain ⟨π, hπ, rfl, rfl⟩ := (by decide +kernel : ∀ a b : Fin 4, a ≠ b → ∃ π : Perm (Fin 4),
    Perm.sign π = 1 ∧ π 2 = a ∧ π 3 = b) a b hab
  exact ⟨(p.1, ⟨π, hπ⟩), ⟨rfl, ha, hb⟩, rfl, rfl⟩

variable {deck : T.Face → G}

open Classical in
/-- **Potentials with given factors**: group elements at the faces of an oriented ideal
triangulation that multiply to one around every edge are the factors of a potential, which is one at
the centres of the tetrahedra. -/
theorem exists_isPotential (h : T.IsOrientedIdeal) (hd : ∀ x, deckHolonomy deck x = 1) :
    ∃ D : Point T → G, IsPotential deck D ∧ ∀ t, D (centrePoint t) = 1 := by
  obtain ⟨v, hv, hv'⟩ := exists_wedgeValue h hd
  -- the faces that have a point on their second side
  let F (p : Point T) (f : T.Face) : Prop :=
    p.1 = (T.side (f, true)).1 ∧ p.2.1 (T.side (f, true)).2 = 0
  let D (p : Point T) : G := if hp : ∃ s, OnWedge p s then v hp.choose else
    if hp : ∃ f, F p f then deck hp.choose else 1
  have hW : ∀ p s, OnWedge p s → D p = v s := fun p s hs => by
    have hp : ∃ s, OnWedge p s := ⟨s, hs⟩
    rw [show D p = v hp.choose from dif_pos hp]
    rcases hs.eq_or_reverse h hp.choose_spec with e | e
    · rw [e]
    · rw [e, hv']
  have hF : ∀ p f, (¬∃ s, OnWedge p s) → F p f → D p = deck f := fun p f h1 h2 => by
    have hp : ∃ f, F p f := ⟨f, h2⟩
    rw [show D p = if hp : ∃ f, F p f then deck hp.choose else 1 from dif_neg h1, dif_pos hp]
    by_contra hne
    have h3 := hp.choose_spec
    generalize hp.choose = f' at h3 hne
    refine h1 ((exists_onWedge (fun e => hne ?_) h2.2 h3.2).imp fun s => And.left)
    exact congrArg (fun x : T.Face × Bool => deck x.1)
      (T.side.injective (Prod.ext (h2.1.symm.trans h3.1) e)).symm
  have hF' : ∀ p, (¬∃ s, OnWedge p s) → (¬∃ f, F p f) → D p = 1 := fun p h1 h2 => by
    rw [show D p = if hp : ∃ f, F p f then deck hp.choose else 1 from dif_neg h1, dif_neg h2]
  refine ⟨D, fun f p q hs => ?_, fun t => hF' _ ?_ ?_⟩
  · have hq : ∀ b, q.2.1 (T.perm f b) = p.2.1 b := fun b => by rw [hs.2.2.2]; simp
    by_cases hp : ∃ b, (T.side (f, false)).2 ≠ b ∧ p.2.1 b = 0
    · obtain ⟨b, hab, hb⟩ := hp
      obtain ⟨s, hs1, hs2, hs3⟩ := exists_onWedge hab hs.2.1 hb
      have e : s.1 = (T.side (f, false)).1 := hs1.1.trans hs.1
      have hg : T.gluingPerm s.1 (s.2.1 2) = T.perm f := by
        rw [e, hs2, T.gluingPerm_side_false]
      have hn : OnWedge q (nextWedge h s) := by
        refine ⟨?_, ?_, ?_⟩
        · show (T.neighbourSide s.1 (s.2.1 2)).1 = q.1
          rw [e, hs2, T.neighbourSide_side_false, hs.2.2.1]
        · show q.2.1 (T.gluingPerm s.1 (s.2.1 2) (s.2.1 3)) = 0
          rw [hg, hq, hs1.2.2]
        · show q.2.1 (T.gluingPerm s.1 (s.2.1 2) (s.2.1 2)) = 0
          rw [hg, hq, hs1.2.1]
      rw [hW p s hs1, hW q _ hn, hv, wedgeFactor, e, hs2, sideHolonomy, T.side.symm_apply_apply]
      rfl
    · have hz : ∀ b, p.2.1 b = 0 → b = (T.side (f, false)).2 := fun b hb => by
        by_contra hne
        exact hp ⟨b, Ne.symm hne, hb⟩
      have hz' : ∀ b, q.2.1 b = 0 → b = T.perm f (T.side (f, false)).2 := fun b hb =>
        (T.perm f).symm_apply_eq.1 (hz _ (by rw [← hq, Equiv.apply_symm_apply, hb]))
      rw [hF' p ?_ ?_, hF q f ?_ ⟨hs.2.2.1, by rw [← T.perm_apex, hq, hs.2.1]⟩, one_mul]
      · exact fun ⟨s, hs1⟩ => absurd (s.2.1.injective ((hz' _ hs1.2.1).trans (hz' _ hs1.2.2).symm))
          (by decide)
      · exact fun ⟨s, hs1⟩ => absurd (s.2.1.injective ((hz _ hs1.2.1).trans (hz _ hs1.2.2).symm))
          (by decide)
      · exact fun ⟨f', hf'⟩ => absurd (congrArg Prod.snd (T.side.injective
          (Prod.ext (hf'.1.symm.trans hs.1) (hz _ hf'.2)))) Bool.noConfusion
  · exact fun ⟨s, hs⟩ => absurd hs.2.1 (by simp [centrePoint, towardsSide])
  · exact fun ⟨f, hf⟩ => absurd hf.2 (by simp [centrePoint, towardsSide])

/-- The coordinates of the middle of the first edge of a tetrahedron. -/
private def middle : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]

/-- The middle of the edge from `π 0` to `π 1` of a tetrahedron. -/
def edgeMiddle (x : T.Tet × Perm (Fin 4)) : Point T :=
  have h : ∀ b, 0 ≤ middle b ∧ middle b ≤ 2 / 3 := fun b => by
    fin_cases b <;> norm_num [middle]
  ⟨x.1, middle ∘ x.2.symm, ⟨fun a => (h _).1, (Equiv.sum_comp x.2.symm middle).trans (by
    norm_num [middle, Fin.sum_univ_succ])⟩, fun a _ => (h _).2⟩

/-- Around an edge the factors of the sides are quotients of the potential at the middle. -/
theorem sideHolonomy_eq {D : Point T → G} (hD : IsPotential deck D) (y : T.Tet × Perm (Fin 4)) :
    sideHolonomy deck y.1 (y.2 2) =
      (D (edgeMiddle y))⁻¹ * D (edgeMiddle (turnAtEdge T y)) := by
  have hm : middle ∘ Equiv.swap 2 3 = middle := by
    funext b
    fin_cases b <;> simp [middle, Equiv.swap_apply_def]
  have hturn : (edgeMiddle (turnAtEdge T y)).2.1 =
      middle ∘ y.2.symm ∘ (T.gluingPerm y.1 (y.2 2)).symm := by
    conv_rhs => rw [← hm]
    rfl
  have h : T.side (T.side.symm (y.1, y.2 2)) = (y.1, y.2 2) := T.side.apply_symm_apply _
  have hside : (edgeMiddle (turnAtEdge T y)).1 = (T.neighbourSide y.1 (y.2 2)).1 := rfl
  rw [neighbourSide] at hside
  rw [gluingPerm] at hturn
  rw [sideHolonomy]
  generalize T.side.symm (y.1, y.2 2) = u at h hturn hside
  obtain ⟨f, _ | _⟩ := u
  · have hs : Step f (edgeMiddle y) (edgeMiddle (turnAtEdge T y)) := by
      refine ⟨congrArg Prod.fst h.symm, ?_, hside, hturn⟩
      rw [h]
      simp [edgeMiddle, middle]
    simp [hD f _ _ hs]
  · have hs : Step f (edgeMiddle (turnAtEdge T y)) (edgeMiddle y) := by
      refine ⟨hside, ?_, congrArg Prod.fst h.symm, ?_⟩
      · rw [hturn]
        simp [T.perm_apex, h, middle]
      · rw [hturn]
        funext a
        simp [edgeMiddle]
    simp [hD f _ _ hs]

/-- **The factors of a potential** multiply to one around every edge. -/
theorem IsPotential.deckHolonomy_eq_one {D : Point T → G} (hD : IsPotential deck D)
    (x : T.Tet × Perm (Fin 4)) : deckHolonomy deck x = 1 := by
  have key : ∀ n, ((List.range n).map fun i => sideHolonomy deck
      ((turnAtEdge T)^[i] x).1 (((turnAtEdge T)^[i] x).2 2)).prod =
        (D (edgeMiddle x))⁻¹ * D (edgeMiddle ((turnAtEdge T)^[n] x)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', List.prod_range_succ, ih, sideHolonomy_eq hD, mul_assoc,
        mul_inv_cancel_left]
  rw [deckHolonomy, key, Function.iterate_minimalPeriod, inv_mul_cancel]

end TuraevViro.GluedTetrahedra.PotentialHolonomy

end
