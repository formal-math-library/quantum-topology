/-
Lemmas only: reach off a set of squares after refinement.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineReach

/-!
# Reach off a set of squares

The first collar of a region keeps the old squares in reach through old squares.  The second one is
cut into the fresh copy `U` of the first alone, so the refinement before it keeps the paths off
`U`.

## Main results

* `FloerLinks.Lattice.Layout.reach_refine_off`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (sidePlane)

namespace FloerLinks.Lattice

namespace Layout

variable {L L₁ : Layout} {M : ℕ} {S₀ S : Finset Vertex} {next₀ next : Equiv.Perm Vertex}

/-- **Refining keeps reach off a set of squares.** -/
theorem reach_refine_off (hM : 0 < M)
    (hS : ∀ s', s' ∈ L₁.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    (hneg : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' → L₁.neg s' = L.neg s)
    (hoff : ∀ P a, ¬(OnCoarse M a (sidePlane P true) ∧ OnCoarse M a (sidePlane P false)) →
      curveChain S next a (P.normal.translate a) = 0)
    (hsub : ∀ P u k, k < M → curveChain S next (subedgePoint M P u k)
      (P.normal.translate (subedgePoint M P u k)) = curveChain S₀ next₀ u (P.normal.translate u))
    (U : Set Square)
    (hreach : ∀ t : L.squares, (t : Square) ∉ U → ∃ r u v, curveChain S₀ next₀ u v ≠ 0 ∧
      L.edgeValue r u v ≠ 0 ∧ (r : Square) ∉ U ∧
        ReflTransGen (fun a b => L.Passes S₀ next₀ a b ∧ (b : Square) ∉ U) r t)
    {f : L₁.squares} {t : L.squares} (ht : (t : Square) ∉ U) (htf : IsSubsquare M t f) :
    ∃ r u v, curveChain S next u v ≠ 0 ∧ L₁.edgeValue r u v ≠ 0 ∧
      (∃ s ∈ L.squares, s ∉ U ∧ IsSubsquare M s r) ∧
      ReflTransGen (fun a b => L₁.Passes S next a b ∧
        ∃ s ∈ L.squares, s ∉ U ∧ IsSubsquare M s b) r f := by
  classical
  have hM0 := hM
  let C : Set Square := {s | s ∈ L.squares ∧ s ∉ U}
  let Q : Square → Square → Prop := fun a b => ∃ ha : a ∈ L₁.squares, ∃ hb : b ∈ L₁.squares,
    L₁.Passes S next ⟨a, ha⟩ ⟨b, hb⟩ ∧ ∃ s ∈ L.squares, s ∉ U ∧ IsSubsquare M s b
  let start : Square → Prop := fun a => ∃ ha : a ∈ L₁.squares, ∃ u v, curveChain S next u v ≠ 0 ∧
    L₁.edgeValue ⟨a, ha⟩ u v ≠ 0 ∧ ∃ s ∈ L.squares, s ∉ U ∧ IsSubsquare M s a
  obtain ⟨r, u, v, hc, hr, hrU, hpath⟩ := hreach t ht
  have hnext : ∀ s ∈ C, ∀ a b, IsNextSubsquare M s a b → Q a b := fun s hs a b hab => by
    obtain ⟨ha, hb, hp⟩ := passes_of_isNextSubsquare (S' := S) (next' := next) hM0 hS hneg hoff
      (show s ∈ L.sheets from hs.1) hab
    refine ⟨ha, hb, hp, s, hs.1, hs.2, ?_⟩
    exact hab.isSubsquare.2
  obtain ⟨i, j, hi, hj, e⟩ := (isSubsquare_iff_exists_subsquareAt hM0).1 htf
  obtain ⟨a, ⟨ha, u', v', hc', hv', hs'⟩, hpa⟩ :=
    exists_reach_deep (w := 0) (by omega) (C := C) (T := fun _ => 0) (Q := Q) (start := start)
      (g := (f : Square))
      (P := fun a b => ∃ ha : a ∈ L.squares, ∃ hb : b ∈ L.squares,
        L.Passes S₀ next₀ ⟨a, ha⟩ ⟨b, hb⟩ ∧ a ∉ U ∧ b ∉ U)
      (start₀ := fun a => ∃ ha : a ∈ L.squares, a ∉ U ∧ ∃ u v,
        curveChain S₀ next₀ u v ≠ 0 ∧ L.edgeValue ⟨a, ha⟩ u v ≠ 0)
      (fun _ _ ⟨ha, hb, _, hau, hbu⟩ => ⟨⟨ha, hau⟩, hb, hbu⟩)
      (fun s hs a b hab _ => hnext s hs a b hab)
      ⟨fun _ _ _ _ => rfl, fun _ _ _ => ⟨0, ⟨le_rfl, hM0⟩, fun _ _ => le_rfl⟩⟩
      (fun a b ⟨ha, hb, hab, _, hbu⟩ => by
        obtain ⟨σ, τ, ⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl, hxy⟩ :=
          exists_subedge_passes (k := 0) hS hneg hsub hab hM0
        exact ⟨σ, τ, 0, 0, ⟨⟨le_rfl, hM0⟩, fun _ _ => le_rfl⟩, ⟨⟨le_rfl, hM0⟩, fun _ _ => le_rfl⟩,
          rfl,
          hx, hy, hxy, b, hb, hbu,
          isSubsquare_columnAt τ hM0 hM0⟩)
      (fun a ⟨ha, hau, hv⟩ => by
        obtain ⟨σ, hσ⟩ := exists_subedge_start hS hneg hsub ha hv
        obtain ⟨hx, u', v', hc', hv'⟩ := hσ 0 hM0
        exact ⟨⟨ha, hau⟩, σ, 0, ⟨⟨le_rfl, hM0⟩, fun _ _ => le_rfl⟩, hx, u', v', hc', hv', a, ha,
          hau,
          isSubsquare_columnAt σ hM0 hM0⟩)
      ⟨r.2, hrU, u, v, hc, hr⟩
      (by
        clear ht htf e
        induction hpath with
        | refl => exact .refl
        | @tail x y hxy' hxy ih =>
          refine ih.tail ⟨x.2, y.2, hxy.1, ?_, hxy.2⟩
          rcases hxy'.cases_tail with rfl | ⟨_, _, -, h⟩
          exacts [hrU, h])
      ⟨i, j, ⟨i.zero_le, hi⟩, ⟨j.zero_le, hj⟩, e⟩
  have conv : ∀ b, ReflTransGen Q a b → ∀ hb : b ∈ L₁.squares,
      ReflTransGen (fun x y => L₁.Passes S next x y ∧ ∃ s ∈ L.squares, s ∉ U ∧ IsSubsquare M s y)
        ⟨a, ha⟩ ⟨b, hb⟩ := fun b hab => by
    induction hab with
    | refl => exact fun _ => .refl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, _, hp⟩ := hxy
      exact fun _ => (ih hx).tail hp
  exact ⟨⟨a, ha⟩, u', v', hc', hv', hs', conv _ hpa f.2⟩

end Layout

end FloerLinks.Lattice
