/-
Lemmas only: doors and owners for tongues in a sampled chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.Invariant

/-!
# Plans of tongues

In a sampled chain every square is within reach of the curve.  So it can be given a door, the edge
by which tongues enter it: an edge of the curve, or an edge shared with a square nearer to the
curve that is alone with its sign there.  Every edge off the curve gets an owner, alone with its
sign there, which at a door is the square from which the tongue enters.  At a junction this is the
side of the corner that sees one sign twice.

## Main definitions

* `FloerLinks.Detection.IsAloneAt`: a square alone with its sign on an edge.
* `FloerLinks.Detection.TonguePlan`: doors, ranks and owners.

## Main results

* `FloerLinks.Detection.IsSampledChain.exists_tonguePlan`: sampled chains have plans.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

variable {ι : Type*}

/-- The square is the only one with its sign on the edge. -/
def IsAloneAt (sq : ι → Square) (τ : ι → ℤˣ) (t : ι) (u v : Vertex) : Prop :=
  edgeSign sq τ t u v ≠ 0 ∧ ∀ r, edgeSign sq τ r u v = edgeSign sq τ t u v → r = t

/-- Doors, ranks and owners for the tongues of a chain of squares. -/
structure TonguePlan (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) where
  /-- The distance of a square from the curve along tongues. -/
  rank : ι → ℕ
  /-- The first end of the door of a square. -/
  start : ι → Vertex
  /-- The second end of the door of a square. -/
  stop : ι → Vertex
  /-- The square owns the edge. -/
  Owns : ι → Vertex → Vertex → Prop
  /-- The door is an edge of the square. -/
  door_ne_zero : ∀ t, edgeSign sq τ t (start t) (stop t) ≠ 0
  /-- The doors on the curve are those of rank zero. -/
  root_iff : ∀ t, curveChain S next (start t) (stop t) ≠ 0 ↔ rank t = 0
  /-- Another door is entered from its owner, which is nearer to the curve and runs against the
  square there. -/
  parent : ∀ t, rank t ≠ 0 → ∃ r, Owns r (start t) (stop t) ∧ rank r < rank t ∧
    edgeSign sq τ t (start t) (stop t) = -edgeSign sq τ r (start t) (stop t)
  /-- An owner is off the curve and alone with its sign. -/
  alone : ∀ t u v, Owns t u v → curveChain S next u v = 0 ∧ IsAloneAt sq τ t u v
  /-- Owners do not depend on the direction of the edge. -/
  owns_comm : ∀ t u v, Owns t u v ↔ Owns t v u
  /-- Every edge of the squares off the curve has one owner. -/
  existsUnique_owns : ∀ t u v, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
    ∃! r, Owns r u v

variable {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ}

/-- The signs on an edge are `0`, `1` and `-1`. -/
theorem edgeSign_cases (t : ι) (u v : Vertex) :
    edgeSign sq τ t u v = 0 ∨ edgeSign sq τ t u v = 1 ∨ edgeSign sq τ t u v = -1 := by
  by_cases hb : (sq t).boundary u v = 0
  · simp [edgeSign, hb]
  have hpar := ((sq t).side_of_boundary_ne_zero hb).1
  have hcases : (sq t).boundary u v = 1 ∨ (sq t).boundary u v = -1 := by
    rcases Int.emod_two_eq u.level with hu | hu
    · exact ((sq t).boundary_cases v hu).resolve_left hb
    · have := (sq t).boundary_cases u (show v.level % 2 = 0 by omega)
      rw [boundary_swap _ u v] at this
      omega
  rcases Int.units_eq_one_or (τ t) with e | e <;> rcases hcases with e' | e' <;>
    simp [edgeSign, e, e']

/-- A square alone with its sign is so in both directions. -/
theorem IsAloneAt.comm {t : ι} {u v : Vertex} :
    IsAloneAt sq τ t u v ↔ IsAloneAt sq τ t v u := by
  simp only [IsAloneAt, edgeSign_swap _ u v, ne_eq, neg_eq_zero, neg_inj]

/-- A tongue reaches the square in the given number of steps from the curve. -/
inductive ReachesIn (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) : ι → ℕ → Prop
  /-- The square has an edge of the curve. -/
  | root {t u v} : curveChain S next u v ≠ 0 → edgeSign sq τ t u v ≠ 0 →
      ReachesIn S next sq τ t 0
  /-- A tongue passes to the square. -/
  | step {r t n} : ReachesIn S next sq τ r n → TonguePasses S next sq τ r t →
      ReachesIn S next sq τ t (n + 1)

variable [Fintype ι] {lo hi : Vertex} {lev : ι → ℕ}

/-- An edge off the curve has a square alone with its sign. -/
theorem IsSampledChain.exists_isAloneAt (h : IsSampledChain lo hi S next sq τ lev) {t : ι}
    {u v : Vertex} (hc : curveChain S next u v = 0) (ht : edgeSign sq τ t u v ≠ 0) :
    ∃ r, IsAloneAt sq τ r u v := by
  obtain ⟨r, r', -, hr, hr', hothers⟩ := h.edges u v t hc ht
  have hne : edgeSign sq τ r' u v ≠ edgeSign sq τ r u v := by rw [hr']; omega
  by_cases hex : ∃ e, edgeSign sq τ e u v = edgeSign sq τ r u v ∧ e ≠ r
  · obtain ⟨e, he, her⟩ := hex
    have hall := (hothers e (by rwa [he]) her fun e' => hne (e' ▸ he)).2
    refine ⟨r', by rw [hr']; exact neg_ne_zero.2 hr, fun x hx => ?_⟩
    rcases hall x (by rw [hx, hr']; exact neg_ne_zero.2 hr) with rfl | rfl | rfl
    exacts [absurd hx hne.symm, rfl, absurd (hx.symm.trans he) hne]
  · push Not at hex
    exact ⟨r, hr, hex⟩

/-- **Sampled chains have plans.** -/
theorem IsSampledChain.exists_tonguePlan (h : IsSampledChain lo hi S next sq τ lev) :
    Nonempty (TonguePlan S next sq τ) := by
  classical
  have hreach : ∀ t, ∃ n, ReachesIn S next sq τ t n := fun t => by
    obtain ⟨r, u, v, hc, hr, hpath⟩ := h.reach t
    induction hpath with
    | refl => exact ⟨0, .root hc hr⟩
    | tail _ hp ih => exact ih.elim fun n hn => ⟨n + 1, .step hn hp⟩
  let d : ι → ℕ := fun t => Nat.find (hreach t)
  have hdoor : ∀ t, ∃ u v, edgeSign sq τ t u v ≠ 0 ∧ (curveChain S next u v ≠ 0 ↔ d t = 0) ∧
      (d t ≠ 0 → ∃ r, d r < d t ∧ IsAloneAt sq τ r u v ∧
        edgeSign sq τ t u v = -edgeSign sq τ r u v) := fun t => by
    have hd : ReachesIn S next sq τ t (d t) := Nat.find_spec (hreach t)
    generalize hn : d t = n at hd ⊢
    cases hd with
    | root hc ht => exact ⟨_, _, ht, iff_of_true hc rfl, fun h0 => absurd rfl h0⟩
    | @step r _ m hm hp =>
      obtain ⟨u, v, hc, hr, ht, halone⟩ := hp
      exact ⟨u, v, by rw [ht]; exact neg_ne_zero.2 hr, iff_of_false (by simp [hc]) (by omega),
        fun _ => ⟨r, Nat.lt_succ_of_le (Nat.find_min' (hreach r) hm), ⟨hr, halone⟩, ht⟩⟩
  choose a b hab hroot hparent using hdoor
  let Enters : ι → Vertex → Vertex → Prop := fun r u v =>
    curveChain S next u v = 0 ∧ IsAloneAt sq τ r u v ∧ ∃ t, d r < d t ∧
      ((a t = u ∧ b t = v) ∨ (a t = v ∧ b t = u)) ∧ edgeSign sq τ t u v = -edgeSign sq τ r u v
  have hflip : ∀ r u v, Enters r u v → Enters r v u := fun r u v ⟨hc, hal, t, hd, hdo, hs⟩ =>
    ⟨by rw [curveChain_swap, hc, neg_zero], IsAloneAt.comm.1 hal, t, hd, hdo.symm,
      by rw [edgeSign_swap t u v, edgeSign_swap r u v, hs]⟩
  -- two squares do not enter across one edge towards each other
  have huniq : ∀ r r' u v, Enters r u v → Enters r' u v → r = r' := by
    intro r r' u v ⟨_, hal, t, hd, _, hs⟩ ⟨_, hal', t', hd', _, hs'⟩
    by_contra hne
    have e : edgeSign sq τ r' u v = -edgeSign sq τ r u v := by
      have h₁ : edgeSign sq τ r' u v ≠ edgeSign sq τ r u v := fun e => hne (hal.2 r' e).symm
      have := hal.1
      have := hal'.1
      have hv : ∀ x, edgeSign sq τ x u v = 0 ∨ edgeSign sq τ x u v = 1 ∨
          edgeSign sq τ x u v = -1 := fun x => edgeSign_cases x u v
      rcases hv r with e₁ | e₁ | e₁ <;> rcases hv r' with e₂ | e₂ | e₂ <;> omega
    have htr : t = r' := hal'.2 t (hs.trans e.symm)
    have htr' : t' = r := hal.2 t' (hs'.trans (by rw [e, neg_neg]))
    subst htr htr'
    omega
  let Owns : ι → Vertex → Vertex → Prop := fun r u v =>
    curveChain S next u v = 0 ∧ (Enters r u v ∨ ((∀ r', ¬Enters r' u v) ∧
      IsAloneAt sq τ r u v ∧
        r = @Classical.epsilon ι ⟨r⟩ fun x => IsAloneAt sq τ x u v))
  have hcomm : ∀ r u v, Owns r u v → Owns r v u := fun r u v ⟨hc, hor⟩ => by
    refine ⟨by rw [curveChain_swap, hc, neg_zero], hor.imp (hflip r u v) fun ⟨hn, hal, he⟩ => ?_⟩
    refine ⟨fun r' h' => hn r' (hflip r' v u h'), IsAloneAt.comm.1 hal, ?_⟩
    simpa only [IsAloneAt.comm (u := u) (v := v)] using he
  refine ⟨⟨d, a, b, Owns, hab, hroot, fun t ht => ?_, fun r u v ⟨hc, hor⟩ => ⟨hc, ?_⟩,
    fun r u v => ⟨hcomm r u v, hcomm r v u⟩, fun t u v hc ht => ?_⟩⟩
  · obtain ⟨r, hd, hal, hs⟩ := hparent t ht
    have hc : curveChain S next (a t) (b t) = 0 := by
      by_contra hne
      exact ht ((hroot t).1 hne)
    exact ⟨r, ⟨hc, Or.inl ⟨hc, hal, t, hd, Or.inl ⟨rfl, rfl⟩, hs⟩⟩, hd, hs⟩
  · exact hor.elim (fun h => h.2.1) fun h => h.2.1
  · by_cases hE : ∃ r, Enters r u v
    · obtain ⟨r, hr⟩ := hE
      exact ⟨r, ⟨hc, Or.inl hr⟩, fun r' hr' => hr'.2.elim (fun h => huniq r' r u v h hr)
        fun h => absurd hr (h.1 r)⟩
    · push Not at hE
      have hex := h.exists_isAloneAt hc ht
      exact ⟨@Classical.epsilon ι ⟨t⟩ fun x => IsAloneAt sq τ x u v,
        ⟨hc, Or.inr ⟨hE, Classical.epsilon_spec hex, rfl⟩⟩,
        fun r' hr' => hr'.2.elim (fun h => absurd h (hE r')) fun h => h.2.2⟩

end FloerLinks.Detection
