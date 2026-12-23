/-
Actions without inversion on connected graphs have lifts of the quotient graph.
-/
import Canon.Lemmas.Links3.BassSerre.ExistsMaximalTree
import Canon.Published3.BassSerre.QuotientLift

/-!
# Lifts of the quotient graph exist

* `Published3.BassSerre.QuotientLift.adjust`: other representatives of the vertices.
* `Published3.BassSerre.exists_quotientLift`: an action without inversion on a connected graph has a
  lift of the quotient graph.
-/

universe u

namespace Published3.BassSerre

variable {G : Type*} [Group G] {V Y E : Type*} [MulAction G V] {X : SimpleGraph V}
  {tail head : E → Y}

/-- Other representatives of the vertices, for which the chosen edges over a maximal tree go from a
chosen vertex to a chosen vertex. -/
def QuotientLift.adjust (L : QuotientLift G X tail head ∅) {T : Set E} (p : Y → G)
    (hp : ∀ e ∈ T, p (head e) = p (tail e) * L.γ e) : QuotientLift G X tail head T where
  vertex v := p v • L.vertex v
  γ e := p (tail e) * L.γ e * (p (head e))⁻¹
  existsUnique_vertex x := by
    simpa only [MulAction.orbit_smul] using L.existsUnique_vertex x
  adj_iff x y := by
    rw [L.adj_iff]
    refine exists_congr fun e => ⟨fun ⟨g, hg⟩ => ⟨g * (p (tail e))⁻¹, ?_⟩,
      fun ⟨g, hg⟩ => ⟨g * p (tail e), ?_⟩⟩
    · simpa [mul_smul] using hg
    · simpa [mul_smul] using hg
  edge_unique e e' g h := by
    have := L.edge_unique e e' ((p (tail e'))⁻¹ * (g * p (tail e))) (by
      have := congrArg (Sym2.map ((p (tail e'))⁻¹ • ·)) h
      simpa [mul_smul] using this)
    refine ⟨this.1, ?_⟩
    rw [← this.2]
    simp [mul_smul]
  γ_eq_one e he := by
    rw [hp e he, mul_inv_cancel]

/-- An action without inversion on a connected graph has a lift of the quotient graph. -/
theorem exists_quotientLift {G V : Type u} [Group G] [MulAction G V] {X : SimpleGraph V}
    (hX : X.Connected) (hadj : ∀ (g : G) {x y}, X.Adj x y → X.Adj (g • x) (g • y))
    (hinv : ∀ (g : G) {x y}, X.Adj x y → g • x = y → g • y ≠ x) :
    ∃ (Y E : Type u) (tail head : E → Y) (T : Set E),
      IsMaximalTree tail head T ∧ Nonempty (QuotientLift G X tail head T) := by
  let Y := MulAction.orbitRel.Quotient G V
  let rep : Y → V := Quotient.out
  have hrep : ∀ x : V, ∃ (v : Y) (g : G), g • rep v = x := fun x =>
    ⟨Quotient.mk (MulAction.orbitRel G V) x, MulAction.orbitRel_apply.1
      ((MulAction.orbitRel G V).symm (@Quotient.mk_out V (MulAction.orbitRel G V) x))⟩
  have hrep' : ∀ v w (g h : G), g • rep v = h • rep w → v = w := fun v w g h hgh => by
    rw [← Quotient.out_eq v, ← Quotient.out_eq w]
    exact Quotient.sound (MulAction.orbitRel_apply.2
      ⟨g⁻¹ * h, (mul_smul _ _ _).trans (inv_smul_eq_iff.2 hgh.symm)⟩)
  let r : Setoid X.edgeSet :=
    { r := fun s s' => ∃ g : G, Sym2.map (g • ·) s.1 = s'.1
      iseqv := ⟨fun s => ⟨1, by simp⟩, fun {s s'} ⟨g, h⟩ => ⟨g⁻¹, by
          rw [← h, Sym2.map_map]
          simp⟩, fun {s s' s''} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by
          rw [← h', ← h, Sym2.map_map]
          simp [mul_smul]⟩⟩ }
  have hE : ∀ e : Quotient r, ∃ (v w : Y) (c : G), X.Adj (rep v) (c • rep w) ∧
      ∀ s : X.edgeSet, Quotient.mk r s = e ↔ ∃ g : G, s.1 = s(g • rep v, g • c • rep w) :=
    fun e => by
      induction e using Quotient.ind with
      | _ s =>
        obtain ⟨s, hs⟩ := s
        induction s using Sym2.ind with
        | _ x y =>
          obtain ⟨v, g, rfl⟩ := hrep x
          obtain ⟨w, h, rfl⟩ := hrep y
          refine ⟨v, w, g⁻¹ * h, ?_, fun s => ?_⟩
          · simpa [mul_smul] using hadj g⁻¹ hs
          · rw [eq_comm, Quotient.eq]
            constructor
            · rintro ⟨k, hk⟩
              exact ⟨k * g, by simp [← hk, mul_smul]⟩
            · rintro ⟨k, hk⟩
              exact ⟨k * g⁻¹, by simp [hk, mul_smul]⟩
  choose tail head c hc hs using hE
  have hmk : ∀ {x y} (h : X.Adj x y), ∃ g : G, s(x, y) =
      s(g • rep (tail (.mk r ⟨s(x, y), h⟩)), g • c (.mk r ⟨s(x, y), h⟩) •
        rep (head (.mk r ⟨s(x, y), h⟩))) := fun h => (hs _ ⟨_, h⟩).1 rfl
  let L : QuotientLift G X tail head ∅ :=
    { vertex := rep
      γ := c
      existsUnique_vertex := fun x => by
        obtain ⟨v, g, hg⟩ := hrep x
        refine ⟨v, ⟨g, hg⟩, fun w ⟨h, hh⟩ => hrep' w v h g (hh.trans hg.symm)⟩
      adj_iff := fun x y => by
        refine ⟨fun h => ⟨_, hmk h⟩, fun ⟨e, g, h⟩ => ?_⟩
        rw [← SimpleGraph.mem_edgeSet, h]
        exact hadj g (hc e)
      edge_unique := fun e e' g h => by
        have h1 : ∀ e, Quotient.mk r ⟨s(rep (tail e), c e • rep (head e)), hc e⟩ = e :=
          fun e => (hs _ _).2 ⟨1, by rw [one_smul, one_smul]⟩
        obtain rfl : e = e' := ((hs e _).2 ⟨g, h.symm⟩).symm.trans (h1 e')
        rcases Sym2.eq_iff.1 h with h | h
        · exact ⟨rfl, h.1⟩
        · exact absurd h.2 (hinv g (hc e) h.1)
      γ_eq_one := fun _ h => h.elim }
  have hjoin : ∀ v w, Joined tail head Set.univ v w := fun v w => by
    have h := hX.preconnected (rep v) (rep w)
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    suffices ∀ a b, Relation.ReflTransGen X.Adj a b → ∀ v w (g h : G), g • rep v = a →
        h • rep w = b → Joined tail head Set.univ v w from
      this _ _ h v w 1 1 (one_smul _ _) (one_smul _ _)
    intro a b hab
    induction hab with
    | refl =>
      intro v w g h hg hh
      rw [hrep' v w g h (hg.trans hh.symm)]
      exact .refl
    | tail _ hbc ih =>
      intro v w g h hg hh
      obtain ⟨e, k, hk⟩ := (L.adj_iff _ _).1 hbc
      rcases Sym2.eq_iff.1 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine (ih v (tail e) g k hg h1.symm).tail ⟨e, trivial, .inl ⟨rfl, ?_⟩⟩
        exact hrep' _ _ (k * c e) h ((mul_smul _ _ _).trans (h2.symm.trans hh.symm))
      · refine (ih v (head e) g (k * c e) hg ((mul_smul _ _ _).trans h1.symm)).tail
          ⟨e, trivial, .inr ⟨?_, rfl⟩⟩
        exact hrep' _ _ k h (h2.symm.trans hh.symm)
  obtain ⟨x₀⟩ := hX.nonempty
  obtain ⟨v₀, -⟩ := hrep x₀
  have : Nonempty Y := ⟨v₀⟩
  obtain ⟨T, hT⟩ := exists_isMaximalTree hjoin
  obtain ⟨p, -, hp⟩ := hT.exists_potential c v₀
  exact ⟨Y, _, tail, head, T, hT, ⟨L.adjust p hp⟩⟩

end Published3.BassSerre
