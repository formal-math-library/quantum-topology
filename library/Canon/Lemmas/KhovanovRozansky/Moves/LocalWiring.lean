/-
The local darts of some crossings of a tangle diagram and the rest of its dart wiring.
-/
import Canon.Lemmas.KhovanovRozansky.WiringPotential
import Canon.Lemmas.KhovanovRozansky.Moves.Relabel

/-!
# The local darts of some crossings of a tangle diagram

Let `cs : Fin k → D.Crossing` be crossings of an oriented tangle diagram, with local darts
`Fin k × ZMod 4` (`localDart`), and let `P` mark the inner darts: ends of edges between darts of
these crossings.  The rest `restCodes D o cs P` of the dart wiring of the diagram consists of the
codes of the other crossings, the arcs along the edges that do not start at an inner dart, and
the circles; its variables are not inner darts (`forall_vars_restCodes`).
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ}

section PieceCode

variable {ι : Type}

/-- A code all of whose variables satisfy `Q`, as a code on the subtype. -/
def PieceCode.restrict (Q : ι → Prop) :
    (p : PieceCode ι) → (∀ x ∈ p.vars, Q x) → PieceCode {x // Q x}
  | .crossing s i₁ i₂ i₃ i₄, h =>
    .crossing s ⟨i₁, h _ (by simp [PieceCode.vars])⟩ ⟨i₂, h _ (by simp [PieceCode.vars])⟩
      ⟨i₃, h _ (by simp [PieceCode.vars])⟩ ⟨i₄, h _ (by simp [PieceCode.vars])⟩
  | .arc j i, h => .arc ⟨j, h _ (by simp [PieceCode.vars])⟩ ⟨i, h _ (by simp [PieceCode.vars])⟩
  | .circle, _ => .circle

theorem PieceCode.map_restrict (Q : ι → Prop) (p : PieceCode ι) (h : ∀ x ∈ p.vars, Q x) :
    (p.restrict Q h).map Subtype.val = p := by
  cases p <;> rfl

theorem map_val_pmap_restrict (Q : ι → Prop) (l : List (PieceCode ι))
    (H : ∀ p ∈ l, ∀ x ∈ p.vars, Q x) :
    (l.pmap (fun p hp => p.restrict Q hp) H).map (PieceCode.map Subtype.val) = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.pmap, List.map_cons, PieceCode.map_restrict, ih]

end PieceCode

/-- The dart of a diagram with the local coordinates `(i, t)`: the dart `t` of the crossing
`cs i`. -/
def localDart (D : TangleB.RawPD a b) {k : ℕ} (cs : Fin k → D.Crossing) (x : Fin k × ZMod 4) :
    D.Dart :=
  Sum.inl (cs x.1, x.2)

theorem localDart_injective (D : TangleB.RawPD a b) {k : ℕ} {cs : Fin k → D.Crossing}
    (hcs : Function.Injective cs) : Function.Injective (localDart D cs) := by
  rintro ⟨i, t⟩ ⟨i', t'⟩ h
  have h' := Prod.mk.inj (Sum.inl_injective h)
  exact Prod.ext (hcs h'.1) h'.2

/-- All local darts of `k` crossings, in a fixed order. -/
def allLocalDarts (k : ℕ) : List (Fin k × ZMod 4) :=
  List.finRange k ×ˢ ([0, 1, 2, 3] : List (ZMod 4))

theorem mem_allLocalDarts {k : ℕ} (x : Fin k × ZMod 4) : x ∈ allLocalDarts k :=
  List.mem_product.2 ⟨List.mem_finRange _, (by decide : ∀ t : ZMod 4, t ∈ [0, 1, 2, 3]) x.2⟩

theorem nodup_allLocalDarts (k : ℕ) : (allLocalDarts k).Nodup :=
  List.Nodup.product (List.nodup_finRange k) (by decide)

/-- The part of the dart wiring outside the local wiring: the codes of the crossings that are
not among `cs`, the arcs along the edges that do not start at an inner dart, and the circles. -/
def restCodes (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ} (cs : Fin k → D.Crossing)
    (P : Fin k × ZMod 4 → Prop) [DecidablePred P] : List (PieceCode D.Dart) :=
  ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).map (Raw.crossingCode D o) ++
    ((Raw.allDarts D).filter fun d => o.out d = true ∧ ∀ x, P x → localDart D cs x ≠ d).map
      (fun d => PieceCode.arc d (D.edge d)) ++
    List.replicate D.loops .circle

/-- The variables of the rest of the dart wiring are not inner darts. -/
theorem forall_vars_restCodes (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ}
    {cs : Fin k → D.Crossing} {P : Fin k × ZMod 4 → Prop} [DecidablePred P]
    (hP : ∀ x, P x → ∃ y, P y ∧ D.edge (localDart D cs x) = localDart D cs y) :
    ∀ p ∈ restCodes D o cs P, ∀ d ∈ p.vars, ∀ x, P x → localDart D cs x ≠ d := by
  intro p hp d hd x hx heq
  unfold restCodes at hp
  rcases List.mem_append.1 hp with hp | hp
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
      have hc' := (List.mem_filter.1 hc).2
      simp only [decide_eq_true_eq] at hc'
      simp only [Raw.crossingCode, PieceCode.vars, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;>
        exact hc' x.1 (Prod.mk.inj (Sum.inl_injective heq)).1
    · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hp
      have hd₀' := (List.mem_filter.1 hd₀).2
      simp only [decide_eq_true_eq] at hd₀'
      simp only [PieceCode.vars, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact hd₀'.2 x hx heq
      · obtain ⟨y, hy, hxy⟩ := hP x hx
        exact hd₀'.2 y hy (by rw [← hxy, heq, D.edge_edge])
  · rw [List.eq_of_mem_replicate hp] at hd
    simp [PieceCode.vars] at hd

end KhovanovRozansky
