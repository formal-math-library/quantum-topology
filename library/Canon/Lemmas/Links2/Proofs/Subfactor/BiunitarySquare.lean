/-
Squares of graphs without multiple edges and their biunitary connections.
-/
import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Canon.SmallIndexSubfactors.BiunitaryConnection

/-!
# Biunitary connections on four graphs without multiple edges

`SmallIndexSubfactors.Square` describes four graphs without multiple edges around a square and the
weights of their vertices, `Published2.Paragroup.FourGraphs` four graphs that may have multiple
edges.  The squares with positive weights are the four graphs without multiple edges, and they have
the same biunitary connections.

## Main definitions

* `Published2.Links.BiunitarySquare.fourGraphs`: the four graphs of a square with positive weights.
* `Published2.Links.BiunitarySquare.connection`: the connection given by values on the cells.

## Main results

* `Published2.Links.BiunitarySquare.existsUnique_square`: four graphs without multiple edges are the
  four graphs of exactly one square.
* `Published2.Links.BiunitarySquare.isBiunitary_connection_iff`: biunitarity is the same condition.
* `Published2.Links.BiunitarySquare.existsUnique_cells`: every biunitary connection on the four
  graphs comes from exactly one on the square.
-/

open scoped ComplexConjugate Matrix

namespace Published2.Links.BiunitarySquare

open SmallIndexSubfactors Published2.Paragroup

variable {X Y Z U : Type}

/-- The weights of a square are positive. -/
structure IsPositive (G : Square X Y Z U) : Prop where
  wX : ∀ x, 0 < G.wX x
  wY : ∀ y, 0 < G.wY y
  wZ : ∀ z, 0 < G.wZ z
  wU : ∀ u, 0 < G.wU u

/-- The numbers of edges of the graph of a relation between two sets. -/
def edges (r : X → Y → Bool) : X ⊕ Y → X ⊕ Y → ℕ
  | .inl x, .inr y => (r x y).toNat
  | .inr y, .inl x => (r x y).toNat
  | _, _ => 0

/-- The graph of a relation between two sets. -/
def bipartite (r : X → Y → Bool) : BipartiteMultigraph (X ⊕ Y) where
  adj := edges r
  adj_comm := by rintro (x | y) (x' | y') <;> rfl
  side := Sum.isRight
  side_ne := by rintro (x | y) (x' | y') h <;> simp_all [edges]

/-- The numbers of vertical edges of a square. -/
def verticalEdges (G : Square X Y Z U) : X ⊕ Y → Z ⊕ U → ℕ
  | .inl x, .inl z => (G.left x z).toNat
  | .inr y, .inr u => (G.right y u).toNat
  | _, _ => 0

/-- A square with positive weights as four graphs: the horizontal graphs are `top` and `bottom`, the
vertical ones are `left` and `right`. -/
def fourGraphs (G : Square X Y Z U) (h : IsPositive G) : FourGraphs (X ⊕ Y) (Z ⊕ U) where
  upper := bipartite G.top
  lower := bipartite G.bottom
  Edge v w := Fin (verticalEdges G v w)
  side_eq := by rintro (x | y) (z | u) e <;> first | rfl | exact e.elim0
  upperWeight := Sum.elim G.wX G.wY
  lowerWeight := Sum.elim G.wZ G.wU
  upperWeight_pos := by rintro (x | y); exacts [h.wX x, h.wY y]
  lowerWeight_pos := by rintro (z | u); exacts [h.wZ z, h.wU u]

theorem card_edge (G : Square X Y Z U) (h : IsPositive G) (v : X ⊕ Y) (w : Z ⊕ U) :
    Fintype.card ((fourGraphs G h).Edge v w) = verticalEdges G v w :=
  Fintype.card_fin _

/-- The four graphs of a square have no multiple edges. -/
theorem isSimple_fourGraphs (G : Square X Y Z U) (h : IsPositive G) :
    (fourGraphs G h).IsSimple where
  upper := by rintro (x | y) (x' | y') <;> first | exact Bool.toNat_le _ | exact Nat.zero_le _
  lower := by rintro (x | y) (x' | y') <;> first | exact Bool.toNat_le _ | exact Nat.zero_le _
  vertical v w := by
    refine (Fintype.card_fin _).trans_le ?_
    revert v w
    rintro (x | y) (z | u) <;> first | exact Bool.toNat_le _ | exact Nat.zero_le _

theorem toNat_decide_ne_zero {n : ℕ} (hn : n ≤ 1) : (decide (n ≠ 0)).toNat = n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl <;> rfl

theorem eq_decide_ne_zero {b : Bool} {n : ℕ} (h : b.toNat = n) : b = decide (n ≠ 0) := by
  subst h
  cases b <;> rfl

/-- **Squares and four graphs.**  Let four graphs have no multiple edges, and let the vertex sets be
named `X`, `Y`, `Z` and `U`.  Then they are the four graphs of exactly one square with positive
weights. -/
theorem existsUnique_square {V W : Type} (Γ : FourGraphs V W) (hΓ : Γ.IsSimple)
    (e : X ⊕ Y ≃ V) (f : Z ⊕ U ≃ W) (he : ∀ v, Γ.upper.side (e v) = v.isRight)
    (hf : ∀ w, Γ.lower.side (f w) = w.isRight) :
    ∃! G : Square X Y Z U, ∃ h : IsPositive G,
      (∀ v v', (fourGraphs G h).upper.adj v v' = Γ.upper.adj (e v) (e v')) ∧
      (∀ w w', (fourGraphs G h).lower.adj w w' = Γ.lower.adj (f w) (f w')) ∧
      (∀ v w, Nonempty ((fourGraphs G h).Edge v w ≃ Γ.Edge (e v) (f w))) ∧
      (∀ v, (fourGraphs G h).upperWeight v = Γ.upperWeight (e v)) ∧
      ∀ w, (fourGraphs G h).lowerWeight w = Γ.lowerWeight (f w) := by
  refine ⟨{
    top x y := decide (Γ.upper.adj (e (.inl x)) (e (.inr y)) ≠ 0)
    left x z := decide (Fintype.card (Γ.Edge (e (.inl x)) (f (.inl z))) ≠ 0)
    right y u := decide (Fintype.card (Γ.Edge (e (.inr y)) (f (.inr u))) ≠ 0)
    bottom z u := decide (Γ.lower.adj (f (.inl z)) (f (.inr u)) ≠ 0)
    wX x := Γ.upperWeight (e (.inl x))
    wY y := Γ.upperWeight (e (.inr y))
    wZ z := Γ.lowerWeight (f (.inl z))
    wU u := Γ.lowerWeight (f (.inr u)) }, ⟨⟨fun _ => Γ.upperWeight_pos _,
      fun _ => Γ.upperWeight_pos _, fun _ => Γ.lowerWeight_pos _, fun _ => Γ.lowerWeight_pos _⟩,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h0 : ∀ v v', v.isRight = v'.isRight → Γ.upper.adj (e v) (e v') = 0 := fun v v' h => by
      by_contra hne
      exact Γ.upper.side_ne _ _ hne ((he v).trans (h.trans (he v').symm))
    rintro (x | y) (x' | y')
    · exact (h0 (.inl x) (.inl x') rfl).symm
    · exact toNat_decide_ne_zero (hΓ.upper _ _)
    · exact (toNat_decide_ne_zero (hΓ.upper _ _)).trans (Γ.upper.adj_comm _ _)
    · exact (h0 (.inr y) (.inr y') rfl).symm
  · have h0 : ∀ v v', v.isRight = v'.isRight → Γ.lower.adj (f v) (f v') = 0 := fun v v' h => by
      by_contra hne
      exact Γ.lower.side_ne _ _ hne ((hf v).trans (h.trans (hf v').symm))
    rintro (x | y) (x' | y')
    · exact (h0 (.inl x) (.inl x') rfl).symm
    · exact toNat_decide_ne_zero (hΓ.lower _ _)
    · exact (toNat_decide_ne_zero (hΓ.lower _ _)).trans (Γ.lower.adj_comm _ _)
    · exact (h0 (.inr y) (.inr y') rfl).symm
  · have h0 : ∀ v w, v.isRight ≠ w.isRight → Fintype.card (Γ.Edge (e v) (f w)) = 0 :=
      fun v w h => Fintype.card_eq_zero_iff.2 ⟨fun t =>
        h ((he v).symm.trans ((Γ.side_eq _ _ t).trans (hf w)))⟩
    intro v w
    refine ⟨Fintype.equivOfCardEq ((Fintype.card_fin _).trans ?_)⟩
    rcases v with x | y <;> rcases w with z | u
    · exact toNat_decide_ne_zero (hΓ.vertical _ _)
    · exact (h0 _ _ (by simp)).symm
    · exact (h0 _ _ (by simp)).symm
    · exact toNat_decide_ne_zero (hΓ.vertical _ _)
  · rintro (x | y) <;> rfl
  · rintro (z | u) <;> rfl
  · rintro ⟨top, left, right, bottom, wX, wY, wZ, wU⟩ ⟨h, h1, h2, h3, h4, h5⟩
    have h3' : ∀ v w, verticalEdges ⟨top, left, right, bottom, wX, wY, wZ, wU⟩ v w =
        Fintype.card (Γ.Edge (e v) (f w)) := fun v w =>
      (Fintype.card_fin _).symm.trans (Fintype.card_congr (h3 v w).some)
    rw [Square.mk.injEq]
    exact ⟨funext₂ fun x y => eq_decide_ne_zero (h1 (.inl x) (.inr y)),
      funext₂ fun x z => eq_decide_ne_zero (h3' (.inl x) (.inl z)),
      funext₂ fun y u => eq_decide_ne_zero (h3' (.inr y) (.inr u)),
      funext₂ fun z u => eq_decide_ne_zero (h2 (.inl z) (.inr u)),
      funext fun x => h4 (.inl x), funext fun y => h4 (.inr y),
      funext fun z => h5 (.inl z), funext fun u => h5 (.inr u)⟩

/-! ### Connections -/

/-- The value of a connection at the four corners of a cell: upper left, upper right, lower left and
lower right.  A mirrored cell has the renormalised conjugate value. -/
noncomputable def corner (G : Square X Y Z U) (W : Cells X Y Z U) :
    X ⊕ Y → X ⊕ Y → Z ⊕ U → Z ⊕ U → ℂ
  | .inl x, .inr y, .inl z, .inr u => W x u z y
  | .inr y, .inl x, .inr u, .inl z =>
    (√(G.wX x * G.wU u / (G.wY y * G.wZ z)) : ℝ) * conj (W x u z y)
  | _, _, _, _ => 0

/-- The values on the cells of a square as a connection on its four graphs. -/
noncomputable def connection (G : Square X Y Z U) (h : IsPositive G) (W : Cells X Y Z U) :
    (fourGraphs G h).Connection :=
  fun a b c d _ _ _ _ => corner G W a b c d

/-- The value of the mirrored cell. -/
theorem corner_mirror (G : Square X Y Z U) (h : IsPositive G) (W : Cells X Y Z U)
    (a b : X ⊕ Y) (c d : Z ⊕ U) : corner G W b a d c =
      (√((fourGraphs G h).upperWeight a * (fourGraphs G h).lowerWeight d /
        ((fourGraphs G h).upperWeight b * (fourGraphs G h).lowerWeight c)) : ℝ) *
          conj (corner G W a b c d) := by
  rcases a with x | y <;> rcases b with x' | y' <;> rcases c with z | u <;>
    rcases d with z' | u' <;> try exact ((congrArg _ (map_zero _)).trans (mul_zero _)).symm
  · rfl
  · show W x' u z' y = (√(G.wY y * G.wZ z' / (G.wX x' * G.wU u)) : ℝ) *
      conj ((√(G.wX x' * G.wU u / (G.wY y * G.wZ z')) : ℝ) * conj (W x' u z' y))
    have h1 := h.wX x'
    have h2 := h.wY y
    have h3 := h.wZ z'
    have h4 := h.wU u
    rw [map_mul, Complex.conj_ofReal, Complex.conj_conj, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (by positivity), show G.wY y * G.wZ z' / (G.wX x' * G.wU u) *
        (G.wX x' * G.wU u / (G.wY y * G.wZ z')) = 1 by field_simp, Real.sqrt_one,
      Complex.ofReal_one, one_mul]

/-- The edge between two adjacent vertices. -/
def edge {b : Bool} (hb : b = true) : Fin b.toNat := ⟨0, by rw [hb]; exact one_pos⟩

theorem eq_true_of_edge {b : Bool} (k : Fin b.toNat) : b = true := by
  cases b
  · exact k.elim0
  · rfl

theorem eq_edge {b : Bool} (k : Fin b.toNat) : k = edge (eq_true_of_edge k) := by
  have := Fintype.card_le_one_iff_subsingleton.1 ((Fintype.card_fin _).trans_le (Bool.toNat_le b))
  exact Subsingleton.elim _ _

/-- The values of a connection on the cells of the square. -/
noncomputable def cells (G : Square X Y Z U) (h : IsPositive G) (α : (fourGraphs G h).Connection) :
    Cells X Y Z U := fun x u z y =>
  if hc : (G.top x y = true ∧ G.left x z = true) ∧ G.right y u = true ∧ G.bottom z u = true then
    α (a := .inl x) (b := .inr y) (c := .inl z) (d := .inr u) (edge hc.1.1) (edge hc.1.2)
      (edge hc.2.1) (edge hc.2.2)
  else 0

theorem cells_connection (G : Square X Y Z U) (h : IsPositive G) {W : Cells X Y Z U}
    (hW : ∀ x u z y, ¬ G.IsCell x u z y → W x u z y = 0) : cells G h (connection G h W) = W := by
  funext x u z y
  unfold cells
  split_ifs with hc
  · rfl
  · exact (hW x u z y fun hc' => hc (by simp_all)).symm

theorem connection_cells (G : Square X Y Z U) (h : IsPositive G) (α : (fourGraphs G h).Connection)
    (hα : ∀ ⦃a b c d⦄ (k : Fin ((fourGraphs G h).upper.adj a b)) (m : (fourGraphs G h).Edge a c)
      (n : (fourGraphs G h).Edge b d) (l : Fin ((fourGraphs G h).lower.adj c d)),
      α (k.cast ((fourGraphs G h).upper.adj_comm a b)) n m
        (l.cast ((fourGraphs G h).lower.adj_comm c d)) =
        (√((fourGraphs G h).upperWeight a * (fourGraphs G h).lowerWeight d /
          ((fourGraphs G h).upperWeight b * (fourGraphs G h).lowerWeight c)) : ℝ) *
            conj (α k m n l)) : connection G h (cells G h α) = α := by
  have key : ∀ x y z u (k : Fin (G.top x y).toNat) (m : Fin (G.left x z).toNat)
      (n : Fin (G.right y u).toNat) (l : Fin (G.bottom z u).toNat),
      cells G h α x u z y = α (a := .inl x) (b := .inr y) (c := .inl z) (d := .inr u) k m n l := by
    intro x y z u k m n l
    rw [eq_edge k, eq_edge m, eq_edge n, eq_edge l]
    exact dif_pos ⟨⟨eq_true_of_edge k, eq_true_of_edge m⟩, eq_true_of_edge n, eq_true_of_edge l⟩
  funext a b c d k m n l
  rcases a with x | y <;> rcases b with x' | y' <;> rcases c with z | u <;>
    rcases d with z' | u' <;>
    try first | exact k.elim0 | exact m.elim0 | exact n.elim0 | exact l.elim0
  · exact key x y' z u' k m n l
  · exact (congrArg (fun t => ((√(G.wX x' * G.wU u / (G.wY y * G.wZ z')) : ℝ) : ℂ) * conj t)
      (key x' y z' u k n m l)).trans
        (hα (a := .inl x') (b := .inr y) (c := .inl z') (d := .inr u) k n m l).symm

section Sums

variable {V V' : Type} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
  {Γ : FourGraphs V V'} {α : Γ.Connection} {f : V → V → V' → V' → ℂ}

/-- Two rows of a biunitary connection are orthonormal, as a sum over the upper right corner. -/
theorem row_sum (h : Γ.IsSimple) (hb : α.IsBiunitary)
    (hα : ∀ ⦃a b : V⦄ ⦃c d : V'⦄ (k : Fin (Γ.upper.adj a b)) (m : Γ.Edge a c) (n : Γ.Edge b d)
      (l : Fin (Γ.lower.adj c d)), α k m n l = f a b c d) {a : V} {c c' d : V'}
    (m : Γ.Edge a c) (l : Fin (Γ.lower.adj c d)) (m' : Γ.Edge a c') (l' : Fin (Γ.lower.adj c' d)) :
    ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) * (f a b c d * conj (f a b c' d)) =
      if c = c' then 1 else 0 := by
  have key := congrFun₂ (hb.block_mul_conjTranspose a d) ⟨c, m, l⟩ ⟨c', m', l'⟩
  rw [FourGraphs.block_mul_conjTranspose_apply α f hα, Matrix.one_apply] at key
  rw [key]
  refine if_congr ⟨fun e => congrArg Sigma.fst e, ?_⟩ rfl rfl
  rintro rfl
  have := h.subsingleton_edge a c
  have := h.subsingleton_lower c d
  rw [Subsingleton.elim m m', Subsingleton.elim l l']

/-- Two columns of a biunitary connection are orthonormal, as a sum over the lower left corner. -/
theorem column_sum (h : Γ.IsSimple) (hb : α.IsBiunitary)
    (hα : ∀ ⦃a b : V⦄ ⦃c d : V'⦄ (k : Fin (Γ.upper.adj a b)) (m : Γ.Edge a c) (n : Γ.Edge b d)
      (l : Fin (Γ.lower.adj c d)), α k m n l = f a b c d) {a b b' : V} {d : V'}
    (k : Fin (Γ.upper.adj a b)) (n : Γ.Edge b d) (k' : Fin (Γ.upper.adj a b')) (n' : Γ.Edge b' d) :
    ∑ c, (Fintype.card (Γ.Edge a c) * Γ.lower.adj c d : ℂ) * (conj (f a b c d) * f a b' c d) =
      if b = b' then 1 else 0 := by
  have key := congrFun₂ (hb.conjTranspose_mul_block a d) ⟨b, k, n⟩ ⟨b', k', n'⟩
  rw [Matrix.one_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_congr rfl (g := fun c =>
    (Fintype.card (Γ.Edge a c) * Γ.lower.adj c d : ℂ) * (conj (f a b c d) * f a b' c d))] at key
  · rw [key]
    refine if_congr ⟨fun e => congrArg Sigma.fst e, ?_⟩ rfl rfl
    rintro rfl
    have := h.subsingleton_edge b d
    have := h.subsingleton_upper a b
    rw [Subsingleton.elim k k', Subsingleton.elim n n']
  · intro c _
    rw [Finset.sum_congr rfl (g := fun _ => conj (f a b c d) * f a b' c d)]
    · simp [Fintype.card_prod]
    · rintro ⟨m, l⟩ -
      simp [FourGraphs.Connection.block, Matrix.conjTranspose_apply, hα]

end Sums

section Biunitary

variable (G : Square X Y Z U) (h : IsPositive G) {W : Cells X Y Z U}
  (hW : ∀ x u z y, ¬ G.IsCell x u z y → W x u z y = 0)

theorem toNat_mul_card (a b : Bool) :
    ((a.toNat : ℂ) * Fintype.card (Fin b.toNat)) = if (a && b) = true then 1 else 0 := by
  cases a <;> cases b <;> simp

theorem card_mul_toNat (a b : Bool) :
    ((Fintype.card (Fin a.toNat) : ℂ) * b.toNat) = if (a && b) = true then 1 else 0 := by
  cases a <;> cases b <;> simp

include hW in
/-- The sum of a row of the first reading of a square. -/
theorem row_left [Fintype X] [Fintype Y] {x : X} {u : U} {z : Z} (z' : Z) (hxz : G.left x z = true)
    (hzu : G.bottom z u = true) :
    ∑ b, ((fourGraphs G h).upper.adj (.inl x) b *
      Fintype.card ((fourGraphs G h).Edge b (.inr u)) : ℂ) * (corner G W (.inl x) b (.inl z)
        (.inr u) * conj (corner G W (.inl x) b (.inl z') (.inr u))) =
      ∑ y, W x u z y * conj (W x u z' y) := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun x' _ => ?_), zero_add]
  · refine Finset.sum_congr rfl fun y _ => ?_
    show (((G.top x y).toNat : ℂ) * Fintype.card (Fin (G.right y u).toNat)) *
      (W x u z y * conj (W x u z' y)) = _
    rw [toNat_mul_card]
    split_ifs with hc
    · rw [one_mul]
    · rw [hW x u z y (fun hc' => hc (by simp_all)), zero_mul, zero_mul]
  · show (((0 : ℕ) : ℂ) * _) * _ = 0
    rw [Nat.cast_zero, zero_mul, zero_mul]

include hW in
/-- The sum of a column of the first reading of a square. -/
theorem column_left [Fintype Z] [Fintype U] {x : X} {u : U} {y : Y} (y' : Y)
    (hxy : G.top x y = true) (hyu : G.right y u = true) :
    ∑ c, (Fintype.card ((fourGraphs G h).Edge (.inl x) c) *
      (fourGraphs G h).lower.adj c (.inr u) : ℂ) * (conj (corner G W (.inl x) (.inr y) c (.inr u)) *
        corner G W (.inl x) (.inr y') c (.inr u)) =
      ∑ z, conj (W x u z y) * W x u z y' := by
  rw [Fintype.sum_sum_type, add_comm, Finset.sum_eq_zero (fun x' _ => ?_), zero_add]
  · refine Finset.sum_congr rfl fun z _ => ?_
    show ((Fintype.card (Fin (G.left x z).toNat) : ℂ) * (G.bottom z u).toNat) *
      (conj (W x u z y) * W x u z y') = _
    rw [card_mul_toNat]
    split_ifs with hc
    · rw [one_mul]
    · rw [hW x u z y (fun hc' => hc (by simp_all)), map_zero, zero_mul, zero_mul]
  · show (_ * ((0 : ℕ) : ℂ)) * _ = 0
    rw [Nat.cast_zero, mul_zero, zero_mul]

/-- The product of two renormalisation factors. -/
theorem sqrt_mul_sqrt_weights {p p' q r : ℝ} (hp : 0 < p) (hp' : 0 < p') (hq : 0 < q)
    (hr : 0 < r) : √(p * q / r) * √(p' * q / r) = √(p * p') / r * q := by
  rw [← Real.sqrt_mul (by positivity), show p * q / r * (p' * q / r) = p * p' * (q / r) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

include hW in
/-- The sum of a row of the renormalised reading of a square. -/
theorem row_right [Fintype X] [Fintype Y] {y : Y} {z : Z} {u : U} (u' : U)
    (hyu : G.right y u = true) (hzu : G.bottom z u = true) :
    ∑ b, ((fourGraphs G h).upper.adj (.inr y) b *
      Fintype.card ((fourGraphs G h).Edge b (.inl z)) : ℂ) * (corner G W (.inr y) b (.inr u)
        (.inl z) * conj (corner G W (.inr y) b (.inr u') (.inl z))) =
      (√(G.wU u * G.wU u') / (G.wY y * G.wZ z) : ℝ) *
        ∑ x, (G.wX x : ℂ) * (W x u' z y * conj (W x u z y)) := by
  rw [Fintype.sum_sum_type, add_comm, Finset.sum_eq_zero (fun x' _ => ?_), zero_add,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    show (((G.top x y).toNat : ℂ) * Fintype.card (Fin (G.left x z).toNat)) *
      (((√(G.wX x * G.wU u / (G.wY y * G.wZ z)) : ℝ) * conj (W x u z y)) *
        conj ((√(G.wX x * G.wU u' / (G.wY y * G.wZ z)) : ℝ) * conj (W x u' z y))) = _
    rw [toNat_mul_card, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    split_ifs with hc
    · have key := sqrt_mul_sqrt_weights (h.wU u) (h.wU u') (h.wX x) (mul_pos (h.wY y) (h.wZ z))
      rw [mul_comm (G.wX x), mul_comm (G.wX x), one_mul, mul_mul_mul_comm, ← Complex.ofReal_mul,
        key]
      push_cast
      ring
    · rw [hW x u z y (fun hc' => hc (by simp_all))]
      simp
  · show (((0 : ℕ) : ℂ) * _) * _ = 0
    rw [Nat.cast_zero, zero_mul, zero_mul]

include hW in
/-- The sum of a column of the renormalised reading of a square. -/
theorem column_right [Fintype Z] [Fintype U] {y : Y} {z : Z} {x : X} (x' : X)
    (hxy : G.top x y = true) (hxz : G.left x z = true) :
    ∑ c, (Fintype.card ((fourGraphs G h).Edge (.inr y) c) *
      (fourGraphs G h).lower.adj c (.inl z) : ℂ) * (conj (corner G W (.inr y) (.inl x) c (.inl z)) *
        corner G W (.inr y) (.inl x') c (.inl z)) =
      (√(G.wX x * G.wX x') / (G.wY y * G.wZ z) : ℝ) *
        ∑ u, (G.wU u : ℂ) * (W x u z y * conj (W x' u z y)) := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun x' _ => ?_), zero_add, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    show ((Fintype.card (Fin (G.right y u).toNat) : ℂ) * (G.bottom z u).toNat) *
      (conj ((√(G.wX x * G.wU u / (G.wY y * G.wZ z)) : ℝ) * conj (W x u z y)) *
        ((√(G.wX x' * G.wU u / (G.wY y * G.wZ z)) : ℝ) * conj (W x' u z y))) = _
    rw [card_mul_toNat, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    split_ifs with hc
    · have key := sqrt_mul_sqrt_weights (h.wX x) (h.wX x') (h.wU u) (mul_pos (h.wY y) (h.wZ z))
      rw [one_mul, mul_mul_mul_comm, ← Complex.ofReal_mul, key]
      push_cast
      ring
    · rw [hW x u z y (fun hc' => hc (by simp_all))]
      simp
  · show (_ * ((0 : ℕ) : ℂ)) * _ = 0
    rw [Nat.cast_zero, mul_zero, zero_mul]

/-- Two ways to say that sums with positive weights are orthonormal. -/
theorem normalize_iff {ι : Type} [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) {k : ℝ}
    (hk : 0 < k) (i j : ι) (S : ℂ) :
    ((√(w i * w j) / k : ℝ) : ℂ) * S = (if i = j then 1 else 0) ↔
      S = if i = j then ((k / w i : ℝ) : ℂ) else 0 := by
  have hi := hw i
  have hj := hw j
  have h0 : ((√(w i * w j) / k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : √(w i * w j) / k ≠ 0)
  split_ifs with hij
  · subst hij
    rw [Real.sqrt_mul_self hi.le, ← inv_div k (w i), Complex.ofReal_inv, inv_mul_eq_one₀, eq_comm]
    exact_mod_cast (by positivity : k / w i ≠ 0)
  · rw [mul_eq_zero, or_iff_right h0]

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z] [DecidableEq U]

include hW in
/-- **Biunitary connections.**  Let the values vanish off the cells.  They form a biunitary
connection on a square with positive weights exactly when they form one on its four graphs. -/
theorem isBiunitary_connection_iff : (connection G h W).IsBiunitary ↔ G.IsBiunitary W := by
  have hs := isSimple_fourGraphs G h
  have hk : ∀ y z, 0 < G.wY y * G.wZ z := fun y z => mul_pos (h.wY y) (h.wZ z)
  constructor
  · intro hb
    refine ⟨hW, fun x u z z' h1 h2 h3 h4 => ?_, fun x u y y' h1 h2 h3 h4 => ?_,
      fun z y x x' h1 h2 h3 h4 => ?_, fun z y u u' h1 h2 h3 h4 => ?_⟩
    · have key := row_sum hs hb (f := corner G W) (fun _ _ _ _ _ _ _ _ => rfl)
        (a := .inl x) (c := .inl z) (c' := .inl z') (d := .inr u) (edge h1) (edge h2) (edge h3)
        (edge h4)
      rw [row_left G h hW z' h1 h2] at key
      simpa using key
    · have key := column_sum hs hb (f := corner G W) (fun _ _ _ _ _ _ _ _ => rfl)
        (a := .inl x) (b := .inr y') (b' := .inr y) (d := .inr u) (edge h3) (edge h4) (edge h1)
        (edge h2)
      rw [column_left G h hW y h3 h4] at key
      simpa only [mul_comm, Sum.inr.injEq, eq_comm] using key
    · have key := column_sum hs hb (f := corner G W) (fun _ _ _ _ _ _ _ _ => rfl)
        (a := .inr y) (b := .inl x) (b' := .inl x') (d := .inl z) (edge h2) (edge h1) (edge h4)
        (edge h3)
      rw [column_right G h hW x' h2 h1] at key
      exact (normalize_iff h.wX (hk y z) x x' _).1 (by simpa using key)
    · have key := row_sum hs hb (f := corner G W) (fun _ _ _ _ _ _ _ _ => rfl)
        (a := .inr y) (c := .inr u') (c' := .inr u) (d := .inl z) (edge h4) (edge h3) (edge h2)
        (edge h1)
      rw [row_right G h hW u h4 h3] at key
      refine ((normalize_iff h.wU (hk y z) u' u _).1 (by simpa using key)).trans ?_
      by_cases e : u = u'
      · rw [if_pos e.symm, if_pos e, e]
      · rw [if_neg (Ne.symm e), if_neg e]
  · intro hb
    have hn : ∀ {b b' : Bool}, b.toNat * b'.toNat ≠ 0 → b = true ∧ b' = true := fun {b b'} => by
      cases b <;> cases b' <;> simp
    refine FourGraphs.isBiunitary_of_corners hs _ (corner G W) (fun _ _ _ _ _ _ _ _ => rfl)
      ?_ ?_ ?_
    · intro a d c c' h1 h2
      rw [card_edge] at h1 h2
      rcases a with x | y <;> rcases d with z | u <;> rcases c with z₁ | u₁ <;>
        rcases c' with z₂ | u₂ <;>
        try first | exact absurd (Nat.zero_mul _) h1 | exact absurd (Nat.mul_zero _) h1 |
          exact absurd (Nat.zero_mul _) h2 | exact absurd (Nat.mul_zero _) h2
      · rw [row_left G h hW z₂ (hn h1).1 (hn h1).2]
        simpa using hb.sum_Y x u z₁ z₂ (hn h1).1 (hn h1).2 (hn h2).1 (hn h2).2
      · rw [row_right G h hW u₂ (hn h1).1 (hn h1).2]
        have key := (normalize_iff h.wU (hk y z) u₂ u₁ _).2
          (hb.sum_X z y u₂ u₁ (hn h2).2 (hn h2).1 (hn h1).2 (hn h1).1)
        rw [mul_comm (G.wU u₁), key]
        exact if_congr (by rw [Sum.inr.injEq, eq_comm]) rfl rfl
    · intro a d b b' h1 h2
      rw [card_edge] at h1 h2
      rcases a with x | y <;> rcases d with z | u <;> rcases b with x₁ | y₁ <;>
        rcases b' with x₂ | y₂ <;>
        try first | exact absurd (Nat.zero_mul _) h1 | exact absurd (Nat.mul_zero _) h1 |
          exact absurd (Nat.zero_mul _) h2 | exact absurd (Nat.mul_zero _) h2
      · rw [column_left G h hW y₂ (hn h1).1 (hn h1).2]
        have key := hb.sum_Z x u y₂ y₁ (hn h2).1 (hn h2).2 (hn h1).1 (hn h1).2
        simpa only [mul_comm, Sum.inr.injEq, eq_comm] using key
      · rw [column_right G h hW x₂ (hn h1).1 (hn h1).2]
        have key := (normalize_iff h.wX (hk y z) x₁ x₂ _).2
          (hb.sum_U z y x₁ x₂ (hn h1).2 (hn h1).1 (hn h2).2 (hn h2).1)
        rw [key]
        exact if_congr (by rw [Sum.inl.injEq]) rfl rfl
    · exact fun a b c d _ => corner_mirror G h W a b c d

/-- Every biunitary connection on the four graphs of a square with positive weights comes from
exactly one biunitary connection on the square. -/
theorem existsUnique_cells {α : (fourGraphs G h).Connection} (hα : α.IsBiunitary) :
    ∃! W : Cells X Y Z U, G.IsBiunitary W ∧ connection G h W = α := by
  have e := connection_cells G h α hα.renormalization
  refine ⟨cells G h α, ⟨(isBiunitary_connection_iff G h fun x u z y hc =>
    dif_neg fun hc' => hc ?_).1 (by rwa [e]), e⟩, ?_⟩
  · simp_all
  · rintro W ⟨hW, rfl⟩
    exact (cells_connection G h hW.eq_zero).symm

end Biunitary

end Published2.Links.BiunitarySquare
