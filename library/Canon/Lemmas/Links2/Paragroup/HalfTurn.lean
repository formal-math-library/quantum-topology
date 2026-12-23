import Canon.Published2.Paragroup.FourGraphs

/-!
# Half turns, phases and complex conjugates of biunitary connections

Half a turn exchanges the upper and the lower graph, and it carries biunitary connections to
biunitary connections.  The cells with left edge from `V₀` to `V₂` may be multiplied by a complex
number of modulus one, if the mirrored cells are multiplied by its conjugate.  The complex
conjugates of the values form a biunitary connection as well.

## Main results

* `Published2.Paragroup.FourGraphs.flip`: the four graphs turned by half a turn.
* `Published2.Paragroup.FourGraphs.Connection.halfTurn`: the connection turned by half a turn.
* `Published2.Paragroup.FourGraphs.Connection.IsBiunitary.halfTurn`
* `Published2.Paragroup.FourGraphs.Connection.IsBiunitary.phase`
* `Published2.Paragroup.FourGraphs.Connection.IsBiunitary.conj`
-/

open scoped ComplexConjugate Matrix

namespace Published2.Paragroup.FourGraphs

variable {V W : Type}

/-- The four graphs with the upper and the lower graph exchanged. -/
abbrev flip (Γ : FourGraphs V W) : FourGraphs W V where
  upper := Γ.lower
  lower := Γ.upper
  Edge w v := Γ.Edge v w
  side_eq w v e := (Γ.side_eq v w e).symm
  upperWeight := Γ.lowerWeight
  lowerWeight := Γ.upperWeight
  upperWeight_pos := Γ.lowerWeight_pos
  lowerWeight_pos := Γ.upperWeight_pos

variable {Γ : FourGraphs V W}

/-- The connection with every cell turned by half a turn. -/
def Connection.halfTurn (α : Γ.Connection) : Γ.flip.Connection := fun c d a b l m n k =>
  α (k.cast (Γ.upper.adj_comm a b)) n m (l.cast (Γ.lower.adj_comm c d))

/-- The paths right and down, read backwards. -/
def turnEquiv (Γ : FourGraphs V W) (b : V) (c : W) :
    (Σ a, Γ.Edge a c × Fin (Γ.upper.adj a b)) ≃ Σ a, Fin (Γ.upper.adj b a) × Γ.Edge a c where
  toFun x := ⟨x.1, x.2.2.cast (Γ.upper.adj_comm _ _), x.2.1⟩
  invFun x := ⟨x.1, x.2.2, x.2.1.cast (Γ.upper.adj_comm _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Connection.block_halfTurn (α : Γ.Connection) (c : W) (b : V) :
    α.halfTurn.block c b =
      ((α.block b c)ᵀ).submatrix (Γ.turnEquiv b c) (Γ.flip.turnEquiv c b).symm :=
  rfl

/-- Half a turn carries biunitary connections to biunitary connections. -/
theorem Connection.IsBiunitary.halfTurn [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {α : Γ.Connection} (h : α.IsBiunitary) : α.halfTurn.IsBiunitary where
  block_mul_conjTranspose c b := by
    have hc : (α.block b c)ᵀᴴ = (α.block b c)ᴴᵀ := rfl
    rw [α.block_halfTurn, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hc,
      ← Matrix.transpose_mul, h.conjTranspose_mul_block, Matrix.transpose_one,
      Matrix.submatrix_one_equiv]
  conjTranspose_mul_block c b := by
    have hc : (α.block b c)ᵀᴴ = (α.block b c)ᴴᵀ := rfl
    rw [α.block_halfTurn, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hc,
      ← Matrix.transpose_mul, h.block_mul_conjTranspose, Matrix.transpose_one,
      Matrix.submatrix_one_equiv]
  renormalization c d a b l m n k := by
    have ha := Γ.upperWeight_pos a
    have hb := Γ.upperWeight_pos b
    have hc := Γ.lowerWeight_pos c
    have hd := Γ.lowerWeight_pos d
    have h1 : Γ.lowerWeight c * Γ.upperWeight b / (Γ.lowerWeight d * Γ.upperWeight a) *
        (Γ.upperWeight a * Γ.lowerWeight d / (Γ.upperWeight b * Γ.lowerWeight c)) = 1 := by
      field_simp
    change α k m n l = _ * conj (α (k.cast _) n m (l.cast _))
    rw [h.renormalization k m n l, map_mul, Complex.conj_ofReal, Complex.conj_conj, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), h1, Real.sqrt_one, Complex.ofReal_one,
      one_mul]

/-! ### Phases and complex conjugates -/

namespace Connection

/-- A connection multiplied by a complex number on the cells with left edge from `V₀` to `V₂`, and
by its conjugate on the mirrored cells. -/
def phase (z : ℂ) (α : Γ.Connection) : Γ.Connection :=
  fun a _ _ _ k m n l => (if Γ.upper.side a then conj z else z) * α k m n l

/-- The connection whose values are the complex conjugates. -/
def conjValue (α : Γ.Connection) : Γ.Connection := fun _ _ _ _ k m n l => conj (α k m n l)

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {α : Γ.Connection}

/-- A phase keeps a connection biunitary. -/
theorem IsBiunitary.phase (h : α.IsBiunitary) {z : ℂ} (hz : z * conj z = 1) :
    (α.phase z).IsBiunitary := by
  have hc (a : V) : (if Γ.upper.side a then conj z else z) *
      star (if Γ.upper.side a then conj z else z) = 1 := by
    split_ifs
    · rw [← starRingEnd_apply, Complex.conj_conj, mul_comm, hz]
    · exact hz
  have hb (a : V) (d : W) :
      (α.phase z).block a d = (if Γ.upper.side a then conj z else z) • α.block a d := rfl
  refine ⟨fun a d => ?_, fun a d => ?_, fun a b c d k m n l => ?_⟩
  · rw [hb, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul,
      h.block_mul_conjTranspose]
  · rw [hb, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hc,
      one_smul, h.conjTranspose_mul_block]
  · have hs : Γ.upper.side a ≠ Γ.upper.side b := Γ.upper.side_ne a b k.pos.ne'
    have hs' : (if Γ.upper.side b then conj z else z) = conj (if Γ.upper.side a then conj z else z) := by
      cases ha : Γ.upper.side a <;> cases hb : Γ.upper.side b <;> simp_all
    change (if Γ.upper.side b then conj z else z) * α _ n m _ =
      _ * conj ((if Γ.upper.side a then conj z else z) * α k m n l)
    rw [h.renormalization k m n l, hs', map_mul, mul_left_comm]

/-- A biunitary connection stays biunitary when its values are multiplied by complex numbers of
modulus one that depend on the upper edge, the numbers of an edge run in the two directions being
conjugate. -/
theorem IsBiunitary.edgePhase (h : α.IsBiunitary) {z : ∀ ⦃a b : V⦄, Fin (Γ.upper.adj a b) → ℂ}
    (hz : ∀ a b (k : Fin (Γ.upper.adj a b)), z k * starRingEnd ℂ (z k) = 1)
    (hz' : ∀ a b (k : Fin (Γ.upper.adj a b)),
      z (k.cast (Γ.upper.adj_comm a b)) = starRingEnd ℂ (z k)) :
    IsBiunitary (Γ := Γ) fun _ _ _ _ k m n l => z k * α k m n l := by
  have hb (a : V) (d : W) : block (Γ := Γ) (fun _ _ _ _ k m n l => z k * α k m n l) a d =
      α.block a d * Matrix.diagonal fun y => z y.2.1 := by
    ext x y
    rw [Matrix.mul_diagonal, mul_comm]
    rfl
  have hD (a : V) (d : W) : (Matrix.diagonal fun y : (Σ b, Fin (Γ.upper.adj a b) × Γ.Edge b d) =>
      z y.2.1) * (Matrix.diagonal fun y => z y.2.1)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun y => hz _ _ _)
  refine ⟨fun a d => ?_, fun a d => ?_, fun a b c d k m n l => ?_⟩
  · rw [hb, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), hD,
      Matrix.one_mul, h.block_mul_conjTranspose]
  · rw [hb, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (α.block a d)ᴴ,
      h.conjTranspose_mul_block, Matrix.one_mul, mul_eq_one_comm, hD]
  · rw [hz', h.renormalization k m n l, map_mul, mul_left_comm]

/-- The complex conjugates of a biunitary connection form a biunitary connection. -/
theorem IsBiunitary.conj (h : α.IsBiunitary) : α.conjValue.IsBiunitary := by
  have hb (a : V) (d : W) : α.conjValue.block a d = (α.block a d)ᴴᵀ := rfl
  refine ⟨fun a d => ?_, fun a d => ?_, fun a b c d k m n l => ?_⟩
  · have hc : ((α.block a d)ᴴᵀ)ᴴ = (α.block a d)ᵀ := by ext; simp
    rw [hb, hc, ← Matrix.transpose_mul, h.block_mul_conjTranspose, Matrix.transpose_one]
  · have hc : ((α.block a d)ᴴᵀ)ᴴ = (α.block a d)ᵀ := by ext; simp
    rw [hb, hc, ← Matrix.transpose_mul, h.conjTranspose_mul_block, Matrix.transpose_one]
  · change starRingEnd ℂ (α _ n m _) = _ * starRingEnd ℂ (starRingEnd ℂ (α k m n l))
    rw [h.renormalization k m n l, map_mul, Complex.conj_ofReal]

end Connection

end Published2.Paragroup.FourGraphs
