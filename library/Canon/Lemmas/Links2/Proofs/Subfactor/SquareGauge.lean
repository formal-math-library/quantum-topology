/-
Gauges of biunitary connections on graphs without multiple edges.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.BiunitarySquare

/-!
# Gauges on four graphs without multiple edges

On a square of graphs without multiple edges a gauge gives a phase to every edge
(`SmallIndexSubfactors.act`); on four graphs in general it gives a unitary matrix to any two
vertices (`Published2.Paragroup.FourGraphs.Gauge.act`).  Both act on connections in the same way.

## Main results

* `Published2.Links.SquareGauge.act_gauge`: the phases act as the gauge they form.
* `Published2.Links.SquareGauge.exists_phases`: every gauge acts as a choice of phases.
* `Published2.Links.SquareGauge.gaugeEq_iff`: gauge equivalence is the same relation.
-/

open scoped ComplexConjugate Matrix

noncomputable section

namespace Published2.Links.SquareGauge

open SmallIndexSubfactors Published2.Paragroup BiunitarySquare

/-- On four graphs without multiple edges a gauge multiplies the value of a cell by four numbers. -/
theorem act_apply {V V' : Type} {Γ : FourGraphs V V'} (hΓ : Γ.IsSimple) (v : Γ.Gauge)
    (α : Γ.Connection) {a b : V} {c d : V'} (k : Fin (Γ.upper.adj a b)) (m : Γ.Edge a c)
    (n : Γ.Edge b d) (l : Fin (Γ.lower.adj c d)) :
    v.act α k m n l = conj ((v.vertical a c).1 m m) * conj ((v.lower c d).1 l l) * α k m n l *
      (v.upper a b).1 k k * (v.vertical b d).1 n n := by
  have := hΓ.subsingleton_upper a b
  have := hΓ.subsingleton_lower c d
  have := hΓ.subsingleton_edge a c
  have := hΓ.subsingleton_edge b d
  rw [FourGraphs.Gauge.act, Fintype.sum_subsingleton _ k, Fintype.sum_subsingleton _ m,
    Fintype.sum_subsingleton _ n, Fintype.sum_subsingleton _ l]

variable {X Y Z U : Type}

/-- The phases of the edges of the upper graph. -/
def upperPhase (g : Edge X Y Z U → Circle) : X ⊕ Y → X ⊕ Y → Circle
  | .inl x, .inr y => g (.inl (.inl (x, y)))
  | .inr y, .inl x => (g (.inl (.inl (x, y))))⁻¹
  | _, _ => 1

/-- The phases of the edges of the lower graph, read backwards. -/
def lowerPhase (g : Edge X Y Z U → Circle) : Z ⊕ U → Z ⊕ U → Circle
  | .inl z, .inr u => (g (.inl (.inr (z, u))))⁻¹
  | .inr u, .inl z => g (.inl (.inr (z, u)))
  | _, _ => 1

/-- The phases of the vertical edges, those on the left read backwards. -/
def verticalPhase (g : Edge X Y Z U → Circle) : X ⊕ Y → Z ⊕ U → Circle
  | .inl x, .inl z => (g (.inr (.inl (x, z))))⁻¹
  | .inr y, .inr u => g (.inr (.inr (y, u)))
  | _, _ => 1

/-- The unitary matrix of a phase. -/
def scalar {ι : Type} [Fintype ι] [DecidableEq ι] (c : Circle) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun _ => (c : ℂ), Matrix.mem_unitaryGroup_iff.2 (by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    exact congrArg _ (funext fun _ => (Complex.mul_conj _).trans (by simp)))⟩

theorem scalar_cast {m n : ℕ} (e : m = n) {c c' : Circle} (hc : c' = c⁻¹) (k k' : Fin m) :
    (scalar (ι := Fin n) c').1 (k.cast e) (k'.cast e) = conj ((scalar (ι := Fin m) c).1 k k') := by
  subst e
  simp only [scalar, Matrix.diagonal_apply, Fin.cast_eq_self, hc, Circle.coe_inv_eq_conj]
  split_ifs <;> simp

/-- The gauge given by a phase for every edge. -/
def gauge (G : Square X Y Z U) (h : IsPositive G) (g : Edge X Y Z U → Circle) :
    (fourGraphs G h).Gauge where
  upper a b := scalar (upperPhase g a b)
  lower c d := scalar (lowerPhase g c d)
  vertical a c := scalar (verticalPhase g a c)
  upper_cast := by
    rintro (x | y) (x' | y') k k' <;> exact scalar_cast _ (by simp [upperPhase]) k k'
  lower_cast := by
    rintro (x | y) (x' | y') k k' <;> exact scalar_cast _ (by simp [lowerPhase]) k k'

/-- **Gauges.**  On a square with positive weights a choice of phases acts on the values of the
cells as the gauge on the four graphs that the phases form. -/
theorem act_gauge (G : Square X Y Z U) (h : IsPositive G) (g : Edge X Y Z U → Circle)
    (W : Cells X Y Z U) : (gauge G h g).act (connection G h W) = connection G h (act g W) := by
  funext a b c d k m n l
  rw [act_apply (isSimple_fourGraphs G h)]
  show conj ((scalar (verticalPhase g a c)).1 m m) * conj ((scalar (lowerPhase g c d)).1 l l) *
    corner G W a b c d * (scalar (upperPhase g a b)).1 k k * (scalar (verticalPhase g b d)).1 n n =
      corner G (act g W) a b c d
  simp only [scalar, Matrix.diagonal_apply_eq]
  rcases a with x | y <;> rcases b with x' | y' <;> rcases c with z | u <;>
    rcases d with z' | u' <;>
    try first | exact k.elim0 | exact m.elim0 | exact n.elim0 | exact l.elim0
  all_goals
    simp only [verticalPhase, lowerPhase, upperPhase, corner, act, phase, Circle.coe_inv_eq_conj,
      Circle.coe_mul, map_mul, Complex.conj_conj]
    ring

/-- A unitary matrix with one row is given by a phase. -/
theorem exists_entry_one (u : Matrix.unitaryGroup (Fin 1) ℂ) : ∃ c : Circle, u.1 0 0 = c := by
  have h := congrFun₂ (Matrix.mem_unitaryGroup_iff.1 u.2) 0 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, Matrix.star_apply, RCLike.star_def,
    Complex.mul_conj] at h
  refine ⟨⟨u.1 0 0, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, one_pow]
  exact_mod_cast h

/-- A unitary matrix with at most one row is given by a phase. -/
theorem exists_entry {b : Bool} (u : Matrix.unitaryGroup (Fin b.toNat) ℂ) :
    ∃ c : Circle, ∀ k, u.1 k k = c := by
  cases b
  · exact ⟨1, fun k => k.elim0⟩
  · obtain ⟨c, hc⟩ := exists_entry_one u
    refine ⟨c, fun k => ?_⟩
    rwa [show k = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]

/-- Every gauge on the four graphs of a square acts as a choice of phases. -/
theorem exists_phases (G : Square X Y Z U) (h : IsPositive G) (v : (fourGraphs G h).Gauge) :
    ∃ g : Edge X Y Z U → Circle, ∀ W : Cells X Y Z U,
      v.act (connection G h W) = connection G h (act g W) := by
  choose p hp using fun x y => exists_entry (b := G.top x y) (v.upper (.inl x) (.inr y))
  choose q hq using fun z u => exists_entry (b := G.bottom z u) (v.lower (.inl z) (.inr u))
  choose r hr using fun x z => exists_entry (b := G.left x z) (v.vertical (.inl x) (.inl z))
  choose s hs using fun y u => exists_entry (b := G.right y u) (v.vertical (.inr y) (.inr u))
  refine ⟨Sum.elim (Sum.elim (fun e => p e.1 e.2) fun e => (q e.1 e.2)⁻¹)
    (Sum.elim (fun e => (r e.1 e.2)⁻¹) fun e => s e.1 e.2), fun W => ?_⟩
  funext a b c d k m n l
  rw [act_apply (isSimple_fourGraphs G h)]
  rcases a with x | y <;> rcases b with x' | y' <;> rcases c with z | u <;>
    rcases d with z' | u' <;>
    try first | exact k.elim0 | exact m.elim0 | exact n.elim0 | exact l.elim0
  · have e1 : (v.upper (.inl x) (.inr y')).1 k k = p x y' := hp x y' k
    have e2 : (v.lower (.inl z) (.inr u')).1 l l = q z u' := hq z u' l
    have e3 : (v.vertical (.inl x) (.inl z)).1 m m = r x z := hr x z m
    have e4 : (v.vertical (.inr y') (.inr u')).1 n n = s y' u' := hs y' u' n
    rw [e1, e2, e3, e4]
    simp only [connection, corner, act, phase, Sum.elim_inl, Sum.elim_inr, Circle.coe_inv_eq_conj,
      Circle.coe_mul]
    ring
  · have e1 : (v.upper (.inr y) (.inl x')).1 k k = conj (p x' y : ℂ) :=
      (v.upper_cast (.inl x') (.inr y) k k).trans (congrArg conj (hp x' y k))
    have e2 : (v.lower (.inr u) (.inl z')).1 l l = conj (q z' u : ℂ) :=
      (v.lower_cast (.inl z') (.inr u) l l).trans (congrArg conj (hq z' u l))
    have e3 : (v.vertical (.inr y) (.inr u)).1 m m = s y u := hs y u m
    have e4 : (v.vertical (.inl x') (.inl z')).1 n n = r x' z' := hr x' z' n
    rw [e1, e2, e3, e4]
    simp only [connection, corner, act, phase, Sum.elim_inl, Sum.elim_inr, Circle.coe_inv_eq_conj,
      Circle.coe_mul, map_mul, Complex.conj_conj]
    ring

/-- **Gauge equivalence.**  Values that vanish off the cells of a square with positive weights are
gauge equivalent exactly when some gauge on the four graphs carries one connection to the other. -/
theorem gaugeEq_iff (G : Square X Y Z U) (h : IsPositive G) {W W' : Cells X Y Z U}
    (hW : ∀ x u z y, ¬ G.IsCell x u z y → W x u z y = 0)
    (hW' : ∀ x u z y, ¬ G.IsCell x u z y → W' x u z y = 0) :
    GaugeEq W W' ↔
      ∃ v : (fourGraphs G h).Gauge, v.act (connection G h W) = connection G h W' := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨gauge G h g, act_gauge G h g W⟩
  · rintro ⟨v, hv⟩
    obtain ⟨g, hg⟩ := exists_phases G h v
    refine ⟨g, ?_⟩
    have hact : ∀ x u z y, ¬ G.IsCell x u z y → act g W x u z y = 0 := fun x u z y hc => by
      rw [act, hW x u z y hc, mul_zero]
    rw [← cells_connection G h hact, ← hg W, hv, cells_connection G h hW']

end Published2.Links.SquareGauge
