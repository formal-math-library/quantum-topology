/-
The multiplicities of the strands of a band structure in a graded type D structure.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Bands
import Canon.Lemmas.FurtherProofs.GraphManifold.Graded
import Canon.Lemmas.FurtherProofs.GraphManifold.Spread
import Mathlib.Order.PiLex

/-!
# Multiplicities of strands

Let a graded type D structure be homotopy equivalent to a separated band structure.  Carried over,
the part of one degree of a vector at an end only has parts at ends whose strands turn at least as
far, so in the order of the turns it is triangular, and its blocks on the diagonal are carried
along the strands.  For a parity the spread of such a block is an integer, the multiplicity of the
strand: it changes its sign with the direction, and the multiplicities of the strands on a side add
up to the signed count of the generators there.

## Main definitions

* `FurtherProofs.GraphManifold.turns`: the turns of a strand.
* `FurtherProofs.GraphManifold.endMatrix`: the block of the part of one degree at an end.

## Main results

* `FurtherProofs.GraphManifold.exists_multiplicity`: the multiplicities of the strands.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open BorderedFloer BorderedFloer.CurveUniqueness BorderedFloer.TorusAlgebra
  BorderedFloer.CurveClassification

variable {G G' : Type*} [Fintype G] [Fintype G'] [DecidableEq G] [DecidableEq G'] {N : TypeD G}
  {W : TypeD G'} (B : Bands W)

/-- The turns of the strand through an end in the squares that it crosses. -/
def turns (e : B.End) : Lex (ℕ → Fin 4) :=
  toLex fun j => B.route e j - B.side (B.next^[j] e)

/-- Strands with one sequence of sides are on the same sides throughout. -/
theorem side_iterate_eq {e e' : B.End} (hs : B.side e = B.side e') {n : ℕ}
    (h : ∀ j < n, B.route e j = B.route e' j) :
    ∀ j ≤ n, B.side (B.next^[j] e) = B.side (B.next^[j] e') := fun j hj => by
  cases j with
  | zero => exact hs
  | succ j =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', B.side_next, B.side_next]
    exact congrArg (· + 2) (h j hj)

variable {B}

/-- In a separated structure the turns determine an end on a side. -/
theorem eq_of_turns_eq (hB : B.IsSeparated) {e e' : B.End} (hs : B.side e = B.side e')
    (h : turns B e = turns B e') : e = e' := by
  refine hB e e' hs (funext fun n => ?_)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h' := congrFun (toLex_inj.1 h) n
    simp only [side_iterate_eq B hs ih n le_rfl] at h'
    exact sub_left_injective h'

/-- A strand that follows another one or leaves it turns at least as far. -/
theorem turns_le {e e' : B.End} (hs : B.side e' = B.side e)
    (h : ∀ n, B.Follows n (B.route e) e' ∨ B.Leaves n (B.route e) e') :
    turns B e ≤ turns B e' := by
  by_cases hf : ∀ n, B.Follows n (B.route e) e'
  · refine le_of_eq (toLex_inj.2 (funext fun j => ?_))
    rw [hf (j + 1) j j.lt_succ_self, side_iterate_eq B hs (hf j) j le_rfl]
  · push Not at hf
    obtain ⟨n, hn⟩ := hf
    obtain ⟨j, -, hj, hb⟩ := (h n).resolve_left hn
    refine le_of_lt ⟨j, fun i hi => ?_, ?_⟩
    · show B.route e i - B.side (B.next^[i] e) = B.route e' i - B.side (B.next^[i] e')
      rw [hj i hi, side_iterate_eq B hs hj i hi.le]
    · show B.route e j - B.side (B.next^[j] e) < B.route e' j - B.side (B.next^[j] e')
      rw [← side_iterate_eq B hs hj j le_rfl]
      have key : ∀ s t u, IsBetween s t u → t - s < u - s := by
        unfold IsBetween
        decide
      exact key _ _ _ hb

section matrix

variable {Γ : Type*} [DecidableEq Γ]

/-- The matrix of the part of degree `γ` of the vectors on the side `s`, carried over. -/
def carriedMatrix (f : Matrix G G' torusSubalgebra) (g : Matrix G' G torusSubalgebra)
    (σ : Fin 4 → G → Γ) (γ : Γ) (s : Fin 4) : Matrix G' G' (ZMod 2) :=
  Matrix.of fun z b => ∑ a, if σ s a = γ then (f a z).1 s s * (g b a).1 s s else 0

omit [DecidableEq G] [DecidableEq G'] in
/-- The part carried over is linear. -/
theorem carriedMatrix_mulVec (f : Matrix G G' torusSubalgebra) (g : Matrix G' G torusSubalgebra)
    (σ : Fin 4 → G → Γ) (γ : Γ) (s : Fin 4) (x : G' → ZMod 2) :
    (carriedMatrix f g σ γ s).mulVec x = carried f g σ γ s x := by
  funext z
  simp only [carriedMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, carried, lead, level,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp

variable (B) in
/-- The part of degree `γ` at the end `e` of the vectors at this end. -/
def endMatrix (f : Matrix G G' torusSubalgebra) (g : Matrix G' G torusSubalgebra)
    (σ : Fin 4 → G → Γ) (γ : Γ) (e : B.End) :
    Matrix (Fin (B.dim e.1)) (Fin (B.dim e.1)) (ZMod 2) :=
  (carriedMatrix f g σ γ (B.side e)).submatrix (fun i => B.gen ⟨e.1, i⟩) fun i => B.gen ⟨e.1, i⟩

/-- A matrix acts on the vector with one part by its columns there. -/
theorem part_mulVec_single (M : Matrix G' G' (ZMod 2)) (e : B.End)
    (u : Fin (B.dim e.1) → ZMod 2) (x : B.Crossing) :
    B.part (M.mulVec (B.single e.1 u)) x =
      (M.submatrix (fun i => B.gen ⟨x, i⟩) fun i => B.gen ⟨e.1, i⟩).mulVec u := by
  funext i
  simp only [Bands.part, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← B.gen.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single e.1 (fun y _ hy => ?_) (by simp)]
  · exact Finset.sum_congr rfl fun j _ =>
      congrArg _ (congrFun (B.part_single_self e.1 u) j)
  · exact Finset.sum_eq_zero fun j _ =>
      (congrArg _ (congrFun (B.part_single_ne hy u) j)).trans (mul_zero _)

section link

variable [AddCommGroup Γ] {σ : Fin 4 → G → Γ} {c : Γ} {η : Fin 4 → Γ}
  {f : Matrix G G' torusSubalgebra} {g : Matrix G' G torusSubalgebra}
  (h : IsGraded N σ c η) (hf : N.IsCompatible W f) (hg : W.IsCompatible N g)
  (hdf : N.δ * f + f * W.δ = 0) (hdg : W.δ * g + g * N.δ = 0)

include h hf hg hdf hdg in
/-- The part of one degree at an end and that of the next degree across the arc are conjugate. -/
theorem exists_endMatrix_link (e : B.End) :
    ∃ T : (Fin (B.dim e.1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (B.dim (B.link e).1) → ZMod 2),
      ∀ γ u, T ((endMatrix B f g σ γ e).mulVec u) =
        (endMatrix B f g σ (γ + c) (B.link e)).mulVec (T u) := by
  refine ⟨LinearEquiv.ofLinearMap (B.transport e (B.link e)) (B.transport (B.link e) e)
    (LinearMap.ext fun u => B.transport_transport _ _ (B.link_link e) u)
    (LinearMap.ext fun u => B.transport_transport _ _ rfl u), fun γ u => ?_⟩
  obtain ⟨z, hz, -, rfl⟩ := B.chain_single (n := 1) (f := B.route e) e (fun _ _ => rfl) u
  have hl := ((B.linked_iff (B.side_link_ne e).symm).1
    (linked_carried h hf hg hdf hdg hz γ)).2.2.2.2 e rfl rfl
  rw [← carriedMatrix_mulVec, ← carriedMatrix_mulVec, part_mulVec_single] at hl
  refine Eq.trans ?_ hl.symm
  exact congrArg (B.transport e (B.link e)) (part_mulVec_single _ e u e.1).symm

include h hg in
/-- At the other end of the crossing the degrees are shifted. -/
theorem endMatrix_flip (e : B.End) (γ : Γ) :
    endMatrix B f g σ (γ + η (B.side e)) (B.flip e) = endMatrix B f g σ γ e := by
  have key : carriedMatrix f g σ (γ + η (B.side e)) (B.side (B.flip e)) =
      carriedMatrix f g σ γ (B.side e) := Matrix.ext_of_mulVec_single fun b => by
    rw [B.side_flip, carriedMatrix_mulVec, carriedMatrix_mulVec, carried_add_two h hg]
  exact congrArg (fun M : Matrix G' G' (ZMod 2) => M.submatrix (fun i => B.gen ⟨e.1, i⟩)
    fun i => B.gen ⟨e.1, i⟩) key

include h hf hg hdf hdg in
/-- The parts carried over lead from the strand through an end to strands that turn further. -/
theorem turns_le_of_ne_zero {e e' : B.End} (hs : B.side e' = B.side e) {γ : Γ}
    {i : Fin (B.dim e.1)} {i' : Fin (B.dim e'.1)}
    (hne : carriedMatrix f g σ γ (B.side e) (B.gen ⟨e'.1, i'⟩) (B.gen ⟨e.1, i⟩) ≠ 0) :
    turns B e ≤ turns B e' := by
  refine turns_le hs fun n => ?_
  obtain ⟨z, hz⟩ := exists_chain_carried h hf hg hdf hdg γ
    (B.chain_single (n := n) (f := B.route e) e (fun _ _ => rfl) (Pi.single i 1))
  refine B.follows_or_leaves (B.isPath_route n e) hz e' hs fun h0 => hne ?_
  rw [← carriedMatrix_mulVec, part_mulVec_single, Matrix.mulVec_single_one] at h0
  exact congrFun h0 i'

end link

end matrix

section side

variable {G'' : Type*} [Fintype G''] [DecidableEq G''] {X : TypeD G''}

/-- The diagonal block of a matrix on the generators on one side. -/
def sideMatrix (N : TypeD G) (W : TypeD G') (s : Fin 4) (A : Matrix G G' torusSubalgebra) :
    Matrix {z // W.idem z = sideIdem s} {a // N.idem a = sideIdem s} (ZMod 2) :=
  Matrix.of fun z a => (A a.1 z.1).1 s s

/-- The blocks of a product are the products of the blocks. -/
theorem sideMatrix_mul {A : Matrix G G' torusSubalgebra} (hA : N.IsCompatible W A)
    (C : Matrix G' G'' torusSubalgebra) (s : Fin 4) :
    sideMatrix N X s (A * C) = sideMatrix W X s C * sideMatrix N W s A := by
  ext z a
  have key : ∀ y, ∑ m, (A a.1 y).1 s m * (C y z.1).1 m s = (C y z.1).1 s s * (A a.1 y).1 s s :=
    fun y => by
      rw [mul_comm]
      refine Finset.sum_eq_single s (fun m _ hm => ?_) (by simp)
      rcases lt_or_gt_of_ne hm with h | h
      · simp [(A a.1 y).2.1 s m h]
      · simp [(C y z.1).2.1 m s h]
  rw [sideMatrix, Matrix.of_apply, coe_mul_matrix_apply, Matrix.mul_apply]
  simp only [key]
  refine (Finset.sum_filter_of_ne (p := fun y => W.idem y = sideIdem s) fun y _ hy => ?_).symm.trans
    (Finset.sum_subtype _ (by simp) _)
  by_contra h
  exact hy (by rw [coe_apply_eq_zero_of_isCompatible hA fun h' => h h'.2, mul_zero])

/-- The blocks of the identity morphism. -/
theorem sideMatrix_idMatrix (N : TypeD G) (s : Fin 4) : sideMatrix N N s N.idMatrix = 1 := by
  ext z a
  by_cases h : z = a
  · subst h
    simp [sideMatrix, TypeD.idMatrix, coe_ι_apply, z.2]
  · rw [Matrix.one_apply_ne h, sideMatrix, Matrix.of_apply, TypeD.idMatrix,
      Matrix.diagonal_apply_ne _ fun e => h (Subtype.ext e.symm)]
    rfl

end side

section parity

variable {σ : Fin 4 → G → ZMod 2}

omit [Fintype G'] [DecidableEq G] [DecidableEq G'] in
/-- The even part is what the odd part leaves. -/
theorem lead_level_zero (f : Matrix G G' torusSubalgebra) (s : Fin 4) (v : G → ZMod 2) :
    lead f s (level σ 0 s v) = lead f s v + lead f s (level σ 1 s v) := by
  funext z
  simp only [lead, level, Pi.add_apply, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun a _ => congrArg (· * _) ?_
  generalize σ s a = t
  generalize v a = r
  revert t r
  decide

/-- **The signed count of the generators on a side** is the spread of the odd part, carried over
to a homotopy equivalent structure without differential. -/
theorem sum_sign_eq_spread (hup : IsStrictlyUpper W) (h : IsGraded N σ 1 fun _ => 1)
    {f : Matrix G G' torusSubalgebra} {g : Matrix G' G torusSubalgebra}
    {a : Matrix G G torusSubalgebra} {b : Matrix G' G' torusSubalgebra}
    (hf : N.IsCompatible W f) (hg : W.IsCompatible N g) (ha : N.IsCompatible N a)
    (hb : W.IsCompatible W b) (hdf : N.δ * f + f * W.δ = 0) (hdg : W.δ * g + g * N.δ = 0)
    (hfg : f * g = N.idMatrix + N.δ * a + a * N.δ) (hgf : g * f = W.idMatrix + W.δ * b + b * W.δ)
    (s : Fin 4) :
    ∑ x with N.idem x = sideIdem s, (-1 : ℤ) ^ (σ s x).val =
      spread ((carriedMatrix f g σ 1 s).submatrix Subtype.val Subtype.val :
        Matrix {z // W.idem z = sideIdem s} {z // W.idem z = sideIdem s} (ZMod 2)) := by
  have hW : sideMatrix W W s W.δ = 0 := Matrix.ext fun z y => hup y.1 z.1 s
  have hadd : ∀ {A C : Matrix G G torusSubalgebra}, sideMatrix N N s (A + C) =
      sideMatrix N N s A + sideMatrix N N s C := rfl
  have hadd' : ∀ {A C : Matrix G' G' torusSubalgebra}, sideMatrix W W s (A + C) =
      sideMatrix W W s A + sideMatrix W W s C := rfl
  have hfW : sideMatrix W W s W.δ * sideMatrix N W s f = 0 := by rw [hW, Matrix.zero_mul]
  have hgW : sideMatrix W N s g * sideMatrix W W s W.δ = 0 := by rw [hW, Matrix.mul_zero]
  have e₁ := congrArg (sideMatrix N W s) hdf
  have e₂ := congrArg (sideMatrix W N s) hdg
  change sideMatrix N W s (N.δ * f) + sideMatrix N W s (f * W.δ) = 0 at e₁
  change sideMatrix W N s (W.δ * g) + sideMatrix W N s (g * N.δ) = 0 at e₂
  rw [sideMatrix_mul isCompatible_δ, sideMatrix_mul hf, hfW, add_zero] at e₁
  rw [sideMatrix_mul isCompatible_δ, sideMatrix_mul hg, hgW, zero_add] at e₂
  have key := spread_mul_diagonal_mul (o := fun x : {x // N.idem x = sideIdem s} => σ s x.1)
    (D := sideMatrix N N s N.δ) (A := sideMatrix N N s a) (F := sideMatrix N W s f)
    (H := sideMatrix W N s g)
    (by rw [← sideMatrix_mul isCompatible_δ, N.δ_mul_δ]; rfl)
    (fun x y hne => h.arrow y.1 x.1 s s hne) e₁ e₂
    (by rw [← sideMatrix_mul hg, hgf, hadd', hadd', sideMatrix_mul isCompatible_δ, hW,
      Matrix.mul_zero, sideMatrix_mul hb, hW, Matrix.zero_mul, add_zero, add_zero,
      sideMatrix_idMatrix])
    (by rw [← sideMatrix_mul hf, hfg, hadd, hadd, sideMatrix_mul isCompatible_δ, sideMatrix_mul ha,
      sideMatrix_idMatrix, add_right_comm])
  rw [Finset.sum_subtype (p := fun x => N.idem x = sideIdem s) _ (by simp)
    fun x => (-1 : ℤ) ^ (σ s x).val, ← key]
  refine congrArg spread (Matrix.ext fun z y => ?_)
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, sideMatrix, Matrix.of_apply, Matrix.submatrix_apply,
    carriedMatrix]
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => N.idem x = sideIdem s) (by simp)
    fun x => (f x z.1).1 s s * σ s x * (g y.1 x).1 s s, Finset.sum_filter_of_ne fun x _ hx => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (σ s x) with e | e <;> simp [e]
  · by_contra hi
    exact hx (by rw [coe_apply_eq_zero_of_isCompatible hf fun h' => hi h'.1, zero_mul, zero_mul])

/-- **The multiplicities of the strands.**  The generators of `N` on a side, counted with the signs
of a parity, are the strands on this side of a homotopy equivalent band structure, each with a
multiplicity that is at most its dimension and changes its sign with the direction. -/
theorem exists_multiplicity (hB : B.IsSeparated) (hNW : N.IsHomotopyEquivalent W)
    (h : IsGraded N σ 1 fun _ => 1) :
    ∃ m : B.End → ℤ, (∀ e, |m e| ≤ B.dim e.1) ∧ (∀ e, m (B.link e) = -m e) ∧
      (∀ e, m (B.flip e) = -m e) ∧ ∀ s, ∑ a with N.idem a = sideIdem s, (-1 : ℤ) ^ (σ s a).val =
        ∑ e with B.side e = s, m e := by
  obtain ⟨f, g, a, b, hf, hg, ha, hb, hdf, hdg, hfg, hgf⟩ := hNW
  have hup := B.isStrictlyUpper
  -- the even and the odd part add up
  have hadd : ∀ e : B.End, endMatrix B f g σ 0 e = 1 + endMatrix B f g σ 1 e := fun e => by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have hx := lead_eq_self_of_homotopic hup b hgf (B.isOnSide_single e (Pi.single i 1))
    rw [lead_mul] at hx
    have hl : carried f g σ 0 (B.side e) (B.single e.1 (Pi.single i 1)) =
        B.single e.1 (Pi.single i 1) +
          carried f g σ 1 (B.side e) (B.single e.1 (Pi.single i 1)) := by
      rw [carried, lead_level_zero, hx]
      rfl
    rw [← carriedMatrix_mulVec, ← carriedMatrix_mulVec] at hl
    rw [Matrix.add_mulVec, Matrix.one_mulVec, endMatrix, endMatrix, ← part_mulVec_single,
      ← part_mulVec_single, hl]
    refine funext fun j => (congrArg₂ (· + ·)
      (congrFun (B.part_single_self e.1 (Pi.single i 1)) j) rfl : _ + _ = _ + _)
  have hneg : ∀ e : B.End, spread (endMatrix B f g σ 0 e) = -spread (endMatrix B f g σ 1 e) :=
    fun e => by rw [hadd, spread_one_add]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨fun e => spread (endMatrix B f g σ 1 e), fun e => ?_, fun e => ?_, fun e => ?_,
    fun s => ?_⟩
  · simpa using abs_spread_le (endMatrix B f g σ 1 e)
  · obtain ⟨T, hT⟩ := exists_endMatrix_link h hf hg hdf hdg e
    have := spread_eq_of_linearEquiv T (hT 1)
    rw [h2, hneg] at this
    exact neg_eq_iff_eq_neg.1 this.symm
  · have := endMatrix_flip h hg (f := f) e 1
    rw [h2] at this
    exact neg_eq_iff_eq_neg.1 ((hneg (B.flip e)).symm.trans (congrArg spread this))
  · rw [sum_sign_eq_spread hup h hf hg ha hb hdf hdg hfg hgf]
    let ε : (x : {e : B.End // B.side e = s}) × Fin (B.dim x.1.1) ≃ {z // W.idem z = sideIdem s} :=
      Equiv.ofBijective (fun x => ⟨B.gen ⟨x.1.1.1, x.2⟩,
          (B.idem_gen_side x.1.1 x.2).trans (congrArg sideIdem x.1.2)⟩) <| by
        constructor
        · rintro ⟨⟨e, he⟩, i⟩ ⟨⟨e', he'⟩, i'⟩ hx
          obtain ⟨h1, h2⟩ := Sigma.mk.inj (B.gen.injective (congrArg Subtype.val hx))
          obtain rfl := B.eq_of_side_eq h1 (he.trans he'.symm)
          exact congrArg (Sigma.mk _) (eq_of_heq h2)
        · rintro ⟨z, hz⟩
          obtain ⟨⟨x, i⟩, rfl⟩ := B.gen.surjective z
          obtain ⟨e, rfl, he⟩ := B.exists_end (s := s) (v := Pi.single (B.gen ⟨x, i⟩) 1) (x := x)
            (fun y hy => by
              obtain rfl : y = B.gen ⟨x, i⟩ := by
                by_contra hne
                exact hy (Pi.single_eq_of_ne hne _)
              exact hz)
            (Function.ne_iff.2 ⟨i, by simp [Bands.part]⟩)
          exact ⟨⟨⟨e, he⟩, i⟩, rfl⟩
    have := spread_sigma (M := (carriedMatrix f g σ 1 s).submatrix (fun x => (ε x).1)
      fun x => (ε x).1) (t := fun x => turns B x.1)
      (fun x y hxy => Subtype.ext (eq_of_turns_eq hB (x.2.trans y.2.symm) hxy)) fun x y hne => ?_
    · rw [Finset.sum_subtype (p := fun e => B.side e = s) _
        (fun e => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ e)])
        fun e => spread (endMatrix B f g σ 1 e)]
      refine Eq.trans ?_ (this.trans (Finset.sum_congr rfl fun e _ => ?_))
      · refine spread_eq_of_linearEquiv (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) ε)
          fun u => funext fun x => ?_
        rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.mulVec, Matrix.mulVec,
          dotProduct, dotProduct, ← ε.sum_comp]
        rfl
      · obtain ⟨e, rfl⟩ := e
        rfl
    · obtain ⟨⟨e, rfl⟩, i⟩ := y
      exact turns_le_of_ne_zero h hf hg hdf hdg x.1.2 hne

end parity

end FurtherProofs.GraphManifold
