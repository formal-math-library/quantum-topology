import Canon.Lemmas.QuantumGroup.Positivity.Objects.BasicFamily
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Traces of an automorphism on graded homomorphisms

Let an automorphism of finite order act on a system of graded homomorphisms. A twisted piece is a
piece with an isomorphism of finite order onto its image. The automorphism acts on the homomorphisms
between two twisted pieces. If the indecomposable pieces have scalar endomorphisms in degree `0` and
are permuted by the automorphism, the traces for a twisted piece are combinations of those for the
indecomposable pieces that are fixed, and the coefficients on the two sides differ by `q ↦ q⁻¹`.

* `QuantumGroup.PositivityRoute.Twist`: the automorphism.
* `QuantumGroup.PositivityRoute.TwistedPiece`: the twisted pieces.
* `QuantumGroup.PositivityRoute.TwistedPiece.twistTrace`: the traces.
* `QuantumGroup.PositivityRoute.exists_twistedPiece`: the traces for a twisted piece.

The coefficients are traces of matrices of finite order, so those of the inverse matrices are the
same (`QuantumGroup.PositivityRoute.trace_eq_trace_of_pow_eq_one`).
-/

namespace QuantumGroup.PositivityRoute

/-- **Traces over a decomposition.** If a space is the sum of the images of finitely many maps with
given coordinates, a trace on it is the sum of the traces of the diagonal components. -/
theorem trace_eq_sum_trace {V ι : Type*} {W : ι → Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [∀ k, AddCommGroup (W k)] [∀ k, Module ℝ (W k)]
    [∀ k, FiniteDimensional ℝ (W k)] (T : V →ₗ[ℝ] V) (a : ∀ k, W k →ₗ[ℝ] V)
    (b : ∀ k, V →ₗ[ℝ] W k) (h : ∀ x, ∑ k, a k (b k x) = x) :
    LinearMap.trace ℝ V T = ∑ k, LinearMap.trace ℝ (W k) (b k ∘ₗ T ∘ₗ a k) := by
  have hT : T = ∑ k, (T ∘ₗ a k) ∘ₗ b k := by
    ext x
    rw [LinearMap.sum_apply]
    exact (congrArg T (h x).symm).trans (map_sum T _ _)
  conv_lhs => rw [hT, map_sum]
  exact Finset.sum_congr rfl fun k _ => LinearMap.trace_comp_comm' _ _

/-- **A real matrix of finite order and its inverse have the same trace.** -/
theorem trace_eq_trace_of_pow_eq_one {K : Type*} [Fintype K] [DecidableEq K] {M L : Matrix K K ℝ}
    (h : M * L = 1) {n : ℕ} (hn : 0 < n) (hM : M ^ n = 1) : M.trace = L.trace := by
  have h0 : ∀ i, ((M ^ i).transpose * M ^ i).PosSemidef := fun i => by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (M ^ i)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set S := ∑ i ∈ Finset.range (m + 1), (M ^ i).transpose * M ^ i with hS
  have hpos : S.PosDef := by
    rw [hS, Finset.sum_range_succ', add_comm]
    refine Matrix.PosDef.add_posSemidef ?_ (Matrix.posSemidef_sum _ fun i _ => h0 _)
    simpa using Matrix.PosDef.one
  have hinv : M.transpose * S * M = S := by
    have h1 : M.transpose * S * M =
        ∑ i ∈ Finset.range (m + 1), (M ^ (i + 1)).transpose * M ^ (i + 1) := by
      rw [hS, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, hS, Finset.sum_range_succ, Finset.sum_range_succ', hM, pow_zero]
  have h2 : M.transpose * S = S * L := by
    rw [← hinv, Matrix.mul_assoc _ M L, h, Matrix.mul_one, hinv]
  have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hpos.isUnit
  have h3 : M.transpose = S * L * S⁻¹ := by
    rw [← h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [← Matrix.trace_transpose, h3, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

variable {O A : Type} [Ring A] [Algebra ℝ A]

/-- The homomorphisms of degree `N` between two pieces, as elements of the algebra. -/
def Piece.homs {H : GradedHoms O A} (P Q : Piece H) (N : ℤ) : Submodule ℝ A where
  carrier := {f | f ∈ H.hom P.obj Q.obj (N + P.shift - Q.shift) ∧ Q.idem * f = f ∧ f * P.idem = f}
  add_mem' {f g} hf hg := ⟨add_mem hf.1 hg.1, by rw [mul_add, hf.2.1, hg.2.1],
    by rw [add_mul, hf.2.2, hg.2.2]⟩
  zero_mem' := ⟨zero_mem _, mul_zero _, zero_mul _⟩
  smul_mem' c f hf := ⟨Submodule.smul_mem _ c hf.1, by rw [mul_smul_comm, hf.2.1],
    by rw [smul_mul_assoc, hf.2.2]⟩

namespace Piece

variable {H : GradedHoms O A} {P Q R : Piece H} {N M K : ℤ} {f g : A}

/-- Composition adds degrees. -/
theorem mul_mem_homs (hf : f ∈ P.homs Q N) (hg : g ∈ Q.homs R M) (h : N + M = K) :
    g * f ∈ P.homs R K :=
  ⟨H.mem_of_eq (H.mul_mem hf.1 hg.1) (by rw [← h]; ring), by rw [← mul_assoc, hg.2.1],
    by rw [mul_assoc, hf.2.2]⟩

/-- A membership read in an equal degree. -/
theorem mem_homs_of_eq (hf : f ∈ P.homs Q N) (h : N = M) : f ∈ P.homs Q M := h ▸ hf

/-- The identity of a piece has degree `0`. -/
theorem idem_mem_homs (P : Piece H) : P.idem ∈ P.homs P 0 :=
  ⟨H.mem_of_eq P.idem_mem (by ring), P.idem_mul_idem, P.idem_mul_idem⟩

/-- The homomorphisms of a degree form a finite-dimensional space. -/
instance finite_homs (P Q : Piece H) (N : ℤ) : FiniteDimensional ℝ (P.homs Q N) := by
  have := H.finite P.obj Q.obj (N + P.shift - Q.shift)
  exact Submodule.finiteDimensional_of_le fun f hf => hf.1

/-- Composition with a homomorphism on the left. -/
def postcomp (P : Piece H) (hg : g ∈ Q.homs R M) (h : N + M = K) :
    P.homs Q N →ₗ[ℝ] P.homs R K where
  toFun f := ⟨g * f, mul_mem_homs f.2 hg h⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

/-- Composition with a homomorphism on the right. -/
def precomp (R : Piece H) (hf : f ∈ P.homs Q N) (h : N + M = K) :
    Q.homs R M →ₗ[ℝ] P.homs R K where
  toFun g := ⟨g * f, mul_mem_homs hf g.2 h⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (smul_mul_assoc _ _ _)

end Piece

/-- An automorphism of finite order of a system of graded homomorphisms. -/
structure Twist (H : GradedHoms O A) where
  /-- The automorphism of the algebra. -/
  map : A ≃ₐ[ℝ] A
  /-- Its action on the objects. -/
  obj : O → O
  /-- It takes homomorphisms to homomorphisms between the images. -/
  map_mem : ∀ {u v : O} {N : ℤ} {f : A}, f ∈ H.hom u v N → map f ∈ H.hom (obj u) (obj v) N
  /-- The order. -/
  order : ℕ
  /-- The order is positive. -/
  order_pos : 0 < order
  /-- The power of this order is the identity. -/
  map_pow : map ^ order = 1
  /-- The iterate of this order is the identity on the objects. -/
  iterate_obj : obj^[order] = id

variable {H : GradedHoms O A}

namespace Twist

variable (τ : Twist H) {P Q : Piece H} {N : ℤ} {f : A}

/-- The image of a piece. -/
abbrev piece (P : Piece H) : Piece H where
  obj := τ.obj P.obj
  shift := P.shift
  idem := τ.map P.idem
  idem_mem := τ.map_mem P.idem_mem
  idem_mul_idem := by rw [← map_mul, P.idem_mul_idem]

/-- The image of a homomorphism. -/
theorem map_mem_homs (hf : f ∈ P.homs Q N) : τ.map f ∈ (τ.piece P).homs (τ.piece Q) N :=
  ⟨τ.map_mem hf.1, by rw [← map_mul, hf.2.1], by rw [← map_mul, hf.2.2]⟩

/-- The iterate of the order is the identity. -/
theorem iterate_map (f : A) : τ.map^[τ.order] f = f := by
  rw [← AlgEquiv.coe_pow, τ.map_pow]
  rfl

/-- An element whose image is a homomorphism between the images is a homomorphism. -/
theorem mem_homs_of_map_mem (hf : τ.map f ∈ (τ.piece P).homs (τ.piece Q) N) : f ∈ P.homs Q N := by
  refine ⟨?_, τ.map.injective ((map_mul τ.map _ _).trans hf.2.1),
    τ.map.injective ((map_mul τ.map _ _).trans hf.2.2)⟩
  have h : ∀ (n : ℕ) {u v : O} {N : ℤ} {g : A}, g ∈ H.hom u v N →
      τ.map^[n] g ∈ H.hom (τ.obj^[n] u) (τ.obj^[n] v) N := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun hg => ih (τ.map_mem hg)
  have h1 := h (τ.order - 1) hf.1
  rw [← Function.iterate_succ_apply τ.map, ← Function.iterate_succ_apply τ.obj,
    ← Function.iterate_succ_apply τ.obj, Nat.succ_eq_add_one, Nat.sub_add_cancel τ.order_pos,
    τ.iterate_map, τ.iterate_obj] at h1
  exact h1

/-- The iterate of the order fixes every piece. -/
theorem iterate_piece (P : Piece H) : τ.piece^[τ.order] P = P := by
  have h : ∀ n, (τ.piece^[n] P).obj = τ.obj^[n] P.obj ∧ (τ.piece^[n] P).shift = P.shift ∧
      (τ.piece^[n] P).idem = τ.map^[n] P.idem := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨congrArg τ.obj ih.1, ih.2.1, congrArg τ.map ih.2.2⟩
  have hext : ∀ P Q : Piece H, P.obj = Q.obj → P.shift = Q.shift → P.idem = Q.idem → P = Q := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h1 h2 h3
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    rfl
  obtain ⟨h1, h2, h3⟩ := h τ.order
  exact hext _ _ (h1.trans (by rw [τ.iterate_obj]; rfl)) h2 (h3.trans (τ.iterate_map _))

end Twist

/-- A piece with an isomorphism of finite order and degree `0` onto its image. -/
structure TwistedPiece (τ : Twist H) extends Piece H where
  /-- The isomorphism. -/
  iso : A
  /-- Its inverse. -/
  inv : A
  /-- The isomorphism is a homomorphism to the image. -/
  iso_mem : iso ∈ toPiece.homs (τ.piece toPiece) 0
  /-- The inverse is a homomorphism from the image. -/
  inv_mem : inv ∈ (τ.piece toPiece).homs toPiece 0
  /-- The inverse after the isomorphism is the identity. -/
  inv_mul_iso : inv * iso = idem
  /-- The isomorphism after the inverse is the identity of the image. -/
  iso_mul_inv : iso * inv = τ.map idem
  /-- The isomorphism has finite order. -/
  exists_iterate : ∃ m > 0, (fun f => τ.map f * iso)^[m] idem = idem

namespace TwistedPiece

variable {τ : Twist H} (P Q : TwistedPiece τ) (N : ℤ)

/-- The action on the homomorphisms between two twisted pieces. -/
def twist : P.homs Q.toPiece N →ₗ[ℝ] P.homs Q.toPiece N where
  toFun f := ⟨Q.inv * τ.map f * P.iso, by
    have h1 := H.mul_mem P.iso_mem.1 (H.mul_mem (τ.map_mem f.2.1) Q.inv_mem.1)
    refine ⟨H.mem_of_eq h1 (by simp), ?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, Q.inv_mem.2.1]
    · rw [mul_assoc, P.iso_mem.2.2]⟩
  map_add' f g := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c f := Subtype.ext (by simp)

/-- The trace on the homomorphisms of a degree between two twisted pieces. -/
noncomputable def twistTrace : ℝ := LinearMap.trace ℝ _ (P.twist Q N)

/-- A twisted piece with the opposite isomorphism. -/
def neg : TwistedPiece τ where
  toPiece := P.toPiece
  iso := -P.iso
  inv := -P.inv
  iso_mem := neg_mem P.iso_mem
  inv_mem := neg_mem P.inv_mem
  inv_mul_iso := (neg_mul_neg _ _).trans P.inv_mul_iso
  iso_mul_inv := (neg_mul_neg _ _).trans P.iso_mul_inv
  exists_iterate := by
    obtain ⟨m, hm, h⟩ := P.exists_iterate
    have h1 : ∀ n, (fun f => τ.map f * -P.iso)^[n] P.idem =
        (-1) ^ n * (fun f => τ.map f * P.iso)^[n] P.idem := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [pow_succ, mul_assoc]
    refine ⟨m + m, by omega, (h1 _).trans ?_⟩
    rw [Function.iterate_add_apply, h, h, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The opposite isomorphism has the opposite traces. -/
theorem twistTrace_neg : P.neg.twistTrace Q N = -P.twistTrace Q N :=
  (congrArg _ (LinearMap.ext fun _ => Subtype.ext (mul_neg _ _))).trans
    (map_neg (LinearMap.trace ℝ _) (P.twist Q N))

/-- **The action on the homomorphisms between two twisted pieces has finite order.** -/
theorem exists_pow_twist : ∃ n > 0, (P.twist Q N) ^ n = 1 := by
  obtain ⟨m, hm, hP⟩ := P.exists_iterate
  obtain ⟨m', hm', hQ⟩ := Q.exists_iterate
  refine ⟨τ.order * (m * m'), Nat.mul_pos τ.order_pos (Nat.mul_pos hm hm'), LinearMap.ext fun f =>
    Subtype.ext ?_⟩
  have h : ∀ n, (fun f => τ.map f * Q.iso)^[n] Q.idem * ((P.twist Q N) ^ n) f =
      τ.map^[n] f * (fun f => τ.map f * P.iso)^[n] P.idem := by
    intro n
    induction n with
    | zero => exact f.2.2.1.trans f.2.2.2.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        pow_succ', Module.End.mul_apply]
      set g := ((P.twist Q N) ^ n) f with hg
      have h1 : Q.iso * (P.twist Q N g : A) = τ.map g * P.iso := by
        change Q.iso * (Q.inv * τ.map g * P.iso) = _
        rw [← mul_assoc, ← mul_assoc, Q.iso_mul_inv, ← map_mul, g.2.2.1]
      rw [mul_assoc, h1, ← mul_assoc, ← map_mul, ih, map_mul, mul_assoc]
  have h1 := h (τ.order * (m * m'))
  have h2 : Function.IsPeriodicPt (fun f => τ.map f * Q.iso) (τ.order * (m * m')) Q.idem :=
    (Function.IsPeriodicPt.const_mul (show Function.IsPeriodicPt _ m' _ from hQ) m).const_mul _
  have h3 : Function.IsPeriodicPt (fun f => τ.map f * P.iso) (τ.order * (m * m')) P.idem :=
    (Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt _ m _ from hP) m').const_mul _
  have h4 : Function.IsPeriodicPt τ.map (τ.order * (m * m')) (f : A) :=
    Function.IsPeriodicPt.mul_const (τ.iterate_map _) _
  rw [h2.eq, h3.eq, h4.eq, (((P.twist Q N) ^ _) f).2.2.1, f.2.2.2] at h1
  exact h1

end TwistedPiece


/-- **A piece that is isomorphic to its image is a twisted piece** if its endomorphisms of degree
`0` are the scalars: the isomorphism can be scaled to one of finite order. -/
theorem Twist.exists_toPiece_eq (τ : Twist H) {P : Piece H} (h0 : P.idem ≠ 0)
    (hscalar : ∀ f ∈ P.homs P 0, ∃ z : ℝ, f = z • P.idem) {v w : A}
    (hv : v ∈ P.homs (τ.piece P) 0) (hw : w ∈ (τ.piece P).homs P 0) (hvw : v * w = τ.map P.idem)
    (hwv : w * v = P.idem) : ∃ R : TwistedPiece τ, R.toPiece = P := by
  set Φ : Module.End ℝ A := LinearMap.mulRight ℝ v ∘ₗ τ.map.toLinearMap with hΦ
  have h1 : ∀ n, (Φ ^ n) P.idem ∈ P.homs (τ.piece^[n] P) 0 ∧
      ∃ w', w' * (Φ ^ n) P.idem = P.idem := by
    intro n
    induction n with
    | zero => exact ⟨P.idem_mem_homs, P.idem, P.idem_mul_idem⟩
    | succ n ih =>
      obtain ⟨h1, w', h2⟩ := ih
      have h3 : (Φ ^ (n + 1)) P.idem = τ.map ((Φ ^ n) P.idem) * v := by
        rw [pow_succ']
        rfl
      rw [h3, Function.iterate_succ_apply']
      refine ⟨Piece.mul_mem_homs hv (τ.map_mem_homs h1) (add_zero 0), w * τ.map w', ?_⟩
      rw [mul_assoc, ← mul_assoc (τ.map w'), ← map_mul, h2, hv.2.1, hwv]
  obtain ⟨h2, w', h3⟩ := h1 τ.order
  rw [τ.iterate_piece] at h2
  obtain ⟨z, hz⟩ := hscalar _ h2
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [hz, zero_smul, mul_zero] at h3
    exact h0 h3.symm
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, c ≠ 0 ∧ c ^ τ.order = |z|⁻¹ := by
    have hpos : 0 < |z|⁻¹ := inv_pos.2 (abs_pos.2 hz0)
    exact ⟨_, (Real.rpow_pos_of_pos hpos _).ne',
      Real.rpow_inv_natCast_pow hpos.le τ.order_pos.ne'⟩
  refine ⟨{ P with
    iso := c • v
    inv := c⁻¹ • w
    iso_mem := Submodule.smul_mem _ _ hv
    inv_mem := Submodule.smul_mem _ _ hw
    inv_mul_iso := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc0, one_smul, hwv]
    iso_mul_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc0, one_smul, hvw]
    exists_iterate := ⟨τ.order * 2, Nat.mul_pos τ.order_pos two_pos, ?_⟩ }, rfl⟩
  have h4 : (fun f => τ.map f * c • v) = (c • Φ : Module.End ℝ A) :=
    funext fun f => mul_smul_comm _ _ _
  rw [h4, ← Module.End.coe_pow, smul_pow, pow_mul, pow_mul, LinearMap.smul_apply, pow_two, pow_two,
    Module.End.mul_apply, hz, map_smul, hz, smul_smul, smul_smul, hc]
  convert one_smul ℝ P.idem
  rcases abs_choice z with h | h <;> rw [h] <;> field_simp


/-- A piece is fixed when it has a non-zero homomorphism of degree `0` to its image. -/
def Twist.Fixes (τ : Twist H) (P : Piece H) : Prop := ∃ f ∈ P.homs (τ.piece P) 0, f ≠ 0

variable {J : Type} {P : J → Piece H}

namespace Decomposition

variable {Q : Piece H} (d : Decomposition (fun j => (P j).toSummand) Q.toSummand)

/-- The inclusion of a term, as an element. -/
def inclHom (k : d.Index) : A := d.incl k () ()

/-- The projection to a term, as an element. -/
def projHom (k : d.Index) : A := d.proj k () ()

/-- The degree of an inclusion is the shift. -/
theorem inclHom_mem (k : d.Index) : d.inclHom k ∈ (P (d.index k)).homs Q (d.shift k) :=
  Piece.mem_corner_iff.1 (d.incl_mem k)

/-- The degree of a projection is the opposite of the shift. -/
theorem projHom_mem (k : d.Index) : d.projHom k ∈ Q.homs (P (d.index k)) (-d.shift k) :=
  Piece.mem_corner_iff.1 (d.proj_mem k)

/-- A projection splits its inclusion. -/
theorem projHom_mul_inclHom_self (k : d.Index) :
    d.projHom k * d.inclHom k = (P (d.index k)).idem :=
  (Piece.mul_apply _ _).symm.trans (congrFun (congrFun (d.proj_mul_incl_self k) ()) ())

/-- Different terms are orthogonal. -/
theorem projHom_mul_inclHom {k l : d.Index} (h : k ≠ l) : d.projHom k * d.inclHom l = 0 :=
  (Piece.mul_apply _ _).symm.trans (congrFun (congrFun (d.proj_mul_incl k l h) ()) ())

/-- The terms add up to the identity. -/
theorem sum_inclHom_mul_projHom : ∑ k, d.inclHom k * d.projHom k = Q.idem := by
  have h := congrFun (congrFun d.sum_incl_mul_proj ()) ()
  rw [Matrix.sum_apply] at h
  exact (Finset.sum_congr rfl fun k _ => (Piece.mul_apply _ _).symm).trans h

end Decomposition

namespace IsBasicFamily

variable (hP : IsBasicFamily fun j => (P j).toSummand) {i j : J} {N : ℤ} {f : A}

include hP

/-- There are no homomorphisms of negative degree. -/
theorem eq_zero_of_mem_homs (hN : N < 0) (hf : f ∈ (P i).homs (P j) N) : f = 0 :=
  congrFun (congrFun (hP.eq_zero_of_neg i j N hN (Piece.toMatrix f)
    (Piece.toMatrix_mem_corner_iff.2 hf)) ()) ()

/-- Different members have no homomorphisms of degree `0`. -/
theorem eq_of_mem_homs (hf : f ∈ (P i).homs (P j) 0) (h : f ≠ 0) : i = j :=
  hP.eq_of_ne_zero i j (Piece.toMatrix f) (Piece.toMatrix_mem_corner_iff.2 hf) fun h' =>
    h (congrFun (congrFun h' ()) ())

/-- The members are non-zero. -/
theorem piece_idem_ne_zero (j : J) : (P j).idem ≠ 0 := fun h =>
  hP.idem_ne_zero j (Matrix.ext fun _ _ => h)

variable {τ : Twist H} (hτ : ∀ j, ∃ j', ∃ a ∈ (P j').homs (τ.piece (P j)) 0,
  ∃ b ∈ (τ.piece (P j)).homs (P j') 0, a * b = (τ.piece (P j)).idem ∧ b * a = (P j').idem)

include hτ

/-- There are no homomorphisms of negative degree from the image of a member. -/
theorem eq_zero_of_mem_homs_left (hN : N < 0) (hf : f ∈ (τ.piece (P i)).homs (P j) N) : f = 0 := by
  obtain ⟨i', a, ha, b, -, hab, -⟩ := hτ i
  have h := hP.eq_zero_of_mem_homs hN (Piece.mul_mem_homs ha hf (zero_add N))
  rw [← hf.2.2, ← hab, ← mul_assoc, h, zero_mul]

/-- There are no homomorphisms of negative degree to the image of a member. -/
theorem eq_zero_of_mem_homs_right (hN : N < 0) (hf : f ∈ (P i).homs (τ.piece (P j)) N) : f = 0 := by
  obtain ⟨j', a, -, b, hb, hab, -⟩ := hτ j
  have h := hP.eq_zero_of_mem_homs hN (Piece.mul_mem_homs hf hb (add_zero N))
  rw [← hf.2.1, ← hab, mul_assoc, h, mul_zero]

/-- A member with a non-zero homomorphism of degree `0` from its image is fixed. -/
theorem fixes_of_ne_zero (hf : f ∈ (τ.piece (P i)).homs (P i) 0) (h : f ≠ 0) :
    τ.Fixes (P i) := by
  obtain ⟨i', a, ha, b, -, hab, -⟩ := hτ i
  have h1 : f * a ≠ 0 := fun h1 => h (by rw [← hf.2.2, ← hab, ← mul_assoc, h1, zero_mul])
  obtain rfl := hP.eq_of_mem_homs (Piece.mul_mem_homs ha hf (add_zero 0)) h1
  exact ⟨a, ha, fun h2 => h1 (by rw [h2, mul_zero])⟩

/-- The fixed members are twisted pieces. -/
theorem exists_toPiece_eq (hscalar : ∀ f ∈ (P j).homs (P j) 0, ∃ z : ℝ, f = z • (P j).idem)
    (h : τ.Fixes (P j)) : ∃ R : TwistedPiece τ, R.toPiece = P j := by
  obtain ⟨f, hf, h0⟩ := h
  obtain ⟨j', a, ha, b, hb, hab, hba⟩ := hτ j
  have h1 : b * f ≠ 0 := fun h1 => h0 (by rw [← hf.2.1, ← hab, mul_assoc, h1, mul_zero])
  obtain rfl := hP.eq_of_mem_homs (Piece.mul_mem_homs hf hb (add_zero 0)) h1
  exact τ.exists_toPiece_eq (hP.piece_idem_ne_zero j) hscalar ha hb hab hba

omit hτ in
/-- Only the image of a fixed member itself has a non-zero homomorphism of degree `0` to it. -/
theorem eq_of_mem_homs_left {R : TwistedPiece τ} (hR : R.toPiece = P j)
    (hf : f ∈ (τ.piece (P i)).homs (P j) 0) (h : f ≠ 0) : i = j := by
  have h1 : R.iso * f ∈ (τ.piece (P i)).homs (τ.piece (P j)) 0 :=
    Piece.mul_mem_homs hf (hR ▸ R.iso_mem) (add_zero 0)
  obtain ⟨g, hg⟩ := τ.map.surjective (R.iso * f)
  rw [← hg] at h1
  refine hP.eq_of_mem_homs (τ.mem_homs_of_map_mem h1) ?_
  rintro rfl
  refine h ?_
  rw [← hf.2.1, ← hR, ← R.inv_mul_iso, mul_assoc, ← hg, map_zero, mul_zero]

/-- **The diagonal coefficients of an automorphism and of its inverse.** In a decomposition of a
twisted piece the terms that are copies of a fixed member with a given shift are mapped to each
other by a matrix of finite order and by its inverse; the two have the same trace. -/
theorem sum_coeff_eq (hscalar : ∀ f ∈ (P j).homs (P j) 0, ∃ z : ℝ, f = z • (P j).idem)
    {R : TwistedPiece τ} (hR : R.toPiece = P j) (Q : TwistedPiece τ)
    (d : Decomposition (fun j => (P j).toSummand) Q.toSummand) {x y : d.Index → ℝ}
    (hx : ∀ k, d.index k = j → d.projHom k * Q.inv * τ.map (d.inclHom k) = x k • R.inv)
    (hy : ∀ k, d.index k = j → τ.map (d.projHom k) * Q.iso * d.inclHom k = y k • R.iso)
    (m : ℤ) [DecidablePred fun k => d.index k = j ∧ d.shift k = m] :
    ∑ k with d.index k = j ∧ d.shift k = m, x k = ∑ k with d.index k = j ∧ d.shift k = m, y k ∧
      ∀ k, d.index k = j → d.shift k = m → (∀ k', d.index k' = j → k' = k) →
        x k = 1 ∨ x k = -1 := by
  classical
  let K := {k // d.index k = j ∧ d.shift k = m}
  have hsumK : ∀ {B : Type} [AddCommMonoid B] (F : d.Index → B),
      (∀ l, ¬ (d.index l = j ∧ d.shift l = m) → F l = 0) → ∑ l : K, F l.1 = ∑ l, F l := by
    intro B _ F hF
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => d.index k = j ∧ d.shift k = m)
      (by simp) F]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl =>
      hF l fun h => hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, h⟩)
  have h0 : R.idem ≠ 0 := by
    rw [hR]
    exact hP.piece_idem_ne_zero j
  have ha : ∀ k : K, d.inclHom k.1 ∈ R.homs Q.toPiece m := fun k => by
    have h := d.inclHom_mem k.1
    rw [k.2.1, k.2.2] at h
    rwa [hR]
  have hb : ∀ k : K, d.projHom k.1 ∈ Q.homs R.toPiece (-m) := fun k => by
    have h := d.projHom_mem k.1
    rw [k.2.1, k.2.2] at h
    rwa [hR]
  have hba : ∀ k l : K, d.projHom k.1 * d.inclHom l.1 = (1 : Matrix K K ℝ) k l • R.idem := by
    intro k l
    by_cases h : k = l
    · subst h
      rw [d.projHom_mul_inclHom_self, k.2.1, Matrix.one_apply_eq, one_smul, hR]
    · rw [d.projHom_mul_inclHom fun h' => h (Subtype.ext h'), Matrix.one_apply_ne h, zero_smul]
  obtain ⟨c, hc⟩ : ∃ c : A → ℝ, ∀ f ∈ R.homs R.toPiece 0, f = c f • R.idem := by
    rw [hR]
    exact ⟨fun f => if h : f ∈ (P j).homs (P j) 0 then (hscalar f h).choose else 0, fun f hf => by
      beta_reduce
      rw [dif_pos hf]
      exact (hscalar f hf).choose_spec⟩
  have hinj : ∀ {r s : ℝ}, r • R.idem = s • R.idem → r = s := fun h => smul_left_injective ℝ h0 h
  let M : Matrix K K ℝ := Matrix.of fun k l =>
    c (d.projHom k.1 * Q.inv * τ.map (d.inclHom l.1) * R.iso)
  let L : Matrix K K ℝ := Matrix.of fun k l =>
    c (R.inv * (τ.map (d.projHom k.1) * Q.iso * d.inclHom l.1))
  have hM : ∀ k l : K, d.projHom k.1 * Q.inv * τ.map (d.inclHom l.1) * R.iso = M k l • R.idem := by
    intro k l
    refine hc _ ?_
    rw [mul_assoc, mul_assoc]
    exact Piece.mul_mem_homs (Piece.mul_mem_homs (Piece.mul_mem_homs R.iso_mem
      (τ.map_mem_homs (ha l)) rfl) Q.inv_mem rfl) (hb k) (by ring)
  have hL : ∀ k l : K,
      R.inv * (τ.map (d.projHom k.1) * Q.iso * d.inclHom l.1) = L k l • R.idem := by
    intro k l
    refine hc _ ?_
    rw [mul_assoc]
    exact Piece.mul_mem_homs (Piece.mul_mem_homs (Piece.mul_mem_homs (ha l) Q.iso_mem rfl)
      (τ.map_mem_homs (hb k)) rfl) R.inv_mem (by ring)
  have hvan : ∀ (k : K) (l : d.Index), ¬ (d.index l = j ∧ d.shift l = m) → d.shift l ≤ m →
      d.projHom k.1 * Q.inv * τ.map (d.inclHom l) = 0 := by
    intro k l hl hle
    have h1 : d.projHom k.1 * Q.inv * τ.map (d.inclHom l) ∈
        (τ.piece (P (d.index l))).homs (P j) (d.shift l - m) := by
      rw [mul_assoc, ← hR]
      exact Piece.mul_mem_homs (Piece.mul_mem_homs (τ.map_mem_homs (d.inclHom_mem l)) Q.inv_mem rfl)
        (hb k) (by ring)
    rcases hle.lt_or_eq with h | h
    · exact hP.eq_zero_of_mem_homs_left hτ (by omega) h1
    · by_contra h2
      exact hl ⟨hP.eq_of_mem_homs_left hR (Piece.mem_homs_of_eq h1 (by omega)) h2, h⟩
  have hML : M * L = 1 := by
    ext k k'
    refine hinj ?_
    rw [← hba, Matrix.mul_apply, Finset.sum_smul]
    have h1 : ∀ l : K, (M k l * L l k') • R.idem = d.projHom k.1 * Q.inv * τ.map (d.inclHom l.1) *
        (τ.map (d.projHom l.1) * Q.iso * d.inclHom k'.1) := by
      intro l
      rw [← R.idem_mul_idem, ← smul_mul_smul_comm, ← hM, ← hL, mul_assoc _ R.iso,
        ← mul_assoc R.iso, R.iso_mul_inv]
      simp only [← mul_assoc]
      rw [mul_assoc _ (τ.map R.idem), ← map_mul, (hb l).2.1]
    rw [Finset.sum_congr rfl fun l _ => h1 l, hsumK fun l => d.projHom k.1 * Q.inv *
      τ.map (d.inclHom l) * (τ.map (d.projHom l) * Q.iso * d.inclHom k'.1)]
    · have h2 : ∀ l, d.projHom k.1 * Q.inv * τ.map (d.inclHom l) *
          (τ.map (d.projHom l) * Q.iso * d.inclHom k'.1) =
          d.projHom k.1 * Q.inv * τ.map (d.inclHom l * d.projHom l) * (Q.iso * d.inclHom k'.1) :=
        fun l => by rw [map_mul]; simp only [mul_assoc]
      have h3 : τ.map Q.idem * Q.iso = Q.iso := Q.iso_mem.2.1
      rw [Finset.sum_congr rfl fun l _ => h2 l, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
        d.sum_inclHom_mul_projHom, mul_assoc _ (τ.map _), ← mul_assoc (τ.map _), h3, mul_assoc,
        ← mul_assoc Q.inv, Q.inv_mul_iso, ← mul_assoc, (hb k).2.2]
    · intro l hl
      rcases le_or_gt (d.shift l) m with h | h
      · rw [hvan k l hl h, zero_mul]
      · have h2 : τ.map (d.projHom l) * Q.iso * d.inclHom k'.1 ∈
            (P j).homs (τ.piece (P (d.index l))) (m - d.shift l) := by
          rw [mul_assoc, ← hR]
          exact Piece.mul_mem_homs (Piece.mul_mem_homs (ha k') Q.iso_mem rfl)
            (τ.map_mem_homs (d.projHom_mem l)) (by ring)
        rw [hP.eq_zero_of_mem_homs_right hτ (by omega) h2, mul_zero]
  obtain ⟨n, hn, hT⟩ := R.exists_pow_twist Q m
  have hMn : ∀ (n : ℕ) (k l : K), d.projHom k.1 * ((R.twist Q m) ^ n) ⟨d.inclHom l.1, ha l⟩ =
      (M ^ n) k l • R.idem := by
    intro n
    induction n with
    | zero => exact hba
    | succ n ih =>
      intro k l
      set g := ((R.twist Q m) ^ n) ⟨d.inclHom l.1, ha l⟩ with hg
      have h1 : (((R.twist Q m) ^ (n + 1)) ⟨d.inclHom l.1, ha l⟩ : A) =
          Q.inv * τ.map g * R.iso := by
        rw [pow_succ', Module.End.mul_apply]
        rfl
      have h2 : (g : A) = ∑ r, d.inclHom r * (d.projHom r * g) := by
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, d.sum_inclHom_mul_projHom, g.2.2.1]
      have h3 : τ.map R.idem * R.iso = R.iso := R.iso_mem.2.1
      have h4 : d.projHom k.1 * (Q.inv * τ.map g * R.iso) =
          ∑ r, d.projHom k.1 * Q.inv * τ.map (d.inclHom r) * (τ.map (d.projHom r * g) * R.iso) := by
        conv_lhs => rw [h2, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [map_mul]; simp only [mul_assoc]
      rw [h1, h4, ← hsumK, pow_succ', Matrix.mul_apply, Finset.sum_smul]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [ih, map_smul, smul_mul_assoc, h3, mul_smul_comm, hM, smul_smul, mul_comm]
      · intro r hr
        rcases le_or_gt (d.shift r) m with h | h
        · rw [hvan k r hr h, zero_mul]
        · have h5 : d.projHom r * g ∈ (P j).homs (P (d.index r)) (m - d.shift r) := by
            rw [← hR]
            exact Piece.mul_mem_homs g.2 (d.projHom_mem r) (by ring)
          rw [hP.eq_zero_of_mem_homs (by omega) h5, map_zero, zero_mul, mul_zero]
  have hM1 : M ^ n = 1 := by
    ext k l
    refine hinj ?_
    rw [← hba, ← hMn, hT]
    rfl
  have hMx : ∀ k : K, M k k = x k.1 := fun k => hinj (by
    rw [← hM, hx k.1 k.2.1, smul_mul_assoc, R.inv_mul_iso])
  have hLy : ∀ k : K, L k k = y k.1 := fun k => hinj (by
    rw [← hL, hy k.1 k.2.1, mul_smul_comm, R.inv_mul_iso])
  have h : ∑ k, M k k = ∑ k, L k k := trace_eq_trace_of_pow_eq_one hML hn hM1
  constructor
  · rw [Finset.sum_congr rfl fun k _ => hMx k, Finset.sum_congr rfl fun k _ => hLy k] at h
    rwa [Finset.sum_subtype (p := fun k => d.index k = j ∧ d.shift k = m) _ (by simp) x,
      Finset.sum_subtype (p := fun k => d.index k = j ∧ d.shift k = m) _ (by simp) y]
  · intro k hk hm huniq
    have hK : ∀ l : K, l = ⟨k, hk, hm⟩ := fun l => Subtype.ext (huniq l.1 l.2.1)
    have h1 := congrFun (congrFun hML ⟨k, hk, hm⟩) ⟨k, hk, hm⟩
    rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨k, hk, hm⟩ fun l hl => absurd (hK l) hl,
      Matrix.one_apply_eq] at h1
    rw [Fintype.sum_eq_single ⟨k, hk, hm⟩ fun l hl => absurd (hK l) hl,
      Fintype.sum_eq_single ⟨k, hk, hm⟩ fun l hl => absurd (hK l) hl] at h
    rw [← h, hMx] at h1
    exact mul_self_eq_one_iff.1 h1

end IsBasicFamily

section Scalars

variable {τ : Twist H} {R : TwistedPiece τ} {f : A}
  (hs : ∀ f ∈ R.homs R.toPiece 0, ∃ z : ℝ, f = z • R.idem)

include hs

/-- The homomorphisms of degree `0` from the image are multiples of the inverse isomorphism. -/
theorem TwistedPiece.exists_eq_smul_inv (hf : f ∈ (τ.piece R.toPiece).homs R.toPiece 0) :
    ∃ z : ℝ, f = z • R.inv := by
  obtain ⟨z, hz⟩ := hs _ (Piece.mul_mem_homs R.iso_mem hf (add_zero 0))
  have h1 : f * τ.map R.idem = f := hf.2.2
  refine ⟨z, ?_⟩
  rw [← h1, ← R.iso_mul_inv, ← mul_assoc, hz, smul_mul_assoc, R.inv_mem.2.1]

/-- The homomorphisms of degree `0` to the image are multiples of the isomorphism. -/
theorem TwistedPiece.exists_eq_smul_iso (hf : f ∈ R.homs (τ.piece R.toPiece) 0) :
    ∃ z : ℝ, f = z • R.iso := by
  obtain ⟨z, hz⟩ := hs _ (Piece.mul_mem_homs hf R.inv_mem (add_zero 0))
  have h1 : τ.map R.idem * f = f := hf.2.1
  refine ⟨z, ?_⟩
  rw [← h1, ← R.iso_mul_inv, mul_assoc, hz, mul_smul_comm, R.iso_mem.2.2]

end Scalars

/-- The trace of a multiple of the action on the homomorphisms to a twisted piece. -/
theorem TwistedPiece.twistTrace_eq_mul {τ : Twist H} (S R : TwistedPiece τ) {P' : Piece H}
    (hR : R.toPiece = P') {N : ℤ} (U : S.homs P' N →ₗ[ℝ] S.homs P' N) (r : ℝ)
    (hU : ∀ g, (U g : A) = r • (R.inv * τ.map g * S.iso)) :
    LinearMap.trace ℝ _ U = r * S.twistTrace R N := by
  subst hR
  have h : U = r • S.twist R N := LinearMap.ext fun g => Subtype.ext (hU g)
  rw [h, map_smul, smul_eq_mul]
  rfl

/-- The trace of a multiple of the action on the homomorphisms from a twisted piece. -/
theorem TwistedPiece.twistTrace_eq_mul' {τ : Twist H} (S R : TwistedPiece τ) {P' : Piece H}
    (hR : R.toPiece = P') {N : ℤ} (U : P'.homs S.toPiece N →ₗ[ℝ] P'.homs S.toPiece N) (r : ℝ)
    (hU : ∀ g, (U g : A) = r • (S.inv * τ.map g * R.iso)) :
    LinearMap.trace ℝ _ U = r * R.twistTrace S N := by
  subst hR
  have h : U = r • R.twist S N := LinearMap.ext fun g => Subtype.ext (hU g)
  rw [h, map_smul, smul_eq_mul]
  rfl

open Classical in
/-- **The traces for a twisted piece.** Let `P` be a finite basic family with scalar endomorphisms
in degree `0` that the automorphism permutes. The fixed members are twisted pieces `R j`, with
traces `δ` in degree `0` and no traces in negative degrees. For every decomposition of a twisted
piece `Q` there are Laurent polynomials `t j` by which the traces on the homomorphisms to `Q` and,
with `q` and `q⁻¹` exchanged, from `Q` are combinations of those for the `R j`. A member that does
not occur has coefficient `0`, and one that occurs once, without shift, has coefficient `1` or
`-1`. -/
theorem exists_twistedPiece (τ : Twist H) {J : Type} [Fintype J] {P : J → Piece H}
    (hP : IsBasicFamily fun j => (P j).toSummand)
    (hscalar : ∀ j, ∀ f ∈ (P j).homs (P j) 0, ∃ z : ℝ, f = z • (P j).idem)
    (hτ : ∀ j, ∃ j', ∃ a ∈ (P j').homs (τ.piece (P j)) 0, ∃ b ∈ (τ.piece (P j)).homs (P j') 0,
      a * b = τ.map (P j).idem ∧ b * a = (P j').idem) :
    ∃ R : {j // τ.Fixes (P j)} → TwistedPiece τ,
      (∀ j, (R j).toPiece = P j) ∧
      (∀ i j, (∀ N < 0, (R i).twistTrace (R j) N = 0) ∧
        (R i).twistTrace (R j) 0 = if i = j then 1 else 0) ∧
      ∀ (Q : TwistedPiece τ) (d : Decomposition (fun j => (P j).toSummand) Q.toSummand),
        ∃ t : {j // τ.Fixes (P j)} → ℤ →₀ ℝ,
          (∀ j, (∀ k, d.index k ≠ j.1) → t j = 0) ∧
          (∀ j k, d.index k = j.1 → d.shift k = 0 → (∀ k', d.index k' = j.1 → k' = k) →
            t j = Finsupp.single 0 1 ∨ t j = Finsupp.single 0 (-1)) ∧
          ∀ (S : TwistedPiece τ) (N : ℤ),
            S.twistTrace Q N = ∑ j, (t j).sum (fun m r => r * S.twistTrace (R j) (N - m)) ∧
            Q.twistTrace S N = ∑ j, (t j).sum (fun m r => r * (R j).twistTrace S (N + m)) := by
  choose R hR using fun j : {j // τ.Fixes (P j)} => hP.exists_toPiece_eq hτ (hscalar j.1) j.2
  have hs : ∀ j, ∀ f ∈ (R j).homs (R j).toPiece 0, ∃ z : ℝ, f = z • (R j).idem := by
    intro j
    rw [hR]
    exact hscalar _
  refine ⟨R, hR, fun i j => ⟨fun N hN => ?_, ?_⟩, fun Q d => ?_⟩
  · have h0 : ∀ f ∈ (R i).homs (R j).toPiece N, f = 0 := by
      rw [hR, hR]
      exact fun f hf => hP.eq_zero_of_mem_homs hN hf
    have h : (R i).twist (R j) N = 0 := LinearMap.ext fun f => Subtype.ext (h0 _ (Subtype.prop _))
    rw [TwistedPiece.twistTrace, h, map_zero]
  · split_ifs with hij
    · subst hij
      have h0 : (R i).idem ≠ 0 := by
        rw [hR]
        exact hP.piece_idem_ne_zero _
      have h : (R i).twist (R i) 0 = LinearMap.id := LinearMap.ext fun f => Subtype.ext (by
        obtain ⟨z, hz⟩ := hs i f.1 f.2
        change (R i).inv * τ.map f.1 * (R i).iso = f.1
        have h1 : τ.map (R i).idem * (R i).iso = (R i).iso := (R i).iso_mem.2.1
        rw [hz, map_smul, mul_smul_comm, smul_mul_assoc, mul_assoc, h1, (R i).inv_mul_iso])
      rw [TwistedPiece.twistTrace, h, LinearMap.trace_id, finrank_eq_one_iff'.2
        ⟨⟨(R i).idem, (R i).idem_mem_homs⟩, fun h' => h0 (congrArg Subtype.val h'), fun f => by
          obtain ⟨z, hz⟩ := hs i f.1 f.2
          exact ⟨z, Subtype.ext hz.symm⟩⟩, Nat.cast_one]
    · have h0 : ∀ f ∈ (R i).homs (R j).toPiece 0, f = 0 := by
        rw [hR, hR]
        intro f hf
        by_contra h2
        exact hij (Subtype.ext (hP.eq_of_mem_homs hf h2))
      have h : (R i).twist (R j) 0 = 0 := LinearMap.ext fun f => Subtype.ext (h0 _ (Subtype.prop _))
      rw [TwistedPiece.twistTrace, h, map_zero]
  have hx : ∀ (j : {j // τ.Fixes (P j)}) (k : d.Index), ∃ x : ℝ, d.index k = j.1 →
      d.projHom k * Q.inv * τ.map (d.inclHom k) = x • (R j).inv := by
    intro j k
    by_cases hk : d.index k = j.1
    · obtain ⟨z, hz⟩ := TwistedPiece.exists_eq_smul_inv (hs j)
        (f := d.projHom k * Q.inv * τ.map (d.inclHom k)) (by
          have h1 := d.inclHom_mem k
          have h2 := d.projHom_mem k
          rw [hk, ← hR] at h1 h2
          rw [mul_assoc]
          exact Piece.mul_mem_homs (Piece.mul_mem_homs (τ.map_mem_homs h1) Q.inv_mem rfl) h2
            (by ring))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hk⟩
  have hy : ∀ (j : {j // τ.Fixes (P j)}) (k : d.Index), ∃ y : ℝ, d.index k = j.1 →
      τ.map (d.projHom k) * Q.iso * d.inclHom k = y • (R j).iso := by
    intro j k
    by_cases hk : d.index k = j.1
    · obtain ⟨z, hz⟩ := TwistedPiece.exists_eq_smul_iso (hs j)
        (f := τ.map (d.projHom k) * Q.iso * d.inclHom k) (by
          have h1 := d.inclHom_mem k
          have h2 := d.projHom_mem k
          rw [hk, ← hR] at h1 h2
          rw [mul_assoc]
          exact Piece.mul_mem_homs (Piece.mul_mem_homs h1 Q.iso_mem rfl) (τ.map_mem_homs h2)
            (by ring))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose x hx using hx
  choose y hy using hy
  have hxy := fun (j : {j // τ.Fixes (P j)}) (m : ℤ) =>
    hP.sum_coeff_eq hτ (hscalar j.1) (hR j) Q d (hx j) (hy j) m
  have ht : ∀ j : {j // τ.Fixes (P j)},
      ∑ k with d.index k = j.1, Finsupp.single (d.shift k) (x j k) =
        ∑ k with d.index k = j.1, Finsupp.single (d.shift k) (y j k) := by
    intro j
    ext m
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter]
    exact (hxy j m).1
  refine ⟨fun j => ∑ k with d.index k = j.1, Finsupp.single (d.shift k) (x j k), ?_, ?_, ?_⟩
  · exact fun j hj => Finset.sum_eq_zero fun k hk => absurd (Finset.mem_filter.1 hk).2 (hj k)
  · intro j k hk hk0 huniq
    beta_reduce
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) fun l hl hlk =>
      absurd (huniq l (Finset.mem_filter.1 hl).2) hlk, hk0]
    exact ((hxy j 0).2 k hk hk0 huniq).imp (congrArg _) (congrArg _)
  intro S N
  have hsum : ∀ (w : {j // τ.Fixes (P j)} → d.Index → ℝ) (F : {j // τ.Fixes (P j)} → ℤ → ℝ),
      ∑ j, (∑ k with d.index k = j.1, Finsupp.single (d.shift k) (w j k)).sum
        (fun m r => r * F j m) =
      ∑ k, ∑ j, if d.index k = j.1 then w j k * F j (d.shift k) else 0 := by
    intro w F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.sum_single_index (zero_mul _)]
  constructor
  · rw [hsum x fun j m => S.twistTrace (R j) (N - m), TwistedPiece.twistTrace,
      trace_eq_sum_trace _
        (fun k => Piece.postcomp S.toPiece (d.inclHom_mem k) (sub_add_cancel N (d.shift k)))
        (fun k => Piece.postcomp S.toPiece (d.projHom_mem k) (sub_eq_add_neg N (d.shift k)).symm)
        fun f => Subtype.ext ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have h : ∀ g : S.homs (P (d.index k)) (N - d.shift k),
          d.projHom k * (Q.inv * τ.map (d.inclHom k * g) * S.iso) =
            d.projHom k * Q.inv * τ.map (d.inclHom k) * (τ.map g * S.iso) := fun g => by
        rw [map_mul]
        simp only [mul_assoc]
      by_cases hk : τ.Fixes (P (d.index k))
      · rw [Fintype.sum_eq_single ⟨d.index k, hk⟩ fun j hj => if_neg fun h =>
          hj (Subtype.ext h.symm), if_pos rfl]
        refine TwistedPiece.twistTrace_eq_mul S _ (hR ⟨d.index k, hk⟩) _ _ fun g => (h g).trans ?_
        rw [hx ⟨d.index k, hk⟩ k rfl, smul_mul_assoc, mul_assoc]
      · rw [Finset.sum_eq_zero fun j _ => if_neg fun h : d.index k = j.1 => hk (by
          rw [h]
          exact j.2)]
        refine (congrArg _ (LinearMap.ext fun g => Subtype.ext ((h g).trans ?_))).trans (map_zero _)
        have h1 : d.projHom k * Q.inv * τ.map (d.inclHom k) ∈
            (τ.piece (P (d.index k))).homs (P (d.index k)) 0 := by
          rw [mul_assoc]
          exact Piece.mul_mem_homs (Piece.mul_mem_homs (τ.map_mem_homs (d.inclHom_mem k)) Q.inv_mem
            rfl) (d.projHom_mem k) (by ring)
        rw [by_contra fun h2 => hk (hP.fixes_of_ne_zero hτ h1 h2), zero_mul]
        rfl
    · rw [AddSubmonoidClass.coe_finsetSum]
      have h : ∀ k, d.inclHom k * (d.projHom k * f) = d.inclHom k * d.projHom k * f :=
        fun k => (mul_assoc _ _ _).symm
      refine (Finset.sum_congr rfl fun k _ => h k).trans ?_
      rw [← Finset.sum_mul, d.sum_inclHom_mul_projHom, f.2.2.1]
  · rw [Finset.sum_congr rfl fun j _ => congrArg (fun t : ℤ →₀ ℝ => t.sum fun m r =>
      r * (R j).twistTrace S (N + m)) (ht j), hsum y fun j m => (R j).twistTrace S (N + m),
      TwistedPiece.twistTrace, trace_eq_sum_trace _
        (fun k => Piece.precomp S.toPiece (d.projHom_mem k) (neg_add_cancel_comm_assoc _ _))
        (fun k => Piece.precomp S.toPiece (d.inclHom_mem k) (add_comm (d.shift k) N))
        fun f => Subtype.ext ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have h : ∀ g : (P (d.index k)).homs S.toPiece (N + d.shift k),
          S.inv * τ.map (g * d.projHom k) * Q.iso * d.inclHom k =
            S.inv * τ.map g * (τ.map (d.projHom k) * Q.iso * d.inclHom k) := fun g => by
        rw [map_mul]
        simp only [mul_assoc]
      by_cases hk : τ.Fixes (P (d.index k))
      · rw [Fintype.sum_eq_single ⟨d.index k, hk⟩ fun j hj => if_neg fun h =>
          hj (Subtype.ext h.symm), if_pos rfl]
        refine TwistedPiece.twistTrace_eq_mul' S _ (hR ⟨d.index k, hk⟩) _ _ fun g => (h g).trans ?_
        rw [hy ⟨d.index k, hk⟩ k rfl, mul_smul_comm]
      · rw [Finset.sum_eq_zero fun j _ => if_neg fun h : d.index k = j.1 => hk (by
          rw [h]
          exact j.2)]
        refine (congrArg _ (LinearMap.ext fun g => Subtype.ext ((h g).trans ?_))).trans (map_zero _)
        have h1 : τ.map (d.projHom k) * Q.iso * d.inclHom k ∈
            (P (d.index k)).homs (τ.piece (P (d.index k))) 0 := by
          rw [mul_assoc]
          exact Piece.mul_mem_homs (Piece.mul_mem_homs (d.inclHom_mem k) Q.iso_mem rfl)
            (τ.map_mem_homs (d.projHom_mem k)) (by ring)
        rw [by_contra fun h2 => hk ⟨_, h1, h2⟩, mul_zero]
        rfl
    · rw [AddSubmonoidClass.coe_finsetSum]
      have h : ∀ k, f * d.inclHom k * d.projHom k = f * (d.inclHom k * d.projHom k) :=
        fun k => mul_assoc _ _ _
      refine (Finset.sum_congr rfl fun k _ => h k).trans ?_
      rw [← Finset.mul_sum, d.sum_inclHom_mul_projHom, f.2.2.2]

end QuantumGroup.PositivityRoute
