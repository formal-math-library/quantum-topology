import Canon.Export.Invariant.TLTensorAction
import Canon.Lemmas.TemperleyLieb.VertexModel

/-!
# The vertex model of the Temperley–Lieb algebra and its action on tensor powers

For `u * v = 1` the proofs let the Temperley–Lieb algebra `TL_n(u + v)` act on functions of infinite
spin states `ℕ → Bool` (`TemperleyLieb.VertexModel.rep`). The official action is the one on the
tensor power `V^⊗n` of the natural module of quantum `sl₂` at a unit `ζ`
(`Export.tlTensorAction`), with loop value `-ζ - ζ⁻¹`. The generators act on the first `n` spins
only, so a function of spin states is a family of vectors of `V^⊗n`, indexed by the states of the
other spins, and the algebra acts on every member of the family by the official action at
`ζ = -u`.

## Main definitions

* `Published2.Links.SpinChain.split`: functions of spin states as families of vectors of `V^⊗n`.

## Main results

* `Published2.Links.SpinChain.split_rep`: the algebra acts on each of these vectors by the official
  action.
-/

noncomputable section

namespace Published2.Links.SpinChain

open Export TemperleyLieb

variable {R : Type*} [CommRing R]

/-- Temperley–Lieb algebras with equal loop values are equal. -/
def loopCast {δ δ' : R} (h : δ = δ') (n : ℕ) : TemperleyLieb R δ n ≃ₐ[R] TemperleyLieb R δ' n :=
  h ▸ AlgEquiv.refl

/-- The identification of Temperley–Lieb algebras with equal loop values keeps the generators. -/
theorem loopCast_e {δ δ' : R} (h : δ = δ') (n : ℕ) (i : Fin (n - 1)) :
    loopCast h n (e R δ n i) = e R δ' n i := by
  subst h
  rfl

/-- The letters of the basis `v₀`, `v₁` as spins: `v₀` is up and `v₁` is down. -/
def spin : Fin 2 ≃ Bool where
  toFun x := x = 0
  invFun b := if b then 0 else 1
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- A word of length `n` followed by a spin state is a spin state. -/
def join (n : ℕ) : (ℕ → Bool) × (Fin n → Fin 2) ≃ (ℕ → Bool) where
  toFun p x := if h : x < n then spin (p.2 ⟨x, h⟩) else p.1 (x - n)
  invFun s := (fun x => s (x + n), fun i => spin.symm (s i))
  left_inv p := by simp
  right_inv s := by
    funext x
    by_cases h : x < n
    · simp [h]
    · simp [h, Nat.sub_add_cancel (not_lt.1 h)]

/-- Functions of spin states are families, indexed by the states behind the first `n` spins, of
vectors of the tensor power `V^⊗n`. -/
def split (R : Type*) [CommRing R] (n : ℕ) :
    ((ℕ → Bool) → R) ≃ₗ[R] ((ℕ → Bool) → (Fin n → Fin 2) → R) :=
  (LinearEquiv.funCongrLeft R R (join n)).trans (LinearEquiv.curry R R _ _)

/-- The vectors of the family of a function of spin states. -/
theorem split_apply (n : ℕ) (f : (ℕ → Bool) → R) (τ : ℕ → Bool) (w : Fin n → Fin 2) :
    split R n f τ w = f (join n (τ, w)) := rfl

/-- Exchanging two neighbouring spins exchanges the letters. -/
theorem flip_join {n : ℕ} (i : Fin (n - 1)) (τ : ℕ → Bool) (w : Fin n → Fin 2) :
    VertexModel.flip (join n (τ, w)) i =
      join n (τ, setLetters w (leftPos i) (rightPos i) (w (rightPos i)) (w (leftPos i))) := by
  funext x
  have hi : (i : ℕ) + 1 < n := by omega
  rcases eq_or_ne x i with rfl | h
  · rw [VertexModel.flip_left]
    simp [join, hi, (Nat.lt_succ_self _).trans hi, setLetters, leftPos, rightPos]
  rcases eq_or_ne x (i + 1) with rfl | h'
  · rw [VertexModel.flip_right]
    simp [join, hi, (Nat.lt_succ_self _).trans hi, setLetters, leftPos, rightPos]
  · rw [VertexModel.flip_of_ne _ h h']
    simp [join, setLetters, leftPos, rightPos, h, h']

/-- The operator of a pair of neighbouring spins is the cup after the cap on the two factors. -/
theorem split_T (ζ : Rˣ) (n : ℕ) (i : Fin (n - 1)) (f : (ℕ → Bool) → R) (τ : ℕ → Bool) :
    split R n (VertexModel.T (-(ζ : R)) (-((ζ⁻¹ : Rˣ) : R)) i f) τ =
      cupCapOp ζ (leftPos i) (rightPos i) (split R n f τ) := by
  funext w
  have hl : join n (τ, w) i = spin (w (leftPos i)) := dif_pos (leftPos i).2
  have hr : join n (τ, w) (i + 1) = spin (w (rightPos i)) := dif_pos (rightPos i).2
  have hw : setLetters w (leftPos i) (rightPos i) (w (leftPos i)) (w (rightPos i)) = w := by
    simp [setLetters]
  rw [split_apply, VertexModel.T_apply, cupCapOp_apply, flip_join, hl, hr, split_apply, split_apply]
  generalize w (leftPos i) = x at *
  generalize w (rightPos i) = y at *
  fin_cases x <;> fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one] at hw ⊢
  · simp [cupWeight]
  · rw [hw]
    simp [cupWeight, spin, mul_add, sub_eq_add_neg]
  · rw [hw]
    simp [cupWeight, spin, sub_eq_add_neg, add_comm]
  · simp [cupWeight]

/-- The parameter `ζ = -u` of the official action for a pair `u`, `v` with `u * v = 1`. -/
def parameter {u v : R} (huv : u * v = 1) : Rˣ :=
  -⟨u, v, huv, (mul_comm v u).trans huv⟩

/-- The loop value `u + v` of the vertex model is the loop value `-ζ - ζ⁻¹` of the official
action. -/
theorem add_eq_loopValue {u v : R} (huv : u * v = 1) :
    u + v = -(parameter huv : R) - (((parameter huv)⁻¹ : Rˣ) : R) := by
  simp [parameter]

/-- **The vertex model consists of tensor powers.** For all `u`, `v` with `u * v = 1` the vertex
representation of `TL_n(u + v)` is, along the linear isomorphism `split`, the official action at
`ζ = -u` on each member of a family of vectors of `V^⊗n`. -/
theorem split_rep {u v : R} (huv : u * v = 1) (n : ℕ) (x : TemperleyLieb R (u + v) n)
    (f : (ℕ → Bool) → R) (τ : ℕ → Bool) :
    split R n (VertexModel.rep u v huv n x f) τ =
      tlTensorAction (parameter huv) n (loopCast (add_eq_loopValue huv) n x) (split R n f τ) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R (u + v) n) x
  induction a using FreeAlgebra.induction generalizing f with
  | grade0 r =>
    simp only [AlgHom.commutes, AlgEquiv.commutes]
    rfl
  | grade1 i =>
    change split R n (VertexModel.rep u v huv n (e R (u + v) n i) f) τ =
      tlTensorAction (parameter huv) n
        (loopCast (add_eq_loopValue huv) n (e R (u + v) n i)) (split R n f τ)
    rw [VertexModel.rep_e, loopCast_e, tlTensorAction, Model.lift_e, ← split_T]
    simp [parameter]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, ha, hb]

end Published2.Links.SpinChain
