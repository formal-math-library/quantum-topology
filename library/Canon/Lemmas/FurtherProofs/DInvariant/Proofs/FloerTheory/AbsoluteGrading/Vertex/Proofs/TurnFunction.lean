import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Proofs.PushGeneration
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Proofs.StabiliserGenerationOne
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.PlanarValue

/-!
# The crossed homomorphism of a winding function

Let `W` be a function on the free group, constant on conjugacy classes, that is `0` on the first
generators, `m` on the second generators and on the joins of neighbouring handles and `-m` on the
inverses of the second generators.  If `f` is a crossed homomorphism by which `W` changes along
the generators and the joins, then `f` is `m` times the shifted homomorphism `k'`.

Route: the function `θ x = formFun x - ω(v, x)` changes by `k'`, so the difference `D` of `f` and
`m k'` sees only the difference of `W` and `m θ`.  It vanishes on the exchanges and the twists of
blocks, and on the twists of the handles and of the joins it is a multiple of their classes.  The
rotations `α β⁻¹ α` and `γ β γ` exchange curves that meet once, so the multiples are zero.  It
vanishes on the push along `a 0` as the twists carry `a 0` to the image of `b 0` under the push.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.eq_windingCrossed_of_turns`: the theorem.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.eq_windingCrossed_of_turns_one`: genus one.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.eq_windingCrossed_of_turns_of_side`: one
  side curve in place of the values of the joins. -/

open FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

open Matrix

open scoped commutatorElement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {g n : ℕ}

/-- The function of a word that changes by `k'`. -/
def turnForm (y : FreeGroup (Fin g ⊕ Fin g)) : ℤ := formFun y - omega (fieldShift g) (cl y)

/-- The change of the function along an element. -/
theorem omega_windingCrossed_apply (x : wordStabilizer g) (y : FreeGroup (Fin g ⊕ Fin g)) :
    omega (windingCrossed x) (cl ((x : Aut g) y)) = turnForm ((x : Aut g) y) - turnForm y := by
  rw [omega_windingCrossed, MulAut.inv_apply_self]
  rfl

/-- The coboundary of the function. -/
theorem turnForm_mul (x y : FreeGroup (Fin g ⊕ Fin g)) :
    turnForm (x * y) = turnForm x + turnForm y + omega (cl x) (cl y) := by
  simp only [turnForm, formFun_mul, cl_mul, map_add]
  ring

/-- The value on an inverse. -/
@[simp] theorem turnForm_inv (x : FreeGroup (Fin g ⊕ Fin g)) : turnForm x⁻¹ = -turnForm x := by
  have h : formFun x⁻¹ = -formFun x + omega (cl x) (cl x) := quadraticLift_inv _ _ x
  rw [turnForm, turnForm, h, omega_self, cl_inv, map_neg]
  ring

/-- The value on a conjugate. -/
theorem turnForm_conj (u y : FreeGroup (Fin g ⊕ Fin g)) :
    turnForm (u * y * u⁻¹) = turnForm y + 2 * omega (cl u) (cl y) := by
  rw [turnForm_mul, turnForm_mul, turnForm_inv]
  simp only [cl_mul, cl_inv, map_add, map_neg, LinearMap.add_apply, omega_self,
    omega_swap (cl u) (cl y)]
  ring

/-- The value on a first generator. -/
@[simp] theorem turnForm_genA (i : Fin g) : turnForm (genA i) = 1 := by
  simp [turnForm, genA, formFun, fieldShift]

/-- The value on a second generator. -/
@[simp] theorem turnForm_genB (i : Fin g) : turnForm (genB i) = 0 := by
  simp [turnForm, genB, formFun, fieldShift]

variable {f : wordStabilizer g → Vec g} {W : FreeGroup (Fin g ⊕ Fin g) → ℤ} {m : ℤ}

/-- The difference of a crossed homomorphism from a multiple of `k'`. -/
private def defect (m : ℤ) (f : wordStabilizer g → Vec g) (x : wordStabilizer g) : Vec g :=
  f x - m • windingCrossed x

private theorem defect_mul
    (hf : ∀ x x' : wordStabilizer g, f (x * x') = f x + classMatrix (x : Aut g) *ᵥ f x')
    (x x' : wordStabilizer g) :
    defect m f (x * x') = defect m f x + classMatrix (x : Aut g) *ᵥ defect m f x' := by
  simp only [defect, hf, windingCrossed_mul, mulVec_sub, mulVec_smul, smul_add]
  abel

private theorem omega_defect (x : wordStabilizer g) {y : FreeGroup (Fin g ⊕ Fin g)}
    (h : W ((x : Aut g) y) - W y = omega (f x) (cl ((x : Aut g) y))) :
    omega (defect m f x) (cl ((x : Aut g) y)) =
      W ((x : Aut g) y) - W y - m * (turnForm ((x : Aut g) y) - turnForm y) := by
  rw [defect, map_sub, LinearMap.sub_apply, ← h, map_smul, LinearMap.smul_apply, smul_eq_mul,
    omega_windingCrossed_apply]

/-- An element that fixes a generator, or conjugates it by a word whose class pairs to zero with
it, has defect orthogonal to it. -/
private theorem omega_defect_eq_zero (hW : ∀ u y, W (u * y * u⁻¹) = W y) (x : wordStabilizer g)
    {y u : FreeGroup (Fin g ⊕ Fin g)}
    (h : W ((x : Aut g) y) - W y = omega (f x) (cl ((x : Aut g) y)))
    (hx : (x : Aut g) y = u * y * u⁻¹) (hu : omega (cl u) (cl y) = 0) :
    omega (defect m f x) (cl y) = 0 := by
  have h' := omega_defect (m := m) x h
  rw [hx, hW, turnForm_conj, hu] at h'
  simpa using h'

/-- The action on a generator's class is the class of the image. -/
theorem classMatrix_mulVec_single (x : wordStabilizer g) (a : Fin g ⊕ Fin g) (t : ℤ) :
    classMatrix (x : Aut g) *ᵥ Pi.single a t = t • cl ((x : Aut g) (FreeGroup.of a)) := by
  rw [cl_apply, cl_of, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

section Twists

variable (hf : ∀ x x' : wordStabilizer g, f (x * x') = f x + classMatrix (x : Aut g) *ᵥ f x')
  (hW : ∀ u y, W (u * y * u⁻¹) = W y)
  (hA : ∀ i, W (genA i) = 0) (hB : ∀ i, W (genB i) = m) (hB' : ∀ i, W (genB i)⁻¹ = -m)
  (hgen : ∀ (x : wordStabilizer g) a, W ((x : Aut g) (FreeGroup.of a)) - W (FreeGroup.of a) =
    omega (f x) (cl ((x : Aut g) (FreeGroup.of a))))

include hW hgen in
/-- A fixed generator. -/
private theorem defect_coord_of_conj (x : wordStabilizer g) (a : Fin g ⊕ Fin g)
    {u : FreeGroup (Fin g ⊕ Fin g)}
    (hx : (x : Aut g) (FreeGroup.of a) = u * FreeGroup.of a * u⁻¹)
    (hu : omega (cl u) (Pi.single a 1) = 0) : omega (defect m f x) (Pi.single a 1) = 0 := by
  rw [← cl_of a]
  exact omega_defect_eq_zero hW x (hgen x a) hx (by rwa [cl_of])

include hW hgen in
/-- A fixed generator. -/
private theorem defect_coord_of_fixed (x : wordStabilizer g) (a : Fin g ⊕ Fin g)
    (hx : (x : Aut g) (FreeGroup.of a) = FreeGroup.of a) :
    omega (defect m f x) (Pi.single a 1) = 0 :=
  defect_coord_of_conj hW hgen x a (u := 1) (by simp [hx]) (by simp)

/-- The inverse twist `a i ↦ a i (b i)⁻¹`. -/
private theorem beta_inv_gen (i j : Fin g) :
    ((beta i)⁻¹ : wordStabilizer g).1 (genA j) =
        (if j = i then genA j * (genB j)⁻¹ else genA j) ∧
      ((beta i)⁻¹ : wordStabilizer g).1 (genB j) = genB j := by
  obtain ⟨-, -, h₁, h₂⟩ := alpha_beta_gen i j
  constructor <;> apply (beta i : Aut g).injective <;>
    rw [Subgroup.coe_inv, MulAut.apply_inv_self]
  · split_ifs with h
    · rw [map_mul, map_inv, h₁, if_pos h, h₂, mul_inv_cancel_right]
    · rw [h₁, if_neg h]
  · rw [h₂]

include hf hW hA hB hB' hgen in
/-- **The twists of a handle have no defect.** -/
private theorem defect_alpha_beta (i : Fin g) :
    defect m f (alpha i) = 0 ∧ defect m f (beta i)⁻¹ = 0 := by
  have hα : defect m f (alpha i) = Pi.single (Sum.inl i) (defect m f (alpha i) (.inl i)) := by
    funext a
    rcases a with j | j
    · rcases eq_or_ne j i with rfl | h
      · simp
      · have := defect_coord_of_fixed (m := m) hW hgen (alpha i) (.inr j)
          ((alpha_beta_gen i j).2.1.trans (if_neg h))
        simpa [h] using this
    · simpa using defect_coord_of_fixed hW hgen (alpha i) (.inl j) (alpha_beta_gen i j).1
  have hβ : defect m f (beta i)⁻¹ =
      Pi.single (Sum.inr i) (defect m f (beta i)⁻¹ (.inr i)) := by
    funext a
    rcases a with j | j
    · simpa using defect_coord_of_fixed hW hgen (beta i)⁻¹ (.inr j) (beta_inv_gen i j).2
    · rcases eq_or_ne j i with rfl | h
      · simp
      · have := defect_coord_of_fixed (m := m) hW hgen (beta i)⁻¹ (.inl j)
          ((beta_inv_gen i j).1.trans (if_neg h))
        simpa [h] using this
  set t := defect m f (alpha i) (.inl i)
  set s := defect m f (beta i)⁻¹ (.inr i)
  obtain ⟨hαa, hαb, -, -⟩ := alpha_beta_gen i i
  obtain ⟨hβa, hβb⟩ := beta_inv_gen i i
  rw [if_pos rfl] at hαb hβa
  set R : wordStabilizer g := alpha i * ((beta i)⁻¹ * alpha i) with hR
  have ca : cl (genA i) = Pi.single (Sum.inl i) 1 := cl_of _
  have cb : cl (genB i) = Pi.single (Sum.inr i) 1 := cl_of _
  have hD : defect m f R = (t + s) • cl (genA i) + (s - t) • cl (genB i) := by
    rw [hR, defect_mul hf, defect_mul hf, hα, hβ, classMatrix_mulVec_single,
      show ((beta i)⁻¹ : wordStabilizer g).1 (FreeGroup.of (Sum.inl i)) = _ from hβa,
      mulVec_add,
      classMatrix_mulVec_single, show (alpha i : Aut g) (FreeGroup.of (Sum.inr i)) = _ from hαb,
      mulVec_smul, cl_mul, cl_mul, cl_inv, mulVec_add, mulVec_neg, ← cl_apply, ← cl_apply, hαa,
      hαb, cl_mul]
    rw [show Pi.single (M := fun _ => ℤ) (Sum.inl i) t = t • cl (genA i) by
      rw [ca, ← Pi.single_smul, smul_eq_mul, mul_one]]
    module
  have hRa : (R : Aut g) (genA i) = (genB i)⁻¹ := by
    show (alpha i : Aut g) (((beta i)⁻¹ : wordStabilizer g).1 ((alpha i : Aut g) (genA i))) = _
    rw [hαa, hβa, map_mul, map_inv, hαa, hαb]
    group
  have hRb : (R : Aut g) (genB i) = genB i * genA i * (genB i)⁻¹ := by
    show (alpha i : Aut g) (((beta i)⁻¹ : wordStabilizer g).1 ((alpha i : Aut g) (genB i))) = _
    rw [hαb, map_mul, hβa, hβb, map_mul, map_mul, map_inv, hαa, hαb]
    group
  have e₁ := omega_defect (m := m) R (hgen R (.inl i))
  have e₂ := omega_defect (m := m) R (hgen R (.inr i))
  rw [show FreeGroup.of (Sum.inl i) = genA i from rfl, hRa, hA, hB', hD] at e₁
  rw [show FreeGroup.of (Sum.inr i) = genB i from rfl, hRb, hW, hA, hB, hD, turnForm_conj] at e₂
  simp [ca, cb] at e₁ e₂
  have ht : t = 0 := by omega
  have hs : s = 0 := by omega
  rw [hα, hβ, ht, hs, Pi.single_zero, Pi.single_zero]
  exact ⟨rfl, rfl⟩

/-- The word of a block has class zero. -/
private theorem cl_blockWord (p h : ℕ) : cl (blockWord g p h) = 0 := by
  induction h with
  | zero => simp [blockWord]
  | succ h ih =>
    rw [blockWord_add, cl_mul, ih, zero_add, blockWord_one, handleWord]
    split <;> simp

include hW hgen in
/-- **The twists of blocks have no defect.** -/
private theorem defect_blockTwist (p h : ℕ) (hp : p + h ≤ g) :
    defect m f (blockTwist p h hp) = 0 := by
  refine eq_of_omega_eq fun a => ?_
  rw [map_zero, LinearMap.zero_apply]
  by_cases ha : p ≤ handle a ∧ handle a < p + h
  · refine defect_coord_of_conj hW hgen _ a (u := blockWord g p h)
      (by simp [blockTwist, blockTwistAut_of, blockImages, ha]) ?_
    rw [cl_blockWord, map_zero, LinearMap.zero_apply]
  · exact defect_coord_of_fixed hW hgen _ a
      (by simp [blockTwist, blockTwistAut_of, blockImages, ha])

end Twists

section Joins

variable {f : wordStabilizer (n + 1) → Vec (n + 1)}
  {W : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) → ℤ} {m : ℤ} (k : Fin n)
  (hf : ∀ x x' : wordStabilizer (n + 1),
    f (x * x') = f x + classMatrix (x : Aut (n + 1)) *ᵥ f x')
  (hW : ∀ u y, W (u * y * u⁻¹) = W y)
  (hA : ∀ i, W (genA i) = 0) (hB : ∀ i, W (genB i) = m) (hB' : ∀ i, W (genB i)⁻¹ = -m)
  (hgen : ∀ (x : wordStabilizer (n + 1)) a,
    W ((x : Aut (n + 1)) (FreeGroup.of a)) - W (FreeGroup.of a) =
      omega (f x) (cl ((x : Aut (n + 1)) (FreeGroup.of a))))
  (hQ : W (joinWord k) = m)
  (hjoin : ∀ x : wordStabilizer (n + 1), W ((x : Aut (n + 1)) (joinWord k)) - W (joinWord k) =
    omega (f x) (cl ((x : Aut (n + 1)) (joinWord k))))

/-- The value on a join. -/
private theorem turnForm_joinWord : turnForm (joinWord k) = 2 := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
  simp [joinWord, turnForm_mul, genA, genB, omega_apply, Pi.single_apply]

/-- The class of a join. -/
private theorem cl_joinWord :
    cl (joinWord k) = cl (genA k.succ) - cl (genA k.castSucc) := by
  simp only [joinWord, cl_mul, cl_inv]
  abel

/-- The rotation carries a join to the inverse of a second generator. -/
theorem gamma_beta_gamma_joinWord :
    ((gamma k * (beta k.castSucc * gamma k) : wordStabilizer (n + 1)) : Aut (n + 1))
      (joinWord k) = (genB k.castSucc)⁻¹ := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
  obtain ⟨-, -, bpp, bppB⟩ := alpha_beta_gen k.castSucc k.castSucc
  obtain ⟨-, -, bpq, -⟩ := alpha_beta_gen k.castSucc k.succ
  rw [if_pos rfl] at bpp
  rw [if_neg hne.symm] at bpq
  set G : Aut (n + 1) := (gamma k : Aut (n + 1))
  have hqA : G (genA k.succ) = joinWord k * genA k.succ * (joinWord k)⁻¹ := by
    simp [G, genA, gamma_gen, joinImages]
  have hpA : G (genA k.castSucc) = genA k.castSucc := by
    simp [G, genA, gamma_gen, joinImages, hne]
  have hpB : G (genB k.castSucc) = joinWord k * genB k.castSucc := by
    simp [G, genB, gamma_gen, joinImages]
  have hGQ : G (joinWord k) = joinWord k := by
    conv_lhs => rw [joinWord, map_mul, map_mul, map_mul, map_inv, map_inv, hpA, hpB, hqA]
    simp [joinWord, mul_assoc]
  have e : (beta k.castSucc : Aut (n + 1)) (joinWord k) =
      (genA k.castSucc)⁻¹ * (genB k.castSucc)⁻¹ * genA k.succ := by
    simp [joinWord, bpp, bppB, bpq, mul_assoc]
  show G ((beta k.castSucc : Aut (n + 1)) (G (joinWord k))) = _
  rw [hGQ, e, map_mul, map_mul, map_inv, map_inv, hpA, hpB, hqA]
  simp [joinWord, mul_assoc]

include hf hW hA hB hB' hgen hQ hjoin in
/-- **The twists of the joins have no defect.** -/
private theorem defect_gamma : defect m f (gamma k) = 0 := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
  set G : Aut (n + 1) := (gamma k : Aut (n + 1))
  have hqA : G (genA k.succ) = joinWord k * genA k.succ * (joinWord k)⁻¹ := by
    simp [G, genA, gamma_gen, joinImages]
  have hpA : G (genA k.castSucc) = genA k.castSucc := by
    simp [G, genA, gamma_gen, joinImages, hne]
  have hpB : G (genB k.castSucc) = joinWord k * genB k.castSucc := by
    simp [G, genB, gamma_gen, joinImages]
  have hqB : G (genB k.succ) = genB k.succ * (joinWord k)⁻¹ := by
    simp [G, genB, gamma_gen, joinImages, hne.symm]
  have hGQ : G (joinWord k) = joinWord k := by
    conv_lhs => rw [joinWord, map_mul, map_mul, map_mul, map_inv, map_inv, hpA, hpB, hqA]
    simp [joinWord, mul_assoc]
  have hγ : defect m f (gamma k) = Pi.single (Sum.inl k.castSucc)
      (defect m f (gamma k) (.inl k.castSucc)) +
      Pi.single (Sum.inl k.succ) (defect m f (gamma k) (.inl k.succ)) := by
    funext a
    rcases a with j | j
    · by_cases h : j = k.castSucc
      · simp [h, hne]
      · by_cases h' : j = k.succ
        · simp [h', hne.symm]
        · have := defect_coord_of_fixed (m := m) hW hgen (gamma k) (.inr j)
            (by simp [gamma_gen, joinImages, h, h', genB])
          simpa [h, h'] using this
    · by_cases h : j = k.succ
      · subst h
        have := defect_coord_of_conj (m := m) hW hgen (gamma k) (.inl k.succ) hqA
          (by simp [cl_joinWord, genA])
        simpa using this
      · have := defect_coord_of_fixed (m := m) hW hgen (gamma k) (.inl j)
          (by simp [gamma_gen, joinImages, h, genA])
        simpa using this
  set t := defect m f (gamma k) (.inl k.castSucc)
  set s := defect m f (gamma k) (.inl k.succ)
  have hβ : ∀ i, defect m f (beta i) = 0 := fun i => by
    have h := defect_mul (m := m) hf (beta i) (beta i)⁻¹
    rw [mul_inv_cancel, (defect_alpha_beta hf hW hA hB hB' hgen i).2, mulVec_zero, add_zero] at h
    rw [← h]
    simpa [defect] using (hf 1 1)
  have hRD : ∀ i, defect m f (gamma k * (beta i * gamma k)) = defect m f (gamma k) +
      classMatrix G *ᵥ (classMatrix (beta i : Aut (n + 1)) *ᵥ defect m f (gamma k)) :=
    fun i => by
    rw [defect_mul hf, defect_mul hf, hβ, zero_add]
  obtain ⟨-, -, bpp, -⟩ := alpha_beta_gen k.castSucc k.castSucc
  obtain ⟨-, -, bpq, -⟩ := alpha_beta_gen k.castSucc k.succ
  obtain ⟨-, -, bqq, -⟩ := alpha_beta_gen k.succ k.succ
  obtain ⟨-, -, bqp, bqpB⟩ := alpha_beta_gen k.succ k.castSucc
  rw [if_pos rfl] at bpp bqq
  rw [if_neg hne.symm] at bpq
  rw [if_neg hne] at bqp
  set R : wordStabilizer (n + 1) := gamma k * (beta k.castSucc * gamma k) with hR
  set R' : wordStabilizer (n + 1) := gamma k * (beta k.succ * gamma k) with hR'
  have hRQ : (R : Aut (n + 1)) (joinWord k) = (genB k.castSucc)⁻¹ :=
    gamma_beta_gamma_joinWord k
  have hR'Q : (R' : Aut (n + 1)) (joinWord k) =
      joinWord k * genB k.succ * (joinWord k)⁻¹ := by
    have e : (beta k.succ : Aut (n + 1)) (joinWord k) = joinWord k * genB k.succ := by
      simp [joinWord, bqq, bqp, bqpB, mul_assoc]
    show G ((beta k.succ : Aut (n + 1)) (G (joinWord k))) = _
    rw [hGQ, e, map_mul, hGQ, hqB, mul_assoc]
  have e₁ := omega_defect (m := m) R (hjoin R)
  have e₂ := omega_defect (m := m) R' (hjoin R')
  rw [hRQ, hB', hQ, hRD, hγ, turnForm_joinWord, turnForm_inv, turnForm_genB] at e₁
  rw [hR'Q, hW, hB, hQ, hRD, hγ, turnForm_joinWord, turnForm_conj, turnForm_genB] at e₂
  simp only [mulVec_add, classMatrix_mulVec_single, mulVec_smul, ← cl_apply,
    show FreeGroup.of (Sum.inl k.castSucc) = genA k.castSucc from rfl,
    show FreeGroup.of (Sum.inl k.succ) = genA k.succ from rfl, bpp, bqq, bpq, bqp, G,
    show (gamma k : Aut (n + 1)) = G from rfl, hpA, hqA, hpB, hqB, cl_mul, cl_inv,
    cl_joinWord] at e₁ e₂
  simp [genA, genB, omega_apply, Pi.single_apply, hne, hne.symm] at e₁ e₂
  have ht : t = 0 := by omega
  have hs : s = 0 := by omega
  rw [hγ, ht, hs, Pi.single_zero, Pi.single_zero, add_zero]

include hW hA hB hgen in
/-- **The exchanges have no defect.** -/
private theorem defect_exchange : defect m f (exchange k) = 0 := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
  have hc : cl (⁅genA k.castSucc, genB k.castSucc⁆) = 0 := cl_commutator _ _
  have key : ∀ a b : Fin (n + 1) ⊕ Fin (n + 1), ∀ u, cl u = 0 →
      W (FreeGroup.of b) = W (FreeGroup.of a) →
      turnForm (FreeGroup.of b) = turnForm (FreeGroup.of a) →
      (exchange k : Aut (n + 1)) (FreeGroup.of a) = u * FreeGroup.of b * u⁻¹ →
      omega (defect m f (exchange k)) (Pi.single b 1) = 0 := fun a b u hu h₁ h₂ hx => by
    have h := omega_defect (m := m) (exchange k) (hgen (exchange k) a)
    rw [hx, hW, turnForm_conj, hu, h₁, h₂] at h
    simpa [hu] using h
  refine eq_of_omega_eq fun b => ?_
  rw [map_zero, LinearMap.zero_apply]
  rcases b with j | j <;>
    rcases (by tauto : j = k.castSucc ∨ j = k.succ ∨ (j ≠ k.castSucc ∧ j ≠ k.succ)) with
      rfl | rfl | ⟨h, h'⟩
  · exact key (.inl k.succ) _ 1 cl_one ((hA _).trans (hA _).symm)
      ((turnForm_genA _).trans (turnForm_genA _).symm)
      (by simp [exchange_gen, exchangeImages, hne.symm, genA])
  · exact key (.inl k.castSucc) _ _ hc ((hA _).trans (hA _).symm)
      ((turnForm_genA _).trans (turnForm_genA _).symm)
      (by simp [exchange_gen, exchangeImages, genA])
  · exact key (.inl j) _ 1 cl_one rfl rfl (by simp [exchange_gen, exchangeImages, h, h', genA])
  · exact key (.inr k.succ) _ 1 cl_one ((hB _).trans (hB _).symm)
      ((turnForm_genB _).trans (turnForm_genB _).symm)
      (by simp [exchange_gen, exchangeImages, hne.symm, genB])
  · exact key (.inr k.castSucc) _ _ hc ((hB _).trans (hB _).symm)
      ((turnForm_genB _).trans (turnForm_genB _).symm)
      (by simp [exchange_gen, exchangeImages, genB])
  · exact key (.inr j) _ 1 cl_one rfl rfl (by simp [exchange_gen, exchangeImages, h, h', genB])

end Joins

section Push

variable {f : wordStabilizer (n + 1) → Vec (n + 1)}
  {W : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) → ℤ} {m : ℤ}

/-- **The push has no defect**: an element without defect carries `a 0` to a conjugate of the
image of `b 0` under it. -/
private theorem defect_handlePush
    (hW : ∀ u y, W (u * y * u⁻¹) = W y) (hA : ∀ i, W (genA i) = 0) (hB : ∀ i, W (genB i) = m)
    (hgen : ∀ (x : wordStabilizer (n + 1)) a,
      W ((x : Aut (n + 1)) (FreeGroup.of a)) - W (FreeGroup.of a) =
        omega (f x) (cl ((x : Aut (n + 1)) (FreeGroup.of a))))
    {z : wordStabilizer (n + 1)} (hz : defect m f z = 0)
    (hza : (z : Aut (n + 1)) (genA 0) = genB 0 * (sideCurveWord n * genB 0) * (genB 0)⁻¹) :
    defect m f (handlePush n) = 0 := by
  set P := handlePush n
  have ca : cl (genA (0 : Fin (n + 1))) = Pi.single (Sum.inl 0) 1 := cl_of _
  have cb : cl (genB (0 : Fin (n + 1))) = Pi.single (Sum.inr 0) 1 := cl_of _
  have hR : cl (FreeGroup.map (behind n) (Surface.surfaceRelator n)) = 0 := by
    rw [← blockWord_self, blockWord, map_list_prod]
    generalize List.range' 0 n = l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, cl_mul, ih, add_zero, handleWord]
      split <;> simp [map_commutatorElement, cl_commutator]
  have hS : cl (sideCurveWord n) = -cl (genA 0) := by
    simp only [sideCurveWord, cl_mul, cl_inv, hR]
    abel
  have hv : ∀ x, (P : Aut (n + 1)) (FreeGroup.of x) = pushImages n true x := fun x => by
    simp [P, handlePush]
  -- only the coordinate along `a 0` is left
  have hD : defect m f P = Pi.single (Sum.inl 0) (defect m f P (.inl 0)) := by
    funext a
    rcases a with j | j
    · rcases eq_or_ne j 0 with rfl | h
      · simp
      · have := defect_coord_of_conj (m := m) hW hgen P (.inr j) (u := sideCurveWord n)
          (by simp [hv, pushImages, sideCurveWord, h, genB])
          (by simp [hS, ca, h, omega_apply, Pi.single_apply])
        simpa [h] using this
    · rcases eq_or_ne j 0 with rfl | h
      · simpa using defect_coord_of_fixed (m := m) hW hgen P (.inl 0)
          (by simp [hv, pushImages, genA])
      · have := defect_coord_of_conj (m := m) hW hgen P (.inl j) (u := sideCurveWord n)
          (by simp [hv, pushImages, sideCurveWord, h, genA])
          (by simp [hS, ca, omega_apply, Pi.single_apply])
        simpa [h] using this
  have e := omega_defect (m := m) P (hgen P (.inr 0))
  rw [show FreeGroup.of (Sum.inr (0 : Fin (n + 1))) = genB 0 from rfl,
    show (P : Aut (n + 1)) (genB 0) = sideCurveWord n * genB 0 by
      simp [genB, hv, pushImages, sideCurveWord], hB, turnForm_genB, cl_mul, hS, hD] at e
  have e' := omega_defect (m := m) z (hgen z (.inl 0))
  rw [show FreeGroup.of (Sum.inl (0 : Fin (n + 1))) = genA 0 from rfl, hza, hz, hW, hA,
    turnForm_conj, turnForm_genA, cl_mul (sideCurveWord n), hS] at e'
  simp [ca, cb] at e e'
  rw [hD, show defect m f P (.inl 0) = 0 by linarith, Pi.single_zero]

end Push

section Kernel

variable {f : wordStabilizer g → Vec g} {m : ℤ}
  (hf : ∀ x x' : wordStabilizer g, f (x * x') = f x + classMatrix (x : Aut g) *ᵥ f x')

/-- The elements without defect. -/
private def defectKernel : Subgroup (wordStabilizer g) where
  carrier := {x | defect m f x = 0}
  one_mem' := show defect m f 1 = 0 by simpa [defect] using (hf 1 1)
  mul_mem' := fun {a b} (ha : defect m f a = 0) (hb : defect m f b = 0) => by
    show defect m f (a * b) = 0
    rw [defect_mul hf, ha, hb, mulVec_zero, add_zero]
  inv_mem' := fun {a} (ha : defect m f a = 0) => by
    show defect m f a⁻¹ = 0
    have h := defect_mul (m := m) hf a⁻¹ a
    rw [inv_mul_cancel, show defect m f 1 = 0 by simpa [defect] using (hf 1 1), ha, mulVec_zero,
      add_zero] at h
    exact h.symm

private theorem eq_of_defectKernel_eq_top (h : defectKernel (m := m) hf = ⊤)
    (x : wordStabilizer g) : f x = m • windingCrossed x :=
  sub_eq_zero.1 ((h ▸ Subgroup.mem_top x : x ∈ defectKernel hf) : defect m f x = 0)

end Kernel

/-- **The theorem.**  A crossed homomorphism by which a winding function changes along the
generators and the joins is a multiple of `k'`, in genus two or more. -/
theorem eq_windingCrossed_of_turns {f : wordStabilizer (n + 2) → Vec (n + 2)}
    {W : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) → ℤ} {m : ℤ}
    (hf : ∀ x x' : wordStabilizer (n + 2),
      f (x * x') = f x + classMatrix (x : Aut (n + 2)) *ᵥ f x')
    (hW : ∀ u y, W (u * y * u⁻¹) = W y)
    (hA : ∀ i, W (genA i) = 0) (hB : ∀ i, W (genB i) = m) (hB' : ∀ i, W (genB i)⁻¹ = -m)
    (hQ : ∀ k : Fin (n + 1), W (joinWord k) = m)
    (hgen : ∀ (x : wordStabilizer (n + 2)) a,
      W ((x : Aut (n + 2)) (FreeGroup.of a)) - W (FreeGroup.of a) =
        omega (f x) (cl ((x : Aut (n + 2)) (FreeGroup.of a))))
    (hjoin : ∀ (x : wordStabilizer (n + 2)) (k : Fin (n + 1)),
      W ((x : Aut (n + 2)) (joinWord k)) - W (joinWord k) =
        omega (f x) (cl ((x : Aut (n + 2)) (joinWord k))))
    (x : wordStabilizer (n + 2)) : f x = m • windingCrossed x := by
  have hab : ∀ i, alpha i ∈ defectKernel (m := m) hf ∧ beta i ∈ defectKernel (m := m) hf :=
    fun i =>
      have h := defect_alpha_beta (m := m) hf hW hA hB hB' hgen i
      ⟨h.1, inv_mem_iff.1 (show (beta i)⁻¹ ∈ defectKernel hf from h.2)⟩
  have hG : ∀ k, gamma k ∈ defectKernel (m := m) hf := fun k =>
    defect_gamma k hf hW hA hB hB' hgen (hQ k) fun x => hjoin x k
  obtain ⟨y, hy, hya⟩ := exists_apply_genA_eq_sideCurveWord (n + 1) _ hab hG
  have hz : ((beta 0)⁻¹ * y : wordStabilizer (n + 2)).1 (genA 0) =
      genB 0 * (sideCurveWord (n + 1) * genB 0) * (genB 0)⁻¹ := by
    show ((beta 0)⁻¹ : wordStabilizer (n + 2)).1 ((y : Aut (n + 2)) (genA 0)) = _
    obtain ⟨h₁, h₂⟩ := beta_inv_gen (0 : Fin (n + 2)) 0
    rw [if_pos rfl] at h₁
    rw [hya, sideCurveWord, map_mul, map_mul, map_mul, map_inv, map_inv, h₁, h₂, InvMemClass.coe_inv,
      MulAut.inv_apply, beta_inv_map_behind]
    group
  exact eq_of_defectKernel_eq_top hf (eq_top_of_twists_and_push (defectKernel hf) hab hG
    (fun p h hp => defect_blockTwist hW hgen p h hp)
    (defect_handlePush hW hA hB hgen (mul_mem (inv_mem (hab 0).2) hy) hz)) x

/-- **Genus one**: there are no joins, and the two twists of the handle generate. -/
theorem eq_windingCrossed_of_turns_one {f : wordStabilizer 1 → Vec 1}
    {W : FreeGroup (Fin 1 ⊕ Fin 1) → ℤ} {m : ℤ}
    (hf : ∀ x x' : wordStabilizer 1, f (x * x') = f x + classMatrix (x : Aut 1) *ᵥ f x')
    (hW : ∀ u y, W (u * y * u⁻¹) = W y)
    (hA : ∀ i, W (genA i) = 0) (hB : ∀ i, W (genB i) = m) (hB' : ∀ i, W (genB i)⁻¹ = -m)
    (hgen : ∀ (x : wordStabilizer 1) a,
      W ((x : Aut 1) (FreeGroup.of a)) - W (FreeGroup.of a) =
        omega (f x) (cl ((x : Aut 1) (FreeGroup.of a))))
    (x : wordStabilizer 1) : f x = m • windingCrossed x := by
  have hab := defect_alpha_beta (m := m) hf hW hA hB hB' hgen 0
  exact eq_of_defectKernel_eq_top hf (eq_top_of_twists_one (defectKernel hf) hab.1
    (inv_mem_iff.1 (show (beta 0)⁻¹ ∈ defectKernel hf from hab.2))) x

/-- Two exchanges carry a join to a conjugate of the next. -/
theorem exchange_mul_exchange_joinWord (k : Fin n) :
    ((exchange k.castSucc * exchange k.succ : wordStabilizer (n + 2)) : Aut (n + 2))
        (joinWord k.castSucc) =
      ⁅genA k.castSucc.castSucc, genB k.castSucc.castSucc⁆ * joinWord k.succ *
        ⁅genA k.castSucc.castSucc, genB k.castSucc.castSucc⁆⁻¹ := by
  have h₁ : k.castSucc.castSucc ≠ k.succ.succ := fun h => by simp [Fin.ext_iff] at h; omega
  have h₂ : k.castSucc.castSucc ≠ k.succ.castSucc := fun h => by simp [Fin.ext_iff] at h
  have h₃ : k.succ.castSucc ≠ k.succ.succ := (Fin.castSucc_lt_succ (i := k.succ)).ne
  have e : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
  set c := ⁅genA k.castSucc.castSucc, genB k.castSucc.castSucc⁆
  set E : Aut (n + 2) := (exchange k.castSucc : Aut (n + 2))
  have hpA : E (genA k.castSucc.castSucc) = c * genA k.succ.castSucc * c⁻¹ := by
    rw [← e]; simp [E, c, genA, genB, exchange_gen, exchangeImages]
  have hpB : E (genB k.castSucc.castSucc) = c * genB k.succ.castSucc * c⁻¹ := by
    rw [← e]; simp [E, c, genA, genB, exchange_gen, exchangeImages]
  have hqA : E (genA k.succ.castSucc) = genA k.castSucc.castSucc := by
    rw [← e]
    simp [E, genA, exchange_gen, exchangeImages, (Fin.castSucc_lt_succ (i := k.castSucc)).ne']
  have hqB : E (genB k.succ.castSucc) = genB k.castSucc.castSucc := by
    rw [← e]
    simp [E, genB, exchange_gen, exchangeImages, (Fin.castSucc_lt_succ (i := k.castSucc)).ne']
  have hrA : E (genA k.succ.succ) = genA k.succ.succ := by
    simp [E, genA, exchange_gen, exchangeImages, h₁.symm,
      show k.succ.succ ≠ k.castSucc.succ from e ▸ h₃.symm]
  have hX : ∀ i, i = k.castSucc.castSucc →
      (exchange k.succ : Aut (n + 2)) (genA i) = genA i ∧
        (exchange k.succ : Aut (n + 2)) (genB i) = genB i := fun i hi => by
    subst hi
    simp [genA, genB, exchange_gen, exchangeImages, h₁,
      (Fin.castSucc_lt_succ (i := k.castSucc)).ne]
  have hY : (exchange k.succ : Aut (n + 2)) (genA k.succ.castSucc) =
      ⁅genA k.succ.castSucc, genB k.succ.castSucc⁆ * genA k.succ.succ *
        ⁅genA k.succ.castSucc, genB k.succ.castSucc⁆⁻¹ := by
    simp [genA, genB, exchange_gen, exchangeImages]
  rw [Subgroup.coe_mul, MulAut.mul_apply, joinWord, e]
  simp only [map_mul (exchange k.succ : Aut (n + 2)), map_inv (exchange k.succ : Aut (n + 2)),
    (hX _ rfl).1, (hX _ rfl).2, hY]
  simp only [map_mul, map_inv, hpA, hpB, hqA, hqB, hrA, joinWord,
    commutatorElement_def, c, E]
  group

/-- The class of the sum of the first generators. -/
def meridianSum (g : ℕ) : Vec g := Sum.elim (fun _ => 1) fun _ => 0

/-- **The joins.**  Without their values: the joins have one value `q`, and `f` is `q` times `k'`
up to a coboundary.  An image of a first generator in the span of the first generators with the
value `2` of `θ` has value `q`, so that `f` is `m` times `k'` if its value is `m`. -/
theorem eq_windingCrossed_of_turns_of_side {f : wordStabilizer (n + 2) → Vec (n + 2)}
    {W : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) → ℤ} {m : ℤ}
    (hf : ∀ x x' : wordStabilizer (n + 2),
      f (x * x') = f x + classMatrix (x : Aut (n + 2)) *ᵥ f x')
    (hW : ∀ u y, W (u * y * u⁻¹) = W y)
    (hA : ∀ i, W (genA i) = 0) (hB : ∀ i, W (genB i) = m) (hB' : ∀ i, W (genB i)⁻¹ = -m)
    (hgen : ∀ (x : wordStabilizer (n + 2)) a,
      W ((x : Aut (n + 2)) (FreeGroup.of a)) - W (FreeGroup.of a) =
        omega (f x) (cl ((x : Aut (n + 2)) (FreeGroup.of a))))
    (hjoin : ∀ (x : wordStabilizer (n + 2)) (k : Fin (n + 1)),
      W ((x : Aut (n + 2)) (joinWord k)) - W (joinWord k) =
        omega (f x) (cl ((x : Aut (n + 2)) (joinWord k))))
    {x₁ : wordStabilizer (n + 2)} {i₁ : Fin (n + 2)}
    (hL : ∀ i, cl ((x₁ : Aut (n + 2)) (genA i₁)) (.inr i) = 0)
    (hθ : turnForm ((x₁ : Aut (n + 2)) (genA i₁)) = 2)
    (hside : W ((x₁ : Aut (n + 2)) (genA i₁)) = m)
    (x : wordStabilizer (n + 2)) : f x = m • windingCrossed x := by
  -- the joins have one value
  have hE : ∀ k : Fin (n + 1), f (exchange k) = m • windingCrossed (exchange k) := fun k =>
    sub_eq_zero.1 (defect_exchange (m := m) k hW hA hB hgen)
  have hstep : ∀ k : Fin n, W (joinWord k.succ) = W (joinWord k.castSucc) := fun k => by
    have h := hjoin (exchange k.castSucc * exchange k.succ) k.castSucc
    have e : f (exchange k.castSucc * exchange k.succ) =
        m • windingCrossed (exchange k.castSucc * exchange k.succ) := by
      rw [hf, hE, hE, windingCrossed_mul, smul_add, mulVec_smul]
    rw [e, map_smul, LinearMap.smul_apply, smul_eq_mul, omega_windingCrossed_apply,
      exchange_mul_exchange_joinWord, hW, turnForm_conj, turnForm_joinWord, turnForm_joinWord,
      cl_commutator, map_zero, LinearMap.zero_apply] at h
    linarith
  have hconst : ∀ k : Fin (n + 1), W (joinWord k) = W (joinWord 0) := fun k => by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => rw [hstep, ih]
  set q := W (joinWord (0 : Fin (n + 1)))
  set u := meridianSum (n + 2) with hu
  have hu' : ∀ y, omega u (cl y) = ∑ i, cl y (.inr i) := fun y => by
    simp [hu, meridianSum, omega_apply]
  -- the winding function less a linear one
  set W' : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) → ℤ := fun y => W y - (m - q) * omega u (cl y)
    with hW'
  set f' : wordStabilizer (n + 2) → Vec (n + 2) :=
    fun x => f x + (m - q) • (classMatrix (x : Aut (n + 2)) *ᵥ u - u) with hf'
  have hchange : ∀ x y, W ((x : wordStabilizer (n + 2)).1 y) - W y =
      omega (f x) (cl ((x : Aut (n + 2)) y)) →
      W' ((x : Aut (n + 2)) y) - W' y = omega (f' x) (cl ((x : Aut (n + 2)) y)) := fun x y h => by
    have e := omega_mulVec x u (cl y)
    rw [← cl_apply] at e
    simp only [hW', hf', map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul, e]
    linear_combination h
  have key : ∀ x, f' x = q • windingCrossed x := by
    refine eq_windingCrossed_of_turns (W := W') (fun x x' => ?_) (fun v y => ?_) (fun i => ?_)
      (fun i => ?_) (fun i => ?_) (fun k => ?_) (fun x a => hchange x _ (hgen x a))
      fun x k => hchange x _ (hjoin x k)
    · simp only [hf', hf, Subgroup.coe_mul, classMatrix_mul, ← mulVec_mulVec, mulVec_add,
        mulVec_sub, mulVec_smul, smul_sub]
      abel
    · simp only [hW', hW, cl_mul, cl_inv, map_add, map_neg]
      ring
    · simp [hW', hA, hu', genA]
    · simp [hW', hB, hu', genB, Pi.single_apply]
    · simp [hW', hB', hu', genB, Pi.single_apply]; ring
    · simp [hW', hconst k, hu', cl_joinWord, genA]
  -- the side
  have hq : q = m := by
    have h := hgen x₁ (.inl i₁)
    rw [show FreeGroup.of (Sum.inl i₁) = genA i₁ from rfl, hside, hA, sub_zero] at h
    have h' := congrArg (fun v => omega v (cl ((x₁ : Aut (n + 2)) (genA i₁)))) (key x₁)
    have e := omega_mulVec x₁ u (cl (genA i₁))
    rw [← cl_apply] at e
    simp only [hf', map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul, e, omega_windingCrossed_apply, hθ, turnForm_genA] at h'
    rw [← h, hu' (genA i₁), hu', Finset.sum_eq_zero fun i _ => hL i] at h'
    simp [genA] at h'
    exact h'.symm
  have := key x
  simpa [hf', hq] using this

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
