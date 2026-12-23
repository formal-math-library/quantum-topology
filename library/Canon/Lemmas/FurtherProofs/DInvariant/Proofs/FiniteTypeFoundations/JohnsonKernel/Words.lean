import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Homology
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FindSyntax

/-!
# Twists and exchanges in the stabiliser of the surface word

Named elements of the stabiliser of the surface word that the kernel of the Johnson homomorphism
is computed with: the twists `b i ↦ b i a i` and `a i ↦ a i b i` of a handle, the twist along
`e = b i (a i)⁻¹ (b i)⁻¹ a (i + 1)` of two neighbouring handles, the exchange of two neighbours,
and the extension by the identity on a new first handle.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel.tail`: the extension to one more
  handle in front.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel.alpha`,
  `FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel.beta`,
  `FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel.gamma`,
  `FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel.exchange`: the elements. -/

open scoped commutatorElement

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB mem_wordStabilizer
  mem_wordStabilizer_of_adjacent autOfImages)

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut)

variable {g n : ℕ}

/-- Elements of the stabiliser are equal when they agree on the generators. -/
theorem ext_gen {φ ψ : wordStabilizer g}
    (hA : ∀ i, (φ : Aut g) (genA i) = (ψ : Aut g) (genA i))
    (hB : ∀ i, (φ : Aut g) (genB i) = (ψ : Aut g) (genB i)) : φ = ψ :=
  Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (φ : Aut g).toMonoidHom (ψ : Aut g).toMonoidHom
      fun a => by rcases a with i | i; exacts [hA i, hB i]) x)

section Tail

/-- The generators behind a new first handle. -/
def behind (n : ℕ) : Fin n ⊕ Fin n → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map Fin.succ Fin.succ

/-- The images of the generators under the extension to a new first handle. -/
def tailImages (α : Aut n) : Fin (n + 1) ⊕ Fin (n + 1) →
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  Sum.elim (Fin.cases (genA 0) fun i => FreeGroup.map (behind n) (α (genA i)))
    (Fin.cases (genB 0) fun i => FreeGroup.map (behind n) (α (genB i)))

/-- The extended endomorphism on the words behind the new handle. -/
theorem lift_tailImages_map (α : Aut n) (x : FreeGroup (Fin n ⊕ Fin n)) :
    FreeGroup.lift (tailImages α) (FreeGroup.map (behind n) x) =
      FreeGroup.map (behind n) (α x) := by
  refine DFunLike.congr_fun (f := (FreeGroup.lift (tailImages α)).comp
    (FreeGroup.map (behind n))) (g := (FreeGroup.map (behind n)).comp α.toMonoidHom)
    (FreeGroup.ext_hom _ _ fun a => ?_) x
  rcases a with i | i <;> simp [behind, tailImages]

/-- Two extended endomorphisms compose to the extended product. -/
theorem lift_tailImages_lift (α β : Aut n) (a : Fin (n + 1) ⊕ Fin (n + 1)) :
    FreeGroup.lift (tailImages α) (tailImages β a) = tailImages (α * β) a := by
  rcases a with j | j <;> induction j using Fin.cases
  all_goals simp only [tailImages, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ,
    MulAut.mul_apply]
  all_goals first
    | exact lift_tailImages_map α _
    | simp

/-- The extension of the unit. -/
theorem tailImages_one (a : Fin (n + 1) ⊕ Fin (n + 1)) :
    tailImages (1 : Aut n) a = FreeGroup.of a := by
  rcases a with j | j <;> induction j using Fin.cases <;> simp [tailImages, behind]

variable (n) in
/-- The extension by the identity on a new first handle. -/
def tailAut : Aut n →* Aut (n + 1) where
  toFun α := autOfImages (tailImages α) (tailImages α⁻¹)
    (fun a => by rw [lift_tailImages_lift, inv_mul_cancel, tailImages_one])
    (fun a => by rw [lift_tailImages_lift, mul_inv_cancel, tailImages_one])
  map_one' := MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (FreeGroup.lift (tailImages (1 : Aut n))) (MonoidHom.id _)
      fun a => by simp [tailImages_one]) x
  map_mul' α β := MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (FreeGroup.lift (tailImages (α * β)))
      ((FreeGroup.lift (tailImages α)).comp (FreeGroup.lift (tailImages β)))
      fun a => by simp [lift_tailImages_lift]) x

/-- The value on a generator. -/
theorem tailAut_of (α : Aut n) (a : Fin (n + 1) ⊕ Fin (n + 1)) :
    tailAut n α (FreeGroup.of a) = tailImages α a := by
  simp [tailAut]

/-- The value on a word behind the new handle. -/
theorem tailAut_map (α : Aut n) (x : FreeGroup (Fin n ⊕ Fin n)) :
    tailAut n α (FreeGroup.map (behind n) x) = FreeGroup.map (behind n) (α x) :=
  lift_tailImages_map α x

/-- The surface word with a new first handle. -/
theorem surfaceRelator_succ : Surface.surfaceRelator (n + 1) =
    ⁅genA (0 : Fin (n + 1)), genB 0⁆ *
      FreeGroup.map (behind n) (Surface.surfaceRelator n) := by
  simp [Surface.surfaceRelator, ← commutatorElement_def, List.ofFn_succ, map_list_prod,
    List.map_ofFn, Function.comp_def, map_commutatorElement, behind, genA, genB]

/-- An extended automorphism fixes the surface word. -/
theorem tailAut_mem (α : wordStabilizer n) : tailAut n (α : Aut n) ∈ wordStabilizer (n + 1) := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, surfaceRelator_succ, map_mul, tailAut_map,
    show (α : Aut n) (Surface.surfaceRelator n) = Surface.surfaceRelator n from α.2,
    map_commutatorElement]
  simp [genA, genB, tailAut_of, tailImages]

variable (n) in
/-- **The extension to one more handle in front.** -/
def tail : wordStabilizer n →* wordStabilizer (n + 1) :=
  ((tailAut n).comp (wordStabilizer n).subtype).codRestrict _ tailAut_mem

/-- The underlying automorphism. -/
theorem coe_tail (α : wordStabilizer n) :
    (tail n α : Aut (n + 1)) = tailAut n (α : Aut n) := rfl

/-- The value of the extension on the new handle. -/
@[simp] theorem tail_gen_zero (α : wordStabilizer n) :
    (tail n α : Aut (n + 1)) (genA 0) = genA 0 ∧
      (tail n α : Aut (n + 1)) (genB 0) = genB 0 := by
  simp [coe_tail, genA, genB, tailAut_of, tailImages]

/-- The value of the extension on the old handles. -/
theorem tail_gen_succ (α : wordStabilizer n) (i : Fin n) :
    (tail n α : Aut (n + 1)) (genA i.succ) = FreeGroup.map (behind n) ((α : Aut n) (genA i)) ∧
      (tail n α : Aut (n + 1)) (genB i.succ) =
        FreeGroup.map (behind n) ((α : Aut n) (genB i)) := by
  simp [coe_tail, genA, genB, tailAut_of, tailImages]

end Tail

section Handle

/-- The twist `b i ↦ b i a i`. -/
def alpha (i : Fin g) : wordStabilizer g :=
  ⟨autOfImages
      (fun x => if x = .inr i then genB i * genA i else FreeGroup.of x)
      (fun x => if x = .inr i then genB i * (genA i)⁻¹ else FreeGroup.of x)
      (fun x => by by_cases hx : x = .inr i <;> simp [hx])
      (fun x => by by_cases hx : x = .inr i <;> simp [hx]), by
    refine mem_wordStabilizer ?_
    congr 1
    refine List.ofFn_inj.2 (funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj, commutatorElement_def, mul_assoc]⟩

/-- The twist `a i ↦ a i b i`. -/
def beta (i : Fin g) : wordStabilizer g :=
  ⟨autOfImages
      (fun x => if x = .inl i then genA i * genB i else FreeGroup.of x)
      (fun x => if x = .inl i then genA i * (genB i)⁻¹ else FreeGroup.of x)
      (fun x => by by_cases hx : x = .inl i <;> simp [hx])
      (fun x => by by_cases hx : x = .inl i <;> simp [hx]), by
    refine mem_wordStabilizer ?_
    congr 1
    refine List.ofFn_inj.2 (funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj, commutatorElement_def, mul_assoc]⟩

/-- The values of the twists of a handle. -/
theorem alpha_beta_gen (i j : Fin g) :
    (alpha i : Aut g) (genA j) = genA j ∧
      (alpha i : Aut g) (genB j) = (if j = i then genB j * genA j else genB j) ∧
    (beta i : Aut g) (genA j) = (if j = i then genA j * genB j else genA j) ∧
      (beta i : Aut g) (genB j) = genB j := by
  by_cases h : j = i <;> simp [alpha, beta, h]

/-- The tail carries the twists of a handle to those of the next. -/
theorem tail_alpha_beta {n : ℕ} (i : Fin n) :
    tail n (alpha i) = alpha i.succ ∧ tail n (beta i) = beta i.succ := by
  refine ⟨ext_gen (fun j => ?_) fun j => ?_, ext_gen (fun j => ?_) fun j => ?_⟩ <;>
    induction j using Fin.cases <;>
    simp [tail_gen_zero, tail_gen_succ, alpha_beta_gen, behind, apply_ite, eq_comm,
      Fin.succ_ne_zero]

end Handle

section Pair

variable (k : Fin n)

/-- The word `b k (a k)⁻¹ (b k)⁻¹ a (k + 1)` of the curve joining two neighbours. -/
def joinWord : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  genB k.castSucc * (genA k.castSucc)⁻¹ * (genB k.castSucc)⁻¹ * genA k.succ

/-- The images of the generators under the twist along the join (`e` true) or its inverse. -/
def joinImages (e : Bool) : Fin (n + 1) ⊕ Fin (n + 1) →
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  let q := if e then joinWord k else (joinWord k)⁻¹
  Sum.elim (fun j => if j = k.succ then q * genA j * q⁻¹ else genA j)
    (fun j => if j = k.castSucc then q * genB j else if j = k.succ then genB j * q⁻¹ else genB j)

/-- The two tables are inverse to each other. -/
theorem lift_joinImages (e : Bool) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    FreeGroup.lift (joinImages k e) (joinImages k (!e) x) = FreeGroup.of x := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
  rcases x with j | j
  all_goals
    rcases (by tauto : j = k.castSucc ∨ j = k.succ ∨ (j ≠ k.castSucc ∧ j ≠ k.succ)) with
      rfl | rfl | ⟨h, h'⟩
  all_goals cases e
  all_goals simp [joinImages, joinWord, hne.symm, *]
  all_goals group

/-- The twist along the curve joining the handles `k` and `k + 1`. -/
def gamma : wordStabilizer (n + 1) :=
  ⟨autOfImages (joinImages k true) (joinImages k false)
      (fun x => lift_joinImages k false x) (fun x => lift_joinImages k true x), by
    have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
    refine mem_wordStabilizer_of_adjacent k (fun j h h' => ?_) ?_
    · simp [joinImages, h, h']
    · simp [joinImages, joinWord, hne, hne.symm, commutatorElement_def]
      group⟩

/-- The images of the generators under the exchange of two neighbours or its inverse. -/
def exchangeImages (e : Bool) : Fin (n + 1) ⊕ Fin (n + 1) →
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  let p := k.castSucc
  let q := k.succ
  let c := ⁅genA p, genB p⁆
  let d := ⁅genA q, genB q⁆
  if e then
    Sum.elim (fun j => if j = p then c * genA q * c⁻¹ else if j = q then genA p else genA j)
      (fun j => if j = p then c * genB q * c⁻¹ else if j = q then genB p else genB j)
  else
    Sum.elim (fun j => if j = p then genA q else if j = q then d⁻¹ * genA p * d else genA j)
      (fun j => if j = p then genB q else if j = q then d⁻¹ * genB p * d else genB j)

/-- The two tables of the exchange are inverse to each other. -/
theorem lift_exchangeImages (e : Bool) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    FreeGroup.lift (exchangeImages k e) (exchangeImages k (!e) x) = FreeGroup.of x := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
  rcases x with j | j
  all_goals
    rcases (by tauto : j = k.castSucc ∨ j = k.succ ∨ (j ≠ k.castSucc ∧ j ≠ k.succ)) with
      rfl | rfl | ⟨h, h'⟩
  all_goals cases e
  all_goals simp [exchangeImages, hne.symm, map_commutatorElement, mul_assoc, *]
  all_goals simp [commutatorElement_def, mul_assoc]

/-- The exchange of the handles `k` and `k + 1`. -/
def exchange : wordStabilizer (n + 1) :=
  ⟨autOfImages (exchangeImages k true) (exchangeImages k false)
      (fun x => lift_exchangeImages k false x) (fun x => lift_exchangeImages k true x), by
    have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
    refine mem_wordStabilizer_of_adjacent k (fun j h h' => ?_) ?_
    · simp [exchangeImages, h, h']
    · simp [exchangeImages, hne.symm, commutatorElement_def]
      group⟩

/-- The value of the twist along the join. -/
theorem gamma_gen (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    (gamma k : Aut (n + 1)) (FreeGroup.of x) = joinImages k true x := by
  simp [gamma]

/-- The value of the exchange. -/
theorem exchange_gen (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    (exchange k : Aut (n + 1)) (FreeGroup.of x) = exchangeImages k true x := by
  simp [exchange]

end Pair

end FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel
