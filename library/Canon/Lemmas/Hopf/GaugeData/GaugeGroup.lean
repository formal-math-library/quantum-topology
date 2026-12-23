/-
The group algebra of `ℤ/2 × ℤ/2` with a sign R-matrix as the Hopf algebra of every vertex of a
graph; the path with three vertices.
-/
import Canon.Lemmas.Hopf.GaugeData.CharData
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Gauge group `ℤ/2 × ℤ/2`

At every vertex of a graph lives the group algebra of `M = ℤ/2 × ℤ/2` with the R-matrix
`½(1 ⊗ 1 + 1 ⊗ t + s ⊗ 1 - s ⊗ t)`, where `s = (1, 0)` and `t = (0, 1)`; it is the sum
`∑ (-1)^{a₁ b₂} e_a ⊗ e_b` over the characters `a`, `b` of `M` with their idempotents, and it is
not symmetric. The labels are the characters `g ↦ (-1)^{⟨I, g⟩}`, `I` in `M`.

* `Hopf.LatticeAlgebra.signData S`: the local data.
* `Hopf.charPair_signR`: the value of two characters on the R-matrix.
* `Hopf.pathGraph`: the path `0 — 1 — 2`, with the cilium at the middle vertex placed so that
  the link from `0` is counted before the link from `2`.
-/

open TensorProduct

namespace Hopf

/-- An element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The sign `(-1)^a` of an element of `ℤ/2`. -/
noncomputable def zsign (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else -1

/-- The sign of `0` is `1`. -/
@[simp]
theorem zsign_zero : zsign 0 = 1 :=
  if_pos rfl

/-- The sign of `1` is `-1`. -/
@[simp]
theorem zsign_one : zsign 1 = -1 :=
  if_neg (by decide)

/-- The sign `zsign a` is `(-1) ^ a.val`. -/
theorem zsign_eq_pow (a : ZMod 2) : zsign a = (-1) ^ a.val := by
  rcases zmod_two_cases a with rfl | rfl
  · simp
  · rw [zsign_one, show (1 : ZMod 2).val = 1 from rfl, pow_one]

/-- The sign of a sum is the product of the signs: `zsign (a + b) = zsign a * zsign b`. -/
theorem zsign_add (a b : ZMod 2) : zsign (a + b) = zsign a * zsign b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 from rfl]
    simp

/-- `½(1 + (-1)^b + (-1)^a - (-1)^a (-1)^b) = (-1)^{ab}`. -/
theorem zsign_mul (a b : ZMod 2) :
    2⁻¹ * (1 + zsign b + zsign a - zsign a * zsign b) = zsign (a * b) := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp <;> norm_num

/-- A sign has absolute value one. -/
theorem norm_zsign (a : ZMod 2) : ‖zsign a‖ = 1 := by
  rcases zmod_two_cases a with rfl | rfl <;> simp

/-- The sign as a homomorphism of monoids. -/
noncomputable def zsignHom : Multiplicative (ZMod 2) →* ℂ where
  toFun a := zsign a.toAdd
  map_one' := zsign_zero
  map_mul' a b := zsign_add a.toAdd b.toAdd

/-- The sign of a finite sum is the product of the signs of its terms. -/
theorem zsign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zsign (∑ x ∈ s, f x) = ∏ x ∈ s, zsign (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zsign_add, ih]

section GroupAlgebra

variable {M : Type*} [AddCommGroup M]

/-- Two homomorphisms out of a complex group algebra that agree on the group elements are
equal. -/
theorem addMonoidAlgebra_algHom_ext {B : Type*} [Semiring B] [Algebra ℂ B]
    {φ₁ φ₂ : AddMonoidAlgebra ℂ M →ₐ[ℂ] B}
    (h : ∀ g, φ₁ (AddMonoidAlgebra.single g 1) = φ₂ (AddMonoidAlgebra.single g 1)) : φ₁ = φ₂ :=
  AddMonoidAlgebra.algHom_ext h (Subsingleton.elim _ _)

/-- The character of the group algebra of `M` that sends a group element `g` to `(-1)^{c g}`,
for an additive map `c` from `M` to `ℤ/2`. -/
noncomputable def zsignChar (c : M →+ ZMod 2) : AddMonoidAlgebra ℂ M →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ M (zsignHom.comp (AddMonoidHom.toMultiplicative c))

/-- The character `zsignChar c` sends `AddMonoidAlgebra.single g r` to `r * zsign (c g)`. -/
@[simp]
theorem zsignChar_single (c : M →+ ZMod 2) (g : M) (r : ℂ) :
    zsignChar c (AddMonoidAlgebra.single g r) = r * zsign (c g) := by
  rw [zsignChar, AddMonoidAlgebra.lift_single]
  rfl

/-- The character of a sum `c + c'` of additive maps is the product `charMul` of the characters of
`c` and of `c'`. -/
theorem zsignChar_add (c c' : M →+ ZMod 2) :
    zsignChar (c + c') = charMul (zsignChar c) (zsignChar c') := by
  refine addMonoidAlgebra_algHom_ext fun g => ?_
  rw [charMul_of_isGroupLikeElem _ _ (AddMonoidAlgebra.isGroupLikeElem_single_one g),
    zsignChar_single, zsignChar_single, zsignChar_single, AddMonoidHom.add_apply, zsign_add]
  ring

/-- The twist by the character `zsignChar c` multiplies the basis vector of a group element `g` by
the sign `zsign (c g)`. -/
theorem charTwist_zsignChar_single (c : M →+ ZMod 2) (g : M) :
    charTwist (zsignChar c) (AddMonoidAlgebra.single g 1) =
      zsign (c g) • AddMonoidAlgebra.single g (1 : ℂ) := by
  rw [charTwist_of_isGroupLikeElem _ (AddMonoidAlgebra.isGroupLikeElem_single_one g),
    zsignChar_single, one_mul]

/-- The composite of the twists by the characters `zsignChar c` and `zsignChar c'` is the twist by
the character `zsignChar (c + c')`. -/
theorem charTwist_zsignChar_comp (c c' : M →+ ZMod 2) :
    (charTwist (zsignChar c)).comp (charTwist (zsignChar c')) = charTwist (zsignChar (c + c')) := by
  refine addMonoidAlgebra_algHom_ext fun g => ?_
  rw [AlgHom.comp_apply, charTwist_zsignChar_single, map_smul, charTwist_zsignChar_single,
    charTwist_zsignChar_single, smul_smul, AddMonoidHom.add_apply, zsign_add, mul_comm]

/-- The twist by the character `zsignChar 0` is the identity. -/
theorem charTwist_zsignChar_zero :
    charTwist (zsignChar (0 : M →+ ZMod 2)) = AlgHom.id ℂ (AddMonoidAlgebra ℂ M) := by
  refine addMonoidAlgebra_algHom_ext fun g => ?_
  rw [charTwist_zsignChar_single, AddMonoidHom.zero_apply, zsign_zero, one_smul, AlgHom.id_apply]

end GroupAlgebra

section Local

/-- The additive character `g ↦ ⟨I, g⟩ = I₁ g₁ + I₂ g₂` of `ℤ/2 × ℤ/2`. -/
def pairingHom (I : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 →+ ZMod 2 where
  toFun g := I.1 * g.1 + I.2 * g.2
  map_zero' := by simp
  map_add' g h := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring

/-- The pairing is additive in the label. -/
theorem pairingHom_add (I J : ZMod 2 × ZMod 2) :
    pairingHom (I + J) = pairingHom I + pairingHom J := by
  refine AddMonoidHom.ext fun g => ?_
  simp only [pairingHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
    Prod.fst_add, Prod.snd_add]
  ring

/-- Every element of `ℤ/2 × ℤ/2` is its own negative. -/
theorem neg_eq_self_zmod_two (g : ZMod 2 × ZMod 2) : -g = g :=
  Prod.ext (CharTwo.neg_eq _) (CharTwo.neg_eq _)

/-- The R-matrix of the group algebra of `ℤ/2 × ℤ/2` at a vertex. -/
noncomputable def signR : {R : AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2) ⊗[ℂ]
    AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2) // IsUniversalRMatrix ℂ R} :=
  ⟨signTensor (AddMonoidAlgebra.single ((1, 0) : ZMod 2 × ZMod 2) (1 : ℂ))
    (AddMonoidAlgebra.single ((0, 1) : ZMod 2 × ZMod 2) (1 : ℂ)),
    isUniversalRMatrix_signTensor (AddMonoidAlgebra.isGroupLikeElem_single_one _)
      (AddMonoidAlgebra.isGroupLikeElem_single_one _)
      (by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def,
        CharTwo.add_self_eq_zero, Prod.mk_zero_zero])
      (by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def,
        CharTwo.add_self_eq_zero, Prod.mk_zero_zero])⟩

/-- The value of two characters on the R-matrix of a vertex. -/
theorem charPair_signR (c c' : ZMod 2 × ZMod 2 →+ ZMod 2) :
    charPair (zsignChar c) (zsignChar c') signR.1 = zsign (c (1, 0) * c' (0, 1)) := by
  rw [signR, charPair_signTensor, zsignChar_single, zsignChar_single, one_mul, one_mul, zsign_mul]

namespace LatticeAlgebra

/-- The local data of gauge transformations with values in `ℤ/2 × ℤ/2`. -/
noncomputable def signData (S : Type*) :
    GaugeData (fun _ : S => AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2))
      (fun _ : ZMod 2 × ZMod 2 => Unit) :=
  charData S signR (fun I => zsignChar (pairingHom I))
    (fun I J => by rw [pairingHom_add, zsignChar_add]) fun I J => by
      rw [charPair_signR]
      exact norm_zsign _

end LatticeAlgebra

end Local

section Path

/-- The path `0 — 1 — 2` with its middle vertex `1`. The link `(e, o)` lies on the edge between
`1` and `0` if `e = false`, between `1` and `2` if `e = true`; it points to `1` if `o = true`
and away from `1` if `o = false`. At the vertex `1` the link from `0` is counted from the cilium
before the link from `2`. -/
def pathGraph : Combinatorics.CiliatedLinkGraph (Fin 3) (Bool × Bool) :=
  .ofRank (fun i => (i.1, !i.2)) (fun i => if i.2 then 1 else if i.1 then 2 else 0)
    (fun i => by simp) (fun i => by rcases i with ⟨_ | _, _ | _⟩ <;> decide)
    (fun i => (if i.2 then 2 else 0) + if i.1 then 1 else 0) (by decide)

/-- The target of a link `i` of the path graph is the vertex `1` if `i.2` is `true`; otherwise it is
`2` if `i.1` is `true` and `0` if not. -/
theorem pathGraph_target (i : Bool × Bool) :
    pathGraph.target i = if i.2 then 1 else if i.1 then 2 else 0 :=
  rfl

/-- The reverse of a link `i` of the path graph is `(i.1, !i.2)`, the link on the same edge with the
other direction. -/
theorem pathGraph_reverse (i : Bool × Bool) : pathGraph.reverse i = (i.1, !i.2) :=
  rfl

namespace LatticeAlgebra

/-- Every link of the path has two different ends. -/
theorem pathGraph_reverse_target (i : Bool × Bool) :
    pathGraph.target (pathGraph.reverse i) ≠ pathGraph.target i := by
  rcases i with ⟨_ | _, _ | _⟩ <;> decide

/-- The path is a simple graph: its links have two different ends and are determined by them. -/
theorem pathGraph_simple :
    (∀ i, pathGraph.target (pathGraph.reverse i) ≠ pathGraph.target i) ∧
      Function.Injective fun i => (pathGraph.target (pathGraph.reverse i), pathGraph.target i) := by
  refine ⟨pathGraph_reverse_target, fun i j h => ?_⟩
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    first | rfl | exact absurd h (by decide)

end LatticeAlgebra

end Path

end Hopf
