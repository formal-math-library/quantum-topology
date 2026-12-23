/-
The vector representation of `sl₃` as a model of its categorified quantum group.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.KLR.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A model of categorified `sl₃`

The vector representation of `sl₃` has the weights `(1, 0)`, `(-1, 1)` and `(0, -1)`.  The scalars
`ξ i` for the dot of colour `i`, `0` for crossings, `1` for `η`, `ε` and `-1` for `η'`, `ε'`
satisfy the relations of `KacMoody.U` between the words that stay in these weights, as soon as
`Q 1 0` vanishes at `(ξ 1, ξ 0)` and the bubble parameters are `-1` there.

* `FurtherTheory.SlThreeModel.cross_comp_ne`: if `ξ 0 ≠ ξ 1`, the double crossing of `E 0` and
  `E 1` is not the difference of the two dots.
-/

namespace FurtherTheory.SlThreeModel

open KacMoody PresentedBicategory CategoryTheory

/-- The weights of the vector representation of `sl₃`. -/
def support : Set (Fin (3 - 1) → ℤ) :=
  {b | b 0 = 1 ∧ b 1 = 0 ∨ b 0 = -1 ∧ b 1 = 1 ∨ b 0 = 0 ∧ b 1 = -1}

variable {k : Type} [CommRing k]

/-- The scalars of the generators in the model. -/
def val (ξ : Fin (3 - 1) → k) :
    Gen (Fin (3 - 1)) (Fin (3 - 1) → ℤ) (LeftGen (Fin (3 - 1)) (Fin (3 - 1) → ℤ)) → k :=
  Sum.elim (fun p => ξ p.1)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => -1))))

/-- The data of `sl₃` for which the vector representation is a model: the roots and coroots, a
matrix `Q` with `Q 1 0 (ξ 1, ξ 0) = 0`, and the parameter `-1` at the supported weights. -/
structure IsModel (α : Fin (3 - 1) → Fin (3 - 1) → ℤ) (h : Fin (3 - 1) → (Fin (3 - 1) → ℤ) →+ ℤ)
    (Q : Fin (3 - 1) → Fin (3 - 1) → MvPolynomial (Fin 2) k)
    (c : (Fin (3 - 1) → ℤ) → Fin (3 - 1) → kˣ) (ξ : Fin (3 - 1) → k) : Prop where
  root_zero : α 0 = ![2, -1]
  root_one : α 1 = ![-1, 2]
  coroot : ∀ i b, h i b = b i
  eval : KLRAlgebra.evalTwo (Q 1 0) 1 (ξ 1) (ξ 0) = 0
  bubble : ∀ b ∈ support, ∀ i, b i ≠ 0 → c b i = -1

variable {α : Fin (3 - 1) → Fin (3 - 1) → ℤ} {h : Fin (3 - 1) → (Fin (3 - 1) → ℤ) →+ ℤ}
  {Q : Fin (3 - 1) → Fin (3 - 1) → MvPolynomial (Fin 2) k}
  {c : (Fin (3 - 1) → ℤ) → Fin (3 - 1) → kˣ} {ξ : Fin (3 - 1) → k}

/-- There are two nodes. -/
theorem eq_zero_or_one : ∀ i : Fin (3 - 1), i = 0 ∨ i = 1 := by decide

/-- The scalars of the model satisfy the common relations between supported words. -/
theorem charHom_coreRel (H : IsModel α h Q c ξ) (b : Fin (3 - 1) → ℤ)
    (x y : List (Letter (Fin (3 - 1))))
    {ρ : PreCell k (Letter (Fin (3 - 1))) (Gen (Fin (3 - 1)) (Fin (3 - 1) → ℤ) _)}
    (hρ : ρ ∈ coreRel k α Q b x y) (hx : Supported (act α) support b x)
    (hy : Supported (act α) support b y) :
    charHom (act α) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ) b ρ = 0 := by
  have h00 : α 0 0 = 2 := by simp [H.root_zero]
  have h01 : α 0 1 = -1 := by rw [H.root_zero]; rfl
  have h10 : α 1 0 = -1 := by simp [H.root_one]
  have h11 : α 1 1 = 2 := by rw [H.root_one]; rfl
  have hs : ∀ b : Fin (3 - 1) → ℤ, b ∈ support ↔
      (b 0 = 1 ∧ b 1 = 0 ∨ b 0 = -1 ∧ b 1 = 1 ∨ b 0 = 0 ∧ b 1 = -1) := fun _ => Iff.rfl
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, -, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ <;>
  rcases eq_zero_or_one i with rfl | rfl <;>
  (try rcases eq_zero_or_one ‹_› with rfl | rfl) <;>
  rcases hx.base_mem with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
  simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.cross, Gen.dot, act, hs, val,
    h0, h1, h00, h01, h10, h11] at hx hy ⊢
  rw [KLRAlgebra.map_evalTwo]
  simpa [layerVal, Gen.dom, Gen.cod, hs, act, h0, h1, h00, h01, h10, h11] using H.eval

/-- The scalars of the model satisfy the further relations between supported words. -/
theorem charHom_extendedRel (H : IsModel α h Q c ξ) (b : Fin (3 - 1) → ℤ)
    (x y : List (Letter (Fin (3 - 1))))
    {ρ : PreCell k (Letter (Fin (3 - 1))) (Gen (Fin (3 - 1)) (Fin (3 - 1) → ℤ) _)}
    (hρ : ρ ∈ extendedRel k α h c b x y) (hx : Supported (act α) support b x)
    (hy : Supported (act α) support b y) :
    charHom (act α) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ) b ρ = 0 := by
  have h00 : α 0 0 = 2 := by simp [H.root_zero]
  have h01 : α 0 1 = -1 := by rw [H.root_zero]; rfl
  have h10 : α 1 0 = -1 := by simp [H.root_one]
  have h11 : α 1 1 = 2 := by rw [H.root_one]; rfl
  have hs : ∀ b : Fin (3 - 1) → ℤ, b ∈ support ↔
      (b 0 = 1 ∧ b 1 = 0 ∨ b 0 = -1 ∧ b 1 = 1 ∨ b 0 = 0 ∧ b 1 = -1) := fun _ => Iff.rfl
  have hc := H.bubble
  rcases hρ with ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ <;>
  rcases eq_zero_or_one i with rfl | rfl <;>
  (try rcases eq_zero_or_one ‹_› with rfl | rfl) <;>
  rcases hx.base_mem with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
  first
    | exact absurd rfl hij
    | (simp only [H.coroot, h0, h1] at hm; omega)
    | (simp only [H.coroot, h0, h1] at hm; obtain rfl : m = 0 := by omega
       have hcb := hc b ((hs b).2 (by simp [h0, h1]))
       simp [bubbleCW, bubbleCCW, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot,
        Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod, act, hs, val, h0, h1, h00, h01, h10,
        h11, hcb])
    | (simp [cwBubble, ccwBubble, bubbleCW, bubbleCCW, invSeries, Finset.sum_range_succ, whisk_ι,
        sigma, sigma', gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit,
        Gen.dot, Gen.cross, Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod, act, H.coroot,
        hs, val, h0, h1, h00, h01, h10, h11, hc] at hx hy ⊢)

/-- The scalars of the model satisfy all the relations. -/
theorem charHom_rel (H : IsModel α h Q c ξ) (b : Fin (3 - 1) → ℤ)
    (x y : List (Letter (Fin (3 - 1))))
    (ρ : PreCell k (Letter (Fin (3 - 1))) (Gen (Fin (3 - 1)) (Fin (3 - 1) → ℤ) _))
    (hρ : ρ ∈ coreRel k α Q b x y ∪ extendedRel k α h c b x y)
    (_ : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b x y)
    (hx : Supported (act α) support b x) (hy : Supported (act α) support b y) :
    charHom (act α) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ) b ρ = 0 :=
  hρ.elim (fun h => charHom_coreRel H b x y h hx hy) (fun h => charHom_extendedRel H b x y h hx hy)

variable [Fact (IsBubbleCompatible α h Q c)]

open Bicategory in
/-- A composite through the crossing of `E 0` and `E 1` is not the difference of the dots. -/
theorem cross_comp_ne (H : IsModel α h Q c ξ) (hξ : ξ 0 ≠ ξ 1) {lam : Fin (3 - 1) → ℤ}
    (h0 : lam 0 = 0) (h1 : lam 1 = -1)
    (θ : _ ⟶ U.E k α h Q c 1 lam _ rfl ≫ U.E k α h Q c 0 (lam + α 1) _ rfl) :
    U.cross k α h Q c 0 1 lam ≫ θ +
        U.dot k α h Q c 1 lam ▷ U.E k α h Q c 0 (lam + α 1) _ rfl ≠
      U.E k α h Q c 1 lam _ rfl ◁ U.dot k α h Q c 0 (lam + α 1) := by
  have h00 : α 0 0 = 2 := by simp [H.root_zero]
  have h01 : α 0 1 = -1 := by rw [H.root_zero]; rfl
  have h10 : α 1 0 = -1 := by simp [H.root_one]
  have h11 : α 1 1 = 2 := by rw [H.root_one]; rfl
  have hs : ∀ b : Fin (3 - 1) → ℤ, b ∈ support ↔
      (b 0 = 1 ∧ b 1 = 0 ∨ b 0 = -1 ∧ b 1 = 1 ∨ b 0 = 0 ∧ b 1 = -1) := fun _ => Iff.rfl
  let w := U.E k α h Q c 1 lam _ rfl ≫ U.E k α h Q c 0 (lam + α 1) _ rfl
  have hw : Supported (act α) support lam [((1 : ℤˣ), (0 : Fin (3 - 1))), (1, 1)] := by
    simp [hs, act, h0, h1, h00, h01, h10, h11]
  let χ := character (charHom_rel H) w w
  have h₀ : χ (U.E k α h Q c 1 lam _ rfl ◁ U.dot k α h Q c 0 (lam + α 1)) = ξ 0 := by
    rw [U.dot_eq_cell]
    refine (character_cell (charHom_rel H) hw hw _).trans ?_
    simp only [gen, whisk_ι, charHom_ι]
    exact if_pos ⟨hw, hw⟩
  have h₁ : χ (U.dot k α h Q c 1 lam ▷ U.E k α h Q c 0 (lam + α 1) _ rfl) = ξ 1 := by
    rw [U.dot_eq_cell]
    refine (character_cell (charHom_rel H) hw hw _).trans ?_
    simp only [gen, whisk_ι, charHom_ι]
    exact if_pos ⟨hw, hw⟩
  let η := U.cross k α h Q c 0 1 lam ≫ θ
  have h₂ : χ η = 0 := by
    refine (character_comp (charHom_rel H) _ _).trans
      ((congrArg (· * _) (character_eq_zero (charHom_rel H) (fun hg => ?_) _)).trans (zero_mul _))
    have e := eqToHom_val (reg := Gen.reg leftReg) (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
      (R := fun b x y => coreRel k α Q b x y ∪ extendedRel k α h c b x y)
      (congrArg (U.obj k α h Q c) (add_right_comm lam (α 0) (α 1)))
    have hg' := (congrArg (fun l => Supported (act α) support lam
      (l ++ [((1 : ℤˣ), (1 : Fin (3 - 1))), (1, 0)])) e).mp hg.2
    simp [hs, act, h0, h1, h00, h01, h10, h11] at hg'
  intro e
  refine hξ (h₀.symm.trans ((congrArg χ e).symm.trans
    (((character (charHom_rel H) _ _).map_add _ _).trans ?_)))
  exact (congrArg₂ _ h₂ h₁).trans (zero_add _)

end FurtherTheory.SlThreeModel
