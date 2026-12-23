/-
The vector representation of `gl_3` as a model of its categorified quantum group.
-/
import Canon.FoamCategories.CategorifiedGl
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.KLR.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A model of the categorified quantum group of `gl_3`

The weights of the vector representation of `gl_3` are `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, 1)`.
The scalars `ξ` for the dots of both colours, `0` for the crossings, `1` for `η`, `ε` and `-1` for
`η'`, `ε'` satisfy the relations of `FoamCat.CategorifiedGl.Diagrams k 3` between the words that
stay in these weights.

* `FoamCat.GlThreeModel.charHom_rel`: the scalars satisfy the relations.
* `FoamCat.GlThreeModel.supported_EE`: the word `E_0 E_1` at `(0, 0, 1)` stays in these weights.
-/

namespace FoamCat.GlThreeModel

open KacMoody PresentedBicategory CategoryTheory

/-- The simple roots of `gl_3`. -/
abbrev root : Fin (3 - 1) → Fin 3 → ℤ := (QuantumGroup.ReductiveDatum.gl 3).root

/-- The simple coroots of `gl_3`. -/
abbrev coroot : Fin (3 - 1) → (Fin 3 → ℤ) →+ ℤ := (QuantumGroup.ReductiveDatum.gl 3).coroot

/-- The weights of the vector representation. -/
def support : Set (Fin 3 → ℤ) :=
  {b | b 0 = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∨ b 0 = 0 ∧ b 1 = 1 ∧ b 2 = 0 ∨ b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 1}

theorem root_zero : root 0 0 = 1 ∧ root 0 1 = -1 ∧ root 0 2 = 0 := ⟨rfl, rfl, rfl⟩

theorem root_one : root 1 0 = 0 ∧ root 1 1 = 1 ∧ root 1 2 = -1 := ⟨rfl, rfl, rfl⟩

theorem coroot_zero (b : Fin 3 → ℤ) : coroot 0 b = b 0 - b 1 := rfl

theorem coroot_one (b : Fin 3 → ℤ) : coroot 1 b = b 1 - b 2 := rfl

/-- There are two nodes. -/
theorem eq_zero_or_one : ∀ i : Fin (3 - 1), i = 0 ∨ i = 1 := by decide

variable {k : Type} [CommRing k]

theorem glBubble_zero (b : Fin 3 → ℤ) : glBubble k 3 b 0 = (-1) ^ (b 0 + b 1) := by
  simp [glBubble, Finset.sum_filter, Fin.sum_univ_three]

theorem glBubble_one (b : Fin 3 → ℤ) : glBubble k 3 b 1 = (-1) ^ (b 0 + b 1 + b 2) := by
  simp [glBubble, Finset.sum_filter, Fin.sum_univ_three]

/-- The scalars of the generators in the model. -/
def val (ξ : k) : Gen (Fin (3 - 1)) (Fin 3 → ℤ) (LeftGen (Fin (3 - 1)) (Fin 3 → ℤ)) → k :=
  Sum.elim (fun _ => ξ)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => -1))))

/-- The scalars of the model satisfy the common relations between supported words. -/
theorem charHom_coreRel (ξ : k) (b : Fin 3 → ℤ) (x y : List (Letter (Fin (3 - 1))))
    {ρ : PreCell k (Letter (Fin (3 - 1))) (Gen (Fin (3 - 1)) (Fin 3 → ℤ) _)}
    (hρ : ρ ∈ coreRel k root (glQ k 3) b x y) (hx : Supported (act root) support b x)
    (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ) b ρ = 0 := by
  obtain ⟨r00, r01, r02⟩ := root_zero
  obtain ⟨r10, r11, r12⟩ := root_one
  have hs : ∀ b : Fin 3 → ℤ, b ∈ support ↔ (b 0 = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∨
      b 0 = 0 ∧ b 1 = 1 ∧ b 2 = 0 ∨ b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 1) := fun _ => Iff.rfl
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, -, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ <;>
  rcases eq_zero_or_one i with rfl | rfl <;>
  (try rcases eq_zero_or_one ‹_› with rfl | rfl) <;>
  rcases hx.base_mem with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
  simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.cross, Gen.dot, act, hs, val,
    h0, h1, h2, r00, r01, r02, r10, r11, r12] at hx hy ⊢
  rw [KLRAlgebra.map_evalTwo]
  have hv : ∀ u v : k, KLRAlgebra.evalTwo (glQ k 3 1 0) 1 u v = u - v := fun u v => by
    rw [glQ, if_neg (by decide), if_pos (by decide), MvPolynomial.C_mul_X_eq_monomial,
      MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.evalTwo_add, KLRAlgebra.evalTwo_monomial,
      KLRAlgebra.evalTwo_monomial]
    simp [glScalar, sub_eq_add_neg]
  simp [hv, layerVal, Gen.dom, Gen.cod, act, hs, h0, h1, h2, r00, r01, r02, r10, r11, r12]

/-- The scalars of the model satisfy the further relations between supported words. -/
theorem charHom_extendedRel (ξ : k) (b : Fin 3 → ℤ) (x y : List (Letter (Fin (3 - 1))))
    {ρ : PreCell k (Letter (Fin (3 - 1))) (Gen (Fin (3 - 1)) (Fin 3 → ℤ) _)}
    (hρ : ρ ∈ extendedRel k root coroot (glBubble k 3) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ) b ρ = 0 := by
  obtain ⟨r00, r01, r02⟩ := root_zero
  obtain ⟨r10, r11, r12⟩ := root_one
  have hs : ∀ b : Fin 3 → ℤ, b ∈ support ↔ (b 0 = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∨
      b 0 = 0 ∧ b 1 = 1 ∧ b 2 = 0 ∨ b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 1) := fun _ => Iff.rfl
  rcases hρ with ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ <;>
  rcases eq_zero_or_one i with rfl | rfl <;>
  (try rcases eq_zero_or_one ‹_› with rfl | rfl) <;>
  rcases hx.base_mem with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
  first
    | exact absurd rfl hij
    | (simp only [coroot_zero, coroot_one, h0, h1, h2] at hm; omega)
    | (simp only [coroot_zero, coroot_one, h0, h1, h2] at hm; obtain rfl : m = 0 := by omega
       simp [bubbleCW, bubbleCCW, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot,
        Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod, act, hs, val, h0, h1, h2, r00, r01,
        r02, r10, r11, r12, glBubble_zero, glBubble_one])
    | (simp [cwBubble, ccwBubble, bubbleCW, bubbleCCW, invSeries, Finset.sum_range_succ, whisk_ι,
        sigma, sigma', gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.cross,
        Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod, act, coroot_zero, coroot_one, hs, val,
        h0, h1, h2, r00, r01, r02, r10, r11, r12, glBubble_zero, glBubble_one] at hx hy ⊢)

/-- The scalars of the model satisfy all the relations. -/
theorem charHom_rel (ξ : k) (b : Fin 3 → ℤ) (x y : List (Letter (Fin (3 - 1))))
    (ρ : PreCell k (Letter (Fin (3 - 1))) (Gen (Fin (3 - 1)) (Fin 3 → ℤ) _))
    (hρ : ρ ∈ coreRel k root (glQ k 3) b x y ∪ extendedRel k root coroot (glBubble k 3) b x y)
    (_ : ρ ∈ cells k (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ) b ρ = 0 :=
  hρ.elim (fun h => charHom_coreRel ξ b x y h hx hy)
    (fun h => charHom_extendedRel ξ b x y h hx hy)

/-- The word `E_0 E_1` is supported at `(0, 0, 1)`. -/
theorem supported_EE : Supported (act root) support ![0, 0, 1] [(1, 0), (1, 1)] :=
  ⟨Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

end FoamCat.GlThreeModel
