/-
The vector representation of `gl_2` as a model of its categorified quantum group.
-/
import Canon.FoamCategories.CategorifiedGl
import Canon.Lemmas.Bicategory.PresentedCharacter
import Mathlib.Tactic.LinearCombination

/-!
# A model of the categorified quantum group of `gl_2`

The vector representation of `gl_2` has the weights `(1, 0)` and `(0, 1)`. The scalars `ξ` for
the dot, `0` for the crossing, `1` for `η`, `ε` and `-1` for `η'`, `ε'` satisfy the relations
of `FoamCat.CategorifiedGl.Diagrams k 2` between the words that stay in these weights, so the
identity of
`E 1_{(0,1)}` is not zero and the dot on it is not a scalar multiple of the identity.
-/

namespace FoamCat.GlTwoModel

open KacMoody PresentedBicategory CategoryTheory

/-- The simple root of `gl_2`. -/
abbrev root : Fin (2 - 1) → Fin 2 → ℤ := (QuantumGroup.ReductiveDatum.gl 2).root

/-- The simple coroot of `gl_2`. -/
abbrev coroot : Fin (2 - 1) → (Fin 2 → ℤ) →+ ℤ := (QuantumGroup.ReductiveDatum.gl 2).coroot

/-- The weights of the vector representation. -/
def support : Set (Fin 2 → ℤ) := {b | b 0 = 1 ∧ b 1 = 0 ∨ b 0 = 0 ∧ b 1 = 1}

theorem root_apply_zero (i : Fin (2 - 1)) : root i 0 = 1 := by
  fin_cases i; rfl

theorem root_apply_one (i : Fin (2 - 1)) : root i 1 = -1 := by
  fin_cases i; rfl

theorem coroot_apply (i : Fin (2 - 1)) (b : Fin 2 → ℤ) : coroot i b = b 0 - b 1 := by
  fin_cases i; rfl

variable {k : Type} [CommRing k]

theorem glBubble_two (i : Fin (2 - 1)) (b : Fin 2 → ℤ) :
    glBubble k 2 b i = (-1) ^ (b 0 + b 1) := by
  fin_cases i; simp [glBubble, Finset.sum_filter, Fin.sum_univ_two]

/-- The scalars of the generators in the model. -/
def val (ξ : k) : Gen (Fin (2 - 1)) (Fin 2 → ℤ) (LeftGen (Fin (2 - 1)) (Fin 2 → ℤ)) → k :=
  Sum.elim (fun _ => ξ)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => -1))))

/-- The scalars of the model satisfy the common relations between supported words. -/
theorem charHom_coreRel (ξ : k) (b : Fin 2 → ℤ) (x y : List (Letter (Fin (2 - 1))))
    {ρ : PreCell k (Letter (Fin (2 - 1))) (Gen (Fin (2 - 1)) (Fin 2 → ℤ) _)}
    (hρ : ρ ∈ coreRel k root (glQ k 2) b x y) (hx : Supported (act root) support b x)
    (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ) b ρ = 0 := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, -, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ <;>
  rcases hx.base_mem with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
  simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, act, root_apply_zero,
    root_apply_one, support, val, h0, h1] at hx hy ⊢

/-- The scalars of the model satisfy the further relations between supported words. -/
theorem charHom_extendedRel (ξ : k) (b : Fin 2 → ℤ) (x y : List (Letter (Fin (2 - 1))))
    {ρ : PreCell k (Letter (Fin (2 - 1))) (Gen (Fin (2 - 1)) (Fin 2 → ℤ) _)}
    (hρ : ρ ∈ extendedRel k root coroot (glBubble k 2) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ) b ρ = 0 := by
  rcases hρ with ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ <;>
  rcases hx.base_mem with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
  first
    | exact absurd (Fin.ext (by omega)) hij
    | (simp only [coroot_apply, h0, h1] at hm; omega)
    | (simp [coroot_apply, h0, h1] at hm; obtain rfl : m = 0 := by omega
       simp [bubbleCW, bubbleCCW, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot,
        Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod, act, root_apply_zero, root_apply_one,
        support, val, glBubble_two, h0, h1])
    | simp [cwBubble, ccwBubble, bubbleCW, bubbleCCW, invSeries, sigma, sigma',
        Finset.sum_range_succ, whisk_ι, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit,
        Gen.dot, Gen.cross, Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod, act,
        root_apply_zero, root_apply_one, coroot_apply, support, val, glBubble_two, h0, h1]
        at hx hy ⊢

/-- The scalars of the model satisfy all the relations. -/
theorem charHom_rel (ξ : k) (b : Fin 2 → ℤ) (x y : List (Letter (Fin (2 - 1))))
    (ρ : PreCell k (Letter (Fin (2 - 1))) (Gen (Fin (2 - 1)) (Fin 2 → ℤ) _))
    (hρ : ρ ∈ coreRel k root (glQ k 2) b x y ∪ extendedRel k root coroot (glBubble k 2) b x y)
    (_ : ρ ∈ cells k (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ) b ρ = 0 :=
  hρ.elim (fun h => charHom_coreRel ξ b x y h hx hy)
    (fun h => charHom_extendedRel ξ b x y h hx hy)

/-- The word `E` is supported at `(0, 1)`. -/
theorem supported_E : Supported (act root) support ![0, 1] [(1, 0)] :=
  ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

variable [Nontrivial k]

/-- The identity of `E 1_{(0,1)}` is not zero. -/
theorem id_E_ne_zero :
    let e := U.E k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + root 0) rfl
    𝟙 e ≠ 0 := by
  intro e h
  have h1 := congrArg (character (charHom_rel (0 : k)) _ _) h
  refine one_ne_zero (((character_id (charHom_rel (0 : k)) supported_E).symm.trans h1).trans ?_)
  exact (character (charHom_rel (0 : k)) _ _).map_zero

/-- The dot on `E 1_{(0,1)}` is no scalar multiple of the identity. -/
theorem dot_ne_smul_id (r : k) :
    U.dot k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1] ≠
      r • 𝟙 (U.E k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + root 0) rfl) := by
  have key : ∀ ξ : k, character (charHom_rel ξ) _ _
      (U.dot k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1]) = ξ := fun ξ => by
    rw [U.dot_eq_cell]
    refine (character_cell (charHom_rel ξ) ?_ ?_ _).trans ?_
    · exact supported_E
    · exact supported_E
    · simp [U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod,
        Gen.dot, act, support, val]
      have h0 : Matrix.vecHead (root 0) = 1 := root_apply_zero 0
      have h1 : Matrix.vecHead (Matrix.vecTail (root 0)) = -1 := root_apply_one 0
      simp [h0, h1]
  intro h
  have hr : ∀ ξ : k, ξ = r := fun ξ => by
    have h1 := congrArg (character (charHom_rel ξ) _ _) h
    refine (key ξ).symm.trans (h1.trans ?_)
    refine ((character (charHom_rel ξ) _ _).map_smul r _).trans ?_
    exact (congrArg (r • ·) (character_id (charHom_rel ξ) supported_E)).trans (mul_one r)
  exact zero_ne_one ((hr 0).trans (hr 1).symm)

end FoamCat.GlTwoModel
