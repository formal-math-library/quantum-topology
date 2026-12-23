/-
A rank-one model of the Kac–Moody 2-categories that sees three strands `E_i E_j E_i`.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.KLR.BraidCorrection

/-!
# A model on the string of weights of `E_i E_j E_i`

Two indices, the weights `ℤ × ℤ`, the simple roots `(1, 0)` and `(0, 1)`, and the four weights
`(0, 0)`, `(1, 0)`, `(1, 1)`, `(2, 1)` through which the word `E_i E_j E_i` passes from `(0, 0)`,
with `i = false` and `j = true`. Among the words that stay in these weights there is no
`E_i E_i`, no `E_j E_j` and no `E_j E_i E_j`, and a crossing never goes between two of them. So
the scalars `0` for the dots and the crossings and `1` for the units and counits satisfy the
common relations `KacMoody.coreRel` for a matrix `Q` as soon as every `Q a b` has constant term
zero, except for the cubic braid relation on `E_i E_j E_i`, which holds exactly when the
correction `(Q_ij(u, v) - Q_ij(w, v)) / (u - w)` has constant term zero.

The model separates the 2-category with the cubic braid relation and its correction from the
2-categories in which the correction is left out or taken from another entry of the matrix: in
these the identity of `E_i E_j E_i 1_{(0, 0)}` has character one whereas both ways of crossing
the three strands have character zero, as has every 2-morphism through `E_j E_i E_i` or
`E_i E_i E_j`.
-/

namespace PresentedBicategory

open CategoryTheory

/-- The difference of two composites of classes of spans of diagrams is the class of the
difference of the products. -/
theorem cell_comp_cell_sub_cell_comp_cell {X : Type*} {L : Type*} {G : Type*} {k : Type*}
    [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell k L G)}
    {a b : PresentedBicategory k act reg dom cod R} {f g g' : a ⟶ b} {m n m' n' : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1)
    (hn : n ∈ cells k act reg dom cod a.as g.1 f.1)
    (hm' : m' ∈ cells k act reg dom cod a.as f.1 g'.1)
    (hn' : n' ∈ cells k act reg dom cod a.as g'.1 f.1) :
    cell f g m hm ≫ cell g f n hn - cell f g' m' hm' ≫ cell g' f n' hn' =
      cell f f (m * n - m' * n') (sub_mem (mul_mem_cells hm hn) (mul_mem_cells hm' hn')) :=
  rfl

/-- A character vanishes on a difference of two 2-morphisms that factor through 1-morphisms
outside the support. -/
theorem character_comp_sub_comp_eq_zero {X : Type*} {L : Type*} {G : Type*} {k : Type*}
    [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell k L G)} {S : Set X} {val : G → k}
    (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y → Supported act S b x →
      Supported act S b y → charHom act dom cod S val b ρ = 0)
    {a b : PresentedBicategory k act reg dom cod R} {f g g' : a ⟶ b}
    (hg : ¬ Supported act S a.as g.1) (hg' : ¬ Supported act S a.as g'.1)
    (p : f ⟶ g) (q : g ⟶ f) (p' : f ⟶ g') (q' : g' ⟶ f) :
    character hR f f (p ≫ q - p' ≫ q') = 0 := by
  rw [map_sub, character_comp, character_comp, character_eq_zero hR (fun h => hg h.2) p,
    character_eq_zero hR (fun h => hg' h.2) p', zero_mul, zero_mul, sub_zero]

end PresentedBicategory

namespace KacMoody.BraidModel

open PresentedBicategory

/-- The simple roots: the two coordinate vectors of `ℤ × ℤ`. -/
def root : Bool → ℤ × ℤ
  | false => (1, 0)
  | true => (0, 1)

/-- The weights through which `E_i E_j E_i` passes from `(0, 0)`, with `i = false` and
`j = true`. -/
def support : Set (ℤ × ℤ) := {(0, 0), (1, 0), (1, 1), (2, 1)}

variable {k : Type*} [CommRing k] {Ex : Type*}

/-- The scalars of the model: zero for the dots and the crossings, one for the units and the
counits. -/
def val (valEx : Ex → k) : Gen Bool (ℤ × ℤ) Ex → k :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) valEx)))

/-- The base weight of a supported word is one of the four weights of the model. -/
theorem base_eq {b : ℤ × ℤ} {x : List (Letter Bool)} (hx : Supported (act root) support b x) :
    b = (0, 0) ∨ b = (1, 0) ∨ b = (1, 1) ∨ b = (2, 1) := by
  simpa [support] using hx.base_mem

/-- The word `E_i E_j E_i` is supported at `(0, 0)`. -/
theorem supported_three :
    Supported (act root) support (0, 0) [(1, false), (1, true), (1, false)] := by
  simp [act, root, support]

/-- The scalars of the model satisfy the common relations between supported words for a matrix
`Q` whose entries have constant term zero, the cubic braid relation on `E_i E_j E_i` being
required only if its correction has constant term zero. -/
theorem charHom_coreRel (Q : Bool → Bool → MvPolynomial (Fin 2) k)
    (hQ : ∀ a b, KLRAlgebra.evalTwo (Q a b) (1 : k) 0 0 = 0) (valEx : Ex → k)
    (domEx codEx : Ex → List (Letter Bool)) (b : ℤ × ℤ) (x y : List (Letter Bool))
    {ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) Ex)} (hρ : ρ ∈ coreRel k root Q b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y)
    (h3 : x.length = 3 → KLRAlgebra.divDiff (Q false true) (1 : k) 0 0 0 = 0) :
    charHom (act root) (Gen.dom domEx) (Gen.cod codEx) support (val valEx) b ρ = 0 := by
  have hb := base_eq hx
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, -, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · simp [gen, layerVal, Gen.cross, Gen.dot, val, KLRAlgebra.map_evalTwo, hQ]
  · simp [gen, layerVal, Gen.cross, Gen.dot, val]
  · simp [gen, layerVal, Gen.cross, Gen.dot, val]
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [act, root, support] at hx
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [act, root, support] at hx
  · simp [gen, layerVal, Gen.cross, val]
  · have h0 : KLRAlgebra.divDiff (Q i j) (1 : k) 0 0 0 = 0 := by
      rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
      first
      | exact h3 rfl
      | (exfalso; simp [act, root, support] at hx)
    simp [gen, layerVal, Gen.cross, Gen.dot, val, KLRAlgebra.map_divDiff, h0]
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, act, root, support, val]
      at hx hy ⊢
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, act, root, support, val]
      at hx hy ⊢

end KacMoody.BraidModel
