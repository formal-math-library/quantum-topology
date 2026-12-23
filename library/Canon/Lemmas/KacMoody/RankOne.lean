/-
The rank-one models of the Kac–Moody 2-categories: the two-dimensional representation of `sl₂`.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedCharacter
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

/-!
# The rank-one model of the Kac–Moody 2-categories

For `sl₂` (one index, weights `ℤ`, simple root `2`, simple coroot the identity) the
two-dimensional representation has the weights `-1` and `1`, each of multiplicity one. It
categorifies to an assignment of scalars to the generating 2-morphisms between the words whose
intermediate weights all lie in `{-1, 1}`: a dot is an arbitrary scalar `ξ`, a crossing is zero
(the word `E E` is never supported), the unit and counit of the first duality are one, and those
of the second duality are `c₀` and `c₀⁻¹`. This file checks that these scalars satisfy the
defining relations `KacMoody.coreRel`, `KacMoody.extendedRel` and `KacMoody.invRel`, so that
`PresentedBicategory.character` applies to both 2-categories.
-/

namespace KacMoody.RankOne

open PresentedBicategory

/-- The simple root of `sl₂` in the weight lattice `ℤ`. -/
def root : Unit → ℤ := fun _ => 2

/-- The simple coroot of `sl₂`: the identity of `ℤ`. -/
def coroot : Unit → ℤ →+ ℤ := fun _ => AddMonoidHom.id ℤ

/-- The weights of the two-dimensional representation of `sl₂`. -/
def support : Set ℤ := {-1, 1}

variable {k : Type*} [CommRing k] {Ex : Type*}

/-- The scalars of the common generators in the rank-one model: a dot is `ξ`, a crossing is
zero, units and counits are one. -/
def val (ξ : k) (valEx : Ex → k) : Gen Unit ℤ Ex → k :=
  Sum.elim (fun _ => ξ)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) valEx)))

/-- The base weight of a supported word is `-1` or `1`. -/
theorem base_eq {b : ℤ} {x : List (Letter Unit)} (hx : Supported (act root) support b x) :
    b = -1 ∨ b = 1 := by
  simpa [support] using hx.base_mem

/-- The scalars of the rank-one model satisfy the common relations between supported words. -/
theorem charHom_coreRel (ξ : k) (valEx : Ex → k) (domEx codEx : Ex → List (Letter Unit))
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (b : ℤ) (x y : List (Letter Unit))
    {ρ : PreCell k (Letter Unit) (Gen Unit ℤ Ex)} (hρ : ρ ∈ coreRel k root Q b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom domEx) (Gen.cod codEx) support (val ξ valEx) b ρ = 0 := by
  have hb := base_eq hx
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, -, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ <;>
  rcases hb with rfl | rfl <;>
  simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, act, root, support, val] at hx hy ⊢

/-- The scalars of the units and counits of the second duality in the rank-one model: the
unit is `c₀` and the counit is its inverse. -/
def valLeft (c₀ : kˣ) : LeftGen Unit ℤ → k :=
  Sum.elim (fun _ => (c₀ : k)) (fun _ => ((c₀⁻¹ : kˣ) : k))

/-- The scalars of the rank-one model satisfy the relations of the 2-category of Khovanov and
Lauda between supported words. -/
theorem charHom_extendedRel (c₀ : kˣ) (ξ : k) (b : ℤ)
    (x y : List (Letter Unit)) {ρ : PreCell k (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ))}
    (hρ : ρ ∈ extendedRel k root coroot (fun _ _ => c₀) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ (valLeft c₀)) b ρ =
      0 := by
  have hb := base_eq hx
  rcases hρ with ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩
  · rcases hb with rfl | rfl <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod,
      act, root, support, val, valLeft] at hx hy ⊢
  · rcases hb with rfl | rfl <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod,
      act, root, support, val, valLeft] at hx hy ⊢
  · rcases hb with rfl | rfl <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.lunit, Gen.lcounit,
      Gen.extra, leftDom, leftCod, act, root, support, val, valLeft] at hx hy ⊢
    linear_combination (-ξ) * c₀.mul_inv
  · rcases hb with rfl | rfl <;>
    simp [act, root, support] at hx hy ⊢
  · have hc : ∀ z : ℤ, coroot i z = z := fun _ => rfl
    rw [hc] at hm
    rcases hb with rfl | rfl <;> omega
  · have hc : ∀ z : ℤ, coroot i z = z := fun _ => rfl
    rw [hc] at hm
    rcases hb with rfl | rfl
    · omega
    · obtain rfl : m = 0 := by omega
      simp [bubbleCW, gen, layerVal, Gen.dom, Gen.cod, Gen.counit, Gen.dot, Gen.lunit,
        Gen.extra, leftDom, leftCod, act, root, support, val, valLeft]
  · have hc : ∀ z : ℤ, coroot i z = z := fun _ => rfl
    rw [hc] at hm
    rcases hb with rfl | rfl <;> omega
  · have hc : ∀ z : ℤ, coroot i z = z := fun _ => rfl
    rw [hc] at hm
    rcases hb with rfl | rfl
    · obtain rfl : m = 0 := by omega
      simp [bubbleCCW, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.dot,
        Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft]
    · omega
  · exact absurd rfl hij
  · exact absurd rfl hij
  · have hc : ∀ z : ℤ, coroot i z = z := fun _ => rfl
    rcases hb with rfl | rfl
    · simp [hc, cwBubble, bubbleCCW, invSeries, Finset.sum_range_succ, whisk_ι, gen, layerVal,
        Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.cross, Gen.lunit, Gen.lcounit,
        Gen.extra, leftDom, leftCod, act, root, support, val, valLeft]
      linear_combination (-(c₀ : k) * ξ) * c₀.mul_inv
    · simp [act, root, support] at hx
  · have hc : ∀ z : ℤ, coroot i z = z := fun _ => rfl
    rcases hb with rfl | rfl
    · simp [hc, ccwBubble, bubbleCW, invSeries, Finset.sum_range_succ, whisk_ι, gen, layerVal,
        Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.cross, Gen.lunit, Gen.lcounit,
        Gen.extra, leftDom, leftCod, act, root, support, val, valLeft]
    · simp [act, root, support] at hx
  · have hc : ∀ z : ℤ, coroot i z = z := fun _ => rfl
    rcases hb with rfl | rfl
    · simp [act, root, support] at hx
    · simp [hc, ccwBubble, bubbleCW, invSeries, gen, layerVal,
        sigma, sigma', Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.cross, Gen.lunit,
        Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft]
  · have hc : ∀ z : ℤ, coroot i z = z := fun _ => rfl
    rcases hb with rfl | rfl
    · simp [hc, cwBubble, bubbleCCW, invSeries, gen, layerVal,
        sigma, sigma', Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.cross, Gen.lunit,
        Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft]
    · simp [act, root, support] at hx

/-- The scalars of the further generators of Rouquier's 2-category in the rank-one model: the
inverse `ψ` of the sideways crossing is zero, and the entries `φ`, `χ` are one. -/
def valInv : InvGen coroot → k :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 1))

/-- A sum over the indices below `⟨h, 1⟩ = 1` has one term. -/
theorem sum_coroot_one {M : Type*} [AddCommMonoid M] (i : Unit)
    (f : Fin (coroot i (1 : ℤ)).toNat → M) : ∑ n, f n = f ⟨0, Nat.one_pos⟩ :=
  Fin.sum_univ_one f

/-- A sum over the indices below `-⟨h, -1⟩ = 1` has one term. -/
theorem sum_neg_coroot_neg_one {M : Type*} [AddCommMonoid M] (i : Unit)
    (f : Fin (-coroot i (-1 : ℤ)).toNat → M) : ∑ n, f n = f ⟨0, Nat.one_pos⟩ :=
  Fin.sum_univ_one f

/-- The only index below `⟨h, 1⟩ = 1` is zero. -/
theorem eq_zero_coroot_one (i : Unit) (n : Fin (coroot i (1 : ℤ)).toNat) :
    n = ⟨0, Nat.one_pos⟩ :=
  Subsingleton.elim (α := Fin 1) _ _

/-- The only index below `-⟨h, -1⟩ = 1` is zero. -/
theorem eq_zero_neg_coroot_neg_one (i : Unit) (n : Fin (-coroot i (-1 : ℤ)).toNat) :
    n = ⟨0, Nat.one_pos⟩ :=
  Subsingleton.elim (α := Fin 1) _ _

/-- The scalars of the rank-one model satisfy the relations that invert the maps `σ` and `ρ`
between supported words. -/
theorem charHom_invRel (ξ : k) (b : ℤ) (x y : List (Letter Unit))
    {ρ : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen coroot))}
    (hρ : ρ ∈ invRel k root coroot b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
      (val ξ valInv) b ρ = 0 := by
  have hb := base_eq hx
  rcases hρ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  · exact absurd rfl hij
  · exact absurd rfl hij
  · rcases hb with rfl | rfl
    · simp [act, root, support] at hx
    · rw [sum_coroot_one]
      simp [sigma, psi, phi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot,
        Gen.cross, Gen.extra, invDom, invCod, act, root, support, val, valInv]
  · rcases hb with rfl | rfl
    · rw [sum_neg_coroot_neg_one]
      simp [sigma, psi, chi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot,
        Gen.cross, Gen.extra, invDom, invCod, act, root, support, val, valInv]
    · simp [act, root, support] at hx
  · rcases hb with rfl | rfl
    · exact (Nat.not_lt_zero _ n.2).elim
    · simp [act, root, support] at hx
  · rcases hb with rfl | rfl
    · exact (Nat.not_lt_zero _ n.2).elim
    · simp [act, root, support] at hy
  · rcases hb with rfl | rfl
    · exact (Nat.not_lt_zero _ n.2).elim
    · exact absurd ((eq_zero_coroot_one i m).trans (eq_zero_coroot_one i n).symm) hmn
  · rcases hb with rfl | rfl
    · exact (Nat.not_lt_zero _ n.2).elim
    · rw [eq_zero_coroot_one i n]
      simp [phi, gen, layerVal, Gen.dom, Gen.cod, Gen.counit, Gen.dot,
        Gen.extra, invDom, invCod, act, root, support, val, valInv]
  · rcases hb with rfl | rfl
    · simp [act, root, support] at hx
    · exact (Nat.not_lt_zero _ n.2).elim
  · rcases hb with rfl | rfl
    · simp [act, root, support] at hy
    · exact (Nat.not_lt_zero _ n.2).elim
  · rcases hb with rfl | rfl
    · exact absurd ((eq_zero_neg_coroot_neg_one i m).trans
        (eq_zero_neg_coroot_neg_one i n).symm) hmn
    · exact (Nat.not_lt_zero _ n.2).elim
  · rcases hb with rfl | rfl
    · rw [eq_zero_neg_coroot_neg_one i n]
      simp [chi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.dot,
        Gen.extra, invDom, invCod, act, root, support, val, valInv]
    · exact (Nat.not_lt_zero _ n.2).elim

/-- The scalars of the rank-one model satisfy all the relations of the 2-category of Khovanov
and Lauda between supported words. -/
theorem charHom_U (Q : Unit → Unit → MvPolynomial (Fin 2) k) (c₀ : kˣ) (ξ : k) (b : ℤ)
    (x y : List (Letter Unit)) (ρ : PreCell k (Letter Unit) (Gen Unit ℤ (LeftGen Unit ℤ)))
    (hρ : ρ ∈ coreRel k root Q b x y ∪ extendedRel k root coroot (fun _ _ => c₀) b x y)
    (_ : ρ ∈ cells k (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ (valLeft c₀)) b ρ =
      0 :=
  hρ.elim (fun h => charHom_coreRel ξ _ _ _ _ b x y h hx hy)
    (fun h => charHom_extendedRel c₀ ξ b x y h hx hy)

/-- The scalars of the rank-one model satisfy all the relations of Rouquier's 2-category between
supported words. -/
theorem charHom_A (Q : Unit → Unit → MvPolynomial (Fin 2) k) (ξ : k) (b : ℤ)
    (x y : List (Letter Unit)) (ρ : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen coroot)))
    (hρ : ρ ∈ coreRel k root Q b x y ∪ invRel k root coroot b x y)
    (_ : ρ ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
      (Gen.cod (invCod coroot)) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
      (val ξ valInv) b ρ = 0 :=
  hρ.elim (fun h => charHom_coreRel ξ _ _ _ _ b x y h hx hy)
    (fun h => charHom_invRel ξ b x y h hx hy)

/-- The word `E` is supported at the weight `-1`. -/
theorem supported_E : Supported (act root) support (-1 : ℤ) [(1, ())] :=
  ⟨Or.inr rfl, Or.inl rfl⟩

/-- The word `E F` is supported at the weight `1`. -/
theorem supported_EF : Supported (act root) support (1 : ℤ) [(1, ()), (-1, ())] :=
  ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl⟩

/-- The word `F E` is supported at the weight `-1`. -/
theorem supported_FE : Supported (act root) support (-1 : ℤ) [(-1, ()), (1, ())] :=
  ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩

section CharacterU

open CategoryTheory

variable (Q : Unit → Unit → MvPolynomial (Fin 2) k) (c₀ : kˣ) (ξ : k)

/-- The linear forms on the 2-morphisms of the 2-category of Khovanov and Lauda of `sl₂` given
by the two-dimensional representation. -/
noncomputable def characterU {a b : U k root coroot Q fun _ _ => c₀} (f g : a ⟶ b) :
    (f ⟶ g) →ₗ[k] k :=
  character (charHom_U Q c₀ ξ) f g

/-- The forms `characterU` are multiplicative for vertical composition. -/
theorem characterU_comp {a b : U k root coroot Q fun _ _ => c₀} {f g h : a ⟶ b} (η : f ⟶ g)
    (θ : g ⟶ h) :
    characterU Q c₀ ξ f h (η ≫ θ) = characterU Q c₀ ξ f g η * characterU Q c₀ ξ g h θ :=
  character_comp (charHom_U Q c₀ ξ) η θ

/-- The form `characterU` sends the identity of `E 1_{-1}` to `1`. -/
theorem characterU_id_E :
    characterU Q c₀ ξ _ _ (𝟙 (U.E k root coroot Q (fun _ _ => c₀) () (-1) (-1 + root ()) rfl)) = 1
        :=
  character_id (charHom_U Q c₀ ξ) supported_E

/-- The form `characterU` sends the dot on `E 1_{-1}` to `ξ`. -/
theorem characterU_dot :
    characterU Q c₀ ξ _ _ (U.dot k root coroot Q (fun _ _ => c₀) () (-1)) = ξ := by
  rw [U.dot_eq_cell]
  refine (character_cell (charHom_U Q c₀ ξ) ?_ ?_ _).trans ?_
  · exact supported_E
  · exact supported_E
  · simp [U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod,
      Gen.dot, act, root, support, val]

/-- The form `characterU` sends the unit `η` at `-1` to `1`. -/
theorem characterU_unit :
    characterU Q c₀ ξ _ _ (U.unit k root coroot Q (fun _ _ => c₀) () (-1)) = 1 := by
  rw [U.unit_eq_cell]
  refine (character_cell (charHom_U Q c₀ ξ) ?_ ?_ _).trans ?_
  · exact Or.inl rfl
  · exact supported_FE
  · simp [U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod,
      Gen.unit, act, root, support, val]

/-- The form `characterU` sends the counit `ε` at `1` to `1`. -/
theorem characterU_counit :
    characterU Q c₀ ξ _ _ (U.counit k root coroot Q (fun _ _ => c₀) () 1) = 1 := by
  rw [U.counit_eq_cell]
  refine (character_cell (charHom_U Q c₀ ξ) ?_ ?_ _).trans ?_
  · exact supported_EF
  · exact Or.inr rfl
  · simp [U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod,
      Gen.counit, act, root, support, val]

/-- The form `characterU` sends the unit `η'` at `1` to `c₀`. -/
theorem characterU_lunit :
    characterU Q c₀ ξ _ _ (U.lunit k root coroot Q (fun _ _ => c₀) () 1) = c₀ := by
  rw [U.lunit_eq_cell]
  refine (character_cell (charHom_U Q c₀ ξ) ?_ ?_ _).trans ?_
  · exact Or.inr rfl
  · exact supported_EF
  · simp [U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod,
      Gen.lunit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft]

/-- The form `characterU` sends the counit `ε'` at `-1` to the inverse of `c₀`. -/
theorem characterU_lcounit :
    characterU Q c₀ ξ _ _ (U.lcounit k root coroot Q (fun _ _ => c₀) () (-1)) =
      ((c₀⁻¹ : kˣ) : k) := by
  rw [U.lcounit_eq_cell]
  refine (character_cell (charHom_U Q c₀ ξ) ?_ ?_ _).trans ?_
  · exact supported_FE
  · exact Or.inl rfl
  · simp [U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod,
      Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft]

/-- The linear forms on the 2-morphisms of Rouquier's 2-category of `sl₂` given by the
two-dimensional representation. -/
noncomputable def characterA {a b : A k root coroot Q} (f g : a ⟶ b) : (f ⟶ g) →ₗ[k] k :=
  character (charHom_A Q ξ) f g

/-- The forms `characterA` are multiplicative for vertical composition. -/
theorem characterA_comp {a b : A k root coroot Q} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    characterA Q ξ f h (η ≫ θ) = characterA Q ξ f g η * characterA Q ξ g h θ :=
  character_comp (charHom_A Q ξ) η θ

/-- The form `characterA` sends the identity of `E 1_{-1}` to `1`. -/
theorem characterA_id_E : characterA Q ξ _ _ (𝟙 (A.E k root coroot Q () (-1) (-1 + root ()) rfl)) =
    1 :=
  character_id (charHom_A Q ξ) supported_E

/-- The form `characterA` sends the dot on `E 1_{-1}` to `ξ`. -/
theorem characterA_dot : characterA Q ξ _ _ (A.dot k root coroot Q () (-1)) = ξ := by
  rw [A.dot_eq_cell]
  refine (character_cell (charHom_A Q ξ) ?_ ?_ _).trans ?_
  · exact supported_E
  · exact supported_E
  · simp [A.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod,
      Gen.dot, act, root, support, val]

/-- The form `characterA` sends the unit `η` at `-1` to `1`. -/
theorem characterA_unit : characterA Q ξ _ _ (A.unit k root coroot Q () (-1)) = 1 := by
  rw [A.unit_eq_cell]
  refine (character_cell (charHom_A Q ξ) ?_ ?_ _).trans ?_
  · exact Or.inl rfl
  · exact supported_FE
  · simp [A.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod,
      Gen.unit, act, root, support, val]

/-- The form `characterA` sends the counit `ε` at `1` to `1`. -/
theorem characterA_counit : characterA Q ξ _ _ (A.counit k root coroot Q () 1) = 1 := by
  rw [A.counit_eq_cell]
  refine (character_cell (charHom_A Q ξ) ?_ ?_ _).trans ?_
  · exact supported_EF
  · exact Or.inr rfl
  · simp [A.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom, Gen.cod,
      Gen.counit, act, root, support, val]

end CharacterU

end KacMoody.RankOne
