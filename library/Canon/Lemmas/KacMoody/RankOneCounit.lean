/-
Root data of rank one on the integers, and the weights of `sl₂` at which the counit of the
duality of `E` and `F` has no right inverse.
-/
import Canon.Lemmas.KacMoody.RankOne
import Canon.Lemmas.RootSystem.SlTwoDatum
import Canon.LinearAlgebra.RootSystem.RootDatumOfType

/-!
# Rank one: root data on the integers and retractions of the counit

* `Matrix.RootDatumOfType.ofInt a b`: the root datum with one index on the lattices `ℤ`, `ℤ`
  paired by the product, with simple root `a` and simple coroot `b`; its type is the matrix
  with the single entry `b * a`.
* `KacMoody.RankOne.exists_multiplicative`: the two-dimensional representation of `sl₂` gives
  multiplicative linear forms on the 2-morphisms of Rouquier's 2-category.
* `KacMoody.RankOne.not_exists_comp_counit_eq_id`: in Rouquier's 2-category of `sl₂`, the
  counit `ε : E F 1_{-1} → 1_{-1}` has no right inverse.  The two-dimensional representation
  sees it: there `E F` vanishes on the weight `-1`.
* `KacMoody.RankOne.not_exists_comp_counit_eq_id_of_apply_one_eq_zero`: if the integer
  `⟨h, 1⟩` is zero, the counit `ε : E F 1_1 → 1_1` has no right inverse.  The representation
  with the single weight `1`, on which `E` and `F` vanish, sees it.
-/

namespace Matrix.RootDatumOfType

/-- The root datum with one index on the lattices `ℤ` and `ℤ`, paired by the product, whose
simple root is `a` and whose simple coroot is `b`. -/
def ofInt (a b : ℤ) : (Matrix.of fun _ _ : Unit => b * a).RootDatumOfType ℤ ℤ where
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair := RootDatumSl2.isPerfPair_mul_int
  root := fun _ => a
  coroot := fun _ => b
  injective_root := Function.injective_of_subsingleton _
  injective_coroot := Function.injective_of_subsingleton _
  pairing_coroot_root := fun _ _ => rfl

end Matrix.RootDatumOfType

namespace KacMoody.RankOne

open PresentedBicategory CategoryTheory

variable {k : Type*} [CommRing k]

/-- In Rouquier's 2-category of `sl₂`, the counit `ε : E F 1_{-1} → 1_{-1}` has no right
inverse.  The simple root and the pairing with the simple coroot are given up to equality, so
that the statement applies to every presentation of this datum. -/
theorem not_exists_comp_counit_eq_id [Nontrivial k] (Q : Unit → Unit → MvPolynomial (Fin 2) k)
    {α : Unit → ℤ} {h : Unit → ℤ →+ ℤ} (hα : α = root) (hh : h = coroot) :
    ¬ ∃ φ : 𝟙 (mk (-3 + α ()) : A k α h Q) ⟶ Presented.F () (-3) ≫ Presented.E () (-3),
      φ ≫ Presented.counit () (-3) = 𝟙 _ := by
  subst hα hh
  rintro ⟨φ, hφ⟩
  have h1 := congrArg (characterA Q 0 _ _) hφ
  have hc := characterA_comp Q (0 : k) φ (Presented.counit () (-3))
  have hid : characterA Q (0 : k) _ _ (𝟙 (𝟙 (mk (-3 + root ()) : A k root coroot Q))) = 1 :=
    character_id (charHom_A Q 0)
      (show Supported (act root) support (-3 + root ()) [] from Or.inl rfl)
  have hφ0 : characterA Q (0 : k) _ _ φ = 0 := by
    refine character_eq_zero (charHom_A Q 0) (fun hs => ?_) φ
    have h3 := hs.2.2.1
    simp [wordAct, act, root, support] at h3
  exact zero_ne_one ((zero_mul _).symm.trans
    ((congrArg (· * _) hφ0).symm.trans (hc.symm.trans (h1.trans hid))))

/-- For `sl₂`, only the empty word is supported on the single weight `1`, and only at the
weight `1`: every letter leaves it. -/
theorem eq_nil_of_supported_singleton {b : ℤ} {x : List (Letter Unit)}
    (hx : Supported (act root) {(1 : ℤ)} b x) : x = [] ∧ b = 1 := by
  induction x with
  | nil => exact ⟨rfl, hx⟩
  | cons l w ih =>
    exfalso
    obtain ⟨hw, hb⟩ := ih hx.2
    subst hw hb
    have h1 : act root l 1 = 1 := hx.1
    obtain ⟨e, i⟩ := l
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [act, root] at h1

/-- The scalars of the representation of `sl₂` with the single weight `1`, on which `E` and `F`
vanish, satisfy all the relations of Rouquier's 2-category when `⟨h, 1⟩ = 0`: no relation lies
between empty words. -/
theorem charHom_singleton (Q : Unit → Unit → MvPolynomial (Fin 2) k) (h : Unit → ℤ →+ ℤ)
    (hh : h () 1 = 0) (b : ℤ) (x y : List (Letter Unit))
    (ρ : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen h)))
    (hρ : ρ ∈ coreRel k root Q b x y ∪ invRel k root h b x y)
    (_ : ρ ∈ cells k (act root) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      b x y)
    (hx : Supported (act root) {(1 : ℤ)} b x) (hy : Supported (act root) {(1 : ℤ)} b y) :
    charHom (act root) (Gen.dom (invDom h)) (Gen.cod (invCod h)) {(1 : ℤ)}
      (fun _ => (0 : k)) b ρ = 0 := by
  obtain ⟨hx1, hb⟩ := eq_nil_of_supported_singleton hx
  obtain ⟨hy1, -⟩ := eq_nil_of_supported_singleton hy
  subst hx1 hy1 hb
  have h0 : (h () 1).toNat = 0 := by rw [hh]; rfl
  have h0' : (-h () 1).toNat = 0 := by rw [hh]; rfl
  rcases hρ with hc | hi
  · rcases hc with ⟨i, j, h1, -⟩ | ⟨i, j, -, h1, -⟩ | ⟨i, j, -, h1, -⟩ | ⟨i, h1, -⟩ | ⟨i, h1, -⟩ |
      ⟨i, j, l, -, h1, -⟩ | ⟨i, j, h1, -⟩ | ⟨i, h1, -⟩ | ⟨i, h1, -⟩ <;>
    exact absurd h1 (by simp)
  · rcases hi with ⟨i, j, -, h1, -⟩ | ⟨i, j, -, h1, -⟩ | ⟨i, h1, -⟩ | ⟨i, h1, -⟩ |
      ⟨i, n, h1, -⟩ | ⟨i, n, -, h1, -⟩ | ⟨⟨⟩, m, n, -⟩ | ⟨⟨⟩, n, -⟩ | ⟨i, n, h1, -⟩ |
      ⟨i, n, -, h1, -⟩ | ⟨⟨⟩, m, n, -⟩ | ⟨⟨⟩, n, -⟩
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact absurd (lt_of_lt_of_eq n.2 h0) (Nat.not_lt_zero _)
    · exact absurd (lt_of_lt_of_eq n.2 h0) (Nat.not_lt_zero _)
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact absurd (lt_of_lt_of_eq n.2 h0') (Nat.not_lt_zero _)
    · exact absurd (lt_of_lt_of_eq n.2 h0') (Nat.not_lt_zero _)

/-- In Rouquier's 2-category for the simple root `2` of `sl₂` and an additive map `h` with
`⟨h, 1⟩ = 0`, the counit `ε : E F 1_1 → 1_1` has no right inverse: at the weight `1` the map
`ρ` is the crossing `σ` alone, and no copy of `1_1` splits off `E F 1_1`. -/
theorem not_exists_comp_counit_eq_id_of_apply_one_eq_zero [Nontrivial k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) {α : Unit → ℤ} {h : Unit → ℤ →+ ℤ}
    (hα : α = root) (hh : h () 1 = 0) :
    ¬ ∃ φ : 𝟙 (mk (-1 + α ()) : A k α h Q) ⟶ Presented.F () (-1) ≫ Presented.E () (-1),
      φ ≫ Presented.counit () (-1) = 𝟙 _ := by
  subst hα
  rintro ⟨φ, hφ⟩
  have hR := charHom_singleton (k := k) Q h hh
  have h1 := congrArg (character hR _ _) hφ
  have hc := character_comp hR φ (Presented.counit () (-1))
  have hid : character hR _ _ (𝟙 (𝟙 (mk (-1 + root ()) : A k root h Q))) = 1 :=
    character_id hR (show Supported (act root) {(1 : ℤ)} (-1 + root ()) [] from rfl)
  have hφ0 : character hR _ _ φ = 0 :=
    character_eq_zero hR
      (fun hs => List.cons_ne_nil _ _ (eq_nil_of_supported_singleton hs.2).1) φ
  exact zero_ne_one ((zero_mul _).symm.trans
    ((congrArg (· * _) hφ0).symm.trans (hc.symm.trans (h1.trans hid))))

/-- The two-dimensional representation of `sl₂` as a model of Rouquier's 2-category: linear
forms on the 2-morphisms that are multiplicative for vertical composition and send the identity
of `E 1_{-1}` to `1`, the dot on `E 1_{-1}` to `ξ` and the unit `η` at `-1` to `1`.  The simple
root and the pairing with the simple coroot are given up to equality. -/
theorem exists_multiplicative (Q : Unit → Unit → MvPolynomial (Fin 2) k) (ξ : k)
    {α : Unit → ℤ} {h : Unit → ℤ →+ ℤ} (hα : α = root) (hh : h = coroot) :
    ∃ ev : ∀ {a b : A k α h Q} {f g : a ⟶ b}, (f ⟶ g) →ₗ[k] k,
      (∀ {a b : A k α h Q} {f g f' : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ f'),
        ev (η ≫ θ) = ev η * ev θ) ∧
      ev (𝟙 (Presented.E () (-1) : (mk (-1) : A k α h Q) ⟶ mk (-1 + α ()))) = 1 ∧
      ev (Presented.dot () (-1) : (Presented.E () (-1) : (mk (-1) : A k α h Q) ⟶ _) ⟶ _) = ξ ∧
      ev (Presented.unit () (-1) : 𝟙 (mk (-1) : A k α h Q) ⟶ _) = 1 := by
  subst hα hh
  exact ⟨fun {_ _ f g} => characterA Q ξ f g, fun η θ => characterA_comp Q ξ η θ,
    characterA_id_E Q ξ, characterA_dot Q ξ, characterA_unit Q ξ⟩

end KacMoody.RankOne
