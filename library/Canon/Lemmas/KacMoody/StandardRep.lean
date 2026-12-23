/-
The model of Rouquier's 2-category given by the standard representation of `sl₃`.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.KacMoody.TwoColour

/-!
# The standard representation of `sl₃` as a model of Rouquier's 2-category

For `sl₃` (two indices, weights `ℤ × ℤ` in the coordinates of the fundamental weights, simple
roots `(2, -1)` and `(-1, 2)`, simple coroots the two coordinates) the standard representation
has the three weights `ε₁ = (1, 0)`, `ε₂ = (-1, 1)`, `ε₃ = (0, -1)`, each of multiplicity one:
`E_false` carries `ε₂` to `ε₁` and `E_true` carries `ε₃` to `ε₂`. It categorifies to an
assignment of scalars to the generating 2-morphisms between the words whose intermediate weights
all lie among these three: a dot of colour `i` is a scalar `ξ i`, the unit, the counit and the
entries `φ`, `χ` of the inverses are one, and the crossings and the inverses `ψ` of the sideways
crossings are zero, since they never stand between two supported words.

The matrix `Q` has `Q_{false,true}(u, v) = a u + b v` and `Q_{true,false}(u, v) = b u + a v`,
as for a Cartan matrix with `a_ij = -1`. The only supported word with two strands `E` is
`E_false E_true 1_{ε₃}`, and the other order `E_true E_false 1_{ε₃}` is not supported; so the
quadratic relation there says that the polynomial of the relation vanishes on the dots, and
this file checks that the scalars satisfy the defining relations `KacMoody.coreRel` and
`KacMoody.invRel` exactly when `b * ξ true + a * ξ false = 0`; then
`PresentedBicategory.character` applies to Rouquier's 2-category and gives the linear forms
`KacMoody.StandardRep.characterA`, with their values on the identity, the two dots and the
crossing of `E_false E_true 1_{ε₃}`. Unlike the two-colour model, this one sees a polynomial
`Q` that is not constant and distinguishes `Q` from its transpose.
-/

namespace KacMoody.StandardRep

open PresentedBicategory

/-- The simple roots of `sl₃` in the weight lattice `ℤ × ℤ`, in the coordinates of the
fundamental weights. -/
def root : Bool → ℤ × ℤ
  | false => (2, -1)
  | true => (-1, 2)

/-- The simple coroots of `sl₃`: the two coordinates of `ℤ × ℤ`. -/
def coroot : Bool → ℤ × ℤ →+ ℤ
  | false => AddMonoidHom.fst ℤ ℤ
  | true => AddMonoidHom.snd ℤ ℤ

/-- The weights `ε₁ = (1, 0)`, `ε₂ = (-1, 1)`, `ε₃ = (0, -1)` of the standard representation. -/
def support : Set (ℤ × ℤ) := {(1, 0), (-1, 1), (0, -1)}

variable {k : Type*} [CommRing k] {Ex : Type*}

/-- The matrix `Q` of `sl₃` with `Q_{false,true}(u, v) = a u + b v` and
`Q_{true,false}(u, v) = b u + a v`, and zero on the diagonal. -/
noncomputable def Q (a b : k) : Bool → Bool → MvPolynomial (Fin 2) k :=
  fun i j => if i = j then 0 else
    if i then MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1
    else MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1

/-- The scalars of the common generators in the model: a dot of colour `i` is `ξ i`, crossings
are zero, units and counits are one. -/
def val (ξ : Bool → k) (valEx : Ex → k) : Gen Bool (ℤ × ℤ) Ex → k :=
  Sum.elim (fun p => ξ p.1)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) valEx)))

/-- The scalars of the further generators of Rouquier's 2-category in the model: the inverses
`ψ` of the sideways crossings are zero and the entries `φ`, `χ` are one. -/
def valInv : InvGen coroot → k :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 1))

/-- The base weight of a supported word is one of the three weights of the model. -/
theorem base_eq {c : ℤ × ℤ} {x : List (Letter Bool)} (hx : Supported (act root) support c x) :
    c = (1, 0) ∨ c = (-1, 1) ∨ c = (0, -1) := by
  simpa [support] using hx.base_mem

/-- The value of the polynomial `a u + b v`. -/
theorem evalTwo_linear {A : Type*} [Semiring A] [Algebra k A] (a b : k) (e x y : A) :
    KLRAlgebra.evalTwo (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) k) e x y = a • (e * x) + b • (e * y) := by
  rw [KLRAlgebra.evalTwo_add, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul_X_eq_monomial,
    KLRAlgebra.evalTwo_monomial, KLRAlgebra.evalTwo_monomial]
  simp

/-- The scalars of the model satisfy the common relations between supported words. -/
theorem charHom_coreRel (a b : k) (ξ : Bool → k) (hξ : b * ξ true + a * ξ false = 0)
    (valEx : Ex → k) (domEx codEx : Ex → List (Letter Bool)) (c : ℤ × ℤ)
    (x y : List (Letter Bool))
    {ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) Ex)} (hρ : ρ ∈ coreRel k root (Q a b) c x y)
    (hx : Supported (act root) support c x) (hy : Supported (act root) support c y) :
    charHom (act root) (Gen.dom domEx) (Gen.cod codEx) support (val ξ valEx) c ρ = 0 := by
  have hc := base_eq hx
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, -, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · rcases hc with rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.cross, Gen.dot, act, root, support, val, Q,
      evalTwo_linear, hξ] at hx hy ⊢
  · rcases hc with rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [act, root, support] at hx hy
  · rcases hc with rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [act, root, support] at hx hy
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    simp [act, root, support] at hx
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    simp [act, root, support] at hx
  · rcases hc with rfl | rfl | rfl <;> cases i <;> cases j <;> cases l <;>
    simp [act, root, support] at hx
  · rcases hc with rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [act, root, support] at hx
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, act, root, support, val]
      at hx hy ⊢
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, act, root, support, val]
      at hx hy ⊢

/-- A sum over the indices below `⟨h_i, λ⟩ = 1` has one term. -/
theorem sum_coroot_one {M : Type*} [AddCommMonoid M] (i : Bool) (lam : ℤ × ℤ)
    (hd : coroot i lam = 1) (f : Fin (coroot i lam).toNat → M) :
    ∑ n, f n = f ⟨0, by rw [hd]; exact Nat.one_pos⟩ :=
  TwoColour.sum_toNat_one _ hd f

/-- A sum over the indices below `-⟨h_i, λ⟩ = 1` has one term. -/
theorem sum_neg_coroot_one {M : Type*} [AddCommMonoid M] (i : Bool) (lam : ℤ × ℤ)
    (hd : -coroot i lam = 1) (f : Fin (-coroot i lam).toNat → M) :
    ∑ n, f n = f ⟨0, by rw [hd]; exact Nat.one_pos⟩ :=
  TwoColour.sum_toNat_one _ hd f

/-- The only index below `⟨h_i, λ⟩ = 1` is zero. -/
theorem eq_zero_coroot_one (i : Bool) (lam : ℤ × ℤ) (hd : coroot i lam = 1)
    (n : Fin (coroot i lam).toNat) : n = ⟨0, by rw [hd]; exact Nat.one_pos⟩ :=
  TwoColour.eq_zero_toNat_one _ hd n

/-- The only index below `-⟨h_i, λ⟩ = 1` is zero. -/
theorem eq_zero_neg_coroot_one (i : Bool) (lam : ℤ × ℤ) (hd : -coroot i lam = 1)
    (n : Fin (-coroot i lam).toNat) : n = ⟨0, by rw [hd]; exact Nat.one_pos⟩ :=
  TwoColour.eq_zero_toNat_one _ hd n

/-- The scalars of the model satisfy the relations that invert the maps `σ` and `ρ` between
supported words. -/
theorem charHom_invRel (ξ : Bool → k) (c : ℤ × ℤ) (x y : List (Letter Bool))
    {ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (InvGen coroot))}
    (hρ : ρ ∈ invRel k root coroot c x y)
    (hx : Supported (act root) support c x) (hy : Supported (act root) support c y) :
    charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
      (val ξ valInv) c ρ = 0 := by
  have hc := base_eq hx
  rcases hρ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  · rcases hc with rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [act, root, support] at hij hx
  · rcases hc with rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [act, root, support] at hij hx
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | simp [act, root, support] at hx; done
    | (first
        | rw [sum_coroot_one false (1, 0) rfl]
        | rw [sum_coroot_one true (-1, 1) rfl]
       simp [sigma, psi, phi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot,
         Gen.cross, Gen.extra, invDom, invCod, act, root, support, val, valInv])
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | simp [act, root, support] at hx; done
    | (first
        | rw [sum_neg_coroot_one false (-1, 1) rfl]
        | rw [sum_neg_coroot_one true (0, -1) rfl]
       simp [sigma, psi, chi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot,
         Gen.cross, Gen.extra, invDom, invCod, act, root, support, val, valInv])
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | simp [act, root, support] at hx
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | simp [act, root, support] at hy
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | exact absurd ((eq_zero_coroot_one _ _ rfl m).trans (eq_zero_coroot_one _ _ rfl n).symm) hmn
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | (rw [eq_zero_coroot_one _ _ rfl n]
       simp [phi, gen, layerVal, Gen.dom, Gen.cod, Gen.counit, Gen.dot,
         Gen.extra, invDom, invCod, act, root, support, val, valInv])
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | simp [act, root, support] at hx
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | simp [act, root, support] at hy
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | exact absurd ((eq_zero_neg_coroot_one _ _ rfl m).trans
        (eq_zero_neg_coroot_one _ _ rfl n).symm) hmn
  · rcases hc with rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | (rw [eq_zero_neg_coroot_one _ _ rfl n]
       simp [chi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.dot,
         Gen.extra, invDom, invCod, act, root, support, val, valInv])

/-- The scalars of the model satisfy all the relations of Rouquier's 2-category between
supported words. -/
theorem charHom_A (a b : k) (ξ : Bool → k) (hξ : b * ξ true + a * ξ false = 0) (c : ℤ × ℤ)
    (x y : List (Letter Bool))
    (ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (InvGen coroot)))
    (hρ : ρ ∈ coreRel k root (Q a b) c x y ∪ invRel k root coroot c x y)
    (_ : ρ ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
      (Gen.cod (invCod coroot)) c x y)
    (hx : Supported (act root) support c x) (hy : Supported (act root) support c y) :
    charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
      (val ξ valInv) c ρ = 0 :=
  hρ.elim (fun h => charHom_coreRel a b ξ hξ _ _ _ c x y h hx hy)
    (fun h => charHom_invRel ξ c x y h hx hy)

/-- The word `E_false E_true` is supported at the weight `(0, -1)`. -/
theorem supported_EE : Supported (act root) support (0, -1) [(1, false), (1, true)] := by
  simp [wordAct, act, root, support]

section Character

open CategoryTheory Bicategory

variable (a b : k) (ξ : Bool → k) (hξ : b * ξ true + a * ξ false = 0)

/-- The linear forms on the 2-morphisms of Rouquier's 2-category of `sl₃` given by the standard
representation. -/
noncomputable def characterA {x y : A k root coroot (Q a b)} (f g : x ⟶ y) : (f ⟶ g) →ₗ[k] k :=
  character (charHom_A a b ξ hξ) f g

/-- The forms `characterA` are multiplicative for vertical composition. -/
theorem characterA_comp {x y : A k root coroot (Q a b)} {f g h : x ⟶ y} (η : f ⟶ g)
    (θ : g ⟶ h) :
    characterA a b ξ hξ f h (η ≫ θ) = characterA a b ξ hξ f g η * characterA a b ξ hξ g h θ :=
  character_comp (charHom_A a b ξ hξ) η θ

/-- The form `characterA` sends the identity of `E_false E_true 1_{(0, -1)}` to `1`. -/
theorem characterA_id_EE :
    characterA a b ξ hξ _ _ (𝟙 (A.E k root coroot (Q a b) true (0, -1) ((0, -1) + root true) rfl ≫
      A.E k root coroot (Q a b) false ((0, -1) + root true) ((0, -1) + root true + root false)
        rfl)) = 1 :=
  character_id (charHom_A a b ξ hξ) supported_EE

/-- The form `characterA` sends the dot on the strand `E_true` of `E_false E_true 1_{(0, -1)}`
to `ξ true`. -/
theorem characterA_dot_whiskerRight :
    characterA a b ξ hξ _ _ (A.dot k root coroot (Q a b) true (0, -1) ▷
      A.E k root coroot (Q a b) false ((0, -1) + root true) ((0, -1) + root true + root false)
        rfl) = ξ true := by
  rw [A.dot_eq_cell]
  erw [cell_whiskerRight]
  refine (character_cell (charHom_A a b ξ hξ) ?_ ?_ _).trans ?_
  · exact supported_EE
  · exact supported_EE
  · simp [A.obj, A.E, PresentedBicategory.as, PresentedBicategory.mk, homMk, wordAct, gen,
      layerVal, Gen.dom, Gen.cod, Gen.dot, act, root, support, val]

/-- The form `characterA` sends the dot on the strand `E_false` of `E_false E_true 1_{(0, -1)}`
to `ξ false`. -/
theorem characterA_whiskerLeft_dot :
    characterA a b ξ hξ _ _ (A.E k root coroot (Q a b) true (0, -1) ((0, -1) + root true) rfl ◁
      A.dot k root coroot (Q a b) false ((0, -1) + root true)) = ξ false := by
  rw [A.dot_eq_cell]
  erw [whiskerLeft_cell]
  refine (character_cell (charHom_A a b ξ hξ) ?_ ?_ _).trans ?_
  · exact supported_EE
  · exact supported_EE
  · simp [A.obj, A.E, PresentedBicategory.as, PresentedBicategory.mk, homMk, wordAct, gen,
      layerVal, Gen.dom, Gen.cod, Gen.dot, act, root, support, val]

/-- The form `characterA` sends the crossing from `E_false E_true 1_{(0, -1)}` to
`E_true E_false 1_{(0, -1)}` to `0`: the weight `(2, -2)` is not a weight of the standard
representation. -/
theorem characterA_cross :
    characterA a b ξ hξ _ _ (A.cross k root coroot (Q a b) false true (0, -1)) = 0 := by
  refine character_eq_zero (charHom_A a b ξ hξ) (fun hs => ?_) _
  have h2 := hs.2
  erw [PresentedBicategory.comp_val, PresentedBicategory.eqToHom_val] at h2
  have h3 : Supported (act root) support (0, -1) [(1, true), (1, false)] := h2
  simp [wordAct, act, root, support] at h3

end Character

end KacMoody.StandardRep
