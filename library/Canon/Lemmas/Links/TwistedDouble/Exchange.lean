/-
Half-braidings of graded vector spaces in coordinates.
-/
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.VecG
import Canon.Lemmas.TwistedQuantumDouble.Cocycle

/-!
# Half-braidings of twisted graded vector spaces in coordinates

An object `X` of the Drinfeld centre of `VecG k ω` has a finite homogeneous basis, and its
half-braiding with the one-dimensional object of degree `g` is a matrix in this basis, the exchange
matrix `exchange X g`. This file shows that the exchange matrices determine the half-braiding, how
they depend on `g` and on `X`, and which families of matrices are exchange matrices.

* `halfBraiding_apply`: the half-braiding with any object has the entries of exchange matrices.
* `exchange_eq_zero`: the entry at `(i, j)` vanishes unless `deg i * g = g * deg j`.
* `exchange_mul`, `theta_mul_exchange`: the exchange matrices of `g`, `h` and `g * h`.
* `exchange_mul_mat`, `homOfCommute`: morphisms of the centre are the degree-preserving matrices
  that commute with exchange matrices.
* `exchange_tensor`, `exchange_tensor_gamma`, `exchange_unit`: the exchange matrices of a tensor
  product and of the unit.
* `halfBraidingOfExchange`: the half-braiding with given exchange matrices.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- A 3-cocycle as a function on triples, the form in which the twisted quantum double takes it. -/
abbrev onTriples (ω : mulCocycles₃ G kˣ) : G × G × G → kˣ :=
  fun p => ω.1 p.1 p.2.1 p.2.2

/-- The graded vector space that underlies an object of the Drinfeld centre. -/
abbrev space (X : DrinfeldCenter (VecG k ω)) : VecG k ω := (DrinfeldCenter.forget _).obj X

/-- The *exchange matrix* of an object `X` of the Drinfeld centre at `g`: the matrix of its
half-braiding `X ⊗ δ_g ⟶ δ_g ⊗ X` with the one-dimensional object of degree `g`, in the basis
of `X`. -/
def exchange (X : DrinfeldCenter (VecG k ω)) (g : G) : Matrix (space X).ι (space X).ι k :=
  Matrix.of fun i j =>
    VecG.mat (DrinfeldCenter.halfBraiding X (VecG.single k ω g)).hom (i, PUnit.unit)
      (PUnit.unit, j)

/-- The matrix of the inverse half-braiding `δ_g ⊗ X ⟶ X ⊗ δ_g`, in the basis of `X`. -/
def exchangeInv (X : DrinfeldCenter (VecG k ω)) (g : G) : Matrix (space X).ι (space X).ι k :=
  Matrix.of fun i j =>
    VecG.mat (DrinfeldCenter.halfBraiding X (VecG.single k ω g)).inv (PUnit.unit, i)
      (j, PUnit.unit)

/-! ### The half-braiding with any object -/

/-- The inclusion of the line of a basis vector. -/
def lineIncl (U : VecG k ω) (u : U.ι) : VecG.single k ω (U.deg u) ⟶ U :=
  VecG.ofMat (Matrix.of fun _ u' => if u = u' then 1 else 0) (by
    intro _ u' h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl)

/-- A sum of products whose first factors vanish outside one index. -/
theorem sum_eq_of_left {κ : Type} [Fintype κ] [DecidableEq κ] {A B : κ → k} {p : κ} {c : k}
    (h : ∀ q, A q = if q = p then c else 0) : ∑ q, A q * B q = c * B p := by
  simp [h]

/-- A sum of products whose second factors vanish outside one index. -/
theorem sum_eq_of_right {κ : Type} [Fintype κ] [DecidableEq κ] {A B : κ → k} {p : κ} {c : k}
    (h : ∀ q, B q = if q = p then c else 0) : ∑ q, A q * B q = A p * c := by
  simp [h]

/-- The half-braiding of `X` with `U` sends `i ⊗ u` to the combination of the `u ⊗ j` given by the
exchange matrix of `X` at the degree of `u`. -/
theorem halfBraiding_apply (X : DrinfeldCenter (VecG k ω)) (U : VecG k ω) (i : (space X).ι)
    (u u' : U.ι) (j : (space X).ι) :
    VecG.mat (DrinfeldCenter.halfBraiding X U).hom (i, u) (u', j) =
      if u = u' then exchange X (U.deg u) i j else 0 := by
  have h : VecG.mat (space X ◁ lineIncl U u ≫ (DrinfeldCenter.halfBraiding X U).hom)
        (i, PUnit.unit) (u', j) =
      VecG.mat ((DrinfeldCenter.halfBraiding X (VecG.single k ω (U.deg u))).hom ≫
        lineIncl U u ▷ space X) (i, PUnit.unit) (u', j) := by
    rw [DrinfeldCenter.halfBraiding_naturality]
  rw [VecG.mat_comp_apply, VecG.mat_comp_apply] at h
  have e₁ : ∀ p : (space X ⊗ U).ι,
      VecG.mat (space X ◁ lineIncl U u) (i, PUnit.unit) p = if p = (i, u) then 1 else 0 := by
    rintro ⟨i', u''⟩
    rw [VecG.mat_whiskerLeft]
    change (if i = i' then (if u = u'' then (1 : k) else 0) else 0) =
      if ((i', u'') : (space X).ι × U.ι) = (i, u) then 1 else 0
    simp only [Prod.mk.injEq, ite_and, eq_comm]
  have e₂ : ∀ q : (VecG.single k ω (U.deg u) ⊗ space X).ι,
      VecG.mat (lineIncl U u ▷ space X) q (u', j) =
        if q = (PUnit.unit, j) then (if u = u' then 1 else 0) else 0 := by
    rintro ⟨⟨⟩, j'⟩
    rw [VecG.mat_whiskerRight]
    change (if j' = j then (if u = u' then (1 : k) else 0) else 0) =
      if ((PUnit.unit, j') : PUnit × (space X).ι) = (PUnit.unit, j) then _ else _
    simp only [Prod.mk.injEq, true_and]
  refine (one_mul _).symm.trans
    ((sum_eq_of_left e₁).symm.trans (h.trans ((sum_eq_of_right e₂).trans ?_)))
  rw [mul_ite, mul_one, mul_zero]
  rfl

/-- The entry of an exchange matrix at `(i, j)` vanishes unless `j` has the degree of `i`
conjugated. -/
theorem exchange_eq_zero (X : DrinfeldCenter (VecG k ω)) {g : G} {i j : (space X).ι}
    (h : (space X).deg i * g ≠ g * (space X).deg j) : exchange X g i j = 0 :=
  VecG.mat_eq_zero (DrinfeldCenter.halfBraiding X (VecG.single k ω g)).hom h

/-- Two objects of the centre with the same graded space and the same exchange matrices have the
same half-braiding. -/
theorem halfBraiding_ext {X : VecG k ω} {b b' : HalfBraiding X}
    (h : ∀ g, exchange (DrinfeldCenter.mk X b) g = exchange (DrinfeldCenter.mk X b') g) :
    b = b' := by
  have hβ : b.β = b'.β := by
    funext U
    refine Iso.ext (VecG.hom_ext ?_)
    rintro ⟨i, u⟩ ⟨u', j⟩
    refine (halfBraiding_apply (DrinfeldCenter.mk X b) U i u u' j).trans
      (Eq.trans ?_ (halfBraiding_apply (DrinfeldCenter.mk X b') U i u u' j).symm)
    rw [h]
  cases b
  cases b'
  cases hβ
  rfl

/-! ### Products in the group -/

/-- The exchange matrix at a product, with the scalars of the associators. -/
theorem exchange_mul (X : DrinfeldCenter (VecG k ω)) (g h : G) (i l : (space X).ι) :
    exchange X (g * h) i l =
      ∑ j, (((ω.1 ((space X).deg i) g h)⁻¹ : kˣ) : k) * (exchange X g i j *
        ((ω.1 g ((space X).deg j) h : k) * (exchange X h j l *
          (((ω.1 g h ((space X).deg l))⁻¹ : kˣ) : k)))) := by
  have e := halfBraiding_apply X (VecG.single k ω g ⊗ VecG.single k ω h) i (PUnit.unit, PUnit.unit)
    (PUnit.unit, PUnit.unit) l
  rw [if_pos rfl, DrinfeldCenter.halfBraiding_tensor] at e
  refine e.symm.trans ?_
  rw [VecG.mat_associator_inv_comp, VecG.mat_comp_apply, Finset.mul_sum]
  refine (Fintype.sum_equiv ((Equiv.punitProd _).symm.trans (Equiv.prodPUnit _).symm) _ _
    fun j => ?_).symm
  refine congrArg _ (congrArg₂ _ ?_ ?_)
  · exact ((VecG.mat_whiskerRight (DrinfeldCenter.halfBraiding X (VecG.single k ω g)).hom
      (VecG.single k ω h) ((i, PUnit.unit), PUnit.unit) ((PUnit.unit, j), PUnit.unit)).trans
        (if_pos rfl)).symm
  · rw [VecG.mat_associator_hom_comp, VecG.mat_comp_associator_inv]
    refine congrArg _ (congrArg₂ _ ?_ rfl)
    exact ((VecG.mat_whiskerLeft (VecG.single k ω g)
      (DrinfeldCenter.halfBraiding X (VecG.single k ω h)).hom (PUnit.unit, (j, PUnit.unit))
        (PUnit.unit, (PUnit.unit, l))).trans (if_pos rfl)).symm

/-- Scalars that cancel. -/
theorem units_cancel (A B C : kˣ) (s t : k) :
    ((A * B * C⁻¹ : kˣ) : k) * (((A⁻¹ : kˣ) : k) * (s * (C * (t * ((B⁻¹ : kˣ) : k))))) =
      s * t := by
  have a := A.mul_inv
  have b := B.mul_inv
  have c := C.mul_inv
  push_cast
  linear_combination (s * t) *
    (B * ((B⁻¹ : kˣ) : k) * C * ((C⁻¹ : kˣ) : k) * a + C * ((C⁻¹ : kˣ) : k) * b + c)

/-- The product of the exchange matrices at `g` and `h` is the exchange matrix at `g * h`, up to
the scalars `θ` of the twisted quantum double. -/
theorem theta_mul_exchange (X : DrinfeldCenter (VecG k ω)) (g h : G) (i l : (space X).ι) :
    (TwistedQuantumDouble.theta (onTriples ω) ((space X).deg i) g h : k) *
        exchange X (g * h) i l = ∑ j, exchange X g i j * exchange X h j l := by
  rw [exchange_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h₁ : (space X).deg i * g = g * (space X).deg j
  · by_cases h₂ : (space X).deg j * h = h * (space X).deg l
    · have e₁ : g⁻¹ * (space X).deg i * g = (space X).deg j := by
        rw [mul_assoc, h₁, inv_mul_cancel_left]
      have e₂ : (g * h)⁻¹ * (space X).deg i * (g * h) = (space X).deg l := by
        rw [mul_inv_rev, mul_assoc, ← mul_assoc ((space X).deg i), h₁, mul_assoc g, h₂]
        group
      rw [TwistedQuantumDouble.theta, e₁, e₂]
      exact units_cancel _ _ _ _ _
    · rw [exchange_eq_zero X h₂]
      ring
  · rw [exchange_eq_zero X h₁]
    ring

/-- The exchange matrix is invertible. -/
theorem exchange_mul_exchangeInv (X : DrinfeldCenter (VecG k ω)) (g : G) :
    exchange X g * exchangeInv X g = 1 := by
  ext i j
  have h : VecG.mat ((DrinfeldCenter.halfBraiding X (VecG.single k ω g)).hom ≫
        (DrinfeldCenter.halfBraiding X (VecG.single k ω g)).inv) (i, PUnit.unit) (j, PUnit.unit) =
      (1 : Matrix ((space X).ι × PUnit) ((space X).ι × PUnit) k) (i, PUnit.unit)
        (j, PUnit.unit) := by
    rw [Iso.hom_inv_id]
    rfl
  rw [VecG.mat_comp_apply] at h
  rw [Matrix.mul_apply]
  refine (Fintype.sum_equiv (Equiv.punitProd _).symm _ _ fun j => rfl).trans (h.trans ?_)
  simp [Matrix.one_apply]

/-- The exchange matrix is invertible. -/
theorem exchangeInv_mul_exchange (X : DrinfeldCenter (VecG k ω)) (g : G) :
    exchangeInv X g * exchange X g = 1 :=
  mul_eq_one_comm.1 (exchange_mul_exchangeInv X g)

/-- The exchange matrix at the identity is the identity if the scalars `θ` at the identity are
trivial. -/
theorem exchange_one (X : DrinfeldCenter (VecG k ω))
    (h : ∀ i, TwistedQuantumDouble.theta (onTriples ω) ((space X).deg i) 1 1 =
      1) : exchange X 1 = 1 := by
  have h₁ : exchange X 1 * exchange X 1 = exchange X 1 := by
    ext i l
    rw [Matrix.mul_apply, ← theta_mul_exchange, h i, Units.val_one, one_mul, mul_one]
  calc exchange X 1 = exchange X 1 * (exchange X 1 * exchangeInv X 1) := by
        rw [exchange_mul_exchangeInv, mul_one]
    _ = 1 := by rw [← mul_assoc, h₁, exchange_mul_exchangeInv]

/-! ### Morphisms and tensor products of the centre -/

/-- The matrix of a morphism of the centre commutes with the exchange matrices. -/
theorem exchange_mul_mat {X Y : DrinfeldCenter (VecG k ω)} (f : X ⟶ Y) (g : G) :
    exchange X g * VecG.mat ((DrinfeldCenter.forget _).map f) =
      VecG.mat ((DrinfeldCenter.forget _).map f) * exchange Y g := by
  ext i j
  have h : VecG.mat ((DrinfeldCenter.forget _).map f ▷ VecG.single k ω g ≫
        (DrinfeldCenter.halfBraiding Y (VecG.single k ω g)).hom) (i, PUnit.unit) (PUnit.unit, j) =
      VecG.mat ((DrinfeldCenter.halfBraiding X (VecG.single k ω g)).hom ≫
        VecG.single k ω g ◁ (DrinfeldCenter.forget _).map f) (i, PUnit.unit) (PUnit.unit, j) := by
    rw [DrinfeldCenter.halfBraiding_comm]
  rw [VecG.mat_comp_apply, VecG.mat_comp_apply] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine ((Fintype.sum_equiv (Equiv.punitProd _).symm _ _ fun l => ?_).trans h.symm).trans
    (Fintype.sum_equiv (Equiv.prodPUnit _).symm _ _ fun l => ?_).symm
  · refine congrArg (_ * ·) ?_
    exact ((VecG.mat_whiskerLeft (VecG.single k ω g) ((DrinfeldCenter.forget _).map f)
      (PUnit.unit, l) (PUnit.unit, j)).trans (if_pos rfl)).symm
  · refine congrArg (· * _) ?_
    exact ((VecG.mat_whiskerRight ((DrinfeldCenter.forget _).map f) (VecG.single k ω g)
      (i, PUnit.unit) (l, PUnit.unit)).trans (if_pos rfl)).symm

/-- The matrix of a morphism of the centre commutes with the inverse exchange matrices. -/
theorem exchangeInv_mul_mat {X Y : DrinfeldCenter (VecG k ω)} (f : X ⟶ Y) (g : G) :
    exchangeInv X g * VecG.mat ((DrinfeldCenter.forget _).map f) =
      VecG.mat ((DrinfeldCenter.forget _).map f) * exchangeInv Y g := by
  obtain ⟨M, hM⟩ : ∃ M, M = VecG.mat ((DrinfeldCenter.forget _).map f) := ⟨_, rfl⟩
  have e := exchange_mul_mat f g
  rw [← hM] at e ⊢
  calc exchangeInv X g * M = exchangeInv X g * (M * exchange Y g) * exchangeInv Y g := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, exchange_mul_exchangeInv, Matrix.mul_one]
    _ = M * exchangeInv Y g := by
        rw [← e, ← Matrix.mul_assoc, exchangeInv_mul_exchange, Matrix.one_mul]

/-- A sum over pairs whose first factors vanish unless the second entry is `u`. -/
theorem sum_prod_left {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq μ] {A B : κ × μ → k}
    {a : κ → k} {u : μ} (h : ∀ p, A p = if p.2 = u then a p.1 else 0) :
    ∑ p, A p * B p = ∑ l, a l * B (l, u) := by
  simp [h, Fintype.sum_prod_type]

/-- A sum over pairs whose first factors vanish unless the first entry is `u`. -/
theorem sum_prod_right {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq μ] {A B : μ × κ → k}
    {a : κ → k} {u : μ} (h : ∀ p, A p = if p.1 = u then a p.2 else 0) :
    ∑ p, A p * B p = ∑ l, a l * B (u, l) := by
  simp [h, Fintype.sum_prod_type_right]

/-- A degree-preserving matrix that commutes with the exchange matrices is a morphism of the
centre. -/
def homOfCommute {X Y : DrinfeldCenter (VecG k ω)} (f : space X ⟶ space Y)
    (h : ∀ g, exchange X g * VecG.mat f = VecG.mat f * exchange Y g) : X ⟶ Y :=
  DrinfeldCenter.homMk f fun U => VecG.hom_ext (by
    rintro ⟨i, u⟩ ⟨u', j⟩
    rw [VecG.mat_comp_apply, VecG.mat_comp_apply]
    have e₁ : ∀ p : (space Y).ι × U.ι, VecG.mat (f ▷ U) (i, u) p =
        if p.2 = u then VecG.mat f i p.1 else 0 := fun p => by
      rw [VecG.mat_whiskerRight]
      simp only [eq_comm]
    have e₂ : ∀ p : U.ι × (space X).ι, VecG.mat (DrinfeldCenter.halfBraiding X U).hom (i, u) p =
        if p.1 = u then exchange X (U.deg u) i p.2 else 0 := fun p => by
      rw [halfBraiding_apply]
      simp only [eq_comm]
    refine (sum_prod_left e₁).trans (Eq.trans ?_ (sum_prod_right e₂).symm)
    have e₃ := congrArg (fun M => M i j) (h (U.deg u))
    simp only [Matrix.mul_apply] at e₃
    by_cases hu : u = u'
    · refine (Finset.sum_congr rfl fun l _ => ?_).trans (e₃.symm.trans
        (Finset.sum_congr rfl fun l _ => ?_))
      · rw [halfBraiding_apply, if_pos hu]
      · exact congrArg _ ((VecG.mat_whiskerLeft U f (u, l) (u', j)).trans (if_pos hu)).symm
    · refine (Finset.sum_eq_zero fun l _ => ?_).trans (Finset.sum_eq_zero fun l _ => ?_).symm
      · rw [halfBraiding_apply, if_neg hu, mul_zero]
      · exact mul_eq_zero_of_right _
          ((VecG.mat_whiskerLeft U f (u, l) (u', j)).trans (if_neg hu)))

/-- The exchange matrices of a tensor product. -/
theorem exchange_tensor (X Y : DrinfeldCenter (VecG k ω)) (g : G) (i i' : (space X).ι)
    (j j' : (space Y).ι) :
    exchange (X ⊗ Y) g (i, j) (i', j') =
      (ω.1 ((space X).deg i) ((space Y).deg j) g : k) * (exchange Y g j j' *
        ((((ω.1 ((space X).deg i) g ((space Y).deg j'))⁻¹ : kˣ) : k) * (exchange X g i i' *
          (ω.1 g ((space X).deg i') ((space Y).deg j') : k)))) := by
  refine (congrArg (fun f : (space X ⊗ space Y) ⊗ VecG.single k ω g ⟶
      VecG.single k ω g ⊗ (space X ⊗ space Y) =>
    VecG.mat f ((i, j), PUnit.unit) (PUnit.unit, (i', j')))
      (DrinfeldCenter.halfBraiding_tensorObj X Y (VecG.single k ω g))).trans ?_
  rw [VecG.mat_associator_hom_comp, VecG.mat_comp_apply]
  refine congrArg _ ((Finset.sum_eq_single (i, (PUnit.unit, j')) ?_ ?_).trans
    (congrArg₂ _ ?_ ?_))
  · rintro ⟨i₁, ⟨⟩, j₁⟩ _ hr
    by_cases hi : i = i₁
    · have hj : j₁ ≠ j' := fun hj => hr (by rw [hi, hj])
      refine mul_eq_zero_of_right _ ?_
      rw [VecG.mat_associator_inv_comp, VecG.mat_comp_associator_hom]
      refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
      exact (VecG.mat_whiskerRight (DrinfeldCenter.halfBraiding X (VecG.single k ω g)).hom
        (space Y) ((i₁, PUnit.unit), j₁) ((PUnit.unit, i'), j')).trans (if_neg hj)
    · exact mul_eq_zero_of_left ((VecG.mat_whiskerLeft (space X)
        (DrinfeldCenter.halfBraiding Y (VecG.single k ω g)).hom (i, (j, PUnit.unit))
          (i₁, (PUnit.unit, j₁))).trans (if_neg hi)) _
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact (VecG.mat_whiskerLeft (space X) (DrinfeldCenter.halfBraiding Y (VecG.single k ω g)).hom
      (i, (j, PUnit.unit)) (i, (PUnit.unit, j'))).trans (if_pos rfl)
  · rw [VecG.mat_associator_inv_comp, VecG.mat_comp_associator_hom]
    refine congrArg _ (congrArg₂ _ ?_ rfl)
    exact (VecG.mat_whiskerRight (DrinfeldCenter.halfBraiding X (VecG.single k ω g)).hom (space Y)
      ((i, PUnit.unit), j') ((PUnit.unit, i'), j')).trans (if_pos rfl)

/-- The exchange matrices of a tensor product are the products of those of the factors, up to the
scalars `γ` of the twisted quantum double. -/
theorem exchange_tensor_gamma (X Y : DrinfeldCenter (VecG k ω)) (g : G) (i i' : (space X).ι)
    (j j' : (space Y).ι) :
    exchange (X ⊗ Y) g (i, j) (i', j') =
      (TwistedQuantumDouble.gamma (onTriples ω) g ((space X).deg i)
        ((space Y).deg j) : k) * (exchange X g i i' * exchange Y g j j') := by
  rw [exchange_tensor]
  by_cases h₁ : (space X).deg i * g = g * (space X).deg i'
  · by_cases h₂ : (space Y).deg j * g = g * (space Y).deg j'
    · have e₁ : g⁻¹ * (space X).deg i * g = (space X).deg i' := by
        rw [mul_assoc, h₁, inv_mul_cancel_left]
      have e₂ : g⁻¹ * (space Y).deg j * g = (space Y).deg j' := by
        rw [mul_assoc, h₂, inv_mul_cancel_left]
      rw [TwistedQuantumDouble.gamma, e₁, e₂]
      push_cast
      ring
    · rw [exchange_eq_zero Y h₂]
      ring
  · rw [exchange_eq_zero X h₁]
    ring

/-! ### The unit object -/

/-- A cocycle is trivial at two identities around an element. -/
theorem cocycle_one_mid_one (g : G) : ω.1 1 g 1 = 1 := by
  have h := mem_mulCocycles₃.1 ω.2 1 1 g 1
  simp only [one_mul, mul_one] at h
  rw [mul_comm (ω.1 1 1 g) (ω.1 1 g 1)] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

variable (ω) in
/-- The scalar of the unit constraints `1 ⊗ δ_g ≅ δ_g ≅ δ_g ⊗ 1`. It is `1` if `ω` is normalized. -/
def unitScalar (g : G) : kˣ := (ω.1 1 1 g * ω.1 g 1 1)⁻¹

variable (ω) in
/-- The scalars of the unit constraints at a product of two elements. -/
theorem unitScalar_mul (g h : G) : unitScalar ω (g * h) =
    (ω.1 1 g h)⁻¹ * (unitScalar ω g * (ω.1 g 1 h * (unitScalar ω h * (ω.1 g h 1)⁻¹))) := by
  have h₁ := congrArg Additive.ofMul (mem_mulCocycles₃.1 ω.2 1 1 g h)
  have h₂ := congrArg Additive.ofMul (mem_mulCocycles₃.1 ω.2 g h 1 1)
  have h₃ := congrArg Additive.ofMul (IsMulCocycle₃B.map_one_mid ω.2 g h)
  apply Additive.ofMul.injective
  simp only [unitScalar, one_mul, mul_one, ofMul_mul, ofMul_inv] at h₁ h₂ h₃ ⊢
  linear_combination (norm := abel) -h₁ - h₂ - h₃

/-- The exchange matrices of the unit object. -/
theorem exchange_unit (g : G) :
    exchange (𝟙_ (DrinfeldCenter (VecG k ω))) g = (unitScalar ω g : k) • 1 := by
  ext ⟨⟩ ⟨⟩
  have h : exchange (𝟙_ (DrinfeldCenter (VecG k ω))) g PUnit.unit PUnit.unit =
      VecG.mat ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv)
        (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) := by
    rw [exchange, DrinfeldCenter.halfBraiding_unit]
    rfl
  rw [h, VecG.mat_leftUnitor_hom_comp, VecG.mat_rightUnitor_inv, if_pos rfl, unitScalar, mul_inv,
    Units.val_mul]
  exact (mul_one _).symm

/-! ### Objects of degree one -/

/-- Scalars that cancel. -/
theorem units_cancel_left (A B C c d : kˣ) (s t : k) :
    (((A⁻¹ * (c * (B * (d * C⁻¹))))⁻¹ : kˣ) : k) *
        (((A⁻¹ : kˣ) : k) * (s * (B * (t * ((C⁻¹ : kˣ) : k))))) =
      ((c⁻¹ : kˣ) : k) * s * (((d⁻¹ : kˣ) : k) * t) := by
  have h : (A⁻¹ * (c * (B * (d * C⁻¹))))⁻¹ * (A⁻¹ * B * C⁻¹) = c⁻¹ * d⁻¹ := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have h' := congrArg Units.val h
  push_cast at h'
  linear_combination (s * t) * h'

/-- For an object of degree one the exchange matrices, divided by the scalars of the unit
constraints, are multiplicative. -/
theorem exchange_mul_of_degree_one {X : DrinfeldCenter (VecG k ω)}
    (hX : ∀ i, (space X).deg i = 1) (g h : G) :
    (((unitScalar ω (g * h))⁻¹ : kˣ) : k) • exchange X (g * h) =
      ((((unitScalar ω g)⁻¹ : kˣ) : k) • exchange X g) *
        ((((unitScalar ω h)⁻¹ : kˣ) : k) • exchange X h) := by
  ext i l
  rw [Matrix.smul_apply, exchange_mul, unitScalar_mul, Matrix.mul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hX i, hX j, hX l]
  exact units_cancel_left _ _ _ _ _ _ _

/-- The exchange matrices of the tensor product of two objects of degree one, divided by the scalars
of the unit constraints, are the products of those of the factors. -/
theorem exchange_tensor_of_degree_one {X Y : DrinfeldCenter (VecG k ω)}
    (hX : ∀ i, (space X).deg i = 1) (hY : ∀ j, (space Y).deg j = 1) (g : G) (i i' : (space X).ι)
    (j j' : (space Y).ι) :
    (((unitScalar ω g)⁻¹ : kˣ) : k) * exchange (X ⊗ Y) g (i, j) (i', j') =
      ((((unitScalar ω g)⁻¹ : kˣ) : k) * exchange X g i i') *
        ((((unitScalar ω g)⁻¹ : kˣ) : k) * exchange Y g j j') := by
  rw [exchange_tensor, hX i, hX i', hY j, hY j', cocycle_one_mid_one, inv_one, unitScalar,
    inv_inv]
  push_cast
  ring

/-! ### Half-braidings with given exchange matrices -/

section OfExchange

variable {X : VecG k ω} {E F : G → Matrix X.ι X.ι k}

/-- The matrix of `X ⊗ U ⟶ U ⊗ X` with given matrices at the basis vectors of `U`. -/
def exchangeHom (hE : ∀ g i j, X.deg i * g ≠ g * X.deg j → E g i j = 0) (U : VecG k ω) :
    X ⊗ U ⟶ U ⊗ X :=
  VecG.ofMat (Matrix.of fun (p : X.ι × U.ι) (q : U.ι × X.ι) =>
    if p.2 = q.1 then E (U.deg p.2) p.1 q.2 else 0) (by
      rintro ⟨i, u⟩ ⟨u', j⟩ h
      change (if u = u' then E (U.deg u) i j else 0) = 0
      split_ifs with hu
      · subst hu
        exact hE _ _ _ h
      · rfl)

/-- The matrix of `U ⊗ X ⟶ X ⊗ U` with given matrices at the basis vectors of `U`. -/
def exchangeHomInv (hF : ∀ g i j, g * X.deg i ≠ X.deg j * g → F g i j = 0) (U : VecG k ω) :
    U ⊗ X ⟶ X ⊗ U :=
  VecG.ofMat (Matrix.of fun (p : U.ι × X.ι) (q : X.ι × U.ι) =>
    if p.1 = q.2 then F (U.deg p.1) p.2 q.1 else 0) (by
      rintro ⟨u, i⟩ ⟨j, u'⟩ h
      change (if u = u' then F (U.deg u) i j else 0) = 0
      split_ifs with hu
      · subst hu
        exact hF _ _ _ h
      · rfl)

theorem mat_exchangeHom (hE : ∀ g i j, X.deg i * g ≠ g * X.deg j → E g i j = 0) (U : VecG k ω)
    (i : X.ι) (u u' : U.ι) (j : X.ι) :
    VecG.mat (exchangeHom hE U) (i, u) (u', j) = if u = u' then E (U.deg u) i j else 0 :=
  rfl

theorem mat_exchangeHomInv (hF : ∀ g i j, g * X.deg i ≠ X.deg j * g → F g i j = 0)
    (U : VecG k ω) (i : X.ι) (u u' : U.ι) (j : X.ι) :
    VecG.mat (exchangeHomInv hF U) (u, i) (j, u') = if u = u' then F (U.deg u) i j else 0 :=
  rfl

/-- The isomorphism `X ⊗ U ≅ U ⊗ X` with given invertible matrices at the basis vectors of `U`. -/
def exchangeIso (hE : ∀ g i j, X.deg i * g ≠ g * X.deg j → E g i j = 0)
    (hF : ∀ g i j, g * X.deg i ≠ X.deg j * g → F g i j = 0) (hEF : ∀ g, E g * F g = 1)
    (U : VecG k ω) : X ⊗ U ≅ U ⊗ X where
  hom := exchangeHom hE U
  inv := exchangeHomInv hF U
  hom_inv_id := VecG.hom_ext (by
    rintro ⟨i, u⟩ ⟨j, u'⟩
    rw [VecG.mat_comp_apply]
    refine (sum_prod_right (a := E (U.deg u) i) (u := u) fun p => ?_).trans ?_
    · exact (mat_exchangeHom hE U i u p.1 p.2).trans (by simp only [eq_comm])
    · change ∑ l, E (U.deg u) i l * (if u = u' then F (U.deg u) l j else 0) =
        (1 : Matrix (X.ι × U.ι) (X.ι × U.ι) k) (i, u) (j, u')
      have h := congrArg (fun M => M i j) (hEF (U.deg u))
      simp only [Matrix.mul_apply] at h
      by_cases hu : u = u'
      · simp only [if_pos hu, h]
        simp [Matrix.one_apply, hu]
      · simp [hu])
  inv_hom_id := VecG.hom_ext (by
    rintro ⟨u, i⟩ ⟨u', j⟩
    rw [VecG.mat_comp_apply]
    refine (sum_prod_left (a := F (U.deg u) i) (u := u) fun p => ?_).trans ?_
    · exact (mat_exchangeHomInv hF U i u p.2 p.1).trans (by simp only [eq_comm])
    · change ∑ l, F (U.deg u) i l * (if u = u' then E (U.deg u) l j else 0) =
        (1 : Matrix (U.ι × X.ι) (U.ι × X.ι) k) (u, i) (u', j)
      have h := congrArg (fun M => M i j) (mul_eq_one_comm.1 (hEF (U.deg u)))
      simp only [Matrix.mul_apply] at h
      by_cases hu : u = u'
      · simp only [if_pos hu, h]
        simp [Matrix.one_apply, hu]
      · simp [hu])

/-- The isomorphisms with given exchange matrices are natural. -/
theorem exchangeHom_naturality (hE : ∀ g i j, X.deg i * g ≠ g * X.deg j → E g i j = 0)
    {U U' : VecG k ω} (f : U ⟶ U') :
    X ◁ f ≫ exchangeHom hE U' = exchangeHom hE U ≫ f ▷ X := VecG.hom_ext (by
  rintro ⟨i, u⟩ ⟨u', j⟩
  rw [VecG.mat_comp_apply, VecG.mat_comp_apply]
  refine (sum_prod_right (a := fun w => VecG.mat f u w) (u := i) fun p => ?_).trans
    (Eq.trans ?_ (sum_prod_right (a := E (U.deg u) i) (u := u) fun p => ?_).symm)
  · exact (VecG.mat_whiskerLeft X f (i, u) p).trans (by simp only [eq_comm])
  · refine (Finset.sum_eq_single u' (fun w _ hw => ?_) fun h => absurd (Finset.mem_univ _) h).trans
      (Eq.trans ?_ (Finset.sum_eq_single j (fun l _ hl => ?_)
        fun h => absurd (Finset.mem_univ _) h).symm)
    · rw [mat_exchangeHom, if_neg hw, mul_zero]
    · rw [mat_exchangeHom, if_pos rfl]
      refine Eq.trans ?_ (congrArg _ ((VecG.mat_whiskerRight f X (u, j) (u', j)).trans
        (if_pos rfl)).symm)
      by_cases hu : U.deg u = U'.deg u'
      · rw [hu, mul_comm]
      · rw [VecG.mat_eq_zero f hu, zero_mul]
        exact (mul_zero _).symm
    · exact mul_eq_zero_of_right _ ((VecG.mat_whiskerRight f X (u, l) (u', j)).trans (if_neg hl))
  · exact (mat_exchangeHom hE U i u p.1 p.2).trans (by simp only [eq_comm]))

/-- Matrices that respect degrees and whose products are those of the twisted quantum double satisfy
the rule of the exchange matrices at products. -/
theorem mul_of_theta (hE : ∀ g i j, X.deg i * g ≠ g * X.deg j → E g i j = 0)
    (h : ∀ g h i l, (TwistedQuantumDouble.theta (onTriples ω) (X.deg i) g h : k) *
      E (g * h) i l = ∑ j, E g i j * E h j l) (g g' : G) (i l : X.ι) :
    E (g * g') i l = ∑ j, (((ω.1 (X.deg i) g g')⁻¹ : kˣ) : k) * (E g i j *
      ((ω.1 g (X.deg j) g' : k) * (E g' j l * (((ω.1 g g' (X.deg l))⁻¹ : kˣ) : k)))) := by
  refine (Units.mul_right_inj (TwistedQuantumDouble.theta (onTriples ω)
    (X.deg i) g g')).1 ((h g g' i l).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h₁ : X.deg i * g = g * X.deg j
  · by_cases h₂ : X.deg j * g' = g' * X.deg l
    · have e₁ : g⁻¹ * X.deg i * g = X.deg j := by
        rw [mul_assoc, h₁, inv_mul_cancel_left]
      have e₂ : (g * g')⁻¹ * X.deg i * (g * g') = X.deg l := by
        rw [mul_inv_rev, mul_assoc, ← mul_assoc (X.deg i), h₁, mul_assoc g, h₂]
        group
      rw [TwistedQuantumDouble.theta, e₁, e₂]
      exact (units_cancel _ _ _ _ _).symm
    · rw [hE _ _ _ h₂]
      ring
  · rw [hE _ _ _ h₁]
    ring

/-- The half-braiding on `X` with given exchange matrices `E g`, which are to be invertible, to
respect degrees and to satisfy the rule of the exchange matrices at products. -/
def halfBraidingOfExchange (hE : ∀ g i j, X.deg i * g ≠ g * X.deg j → E g i j = 0)
    (hF : ∀ g i j, g * X.deg i ≠ X.deg j * g → F g i j = 0) (hEF : ∀ g, E g * F g = 1)
    (hmul : ∀ g h i l, E (g * h) i l = ∑ j, (((ω.1 (X.deg i) g h)⁻¹ : kˣ) : k) * (E g i j *
      ((ω.1 g (X.deg j) h : k) * (E h j l * (((ω.1 g h (X.deg l))⁻¹ : kˣ) : k))))) :
    HalfBraiding X where
  β := exchangeIso hE hF hEF
  monoidal U U' := VecG.hom_ext (by
    rintro ⟨i, u, u'⟩ ⟨⟨v, v'⟩, l⟩
    rw [VecG.mat_associator_inv_comp, VecG.mat_comp_apply]
    have e₁ : ∀ q : (U.ι × X.ι) × U'.ι, VecG.mat (exchangeHom hE U ▷ U') ((i, u), u') q =
        if q.2 = u' then VecG.mat (exchangeHom hE U) (i, u) q.1 else 0 := fun q =>
      (VecG.mat_whiskerRight (exchangeHom hE U) U' ((i, u), u') q).trans (by simp only [eq_comm])
    have e₂ : ∀ q : U.ι × X.ι, VecG.mat (exchangeHom hE U) (i, u) q =
        if q.1 = u then E (U.deg u) i q.2 else 0 := fun q =>
      (mat_exchangeHom hE U i u q.1 q.2).trans (by simp only [eq_comm])
    have e₃ : ∀ j, VecG.mat ((α_ U X U').hom ≫ U ◁ exchangeHom hE U' ≫ (α_ U U' X).inv)
        ((u, j), u') ((v, v'), l) = if (u, u') = (v, v') then
          (ω.1 (U.deg u) (X.deg j) (U'.deg u') : k) * (E (U'.deg u') j l *
            (((ω.1 (U.deg u) (U'.deg u') (X.deg l))⁻¹ : kˣ) : k)) else 0 := fun j => by
      rw [VecG.mat_associator_hom_comp, VecG.mat_comp_associator_inv]
      have e₄ := VecG.mat_whiskerLeft U (exchangeHom hE U') (u, (j, u')) (v, (v', l))
      by_cases hu : (u, u') = (v, v')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
        rw [if_pos rfl]
        refine congrArg _ (congrArg (· * _) ?_)
        exact e₄.trans ((if_pos rfl).trans (if_pos rfl))
      · rw [if_neg hu]
        refine mul_eq_zero_of_right _ (mul_eq_zero_of_left (e₄.trans ?_) _)
        by_cases hv : u = v
        · exact (if_pos hv).trans (if_neg fun hv' => hu (Prod.ext hv hv'))
        · exact if_neg hv
    refine Eq.trans ?_ (congrArg _ ((sum_prod_left e₁).trans (sum_prod_right e₂))).symm
    refine (mat_exchangeHom hE (U ⊗ U') i (u, u') (v, v') l).trans ?_
    by_cases hu : (u, u') = (v, v')
    · rw [if_pos hu, Finset.mul_sum]
      refine (hmul (U.deg u) (U'.deg u') i l).trans (Finset.sum_congr rfl fun j _ => ?_)
      exact congrArg _ (congrArg _ ((e₃ j).trans (if_pos hu)).symm)
    · rw [if_neg hu]
      refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)).symm
      exact mul_eq_zero_of_right _ ((e₃ j).trans (if_neg hu)))
  naturality f := exchangeHom_naturality hE f

/-- The exchange matrices of the half-braiding with given exchange matrices. -/
theorem exchange_halfBraidingOfExchange
    (hE : ∀ g i j, X.deg i * g ≠ g * X.deg j → E g i j = 0)
    (hF : ∀ g i j, g * X.deg i ≠ X.deg j * g → F g i j = 0) (hEF : ∀ g, E g * F g = 1)
    (hmul : ∀ g h i l, E (g * h) i l = ∑ j, (((ω.1 (X.deg i) g h)⁻¹ : kˣ) : k) * (E g i j *
      ((ω.1 g (X.deg j) h : k) * (E h j l * (((ω.1 g h (X.deg l))⁻¹ : kˣ) : k))))) (g : G) :
    exchange (DrinfeldCenter.mk X (halfBraidingOfExchange hE hF hEF hmul)) g = E g := by
  ext i j
  exact (mat_exchangeHom hE (VecG.single k ω g) i PUnit.unit PUnit.unit j).trans (if_pos rfl)

end OfExchange

end Published.TwistedDouble
