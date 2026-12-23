/-
The theta and tetrahedral symbols of vector spaces as contractions of tensors.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Shadow.TetrahedralSymbol

/-!
# Shadow symbols of vector spaces

With the symmetric braiding and trivial twist, a vector on three legs is a tensor with three
indices, a cap contracts an index, and the theta and tetrahedral symbols are the contractions of
tensors along the edges of the graph.

* `FurtherTheory.ShadowVectorSpaces.tensorVector`: the vector of a table of coefficients.
* `FurtherTheory.ShadowVectorSpaces.multiplicityPairing_tensorVector`,
  `FurtherTheory.ShadowVectorSpaces.normalisedSixJ_tensorVector`: the two contractions.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace FurtherTheory.ShadowVectorSpaces

open TensorCat

variable {k : Type u} [Field k] {ι : Type*} (V : ι → FGModuleCat.{u} k)

/-- The morphism from the unit with value `t` at `1`. -/
noncomputable def vec {X : FGModuleCat.{u} k} (t : X) : 𝟙_ (FGModuleCat.{u} k) ⟶ X :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton k X t)

/-- The scalar of an endomorphism of the unit is its value at `1`. -/
theorem endScalar_unit (e : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) :
    endScalar k e = e.hom.hom (1 : k) := by
  have h : e = (e.hom.hom (1 : k) : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
    ext : 1
    exact LinearMap.ext_ring (mul_one (e.hom.hom (1 : k) : k)).symm
  conv_lhs => rw [h]
  refine endScalar_smul_id k (fun h0 => ?_) _
  exact one_ne_zero (LinearMap.congr_fun (congrArg (fun m => m.hom.hom) h0) (1 : k))

/-- The vector space of a leg. -/
abbrev Leg (x : ι × Bool) : Type u := (legObj (C := FGModuleCat.{u} k) V x : FGModuleCat.{u} k)

/-- The value of a functional on a vector, for a leg and its opposite. -/
def contract : ∀ x : ι × Bool, Leg V x → Leg V (negLeg x) → k
  | (i, true) => fun v φ => contractLeft k (V i) (φ ⊗ₜ v)
  | (i, false) => fun φ v => contractLeft k (V i) (φ ⊗ₜ v)

/-- A cap evaluates functionals on vectors. -/
theorem legPairing_apply (x : ι × Bool) (v : Leg V x) (w : Leg V (negLeg x)) :
    (legPairing (Iso.refl _) V x).hom.hom (v ⊗ₜ w) = contract V x v w := by
  obtain ⟨i, _ | _⟩ := x
  · rfl
  · simp only [legPairing]
    rfl

/-- A bent leg contracts the first factor. -/
theorem bendLeg_apply {x y z : ι × Bool} (a : Leg V (negLeg x)) (b : Leg V y) (c : Leg V z)
    (v : Leg V x) :
    (bendLeg (Iso.refl _) V (vec (a ⊗ₜ (b ⊗ₜ c)) : multiplicitySpace V (negLeg x) y z)).hom.hom v =
      contract V x v a • (b ⊗ₜ[k] c) := by
  rw [← legPairing_apply]
  simp only [bendLeg, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  show (MonoidalCategoryStruct.leftUnitor (legObj (C := FGModuleCat.{u} k) V y ⊗ legObj V
      z)).hom.hom.hom
    ((legPairing (Iso.refl _) V x ▷ (legObj (C := FGModuleCat.{u} k) V y ⊗ legObj V z)).hom.hom
    ((α_ (legObj (C := FGModuleCat.{u} k) V x) (legObj V (negLeg x)) (legObj V y ⊗ legObj V
        z)).inv.hom.hom (v ⊗ₜ[k] ((1 : k) • (a ⊗ₜ[k] (b ⊗ₜ[k] c)))))) = _
  rw [one_smul]
  rfl

/-- The pairing of pure tensors is the product of three contractions. -/
theorem multiplicityPairing_tmul {x y z : ι × Bool} (a : Leg V x) (b : Leg V y) (c : Leg V z)
    (a' : Leg V (negLeg x)) (b' : Leg V (negLeg y)) (c' : Leg V (negLeg z)) :
    multiplicityPairing k (Iso.refl _) V (vec (a ⊗ₜ (b ⊗ₜ c)) : multiplicitySpace V x y z)
      (vec (c' ⊗ₜ (b' ⊗ₜ a')) : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) =
      contract V x a a' * contract V y b b' * contract V z c c' := by
  rw [multiplicityPairing, endScalar_unit]
  simp only [capLeg, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  show (legPairing (Iso.refl _) V x).hom.hom ((_ ◁ ((α_ _ _ _).inv ≫ legPairing (Iso.refl _) V y ▷
      _ ≫ (λ_ _).hom)).hom.hom
    ((_ ◁ (_ ◁ bendLeg (Iso.refl _) V _)).hom.hom ((1 : k) • (a ⊗ₜ[k] (b ⊗ₜ[k] c))))) = _
  rw [one_smul]
  show (legPairing (Iso.refl _) V x).hom.hom (a ⊗ₜ[k] (((α_ _ _ _).inv ≫ legPairing (Iso.refl _) V
      y ▷ _ ≫ (λ_ _).hom).hom.hom
    (b ⊗ₜ[k] ((bendLeg (Iso.refl _) V _).hom.hom c)))) = _
  rw [bendLeg_apply, TensorProduct.tmul_smul, map_smul]
  show (legPairing (Iso.refl _) V x).hom.hom (a ⊗ₜ[k] (contract V z c c' •
    ((legPairing (Iso.refl _) V y).hom.hom (b ⊗ₜ[k] b') • a'))) = _
  rw [smul_smul, TensorProduct.tmul_smul, map_smul, legPairing_apply, legPairing_apply]
  simp only [smul_eq_mul]
  ring

/-- The value at `1`. -/
theorem vec_apply {X : FGModuleCat.{u} k} (t : X) : (vec t).hom.hom (1 : k) = t :=
  one_smul k t

/-- A cap before further legs contracts two factors. -/
theorem capLeg_apply {x : ι × Bool} {T : FGModuleCat.{u} k} (v : Leg V x) (w : Leg V (negLeg x))
    (t : T) : (capLeg (Iso.refl _) V x T).hom.hom (v ⊗ₜ[k] (w ⊗ₜ[k] t)) = contract V x v w • t := by
  simp only [capLeg, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [← legPairing_apply]
  rfl

/-- The tetrahedral symbol of pure tensors is the product of six contractions. -/
theorem normalisedSixJ_tmul {a b c d e f : ι × Bool} (a₀ : Leg V a) (b₀ : Leg V b) (c₀ : Leg V c)
    (c₁ : Leg V (negLeg c)) (d₁ : Leg V d) (e₁ : Leg V e)
    (e₂ : Leg V (negLeg e)) (f₂ : Leg V f) (a₂ : Leg V (negLeg a))
    (f₃ : Leg V (negLeg f)) (d₃ : Leg V (negLeg d)) (b₃ : Leg V (negLeg b)) :
    normalisedSixJ k (Iso.refl _) V
      (vec (a₀ ⊗ₜ (b₀ ⊗ₜ c₀)) : multiplicitySpace V a b c)
      (vec (c₁ ⊗ₜ (d₁ ⊗ₜ e₁)) : multiplicitySpace V (negLeg c) d e)
      (vec (e₂ ⊗ₜ (f₂ ⊗ₜ a₂)) : multiplicitySpace V (negLeg e) f (negLeg a))
      (vec (f₃ ⊗ₜ (d₃ ⊗ₜ b₃)) : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) =
      contract V a a₀ a₂ * contract V b b₀ b₃ * contract V c c₀ c₁ * contract V d d₁ d₃ *
        contract V e e₁ e₂ * contract V f f₂ f₃ := by
  rw [normalisedSixJ, endScalar_unit]
  simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  erw [vec_apply]
  let A : FGModuleCat.{u} k := legObj V a
  let B : FGModuleCat.{u} k := legObj V b
  let D : FGModuleCat.{u} k := legObj V d
  let θ : 𝟭 (FGModuleCat.{u} k) ≅ 𝟭 (FGModuleCat.{u} k) := Iso.refl _
  have h1 : (A ◁ B ◁ bendLeg θ V (vec (c₁ ⊗ₜ (d₁ ⊗ₜ e₁)) :
        multiplicitySpace V (negLeg c) d e)).hom.hom (a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] c₀)) =
      contract V c c₀ c₁ • (a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] (d₁ ⊗ₜ[k] e₁))) := by
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul,
      ← bendLeg_apply V c₁ d₁ e₁ c₀]
    rfl
  have h2 : (A ◁ B ◁ D ◁ bendLeg θ V (vec (e₂ ⊗ₜ (f₂ ⊗ₜ a₂)) :
        multiplicitySpace V (negLeg e) f (negLeg a))).hom.hom
        (a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] (d₁ ⊗ₜ[k] e₁))) =
      contract V e e₁ e₂ • (a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] (d₁ ⊗ₜ[k] (f₂ ⊗ₜ[k] a₂)))) := by
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul,
      ← bendLeg_apply V e₂ f₂ a₂ e₁]
    rfl
  have h3 : (A ◁ B ◁ D ◁ (bendLeg θ V (vec (f₃ ⊗ₜ (d₃ ⊗ₜ b₃)) :
          multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) ▷ legObj V (negLeg a) ≫
        (α_ _ _ _).hom)).hom.hom (a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] (d₁ ⊗ₜ[k] (f₂ ⊗ₜ[k] a₂)))) =
      contract V f f₂ f₃ • (a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] (d₁ ⊗ₜ[k] (d₃ ⊗ₜ[k] (b₃ ⊗ₜ[k] a₂))))) := by
    show a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] (d₁ ⊗ₜ[k] ((α_ (legObj (C := FGModuleCat.{u} k) V (negLeg d))
      (legObj V (negLeg b)) (legObj V (negLeg a))).hom.hom.hom
      ((bendLeg θ V (vec (f₃ ⊗ₜ (d₃ ⊗ₜ b₃)) :
        multiplicitySpace V (negLeg f) (negLeg d) (negLeg b))).hom.hom f₂ ⊗ₜ[k] a₂)))) = _
    rw [bendLeg_apply, ← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    rfl
  have h4 : (A ◁ B ◁ capLeg θ V d (legObj V (negLeg b) ⊗ legObj V (negLeg a))).hom.hom
        (a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] (d₁ ⊗ₜ[k] (d₃ ⊗ₜ[k] (b₃ ⊗ₜ[k] a₂))))) =
      contract V d d₁ d₃ • (a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] (b₃ ⊗ₜ[k] a₂))) := by
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul]
    exact congrArg (fun t => a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] t)) (capLeg_apply V (x := d) d₁ d₃ _)
  have h5 : (A ◁ capLeg θ V b (legObj V (negLeg a))).hom.hom
        (a₀ ⊗ₜ[k] (b₀ ⊗ₜ[k] (b₃ ⊗ₜ[k] a₂))) = contract V b b₀ b₃ • (a₀ ⊗ₜ[k] a₂) := by
    rw [← TensorProduct.tmul_smul]
    exact congrArg (fun t => a₀ ⊗ₜ[k] t) (capLeg_apply V (x := b) b₀ b₃ _)
  simp only [A, B, D, θ] at h1 h2 h3 h4 h5
  erw [h1, map_smul, h2, smul_smul, map_smul, h3, smul_smul, map_smul, h4, smul_smul, map_smul,
    h5, smul_smul, map_smul, legPairing_apply]
  simp only [smul_eq_mul]
  ring

/-- Bending is linear. -/
theorem bendLeg_sum {κ : Type*} [Fintype κ] {x y z : ι × Bool} (s : κ → k)
    (g : κ → multiplicitySpace V (negLeg x) y z) :
    bendLeg (Iso.refl _) V (∑ i, s i • g i) = ∑ i, s i • bendLeg (Iso.refl _) V (g i) := by
  simp only [bendLeg, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]

/-- The scalar is linear. -/
theorem endScalar_sum {κ : Type*} [Fintype κ] (s : κ → k)
    (g : κ → (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k))) :
    endScalar k (∑ i, s i • g i) = ∑ i, s i * endScalar k (g i) := by
  simp only [endScalar_unit]
  let L : (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) →ₗ[k] k :=
    { toFun := fun m => m.hom.hom (1 : k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (map_sum L (fun i => s i • g i) _).trans (Finset.sum_congr rfl fun i _ => map_smul L _ _)

/-- The pairing of sums. -/
theorem pairing_expand {κ : Type*} [Fintype κ] {x y z : ι × Bool}
    (p : κ → k) (u : κ → multiplicitySpace V x y z) (q : κ → k)
    (v : κ → multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k (Iso.refl _) V (∑ i, p i • u i) (∑ i, q i • v i) =
      ∑ i, ∑ j, p i * q j * multiplicityPairing k (Iso.refl _) V (u i) (v j) := by
  simp only [multiplicityPairing, bendLeg_sum, whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp, Linear.smul_comp]
  rw [endScalar_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Preadditive.comp_sum, Linear.comp_smul]
  rw [endScalar_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The tetrahedral symbol of sums. -/
theorem sixJ_expand {κ : Type*} [Fintype κ] {a b c d e f : ι × Bool}
    (p : κ → k) (u : κ → multiplicitySpace V a b c) (q : κ → k)
    (v : κ → multiplicitySpace V (negLeg c) d e) (r : κ → k)
    (w : κ → multiplicitySpace V (negLeg e) f (negLeg a)) (t : κ → k)
    (y : κ → multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k (Iso.refl _) V (∑ i, p i • u i) (∑ i, q i • v i) (∑ i, r i • w i)
        (∑ i, t i • y i) =
      ∑ i, ∑ j, ∑ l, ∑ m, p i * q j * r l * t m *
        normalisedSixJ k (Iso.refl _) V (u i) (v j) (w l) (y m) := by
  simp only [normalisedSixJ, bendLeg_sum, whiskerLeft_sum, sum_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Linear.smul_comp]
  rw [endScalar_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Preadditive.comp_sum, Linear.comp_smul]
  rw [endScalar_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [endScalar_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [endScalar_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- One colour of dimension `n`. -/
noncomputable def space (n : ℕ) : Unit → FGModuleCat.{0} ℚ := fun _ => FGModuleCat.of ℚ (Fin n → ℚ)

/-- The standard and the dual basis on the two directions. -/
noncomputable def basisLeg (n : ℕ) : ∀ x : Unit × Bool, Fin n → Leg (space n) x
  | (_, true) => fun i => (Pi.single i 1 : Fin n → ℚ)
  | (_, false) => fun i => (LinearMap.proj i : (Fin n → ℚ) →ₗ[ℚ] ℚ)

/-- The two bases are dual. -/
theorem contract_basisLeg (n : ℕ) (x : Unit × Bool) (i j : Fin n) :
    contract (space n) x (basisLeg n x i) (basisLeg n (negLeg x) j) = if i = j then 1 else 0 := by
  obtain ⟨u, _ | _⟩ := x
  · show (Pi.single j (1 : ℚ) : Fin n → ℚ) i = _
    simp [Pi.single_apply]
  · show (Pi.single i (1 : ℚ) : Fin n → ℚ) j = _
    simp [Pi.single_apply, eq_comm]

/-- The vector with the coefficients `T`. -/
noncomputable def tensorVector (n : ℕ) {x y z : Unit × Bool} (T : Fin n → Fin n → Fin n → ℚ) :
    multiplicitySpace (space n) x y z :=
  ∑ t : Fin n × Fin n × Fin n, T t.1 t.2.1 t.2.2 •
    vec (basisLeg n x t.1 ⊗ₜ (basisLeg n y t.2.1 ⊗ₜ basisLeg n z t.2.2))

/-- **The theta symbol contracts the two tensors along the three edges.** -/
theorem multiplicityPairing_tensorVector (n : ℕ) {x y z : Unit × Bool}
    (T U : Fin n → Fin n → Fin n → ℚ) :
    multiplicityPairing ℚ (Iso.refl _) (space n)
      (tensorVector n T : multiplicitySpace (space n) x y z)
      (tensorVector n U : multiplicitySpace (space n) (negLeg z) (negLeg y) (negLeg x)) =
      ∑ i, ∑ j, ∑ l, T i j l * U l j i := by
  simp only [tensorVector]
  rw [pairing_expand]
  have hval : ∀ s t : Fin n × Fin n × Fin n,
      multiplicityPairing ℚ (Iso.refl _) (space n)
        (vec (basisLeg n x s.1 ⊗ₜ[ℚ] (basisLeg n y s.2.1 ⊗ₜ[ℚ] basisLeg n z s.2.2)) :
          multiplicitySpace (space n) x y z)
        (vec (basisLeg n (negLeg z) t.1 ⊗ₜ[ℚ] (basisLeg n (negLeg y) t.2.1 ⊗ₜ[ℚ]
          basisLeg n (negLeg x) t.2.2)) :
          multiplicitySpace (space n) (negLeg z) (negLeg y) (negLeg x)) =
      if t.1 = s.2.2 ∧ t.2.1 = s.2.1 ∧ t.2.2 = s.1 then 1 else 0 := fun s t => by
    refine (multiplicityPairing_tmul (space n) _ _ _ _ _ _).trans ?_
    rw [contract_basisLeg, contract_basisLeg, contract_basisLeg]
    split_ifs <;> simp_all
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg _ (hval i j)).trans ?_
  simp [Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq']

/-- **The tetrahedral symbol contracts the four tensors along the six edges.** -/
theorem normalisedSixJ_tensorVector (n : ℕ) {a b c d e f : Unit × Bool}
    (T₀ T₁ T₂ T₃ : Fin n → Fin n → Fin n → ℚ) :
    normalisedSixJ ℚ (Iso.refl _) (space n)
      (tensorVector n T₀ : multiplicitySpace (space n) a b c)
      (tensorVector n T₁ : multiplicitySpace (space n) (negLeg c) d e)
      (tensorVector n T₂ : multiplicitySpace (space n) (negLeg e) f (negLeg a))
      (tensorVector n T₃ : multiplicitySpace (space n) (negLeg f) (negLeg d) (negLeg b)) =
      ∑ i, ∑ j, ∑ l, ∑ p, ∑ q, ∑ r, T₀ i j l * T₁ l p q * T₂ q r i * T₃ r p j := by
  simp only [tensorVector]
  rw [sixJ_expand]
  have hval : ∀ i j l m : Fin n × Fin n × Fin n,
      normalisedSixJ ℚ (Iso.refl _) (space n)
        (vec (basisLeg n a i.1 ⊗ₜ[ℚ] (basisLeg n b i.2.1 ⊗ₜ[ℚ] basisLeg n c i.2.2)) :
          multiplicitySpace (space n) a b c)
        (vec (basisLeg n (negLeg c) j.1 ⊗ₜ[ℚ] (basisLeg n d j.2.1 ⊗ₜ[ℚ] basisLeg n e j.2.2)) :
          multiplicitySpace (space n) (negLeg c) d e)
        (vec (basisLeg n (negLeg e) l.1 ⊗ₜ[ℚ] (basisLeg n f l.2.1 ⊗ₜ[ℚ] basisLeg n (negLeg a)
            l.2.2)) :
          multiplicitySpace (space n) (negLeg e) f (negLeg a))
        (vec (basisLeg n (negLeg f) m.1 ⊗ₜ[ℚ] (basisLeg n (negLeg d) m.2.1 ⊗ₜ[ℚ]
          basisLeg n (negLeg b) m.2.2)) :
          multiplicitySpace (space n) (negLeg f) (negLeg d) (negLeg b)) =
      if j.1 = i.2.2 ∧ l.1 = j.2.2 ∧ m.1 = l.2.1 ∧ m.2.1 = j.2.1 ∧ m.2.2 = i.2.1 ∧ l.2.2 = i.1
        then 1 else 0 := fun i j l m => by
    refine (normalisedSixJ_tmul (space n) _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [contract_basisLeg, contract_basisLeg, contract_basisLeg, contract_basisLeg,
      contract_basisLeg, contract_basisLeg]
    split_ifs <;> simp_all
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
      congrArg _ (hval i j l m)).trans ?_
  simp [Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq']

end FurtherTheory.ShadowVectorSpaces
