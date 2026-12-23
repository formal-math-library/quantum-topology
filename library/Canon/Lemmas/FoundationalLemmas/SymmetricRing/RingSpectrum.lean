import Canon.Lemmas.FoundationalLemmas.SymmetricRing.RingUnit

/-!
# Symmetric ring spectra and monoids for the smash product

A symmetric ring spectrum in the explicit form (levels, products, two unit maps, centrality) and a
monoid for the smash product (a spectrum with a multiplication bimorphism and a unit morphism out
of the sphere spectrum) are the same: the two passages below are inverse to each other.

## Main definitions

* `FoundationalLemmas.SymmetricRing.toSmashMonoid`, `toRingSpectrum`: the two passages.
* `FoundationalLemmas.SymmetricRing.ringSpectrumEquiv`: they are inverse bijections.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.SymmetricSpectrum SSet.OpenCube Equiv Equiv.Perm

namespace FoundationalLemmas.SymmetricRing

noncomputable section

section

variable (R : SSet.SymmetricRingSpectrum.{u})

/-- The structure map `x, t ↦ μ_{n,1}(x, ι₁ t)` of a ring spectrum. -/
def ringσ (n : ℕ) : R.R n ⊗ Δ[1] ⟶ R.R (n + 1) :=
  (R.R n ◁ R.ι₁) ≫ R.μ n 1 (n + 1) rfl

/-- The iterated structure map of a ring spectrum is multiplication by the product of the
units. -/
theorem iter_ringσ (n : ℕ) (j : SimplexCategoryᵒᵖ) :
    ∀ (m : ℕ) (x : (R.R n).obj j) (v : Fin m → (Δ[1] : SSet.{u}).obj j),
      iterStructureMap (ringσ R) n j m x v = ringMul R j rfl x (unitPow R j m v) := by
  intro m
  induction m with
  | zero =>
    exact fun x _ => (ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_unit_right n) j)
      ⟨x, PUnit.unit⟩).symm
  | succ m ih =>
    intro x v
    refine (congrArg (fun z => ringMul R j rfl z (R.ι₁.app j (v (Fin.last m))))
      (ih x (Fin.init v))).trans ?_
    exact ringMul_assoc R j rfl rfl rfl _ _ _

/-- The symmetric spectrum underlying a symmetric ring spectrum. -/
def underlying : SSet.SymmetricSpectrum.{u} where
  X := R.R
  base := R.base
  act := R.act
  act_base := R.act_base
  σ := ringσ R
  σ_base n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨_, t⟩ =>
    ringMul_base_left R j rfl (R.ι₁.app j t))
  σ_boundary n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    change ringMul R j rfl x (R.ι₁.app j t.1) = ringBasePt R j (n + 1)
    rw [ι₁_of_not_interior R j t.1 fun h => h t.2, ringMul_base_right])
  equivariant n m γ τ j x v := by
    rw [iter_ringσ, iter_ringσ, unitPow_perm, ringMul_act, permCongr_finCongr_rfl]

/-- The products of the units on `S^m`, the basepoint going to the basepoint. -/
def unitExt (m : ℕ) (j : SimplexCategoryᵒᵖ) (o : Option (OpenCube.{u} m j)) : (R.R m).obj j :=
  o.elim (ringBasePt R j m) fun v => unitPow R j m v.1

/-- The products of the units at any tuple, normalized. -/
theorem unitExt_normalize (m : ℕ) (j : SimplexCategoryᵒᵖ)
    (v : Fin m → (Δ[1] : SSet.{u}).obj j) :
    unitExt R m j (normalize v) = unitPow R j m v := by
  by_cases h : ∀ i, CubeInterior j (v i)
  · rw [normalize, dif_pos h]
    rfl
  · rw [normalize, dif_neg h]
    exact (unitPow_of_not_interior R j m v h).symm

/-- The morphism `S → R` of the products of the units. -/
def unitHom : SSet.SymmetricSpectrum.Hom sphereSpectrum.{u} (underlying R) where
  app m :=
    { app j := TypeCat.ofHom (unitExt R m j)
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun o => by
        cases o with
        | none => exact NatTrans.naturality_apply (R.base m) θ PUnit.unit
        | some v =>
          exact (unitExt_normalize R m j' _).trans (unitPow_naturality R j θ m v.1).symm }
  base m := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  act m τ := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun o => by
    cases o with
    | none =>
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (R.act_base m τ) j) PUnit.unit).symm
    | some v => exact (unitExt_normalize R m j _).trans (unitPow_perm R j m τ v.1))
  σ m := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨o, t⟩ => by
    cases o with
    | none => exact (ringMul_base_left R j rfl _).symm
    | some v =>
      refine (unitExt_normalize R (m + 1) j (Fin.snoc (α := fun _ => _) v.1 t)).trans ?_
      rw [unitPow_succ, Fin.init_snoc, Fin.snoc_last]
      rfl)

/-- `(1 × χ_{1,q}) (1 × χ_{q,1}) = 1`. -/
theorem leftLaw_inverse (p q : ℕ) :
    blockSum p (q + 1) (1, blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) *
        blockSum p (q + 1) (1, blockShuffleTo q 1 (q + 1) rfl) = 1 := by
  rw [← map_mul, Prod.mk_mul_mk, one_mul, blockShuffleTo_mul_blockShuffleTo q 1 (q + 1) rfl,
    blockSum_one_one]

/-- The second bilinearity law of the multiplication, read on simplices. -/
theorem ringMul_leftLaw (p q : ℕ) (j : SimplexCategoryᵒᵖ) (x : (R.R p).obj j) (y : (R.R q).obj j)
    (t : (Δ[1] : SSet.{u}).obj j) :
    ringMul R j rfl (ringMul R j rfl x y) (R.ι₁.app j t) =
      (R.act (p + q + 1) (blockSum p (q + 1)
          (1, blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom.app j
        (ringMul R j (Nat.add_right_comm p 1 q) (ringMul R j rfl x (R.ι₁.app j t)) y) := by
  rw [ringMul_assoc R j rfl (Nat.add_comm 1 q) (Nat.add_right_comm p 1 q) x (R.ι₁.app j t) y,
    ringMul_central R j rfl]
  conv_rhs => rw [← ringAct_one R j p x, ringMul_act, permCongr_finCongr_rfl, ← ringAct_mul,
    leftLaw_inverse, ringAct_one]
  exact ringMul_assoc R j rfl rfl rfl _ _ _

/-- The multiplication as a bimorphism. -/
def mulBimorphism : Bimorphism (underlying R) (underlying R) (underlying R) where
  b := R.μ
  base_left := R.μ_base_left
  base_right := R.μ_base_right
  equivariant := R.μ_equivariant
  σ_right _ _ := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y, t⟩ =>
    (ringMul_assoc R j rfl rfl rfl x y (R.ι₁.app j t)).symm)
  σ_left p q := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, t⟩ =>
    ringMul_leftLaw R p q j x y t)

/-- The monoid for the smash product of a symmetric ring spectrum. -/
def toSmashMonoid : SmashMonoid.{u} where
  X := underlying R
  mul := mulBimorphism R
  one := unitHom R
  mul_assoc := R.μ_assoc
  mul_one p q j x v := (iter_ringσ R p j q x v.1).symm
  one_mul p q j x v := (ringMul_unitPow_left R j p x q v.1).trans
    (congrArg (fun z => (R.act (p + q) (blockShuffleTo p q (p + q) rfl)).hom.app j z)
      (iter_ringσ R p j q x v.1).symm)

end

section

variable (M : SmashMonoid.{u})

/-- The symmetric ring spectrum of a monoid for the smash product: the units are the values of
the unit morphism in levels `0` and `1`. -/
def toRingSpectrum : SSet.SymmetricRingSpectrum.{u} where
  R := M.X.X
  base := M.X.base
  act := M.X.act
  act_base := M.X.act_base
  μ := M.mul.b
  μ_base_left := M.mul.base_left
  μ_base_right := M.mul.base_right
  μ_equivariant := M.mul.equivariant
  ι₀ := sphereLevelι₀.{u} ≫ M.one.app 0
  ι₁ := sphereLevelι₁.{u} ≫ M.one.app 1
  ι₁_boundary := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun t => by
    change (M.one.app 1).app j (normalize fun _ => t.1) = _
    rw [show normalize (fun _ : Fin 1 => t.1) = none from dif_neg fun h => h 0 t.2]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.one.base 1) j) PUnit.unit)
  μ_assoc := M.mul_assoc
  μ_unit_left n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨_, x⟩ => by
    refine (M.one_mul n 0 j x ⟨Fin.elim0, fun i => i.elim0⟩).trans ?_
    have h : blockShuffle n 0 = 1 :=
      (permCongr_finCongr_rfl rfl _).symm.trans (blockShuffleTo_zero_right n n rfl)
    rw [h, map_one]
    rfl)
  μ_unit_right n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ =>
    M.mul_one n 0 j x ⟨Fin.elim0, fun i => i.elim0⟩)
  μ_central n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    change (M.X.act (n + 1) (blockShuffle n 1)).hom.app j
        ((M.mul.b n 1 (n + 1) rfl).app j ⟨x, (M.one.app 1).app j (normalize fun _ => t)⟩) =
      (M.mul.b 1 n (n + 1) (Nat.add_comm 1 n)).app j
        ⟨(M.one.app 1).app j (normalize fun _ => t), x⟩
    by_cases h : CubeInterior j t
    · rw [show normalize (fun _ : Fin 1 => t) = Option.some ⟨fun _ => t, fun _ => h⟩ from
        dif_pos fun _ => h, M.mul_one, M.one_mul]
    · rw [show normalize (fun _ : Fin 1 => t) = none from dif_neg fun h' => h (h' 0)]
      have e : (M.one.app 1).app j none = basePt M.X 1 j :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (M.one.base 1) j) PUnit.unit
      rw [e]
      refine ((congrArg (fun z => (M.X.act (n + 1) (blockShuffle n 1)).hom.app j z)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (M.mul.base_right n 1 (n + 1) rfl) j)
          ⟨x, PUnit.unit⟩)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (M.X.act_base (n + 1) _) j)
          PUnit.unit)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (M.mul.base_left 1 n (n + 1) (Nat.add_comm 1 n)) j) ⟨PUnit.unit, x⟩).symm)

/-- The structure map of a monoid for the smash product is multiplication by the unit. -/
theorem ringσ_toRingSpectrum : ringσ (toRingSpectrum M) = M.X.σ := by
  refine funext fun n => NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
      ?_)
  change (M.mul.b n 1 (n + 1) rfl).app j ⟨x, (M.one.app 1).app j (normalize fun _ => t)⟩ = _
  by_cases h : CubeInterior j t
  · rw [show normalize (fun _ : Fin 1 => t) = Option.some ⟨fun _ => t, fun _ => h⟩ from
      dif_pos fun _ => h]
    exact M.mul_one n 1 j x ⟨fun _ => t, fun _ => h⟩
  · rw [show normalize (fun _ : Fin 1 => t) = none from dif_neg fun h' => h (h' 0)]
    refine ((congrArg (fun z => (M.mul.b n 1 (n + 1) rfl).app j ⟨x, z⟩)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (M.one.base 1) j) PUnit.unit)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (M.mul.base_right n 1 (n + 1) rfl) j)
          ⟨x, PUnit.unit⟩)).trans (σ_of_not_interior M.X n j x t h).symm

/-- The unit morphism of a monoid for the smash product is the product of the units. -/
theorem one_app_some (m : ℕ) (j : SimplexCategoryᵒᵖ) : ∀ v : OpenCube.{u} m j,
    (M.one.app m).app j (some v) = unitPow (toRingSpectrum M) j m v.1 := by
  induction m with
  | zero =>
    intro v
    exact congrArg (fun w => (M.one.app 0).app j (some w))
      (Subtype.ext (funext fun i => i.elim0) : v = ⟨Fin.elim0, fun i => i.elim0⟩)
  | succ m ih =>
    intro v
    have h : ∀ i, CubeInterior j (Fin.init v.1 i) := fun i => v.2 i.castSucc
    have es : (sphereSpectrum.{u}.σ m).app j ⟨some ⟨Fin.init v.1, h⟩, v.1 (Fin.last m)⟩ =
        some v := by
      change normalize (Fin.snoc (α := fun _ => _) (Fin.init v.1) (v.1 (Fin.last m))) = _
      rw [Fin.snoc_init_self]
      exact dif_pos v.2
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (M.one.σ m) j)
      ⟨some ⟨Fin.init v.1, h⟩, v.1 (Fin.last m)⟩
    refine ((congrArg (fun o => (M.one.app (m + 1)).app j o) es).symm.trans e).trans ?_
    refine (congrArg (fun z => (M.X.σ m).app j ⟨z, v.1 (Fin.last m)⟩) (ih ⟨_, h⟩)).trans ?_
    rw [← ringσ_toRingSpectrum M]
    rfl

end

/-- Monoids for the smash product with the same components are equal. -/
theorem smashMonoid_ext {M N : SmashMonoid.{u}} (hX : M.X = N.X)
    (hb : HEq M.mul.b N.mul.b) (h1 : HEq M.one.app N.one.app) : M = N := by
  obtain ⟨X, ⟨b, _, _, _, _, _⟩, ⟨o, _, _, _⟩, _, _, _⟩ := M
  obtain ⟨X', ⟨b', _, _, _, _, _⟩, ⟨o', _, _, _⟩, _, _, _⟩ := N
  subst hX
  cases eq_of_heq hb
  cases eq_of_heq h1
  rfl

/-- Passing to a monoid for the smash product and back gives the ring spectrum back. -/
theorem toRingSpectrum_toSmashMonoid (R : SSet.SymmetricRingSpectrum.{u}) :
    toRingSpectrum (toSmashMonoid R) = R := by
  have h₀ : sphereLevelι₀.{u} ≫ (unitHom R).app 0 = R.ι₀ :=
    NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have h₁ : sphereLevelι₁.{u} ≫ (unitHom R).app 1 = R.ι₁ := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun t => ?_)
    change ((unitHom R).app 1).app j (normalize fun _ => t) = _
    by_cases h : CubeInterior j t
    · rw [show normalize (fun _ : Fin 1 => t) = Option.some ⟨fun _ => t, fun _ => h⟩ from
        dif_pos fun _ => h]
      exact unitPow_one R j fun _ => t
    · rw [show normalize (fun _ : Fin 1 => t) = none from dif_neg fun h' => h (h' 0)]
      exact (ι₁_of_not_interior R j t h).symm
  obtain ⟨L, base, act, ab, μ, m1, m2, m3, ι₀, ι₁, ib, m4, m5, m6, m7⟩ := R
  exact (SSet.SymmetricRingSpectrum.mk.injEq ..).mpr
    ⟨rfl, heq_of_eq rfl, heq_of_eq rfl, heq_of_eq rfl, heq_of_eq h₀, heq_of_eq h₁⟩

/-- A symmetric spectrum with its structure maps replaced by equal ones is itself. -/
theorem spectrum_mk_eq (X : SSet.SymmetricSpectrum.{u}) (σ : ∀ n, X.X n ⊗ Δ[1] ⟶ X.X (n + 1))
    (h : σ = X.σ) {h1 h2 h3} :
    (⟨X.X, X.base, X.act, X.act_base, σ, h1, h2, h3⟩ : SSet.SymmetricSpectrum.{u}) = X := by
  subst h
  rfl

/-- Passing to a ring spectrum and back gives the monoid for the smash product back. -/
theorem toSmashMonoid_toRingSpectrum (M : SmashMonoid.{u}) :
    toSmashMonoid (toRingSpectrum M) = M := by
  have hσ := ringσ_toRingSpectrum M
  have hX : underlying (toRingSpectrum M) = M.X := spectrum_mk_eq M.X _ hσ
  refine smashMonoid_ext hX (heq_of_eq rfl) (heq_of_eq (funext fun m => ?_))
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun o => ?_)
  cases o with
  | none =>
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (M.one.base m) j) PUnit.unit).symm
  | some v => exact (one_app_some M m j v).symm

/-- Symmetric ring spectra are the monoids for the smash product. -/
def ringSpectrumEquiv : SSet.SymmetricRingSpectrum.{u} ≃ SmashMonoid.{u} :=
  ⟨toSmashMonoid, toRingSpectrum, toRingSpectrum_toSmashMonoid, toSmashMonoid_toRingSpectrum⟩

end

end FoundationalLemmas.SymmetricRing
