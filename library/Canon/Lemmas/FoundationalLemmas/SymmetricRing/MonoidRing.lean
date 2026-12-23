import Canon.Lemmas.FoundationalLemmas.SymmetricRing.RingSpectrum

/-!
# Spherical monoid rings

For a monoid `G` the spherical monoid ring `S[G]` has `G₊ ∧ Sⁿ` in level `n` and multiplies by
`(g, v)(h, w) = (g h, (v, w))`.  It is a symmetric ring spectrum, so a monoid for the smash
product, and that monoid is commutative exactly when `G` is.

## Main definitions

* `FoundationalLemmas.SymmetricRing.monoidRing`: the symmetric ring spectrum `S[G]`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.SymmetricSpectrum SSet.OpenCube Equiv Equiv.Perm

namespace FoundationalLemmas.SymmetricRing

noncomputable section

variable {G : Type u}

/-- The simplex `g ∧ x` of `G₊ ∧ Sⁿ`. -/
def tag {α : Type u} (g : G) (x : Option α) : Option (G × α) :=
  x.map (Prod.mk g)

/-- A based function on the sphere, applied to `G₊ ∧ Sⁿ`. -/
def tagMap {α β : Type u} (f : Option α → Option β) (x : Option (G × α)) : Option (G × β) :=
  x.bind fun gv => tag gv.1 (f (some gv.2))

/-- Based functions act compatibly with `g ∧ -`. -/
theorem tagMap_tag {α β : Type u} (f : Option α → Option β) (hf : f none = none) (g : G)
    (x : Option α) : tagMap f (tag g x) = tag g (f x) := by
  cases x with
  | none => exact (congrArg (tag g) hf).symm
  | some v => rfl

/-- Every simplex of `G₊ ∧ Sⁿ` is the basepoint or of the form `g ∧ v`. -/
theorem tagMap_id {α : Type u} (x : Option (G × α)) : tagMap id x = x := by
  cases x <;> rfl

/-- Composites of based functions. -/
theorem tagMap_comp {α β γ : Type u} (f : Option β → Option γ) (f' : Option α → Option β)
    (hf : f none = none) (x : Option (G × α)) : tagMap f (tagMap f' x) = tagMap (f ∘ f') x := by
  cases x with
  | none => rfl
  | some gv => exact tagMap_tag f hf gv.1 (f' (some gv.2))

variable (G) in
/-- The level `G₊ ∧ Sⁿ`. -/
def monoidLevel (n : ℕ) : SSet.{u} where
  obj j := Option (G × OpenCube.{u} n j)
  map θ := TypeCat.ofHom (tagMap ((sphereLevel.{u} n).map θ))
  map_id j := ConcreteCategory.hom_ext _ _ fun x => by
    change tagMap _ x = x
    exact (congrArg (tagMap · x)
      (funext fun o => ConcreteCategory.congr_hom ((sphereLevel.{u} n).map_id j) o)).trans
        (tagMap_id x)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    refine Eq.trans ?_ (tagMap_comp _ _ rfl x).symm
    exact congrArg (tagMap · x) (funext fun o =>
      ConcreteCategory.congr_hom ((sphereLevel.{u} n).map_comp θ θ') o)

variable [Monoid G]

/-- The product `(g ∧ v)(h ∧ w) = g h ∧ (v, w)`. -/
def monoidMulFun {n m p : ℕ} (e : n + m = p) {j : SimplexCategoryᵒᵖ}
    (x : Option (G × OpenCube.{u} n j)) (y : Option (G × OpenCube.{u} m j)) :
    Option (G × OpenCube.{u} p j) :=
  x.bind fun gv => y.bind fun hw => tag (gv.1 * hw.1) (OpenCube.mul e (some gv.2) (some hw.2))

/-- The product on `g ∧ x` and `h ∧ y`. -/
theorem monoidMulFun_tag {n m p : ℕ} (e : n + m = p) {j : SimplexCategoryᵒᵖ} (g h : G)
    (x : Option (OpenCube.{u} n j)) (y : Option (OpenCube.{u} m j)) :
    monoidMulFun e (tag g x) (tag h y) = tag (g * h) (OpenCube.mul e x y) := by
  cases x <;> cases y <;> rfl

/-- The product is absorbed by the basepoint. -/
theorem monoidMulFun_none {n m p : ℕ} (e : n + m = p) {j : SimplexCategoryᵒᵖ}
    (x : Option (G × OpenCube.{u} n j)) :
    monoidMulFun e x (none : Option (G × OpenCube.{u} m j)) = none := by
  cases x <;> rfl

variable (G) in
/-- The multiplication of the spherical monoid ring. -/
def monoidMul (n m p : ℕ) (e : n + m = p) :
    monoidLevel G n ⊗ monoidLevel G m ⟶ monoidLevel G p where
  app j := TypeCat.ofHom fun xy => monoidMulFun e xy.1 xy.2
  naturality j j' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => by
    change monoidMulFun e (tagMap _ x) (tagMap _ y) = tagMap _ (monoidMulFun e x y)
    cases x with
    | none => rfl
    | some gv =>
      cases y with
      | none => exact monoidMulFun_none e _
      | some hw =>
        refine (monoidMulFun_tag e _ _ _ _).trans ?_
        exact congrArg (tag (gv.1 * hw.1))
          (NatTrans.naturality_apply (sphereLevelμ.{u} n m p e) θ ⟨some gv.2, some hw.2⟩)

variable (G) in
/-- A permutation acting on `G₊ ∧ Sⁿ` through the sphere. -/
def monoidPerm (n : ℕ) (γ : Equiv.Perm (Fin n)) : monoidLevel G n ⟶ monoidLevel G n where
  app j := TypeCat.ofHom (tagMap ((sphereSpectrum.{u}.act n γ).hom.app j))
  naturality j j' θ := ConcreteCategory.hom_ext _ _ fun x => by
    refine (tagMap_comp _ _ rfl x).trans (Eq.trans ?_ (tagMap_comp _ _ rfl x).symm)
    exact congrArg (tagMap · x) (funext fun o =>
      NatTrans.naturality_apply (sphereSpectrum.{u}.act n γ).hom θ o)

omit [Monoid G] in
/-- The action of a product of permutations. -/
theorem monoidPerm_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    monoidPerm G n δ ≫ monoidPerm G n γ = monoidPerm G n (γ * δ) :=
  NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    (tagMap_comp _ _ rfl x).trans (congrArg (tagMap · x) (funext fun o =>
      (act_mul_apply sphereSpectrum.{u} n γ δ j o).symm)))

omit [Monoid G] in
/-- The identity permutation acts trivially. -/
theorem monoidPerm_one (n : ℕ) : monoidPerm G n 1 = 𝟙 _ :=
  NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (tagMap · x) (show ⇑(ConcreteCategory.hom
        ((sphereSpectrum.{u}.act n 1).hom.app j)) = (id : Option (OpenCube.{u} n j) → _) from
      funext fun o => ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg Iso.hom (map_one (sphereSpectrum.{u}.act n))) j) o)).trans (tagMap_id x))

variable (G) in
/-- The spherical monoid ring `S[G]`. -/
def monoidRing : SSet.SymmetricRingSpectrum.{u} where
  R := monoidLevel G
  base n := { app _ := TypeCat.ofHom fun _ => none }
  act n :=
    { toFun γ := { hom := monoidPerm G n γ, inv := monoidPerm G n γ⁻¹
                   hom_inv_id := by rw [monoidPerm_mul, inv_mul_cancel, monoidPerm_one]
                   inv_hom_id := by rw [monoidPerm_mul, mul_inv_cancel, monoidPerm_one] }
      map_one' := Iso.ext (monoidPerm_one n)
      map_mul' γ δ := Iso.ext (monoidPerm_mul n γ δ).symm }
  act_base _ _ := rfl
  μ := monoidMul G
  μ_base_left _ _ _ _ := rfl
  μ_base_right n m k e := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ =>
    monoidMulFun_none e x)
  μ_equivariant n m k e γ τ := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _
    fun ⟨x, y⟩ => by
      change monoidMulFun e (tagMap _ x) (tagMap _ y) = tagMap _ (monoidMulFun e x y)
      cases x with
      | none => rfl
      | some gv =>
        cases y with
        | none => exact monoidMulFun_none e _
        | some hw =>
          refine (monoidMulFun_tag e _ _ _ _).trans ?_
          exact congrArg (tag (gv.1 * hw.1)) (ConcreteCategory.congr_hom (NatTrans.congr_app
            (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_equivariant n m k e γ τ) j)
              ⟨some gv.2, some hw.2⟩))
  ι₀ :=
    { app j := TypeCat.ofHom fun _ => tag 1 ((sphereLevelι₀.{u}).app j PUnit.unit)
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun _ =>
        (congrArg (tag 1) (NatTrans.naturality_apply sphereLevelι₀.{u} θ PUnit.unit)).trans
          (tagMap_tag _ rfl _ _).symm }
  ι₁ :=
    { app j := TypeCat.ofHom fun t => tag 1 ((sphereLevelι₁.{u}).app j t)
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun t =>
        (congrArg (tag 1) (NatTrans.naturality_apply sphereLevelι₁.{u} θ t)).trans
          (tagMap_tag _ rfl _ _).symm }
  ι₁_boundary := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun t =>
    congrArg (tag (1 : G)) (dif_neg fun h => h 0 t.2 :
      normalize (fun _ : Fin 1 => t.1) = none))
  μ_assoc n m p := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _
    fun ⟨⟨x, y⟩, z⟩ => by
      change monoidMulFun rfl (monoidMulFun rfl x y) z =
        monoidMulFun _ x (monoidMulFun rfl y z)
      cases x with
      | none => rfl
      | some gv =>
        cases y with
        | none => rfl
        | some hw =>
          cases z with
          | none => exact (monoidMulFun_none _ _).trans (monoidMulFun_none _ _).symm
          | some kz =>
            change monoidMulFun _ _ (tag kz.1 (some kz.2)) =
              monoidMulFun _ (tag gv.1 (some gv.2)) _
            rw [show monoidMulFun rfl (some gv) (some hw) = tag (gv.1 * hw.1)
                (OpenCube.mul rfl (some gv.2) (some hw.2)) from rfl,
              show monoidMulFun rfl (some hw) (some kz) = tag (hw.1 * kz.1)
                (OpenCube.mul rfl (some hw.2) (some kz.2)) from rfl,
              monoidMulFun_tag, monoidMulFun_tag, mul_assoc]
            exact congrArg (tag _) (ConcreteCategory.congr_hom (NatTrans.congr_app
              (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_assoc n m p) j)
                ⟨⟨some gv.2, some hw.2⟩, some kz.2⟩))
  μ_unit_left n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨_, x⟩ => by
    change monoidMulFun (Nat.zero_add n) (tag 1 ((sphereLevelι₀.{u}).app j PUnit.unit)) x = x
    cases x with
    | none => exact monoidMulFun_none _ _
    | some gv =>
      refine (monoidMulFun_tag _ 1 gv.1 _ (some gv.2)).trans ?_
      rw [one_mul]
      exact congrArg (tag gv.1) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_unit_left n) j) ⟨PUnit.unit, some gv.2⟩))
  μ_unit_right n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ => by
    change monoidMulFun (rfl : n + 0 = n) x (tag 1 ((sphereLevelι₀.{u}).app j PUnit.unit)) = x
    cases x with
    | none => rfl
    | some gv =>
      refine (monoidMulFun_tag _ gv.1 1 (some gv.2) _).trans ?_
      rw [mul_one]
      exact congrArg (tag gv.1) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_unit_right n) j) ⟨some gv.2, PUnit.unit⟩))
  μ_central n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    change tagMap _ (monoidMulFun rfl x (tag 1 ((sphereLevelι₁.{u}).app j t))) =
      monoidMulFun _ (tag 1 ((sphereLevelι₁.{u}).app j t)) x
    cases x with
    | none => exact (monoidMulFun_none _ _).symm
    | some gv =>
      change tagMap _ (monoidMulFun rfl (tag gv.1 (some gv.2)) _) =
        monoidMulFun _ _ (tag gv.1 (some gv.2))
      erw [monoidMulFun_tag, monoidMulFun_tag, tagMap_tag _ rfl, mul_one, one_mul]
      exact congrArg (tag gv.1) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_central n) j) ⟨some gv.2, t⟩))

/-- In level `0` the monoid for the smash product of `S[G]` multiplies as `G` does. -/
theorem monoidRing_mul_zero (g h : G) (j : SimplexCategoryᵒᵖ) (v : OpenCube.{u} 0 j) :
    ((toSmashMonoid (monoidRing G)).mul.b 0 0 0 rfl).app j ⟨some (g, v), some (h, v)⟩ =
      some (g * h, v) := by
  refine (monoidMulFun_tag rfl g h (some v) (some v)).trans ?_
  exact congrArg (fun w => some (g * h, w)) (Subtype.ext (funext fun i => i.elim0))

/-- Elements of `G` that do not commute make the monoid for the smash product of `S[G]` fail to
commute up to the shuffle. -/
theorem monoidRing_not_mul_comm {g h : G} (hgh : g * h ≠ h * g) :
    ¬ ∀ p q, lift (snd _ _) (fst _ _) ≫
        (toSmashMonoid (monoidRing G)).mul.b q p (p + q) (Nat.add_comm q p) =
      (toSmashMonoid (monoidRing G)).mul.b p q (p + q) rfl ≫
        ((toSmashMonoid (monoidRing G)).X.act (p + q) (blockShuffle p q)).hom := by
  intro hc
  let v : OpenCube.{u} 0 (op ⦋0⦌) := ⟨Fin.elim0, fun i => i.elim0⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (hc 0 0) (op ⦋0⦌))
    ⟨some (g, v), some (h, v)⟩
  rw [show blockShuffle 0 0 = 1 from Equiv.ext fun i => i.elim0, map_one] at e
  refine hgh ?_
  exact (congrArg Prod.fst (Option.some.inj (((monoidRing_mul_zero h g _ v).symm.trans e).trans
    (monoidRing_mul_zero g h _ v)))).symm

/-- A monoid for the smash product need not be commutative: the spherical monoid ring of the
permutations of three letters is one that is not. -/
theorem exists_smashMonoid_not_mul_comm :
    ∃ M : SmashMonoid.{0}, ¬ ∀ p q,
      lift (snd _ _) (fst _ _) ≫ M.mul.b q p (p + q) (Nat.add_comm q p) =
        M.mul.b p q (p + q) rfl ≫ (M.X.act (p + q) (blockShuffle p q)).hom :=
  ⟨toSmashMonoid (monoidRing (Equiv.Perm (Fin 3))),
    monoidRing_not_mul_comm (g := Equiv.swap 0 1) (h := Equiv.swap 1 2) (by decide)⟩

end

end FoundationalLemmas.SymmetricRing
