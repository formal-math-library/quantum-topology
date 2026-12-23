import Canon.LieSuper.Basic

/-!
# Brackets that map to a Lie superalgebra

Let `S` be a subspace of a module `M` with two submodules `p 0`, `p 1` and a binary operation `b`
under which `S` is closed, and let `φ` be a linear map from `S` to a Lie superalgebra `g` that
sends homogeneous elements to homogeneous elements of the same degree and `b x y` to
`[φ x, φ y]`.  Then `b` is super-antisymmetric and satisfies the super Jacobi identity on the
homogeneous elements of `S`, up to elements of the kernel of `φ`:
`LieSuperalgebraB.skew_mem_of_map` and `LieSuperalgebraB.jacobi_mem_of_map`.
-/

namespace LieSuperalgebraB

variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  (g : LieSuperalgebraB R L) {p : ZMod 2 → Submodule R M} {b : M → M → M} {S Z : Submodule R M}

include g in
/-- A bracket that maps to the bracket of a Lie superalgebra is super-antisymmetric up to the
kernel of the map. -/
theorem skew_mem_of_map (hcl : ∀ x ∈ S, ∀ y ∈ S, b x y ∈ S) (φ : S →ₗ[R] L)
    (hker : ∀ x : S, φ x = 0 ↔ (x : M) ∈ Z)
    (hpart : ∀ (i : ZMod 2) (x : S), (x : M) ∈ p i → φ x ∈ g.part i)
    (hbr : ∀ x y z : S, (z : M) = b x y → φ z = g.bracket (φ x) (φ y))
    {i j : ZMod 2} {x y : M} (hx : x ∈ S) (hy : y ∈ S) (hxi : x ∈ p i) (hyj : y ∈ p j) :
    b x y + (-1 : R) ^ (i.val * j.val) • b y x ∈ Z := by
  have hxy := hcl x hx y hy
  have hyx := hcl y hy x hx
  have hmem : b x y + (-1 : R) ^ (i.val * j.val) • b y x ∈ S :=
    S.add_mem hxy (S.smul_mem _ hyx)
  refine (hker ⟨_, hmem⟩).1 ?_
  have e : (⟨_, hmem⟩ : S) = ⟨b x y, hxy⟩ + (-1 : R) ^ (i.val * j.val) • ⟨b y x, hyx⟩ := rfl
  rw [e, map_add, map_smul, hbr ⟨x, hx⟩ ⟨y, hy⟩ ⟨b x y, hxy⟩ rfl,
    hbr ⟨y, hy⟩ ⟨x, hx⟩ ⟨b y x, hyx⟩ rfl,
    g.bracket_skew i j _ _ (hpart i ⟨x, hx⟩ hxi) (hpart j ⟨y, hy⟩ hyj), neg_add_cancel]

include g in
/-- A bracket that maps to the bracket of a Lie superalgebra satisfies the super Jacobi identity
up to the kernel of the map. -/
theorem jacobi_mem_of_map (hcl : ∀ x ∈ S, ∀ y ∈ S, b x y ∈ S) (φ : S →ₗ[R] L)
    (hker : ∀ x : S, φ x = 0 ↔ (x : M) ∈ Z)
    (hpart : ∀ (i : ZMod 2) (x : S), (x : M) ∈ p i → φ x ∈ g.part i)
    (hbr : ∀ x y z : S, (z : M) = b x y → φ z = g.bracket (φ x) (φ y))
    {i j k : ZMod 2} {x y z : M} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxi : x ∈ p i) (hyj : y ∈ p j) (hzk : z ∈ p k) :
    (-1 : R) ^ (k.val * i.val) • b x (b y z) + (-1 : R) ^ (j.val * k.val) • b z (b x y) +
      (-1 : R) ^ (i.val * j.val) • b y (b z x) ∈ Z := by
  have hyz := hcl y hy z hz
  have hxy := hcl x hx y hy
  have hzx := hcl z hz x hx
  have h1 := hcl x hx _ hyz
  have h2 := hcl z hz _ hxy
  have h3 := hcl y hy _ hzx
  have hmem : (-1 : R) ^ (k.val * i.val) • b x (b y z) +
      (-1 : R) ^ (j.val * k.val) • b z (b x y) + (-1 : R) ^ (i.val * j.val) • b y (b z x) ∈ S :=
    S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2)) (S.smul_mem _ h3)
  refine (hker ⟨_, hmem⟩).1 ?_
  have e : (⟨_, hmem⟩ : S) = (-1 : R) ^ (k.val * i.val) • ⟨b x (b y z), h1⟩ +
      (-1 : R) ^ (j.val * k.val) • ⟨b z (b x y), h2⟩ +
      (-1 : R) ^ (i.val * j.val) • ⟨b y (b z x), h3⟩ := rfl
  rw [e, map_add, map_add, map_smul, map_smul, map_smul,
    hbr ⟨x, hx⟩ ⟨b y z, hyz⟩ ⟨b x (b y z), h1⟩ rfl, hbr ⟨y, hy⟩ ⟨z, hz⟩ ⟨b y z, hyz⟩ rfl,
    hbr ⟨z, hz⟩ ⟨b x y, hxy⟩ ⟨b z (b x y), h2⟩ rfl, hbr ⟨x, hx⟩ ⟨y, hy⟩ ⟨b x y, hxy⟩ rfl,
    hbr ⟨y, hy⟩ ⟨b z x, hzx⟩ ⟨b y (b z x), h3⟩ rfl, hbr ⟨z, hz⟩ ⟨x, hx⟩ ⟨b z x, hzx⟩ rfl]
  exact g.jacobi i j k _ _ _ (hpart i ⟨x, hx⟩ hxi) (hpart j ⟨y, hy⟩ hyj) (hpart k ⟨z, hz⟩ hzk)

end LieSuperalgebraB
