/-
The cohomology of the total complex of a first-quadrant double complex.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Double complexes and their total cohomology

A double complex has modules `K.X p q`, a vertical differential `d` that raises `q` and a horizontal
one `δ` that raises `p`; the two commute.  An element of the total complex is a family `x p q`, with
the differential `(D x) p q = (-1)^p d (x p (q - 1)) + δ (x (p - 1) q)`.  The cohomology of degree
`n` is that of the families which vanish for `p + q ≠ n`.

## Main definitions

* `FurtherNotions.WeightFiltration.DoubleComplex k`: double complexes of `k`-modules.
* `FurtherNotions.WeightFiltration.DoubleComplex.totalD`: the differential of the total complex.
* `FurtherNotions.WeightFiltration.DoubleComplex.Cohomology`: the cohomology of the total complex.
* `FurtherNotions.WeightFiltration.DoubleComplex.Hom`: maps of double complexes, with the maps
  `FurtherNotions.WeightFiltration.DoubleComplex.Hom.map` on cohomology.
-/

namespace FurtherNotions.WeightFiltration

universe u v v' v'' v'''

/-- A **double complex** of modules in the first quadrant, with commuting differentials. -/
structure DoubleComplex (k : Type u) [CommRing k] where
  /-- The module of bidegree `(p, q)`. -/
  X : ℕ → ℕ → Type v
  /-- The addition. -/
  [addCommGroup : ∀ p q, AddCommGroup (X p q)]
  /-- The scalar multiplication. -/
  [module : ∀ p q, Module k (X p q)]
  /-- The vertical differential. -/
  d : ∀ p q, X p q →ₗ[k] X p (q + 1)
  /-- The horizontal differential. -/
  δ : ∀ p q, X p q →ₗ[k] X (p + 1) q
  d_d : ∀ p q x, d p (q + 1) (d p q x) = 0
  δ_δ : ∀ p q x, δ (p + 1) q (δ p q x) = 0
  δ_d : ∀ p q x, δ p (q + 1) (d p q x) = d (p + 1) q (δ p q x)

namespace DoubleComplex

variable {k : Type u} [CommRing k]

instance (K : DoubleComplex.{u, v} k) (p q : ℕ) : AddCommGroup (K.X p q) := K.addCommGroup p q

instance (K : DoubleComplex.{u, v} k) (p q : ℕ) : Module k (K.X p q) := K.module p q

section

variable (K : DoubleComplex.{u, v} k)

/-- The families with one element of each bidegree. -/
abbrev Total : Type v := ∀ p q, K.X p q

/-- The vertical part of the total differential, with its sign. -/
def vertical : K.Total →ₗ[k] K.Total where
  toFun x p q := match q with
    | 0 => 0
    | q + 1 => (-1 : k) ^ p • K.d p q (x p q)
  map_add' x y := by
    funext p q
    cases q <;> simp
  map_smul' c x := by
    funext p q
    cases q <;> simp [smul_comm c]

/-- The horizontal part of the total differential. -/
def horizontal : K.Total →ₗ[k] K.Total where
  toFun x p q := match p with
    | 0 => 0
    | p + 1 => K.δ p q (x p q)
  map_add' x y := by
    funext p q
    cases p <;> simp
  map_smul' c x := by
    funext p q
    cases p <;> simp

/-- The differential of the total complex. -/
def totalD : K.Total →ₗ[k] K.Total :=
  K.vertical + K.horizontal

variable {K}

/-- The vertical part of the differential has no components of bidegree `(p, 0)`. -/
@[simp] theorem vertical_zero (x : K.Total) (p : ℕ) : K.vertical x p 0 = 0 := rfl

/-- The component of bidegree `(p, q + 1)` of the vertical part is `(-1)^p d (x p q)`. -/
@[simp] theorem vertical_succ (x : K.Total) (p q : ℕ) :
    K.vertical x p (q + 1) = (-1 : k) ^ p • K.d p q (x p q) := rfl

/-- The horizontal part of the differential has no components of bidegree `(0, q)`. -/
@[simp] theorem horizontal_zero (x : K.Total) (q : ℕ) : K.horizontal x 0 q = 0 := rfl

/-- The component of bidegree `(p + 1, q)` of the horizontal part is `δ (x p q)`. -/
@[simp] theorem horizontal_succ (x : K.Total) (p q : ℕ) :
    K.horizontal x (p + 1) q = K.δ p q (x p q) := rfl

/-- The total differential is the sum of its vertical and its horizontal part. -/
theorem totalD_apply (x : K.Total) (p q : ℕ) :
    K.totalD x p q = K.vertical x p q + K.horizontal x p q := rfl

/-- The total differential has no component of bidegree `(0, 0)`. -/
@[simp] theorem totalD_zero_zero (x : K.Total) : K.totalD x 0 0 = 0 := by
  simp [totalD_apply]

/-- The component of bidegree `(0, q + 1)` of the total differential. -/
@[simp] theorem totalD_zero_succ (x : K.Total) (q : ℕ) :
    K.totalD x 0 (q + 1) = K.d 0 q (x 0 q) := by
  simp [totalD_apply]

/-- The component of bidegree `(p + 1, 0)` of the total differential. -/
@[simp] theorem totalD_succ_zero (x : K.Total) (p : ℕ) :
    K.totalD x (p + 1) 0 = K.δ p 0 (x p 0) := by
  simp [totalD_apply]

/-- The component of bidegree `(p + 1, q + 1)` of the total differential. -/
@[simp] theorem totalD_succ_succ (x : K.Total) (p q : ℕ) :
    K.totalD x (p + 1) (q + 1) =
      (-1 : k) ^ (p + 1) • K.d (p + 1) q (x (p + 1) q) + K.δ p (q + 1) (x p (q + 1)) := by
  simp [totalD_apply]

/-- The square of the total differential is zero. -/
@[simp] theorem totalD_totalD (x : K.Total) : K.totalD (K.totalD x) = 0 := by
  funext p q
  rcases p with _ | _ | p <;> rcases q with _ | _ | q <;>
    simp [K.d_d, K.δ_δ, K.δ_d, pow_succ]

variable (K)

/-- The families of total degree `n`: those that vanish for `p + q ≠ n`. -/
def homogeneous (n : ℕ) : Submodule k K.Total where
  carrier := {x | ∀ p q, p + q ≠ n → x p q = 0}
  add_mem' hx hy p q h := by simp [hx p q h, hy p q h]
  zero_mem' p q _ := rfl
  smul_mem' c x hx p q h := by simp [hx p q h]

/-- The cocycles of degree `n` of the total complex. -/
def cocycles (n : ℕ) : Submodule k K.Total :=
  K.homogeneous n ⊓ LinearMap.ker K.totalD

/-- The coboundaries of degree `n` of the total complex; there are none in degree `0`. -/
def coboundaries (n : ℕ) : Submodule k K.Total where
  carrier := {x | ∃ y, (∀ p q, p + q + 1 ≠ n → y p q = 0) ∧ K.totalD y = x}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, fun p q h => by simp [hx p q h, hy p q h], map_add _ _ _⟩
  zero_mem' := ⟨0, fun _ _ _ => rfl, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨c • x, fun p q h => by simp [hx p q h], map_smul _ _ _⟩

/-- The **cohomology** of degree `n` of the total complex. -/
abbrev Cohomology (n : ℕ) : Type v :=
  K.cocycles n ⧸ (K.coboundaries n).submoduleOf (K.cocycles n)

variable {K}

/-- The cocycles of degree `n` are the families of total degree `n` with differential zero. -/
theorem mem_cocycles {n : ℕ} {x : K.Total} :
    x ∈ K.cocycles n ↔ (∀ p q, p + q ≠ n → x p q = 0) ∧ K.totalD x = 0 := Iff.rfl

/-- The coboundaries of degree `n` are the differentials of the families that vanish for
`p + q + 1 ≠ n`. -/
theorem mem_coboundaries {n : ℕ} {x : K.Total} :
    x ∈ K.coboundaries n ↔ ∃ y, (∀ p q, p + q + 1 ≠ n → y p q = 0) ∧ K.totalD y = x := Iff.rfl

/-- The differential raises the degree by one. -/
theorem totalD_mem_homogeneous {n : ℕ} {x : K.Total} (hx : ∀ p q, p + q + 1 ≠ n → x p q = 0) :
    K.totalD x ∈ K.homogeneous n := by
  intro p q h
  rcases p with _ | p <;> rcases q with _ | q
  · simp
  · simp [hx 0 q (by omega)]
  · simp [hx p 0 (by omega)]
  · simp [hx (p + 1) q (by omega), hx p (q + 1) (by omega)]

/-- Coboundaries are cocycles. -/
theorem coboundaries_le_cocycles (n : ℕ) : K.coboundaries n ≤ K.cocycles n := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨totalD_mem_homogeneous hy, totalD_totalD y⟩

end

/-- A **map of double complexes**. -/
structure Hom (K : DoubleComplex.{u, v} k) (L : DoubleComplex.{u, v'} k) where
  /-- The map in each bidegree. -/
  f : ∀ p q, K.X p q →ₗ[k] L.X p q
  f_d : ∀ p q x, f p (q + 1) (K.d p q x) = L.d p q (f p q x)
  f_δ : ∀ p q x, f (p + 1) q (K.δ p q x) = L.δ p q (f p q x)

namespace Hom

variable {K : DoubleComplex.{u, v} k} {L : DoubleComplex.{u, v'} k} {M : DoubleComplex.{u, v''} k}

/-- The map of the families. -/
def total (φ : Hom K L) : K.Total →ₗ[k] L.Total where
  toFun x p q := φ.f p q (x p q)
  map_add' x y := by
    funext p q
    simp
  map_smul' c x := by
    funext p q
    simp

/-- The map of the families acts on each component. -/
@[simp] theorem total_apply (φ : Hom K L) (x : K.Total) (p q : ℕ) :
    φ.total x p q = φ.f p q (x p q) := rfl

/-- The map of the families commutes with the total differentials. -/
theorem total_totalD (φ : Hom K L) (x : K.Total) : φ.total (K.totalD x) = L.totalD (φ.total x) := by
  funext p q
  rcases p with _ | p <;> rcases q with _ | q <;> simp [φ.f_d, φ.f_δ]

/-- A map of double complexes takes cocycles to cocycles. -/
theorem total_mem_cocycles (φ : Hom K L) {n : ℕ} {x : K.Total} (hx : x ∈ K.cocycles n) :
    φ.total x ∈ L.cocycles n := by
  rw [mem_cocycles] at hx ⊢
  exact ⟨fun p q h => by simp [hx.1 p q h], by rw [← total_totalD, hx.2, map_zero]⟩

/-- A map of double complexes takes coboundaries to coboundaries. -/
theorem total_mem_coboundaries (φ : Hom K L) {n : ℕ} {x : K.Total} (hx : x ∈ K.coboundaries n) :
    φ.total x ∈ L.coboundaries n := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨φ.total y, fun p q h => by simp [hy p q h], (φ.total_totalD y).symm⟩

/-- The map on the cohomology of the total complexes. -/
def map (φ : Hom K L) (n : ℕ) : K.Cohomology n →ₗ[k] L.Cohomology n :=
  Submodule.mapQ _ _ (φ.total.restrict fun _ hx => φ.total_mem_cocycles hx)
    fun _ hx => φ.total_mem_coboundaries hx

/-- A commuting square of maps of double complexes commutes on the cohomology. -/
theorem map_comm {N : DoubleComplex.{u, v'''} k} {α : Hom K L} {β : Hom M N} {f : Hom K M}
    {f' : Hom L N} (h : ∀ p q x, β.f p q (f.f p q x) = f'.f p q (α.f p q x)) {n : ℕ}
    (x : K.Cohomology n) : β.map n (f.map n x) = f'.map n (α.map n x) := by
  induction x using Submodule.Quotient.induction_on with | _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => funext fun q => h p q _))

/-- The identity map. -/
@[simps] def id (K : DoubleComplex.{u, v} k) : Hom K K where
  f _ _ := LinearMap.id
  f_d _ _ _ := rfl
  f_δ _ _ _ := rfl

/-- The composite of two maps. -/
@[simps] def comp (ψ : Hom L M) (φ : Hom K L) : Hom K M where
  f p q := ψ.f p q ∘ₗ φ.f p q
  f_d p q x := by simp [φ.f_d, ψ.f_d]
  f_δ p q x := by simp [φ.f_δ, ψ.f_δ]

end Hom

end DoubleComplex

end FurtherNotions.WeightFiltration
