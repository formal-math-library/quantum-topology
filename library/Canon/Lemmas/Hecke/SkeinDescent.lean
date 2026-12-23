import Canon.Hecke.BraidHom
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Hecke.Generators
import Canon.Lemmas.Hecke.IsOcneanuTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Skein functions on the braid group descend to the Hecke algebra

Let `π : B_n → H_n` be a monoid homomorphism from Artin's braid group to the Hecke algebra with
quadratic relation `T² = a T + 1` that sends each Artin generator `σ i` to `T i`.

* `HeckeAlgebraB.span_range_of_map_σ`: the images of the braids span the Hecke algebra.
* `HeckeAlgebraB.exists_unique_skein_descent`: a function `h` on the braid group with values in a
  module that satisfies the skein relation `h (x σᵢ y) - h (x σᵢ⁻¹ y) = a • h (x y)` is `h̄ ∘ π`
  for a unique linear map `h̄` on the Hecke algebra.

The linear map is obtained from the action of the Hecke algebra on the module of all functions
with the skein relation, where `T i` acts as right translation by `σ i`.

The second half of the file applies this to `HeckeAlgebraB.braidHom` and to functions on the braids
with any number of strands:

* `HeckeAlgebraB.braidHom_σ`, `HeckeAlgebraB.braidHom_σ_inv`, `HeckeAlgebraB.incl_braidHom`: the
  values of the canonical homomorphism on generators and its compatibility with the towers.
* `HeckeAlgebraB.map_mul_comm_of_map_σ`: a linear map that is a class function on the images of the
  braids is a trace.
* `HeckeAlgebraB.eq_ocneanuTrace_of_skein_of_markov`: a function on braids that is invariant under
  conjugation and stabilisation, normalised, and satisfies the skein relation
  `v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = a P(x y)` is the Ocneanu trace of the image of the braid,
  multiplied by `v ^ (e - n + 1) * τ ^ (1 - n)` on braids with `n` strands and exponent sum `e`.
* `HeckeAlgebraB.normalisedTrace`, `HeckeAlgebraB.normalisedTrace_eq_of_markovEquiv`,
  `HeckeAlgebraB.normalisedTrace_skein`, `HeckeAlgebraB.normalisedTrace_one`: conversely, the
  Ocneanu trace with parameter `τ`, normalised in this way, is constant on Markov classes,
  satisfies the skein relation and is `1` at the braid on one strand.
-/

open Braid

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a : R) (n : ℕ)

/-- The Hecke algebra is spanned by the images of the braids under a monoid homomorphism that
sends the Artin generators to the generators. -/
theorem span_range_of_map_σ (π : BraidGroup n →* HeckeAlgebraB R a 1 n)
    (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i) : Submodule.span R (Set.range π) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Induced.induction_left with
  | h1 => exact Submodule.subset_span ⟨1, map_one π⟩
  | hadd x y hx hy => exact Submodule.add_mem _ hx hy
  | hsmul r x hx => exact Submodule.smul_mem _ r hx
  | hmul i x hx =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨β, rfl⟩ := hy
      exact Submodule.subset_span ⟨BraidGroup.σ i * β, by rw [map_mul, hπ]⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- Two linear maps on the Hecke algebra that agree on the images of all braids are equal. -/
theorem linearMap_ext_of_map_σ {M : Type*} [AddCommMonoid M] [Module R M]
    (π : BraidGroup n →* HeckeAlgebraB R a 1 n) (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i)
    {f g : HeckeAlgebraB R a 1 n →ₗ[R] M} (h : ∀ β : BraidGroup n, f (π β) = g (π β)) :
    f = g := by
  apply LinearMap.ext_on (span_range_of_map_σ a n π hπ)
  rintro _ ⟨β, rfl⟩
  exact h β

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The module of the functions `f` on the braid group that satisfy the skein relation
`f (x σᵢ y) - f (x σᵢ⁻¹ y) = a • f (x y)`. -/
def skeinFunctions : Submodule R (BraidGroup n → M) where
  carrier := {f | ∀ (x y : BraidGroup n) (i : Fin (n - 1)),
    f (x * BraidGroup.σ i * y) - f (x * (BraidGroup.σ i)⁻¹ * y) = a • f (x * y)}
  add_mem' {f g} hf hg x y i := by
    simp only [Pi.add_apply, smul_add, ← hf x y i, ← hg x y i]
    abel
  zero_mem' x y i := by simp
  smul_mem' r f hf x y i := by
    simp only [Pi.smul_apply, ← smul_sub, hf x y i, smul_comm r a]

/-- Right translation by a braid, on the functions that satisfy the skein relation. -/
def skeinTranslate : BraidGroup n →* Module.End R (skeinFunctions (M := M) a n) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), fun x y i => by
        simpa only [mul_assoc] using f.2 x (y * g) i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    simp
  map_mul' g₁ g₂ := by
    ext f x
    simp [mul_assoc]

theorem skeinTranslate_apply (g : BraidGroup n) (f : skeinFunctions (M := M) a n)
    (x : BraidGroup n) : (skeinTranslate a n g f).1 x = f.1 (x * g) :=
  rfl

/-- The action of the Hecke algebra on the functions that satisfy the skein relation: the
generator `T i` acts as right translation by `σ i`. -/
noncomputable def skeinAction :
    HeckeAlgebraB R a 1 n →ₐ[R] Module.End R (skeinFunctions (M := M) a n) :=
  lift a 1 (fun i => skeinTranslate a n (BraidGroup.σ i))
    (fun i => by
      ext f x
      have := f.2 x (BraidGroup.σ i) i
      rw [inv_mul_cancel_right, sub_eq_iff_eq_add] at this
      simp [skeinTranslate_apply, this])
    (fun i j h => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, BraidGroup.σ_braid h.symm])
    (fun i j h => by rw [← map_mul, ← map_mul, BraidGroup.σ_comm h])

/-- The image of a braid acts as right translation by the braid. -/
theorem skeinAction_apply_of_map_σ (π : BraidGroup n →* HeckeAlgebraB R a 1 n)
    (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i) (β : BraidGroup n) :
    skeinAction (M := M) a n (π β) = skeinTranslate a n β := by
  have h : ((skeinAction (M := M) a n).toMonoidHom.comp π).toHomUnits =
      (skeinTranslate a n).toHomUnits := by
    apply BraidGroup.hom_ext
    intro i
    ext1
    simp [skeinAction, lift_T, hπ]
  have := congrArg (fun φ => (φ β : Module.End R (skeinFunctions (M := M) a n))) h
  simpa using this

/-- The linear map on the Hecke algebra defined by a function on the braid group that satisfies
the skein relation: the value at the trivial braid of the function moved by the action. -/
noncomputable def skeinDescent (f : skeinFunctions (M := M) a n) :
    HeckeAlgebraB R a 1 n →ₗ[R] M where
  toFun u := (skeinAction a n u f).1 1
  map_add' u v := by simp
  map_smul' r u := by simp

/-- On the image of a braid the linear map of a function is the value of the function. -/
theorem skeinDescent_apply_of_map_σ (π : BraidGroup n →* HeckeAlgebraB R a 1 n)
    (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i) (f : skeinFunctions (M := M) a n)
    (β : BraidGroup n) : skeinDescent a n f (π β) = f.1 β := by
  simp [skeinDescent, skeinAction_apply_of_map_σ a n π hπ, skeinTranslate_apply]

/-- Let `π` be a monoid homomorphism from the braid group to the Hecke algebra with quadratic
relation `T² = a T + 1` that sends the Artin generators to the generators.  A function `h` on
the braid group that satisfies the skein relation `h (x σᵢ y) - h (x σᵢ⁻¹ y) = a • h (x y)`
factors through `π` by a unique linear map on the Hecke algebra. -/
theorem exists_unique_skein_descent (π : BraidGroup n →* HeckeAlgebraB R a 1 n)
    (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i) (h : BraidGroup n → M)
    (hs : ∀ (x y : BraidGroup n) (i : Fin (n - 1)),
      h (x * BraidGroup.σ i * y) - h (x * (BraidGroup.σ i)⁻¹ * y) = a • h (x * y)) :
    ∃! hbar : HeckeAlgebraB R a 1 n →ₗ[R] M, ∀ β, hbar (π β) = h β :=
  ⟨skeinDescent a n ⟨h, hs⟩, skeinDescent_apply_of_map_σ a n π hπ ⟨h, hs⟩,
    fun g hg => linearMap_ext_of_map_σ a n π hπ fun β => by
      rw [hg β, skeinDescent_apply_of_map_σ a n π hπ]⟩

end HeckeAlgebraB

namespace HeckeAlgebraB

section BraidHom

variable {R : Type*} [CommRing R] (a b : R) [Invertible b] {n : ℕ}

/-- The canonical homomorphism sends each Artin generator to the generator with the same
index. -/
theorem braidHom_σ (i : Fin (n - 1)) : braidHom a b n (BraidGroup.σ i) = T a b i := by
  simp only [braidHom, braidUnitHom, MonoidHom.comp_apply, BraidGroup.lift_σ]
  rfl

/-- The canonical homomorphism sends the inverse of an Artin generator to `⅟b • (T i - a • 1)`. -/
theorem braidHom_σ_inv (i : Fin (n - 1)) :
    braidHom a b n (BraidGroup.σ i)⁻¹ = ⅟b • (T a b i - a • (1 : HeckeAlgebraB R a b n)) := by
  simp only [braidHom, braidUnitHom, MonoidHom.comp_apply, map_inv, BraidGroup.lift_σ]
  rfl

/-- The canonical homomorphisms commute with the inclusions of the two towers. -/
theorem incl_braidHom (β : BraidGroup n) :
    incl a b (Nat.le_succ n) (braidHom a b n β) =
      braidHom a b (n + 1) (BraidGroup.inclSucc n β) := by
  have h : (Units.map (incl a b (Nat.le_succ n)).toMonoidHom).comp (braidUnitHom a b n) =
      (braidUnitHom a b (n + 1)).comp (BraidGroup.inclSucc n) :=
    BraidGroup.hom_ext fun i => Units.ext (by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Units.coe_map, BraidGroup.inclSucc_σ]
      show incl a b (Nat.le_succ n) (braidHom a b n (BraidGroup.σ i)) =
        braidHom a b (n + 1) (BraidGroup.σ _)
      rw [braidHom_σ, braidHom_σ]
      simp only [incl, lift_T]
      rfl)
  exact congrArg (fun f : BraidGroup n →* (HeckeAlgebraB R a b (n + 1))ˣ =>
    ((f β : (HeckeAlgebraB R a b (n + 1))ˣ) : HeckeAlgebraB R a b (n + 1))) h

end BraidHom

end HeckeAlgebraB

namespace HeckeAlgebraB

section Trace

variable {R : Type*} [CommRing R] (a : R) (n : ℕ) {M : Type*} [AddCommMonoid M] [Module R M]

/-- The linear map `x ↦ t (x * c)` on the Hecke algebra, for a linear map `t` and an element
`c`. -/
def compMulRight (t : HeckeAlgebraB R a 1 n →ₗ[R] M) (c : HeckeAlgebraB R a 1 n) :
    HeckeAlgebraB R a 1 n →ₗ[R] M where
  toFun x := t (x * c)
  map_add' x y := by rw [add_mul, map_add]
  map_smul' r x := by rw [smul_mul_assoc, map_smul, RingHom.id_apply]

/-- The linear map `x ↦ t (c * x)` on the Hecke algebra, for a linear map `t` and an element
`c`. -/
def compMulLeft (t : HeckeAlgebraB R a 1 n →ₗ[R] M) (c : HeckeAlgebraB R a 1 n) :
    HeckeAlgebraB R a 1 n →ₗ[R] M where
  toFun x := t (c * x)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' r x := by rw [mul_smul_comm, map_smul, RingHom.id_apply]

/-- A linear map on the Hecke algebra that takes the same value on the images of `α * β` and of
`β * α`, for all braids `α` and `β`, is a trace. -/
theorem map_mul_comm_of_map_σ (π : BraidGroup n →* HeckeAlgebraB R a 1 n)
    (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i) (t : HeckeAlgebraB R a 1 n →ₗ[R] M)
    (h : ∀ α β : BraidGroup n, t (π (α * β)) = t (π (β * α))) (x y : HeckeAlgebraB R a 1 n) :
    t (x * y) = t (y * x) := by
  have hB : ∀ (β : BraidGroup n) (x : HeckeAlgebraB R a 1 n), t (x * π β) = t (π β * x) := by
    intro β x
    have e : compMulRight a n t (π β) = compMulLeft a n t (π β) :=
      linearMap_ext_of_map_σ a n π hπ fun α => by
        show t (π α * π β) = t (π β * π α)
        rw [← map_mul, ← map_mul, h]
    exact congrArg (fun f : HeckeAlgebraB R a 1 n →ₗ[R] M => f x) e
  have e : compMulLeft a n t x = compMulRight a n t x :=
    linearMap_ext_of_map_σ a n π hπ fun β => hB β x
  exact congrArg (fun f : HeckeAlgebraB R a 1 n →ₗ[R] M => f y) e

end Trace

end HeckeAlgebraB

namespace HeckeAlgebraB

section SkeinMarkov

variable {K : Type*} [Field K]

/-- The rescaling that turns a Markov invariant function on braids with a skein relation
`v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = a P(x y)` into a family of functions with the skein relation of
the Hecke algebra: on `n + 1` strands the value at `β` is `v ^ (-e(β)) * (v * τ) ^ n * P β`,
where `e` is the exponent sum; on no strand it is `1`. -/
def markovRescale (τ v : K) (P : (Σ n, BraidGroup n) → K) : ∀ n, BraidGroup n → K
  | 0, _ => 1
  | n + 1, β =>
    (v ^ Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) β))⁻¹ * (v * τ) ^ n * P ⟨n + 1, β⟩

variable {a τ v : K} {P : (Σ n, BraidGroup n) → K}

/-- The rescaled functions satisfy the skein relation of the Hecke algebra. -/
theorem markovRescale_skein (hv : v ≠ 0)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * BraidGroup.σ i * y⟩ - v * P ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (n : ℕ) (x y : BraidGroup n) (i : Fin (n - 1)) :
    markovRescale τ v P n (x * BraidGroup.σ i * y) -
        markovRescale τ v P n (x * (BraidGroup.σ i)⁻¹ * y) =
      a • markovRescale τ v P n (x * y) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h := hskein (n + 1) x y i
    simp only [markovRescale, map_mul, map_inv, BraidGroup.exponentSum_σ, toAdd_mul, toAdd_inv,
      toAdd_ofAdd, zpow_add₀ hv, zpow_neg, zpow_one, smul_eq_mul]
    have h' : P ⟨n + 1, x * BraidGroup.σ i * y⟩ =
        v * (a * P ⟨n + 1, x * y⟩ + v * P ⟨n + 1, x * (BraidGroup.σ i)⁻¹ * y⟩) := by
      rw [← h]
      field_simp
      ring
    rw [h']
    field_simp
    ring

/-- A braid with an additional free strand: under invariance by stabilisation, the skein relation
gives the value of `P` divided by `v * τ`. -/
theorem mul_apply_inclSucc_of_skein (hv : v ≠ 0) (ha : a ≠ 0) (hτ : τ * (1 - v ^ 2) = a)
    (hstab : ∀ n (β : BraidGroup (n + 1)),
      P ⟨n + 2, BraidGroup.inclSucc (n + 1) β * BraidGroup.σ (n := n + 2) (Fin.last n)⟩ =
        P ⟨n + 1, β⟩)
    (hstab' : ∀ n (β : BraidGroup (n + 1)),
      P ⟨n + 2, BraidGroup.inclSucc (n + 1) β * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
        P ⟨n + 1, β⟩)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * BraidGroup.σ i * y⟩ - v * P ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (n : ℕ) (β : BraidGroup (n + 1)) :
    v * τ * P ⟨n + 2, BraidGroup.inclSucc (n + 1) β⟩ = P ⟨n + 1, β⟩ := by
  have h := hskein (n + 2) (BraidGroup.inclSucc (n + 1) β) 1 (Fin.last n)
  rw [mul_one, mul_one, mul_one, hstab, hstab'] at h
  have h2 : 1 - v ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hτ
    exact ha hτ.symm
  have h3 : (1 - v ^ 2) * (v * τ * P ⟨n + 2, BraidGroup.inclSucc (n + 1) β⟩ - P ⟨n + 1, β⟩) =
      0 := by
    have h4 : (1 - v ^ 2) * P ⟨n + 1, β⟩ =
        v * a * P ⟨n + 2, BraidGroup.inclSucc (n + 1) β⟩ := by
      have h5 := congrArg (fun t => v * t) h
      simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ hv, one_mul] at h5
      linear_combination h5
    linear_combination (v * P ⟨n + 2, BraidGroup.inclSucc (n + 1) β⟩) * hτ - h4
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h2)

variable [Invertible (1 : K)]

/-- The family of linear functionals on the Hecke algebras through which the rescaled functions
factor. -/
noncomputable def markovFamily (hv : v ≠ 0)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * BraidGroup.σ i * y⟩ - v * P ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (τ : K) (n : ℕ) : HeckeAlgebraB K a 1 n →ₗ[K] K :=
  skeinDescent a n ⟨markovRescale τ v P n, markovRescale_skein hv hskein n⟩

/-- On the image of a braid the functional takes the rescaled value. -/
theorem markovFamily_braidHom (hv : v ≠ 0)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * BraidGroup.σ i * y⟩ - v * P ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (n : ℕ) (β : BraidGroup n) :
    markovFamily hv hskein τ n (braidHom a 1 n β) = markovRescale τ v P n β :=
  skeinDescent_apply_of_map_σ a n (braidHom a 1 n) (braidHom_σ a 1) _ β

/-- A function on braids that is invariant under conjugation and under both stabilisations, has
the value `1` at the braid on one strand and satisfies the skein relation
`v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = a P(x y)` defines, after rescaling, an Ocneanu trace with
parameter `τ`, where `τ (1 - v²) = a`. -/
theorem isOcneanuTrace_markovFamily (hv : v ≠ 0) (ha : a ≠ 0) (hτ : τ * (1 - v ^ 2) = a)
    (hconj : ∀ n (α β : BraidGroup n), P ⟨n, α * β * α⁻¹⟩ = P ⟨n, β⟩)
    (hstab : ∀ n (β : BraidGroup (n + 1)),
      P ⟨n + 2, BraidGroup.inclSucc (n + 1) β * BraidGroup.σ (n := n + 2) (Fin.last n)⟩ =
        P ⟨n + 1, β⟩)
    (hstab' : ∀ n (β : BraidGroup (n + 1)),
      P ⟨n + 2, BraidGroup.inclSucc (n + 1) β * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
        P ⟨n + 1, β⟩)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * BraidGroup.σ i * y⟩ - v * P ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (hone : P ⟨1, 1⟩ = 1) :
    IsOcneanuTrace a 1 τ (markovFamily hv hskein τ) := by
  have hincl := mul_apply_inclSucc_of_skein hv ha hτ hstab hstab' hskein
  have hext : ∀ (n : ℕ) (f g : HeckeAlgebraB K a 1 n →ₗ[K] K),
      (∀ β : BraidGroup n, f (braidHom a 1 n β) = g (braidHom a 1 n β)) → f = g :=
    fun n f g h => linearMap_ext_of_map_σ a n (braidHom a 1 n) (braidHom_σ a 1) h
  -- the values at the trivial braids
  have hunit : ∀ n, (v * τ) ^ n * P ⟨n + 1, 1⟩ = 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul, hone]
    | succ n ih =>
      have := hincl n 1
      rw [map_one] at this
      rw [pow_succ, mul_assoc, this, ih]
  -- the rescaled functions are class functions
  have hcomm : ∀ n (α β : BraidGroup n),
      markovRescale τ v P n (α * β) = markovRescale τ v P n (β * α) := by
    intro n α β
    cases n with
    | zero => rfl
    | succ n =>
      have h1 := hconj (n + 1) α (β * α)
      rw [mul_assoc, mul_inv_cancel_right] at h1
      simp only [markovRescale, map_mul, h1, mul_comm]
  apply IsOcneanuTrace.of_markov_right
  · intro n
    rw [← map_one (braidHom a 1 n), markovFamily_braidHom]
    cases n with
    | zero => rfl
    | succ n =>
      simp only [markovRescale, map_one, toAdd_one, zpow_zero, inv_one, one_mul]
      exact hunit n
  · intro n x
    have h : (markovFamily hv hskein τ (n + 1)).comp (incl a 1 (Nat.le_succ n)).toLinearMap =
        markovFamily hv hskein τ n := by
      apply hext
      intro β
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, incl_braidHom, markovFamily_braidHom,
        markovFamily_braidHom]
      cases n with
      | zero =>
        have := BraidGroup.subsingleton_of_le_one (n := 1) le_rfl
        rw [Subsingleton.elim (BraidGroup.inclSucc 0 β) 1]
        simp only [markovRescale, map_one, toAdd_one, zpow_zero, inv_one, one_mul, pow_zero, hone]
      | succ n =>
        simp only [markovRescale, BraidGroup.exponentSum_inclSucc]
        rw [pow_succ, mul_assoc, mul_assoc, hincl n β, ← mul_assoc]
    exact congrArg (fun f : HeckeAlgebraB K a 1 n →ₗ[K] K => f x) h
  · intro n x y
    apply map_mul_comm_of_map_σ a n (braidHom a 1 n) (braidHom_σ a 1)
    intro α β
    rw [markovFamily_braidHom, markovFamily_braidHom, hcomm]
  · intro n x
    have h : (compMulRight a (n + 2) (markovFamily hv hskein τ (n + 2))
        (T a 1 (n := n + 2) (Fin.last n))).comp (incl a 1 (Nat.le_succ (n + 1))).toLinearMap =
        τ • markovFamily hv hskein τ (n + 1) := by
      apply hext
      intro β
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
      show markovFamily hv hskein τ (n + 2) (incl a 1 (Nat.le_succ (n + 1))
        (braidHom a 1 (n + 1) β) * T a 1 (n := n + 2) (Fin.last n)) = _
      rw [incl_braidHom, ← braidHom_σ a 1, ← map_mul, markovFamily_braidHom,
        markovFamily_braidHom]
      simp only [markovRescale, BraidGroup.toAdd_exponentSum_inclSucc_mul_σ, hstab,
        zpow_add₀ hv, zpow_one, smul_eq_mul]
      field_simp
      ring
    exact congrArg (fun f : HeckeAlgebraB K a 1 (n + 1) →ₗ[K] K => f x) h

/-- **The normalised Ocneanu trace is the only Markov invariant with a skein relation.**  Let `P`
be a function on braids with any number of strands that is invariant under conjugation and under
both stabilisations, takes the value `1` at the braid on one strand and satisfies
`v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = a P(x y)`.  If `τ (1 - v²) = a`, then on a braid `β` on `n + 1`
strands with exponent sum `e` it is `v ^ (e - n) * τ ^ (-n)` times the value at the image of `β`
in the Hecke algebra of the Ocneanu trace with parameter `τ`. -/
theorem eq_ocneanuTrace_of_skein_of_markov (hv : v ≠ 0) (ha : a ≠ 0) (hτ : τ * (1 - v ^ 2) = a)
    (hconj : ∀ n (α β : BraidGroup n), P ⟨n, α * β * α⁻¹⟩ = P ⟨n, β⟩)
    (hstab : ∀ n (β : BraidGroup (n + 1)),
      P ⟨n + 2, BraidGroup.inclSucc (n + 1) β * BraidGroup.σ (n := n + 2) (Fin.last n)⟩ =
        P ⟨n + 1, β⟩)
    (hstab' : ∀ n (β : BraidGroup (n + 1)),
      P ⟨n + 2, BraidGroup.inclSucc (n + 1) β * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
        P ⟨n + 1, β⟩)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * BraidGroup.σ i * y⟩ - v * P ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (hone : P ⟨1, 1⟩ = 1) {tr : ∀ n : ℕ, HeckeAlgebraB K a 1 n →ₗ[K] K}
    (htr : IsOcneanuTrace a 1 τ tr) (n : ℕ) (β : BraidGroup (n + 1)) :
    P ⟨n + 1, β⟩ =
      v ^ (Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) β) - n) * (τ ^ n)⁻¹ *
        tr (n + 1) (braidHom a 1 (n + 1) β) := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hτ
    exact ha hτ.symm
  have e := (isOcneanuTrace_markovFamily hv ha hτ hconj hstab hstab' hskein hone).eq htr
  rw [← e, markovFamily_braidHom]
  simp only [markovRescale, zpow_sub₀ hv, zpow_natCast, mul_pow]
  field_simp

/-- The same for a function that is constant on the classes of Markov equivalence. -/
theorem eq_ocneanuTrace_of_skein_of_markovEquiv (hv : v ≠ 0) (ha : a ≠ 0)
    (hτ : τ * (1 - v ^ 2) = a)
    (hM : ∀ x y : Σ n, BraidGroup n, MarkovEquiv x y → P x = P y)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      v⁻¹ * P ⟨n, x * BraidGroup.σ i * y⟩ - v * P ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
        a * P ⟨n, x * y⟩)
    (hone : P ⟨1, 1⟩ = 1) {tr : ∀ n : ℕ, HeckeAlgebraB K a 1 n →ₗ[K] K}
    (htr : IsOcneanuTrace a 1 τ tr) (n : ℕ) (β : BraidGroup (n + 1)) :
    P ⟨n + 1, β⟩ =
      v ^ (Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) β) - n) * (τ ^ n)⁻¹ *
        tr (n + 1) (braidHom a 1 (n + 1) β) :=
  eq_ocneanuTrace_of_skein_of_markov hv ha hτ
    (fun _ α β => (hM _ _ (MarkovEquiv.of_move (MarkovMove.conj' α β))).symm)
    (fun _ β => (hM _ _ (MarkovEquiv.of_move (MarkovMove.stab β))).symm)
    (fun _ β => (hM _ _ (MarkovEquiv.of_move (MarkovMove.stab_inv β))).symm)
    hskein hone htr n β

end SkeinMarkov

end HeckeAlgebraB

namespace HeckeAlgebraB

section Normalised

variable {K : Type*} [Field K] {a τ v : K} [Invertible (1 : K)]
  {tr : ∀ n : ℕ, HeckeAlgebraB K a 1 n →ₗ[K] K}

/-- The normalised trace of a braid `β` on `n` strands with exponent sum `e`, for a family `tr` of
linear functionals on the Hecke algebras: `v ^ (e - n + 1) * τ ^ (1 - n)` times the value of
`tr n` at the image of `β` in the Hecke algebra. -/
def normalisedTrace (τ v : K) (tr : ∀ n : ℕ, HeckeAlgebraB K a 1 n →ₗ[K] K)
    (x : Σ n, BraidGroup n) : K :=
  v ^ (Multiplicative.toAdd (BraidGroup.exponentSum x.1 x.2) - x.1 + 1) * τ ^ (1 - (x.1 : ℤ)) *
    tr x.1 (braidHom a 1 x.1 x.2)

/-- The normalised trace has the value `1` at the braid on one strand. -/
theorem normalisedTrace_one (htr : IsOcneanuTrace a 1 τ tr) :
    normalisedTrace τ v tr ⟨1, 1⟩ = 1 := by
  simp [normalisedTrace, htr.map_one]

/-- The normalised trace takes the same value on conjugate braids. -/
theorem normalisedTrace_conj (htr : IsOcneanuTrace a 1 τ tr) (n : ℕ) (α γ : BraidGroup n) :
    normalisedTrace τ v tr ⟨n, α⁻¹ * γ * α⟩ = normalisedTrace τ v tr ⟨n, γ⟩ := by
  have h1 : BraidGroup.exponentSum n (α⁻¹ * γ * α) = BraidGroup.exponentSum n γ := by
    rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
  have h2 : tr n (braidHom a 1 n (α⁻¹ * γ * α)) = tr n (braidHom a 1 n γ) := by
    rw [map_mul, htr.map_mul_comm, ← map_mul, mul_inv_cancel_left]
  simp only [normalisedTrace, h1, h2]

/-- The normalised trace of an Ocneanu trace with parameter `τ` does not change under a positive
stabilisation. -/
theorem normalisedTrace_stab (hτ0 : τ ≠ 0) (htr : IsOcneanuTrace a 1 τ tr) (n : ℕ)
    (γ : BraidGroup (n + 1)) :
    normalisedTrace τ v tr
        ⟨n + 2, BraidGroup.inclSucc (n + 1) γ * BraidGroup.σ (n := n + 2) (Fin.last n)⟩ =
      normalisedTrace τ v tr ⟨n + 1, γ⟩ := by
  have h2 : tr (n + 2) (braidHom a 1 (n + 2)
      (BraidGroup.inclSucc (n + 1) γ * BraidGroup.σ (n := n + 2) (Fin.last n))) =
      τ * tr (n + 1) (braidHom a 1 (n + 1) γ) := by
    rw [map_mul, ← incl_braidHom, braidHom_σ]
    exact htr.markov_right n _
  have h3 : τ ^ (1 - ((n + 2 : ℕ) : ℤ)) * τ = τ ^ (1 - ((n + 1 : ℕ) : ℤ)) := by
    have e : 1 - ((n + 2 : ℕ) : ℤ) + 1 = 1 - ((n + 1 : ℕ) : ℤ) := by omega
    rw [← zpow_add_one₀ hτ0, e]
  simp only [normalisedTrace, BraidGroup.toAdd_exponentSum_inclSucc_mul_σ, h2]
  rw [← h3]
  have h4 : Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) γ) + 1 - ((n + 2 : ℕ) : ℤ) + 1 =
      Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) γ) - ((n + 1 : ℕ) : ℤ) + 1 := by
    omega
  rw [h4]
  ring

/-- The normalised trace of an Ocneanu trace with parameter `τ`, where `τ (1 - v²) = a`, does
not change under a negative stabilisation. -/
theorem normalisedTrace_stab_inv (hv : v ≠ 0) (hτ0 : τ ≠ 0) (hτ : τ * (1 - v ^ 2) = a)
    (htr : IsOcneanuTrace a 1 τ tr) (n : ℕ) (γ : BraidGroup (n + 1)) :
    normalisedTrace τ v tr
        ⟨n + 2, BraidGroup.inclSucc (n + 1) γ * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
      normalisedTrace τ v tr ⟨n + 1, γ⟩ := by
  have h2 : tr (n + 2) (braidHom a 1 (n + 2)
      (BraidGroup.inclSucc (n + 1) γ * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹)) =
      τ * v ^ 2 * tr (n + 1) (braidHom a 1 (n + 1) γ) := by
    rw [map_mul, ← incl_braidHom, braidHom_σ_inv, invOf_one, one_smul, mul_sub, mul_smul_comm,
      mul_one, map_sub, map_smul, htr.markov_right, htr.map_incl, smul_eq_mul]
    linear_combination (tr (n + 1) (braidHom a 1 (n + 1) γ)) * hτ
  have h3 : τ ^ (1 - ((n + 2 : ℕ) : ℤ)) * τ = τ ^ (1 - ((n + 1 : ℕ) : ℤ)) := by
    have e : 1 - ((n + 2 : ℕ) : ℤ) + 1 = 1 - ((n + 1 : ℕ) : ℤ) := by omega
    rw [← zpow_add_one₀ hτ0, e]
  have h4 : v ^ (Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) γ) - 1 -
      ((n + 2 : ℕ) : ℤ) + 1) * v ^ 2 =
      v ^ (Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) γ) - ((n + 1 : ℕ) : ℤ) + 1) := by
    have e : Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) γ) - 1 - ((n + 2 : ℕ) : ℤ) +
        1 + 2 = Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) γ) - ((n + 1 : ℕ) : ℤ) +
        1 := by omega
    rw [← e, zpow_add₀ hv (_ + 1) 2, zpow_ofNat]
  simp only [normalisedTrace, BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv, h2]
  rw [← h3, ← h4]
  ring

/-- The normalised trace of an Ocneanu trace with parameter `τ`, where `τ (1 - v²) = a`, takes
the same value on Markov equivalent braids. -/
theorem normalisedTrace_eq_of_markovEquiv (hv : v ≠ 0) (hτ0 : τ ≠ 0)
    (hτ : τ * (1 - v ^ 2) = a) (htr : IsOcneanuTrace a 1 τ tr) {x y : Σ n, BraidGroup n}
    (h : MarkovEquiv x y) : normalisedTrace τ v tr x = normalisedTrace τ v tr y :=
  MarkovEquiv.eq_of_invariant (fun n β => normalisedTrace τ v tr ⟨n, β⟩)
    (normalisedTrace_conj htr) (normalisedTrace_stab hτ0 htr)
    (normalisedTrace_stab_inv hv hτ0 hτ htr) h

/-- The normalised trace satisfies the skein relation
`v⁻¹ P(x σᵢ y) - v P(x σᵢ⁻¹ y) = a P(x y)`. -/
theorem normalisedTrace_skein (hv : v ≠ 0) (n : ℕ) (x y : BraidGroup n) (i : Fin (n - 1)) :
    v⁻¹ * normalisedTrace τ v tr ⟨n, x * BraidGroup.σ i * y⟩ -
        v * normalisedTrace τ v tr ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
      a * normalisedTrace τ v tr ⟨n, x * y⟩ := by
  have h1 : braidHom a 1 n (x * (BraidGroup.σ i)⁻¹ * y) =
      braidHom a 1 n (x * BraidGroup.σ i * y) - a • braidHom a 1 n (x * y) := by
    simp only [map_mul, braidHom_σ, braidHom_σ_inv, invOf_one, one_smul, mul_sub, sub_mul,
      mul_smul_comm, smul_mul_assoc, mul_one]
  simp only [normalisedTrace, h1, map_mul (BraidGroup.exponentSum n), map_inv,
    BraidGroup.exponentSum_σ, toAdd_mul, toAdd_inv, toAdd_ofAdd, map_sub, map_smul, smul_eq_mul,
    zpow_add₀ hv, zpow_sub₀ hv, zpow_neg, zpow_one, zpow_natCast]
  field_simp
  ring

end Normalised

end HeckeAlgebraB
