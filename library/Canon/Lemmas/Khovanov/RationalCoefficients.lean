/-
Khovanov homology with rational coefficients is the integral one tensored with the rationals.
-/
import Canon.Khovanov.Homology
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Khovanov homology with rational coefficients

The Khovanov complex of a diagram over `ℚ` is the complex over `ℤ` with scalars extended, and
`ℚ` is flat over `ℤ`.  So the Khovanov homology over `ℚ` is the Khovanov homology over `ℤ`
tensored with `ℚ`, bidegree by bidegree.

The flat base change is done by hand, for a domain `R` with field of fractions `K` and two maps
`d_R`, `d_K` of the functions on a finite set that agree on the functions with values in `R`:
the cycles with a given support modulo the boundaries of the chains with another given support,
over `K`, are the localization of the same module over `R`
(`KhovanovB.nonempty_tensor_subquotient_linearEquiv`).  Every cycle over `K` becomes a cycle over
`R` after multiplication by a common denominator, and so does every chain that bounds.

## Main results

* `KhovanovB.nonempty_rat_tensor_bracketHomology_linearEquiv`: the homology of the bracket.
* `KhovanovB.nonempty_rat_tensor_homology_linearEquiv`: the homology of an oriented diagram.
-/

open scoped TensorProduct

namespace KhovanovB

/-- Flat base change for a subquotient of the functions on a finite set.  Let `K` be the ring of
fractions of `R`, and let `d_R` and `d_K` be linear maps of the functions on a finite set `X`
with values in `R` and in `K` that agree on the functions with values in `R`.  Then the
functions over `K` that `d_K` kills and that vanish off `S₁`, modulo the images of the functions
that vanish off `S₀`, are the same module over `R` tensored with `K`. -/
theorem nonempty_tensor_subquotient_linearEquiv {X : Type*} [Finite X]
    (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    (dR : (X → R) →ₗ[R] (X → R)) (dK : (X → K) →ₗ[K] (X → K))
    (hd : ∀ (f : X → R) (x : X), dK (fun y => algebraMap R K (f y)) x = algebraMap R K (dR f x))
    (S₁ S₀ : X → Prop) (PR₁ PR₀ : Submodule R (X → R)) (PK₁ PK₀ : Submodule K (X → K))
    (hR₁ : ∀ f, f ∈ PR₁ ↔ ∀ x, f x ≠ 0 → S₁ x) (hR₀ : ∀ f, f ∈ PR₀ ↔ ∀ x, f x ≠ 0 → S₀ x)
    (hK₁ : ∀ f, f ∈ PK₁ ↔ ∀ x, f x ≠ 0 → S₁ x) (hK₀ : ∀ f, f ∈ PK₀ ↔ ∀ x, f x ≠ 0 → S₀ x) :
    Nonempty (K ⊗[R] (↥(LinearMap.ker dR ⊓ PR₁) ⧸
        (PR₀.map dR).comap (LinearMap.ker dR ⊓ PR₁).subtype) ≃ₗ[K]
      ↥(LinearMap.ker dK ⊓ PK₁) ⧸ (PK₀.map dK).comap (LinearMap.ker dK ⊓ PK₁).subtype) := by
  classical
  -- the functions with values in `R`, read as functions with values in `K`
  let ι : (X → R) →ₗ[R] (X → K) :=
    { toFun := fun f x => algebraMap R K (f x)
      map_add' := fun f g => funext fun x => by simp
      map_smul' := fun r f => funext fun x => by simp [Algebra.smul_def] }
  have hιa : ∀ f x, ι f x = algebraMap R K (f x) := fun _ _ => rfl
  have hι : Function.Injective ι := fun f g h => funext fun x =>
    IsFractionRing.injective R K (congrFun h x)
  have hιd : ∀ f, dK (ι f) = ι (dR f) := fun f => funext fun x => hd f x
  have hι0 : ∀ f x, ι f x = 0 ↔ f x = 0 := fun f x => by
    rw [hιa, ← (algebraMap R K).map_zero]
    exact (IsFractionRing.injective R K).eq_iff
  -- common denominators
  have hden : ∀ y : X → K, ∃ (s : nonZeroDivisors R) (y' : X → R),
      algebraMap R K s • y = ι y' := by
    intro y
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) y
    choose y' hy' using hb
    refine ⟨b, y', funext fun x => ?_⟩
    rw [hιa, hy' x, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
  -- supports
  have hsupp : ∀ (S : X → Prop) (PR : Submodule R (X → R)) (PK : Submodule K (X → K)),
      (∀ f, f ∈ PR ↔ ∀ x, f x ≠ 0 → S x) → (∀ f, f ∈ PK ↔ ∀ x, f x ≠ 0 → S x) →
      (∀ f, f ∈ PR → ι f ∈ PK) ∧ ∀ (s : nonZeroDivisors R) (y : X → K) (y' : X → R),
        algebraMap R K s • y = ι y' → y ∈ PK → y' ∈ PR := by
    intro S PR PK hPR hPK
    refine ⟨fun f hf => (hPK _).2 fun x hx => (hPR f).1 hf x fun h0 => hx ((hι0 f x).2 h0),
      fun s y y' h hy => (hPR _).2 fun x hx => (hPK y).1 hy x fun h0 => hx ?_⟩
    rw [← hι0, ← h, Pi.smul_apply, h0, smul_zero]
  obtain ⟨h₁, h₁'⟩ := hsupp S₁ PR₁ PK₁ hR₁ hK₁
  obtain ⟨h₀, h₀'⟩ := hsupp S₀ PR₀ PK₀ hR₀ hK₀
  -- cycles to cycles
  have hZ : ∀ z : ↥(LinearMap.ker dR ⊓ PR₁), ι z ∈ LinearMap.ker dK ⊓ PK₁ := fun z =>
    Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 (by
      rw [hιd, LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).1, map_zero]),
      h₁ _ (Submodule.mem_inf.1 z.2).2⟩
  let BK := (PK₀.map dK).comap (LinearMap.ker dK ⊓ PK₁).subtype
  let BR := (PR₀.map dR).comap (LinearMap.ker dR ⊓ PR₁).subtype
  let g₀ : ↥(LinearMap.ker dR ⊓ PR₁) →ₗ[R] ↥(LinearMap.ker dK ⊓ PK₁) ⧸ BK :=
    { toFun := fun z => Submodule.Quotient.mk ⟨ι z, hZ z⟩
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (map_add ι _ _))
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext (map_smul ι r _)) }
  have hg₀ : BR ≤ LinearMap.ker g₀ := by
    rintro z ⟨y, hy, hyz⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨ι y, h₀ y hy, ?_⟩
    rw [hιd, hyz]
    rfl
  let φ : (↥(LinearMap.ker dR ⊓ PR₁) ⧸ BR) →ₗ[R] ↥(LinearMap.ker dK ⊓ PK₁) ⧸ BK :=
    BR.liftQ g₀ hg₀
  have hφ : ∀ z, φ (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨ι z, hZ z⟩ := fun z => rfl
  have hloc : IsLocalizedModule (nonZeroDivisors R) φ := by
    refine ⟨fun s => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
    · rw [← (Algebra.lsmul R (A := K) R (↥(LinearMap.ker dK ⊓ PK₁) ⧸ BK)).commutes]
      exact (IsLocalization.map_units K s).map _
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective BK y
      obtain ⟨s, z', hz'⟩ := hden z.1
      have hz'Z : z' ∈ LinearMap.ker dR ⊓ PR₁ := by
        refine Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 (hι ?_),
          h₁' s z.1 z' hz' (Submodule.mem_inf.1 z.2).2⟩
        rw [← hιd, ← hz', map_smul, LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).1, smul_zero,
          map_zero]
      refine ⟨(Submodule.Quotient.mk ⟨z', hz'Z⟩, s), ?_⟩
      rw [hφ, Submonoid.smul_def, ← Submodule.Quotient.mk_smul]
      refine congrArg _ (Subtype.ext ?_)
      change (s : R) • (z : X → K) = ι z'
      rw [← hz', algebraMap_smul]
    · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective BR x₁
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective BR x₂
      rw [hφ, hφ, Submodule.Quotient.eq] at h
      obtain ⟨y, hy, hyd⟩ := h
      obtain ⟨s, y', hy'⟩ := hden y
      refine ⟨s, ?_⟩
      rw [Submonoid.smul_def, Submonoid.smul_def, ← Submodule.Quotient.mk_smul,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      refine ⟨y', h₀' s y y' hy' hy, hι ?_⟩
      rw [← hιd, ← hy', map_smul, hyd]
      change algebraMap R K s • (ι a - ι b) = ι ((s : R) • (a : X → R) - (s : R) • (b : X → R))
      rw [map_sub, map_smul, map_smul, algebraMap_smul, smul_sub]
  exact ⟨(IsLocalizedModule.isBaseChange (nonZeroDivisors R) K φ).equiv⟩

/-- The homology of the Khovanov bracket over `ℚ` is the homology over `ℤ` tensored with `ℚ`. -/
theorem nonempty_rat_tensor_bracketHomology_linearEquiv (D : Diagram.PD) (i j : ℤ) :
    Nonempty (ℚ ⊗[ℤ] bracketHomology ℤ D i j ≃ₗ[ℚ] bracketHomology ℚ D i j) := by
  refine nonempty_tensor_subquotient_linearEquiv ℤ ℚ (differential ℤ D) (differential ℚ D)
    (fun f x => ?_) (fun x => x.height = i ∧ x.qDegree = j)
    (fun x => x.height = i - 1 ∧ x.qDegree = j) _ _ _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  simp [differential, Matrix.vecMul, dotProduct]

/-- The Khovanov homology of an oriented diagram over `ℚ` is the Khovanov homology over `ℤ`
tensored with `ℚ`. -/
theorem nonempty_rat_tensor_homology_linearEquiv (D : Diagram.PD) (o : D.Orientation)
    (i j : ℤ) : Nonempty (ℚ ⊗[ℤ] homology ℤ D o i j ≃ₗ[ℚ] homology ℚ D o i j) :=
  nonempty_rat_tensor_bracketHomology_linearEquiv D _ _

end KhovanovB
