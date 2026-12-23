import Canon.Lemmas.KazhdanWenzl.HeckeDatum
import Canon.Lemmas.KazhdanWenzl.HeckePlace
import Canon.Lemmas.KazhdanWenzl.Theta

/-!
# Hecke data with respect to the braid element

The scalar `θ` of Hecke data (`KazhdanWenzl.HeckeDatum`) need not be given: it exists, for the
braid element `T_(n-1) ⋯ T_0` of the Hecke algebra on `n + 1` strands, as soon as the Hecke
homomorphisms and the retraction of the unit object are there.

* `KazhdanWenzl.exists_eq_smul_id_of_surjective`: a quotient of the Hecke algebra on one strand
  consists of scalars.
* `KazhdanWenzl.HeckeDatum.exists_of_hom`: surjective Hecke homomorphisms onto the endomorphism
  algebras of the tensor powers of `X`, with kernels given by the Specht modules of the labels,
  and a retraction of the unit object from the `n`-th tensor power with the right idempotent,
  give Hecke data `(n, q, θ)` with respect to the braid element, for a nonzero scalar `θ`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.Seminormal

universe w v u

variable {k : Type w} [Field k] {q : k} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- The image of a homomorphism from the Hecke algebra on one strand to an endomorphism algebra
consists of scalar multiples of the identity. -/
theorem exists_eq_smul_id_of_surjective {a b : k} {Y : C}
    (φ : HeckeAlgebraB k a b 1 →ₐ[k] End Y) (hφ : Function.Surjective φ) (f : Y ⟶ Y) :
    ∃ c : k, f = c • 𝟙 Y := by
  obtain ⟨x, rfl⟩ := hφ f
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => exact ⟨r, by rw [AlgHom.commutes]; rfl⟩
  | gen i => exact i.elim0
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩
  | mul x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨d * c, ?_⟩
    rw [map_mul, hc, hd, End.mul_def, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Hecke data with respect to the braid element.** Let `φ m` be surjective homomorphisms from
the Hecke algebras with a generic parameter `q` onto the endomorphism algebras of the tensor
powers of `X`, sending the generators to `q - (1 + q) e` with `e` on the corresponding factors,
with kernels the elements that act by zero on the Specht modules of the diagrams with at most
`n` rows. Let the unit object be a retract of the `n`-th tensor power through `ν`, `ν'`, with
`ν' ≫ ν` the image of the elements that act as the identity on the Specht module of the label
`c` and by zero on the others; let tensor powers with exponents not congruent modulo `n` have
no nonzero morphisms between them, and every simple object be a retract of a tensor power. Then
`X` has Hecke data `(n, q, θ)` with respect to `c` and the braid element `T_(n-1) ⋯ T_0`, for a
nonzero scalar `θ`. -/
theorem HeckeDatum.exists_of_hom (hgen : IsGeneric q) {n : ℕ} (c : YDn n n) {X : C}
    (e : X ⊗ X ⟶ X ⊗ X) (φ : ∀ m, HeckeAlgebraB k (q - 1) q m →ₐ[k] End (lpow X m))
    (ν : 𝟙_ C ⟶ lpow X n) (ν' : lpow X n ⟶ 𝟙_ C)
    (hφ : ∀ m, Function.Surjective (φ m))
    (hT : ∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (q - 1) q i) =
      q • 𝟙 (lpow X m) - (1 + q) • ePlace e m i)
    (hker : ∀ (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m),
      φ m x = 0 ↔ ∀ (μ : YDn n m) (v : Specht hgen μ.toYD), x • v = 0)
    (hν : ν ≫ ν' = 𝟙 (𝟙_ C))
    (hz : ∀ z : HeckeAlgebraB k (q - 1) q n, (∀ v : Specht hgen c.toYD, z • v = v) →
      (∀ μ : YDn n n, μ ≠ c → ∀ v : Specht hgen μ.toYD, z • v = 0) → ν' ≫ ν = φ n z)
    (hzero : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hretract : ∀ S : C, Simple S → ∃ m, Nonempty (Retract S (lpow X m))) :
    ∃ θ : k, θ ≠ 0 ∧ HeckeDatum hgen n c (HeckeAlgebraB.braidElt (q - 1) q n) θ X := by
  by_cases h1 : 𝟙 (lpow X 1) = 0
  · -- the first tensor power is zero: both sides of the relation are zero
    have h0 : ∀ {Y : C} (f : lpow X 1 ⟶ Y), f = 0 := fun f => by
      rw [← Category.id_comp f, h1, Limits.zero_comp]
    exact ⟨1, one_ne_zero, ⟨e, φ, ν, ν', hφ, hT, hker, hν, hz, (h0 _).trans (h0 _).symm⟩,
      hzero, hretract⟩
  · obtain ⟨z, hz1, hz0⟩ := HeckeDatum.exists_smul_eq hgen c
    obtain ⟨θ, hθ, hrel⟩ := exists_theta
      (fun m => HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m))
      (fun m => HeckeAlgebraB.shiftOne (q - 1) q m) φ
      (hom_incl_of_ePlace φ hT) (hom_shiftOne_of_ePlace φ hT) hν (hz z hz1 hz0)
      (HeckeAlgebraB.isUnit_braidElt (q - 1) q (isUnit_iff_ne_zero.mpr hgen.ne_zero) n)
      (HeckeAlgebraB.braidElt_mul_shiftOne (q - 1) q n z)
      (exists_eq_smul_id_of_surjective (φ 1) (hφ 1)) h1
    exact ⟨θ, hθ, ⟨e, φ, ν, ν', hφ, hT, hker, hν, hz, hrel⟩, hzero, hretract⟩

end KazhdanWenzl
