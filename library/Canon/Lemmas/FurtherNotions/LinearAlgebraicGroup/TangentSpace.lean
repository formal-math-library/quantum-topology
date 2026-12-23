/-
The points of a group of invertible matrices with values in the dual numbers above the identity:
sums, multiples, commutators and conjugates.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Canon.Lemmas.LinearAlgebraicGroup.Basic

/-!
# The tangent space at the identity of a group of matrices

Let `K` be an infinite field and `G` a subgroup of `GL n K`.  An algebra homomorphism `φ` from the
regular functions on `GL n K` to the dual numbers `K[ε]` that lies over the evaluation at `1` and
kills the functions vanishing on `G` is a tangent vector of `G` at `1`; on the matrix entries it
has the `ε`-parts `X i j` of a matrix `X`.  The matrices that arise in this way are closed under
linear combinations, under the commutator and under conjugation by the elements of `G`, without
any hypothesis on `G`.

## Main results

* `FurtherNotions.TangentSpace.exists_add`, `exists_smul`: sums and multiples.
* `FurtherNotions.TangentSpace.exists_commutator`: the commutator of two matrices.
* `FurtherNotions.TangentSpace.exists_conj`: conjugation by an element of `G`.
-/

open LinearAlgebraicGroup TrivSqZeroExt

namespace FurtherNotions.TangentSpace

section Algebra

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- A derivation at the point `e` of an algebra, with values in the ground ring, is the `ε`-part of
a homomorphism to the dual numbers with constant part `e`. -/
theorem exists_algHom_of_derivation (e : A →ₐ[K] K) (d : A →ₗ[K] K)
    (hd : ∀ a b, d (a * b) = e a * d b + e b * d a) :
    ∃ χ : A →ₐ[K] DualNumber K, ∀ a, fst (χ a) = e a ∧ snd (χ a) = d a := by
  have h1 : d 1 = 0 := by simpa using hd 1 1
  refine ⟨{ toFun := fun a => inl (e a) + inr (d a)
            map_one' := ?_
            map_mul' := fun a b => ?_
            map_zero' := ?_
            map_add' := fun a b => ?_
            commutes' := fun c => ?_ }, fun a => ⟨by simp, by simp⟩⟩
  · ext <;> simp [h1]
  · ext
    · simp
    · simp [hd]
      ring
  · ext <;> simp
  · ext <;> simp
  · ext
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, h1]

/-- The `ε`-part of a product under a homomorphism to the dual numbers. -/
theorem snd_map_mul (φ : A →ₐ[K] DualNumber K) (a b : A) :
    snd (φ (a * b)) = fst (φ a) * snd (φ b) + fst (φ b) * snd (φ a) := by
  simp [mul_comm]

/-- Two homomorphisms to the dual numbers with the same constant parts have linear combinations:
another one with the same constant parts, whose `ε`-parts are the combinations. -/
theorem exists_linear_combination (φ ψ : A →ₐ[K] DualNumber K)
    (h : ∀ a, fst (ψ a) = fst (φ a)) (c d : K) :
    ∃ χ : A →ₐ[K] DualNumber K, ∀ a,
      fst (χ a) = fst (φ a) ∧ snd (χ a) = c * snd (φ a) + d * snd (ψ a) :=
  exists_algHom_of_derivation ((fstHom K K K).comp φ)
    (c • (sndHom K K ∘ₗ φ.toLinearMap) + d • (sndHom K K ∘ₗ ψ.toLinearMap)) fun a b => by
      change c * snd (φ (a * b)) + d * snd (ψ (a * b)) =
        fst (φ a) * (c * snd (φ b) + d * snd (ψ b)) + fst (φ b) * (c * snd (φ a) + d * snd (ψ a))
      rw [snd_map_mul, snd_map_mul, h, h]
      ring

end Algebra

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K] [Infinite K]

/-- The function `h ↦ f (g h g')` is regular when `f` is. -/
theorem translate_mem_regularFunctions (g g' : GL n K) {f : GL n K → K}
    (hf : f ∈ regularFunctions n K) : (fun h => f (g * h * g')) ∈ regularFunctions n K := by
  refine Algebra.adjoin_induction
    (p := fun f _ => (fun h => f (g * h * g')) ∈ regularFunctions n K) ?_ ?_ ?_ ?_ hf
  · rintro f (⟨p, rfl⟩ | rfl)
    · have e : (fun h : GL n K => ((g * h * g' : GL n K) : Matrix n n K) p.1 p.2) =
          ∑ l, ∑ k, ((g : Matrix n n K) p.1 k * (g' : Matrix n n K) l p.2) •
            fun h : GL n K => (h : Matrix n n K) k l := by
        funext h
        simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      rw [e]
      exact sum_mem fun l _ => sum_mem fun k _ =>
        Subalgebra.smul_mem _ (entry_mem_regularFunctions K k l) _
    · have e : (fun h : GL n K => (((g * h * g' : GL n K) : Matrix n n K).det)⁻¹) =
          (((g : Matrix n n K).det)⁻¹ * ((g' : Matrix n n K).det)⁻¹) •
            fun h : GL n K => ((h : Matrix n n K).det)⁻¹ := by
        funext h
        simp only [Units.val_mul, Matrix.det_mul, mul_inv, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact Subalgebra.smul_mem _ (det_inv_mem_regularFunctions K) _
  · exact fun c => const_mem_regularFunctions K c
  · exact fun f g _ _ hf hg => add_mem hf hg
  · exact fun f g _ _ hf hg => mul_mem hf hg

/-- The homomorphism `f ↦ (h ↦ f (g h g'))` of the algebra of regular functions. -/
def translate (g g' : GL n K) : regularFunctions n K →ₐ[K] regularFunctions n K :=
  ((AlgHom.pi fun h : GL n K => Pi.evalAlgHom K _ (g * h * g')).comp
    (regularFunctions n K).val).codRestrict (regularFunctions n K)
    fun f => translate_mem_regularFunctions g g' f.2

@[simp]
theorem translate_apply (g g' h : GL n K) (f : regularFunctions n K) :
    (translate g g' f : GL n K → K) h = (f : GL n K → K) (g * h * g') :=
  rfl

variable {φ ψ : regularFunctions n K →ₐ[K] DualNumber K}

/-- For a homomorphism `φ` from the regular functions to the dual numbers over the evaluation at
`1` and a regular function `f`, the `ε`-parts of the left translates of `f` form a regular
function: this is the left invariant derivative of `f`. -/
theorem snd_translate_mem_regularFunctions
    (hφ : ∀ f : regularFunctions n K, fst (φ f) = (f : GL n K → K) 1) (f : regularFunctions n K) :
    (fun g => snd (φ (translate g 1 f))) ∈ regularFunctions n K := by
  obtain ⟨f, hf⟩ := f
  refine Algebra.adjoin_induction
    (p := fun f hf => (fun g => snd (φ (translate g 1 ⟨f, hf⟩))) ∈ regularFunctions n K)
    ?_ ?_ ?_ ?_ hf
  · rintro f (⟨p, rfl⟩ | rfl)
    · have e : (fun g : GL n K => snd (φ (translate g 1
          ⟨fun h : GL n K => (h : Matrix n n K) p.1 p.2, entry_mem_regularFunctions K p.1 p.2⟩))) =
          ∑ k, snd (φ ⟨_, entry_mem_regularFunctions K k p.2⟩) •
            fun g : GL n K => (g : Matrix n n K) p.1 k := by
        funext g
        have e' : translate g 1
            ⟨fun h : GL n K => (h : Matrix n n K) p.1 p.2, entry_mem_regularFunctions K p.1 p.2⟩ =
            ∑ k, (g : Matrix n n K) p.1 k •
              (⟨_, entry_mem_regularFunctions K k p.2⟩ : regularFunctions n K) := by
          refine Subtype.ext (funext fun h => ?_)
          simp [Matrix.mul_apply]
        simp only [e', map_sum, map_smul, snd_sum, snd_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, mul_comm]
      rw [e]
      exact sum_mem fun k _ => Subalgebra.smul_mem _ (entry_mem_regularFunctions K p.1 k) _
    · have e : (fun g : GL n K => snd (φ (translate g 1
          ⟨fun h : GL n K => ((h : Matrix n n K).det)⁻¹, det_inv_mem_regularFunctions K⟩))) =
          snd (φ ⟨_, det_inv_mem_regularFunctions K⟩) •
            fun g : GL n K => ((g : Matrix n n K).det)⁻¹ := by
        funext g
        have e' : translate g 1
            ⟨fun h : GL n K => ((h : Matrix n n K).det)⁻¹, det_inv_mem_regularFunctions K⟩ =
            ((g : Matrix n n K).det)⁻¹ •
              (⟨_, det_inv_mem_regularFunctions K⟩ : regularFunctions n K) := by
          refine Subtype.ext (funext fun h => ?_)
          simp [Matrix.det_mul, mul_comm]
        simp only [e', map_smul, snd_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [e]
      exact Subalgebra.smul_mem _ (det_inv_mem_regularFunctions K) _
  · intro c
    have e : (fun g : GL n K => snd (φ (translate g 1 (algebraMap K (regularFunctions n K) c)))) =
        0 := by
      funext g
      rw [AlgHom.commutes, AlgHom.commutes]
      rfl
    exact e ▸ zero_mem _
  · intro f f' hf hf' h h'
    have e : (fun g : GL n K => snd (φ (translate g 1 (⟨f, hf⟩ + ⟨f', hf'⟩)))) =
        (fun g : GL n K => snd (φ (translate g 1 ⟨f, hf⟩))) +
          fun g : GL n K => snd (φ (translate g 1 ⟨f', hf'⟩)) := by
      funext g
      simp
    exact e ▸ add_mem h h'
  · intro f f' hf hf' h h'
    have e : (fun g : GL n K => snd (φ (translate g 1 (⟨f, hf⟩ * ⟨f', hf'⟩)))) =
        f * (fun g : GL n K => snd (φ (translate g 1 ⟨f', hf'⟩))) +
          f' * fun g : GL n K => snd (φ (translate g 1 ⟨f, hf⟩)) := by
      funext g
      rw [map_mul, snd_map_mul, hφ, hφ]
      simp
    exact e ▸ add_mem (mul_mem hf h') (mul_mem hf' h)

/-- The left invariant derivative of regular functions along a tangent vector `φ` of `GL n K` at
`1`: its value at `g` is the `ε`-part of `φ` at the translate `h ↦ f (g h)`. -/
def derivative (φ : regularFunctions n K →ₐ[K] DualNumber K)
    (hφ : ∀ f : regularFunctions n K, fst (φ f) = (f : GL n K → K) 1) :
    regularFunctions n K →ₗ[K] regularFunctions n K where
  toFun f := ⟨_, snd_translate_mem_regularFunctions hφ f⟩
  map_add' f f' := Subtype.ext (funext fun g => by simp)
  map_smul' c f := Subtype.ext (funext fun g => by
    simp only [map_smul, snd_smul, RingHom.id_apply, SetLike.val_smul, Pi.smul_apply])

theorem derivative_apply (hφ : ∀ f : regularFunctions n K, fst (φ f) = (f : GL n K → K) 1)
    (f : regularFunctions n K) (g : GL n K) :
    (derivative φ hφ f : GL n K → K) g = snd (φ (translate g 1 f)) :=
  rfl

/-- The value of the left invariant derivative at `1` is the `ε`-part of the tangent vector. -/
theorem derivative_apply_one (hφ : ∀ f : regularFunctions n K, fst (φ f) = (f : GL n K → K) 1)
    (f : regularFunctions n K) : (derivative φ hφ f : GL n K → K) 1 = snd (φ f) := by
  rw [derivative_apply]
  congr 2
  exact Subtype.ext (funext fun h => by simp)

/-- The left invariant derivative satisfies the product rule. -/
theorem derivative_mul (hφ : ∀ f : regularFunctions n K, fst (φ f) = (f : GL n K → K) 1)
    (f f' : regularFunctions n K) :
    derivative φ hφ (f * f') = f * derivative φ hφ f' + f' * derivative φ hφ f :=
  Subtype.ext (funext fun g => by
    change snd (φ (translate g 1 (f * f'))) =
      (f : GL n K → K) g * snd (φ (translate g 1 f')) +
        (f' : GL n K → K) g * snd (φ (translate g 1 f))
    rw [map_mul, snd_map_mul, hφ, hφ]
    simp)

/-- The left invariant derivative of a constant is zero. -/
theorem derivative_algebraMap (hφ : ∀ f : regularFunctions n K, fst (φ f) = (f : GL n K → K) 1)
    (c : K) : derivative φ hφ (algebraMap K (regularFunctions n K) c) = 0 := by
  have h := derivative_mul hφ 1 1
  rw [one_mul, one_mul, left_eq_add] at h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

/-- The left invariant derivative of the entry `(i, j)` along a tangent vector with matrix `X` is
the entry `(i, j)` of `g X`. -/
theorem derivative_entry (hφ : ∀ f : regularFunctions n K, fst (φ f) = (f : GL n K → K) 1)
    (i j : n) : derivative φ hφ ⟨_, entry_mem_regularFunctions K i j⟩ =
      ∑ k, snd (φ ⟨_, entry_mem_regularFunctions K k j⟩) •
        (⟨_, entry_mem_regularFunctions K i k⟩ : regularFunctions n K) := by
  refine Subtype.ext (funext fun g => ?_)
  have e : translate g 1 ⟨_, entry_mem_regularFunctions K i j⟩ = ∑ k, (g : Matrix n n K) i k •
      (⟨_, entry_mem_regularFunctions K k j⟩ : regularFunctions n K) := by
    refine Subtype.ext (funext fun h => ?_)
    simp [Matrix.mul_apply]
  rw [derivative_apply, e, map_sum, snd_sum]
  simp only [map_smul, snd_smul, smul_eq_mul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    Finset.sum_apply, Pi.smul_apply, mul_comm]

variable {G : Subgroup (GL n K)}

/-- The left invariant derivative along a tangent vector of `G` at `1` preserves the functions that
vanish on `G`. -/
theorem derivative_eq_zero_of_mem
    (hφ : ∀ f : regularFunctions n K, fst (φ f) = (f : GL n K → K) 1)
    (hG : ∀ f : regularFunctions n K, (∀ g ∈ G, (f : GL n K → K) g = 0) → φ f = 0)
    {f : regularFunctions n K} (hf : ∀ g ∈ G, (f : GL n K → K) g = 0) {g : GL n K} (hg : g ∈ G) :
    (derivative φ hφ f : GL n K → K) g = 0 := by
  rw [derivative_apply, hG _ fun h hh => ?_, snd_zero]
  rw [translate_apply, mul_one]
  exact hf _ (mul_mem hg hh)

/-- A homomorphism to the dual numbers that kills the functions vanishing on `G` factors through
the coordinate ring of `G`. -/
theorem exists_factorization
    (hφ : ∀ f : regularFunctions n K, (∀ g ∈ G, (f : GL n K → K) g = 0) → φ f = 0) :
    ∃ x : (regularFunctions n K ⧸
        AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) →ₐ[K] DualNumber K,
      ∀ f, x (Ideal.Quotient.mk _ f) = φ f :=
  ⟨Ideal.Quotient.liftₐ _ φ hφ, fun _ => rfl⟩

/-- The functions vanishing on `G` are zero in the coordinate ring of `G`. -/
theorem mk_eq_zero {f : regularFunctions n K} (hf : ∀ g ∈ G, (f : GL n K → K) g = 0) :
    Ideal.Quotient.mk (AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) f =
      0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 hf

variable (G) in
/-- The zero tangent vector of `G` at `1`. -/
theorem exists_zero :
    ∃ x : (regularFunctions n K ⧸
        AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) →ₐ[K] DualNumber K,
      (∀ f : regularFunctions n K, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1) ∧
      ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) =
        (0 : Matrix n n K) i j := by
  obtain ⟨x, hx⟩ := exists_factorization (G := G) (φ := (inlAlgHom K K K).comp
    ((Pi.evalAlgHom K (fun _ : GL n K => K) 1).comp (regularFunctions n K).val))
    fun f hf => congrArg inl (hf 1 (one_mem G))
  exact ⟨x, fun f => by rw [hx]; rfl, fun i j => by rw [hx]; rfl⟩

variable {x y : (regularFunctions n K ⧸
    AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) →ₐ[K] DualNumber K}

/-- The sum of the matrices of two tangent vectors of `G` at `1` is the matrix of a tangent vector
of `G` at `1`. -/
theorem exists_add
    (hx : ∀ f : regularFunctions n K, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1)
    (hy : ∀ f : regularFunctions n K, fst (y (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1)
    {X Y : Matrix n n K}
    (hX : ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) = X i j)
    (hY : ∀ i j, snd (y (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) = Y i j) :
    ∃ z : (regularFunctions n K ⧸
        AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) →ₐ[K] DualNumber K,
      (∀ f : regularFunctions n K, fst (z (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1) ∧
      ∀ i j, snd (z (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) =
        (X + Y) i j := by
  obtain ⟨z, hz⟩ := exists_linear_combination (A := regularFunctions n K ⧸
    AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) x y (fun a => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact (hy f).trans (hx f).symm) 1 1
  refine ⟨z, fun f => (hz _).1.trans (hx f), fun i j => (hz _).2.trans ?_⟩
  rw [hX, hY, one_mul, one_mul, Matrix.add_apply]

/-- A multiple of the matrix of a tangent vector of `G` at `1` is the matrix of a tangent vector of
`G` at `1`. -/
theorem exists_smul (c : K)
    (hx : ∀ f : regularFunctions n K, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1)
    {X : Matrix n n K}
    (hX : ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) = X i j) :
    ∃ z : (regularFunctions n K ⧸
        AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) →ₐ[K] DualNumber K,
      (∀ f : regularFunctions n K, fst (z (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1) ∧
      ∀ i j, snd (z (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) =
        (c • X) i j := by
  obtain ⟨z, hz⟩ := exists_linear_combination (A := regularFunctions n K ⧸
    AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) x x (fun _ => rfl) c 0
  refine ⟨z, fun f => (hz _).1.trans (hx f), fun i j => (hz _).2.trans ?_⟩
  rw [hX, zero_mul, add_zero, Matrix.smul_apply, smul_eq_mul]

/-- **The commutator.**  For two tangent vectors of `G` at `1` with matrices `X` and `Y`, the
commutator `X Y - Y X` is the matrix of a tangent vector of `G` at `1`. -/
theorem exists_commutator
    (hx : ∀ f : regularFunctions n K, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1)
    (hy : ∀ f : regularFunctions n K, fst (y (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1)
    {X Y : Matrix n n K}
    (hX : ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) = X i j)
    (hY : ∀ i j, snd (y (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) = Y i j) :
    ∃ z : (regularFunctions n K ⧸
        AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) →ₐ[K] DualNumber K,
      (∀ f : regularFunctions n K, fst (z (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1) ∧
      ∀ i j, snd (z (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) =
        (X * Y - Y * X) i j := by
  let φ := x.comp (Ideal.Quotient.mkₐ K _)
  let ψ := y.comp (Ideal.Quotient.mkₐ K _)
  have hφ : ∀ f : regularFunctions n K, fst (φ f) = (f : GL n K → K) 1 := hx
  have hψ : ∀ f : regularFunctions n K, fst (ψ f) = (f : GL n K → K) 1 := hy
  have hφG : ∀ f : regularFunctions n K, (∀ g ∈ G, (f : GL n K → K) g = 0) → φ f = 0 :=
    fun f hf => (congrArg x (mk_eq_zero hf)).trans (map_zero x)
  have hψG : ∀ f : regularFunctions n K, (∀ g ∈ G, (f : GL n K → K) g = 0) → ψ f = 0 :=
    fun f hf => (congrArg y (mk_eq_zero hf)).trans (map_zero y)
  obtain ⟨χ, hχ⟩ := exists_algHom_of_derivation ((fstHom K K K).comp φ)
    (sndHom K K ∘ₗ φ.toLinearMap ∘ₗ derivative ψ hψ -
      sndHom K K ∘ₗ ψ.toLinearMap ∘ₗ derivative φ hφ) fun a b => by
    change snd (φ (derivative ψ hψ (a * b))) - snd (ψ (derivative φ hφ (a * b))) =
      fst (φ a) * (snd (φ (derivative ψ hψ b)) - snd (ψ (derivative φ hφ b))) +
        fst (φ b) * (snd (φ (derivative ψ hψ a)) - snd (ψ (derivative φ hφ a)))
    rw [derivative_mul, derivative_mul, map_add, map_add, snd_add, snd_add, snd_map_mul,
      snd_map_mul, snd_map_mul, snd_map_mul, hφ (derivative ψ hψ b), hφ (derivative ψ hψ a),
      hψ (derivative φ hφ b), hψ (derivative φ hφ a), derivative_apply_one, derivative_apply_one,
      derivative_apply_one, derivative_apply_one, hφ, hφ, hψ, hψ]
    ring
  have hsnd : ∀ f, snd (χ f) = snd (φ (derivative ψ hψ f)) - snd (ψ (derivative φ hφ f)) :=
    fun f => (hχ f).2
  obtain ⟨z, hz⟩ := exists_factorization (G := G) (φ := χ) fun f hf => by
    ext
    · rw [(hχ f).1]
      exact (hφ f).trans (hf 1 (one_mem G))
    · rw [hsnd, hφG _ fun g hg => derivative_eq_zero_of_mem hψ hψG hf hg,
        hψG _ fun g hg => derivative_eq_zero_of_mem hφ hφG hf hg, sub_self, snd_zero]
  refine ⟨z, fun f => (congrArg fst (hz f)).trans ((hχ f).1.trans (hφ f)), fun i j => ?_⟩
  have hX' : ∀ i j, snd (φ ⟨_, entry_mem_regularFunctions K i j⟩) = X i j := hX
  have hY' : ∀ i j, snd (ψ ⟨_, entry_mem_regularFunctions K i j⟩) = Y i j := hY
  rw [hz, hsnd, derivative_entry, derivative_entry]
  simp only [map_sum, map_smul, snd_sum, snd_smul, smul_eq_mul, hX', hY', Matrix.sub_apply,
    Matrix.mul_apply, mul_comm]

/-- **Conjugation.**  For a tangent vector of `G` at `1` with matrix `X` and an element `g` of `G`,
the conjugate `g X g⁻¹` is the matrix of a tangent vector of `G` at `1`. -/
theorem exists_conj {g : GL n K} (hg : g ∈ G)
    (hx : ∀ f : regularFunctions n K, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1)
    {X : Matrix n n K}
    (hX : ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) = X i j) :
    ∃ z : (regularFunctions n K ⧸
        AlgebraicSet.vanishingIdeal (regularFunctions n K) (G : Set (GL n K))) →ₐ[K] DualNumber K,
      (∀ f : regularFunctions n K, fst (z (Ideal.Quotient.mk _ f)) = (f : GL n K → K) 1) ∧
      ∀ i j, snd (z (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions K i j⟩)) =
        ((g : Matrix n n K) * X * ((g⁻¹ : GL n K) : Matrix n n K)) i j := by
  obtain ⟨z, hz⟩ := exists_factorization (G := G)
    (φ := (x.comp (Ideal.Quotient.mkₐ K _)).comp (translate g g⁻¹)) fun f hf =>
      (congrArg x (mk_eq_zero (f := translate g g⁻¹ f) fun h hh =>
        hf (g * h * g⁻¹) (mul_mem (mul_mem hg hh) (inv_mem hg)))).trans (map_zero x)
  refine ⟨z, fun f => ?_, fun i j => ?_⟩
  · rw [hz]
    refine (hx (translate g g⁻¹ f)).trans ?_
    rw [translate_apply, mul_one, mul_inv_cancel]
  · have e : translate g g⁻¹ ⟨_, entry_mem_regularFunctions K i j⟩ =
        ∑ l, ∑ k, ((g : Matrix n n K) i k * ((g⁻¹ : GL n K) : Matrix n n K) l j) •
          (⟨_, entry_mem_regularFunctions K k l⟩ : regularFunctions n K) := by
      refine Subtype.ext (funext fun h => ?_)
      simp only [translate_apply, Units.val_mul, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    have hX' : ∀ i j, snd ((x.comp (Ideal.Quotient.mkₐ K _))
      ⟨_, entry_mem_regularFunctions K i j⟩) = X i j := hX
    rw [hz, AlgHom.comp_apply, e]
    simp only [map_sum, map_smul, snd_sum, snd_smul, smul_eq_mul, Matrix.mul_apply, hX',
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

end FurtherNotions.TangentSpace
