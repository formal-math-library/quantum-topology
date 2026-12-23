/-
Degree dilations of a graded completion.
-/
import Canon.Lemmas.KZAssociator.Asymptotic

/-!
# Dilations of a graded completion

For a complex number `c`, multiplying the term of degree `d` of a series by `c ^ d` is an
algebra endomorphism `KZAssociator.dilate 𝒜 c` of the graded completion.  It replaces every
element `a` of degree one by `c • a`.  Dilations keep a family of series in its class for the
weak componentwise calculus; in particular the dilation of a tempered family is tempered.

They serve to pass between a holonomy written with the chords themselves, whose term of degree
`m` is divided by `(2 π i) ^ m` afterwards, and the same holonomy written with the chords
divided by `2 π i`.
-/

noncomputable section

namespace KZAssociator

section Dilate

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ℕ → Submodule ℂ A) [SetLike.GradedMonoid 𝒜]

/-- The dilation by `c`, as a linear map: the term of degree `d` is multiplied by `c ^ d`. -/
def dilateL (c : ℂ) : GradedCompletion 𝒜 →ₗ[ℂ] GradedCompletion 𝒜 where
  toFun x := ofComponents 𝒜 (fun d => c ^ d • GradedCompletion.component 𝒜 d x)
    (fun d => Submodule.smul_mem (𝒜 d) (c ^ d) (GradedCompletion.component_mem d x))
  map_add' x y := GradedCompletion.ext fun d => by
    simp only [component_ofComponents, map_add, smul_add]
  map_smul' r x := GradedCompletion.ext fun d => by
    simp only [component_ofComponents, map_smul, RingHom.id_apply]
    rw [smul_comm]

variable {𝒜} in
/-- The term of degree `d` of the image of a series under the linear dilation. -/
theorem component_dilateL (c : ℂ) (x : GradedCompletion 𝒜) (d : ℕ) :
    GradedCompletion.component 𝒜 d (dilateL 𝒜 c x) = c ^ d • GradedCompletion.component 𝒜 d x :=
  component_ofComponents (fun d => c ^ d • GradedCompletion.component 𝒜 d x)
    (fun d => Submodule.smul_mem (𝒜 d) (c ^ d) (GradedCompletion.component_mem d x)) d

/-- The dilation by `c` of a graded completion: the algebra endomorphism that multiplies the
term of degree `d` by `c ^ d`. -/
def dilate (c : ℂ) : GradedCompletion 𝒜 →ₐ[ℂ] GradedCompletion 𝒜 :=
  AlgHom.ofLinearMap (dilateL 𝒜 c)
    (GradedCompletion.ext fun d => by
      rw [component_dilateL, GradedCompletion.component_one]
      split_ifs with h
      · rw [h, pow_zero, one_smul]
      · rw [smul_zero])
    fun x y => GradedCompletion.ext fun d => by
      rw [component_dilateL, GradedCompletion.component_mul, GradedCompletion.component_mul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [component_dilateL, component_dilateL, smul_mul_smul_comm, ← pow_add,
        Finset.mem_antidiagonal.1 hp]

variable {𝒜}

/-- The term of degree `d` of a dilated series. -/
theorem component_dilate (c : ℂ) (x : GradedCompletion 𝒜) (d : ℕ) :
    GradedCompletion.component 𝒜 d (dilate 𝒜 c x) = c ^ d • GradedCompletion.component 𝒜 d x :=
  component_dilateL c x d

/-- The dilation by `1` is the identity. -/
theorem dilate_one (x : GradedCompletion 𝒜) : dilate 𝒜 1 x = x :=
  GradedCompletion.ext fun d => by rw [component_dilate, one_pow, one_smul]

/-- Dilations compose by multiplying their ratios. -/
theorem dilate_dilate (c c' : ℂ) (x : GradedCompletion 𝒜) :
    dilate 𝒜 c (dilate 𝒜 c' x) = dilate 𝒜 (c * c') x :=
  GradedCompletion.ext fun d => by
    rw [component_dilate, component_dilate, component_dilate, smul_smul, mul_pow]

end Dilate

section Classes

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- A dilation keeps a family in its class. -/
theorem DMem.dilate {ι : Type*} {C : Submodule ℂ (ι → ℂ)} {S : ι → GradedCompletion 𝒜}
    (hS : DMem 𝒜 C S) (c : ℂ) : DMem 𝒜 C fun i => dilate 𝒜 c (S i) := fun d ℓ => by
  have h := C.smul_mem (c ^ d) (hS d ℓ)
  have e : (fun i => ℓ (GradedCompletion.component 𝒜 d (KZAssociator.dilate 𝒜 c (S i)))) =
      c ^ d • fun i => ℓ (GradedCompletion.component 𝒜 d (S i)) := by
    funext i
    rw [component_dilate, map_smul]
    rfl
  rw [e]
  exact h

variable {S T : ℝ → GradedCompletion 𝒜}

/-- A dilation of a tempered family is tempered. -/
theorem IsTempered.dilate (hS : IsTempered 𝒜 S) (c : ℂ) :
    IsTempered 𝒜 fun ε => dilate 𝒜 c (S ε) :=
  DMem.dilate hS c

end Classes

end KZAssociator
