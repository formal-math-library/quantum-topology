import Canon.Lemmas.LieSuper.Convolution
import Canon.Lemmas.LieSuper.Duflo.Degree
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The convolution algebra as a graded completion

For a zero bracket, a linear map `U(g) → A` is the formal sum of its parts on the homogeneous
components of `U(g)`: `LieSuper.UniversalEnveloping.pieces g hg` is an isomorphism of algebras
from the convolution algebra `WithConv (U(g) →ₗ[R] A)` to the graded completion of the
submodules `convDegree g hg A d` of the maps supported in degree `d`.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

section ConvGraded

variable (hg : g.bracket = 0) (A : Type*) [Ring A] [Algebra R A]

/-- The linear maps `U(g) → A` that are supported on the homogeneous component of degree `d`. -/
noncomputable def convDegree (d : ℕ) :
    Submodule R (WithConv (UniversalEnveloping g →ₗ[R] A)) where
  carrier := {f | ∀ u, f.ofConv (degreeComp g hg d u) = f.ofConv u}
  add_mem' := by
    intro f h hf hh u
    change f.ofConv _ + h.ofConv _ = f.ofConv _ + h.ofConv _
    rw [hf u, hh u]
  zero_mem' := fun u => rfl
  smul_mem' := by
    intro c f hf u
    change c • f.ofConv _ = c • f.ofConv _
    rw [hf u]

variable {A}

/-- A linear map supported in degree `d` vanishes on the components of the other degrees. -/
theorem apply_degreeComp_of_mem_convDegree {d : ℕ}
    {f : WithConv (UniversalEnveloping g →ₗ[R] A)} (hf : f ∈ convDegree g hg A d) (n : ℕ)
    (u : UniversalEnveloping g) :
    f.ofConv (degreeComp g hg n u) = if n = d then f.ofConv u else 0 := by
  by_cases h : n = d
  · subst h
    rw [if_pos rfl]
    exact hf u
  · rw [if_neg h, ← hf (degreeComp g hg n u), degreeComp_degreeComp, if_neg (Ne.symm h),
      map_zero]

/-- The unit of the convolution algebra at `u` is the counit of `u`. -/
theorem one_ofConv_apply (u : UniversalEnveloping g) :
    (1 : WithConv (UniversalEnveloping g →ₗ[R] A)).ofConv u = algebraMap R A (counit g u) :=
  rfl

/-- The convolution product at `u` is the product of `A` applied to `(f ⊗ h) (Δ u)`. -/
theorem mul_ofConv_apply (f h : WithConv (UniversalEnveloping g →ₗ[R] A))
    (u : UniversalEnveloping g) :
    (f * h).ofConv u = LinearMap.mul' R A (TensorProduct.map f.ofConv h.ofConv (comul g u)) :=
  rfl

/-- On the component of degree `n`, a convolution is the sum over `p + q = n` of the
convolutions of the parts of the factors in the degrees `p` and `q`. -/
theorem mul_ofConv_degreeComp (n : ℕ) (f h : WithConv (UniversalEnveloping g →ₗ[R] A))
    (u : UniversalEnveloping g) :
    (f * h).ofConv (degreeComp g hg n u) =
      ∑ p ∈ Finset.antidiagonal n,
        (WithConv.toConv (f.ofConv ∘ₗ degreeComp g hg p.1) *
          WithConv.toConv (h.ofConv ∘ₗ degreeComp g hg p.2)).ofConv u := by
  rw [mul_ofConv_apply, comul_degreeComp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_ofConv_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, TensorProduct.map_comp]
  rfl

/-- The maps supported in a single degree form a graded monoid under convolution: the unit is
supported in degree zero and the degrees add under convolution. -/
instance convDegree.gradedMonoid : SetLike.GradedMonoid (convDegree g hg A) where
  one_mem := by
    intro u
    rw [one_ofConv_apply, one_ofConv_apply, counit_degreeComp, if_pos rfl]
  mul_mem := by
    intro i j f h hf hh u
    rw [mul_ofConv_degreeComp]
    rw [Finset.sum_eq_single (i, j)]
    · have h1 : WithConv.toConv (f.ofConv ∘ₗ degreeComp g hg i) = f :=
        WithConv.ofConv_injective (LinearMap.ext fun v => hf v)
      have h2 : WithConv.toConv (h.ofConv ∘ₗ degreeComp g hg j) = h :=
        WithConv.ofConv_injective (LinearMap.ext fun v => hh v)
      rw [h1, h2]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 = i
      · have h2 : p.2 ≠ j := by
          intro h2
          apply hne
          exact Prod.ext h1 h2
        have hz : WithConv.toConv (h.ofConv ∘ₗ degreeComp g hg p.2) = 0 :=
          WithConv.ofConv_injective (LinearMap.ext fun v => by
            change h.ofConv (degreeComp g hg p.2 v) = 0
            rw [apply_degreeComp_of_mem_convDegree g hg hh, if_neg h2])
        rw [hz, mul_zero]
        rfl
      · have hz : WithConv.toConv (f.ofConv ∘ₗ degreeComp g hg p.1) = 0 :=
          WithConv.ofConv_injective (LinearMap.ext fun v => by
            change f.ofConv (degreeComp g hg p.1 v) = 0
            rw [apply_degreeComp_of_mem_convDegree g hg hf, if_neg h1])
        rw [hz, zero_mul]
        rfl
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : (i, j).1 + (i, j).2 = i + j)) hnot

/-- The part of a linear map `U(g) → A` on the homogeneous component of degree `d`. -/
noncomputable def piece (d : ℕ) :
    WithConv (UniversalEnveloping g →ₗ[R] A) →ₗ[R] WithConv (UniversalEnveloping g →ₗ[R] A) where
  toFun f := WithConv.toConv (f.ofConv ∘ₗ degreeComp g hg d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The part of a linear map in degree `d` is the map on the component of degree `d`. -/
theorem piece_apply (d : ℕ) (f : WithConv (UniversalEnveloping g →ₗ[R] A))
    (u : UniversalEnveloping g) :
    (piece g hg d f).ofConv u = f.ofConv (degreeComp g hg d u) := rfl

/-- The part of a linear map in degree `d` is supported in degree `d`. -/
theorem piece_mem (d : ℕ) (f : WithConv (UniversalEnveloping g →ₗ[R] A)) :
    piece g hg d f ∈ convDegree g hg A d := by
  intro u
  rw [piece_apply, piece_apply, degreeComp_degreeComp, if_pos rfl]

/-- The parts of a linear map supported in degree `d`. -/
theorem piece_of_mem {d : ℕ} {f : WithConv (UniversalEnveloping g →ₗ[R] A)}
    (hf : f ∈ convDegree g hg A d) (n : ℕ) : piece g hg n f = if n = d then f else 0 := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro u
  rw [piece_apply, apply_degreeComp_of_mem_convDegree g hg hf]
  split_ifs <;> rfl

/-- The parts of the unit of the convolution algebra. -/
theorem piece_one (n : ℕ) :
    piece g hg n (1 : WithConv (UniversalEnveloping g →ₗ[R] A)) = if n = 0 then 1 else 0 :=
  piece_of_mem g hg SetLike.GradedOne.one_mem n

/-- The parts of a convolution: the Cauchy product of the parts. -/
theorem piece_mul (n : ℕ) (f h : WithConv (UniversalEnveloping g →ₗ[R] A)) :
    piece g hg n (f * h) = ∑ p ∈ Finset.antidiagonal n, piece g hg p.1 f * piece g hg p.2 h := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro u
  rw [piece_apply, mul_ofConv_degreeComp, WithConv.ofConv_sum, LinearMap.sum_apply]
  rfl

/-- The algebra map that sends a linear map `U(g) → A` to the formal sum of its parts on the
homogeneous components. -/
noncomputable def piecesHom :
    WithConv (UniversalEnveloping g →ₗ[R] A) →ₐ[R] GradedCompletion (convDegree g hg A) where
  toFun f := ⟨PowerSeries.mk fun d => piece g hg d f, fun d => by
    rw [PowerSeries.coeff_mk]
    exact piece_mem g hg d f⟩
  map_one' := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro d
    rw [PowerSeries.coeff_mk, piece_one]
    exact (PowerSeries.coeff_one d).symm
  map_mul' f h := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro d
    rw [PowerSeries.coeff_mk, piece_mul]
    change _ = PowerSeries.coeff d
      ((PowerSeries.mk fun d => piece g hg d f) * PowerSeries.mk fun d => piece g hg d h)
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro d
    simp
  map_add' f h := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro d
    simp
  commutes' c := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro d
    rw [PowerSeries.coeff_mk, Algebra.algebraMap_eq_smul_one, map_smul, piece_one]
    change _ = GradedCompletion.component (convDegree g hg A) d (algebraMap R _ c)
    rw [GradedCompletion.component_algebraMap]
    split_ifs with h
    · rw [Algebra.algebraMap_eq_smul_one]
    · rw [smul_zero]

/-- The map that is `F_d` on the component of degree `d`, for every `d`, has the parts `F_d`. -/
theorem piece_toConv_byDegree (F : GradedCompletion (convDegree g hg A)) (d : ℕ) :
    piece g hg d (WithConv.toConv (byDegree g hg fun d =>
      (GradedCompletion.component (convDegree g hg A) d F).ofConv)) =
      GradedCompletion.component (convDegree g hg A) d F := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro u
  rw [piece_apply, WithConv.ofConv_toConv, byDegree_degreeComp]
  exact GradedCompletion.component_mem d F u

/-- A linear map `U(g) → A` is determined by its parts on the homogeneous components, and
every family of parts occurs. -/
theorem piecesHom_bijective : Function.Bijective (piecesHom g hg (A := A)) := by
  constructor
  · intro f h hfh
    have H : ∀ d, piece g hg d f = piece g hg d h := by
      intro d
      have hd := congrArg (GradedCompletion.component (convDegree g hg A) d) hfh
      change PowerSeries.coeff d (PowerSeries.mk fun d => piece g hg d f) =
        PowerSeries.coeff d (PowerSeries.mk fun d => piece g hg d h) at hd
      rwa [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hd
    apply WithConv.ofConv_injective
    apply LinearMap.ext
    intro u
    obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero g hg u
    rw [← sum_degreeComp g hg u hN, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← piece_apply, ← piece_apply, H n]
  · intro F
    refine ⟨WithConv.toConv (byDegree g hg fun d =>
      (GradedCompletion.component (convDegree g hg A) d F).ofConv), ?_⟩
    apply GradedCompletion.ext
    intro d
    change PowerSeries.coeff d (PowerSeries.mk fun d => piece g hg d _) = _
    rw [PowerSeries.coeff_mk, piece_toConv_byDegree]

/-- The convolution algebra of `U(g)`, for a zero bracket, is the graded completion of its
homogeneous pieces: a linear map is the formal sum of its parts on the components. -/
noncomputable def pieces :
    WithConv (UniversalEnveloping g →ₗ[R] A) ≃ₐ[R] GradedCompletion (convDegree g hg A) :=
  AlgEquiv.ofBijective (piecesHom g hg) (piecesHom_bijective g hg)

/-- The component of degree `d` of the formal sum of the parts of a linear map. -/
theorem component_pieces (d : ℕ) (f : WithConv (UniversalEnveloping g →ₗ[R] A)) :
    GradedCompletion.component (convDegree g hg A) d (pieces g hg f) = piece g hg d f := by
  change PowerSeries.coeff d (PowerSeries.mk fun d => piece g hg d f) = _
  rw [PowerSeries.coeff_mk]

/-- The parts of the linear map with given parts. -/
theorem piece_pieces_symm (d : ℕ) (F : GradedCompletion (convDegree g hg A)) :
    piece g hg d ((pieces g hg).symm F) = GradedCompletion.component (convDegree g hg A) d F := by
  rw [← component_pieces, AlgEquiv.apply_symm_apply]

/-- The linear map with given parts, as the map that is the part of degree `d` on the
component of degree `d`. -/
theorem pieces_symm_apply (F : GradedCompletion (convDegree g hg A)) (u : UniversalEnveloping g) :
    ((pieces g hg).symm F).ofConv u =
      byDegree g hg (fun d => (GradedCompletion.component (convDegree g hg A) d F).ofConv) u := by
  have h : (pieces g hg).symm F = WithConv.toConv (byDegree g hg fun d =>
      (GradedCompletion.component (convDegree g hg A) d F).ofConv) := by
    rw [AlgEquiv.symm_apply_eq]
    apply GradedCompletion.ext
    intro d
    rw [component_pieces, piece_toConv_byDegree]
  rw [h, WithConv.ofConv_toConv]

/-- Two linear maps with the same parts on every homogeneous component are equal. -/
theorem conv_ext {f h : WithConv (UniversalEnveloping g →ₗ[R] A)}
    (H : ∀ d, piece g hg d f = piece g hg d h) : f = h := by
  apply (pieces g hg).injective
  apply GradedCompletion.ext
  intro d
  rw [component_pieces, component_pieces, H d]

/-- A linear map that factors through the linear part is supported in degree one. -/
theorem toConv_comp_linearPart_mem (φ : L →ₗ[R] A) :
    WithConv.toConv (φ ∘ₗ linearPart g hg) ∈ convDegree g hg A 1 := by
  intro u
  change φ (linearPart g hg (degreeComp g hg 1 u)) = φ (linearPart g hg u)
  rw [linearPart_degreeComp, if_pos rfl]

/-- The part in degree zero of a linear map: the counit times the value at `1`. -/
theorem piece_zero_apply (f : WithConv (UniversalEnveloping g →ₗ[R] A))
    (u : UniversalEnveloping g) :
    (piece g hg 0 f).ofConv u = counit g u • f.ofConv 1 := by
  rw [piece_apply, degreeComp_zero, Algebra.algebraMap_eq_smul_one, map_smul]

end ConvGraded

end UniversalEnveloping

end LieSuper
