import Canon.KashiwaraVergne.FreeLie
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Associator.Drinfeld
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Mathlib.Tactic.NoncommRing

/-!
# Friedrichs' criterion and the Baker–Campbell–Hausdorff theorem

The Lie series among the noncommutative formal series are the primitive ones, and the
Campbell–Hausdorff series of two Lie series is a Lie series.

* The Dynkin operator `m ∘ (S ⊗ E) ∘ Δ` of the free algebra, built from the coproduct `Δ` with
  primitive letters, the antipode `S` and the Euler operator `E`, sends a word `x₁ x₂ ⋯ x_d` to
  the iterated commutator `[⋯[[x₁, x₂], x₃], ⋯, x_d]`: its values are Lie polynomials
  (`KV.freeDynkin_mem_lieSpan`), and it multiplies a primitive polynomial that is homogeneous
  of degree `d` by `d`.
* Friedrichs' criterion, in characteristic zero (`KV.mem_lie_iff_freeComul`): a series is a Lie
  series exactly when each of its homogeneous terms is primitive.
* The coproduct of series, with values in the power series over the tensor square of the free
  algebra, commutes with the exponential and the logarithm. Hence the exponential of a Lie
  series is group-like, products of group-like series are group-like, and the logarithm of a
  group-like series is a Lie series: the Baker–Campbell–Hausdorff theorem `KV.ch_mem_lie`, and
  the description `KV.Ass.isGroupLike_iff_log_mem_lie` of the group-like series as the
  exponentials of the Lie series.
* The class in `tr` of a Lie series without term of degree one vanishes
  (`KV.tr.mk_eq_zero_of_mem_lie`), so the class of the Campbell–Hausdorff series `ch(a, b)` of
  two Lie series is the class of `a + b` (`KV.tr.mk_ch`).
-/

open TensorProduct

namespace KV

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {X : Type*}

/-- The antipode of the free algebra, as a linear map: the anti-automorphism that sends every
letter `x` to `-x`. -/
noncomputable def freeAntipode (K : Type*) [Field K] (X : Type*) :
    FreeAlgebra K X →ₗ[K] FreeAlgebra K X :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ
    (FreeAlgebra.lift K fun x => MulOpposite.op (-FreeAlgebra.ι K x)).toLinearMap

/-- The antipode fixes `1`. -/
theorem freeAntipode_one : freeAntipode K X 1 = 1 := by
  simp [freeAntipode]

/-- The antipode reverses products: `S (p x) = -x S p` for a letter `x`. -/
theorem freeAntipode_mul_ι (p : FreeAlgebra K X) (x : X) :
    freeAntipode K X (p * FreeAlgebra.ι K x) = -(FreeAlgebra.ι K x * freeAntipode K X p) := by
  simp [freeAntipode]

/-- The Euler operator of the free algebra: it multiplies every word by its length. -/
noncomputable def freeEuler (K : Type*) [Field K] (X : Type*) :
    FreeAlgebra K X →ₗ[K] FreeAlgebra K X :=
  (FreeAlgebra.basisFreeMonoid K X).constr K fun w =>
    (w.length : K) • FreeAlgebra.basisFreeMonoid K X w

/-- The Euler operator multiplies a word by its length. -/
theorem freeEuler_basis (w : FreeMonoid X) :
    freeEuler K X (FreeAlgebra.basisFreeMonoid K X w) =
      (w.length : K) • FreeAlgebra.basisFreeMonoid K X w := by
  simp [freeEuler]

/-- The Euler operator kills `1`. -/
theorem freeEuler_one : freeEuler K X 1 = 0 := by
  have h := freeEuler_basis (K := K) (1 : FreeMonoid X)
  rw [FreeAlgebra.basisFreeMonoid_apply, map_one] at h
  rw [h]
  simp

/-- The Euler operator on a product with a letter: `E (p x) = E p x + p x`. -/
theorem freeEuler_mul_ι (p : FreeAlgebra K X) (x : X) :
    freeEuler K X (p * FreeAlgebra.ι K x) =
      freeEuler K X p * FreeAlgebra.ι K x + p * FreeAlgebra.ι K x := by
  have hx : FreeAlgebra.ι K x = FreeAlgebra.basisFreeMonoid K X (FreeMonoid.of x) := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  have h : freeEuler K X ∘ₗ LinearMap.mulRight K (FreeAlgebra.ι K x) =
      LinearMap.mulRight K (FreeAlgebra.ι K x) ∘ₗ freeEuler K X +
        LinearMap.mulRight K (FreeAlgebra.ι K x) := by
    refine (FreeAlgebra.basisFreeMonoid K X).ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply]
    rw [hx, FreeAlgebra.basisFreeMonoid_mul, freeEuler_basis, freeEuler_basis, smul_mul_assoc,
      FreeAlgebra.basisFreeMonoid_mul, FreeMonoid.length_mul, FreeMonoid.length_of, Nat.cast_add,
      Nat.cast_one, add_smul, one_smul]
  exact LinearMap.congr_fun h p

/-- The Euler operator multiplies a homogeneous polynomial of degree `d` by `d`. -/
theorem freeEuler_of_mem_gradedPart {d : ℕ} {p : FreeAlgebra K X}
    (hp : p ∈ FreeAlgebra.gradedPart K X d) : freeEuler K X p = (d : K) • p := by
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hp
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    rw [freeEuler_basis, hw]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, ha, smul_comm]

/-- For a linear operator `E` with `E (q x) = E q x + D q x`, the operator
`m ∘ (S ⊗ E)` takes a product with the coproduct `x ⊗ 1 + 1 ⊗ x` of a letter to the commutator
with `x` plus the value of `m ∘ (S ⊗ D)` times `x`. -/
theorem mul'_map_freeAntipode_mul {E D : FreeAlgebra K X →ₗ[K] FreeAlgebra K X} {x : X}
    (hE : ∀ q, E (q * FreeAlgebra.ι K x) = E q * FreeAlgebra.ι K x + D q * FreeAlgebra.ι K x)
    (t : FreeAlgebra K X ⊗[K] FreeAlgebra K X) :
    LinearMap.mul' K (FreeAlgebra K X) (TensorProduct.map (freeAntipode K X) E
        (t * (FreeAlgebra.ι K x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] FreeAlgebra.ι K x))) =
      LinearMap.mul' K (FreeAlgebra K X) (TensorProduct.map (freeAntipode K X) E t) *
          FreeAlgebra.ι K x -
        FreeAlgebra.ι K x *
          LinearMap.mul' K (FreeAlgebra K X) (TensorProduct.map (freeAntipode K X) E t) +
        LinearMap.mul' K (FreeAlgebra K X) (TensorProduct.map (freeAntipode K X) D t) *
          FreeAlgebra.ι K x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
      LinearMap.mul'_apply, LinearMap.mul'_apply, freeAntipode_mul_ι, hE]
    noncomm_ring
  | add t₁ t₂ h₁ h₂ =>
    rw [add_mul, map_add, map_add, h₁, h₂, map_add, map_add, map_add, map_add]
    noncomm_ring

/-- The Dynkin operator `m ∘ (S ⊗ E) ∘ Δ` of the free algebra, which sends a word
`x₁ x₂ ⋯ x_d` to the iterated commutator `[⋯[[x₁, x₂], x₃], ⋯, x_d]`. -/
noncomputable def freeDynkin (K : Type*) [Field K] (X : Type*) :
    FreeAlgebra K X →ₗ[K] FreeAlgebra K X :=
  LinearMap.mul' K (FreeAlgebra K X) ∘ₗ TensorProduct.map (freeAntipode K X) (freeEuler K X) ∘ₗ
    (Associator.freeComul K X).toLinearMap

/-- The operator `m ∘ (S ⊗ 1) ∘ Δ` of the free algebra, which is the projection onto the
constants. -/
noncomputable def freeCounit (K : Type*) [Field K] (X : Type*) :
    FreeAlgebra K X →ₗ[K] FreeAlgebra K X :=
  LinearMap.mul' K (FreeAlgebra K X) ∘ₗ TensorProduct.map (freeAntipode K X) LinearMap.id ∘ₗ
    (Associator.freeComul K X).toLinearMap

/-- The coproduct of a product with a letter `x` is the coproduct times `x ⊗ 1 + 1 ⊗ x`. -/
theorem freeComul_mul_ι (p : FreeAlgebra K X) (x : X) :
    Associator.freeComul K X (p * FreeAlgebra.ι K x) =
      Associator.freeComul K X p * (FreeAlgebra.ι K x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] FreeAlgebra.ι K x) := by
  rw [map_mul]
  simp [Associator.freeComul]

/-- The operator `m ∘ (S ⊗ 1) ∘ Δ` takes a product with a letter `x` to the commutator of its
value with `x`. -/
theorem freeCounit_mul_ι (p : FreeAlgebra K X) (x : X) :
    freeCounit K X (p * FreeAlgebra.ι K x) =
      freeCounit K X p * FreeAlgebra.ι K x - FreeAlgebra.ι K x * freeCounit K X p := by
  have h := mul'_map_freeAntipode_mul (E := LinearMap.id) (D := 0) (x := x)
    (fun q => by simp) (Associator.freeComul K X p)
  simp only [freeCounit, LinearMap.comp_apply, AlgHom.toLinearMap_apply, freeComul_mul_ι]
  rw [h]
  simp

/-- The Dynkin operator takes a product `p x` with a letter `x` to the commutator of its value at
`p` with `x`, plus the constant term of `p` times `x`. -/
theorem freeDynkin_mul_ι (p : FreeAlgebra K X) (x : X) :
    freeDynkin K X (p * FreeAlgebra.ι K x) =
      freeDynkin K X p * FreeAlgebra.ι K x - FreeAlgebra.ι K x * freeDynkin K X p +
        freeCounit K X p * FreeAlgebra.ι K x := by
  have h := mul'_map_freeAntipode_mul (E := freeEuler K X) (D := LinearMap.id) (x := x)
    (fun q => by rw [freeEuler_mul_ι, LinearMap.id_apply]) (Associator.freeComul K X p)
  simp only [freeDynkin, freeCounit, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    freeComul_mul_ι]
  rw [h]

/-- The operator `m ∘ (S ⊗ 1) ∘ Δ` fixes `1`. -/
theorem freeCounit_one : freeCounit K X 1 = 1 := by
  simp [freeCounit, Algebra.TensorProduct.one_def, freeAntipode_one]

/-- The Dynkin operator kills `1`. -/
theorem freeDynkin_one : freeDynkin K X 1 = 0 := by
  simp [freeDynkin, Algebra.TensorProduct.one_def, freeEuler_one]

/-- The values of the Dynkin operator are Lie polynomials. -/
theorem freeDynkin_mem_lieSpan (p : FreeAlgebra K X) :
    freeDynkin K X p ∈
      LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K)) := by
  set L := LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K (X := X)))
    with hL
  have key : ∀ l : List X,
      freeDynkin K X (FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList l)) ∈ L ∧
        ∃ c : K, freeCounit K X (FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList l)) =
          algebraMap K _ c := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      have h1 : FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList []) = 1 := by
        rw [FreeAlgebra.basisFreeMonoid_apply]
        exact map_one _
      rw [h1, freeDynkin_one, freeCounit_one]
      exact ⟨L.zero_mem, 1, (map_one _).symm⟩
    | append_singleton l x ih =>
      obtain ⟨ih1, c, hc⟩ := ih
      have h1 : FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList (l ++ [x])) =
          FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList l) * FreeAlgebra.ι K x := by
        have hx : FreeAlgebra.ι K x = FreeAlgebra.basisFreeMonoid K X (FreeMonoid.of x) := by
          rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
        rw [hx, FreeAlgebra.basisFreeMonoid_mul]
        rfl
      rw [h1, freeDynkin_mul_ι, freeCounit_mul_ι, hc]
      refine ⟨L.add_mem (L.lie_mem ih1 (LieSubalgebra.subset_lieSpan (Set.mem_range_self x))) ?_,
        0, ?_⟩
      · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact L.smul_mem c (LieSubalgebra.subset_lieSpan (Set.mem_range_self x))
      · rw [map_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
          mul_one, sub_self]
  have hspan : (⊤ : Submodule K (FreeAlgebra K X)) ≤ L.toSubmodule.comap (freeDynkin K X) := by
    rw [← (FreeAlgebra.basisFreeMonoid K X).span_eq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact (key (FreeMonoid.toList w)).1
  exact hspan Submodule.mem_top

/-- A Lie polynomial is primitive. -/
theorem freeComul_eq_of_mem_lieSpan {p : FreeAlgebra K X}
    (hp : p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K))) :
    Associator.freeComul K X p = p ⊗ₜ[K] 1 + 1 ⊗ₜ[K] p := by
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem p hp =>
    obtain ⟨y, rfl⟩ := hp
    simp [Associator.freeComul]
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, hp, hq, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  | smul a p _ hp => rw [map_smul, hp, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  | lie p q _ _ hp hq =>
    rw [Ring.lie_def, map_sub, map_mul, map_mul, hp, hq]
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

/-- Friedrichs' criterion for homogeneous polynomials, in characteristic zero: a primitive
homogeneous polynomial is a Lie polynomial. -/
theorem mem_lieSpan_of_freeComul_eq [CharZero K] {d : ℕ} {p : FreeAlgebra K X}
    (hp : p ∈ FreeAlgebra.gradedPart K X d)
    (h : Associator.freeComul K X p = p ⊗ₜ[K] 1 + 1 ⊗ₜ[K] p) :
    p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K)) := by
  have h1 : freeDynkin K X p = (d : K) • p := by
    simp only [freeDynkin, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, map_add,
      TensorProduct.map_tmul, LinearMap.mul'_apply, freeEuler_one, freeAntipode_one, mul_zero,
      zero_add, one_mul, freeEuler_of_mem_gradedPart hp]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hp1 : p ∈ (1 : Submodule K (FreeAlgebra K X)) := by
      simpa [FreeAlgebra.gradedPart] using hp
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hp1
    have h2 := congrArg (LinearMap.mul' K (FreeAlgebra K X)) h
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, map_smul,
      map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, mul_one,
      Algebra.algebraMap_eq_smul_one, left_eq_add] at h2
    rw [one_mul] at h2
    rw [Algebra.algebraMap_eq_smul_one, h2]
    exact LieSubalgebra.zero_mem _
  · have h2 := freeDynkin_mem_lieSpan (K := K) p
    rw [h1] at h2
    have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h3 := (LieSubalgebra.lieSpan K (FreeAlgebra K X)
      (Set.range (FreeAlgebra.ι K (X := X)))).smul_mem (d : K)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hd', one_smul] at h3

/-- **Friedrichs' criterion**, in characteristic zero: a noncommutative formal series is a Lie
series exactly when each of its homogeneous terms `a_d` is primitive,
`Δ a_d = a_d ⊗ 1 + 1 ⊗ a_d`, for the coproduct of the free algebra for which the letters are
primitive. -/
theorem mem_lie_iff_freeComul [CharZero K] {f : Ass K X} :
    f ∈ lie K X ↔ ∀ d, Associator.freeComul K X
        (GradedCompletion.component (FreeAlgebra.gradedPart K X) d f) =
      GradedCompletion.component (FreeAlgebra.gradedPart K X) d f ⊗ₜ[K] 1 +
        1 ⊗ₜ[K] GradedCompletion.component (FreeAlgebra.gradedPart K X) d f := by
  rw [mem_lie_iff]
  exact ⟨fun h d => freeComul_eq_of_mem_lieSpan (h d),
    fun h d => mem_lieSpan_of_freeComul_eq (GradedCompletion.component_mem d f) (h d)⟩

end KV

/-- The constant family `⊤` of submodules is a graded monoid; its graded completion consists of
all power series. -/
instance Submodule.top_gradedMonoid {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    SetLike.GradedMonoid (fun _ : ℕ => (⊤ : Submodule R A)) where
  one_mem := Submodule.mem_top
  mul_mem _ _ _ _ _ _ := Submodule.mem_top

namespace KV

variable {K : Type*} [Field K] {X : Type*}

/-- The coproduct of noncommutative formal series, applied term by term, with values in the
power series over the tensor square of the free algebra. -/
noncomputable def Ass.comul :
    Ass K X →ₐ[K] GradedCompletion
      (fun _ : ℕ => (⊤ : Submodule K (FreeAlgebra K X ⊗[K] FreeAlgebra K X))) :=
  GradedCompletion.map (Associator.freeComul K X) fun _ _ _ => Submodule.mem_top

/-- The map `a ↦ a ⊗ 1` on noncommutative formal series, applied term by term. -/
noncomputable def Ass.inl :
    Ass K X →ₐ[K] GradedCompletion
      (fun _ : ℕ => (⊤ : Submodule K (FreeAlgebra K X ⊗[K] FreeAlgebra K X))) :=
  GradedCompletion.map Algebra.TensorProduct.includeLeft fun _ _ _ => Submodule.mem_top

/-- The map `a ↦ 1 ⊗ a` on noncommutative formal series, applied term by term. -/
noncomputable def Ass.inr :
    Ass K X →ₐ[K] GradedCompletion
      (fun _ : ℕ => (⊤ : Submodule K (FreeAlgebra K X ⊗[K] FreeAlgebra K X))) :=
  GradedCompletion.map Algebra.TensorProduct.includeRight fun _ _ _ => Submodule.mem_top

/-- The term of degree `d` of the coproduct of a series is the coproduct of its term of
degree `d`. -/
theorem Ass.component_comul (d : ℕ) (f : Ass K X) :
    GradedCompletion.component _ d (Ass.comul f) =
      Associator.freeComul K X (GradedCompletion.component (FreeAlgebra.gradedPart K X) d f) :=
  GradedCompletion.component_map _ _ d f

/-- The term of degree `d` of `a ⊗ 1`. -/
theorem Ass.component_inl (d : ℕ) (f : Ass K X) :
    GradedCompletion.component _ d (Ass.inl f) =
      GradedCompletion.component (FreeAlgebra.gradedPart K X) d f ⊗ₜ[K] 1 :=
  GradedCompletion.component_map _ _ d f

/-- The term of degree `d` of `1 ⊗ a`. -/
theorem Ass.component_inr (d : ℕ) (f : Ass K X) :
    GradedCompletion.component _ d (Ass.inr f) =
      1 ⊗ₜ[K] GradedCompletion.component (FreeAlgebra.gradedPart K X) d f :=
  GradedCompletion.component_map _ _ d f

/-- The series `a ⊗ 1` and `1 ⊗ b` commute. -/
theorem Ass.commute_inl_inr (a b : Ass K X) : Commute (Ass.inl a) (Ass.inr b) := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Ass.component_inl, Ass.component_inr, Ass.component_inl, Ass.component_inr,
    Prod.fst_swap, Prod.snd_swap, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]

/-- A series is a Lie series exactly when its coproduct is `a ⊗ 1 + 1 ⊗ a`. -/
theorem mem_lie_iff_comul [CharZero K] {f : Ass K X} :
    f ∈ lie K X ↔ Ass.comul f = Ass.inl f + Ass.inr f := by
  rw [mem_lie_iff_freeComul]
  constructor
  · intro h
    refine GradedCompletion.ext fun d => ?_
    rw [map_add, Ass.component_comul, Ass.component_inl, Ass.component_inr]
    exact h d
  · intro h d
    have h1 := congrArg (GradedCompletion.component _ d) h
    rwa [map_add, Ass.component_comul, Ass.component_inl, Ass.component_inr] at h1

/-- The exponential of a Lie series is group-like: its coproduct is `exp f ⊗ exp f`. -/
theorem Ass.comul_exp_of_mem_lie [CharZero K] {f : Ass K X} (hf : f ∈ lie K X) :
    Ass.comul (GradedCompletion.exp f) =
      Ass.inl (GradedCompletion.exp f) * Ass.inr (GradedCompletion.exp f) := by
  have h0 : GradedCompletion.component (FreeAlgebra.gradedPart K X) 0 f = 0 :=
    Ass.component_zero_eq_zero_iff.mpr (coeff_nil_of_mem_lie hf)
  have e1 : Ass.comul (GradedCompletion.exp f) = GradedCompletion.exp (Ass.comul f) :=
    GradedCompletion.map_exp _ _ f
  have e2 : Ass.inl (GradedCompletion.exp f) = GradedCompletion.exp (Ass.inl f) :=
    GradedCompletion.map_exp _ _ f
  have e3 : Ass.inr (GradedCompletion.exp f) = GradedCompletion.exp (Ass.inr f) :=
    GradedCompletion.map_exp _ _ f
  rw [e1, e2, e3, mem_lie_iff_comul.mp hf]
  refine GradedCompletion.exp_add ?_ ?_ (Ass.commute_inl_inr f f)
  · rw [Ass.component_inl, h0, TensorProduct.zero_tmul]
  · rw [Ass.component_inr, h0, TensorProduct.tmul_zero]

/-- The product of two group-like series is group-like. -/
theorem Ass.comul_mul_of_comul_eq {g h : Ass K X} (hg : Ass.comul g = Ass.inl g * Ass.inr g)
    (hh : Ass.comul h = Ass.inl h * Ass.inr h) :
    Ass.comul (g * h) = Ass.inl (g * h) * Ass.inr (g * h) := by
  rw [map_mul, hg, hh, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (Ass.inr g),
    ← (Ass.commute_inl_inr h g).eq, mul_assoc]

/-- The logarithm of a group-like series is a Lie series. -/
theorem log_mem_lie_of_comul_eq [CharZero K] {g : Ass K X}
    (h0 : GradedCompletion.component (FreeAlgebra.gradedPart K X) 0 g = 1)
    (hg : Ass.comul g = Ass.inl g * Ass.inr g) : GradedCompletion.log g ∈ lie K X := by
  rw [mem_lie_iff_comul]
  have e1 : Ass.comul (GradedCompletion.log g) = GradedCompletion.log (Ass.comul g) :=
    GradedCompletion.map_log _ _ g
  have e2 : Ass.inl (GradedCompletion.log g) = GradedCompletion.log (Ass.inl g) :=
    GradedCompletion.map_log _ _ g
  have e3 : Ass.inr (GradedCompletion.log g) = GradedCompletion.log (Ass.inr g) :=
    GradedCompletion.map_log _ _ g
  rw [e1, e2, e3, hg]
  refine GradedCompletion.log_mul ?_ ?_ (Ass.commute_inl_inr g g)
  · rw [Ass.component_inl, h0, Algebra.TensorProduct.one_def]
  · rw [Ass.component_inr, h0, Algebra.TensorProduct.one_def]

/-- **The Baker–Campbell–Hausdorff theorem**: the Campbell–Hausdorff series
`ch(a, b) = log (exp a * exp b)` of two Lie series is a Lie series. -/
theorem ch_mem_lie [CharZero K] {a b : Ass K X} (ha : a ∈ lie K X) (hb : b ∈ lie K X) :
    ch a b ∈ lie K X := by
  refine log_mem_lie_of_comul_eq ?_
    (Ass.comul_mul_of_comul_eq (Ass.comul_exp_of_mem_lie ha) (Ass.comul_exp_of_mem_lie hb))
  rw [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_exp,
    GradedCompletion.component_zero_exp, one_mul]

/-- A series is group-like, `Δ Φ = Φ ⊗ Φ` degree by degree with constant term `1`, exactly when
its coproduct is the product of `Φ ⊗ 1` and `1 ⊗ Φ`. -/
theorem Ass.isGroupLike_iff_comul_eq_mul (Φ : Ass K X) :
    Associator.IsGroupLike Φ ↔
      GradedCompletion.component (FreeAlgebra.gradedPart K X) 0 Φ = 1 ∧
        Ass.comul Φ = Ass.inl Φ * Ass.inr Φ := by
  have key : ∀ d, GradedCompletion.component _ d (Ass.inl Φ * Ass.inr Φ) =
      ∑ p ∈ Finset.antidiagonal d,
        GradedCompletion.component (FreeAlgebra.gradedPart K X) p.1 Φ ⊗ₜ[K]
          GradedCompletion.component (FreeAlgebra.gradedPart K X) p.2 Φ := by
    intro d
    rw [GradedCompletion.component_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Ass.component_inl, Ass.component_inr, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, GradedCompletion.ext fun d => ?_⟩
    rw [Ass.component_comul, h d, key]
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun d => ?_⟩
    rw [← Ass.component_comul, h, key]

/-- The group-like series are the exponentials of the Lie series: a series is group-like
exactly when its constant term is `1` and its logarithm is a Lie series. -/
theorem Ass.isGroupLike_iff_log_mem_lie [CharZero K] (Φ : Ass K X) :
    Associator.IsGroupLike Φ ↔
      GradedCompletion.component (FreeAlgebra.gradedPart K X) 0 Φ = 1 ∧
        GradedCompletion.log Φ ∈ lie K X := by
  rw [Ass.isGroupLike_iff_comul_eq_mul]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, log_mem_lie_of_comul_eq h0 h⟩
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    have h1 := Ass.comul_exp_of_mem_lie h
    rwa [GradedCompletion.exp_log h0] at h1

/-! ### The class of a Lie series in `tr` -/

section

open GradedCompletion FreeAlgebra Ass

attribute [local instance] LieRing.ofAssociativeRing

/-- The coefficients of the part of degree `d` of a series, viewed as a series: those of the
series on the words of length `d`, and zero on the other words. -/
theorem Ass.coeff_lift_gen_component (d : ℕ) (f : Ass K X) (w : List X) :
    coeff w (FreeAlgebra.lift K (gen : X → Ass K X) (component (gradedPart K X) d f)) =
      if w.length = d then coeff w f else 0 := by
  rw [coeff_eq_repr_component, component_lift_gen_of_mem (component_mem d f)]
  split_ifs with h
  · subst h
    rfl
  · rw [map_zero, Finsupp.zero_apply]

/-- In the series of a Lie polynomial, the coefficients of the cyclic rotations of a word
whose length is not one add up to zero. -/
theorem sum_coeff_rotate_lift_gen_of_mem_lieSpan {p : FreeAlgebra K X}
    (hp : p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K)))
    {w : List X} (hw : w.length ≠ 1) :
    ∑ i ∈ Finset.range w.length,
      coeff (w.rotate i) (FreeAlgebra.lift K (gen : X → Ass K X) p) = 0 := by
  classical
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem p hp =>
    obtain ⟨y, rfl⟩ := hp
    rw [FreeAlgebra.lift_ι_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_gen, if_neg]
    intro h
    exact hw (by rw [← List.length_rotate w i, h, List.length_singleton])
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, Finset.sum_add_distrib, hp, hq, add_zero]
  | smul r p _ hp => simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, hp, mul_zero]
  | lie p q _ _ _ _ =>
    rw [Ring.lie_def, map_sub, map_mul, map_mul]
    simp only [map_sub, Finset.sum_sub_distrib]
    rw [Ass.sum_coeff_rotate_mul_comm, sub_self]

/-- The class in `tr` of a Lie series without term of degree one vanishes. -/
theorem tr.mk_eq_zero_of_mem_lie [CharZero K] [Finite X] {f : Ass K X} (hf : f ∈ lie K X)
    (h1 : ∀ x, coeff [x] f = 0) : tr.mk f = 0 := by
  rw [tr.mk_eq_zero_iff_sum_coeff_rotate]
  intro w _
  by_cases hw : w.length = 1
  · refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp ((List.length_rotate w i).trans hw)
    rw [hx, h1]
  · rw [← sum_coeff_rotate_lift_gen_of_mem_lieSpan (mem_lie_iff.mp hf w.length) hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Ass.coeff_lift_gen_component, if_pos (List.length_rotate w i)]

/-- The class in `tr` of the Campbell–Hausdorff series `ch(a, b)` of two Lie series is the
class of `a + b`. -/
theorem tr.mk_ch [CharZero K] [Finite X] {a b : Ass K X} (ha : a ∈ lie K X) (hb : b ∈ lie K X) :
    tr.mk (ch a b) = tr.mk (a + b) := by
  have ha0 : coeff [] a = 0 := coeff_nil_of_mem_lie ha
  have hb0 : coeff [] b = 0 := coeff_nil_of_mem_lie hb
  rw [← sub_eq_zero, ← map_sub]
  refine tr.mk_eq_zero_of_mem_lie
    (Submodule.sub_mem _ (ch_mem_lie ha hb) (Submodule.add_mem _ ha hb)) fun x => ?_
  rw [map_sub, map_add, coeff_ch_of_length_lt_three ha0 hb0 (by simp)]
  simp [coeff_mul, Finset.sum_range_succ, ha0, hb0]

end

end KV
