/-
Every class of Whitney disks between the tori of two crossing families of closed curves has
exactly one Maslov index.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.HeegaardFloer.MaslovUnique
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.TrivializationFamily
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The Maslov index of a class of disks

Let `q : S^d → X` be a continuously differentiable map onto a manifold whose fibres are the orbits
of the permutations of the entries and whose derivative is bijective at the tuples of distinct
points, as for the symmetric product of a Riemann surface, and let `a`, `b` be two families of
embedded, pairwise disjoint closed curves.  The tangent bundle is trivial along a homotopy of
Whitney disks, the determinants of the velocities of the curves in the trivialisation are
continuous along the two arcs and their arguments have continuous lifts; at the corners the two
determinants differ by the turns from the lines of `a` to those of `b`.  So the index is an
integer that is constant along the homotopy.

## Main results

* `HeegaardFloer.ClassMaslov.exists_maslovIndex_family`: along a homotopy of Whitney disks all
  stages have one common Maslov index.
* `HeegaardFloer.ClassMaslov.existsUnique_hasClassMaslovIndex`: for crossing families, every
  class of Whitney disks has exactly one Maslov index.
-/

noncomputable section

namespace HeegaardFloer

namespace ClassMaslov

open Complex Metric Set Filter CurveFamily TrivializationFamily
open scoped Manifold Topology Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative of `q` at the tuple `p`, as a linear map of `ℂ^d`. -/
def quotientDeriv (q : (Fin d → S) → X) (p : Fin d → S) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p

/-- The determinant of the images, under the derivative of `q` and then under `A`, of the
velocities of the curves `c k` at the parameters `σ k`. -/
def frameDet (q : (Fin d → S) → X) (c : Fin d → Circle → S) (σ : Fin d → Circle)
    (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) : ℂ :=
  (Matrix.of fun i k : Fin d =>
    A (quotientDeriv q (fun j => c j (σ j)) (Pi.single k (velocity (c k) (σ k)))) i).det

/-- The point of the unit circle with the double argument of a complex number. -/
def turn (z : ℂ) : ℂ := (z / ‖z‖) ^ 2

theorem turn_mul (z w : ℂ) : turn (z * w) = turn z * turn w := by
  rw [turn, turn, turn, norm_mul, Complex.ofReal_mul, ← mul_pow, div_mul_div_comm]

theorem turn_prod {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    turn (∏ k ∈ s, z k) = ∏ k ∈ s, turn (z k) := by
  simp only [turn, norm_prod, Complex.ofReal_prod, ← Finset.prod_div_distrib, Finset.prod_pow]

theorem norm_turn {z : ℂ} (hz : z ≠ 0) : ‖turn z‖ = 1 := by
  rw [turn, norm_pow, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz),
    one_pow]

theorem sq_eq_norm_mul_turn {z : ℂ} (hz : z ≠ 0) : z ^ 2 = ((‖z‖ ^ 2 : ℝ) : ℂ) * turn z := by
  have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  rw [turn]
  push_cast
  field_simp

/-- The point of the unit circle with the argument of a complex number. -/
def direction (z : ℂ) : ℂ := z / ‖z‖

theorem direction_sq (z : ℂ) : direction z ^ 2 = turn z := rfl

theorem direction_mul (z w : ℂ) : direction (z * w) = direction z * direction w := by
  rw [direction, direction, direction, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

theorem direction_prod {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    direction (∏ k ∈ s, z k) = ∏ k ∈ s, direction (z k) := by
  simp only [direction, norm_prod, Complex.ofReal_prod, ← Finset.prod_div_distrib]

theorem direction_of_unit (ε : ℤˣ) : direction ((ε : ℤ) : ℂ) = (ε : ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [direction]

/-- The sign of the crossing of the line of `b` over the line of `a`: `1` if `b / a` is in the
upper half plane. -/
def lineSign (a b : ℂ) : ℤˣ := if 0 < (b / a).im then 1 else -1

/-- The angle between two lines turns the one direction into the other, up to their sign. -/
theorem lineSign_mul_exp_lineAngle {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((lineSign a b : ℤ) : ℂ) * Complex.exp ((lineAngle a b : ℝ) * I) = direction (b / a) := by
  have key : ∀ r : ℂ, r ≠ 0 → Complex.exp ((arg r : ℝ) * I) = direction r := fun r hr => by
    rw [direction, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hr), mul_comm,
      Complex.norm_mul_exp_arg_mul_I]
  have hr : b / a ≠ 0 := div_ne_zero hb ha
  rw [lineAngle, lineSign]
  split_ifs
  · rw [key _ hr, Units.val_one, Int.cast_one, one_mul]
  · rw [key _ (neg_ne_zero.2 hr), direction, direction, norm_neg, neg_div, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg]

/-- Twice the angle between two lines turns the one direction into the other. -/
theorem exp_two_mul_lineAngle {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Complex.exp ((2 * lineAngle a b : ℝ) * I) = turn (b / a) := by
  rw [← direction_sq, ← lineSign_mul_exp_lineAngle ha hb, mul_pow,
    show ((2 * lineAngle a b : ℝ) : ℂ) * I = (2 : ℕ) * ((lineAngle a b : ℝ) * I) by push_cast; ring,
    Complex.exp_nat_mul]
  rcases Int.units_eq_one_or (lineSign a b) with h | h <;> simp [h]

/-- The sign of a common point of the two tori: the sign of the permutation `τ` that carries the
first tuple to the second, times the signs of the crossings. -/
def cornerSign (a b : Fin d → Circle → S) (σa σb : Fin d → Circle) (τ : Equiv.Perm (Fin d)) :
    ℤˣ :=
  Equiv.Perm.sign τ *
    ∏ j, lineSign (velocity (a j) (σa j)) (velocity (b (τ.symm j)) (σb (τ.symm j)))

/-- The sum of the angles at a common point of the two tori. -/
def cornerAngle (a b : Fin d → Circle → S) (σa σb : Fin d → Circle) (τ : Equiv.Perm (Fin d)) :
    ℝ :=
  ∑ j, lineAngle (velocity (a j) (σa j)) (velocity (b (τ.symm j)) (σb (τ.symm j)))

section Derivative

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {q : (Fin d → S) → X}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
theorem frameDet_eq (q : (Fin d → S) → X) (c : Fin d → Circle → S) (σ : Fin d → Circle)
    (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :
    frameDet q c σ A =
      A.det * ((quotientDeriv q fun j => c j (σ j)).det * ∏ k, velocity (c k) (σ k)) := by
  rw [frameDet, MaslovUnique.det_of_apply A, MaslovUnique.det_of_apply]
  congr 2
  rw [← Matrix.det_diagonal]
  congr 1
  ext i k
  by_cases h : i = k
  · subst h
    simp
  · simp [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne h]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The derivatives at a tuple and at a permuted tuple differ by the permutation. -/
theorem quotientDeriv_comp_perm (hq : MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ))
      𝓘(ℂ, Fin d → ℂ) q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (p : Fin d → S) (σ : Equiv.Perm (Fin d)) (v : Fin d → ℂ) :
    quotientDeriv q (p ∘ σ) (v ∘ σ) = quotientDeriv q p v := by
  have hperm : ∀ p : Fin d → S, q (p ∘ σ) = q p := fun p => ((hfib _ _).2 ⟨σ, rfl⟩).symm
  have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hW : ∀ p : Fin d → S, HasFDerivAt
      (fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (q p) (q fun k => (chartAt ℂ (p k)).symm (z k)))
      (quotientDeriv q p) (fun k => chartAt ℂ (p k) (p k)) := fun p => by
    have h : HasFDerivWithinAt
        (fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (q p) (q fun k => (chartAt ℂ (p k)).symm (z k)))
        (quotientDeriv q p) (Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)))
        (fun k => chartAt ℂ (p k) (p k)) := (hq p).hasMFDerivAt.2
    rwa [hrange, hasFDerivWithinAt_univ] at h
  set Lσ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (σ k) with hLσ
  have h2 := (hW (p ∘ σ)).comp (f := fun z => Lσ z) (fun k => chartAt ℂ (p k) (p k))
    (Lσ.hasFDerivAt)
  have h3 : ((fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (q (p ∘ σ))
      (q fun k => (chartAt ℂ ((p ∘ σ) k)).symm (z k))) ∘ fun z => Lσ z) =
      fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (q p) (q fun k => (chartAt ℂ (p k)).symm (z k)) := by
    funext z
    simp only [Function.comp_apply, hperm p]
    exact congrArg _ (hperm fun k => (chartAt ℂ (p k)).symm (z k))
  rw [h3] at h2
  have h4 := DFunLike.congr_fun ((hW p).unique h2) v
  exact h4.symm

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The sum of the angles is a corner angle. -/
theorem isCornerAngle_cornerAngle [RiemannSurface S] {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) {σa σb : Fin d → Circle}
    {π' : Equiv.Perm (Fin d)} (hπ : (fun j => b j (σb j)) = (fun j => a j (σa j)) ∘ π') :
    IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) (q fun j => a j (σa j))
      (cornerAngle a b σa σb π') := by
  refine ⟨fun j => a j (σa j), fun j => velocity (a j) (σa j),
    fun j => velocity (b (π'.symm j)) (σb (π'.symm j)), rfl, fun j => ⟨⟨σa j, rfl⟩, ?_,
      ha.velocity_ne_zero j _, ?_, hb.velocity_ne_zero _ _⟩, rfl⟩
  · simpa using isTangentVector_range_real_mul (ha.contMDiff j) (σa j) 1
  · have hpt : a j (σa j) = b (π'.symm j) (σb (π'.symm j)) := by
      have := congrFun hπ (π'.symm j)
      simpa using this.symm
    change IsTangentVector (⋃ k, range (b k)) (a j (σa j))
      (velocity (b (π'.symm j)) (σb (π'.symm j)))
    rw [hpt]
    refine MaslovUnique.isTangentVector_of_subset
      (Set.subset_iUnion (fun k => range (b k)) (π'.symm j)) ?_
    simpa using isTangentVector_range_real_mul (hb.contMDiff (π'.symm j)) (σb (π'.symm j)) 1

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- Where the tori meet, the directions of the two determinants differ by the sign and the
angle of the point. -/
theorem direction_frameDet [RiemannSurface S]
    (hq : MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {σa σb : Fin d → Circle} {π' : Equiv.Perm (Fin d)}
    (hπ : (fun j => b j (σb j)) = (fun j => a j (σa j)) ∘ π')
    (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :
    direction (frameDet q b σb A) = ((cornerSign a b σa σb π' : ℤ) : ℂ) *
      Complex.exp ((cornerAngle a b σa σb π' : ℝ) * I) * direction (frameDet q a σa A) := by
  classical
  set P : Fin d → S := fun j => a j (σa j) with hP
  set va : Fin d → ℂ := fun j => velocity (a j) (σa j) with hva
  set vb : Fin d → ℂ := fun j => velocity (b j) (σb j) with hvb
  have hva0 : ∀ j, va j ≠ 0 := fun j => ha.velocity_ne_zero j _
  have hvb0 : ∀ j, vb j ≠ 0 := fun j => hb.velocity_ne_zero j _
  set L := quotientDeriv q P with hL
  have hcol : ∀ k, quotientDeriv q (fun j => b j (σb j)) (Pi.single k (vb k)) =
      L (Pi.single (π' k) (vb k)) := fun k => by
    rw [hπ, hL, ← quotientDeriv_comp_perm hq hfib P π' (Pi.single (π' k) (vb k))]
    congr 1
    funext i
    by_cases h : i = k
    · subst h
      simp
    · have h' : π' i ≠ π' k := fun e => h (π'.injective e)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  have hb' : frameDet q b σb A =
      A.det * (L.det * ((Equiv.Perm.sign π' : ℂ) * ∏ j, vb (π'.symm j))) := by
    rw [frameDet, MaslovUnique.det_of_apply A]
    congr 1
    have : (Matrix.of fun i k : Fin d =>
        quotientDeriv q (fun j => b j (σb j)) (Pi.single k (velocity (b k) (σb k))) i) =
        Matrix.of fun i k => L (Pi.single (π' k) (vb k)) i := by
      ext i k
      exact congrFun (hcol k) i
    rw [this, MaslovUnique.det_of_apply L]
    congr 1
    rw [show (Matrix.of fun i k : Fin d => (Pi.single (π' k) (vb k) : Fin d → ℂ) i) =
        (Matrix.diagonal fun j => vb (π'.symm j)).submatrix id π' from ?_,
      Matrix.det_permute', Matrix.det_diagonal]
    ext i k
    by_cases h : i = π' k
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne h]
  have hexp : ((∏ j, lineSign (va j) (vb (π'.symm j)) : ℤˣ) : ℤ) *
      Complex.exp ((cornerAngle a b σa σb π' : ℝ) * I) =
      ∏ j, direction (vb (π'.symm j) / va j) := by
    rw [Finset.prod_congr rfl fun j _ => (lineSign_mul_exp_lineAngle (hva0 j) (hvb0 _)).symm,
      Finset.prod_mul_distrib, ← Complex.exp_sum, cornerAngle]
    push_cast
    rw [Finset.sum_mul]
  have hsplit : ((cornerSign a b σa σb π' : ℤ) : ℂ) *
      Complex.exp ((cornerAngle a b σa σb π' : ℝ) * I) =
      (Equiv.Perm.sign π' : ℂ) * ∏ j, direction (vb (π'.symm j) / va j) := by
    rw [← hexp, cornerSign, Units.val_mul, Int.cast_mul, mul_assoc]
  rw [hb', hsplit, frameDet_eq]
  simp only [direction_mul, direction_prod, direction_of_unit]
  have hmul : (∏ j, direction (vb (π'.symm j) / va j)) * ∏ j, direction (va j) =
      ∏ j, direction (vb (π'.symm j)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [← direction_mul, div_mul_cancel₀ _ (hva0 j)]
  rw [← hmul]
  ring

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- Where the tori meet, the two determinants differ by twice the corner angle. -/
theorem exists_isCornerAngle [RiemannSurface S]
    (hq : MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {σa σb : Fin d → Circle} (he : q (fun j => a j (σa j)) = q fun j => b j (σb j)) :
    ∃ Θ : ℝ,
      IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) (q fun j => a j (σa j)) Θ ∧
      ∀ A, turn (frameDet q b σb A) =
        turn (frameDet q a σa A) * Complex.exp ((2 * Θ : ℝ) * I) := by
  obtain ⟨π', hπ⟩ := (hfib _ _).1 he
  refine ⟨_, isCornerAngle_cornerAngle ha hb hπ, fun A => ?_⟩
  rw [← direction_sq, ← direction_sq, direction_frameDet hq hfib ha hb hπ, mul_pow, mul_pow,
    ← Complex.exp_nat_mul]
  have hsq : (((cornerSign a b σa σb π' : ℤ) : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (cornerSign a b σa σb π') with h | h <;> simp [h]
  rw [hsq, one_mul, mul_comm]
  push_cast
  ring_nf

/-- The determinant of the velocities, read in a fixed chart, is continuous. -/
theorem continuousAt_frameDet [RiemannSurface S]
    (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
    {c : Fin d → Circle → S} (hc : IsCurveFamily c) (σ₀ : Fin d → Circle) :
    ContinuousAt (fun σ => frameDet q c σ (change d (q fun j => c j (σ j))
      (q fun j => c j (σ₀ j)) (q fun j => c j (σ j)))) σ₀ := by
  classical
  have : IsManifold 𝓘(ℂ) 1 S := IsManifold.of_le (n := ⊤) le_top
  choose θ₀ hθ₀ using fun j => Circle.exp_surjective (σ₀ j)
  set Γ : (Fin d → ℝ) → Fin d → S := fun θ j => c j (Circle.exp (θ j)) with hΓ
  have hΓc : Continuous Γ := continuous_pi fun j =>
    (hc.contMDiff j).continuous.comp (continuous_apply j)
  have hΓ0 : Γ θ₀ = fun j => c j (σ₀ j) := by
    funext j
    simp [hΓ, hθ₀]
  set x₀ := q fun j => c j (σ₀ j) with hx₀
  set F : (Fin d → ℝ) → Fin d → ℂ := fun θ => chartAt (Fin d → ℂ) x₀ (q (Γ θ)) with hF
  have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  -- `F` is continuously differentiable
  have hFd : ContDiffAt ℝ 1 F θ₀ := by
    have hW : ContDiffAt ℂ 1 (fun z : Fin d → ℂ =>
        chartAt (Fin d → ℂ) x₀ (q fun k => (chartAt ℂ (Γ θ₀ k)).symm (z k)))
        (fun k => chartAt ℂ (Γ θ₀ k) (Γ θ₀ k)) := by
      have h := (contMDiffAt_iff.1 (hq (Γ θ₀))).2
      rw [hrange, contDiffWithinAt_univ, hΓ0] at h
      rw [hΓ0]
      exact h
    have hin : ContDiffAt ℝ 1 (fun θ : Fin d → ℝ => fun k =>
        chartAt ℂ (Γ θ₀ k) (Γ θ k)) θ₀ :=
      contDiffAt_pi.2 fun k => ContDiffAt.comp
        (g := fun r : ℝ => chartAt ℂ (Γ θ₀ k) (c k (Circle.exp r)))
        (f := fun θ : Fin d → ℝ => θ k) θ₀
        (contDiffAt_chart (hc.contMDiff k) (mem_chart_source ℂ (Γ θ₀ k)))
        (contDiffAt_apply (𝕜 := ℝ) (E := ℝ) k θ₀)
    refine ((hW.restrict_scalars ℝ).comp θ₀ hin).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ θ in 𝓝 θ₀, ∀ k, Γ θ k ∈ (chartAt ℂ (Γ θ₀ k)).source :=
      eventually_all.2 fun k => ((continuous_apply k).comp hΓc).continuousAt.preimage_mem_nhds
        ((chartAt ℂ (Γ θ₀ k)).open_source.mem_nhds (mem_chart_source ℂ _))
    filter_upwards [hev] with θ hθ
    simp only [hF, Function.comp_apply]
    congr 2
    funext k
    exact ((chartAt ℂ (Γ θ₀ k)).left_inv (hθ k)).symm
  have hqc : Continuous fun θ => q (Γ θ) := hq.continuous.comp hΓc
  -- its partial derivatives are the images of the velocities
  have hder : ∀ᶠ θ in 𝓝 θ₀, ∀ k, fderiv ℝ F θ (Pi.single k 1) =
      change d (q (Γ θ)) x₀ (q (Γ θ))
        (quotientDeriv q (Γ θ) (Pi.single k (velocity (c k) (Circle.exp (θ k))))) := by
    filter_upwards [hFd.eventually (by simp), hqc.continuousAt.preimage_mem_nhds
      ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds (by rw [hΓ0]; exact mem_chart_source _ x₀))]
      with θ hθd hθs k
    set p := Γ θ with hp
    have hl : HasDerivAt (fun s : ℝ => θ + s • (Pi.single k (1 : ℝ) : Fin d → ℝ))
        (Pi.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ) : Fin d → ℝ)).const_add θ
    have h1 := (hθd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
    have hcrv : HasDerivAt (fun s : ℝ => fun j => chartAt ℂ (p j)
        (Γ (θ + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j))
        (Pi.single k (velocity (c k) (Circle.exp (θ k)))) 0 := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hj : j = k
      · subst hj
        simp only [Pi.single_eq_same, hΓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        have h := (hasDerivAt_velocity (hc.contMDiff j) (θ j)).scomp_of_eq (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add (θ j)) (by simp)
        simpa [hp, hΓ, Function.comp_def] using h
      · simp only [Pi.single_eq_of_ne hj, hΓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
          add_zero]
        exact hasDerivAt_const _ _
    have hW : HasFDerivWithinAt
        (fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (q p) (q fun k => (chartAt ℂ (p k)).symm (z k)))
        (quotientDeriv q p) (Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)))
        (fun k => chartAt ℂ (p k) (p k)) :=
      ((hq p).mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    rw [hrange, hasFDerivWithinAt_univ] at hW
    have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, Fin d → ℂ)) (x := q p) (y := x₀)
      (z := q p) ⟨mem_extChartAt_source (q p), by rw [extChartAt_source]; exact hθs⟩
    simp only [mfld_simps, hasFDerivWithinAt_univ] at hT
    have h2 := ((hW.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hcrv (by funext j; simp [hp]))
    have h3 := (hT.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) h2 (by
      simp only [Function.comp_apply, zero_smul, add_zero]
      congr 1
      congr 1
      funext j
      exact ((chartAt ℂ (p j)).left_inv (mem_chart_source ℂ _)).symm)
    refine h1.unique (h3.congr_of_eventuallyEq ?_)
    have hcont : Continuous fun s : ℝ => Γ (θ + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) :=
      hΓc.comp (by fun_prop)
    have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j,
        Γ (θ + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j ∈ (chartAt ℂ (p j)).source :=
      eventually_all.2 fun j => ((continuous_apply j).comp hcont).continuousAt.preimage_mem_nhds
        ((chartAt ℂ (p j)).open_source.mem_nhds (by simp [hp]))
    have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ),
        q (Γ (θ + s • (Pi.single k (1 : ℝ) : Fin d → ℝ))) ∈ (chartAt (Fin d → ℂ) (q p)).source :=
      (hq.continuous.comp hcont).continuousAt.preimage_mem_nhds
        ((chartAt (Fin d → ℂ) (q p)).open_source.mem_nhds (by simp [hp]))
    filter_upwards [hev1, hev2] with s hs1 hs2
    have hinv : (fun j => (chartAt ℂ (p j)).symm (chartAt ℂ (p j)
        (Γ (θ + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j))) =
        Γ (θ + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) :=
      funext fun j => (chartAt ℂ (p j)).left_inv (hs1 j)
    change chartAt (Fin d → ℂ) x₀ (q (Γ (θ + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)))) =
      chartAt (Fin d → ℂ) x₀ ((chartAt (Fin d → ℂ) (q p)).symm
        (chartAt (Fin d → ℂ) (q p) (q fun j => (chartAt ℂ (p j)).symm (chartAt ℂ (p j)
          (Γ (θ + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j)))))
    rw [hinv, (chartAt (Fin d → ℂ) (q p)).left_inv hs2]
  -- a continuous choice of the parameters near `σ₀`
  set sec : (Fin d → Circle) → Fin d → ℝ :=
    fun σ j => θ₀ j + Complex.arg ((σ j / Circle.exp (θ₀ j) : Circle) : ℂ) with hsec
  have hsecexp : ∀ σ j, Circle.exp (sec σ j) = σ j := fun σ j => by
    rw [hsec, Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  have hsec0 : sec σ₀ = θ₀ := by
    funext j
    simp [hsec, hθ₀]
  have hseccont : ContinuousAt sec σ₀ := by
    refine continuousAt_pi.2 fun j => continuousAt_const.add ?_
    refine ContinuousAt.comp (g := Complex.arg)
      (f := fun σ : Fin d → Circle => ((σ j / Circle.exp (θ₀ j) : Circle) : ℂ))
      (Complex.continuousAt_arg (by simp [hθ₀, Complex.one_mem_slitPlane])) ?_
    exact (continuous_subtype_val.comp ((continuous_apply j).div' continuous_const)).continuousAt
  have hG : ContinuousAt
      (fun θ => (Matrix.of fun i k : Fin d => fderiv ℝ F θ (Pi.single k 1) i).det) θ₀ := by
    have h1 := (hFd.fderiv_right (m := 0) (by norm_num)).continuousAt
    refine (continuous_id.matrix_det.continuousAt).comp
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => ?_)
    exact (continuous_apply i).continuousAt.comp (h1.clm_apply continuousAt_const)
  refine (ContinuousAt.comp_of_eq hG hseccont hsec0).congr ?_
  filter_upwards [(hsec0 ▸ hseccont.tendsto).eventually hder] with σ hσ
  have hpt : Γ (sec σ) = fun j => c j (σ j) := by
    funext j
    simp [hΓ, hsecexp]
  simp only [Function.comp_apply, frameDet, hσ, hpt, hsecexp]

end Derivative

variable [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] {q : (Fin d → S) → X}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

omit [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
include hq hfib in
/-- The parameters of the point of a torus are unique and depend continuously on the point. -/
theorem isClosedEmbedding_torus {c : Fin d → Circle → S} (hc : IsCurveFamily c) :
    Topology.IsClosedEmbedding fun σ : Fin d → Circle => q fun j => c j (σ j) := by
  refine Continuous.isClosedEmbedding (hq.continuous.comp (continuous_pi fun j =>
    (hc.continuous j).comp (continuous_apply j))) fun σ σ' h => funext fun j => hc.injective j ?_
  exact (congrFun (MaslovUnique.eq_of_forall_mem (fun p p' => (hfib p p').1)
    (c := fun k => range (c k)) hc.disjoint (p := fun j => c j (σ j))
    (p' := fun j => c j (σ' j)) (fun k => mem_range_self _) (fun k => mem_range_self _) h) j).symm

include hq hfib hbij in
/-- Along a family of arcs on a torus, the parameters of the points are continuous and so is the
determinant of the velocities in a frame, which has no zero. -/
theorem exists_frameDet_family {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {f : ℝ × ℂ → X} {K : Set (ℝ × ℂ)} (hf : ContinuousOn f K)
    {Ψ : ℝ × ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ : ∀ a ∈ K, (Ψ a).det ≠ 0 ∧ ∀ x₀, f a ∈ dom d x₀ →
      ContinuousWithinAt (fun b => (Ψ b).comp (change d x₀ (f b) (f b))) K a)
    {t₀ t₁ : ℝ} (hK : ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁, (b.1, Complex.exp (b.2 * I)) ∈ K)
    (hmem : ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁,
      f (b.1, Complex.exp (b.2 * I)) ∈ torus.model q fun k => range (c k)) :
    ∃ σ : ℝ × ℝ → Fin d → Circle,
      ContinuousOn (fun b => frameDet q c (σ b) (Ψ (b.1, Complex.exp (b.2 * I))))
        (Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁) ∧ ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁,
        q (fun j => c j (σ b j)) = f (b.1, Complex.exp (b.2 * I)) ∧
        frameDet q c (σ b) (Ψ (b.1, Complex.exp (b.2 * I))) ≠ 0 := by
  classical
  set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁ with hQ
  set e : ℝ × ℝ → ℝ × ℂ := fun b => (b.1, Complex.exp (b.2 * I)) with he
  have hec : Continuous e := by fun_prop
  have hemb := isClosedEmbedding_torus hq hfib hc
  set σ : ℝ × ℝ → Fin d → Circle := fun b =>
    if h : ∃ s : Fin d → Circle, q (fun j => c j (s j)) = f (e b) then h.choose else fun _ => 1
    with hσ
  have hσq : ∀ b ∈ Q, q (fun j => c j (σ b j)) = f (e b) := fun b hb => by
    obtain ⟨p, hp, hqp⟩ := hmem b hb
    choose s hs using hp
    have h : ∃ s : Fin d → Circle, q (fun j => c j (s j)) = f (e b) :=
      ⟨s, by rw [funext hs]; exact hqp⟩
    simp only [hσ, dif_pos h]
    exact h.choose_spec
  have hσc : ContinuousOn σ Q := by
    rw [hemb.isInducing.continuousOn_iff]
    exact (hf.comp hec.continuousOn hK).congr hσq
  set D : ℝ × ℝ → ℂ := fun b => frameDet q c (σ b) (Ψ (e b)) with hD
  have hD0 : ∀ b ∈ Q, D b ≠ 0 := fun b hb => by
    simp only [hD]
    rw [frameDet_eq]
    refine mul_ne_zero (hΨ _ (hK b hb)).1 (mul_ne_zero ?_
      (Finset.prod_ne_zero_iff.2 fun k _ => hc.velocity_ne_zero k _))
    have hinj : Function.Injective fun j => c j (σ b j) := fun i j hij => by
      by_contra hne
      exact Set.disjoint_left.1 (hc.disjoint hne) ⟨σ b i, rfl⟩ ⟨σ b j, hij.symm⟩
    exact (LinearEquiv.ofBijective (quotientDeriv q fun j => c j (σ b j)).toLinearMap
      (hbij _ hinj)).isUnit_det'.ne_zero
  have hDc : ContinuousOn D Q := by
    intro b₀ hb₀
    set x₀ := q fun j => c j (σ b₀ j) with hx₀
    have hx₀f : x₀ = f (e b₀) := hσq b₀ hb₀
    have h1 : ContinuousWithinAt (fun b => ((Ψ (e b)).comp (change d x₀ (f (e b)) (f (e b)))).det)
        Q b₀ :=
      ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
        (ContinuousWithinAt.comp (f := e)
          ((hΨ _ (hK b₀ hb₀)).2 x₀ (by rw [← hx₀f]; exact mem_chart_source _ x₀))
          hec.continuousWithinAt hK)
    have h2 := (continuousAt_frameDet hq hc (σ b₀)).comp_continuousWithinAt (hσc b₀ hb₀)
    have hev : ∀ᶠ b in 𝓝[Q] b₀, b ∈ Q ∧ f (e b) ∈ dom d x₀ :=
      eventually_mem_nhdsWithin.and (((hf.comp hec.continuousOn hK) b₀ hb₀).preimage_mem_nhdsWithin
        ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds (by
          simp only [Function.comp_apply, ← hx₀f]; exact mem_chart_source _ x₀)))
    have heq : ∀ b, b ∈ Q ∧ f (e b) ∈ dom d x₀ → D b =
        ((Ψ (e b)).comp (change d x₀ (f (e b)) (f (e b)))).det *
          frameDet q c (σ b) (change d (q fun j => c j (σ b j)) x₀ (q fun j => c j (σ b j))) /
          (ContinuousLinearMap.id ℂ (Fin d → ℂ)).det := by
      rintro b ⟨hb, hbd⟩
      have h12 : (change d x₀ (f (e b)) (f (e b))).det * (change d (f (e b)) x₀ (f (e b))).det =
          1 := by
        have h := congrArg ContinuousLinearMap.det
          (change_comp (mem_chart_source _ (f (e b))) hbd (mem_chart_source _ (f (e b))))
        rw [change_self (mem_chart_source _ (f (e b)))] at h
        exact (LinearMap.det_comp _ _).symm.trans (h.trans LinearMap.det_id)
      rw [show (ContinuousLinearMap.id ℂ (Fin d → ℂ)).det = 1 from LinearMap.det_id, div_one,
        hσq b hb]
      simp only [hD]
      rw [frameDet_eq, frameDet_eq,
        show ((Ψ (e b)).comp (change d x₀ (f (e b)) (f (e b)))).det =
          (Ψ (e b)).det * (change d x₀ (f (e b)) (f (e b))).det from LinearMap.det_comp _ _]
      linear_combination (Ψ (e b)).det *
        ((quotientDeriv q fun j => c j (σ b j)).det * ∏ k, velocity (c k) (σ b k)) * h12.symm
    refine ((h1.mul h2).div_const _).congr_of_eventuallyEq (hev.mono heq) (heq b₀ ?_)
    exact ⟨hb₀, hx₀f ▸ mem_chart_source _ x₀⟩
  exact ⟨σ, hDc, fun b hb => ⟨hσq b hb, hD0 b hb⟩⟩

omit [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] [TopologicalSpace S]
  [ChartedSpace ℂ S] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A continuous function without zeros on a rectangle has a continuous angle of its square. -/
theorem exists_turn_lift {s₀ s₁ t₀ t₁ : ℝ} {D : ℝ × ℝ → ℂ}
    (hDc : ContinuousOn D (Icc s₀ s₁ ×ˢ Icc t₀ t₁))
    (hD0 : ∀ b ∈ Icc s₀ s₁ ×ˢ Icc t₀ t₁, D b ≠ 0) :
    ∃ ϑ : ℝ × ℝ → ℝ, ContinuousOn ϑ (Icc s₀ s₁ ×ˢ Icc t₀ t₁) ∧
      ∀ b ∈ Icc s₀ s₁ ×ˢ Icc t₀ t₁, Complex.exp (ϑ b * I) = turn (D b) := by
  have hTc : ContinuousOn (fun b => turn (D b)) (Icc s₀ s₁ ×ˢ Icc t₀ t₁) := by
    refine ContinuousOn.pow (hDc.div (continuous_ofReal.comp_continuousOn hDc.norm) fun b hb => ?_) 2
    simpa using hD0 b hb
  obtain ⟨g, hgc, hg⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _)) hTc
    fun b hb => norm_ne_zero_iff.1 (by rw [norm_turn (hD0 b hb)]; exact one_ne_zero)
  refine ⟨fun b => (g b).im, Complex.continuous_im.comp_continuousOn hgc, fun b hb => ?_⟩
  have hre : (g b).re = 0 := by
    have := congrArg norm (hg b hb)
    rw [norm_turn (hD0 b hb), Complex.norm_exp, eq_comm, Real.exp_eq_one_iff] at this
    exact this
  show Complex.exp (((g b).im : ℝ) * I) = turn (D b)
  rw [show turn (D b) = Complex.exp (g b) from hg b hb]
  congr 1
  apply Complex.ext <;> simp [hre]

include hq hfib hbij in
/-- Along a family of arcs on a torus, the determinant of the velocities in a frame has a
continuous argument. -/
theorem exists_boundaryAngle_family {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {f : ℝ × ℂ → X} {K : Set (ℝ × ℂ)} (hf : ContinuousOn f K)
    {Ψ : ℝ × ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ : ∀ a ∈ K, (Ψ a).det ≠ 0 ∧ ∀ x₀, f a ∈ dom d x₀ →
      ContinuousWithinAt (fun b => (Ψ b).comp (change d x₀ (f b) (f b))) K a)
    {t₀ t₁ : ℝ} (hK : ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁, (b.1, Complex.exp (b.2 * I)) ∈ K)
    (hmem : ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁,
      f (b.1, Complex.exp (b.2 * I)) ∈ torus.model q fun k => range (c k)) :
    ∃ (σ : ℝ × ℝ → Fin d → Circle) (ϑ : ℝ × ℝ → ℝ),
      ContinuousOn ϑ (Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁) ∧ ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁,
        q (fun j => c j (σ b j)) = f (b.1, Complex.exp (b.2 * I)) ∧
        frameDet q c (σ b) (Ψ (b.1, Complex.exp (b.2 * I))) ≠ 0 ∧
        Complex.exp (ϑ b * I) = turn (frameDet q c (σ b) (Ψ (b.1, Complex.exp (b.2 * I)))) := by
  obtain ⟨σ, hDc, hσ⟩ := exists_frameDet_family hq hfib hbij hc hf hΨ hK hmem
  set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁ with hQ
  set D : ℝ × ℝ → ℂ := fun b => frameDet q c (σ b) (Ψ (b.1, Complex.exp (b.2 * I))) with hD
  have hD0 : ∀ b ∈ Q, D b ≠ 0 := fun b hb => (hσ b hb).2
  have hσq := fun b hb => (hσ b hb).1
  obtain ⟨ϑ, hϑc, hϑ⟩ := exists_turn_lift (D := D) hDc hD0
  exact ⟨σ, ϑ, hϑc, fun b hb => ⟨hσq b hb, hD0 b hb, hϑ b hb⟩⟩

omit [T2Space X] in
/-- Continuous frames and angles along the two arcs over a stage of a family of disks give a
Maslov index of the stage. -/
theorem hasMaslovIndex_slice {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {x y : X} {f : ℝ × ℂ → X}
    {Ψ : ℝ × ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, (Ψ p).det ≠ 0 ∧ ∀ x₀, f p ∈ dom d x₀ →
      ContinuousWithinAt (fun p => (Ψ p).comp (change d x₀ (f p) (f p)))
        (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) p)
    {σa σb : ℝ × ℝ → Fin d → Circle} {ϑa ϑb : ℝ × ℝ → ℝ}
    (hϑac : ContinuousOn ϑa (Icc (0 : ℝ) 1 ×ˢ Icc (-(π / 2)) (π / 2)))
    (hA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(π / 2)) (π / 2),
      q (fun j => a j (σa p j)) = f (p.1, Complex.exp (p.2 * I)) ∧
        frameDet q a (σa p) (Ψ (p.1, Complex.exp (p.2 * I))) ≠ 0 ∧
        Complex.exp (ϑa p * I) = turn (frameDet q a (σa p) (Ψ (p.1, Complex.exp (p.2 * I)))))
    (hϑbc : ContinuousOn ϑb (Icc (0 : ℝ) 1 ×ˢ Icc (π / 2) (3 * π / 2)))
    (hB : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (π / 2) (3 * π / 2),
      q (fun j => b j (σb p j)) = f (p.1, Complex.exp (p.2 * I)) ∧
        frameDet q b (σb p) (Ψ (p.1, Complex.exp (p.2 * I))) ≠ 0 ∧
        Complex.exp (ϑb p * I) = turn (frameDet q b (σb p) (Ψ (p.1, Complex.exp (p.2 * I)))))
    {Θx Θy : ℝ} (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) y Θy)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, f (s, z) = diskExtension w z) {μ : ℤ}
    (hμ : 2 * π * μ = (ϑa (s, π / 2) - ϑa (s, -(π / 2))) +
      (ϑb (s, 3 * π / 2) - ϑb (s, π / 2)) + 2 * (Θy - Θx)) :
    HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y w μ := by
  have hKs : ∀ z ∈ closedBall (0 : ℂ) 1, (s, z) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun z hz => mem_prod.2 ⟨hs, hz⟩
  refine ⟨fun z => Ψ (s, z), fun t => ϑa (s, t), fun t => ϑb (s, t), Θx, Θy,
    fun z₀ hz₀ => ⟨?_, ?_⟩, ?_, ?_, hΘx, hΘy, ?_⟩
  · have hu := (hΨ _ (hKs z₀ hz₀)).1
    let e := LinearMap.equivOfDetNeZero (Ψ (s, z₀)).toLinearMap hu
    exact ⟨LinearMap.toContinuousLinearMap e.symm.toLinearMap,
      ContinuousLinearMap.ext fun v => e.symm_apply_apply v⟩
  · have h := ((hΨ _ (hKs z₀ hz₀)).2 (diskExtension w z₀)
      (by rw [hw z₀ hz₀]; exact mem_chart_source _ _)).comp (f := fun z => (s, z))
      (Continuous.continuousWithinAt (by fun_prop)) hKs
    refine h.congr_of_eventuallyEq ?_ ?_
    · have hev : ∀ᶠ z in 𝓝[closedBall 0 1] z₀, z ∈ closedBall (0 : ℂ) 1 ∧
          diskExtension w z ∈ dom d (diskExtension w z₀) :=
        eventually_mem_nhdsWithin.and
          ((MultiplicityUnique.continuousOn_diskExtension w z₀ hz₀).preimage_mem_nhdsWithin
            ((chartAt (Fin d → ℂ) _).open_source.mem_nhds (mem_chart_source _ _)))
      filter_upwards [hev] with z hz
      simp only [Function.comp_apply, hw z hz.1]
      exact congrArg _ (mfderiv_chartAt_symm hz.2)
    · simp only [Function.comp_apply, hw z₀ hz₀]
      exact congrArg _ (mfderiv_chartAt_symm (mem_chart_source _ _))
  all_goals try refine ⟨?_, ?_⟩
  · exact hϑac.comp (by fun_prop) fun t ht => ⟨hs, ht⟩
  · refine ⟨fun t j => a j (σa (s, t) j), fun t j => velocity (a j) (σa (s, t) j),
      fun t => frameDet q a (σa (s, t)) (Ψ (s, Complex.exp (t * I))), fun t ht => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hA (s, t) ⟨hs, ht⟩
    refine ⟨e1.trans (hw _ (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le)), fun k => ⟨mem_range_self _, ?_⟩,
      rfl, e2, ?_⟩
    · simpa using isTangentVector_range_real_mul (ha.contMDiff k) (σa (s, t) k) 1
    · rw [e3]
      exact sq_eq_norm_mul_turn e2
  · exact hϑbc.comp (by fun_prop) fun t ht => ⟨hs, ht⟩
  · refine ⟨fun t j => b j (σb (s, t) j), fun t j => velocity (b j) (σb (s, t) j),
      fun t => frameDet q b (σb (s, t)) (Ψ (s, Complex.exp (t * I))), fun t ht => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hB (s, t) ⟨hs, ht⟩
    refine ⟨e1.trans (hw _ (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le)), fun k => ⟨mem_range_self _, ?_⟩,
      rfl, e2, ?_⟩
    · simpa using isTangentVector_range_real_mul (hb.contMDiff k) (σb (s, t) k) 1
    · rw [e3]
      exact sq_eq_norm_mul_turn e2
  · exact hμ

include hq hfib hbij in
/-- The stages of a homotopy of Whitney disks have one common Maslov index. -/
theorem exists_maslovIndex_family {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {x y : X} {u v : C(closedBall (0 : ℂ) 1, X)}
    (huv : ContinuousMap.HomotopicWith u v (IsWhitneyDisk (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) x y)) :
    ∃ μ : ℤ, HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y u μ ∧
      HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y v μ := by
  obtain ⟨H⟩ := huv
  set K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 with hK
  set f : ℝ × ℂ → X := fun p => diskExtension (H.toHomotopy.curry (projIcc 0 1 zero_le_one p.1)) p.2
    with hf
  have hfeq : ∀ p ∈ K, ∀ h : p.2 ∈ closedBall (0 : ℂ) 1,
      f p = H (projIcc 0 1 zero_le_one p.1, ⟨p.2, h⟩) := fun p _ h => by
    simp only [hf, diskExtension, dif_pos h]
    rfl
  have hfc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict f = fun p => H (projIcc 0 1 zero_le_one p.1.1, ⟨p.1.2, p.2.2⟩) :=
      funext fun p => hfeq p.1 p.2 p.2.2
    rw [this]
    exact H.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  have hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩ t ⟨ht0, ht1⟩
    refine ⟨⟨mul_nonneg ht0 hs.1, mul_le_one₀ ht1 hs.1 hs.2⟩, ?_⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_one₀ ht1 (norm_nonneg z) hz
  obtain ⟨Ψ, hΨ⟩ := exists_frame (d := d) (isCompact_Icc.prod (isCompact_closedBall 0 1)) hray hfc
  have hexpK : ∀ t₀ t₁ : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁,
      (p.1, Complex.exp (p.2 * I)) ∈ K := fun t₀ t₁ p hp =>
    ⟨hp.1, mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩
  have hW : ∀ p ∈ K, ∀ h : p.2 ∈ closedBall (0 : ℂ) 1, ‖p.2‖ = 1 →
      (0 ≤ p.2.re → f p ∈ torus.model q fun k => range (a k)) ∧
      (p.2.re ≤ 0 → f p ∈ torus.model q fun k => range (b k)) := fun p hp h hn => by
    rw [hfeq p hp h]
    exact ⟨(H.prop _).2.2.1 ⟨p.2, h⟩ hn, (H.prop _).2.2.2 ⟨p.2, h⟩ hn⟩
  have hcos : ∀ t : ℝ, (Complex.exp (t * I)).re = Real.cos t := Complex.exp_ofReal_mul_I_re
  obtain ⟨σa, ϑa, hϑac, hA⟩ := exists_boundaryAngle_family hq hfib hbij ha hfc hΨ
    (t₀ := -(π / 2)) (t₁ := π / 2) (hexpK _ _) fun p hp =>
    (hW _ (hexpK _ _ p hp) (hexpK _ _ p hp).2 (Complex.norm_exp_ofReal_mul_I _)).1
      (by rw [hcos]; exact Real.cos_nonneg_of_mem_Icc hp.2)
  obtain ⟨σb, ϑb, hϑbc, hB⟩ := exists_boundaryAngle_family hq hfib hbij hb hfc hΨ
    (t₀ := π / 2) (t₁ := 3 * π / 2) (hexpK _ _) fun p hp =>
    (hW _ (hexpK _ _ p hp) (hexpK _ _ p hp).2 (Complex.norm_exp_ofReal_mul_I _)).2
      (by rw [hcos]; exact Real.cos_nonpos_of_pi_div_two_le_of_le hp.2.1 (by linarith [hp.2.2]))
  have hπ : 0 < π := Real.pi_pos
  have ea₀ : Complex.exp ((-(π / 2) : ℝ) * I) = -I := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have ea₁ : Complex.exp ((π / 2 : ℝ) * I) = I := by
    apply Complex.ext <;> simp
  have eb₁ : Complex.exp ((3 * π / 2 : ℝ) * I) = -I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
      Complex.exp_add, ea₀, Complex.exp_two_pi_mul_I, mul_one]
  have hx : ∀ s ∈ Icc (0 : ℝ) 1, f (s, -I) = x := fun s hs => by
    rw [hfeq (s, -I) ⟨hs, by simp⟩ (by simp)]
    exact (H.prop _).1 _ rfl
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, f (s, I) = y := fun s hs => by
    rw [hfeq (s, I) ⟨hs, by simp⟩ (by simp)]
    exact (H.prop _).2.1 _ rfl
  have ma₀ : ∀ s ∈ Icc (0 : ℝ) 1, (s, -(π / 2)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(π / 2)) (π / 2) :=
    fun s hs => ⟨hs, le_rfl, by linarith⟩
  have ma₁ : ∀ s ∈ Icc (0 : ℝ) 1, (s, π / 2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(π / 2)) (π / 2) :=
    fun s hs => ⟨hs, by linarith, le_rfl⟩
  have mb₀ : ∀ s ∈ Icc (0 : ℝ) 1, (s, π / 2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (π / 2) (3 * π / 2) :=
    fun s hs => ⟨hs, le_rfl, by linarith⟩
  have mb₁ : ∀ s ∈ Icc (0 : ℝ) 1, (s, 3 * π / 2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (π / 2) (3 * π / 2) :=
    fun s hs => ⟨hs, by linarith, le_rfl⟩
  have hqa₀ : ∀ s ∈ Icc (0 : ℝ) 1, q (fun j => a j (σa (s, -(π / 2)) j)) = x := fun s hs => by
    rw [(hA _ (ma₀ s hs)).1, ea₀, hx s hs]
  have hqa₁ : ∀ s ∈ Icc (0 : ℝ) 1, q (fun j => a j (σa (s, π / 2) j)) = y := fun s hs => by
    rw [(hA _ (ma₁ s hs)).1, ea₁, hy s hs]
  have hqb₀ : ∀ s ∈ Icc (0 : ℝ) 1, q (fun j => b j (σb (s, π / 2) j)) = y := fun s hs => by
    rw [(hB _ (mb₀ s hs)).1, ea₁, hy s hs]
  have hqb₁ : ∀ s ∈ Icc (0 : ℝ) 1, q (fun j => b j (σb (s, 3 * π / 2) j)) = x := fun s hs => by
    rw [(hB _ (mb₁ s hs)).1, eb₁, hx s hs]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨Θx, hΘx, hCx⟩ := exists_isCornerAngle (hq.mdifferentiable one_ne_zero) hfib ha hb
    ((hqa₀ 0 h0).trans (hqb₁ 0 h0).symm)
  obtain ⟨Θy, hΘy, hCy⟩ := exists_isCornerAngle (hq.mdifferentiable one_ne_zero) hfib ha hb
    ((hqa₁ 0 h0).trans (hqb₀ 0 h0).symm)
  rw [hqa₀ 0 h0] at hΘx
  rw [hqa₁ 0 h0] at hΘy
  have hia := (isClosedEmbedding_torus hq hfib ha).injective
  have hib := (isClosedEmbedding_torus hq hfib hb).injective
  set Φ : ℝ → ℝ := fun s => (ϑa (s, π / 2) - ϑa (s, -(π / 2))) +
    (ϑb (s, 3 * π / 2) - ϑb (s, π / 2)) + 2 * (Θy - Θx) with hΦ
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, Φ s = 2 * π * n := fun s hs => by
    have cy : Complex.exp (ϑb (s, π / 2) * I) =
        Complex.exp (ϑa (s, π / 2) * I) * Complex.exp ((2 * Θy : ℝ) * I) := by
      rw [(hA _ (ma₁ s hs)).2.2, (hB _ (mb₀ s hs)).2.2,
        hia ((hqa₁ s hs).trans (hqa₁ 0 h0).symm), hib ((hqb₀ s hs).trans (hqb₀ 0 h0).symm)]
      exact hCy _
    have cx : Complex.exp (ϑb (s, 3 * π / 2) * I) =
        Complex.exp (ϑa (s, -(π / 2)) * I) * Complex.exp ((2 * Θx : ℝ) * I) := by
      rw [(hA _ (ma₀ s hs)).2.2, (hB _ (mb₁ s hs)).2.2,
        hia ((hqa₀ s hs).trans (hqa₀ 0 h0).symm), hib ((hqb₁ s hs).trans (hqb₁ 0 h0).symm),
        ea₀, eb₁]
      exact hCx _
    have hone : Complex.exp ((Φ s : ℝ) * I) = 1 := by
      rw [show ((Φ s : ℝ) : ℂ) * I =
          ((ϑa (s, π / 2) : ℂ) * I + ((2 * Θy : ℝ) : ℂ) * I + (ϑb (s, 3 * π / 2) : ℂ) * I) -
          ((ϑa (s, -(π / 2)) : ℂ) * I + ((2 * Θx : ℝ) : ℂ) * I + (ϑb (s, π / 2) : ℂ) * I) by
        simp only [hΦ]; push_cast; ring, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
        Complex.exp_add, Complex.exp_add, ← cy, ← cx, div_eq_one_iff_eq (mul_ne_zero
          (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))]
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hone
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    linarith
  have hΦc : ContinuousOn (fun s => Φ s / (2 * π)) (Icc 0 1) := by
    refine ContinuousOn.div_const ((((hϑac.comp (by fun_prop) fun s hs => ma₁ s hs).sub
      (hϑac.comp (by fun_prop) fun s hs => ma₀ s hs)).add
      ((hϑbc.comp (by fun_prop) fun s hs => mb₁ s hs).sub
      (hϑbc.comp (by fun_prop) fun s hs => mb₀ s hs))).add continuousOn_const) _
  choose n hn using hint
  have hnc : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Φ s / (2 * π) = n s hs := fun s hs => by
    rw [hn s hs]
    field_simp
  have hconst : n 1 h1 = n 0 h0 := by
    have h := isPreconnected_Icc.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ))
      (isDiscrete_iff_discreteTopology.2 (DiscreteTopology.of_continuous_injective
        Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.continuous
        Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.injective)) hΦc (fun s hs => ⟨n s hs, (hnc s hs).symm⟩) h1 h0
    rw [hnc 1 h1, hnc 0 h0] at h
    exact_mod_cast h
  have hstage : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) (w : C(closedBall (0 : ℂ) 1, X)),
      (∀ z ∈ closedBall (0 : ℂ) 1, f (s, z) = diskExtension w z) →
      HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y w (n s hs) := by
    exact fun s hs w hw => hasMaslovIndex_slice ha hb hΨ hϑac hA hϑbc hB hΘx hΘy hs hw
      (hn s hs).symm
  refine ⟨n 0 h0, hstage 0 h0 u fun z hz => ?_, hconst ▸ hstage 1 h1 v fun z hz => ?_⟩
  · rw [hfeq (0, z) ⟨h0, hz⟩ hz, projIcc_left, diskExtension, dif_pos hz]
    exact H.apply_zero _
  · rw [hfeq (1, z) ⟨h1, hz⟩ hz, projIcc_right, diskExtension, dif_pos hz]
    exact H.apply_one _

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] in
/-- Crossing families satisfy the conditions under which the Maslov index of a disk is unique. -/
theorem tangentLines {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) :
    (∀ k p τ τ', IsTangentVector (range (a k)) p τ → IsTangentVector (range (a k)) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ) ∧
    (∀ p τ τ', IsTangentVector (⋃ j, range (b j)) p τ → IsTangentVector (⋃ j, range (b j)) p τ' →
      τ ≠ 0 → ∃ r : ℝ, τ' = r * τ) ∧
    ∀ k p τ τ', IsTangentVector (range (a k)) p τ → IsTangentVector (⋃ j, range (b j)) p τ' →
      τ ≠ 0 → τ' ≠ 0 → (τ' / τ).im ≠ 0 := by
  have hmem : ∀ {A : Set S} {p : S} {τ : ℂ}, IsTangentVector A p τ → p ∈ A := by
    rintro A p τ ⟨γ, h0, hγ, -⟩
    exact h0 ▸ hγ 0
  have hline : ∀ {v τ τ' : ℂ} {r r' : ℝ}, τ = r * v → τ' = r' * v → τ ≠ 0 →
      ∃ t : ℝ, τ' = t * τ := by
    intro v τ τ' r r' h h' h0
    subst h h'
    have hr : (r : ℂ) ≠ 0 := left_ne_zero_of_mul h0
    exact ⟨r' / r, by push_cast; field_simp⟩
  refine ⟨fun k p τ τ' h h' h0 => ?_, fun p τ τ' h h' h0 => ?_, fun k p τ τ' h h' h0 h0' => ?_⟩
  · obtain ⟨s, rfl⟩ := hmem h
    obtain ⟨r, hr⟩ := (isTangentVector_range_iff (ha.contMDiff k) (ha.injective k)
      (ha.velocity_ne_zero k)).1 h
    obtain ⟨r', hr'⟩ := (isTangentVector_range_iff (ha.contMDiff k) (ha.injective k)
      (ha.velocity_ne_zero k)).1 h'
    exact hline hr hr' h0
  · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 (hmem h)
    obtain ⟨r, hr⟩ := (isTangentVector_iUnion_iff hb).1 h
    obtain ⟨r', hr'⟩ := (isTangentVector_iUnion_iff hb).1 h'
    exact hline hr hr' h0
  · obtain ⟨s, rfl⟩ := hmem h
    obtain ⟨r, rfl⟩ := (isTangentVector_range_iff (ha.contMDiff k) (ha.injective k)
      (ha.velocity_ne_zero k)).1 h
    obtain ⟨j, t, hjt⟩ := mem_iUnion.1 (hmem h')
    rw [← hjt] at h'
    obtain ⟨r', rfl⟩ := (isTangentVector_iUnion_iff hb).1 h'
    have hc := hab k j s t hjt.symm
    have hr : r ≠ 0 := fun e => h0 (by simp [e])
    have hr' : r' ≠ 0 := fun e => h0' (by simp [e])
    have key : ((r' : ℂ) * velocity (b j) t / ((r : ℂ) * velocity (a k) s)).im =
        r' / r * ((starRingEnd ℂ (velocity (a k) s) * velocity (b j) t).im /
          normSq (velocity (a k) s)) := by
      simp [Complex.div_im, Complex.normSq_mul, Complex.mul_re, Complex.mul_im]
      field_simp
      ring
    rw [key]
    exact mul_ne_zero (div_ne_zero hr' hr)
      (div_ne_zero hc (normSq_pos.2 (ha.velocity_ne_zero k s)).ne')

include hq hfib hbij in
/-- For crossing families of curves, every class of Whitney disks has exactly one Maslov
index. -/
theorem existsUnique_hasClassMaslovIndex {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {x y : X}
    (φ : WhitneyClass (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      x y) :
    ∃! μ, HasClassMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) φ μ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨μ, hμ, -⟩ := exists_maslovIndex_family hq hfib hbij ha hb
    (ContinuousMap.HomotopicWith.refl u hu)
  refine ⟨μ, ⟨u, hu, rfl, hμ⟩, ?_⟩
  rintro μ' ⟨v, hv, he, hμ'⟩
  obtain ⟨ν, hν, hν'⟩ := exists_maslovIndex_family hq hfib hbij ha hb
    ((WhitneyClass.mk_eq_mk_iff ⟨v, hv⟩ ⟨u, hu⟩).1 he)
  obtain ⟨hta, htb, htr⟩ := tangentLines ha hb hab
  have huniq : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {m m' : ℤ},
      HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y w m →
      HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y w m' → m = m' :=
    fun h h' => MaslovUnique.hasMaslovIndex_unique_of_fibres (fun p p' => (hfib p p').1)
      ha.disjoint hb.disjoint hta htb htr h h'
  exact (huniq hμ' hν).trans (huniq hν' hμ)

end ClassMaslov

end HeegaardFloer
