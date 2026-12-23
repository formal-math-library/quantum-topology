/-
Units of the tracks of a homotopy.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.TwistedHomotopy
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Umkehr

/-!
# Units of the tracks of a homotopy

The twists pulled back along two homotopic maps differ by the units of the tracks of the points.  A
null-homotopic map sends cycles of positive degree to boundaries.

## Main results

* `Canon.EdgeTwist.val_mul_track`: the units of homotopic paths.
* `Canon.EdgeTwist.exists_boundary_eq_of_nullhomotopic`: null-homotopic maps kill cycles.
-/

open Finsupp HandleCalculus.Gompf

noncomputable section

namespace Canon.EdgeTwist

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R S : Type} [CommRing R] [CommRing S] {n k : ℕ} (θ : EdgeTwist Y R)

/-- The units of two homotopic paths differ by those of the tracks of their ends. -/
theorem val_mul_track (K : C(unitInterval × X, Y)) (σ : SingularSimplex X 1) :
    θ.val ((K.curry 0).comp σ) * θ.val (trackSimplex K (σ (simplexVertex 1))) =
      θ.val (trackSimplex K (σ (simplexVertex 0))) * θ.val ((K.curry 1).comp σ) := by
  have hv : ∀ v : Fin 2 → ClosedSimplex 3, ![v 0, v 1] = v := fun v => by
    funext i
    fin_cases i <;> rfl
  have h₁ : θ.segment (homotopyPrism K σ) (lowerEnd 1 0) (lowerEnd 1 1) =
      θ.val ((K.curry 0).comp σ) := by
    rw [segment, ← homotopyPrism_lower, hv]
  have h₂ : θ.segment (homotopyPrism K σ) (upperEnd 1 0) (upperEnd 1 1) =
      θ.val ((K.curry 1).comp σ) := by
    rw [segment, ← homotopyPrism_upper, hv]
  rw [← h₁, ← h₂, ← homotopyPrism_comp_track, ← homotopyPrism_comp_track]
  exact (θ.segment_trans _ _ _ _).symm.trans (θ.segment_trans _ _ _ _)

/-- A continuous map carries the chain homotopy of a homotopy to that of the composite. -/
theorem pushTwisted_prism (θ : EdgeTwist Z R) (g : C(Y, Z)) (K : C(unitInterval × X, Y))
    (c : TwistedChains X R k) :
    pushTwisted R g (k + 1) ((θ.comap g).prism K k c) = θ.prism (g.comp K) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, prism, linearCombination_single, one_smul, pushTwisted_realize]
    rfl

/-- The chain homotopy of a homotopy on the image of a chain. -/
theorem prism_pushTwisted (K : C(unitInterval × X, Y)) (g : C(Z, X)) (c : TwistedChains Z R k) :
    θ.prism K k (pushTwisted R g k c) =
      θ.prism (K.comp ((ContinuousMap.id _).prodMap g)) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, pushTwisted_single, prism, linearCombination_single, one_smul]
    rfl

/-- The realisation of affine chains under a ring homomorphism. -/
theorem mapCoeffs_realize (ψ : R →+* S) (σ : SingularSimplex Y n) (c : AffineChains n k) :
    mapCoeffs ψ k (θ.realize σ k c) = (θ.mapRing ψ).realize σ k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    simp only [realize_single, map_zsmul, map_smulₛₗ, mapCoeffs_single, map_one]
    rfl

/-- The chain homotopy of a homotopy under a ring homomorphism. -/
theorem mapCoeffs_prism (ψ : R →+* S) (K : C(unitInterval × X, Y)) (c : TwistedChains X R k) :
    mapCoeffs ψ (k + 1) (θ.prism K k c) = (θ.mapRing ψ).prism K k (mapCoeffs ψ k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smulₛₗ, mapCoeffs_single, map_one, prism, linearCombination_single, one_smul,
      mapCoeffs_realize, RingHom.id_apply]

/-- The unit of a constant path. -/
theorem val_const (y : Y) : θ.val (ContinuousMap.const _ y) = 1 :=
  θ.segment_self (ContinuousMap.const (ClosedSimplex 0) y) (simplexVertex 0)

/-- The boundary of a constant simplex. -/
theorem boundary_const (y : Y) : θ.boundary k (single (ContinuousMap.const _ y) 1) =
    if Even k then 0 else single (ContinuousMap.const _ y) 1 := by
  have h : ∀ i : Fin (k + 2), ((-1 : R) ^ (i : ℕ) * (θ.height
      (ContinuousMap.const (ClosedSimplex (k + 1)) y) (simplexVertex (i.succAbove 0)) : Rˣ)) •
        single (SingularSimplex.face (ContinuousMap.const (ClosedSimplex (k + 1)) y) i) (1 : R) =
      (-1 : R) ^ (i : ℕ) • single (ContinuousMap.const _ y) 1 := fun i => by
    rw [show θ.height (ContinuousMap.const (ClosedSimplex (k + 1)) y)
      (simplexVertex (i.succAbove 0)) = 1 from θ.val_const y, Units.val_one, mul_one]
    rfl
  rw [boundary, linearCombination_single, one_smul, Finset.sum_congr rfl fun i _ => h i,
    ← Finset.sum_smul, Fin.sum_neg_one_pow]
  simp [Nat.even_add]

/-- **Null-homotopic maps** send cycles of positive degree to boundaries. -/
theorem exists_boundary_eq_of_nullhomotopic {f : C(X, Y)} (hf : f.Nullhomotopic)
    {c : TwistedChains X R (k + 1)} (hc : (θ.comap f).boundary k c = 0) :
    ∃ w, θ.boundary (k + 1) w = pushTwisted R f (k + 1) c := by
  obtain ⟨y, ⟨F⟩⟩ := hf
  let K : C(unitInterval × X, Y) := F.toContinuousMap
  have h₀ : K.curry 0 = f := ContinuousMap.ext F.apply_zero
  have h₁ : K.curry 1 = ContinuousMap.const X y := ContinuousMap.ext F.apply_one
  have hs : θ.pushEnd K (k + 1) c ∈ Submodule.span R {single (ContinuousMap.const _ y) 1} := by
    rw [pushEnd, h₁, linearCombination_apply, Finsupp.sum]
    exact sum_mem fun σ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span rfl))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hs
  have hP := θ.boundary_prism_of_boundary_eq_zero K (c := c) (by rwa [h₀])
  rw [h₀, ← hr] at hP
  by_cases hk : Even k
  · refine ⟨r • single (ContinuousMap.const _ y) 1 - θ.prism K (k + 1) c, ?_⟩
    rw [map_sub, hP, map_smul, boundary_const, if_neg (by simpa [Nat.even_add_one] using hk),
      sub_sub_cancel]
  · have h := congrArg (θ.boundary k) hP
    rw [boundary_boundary, map_sub, ← boundary_pushTwisted, hc, map_zero, sub_zero, map_smul,
      boundary_const, if_neg hk, smul_single, smul_eq_mul, mul_one, eq_comm, single_eq_zero] at h
    exact ⟨-θ.prism K (k + 1) c, by rw [map_neg, hP, h, zero_smul, zero_sub, neg_neg]⟩

end Canon.EdgeTwist

end
