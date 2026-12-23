/-
The product of a torus and a covering of the plane without insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfSlicing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterHalf

/-!
# Halves without insertions

On a half of a twisted space without a perturbation and without insertions the charges of the
solutions are not negative, and the solutions with the charge zero are flat.  So the product of a
torus and a covering of the plane is in general position.

## Main results

* `FurtherProofs.PropertyP.IsSolution.curvature_eq_zero_of_charge`: solutions without charge.
* `FurtherProofs.PropertyP.TwistedHalf.isRegularData_nil`: data without insertions.
-/

open scoped Manifold ContDiff NNReal Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Charge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]}

/-- **The energy** of a solution without perturbation is its charge. -/
theorem IsSolution.integral_energyDensity_eq (hA : IsSolution he (0 : Perturbation e q) A) :
    ∫ x, energyDensity he A x ∂frameVolume e = 4 * Real.pi ^ 2 * charge he A := by
  simp [hA.integral_energyDensity]

/-- **The charge is not negative.** -/
theorem IsSolution.charge_nonneg (hA : IsSolution he (0 : Perturbation e q) A) :
    0 ≤ charge he A := by
  have h1 : 0 ≤ ∫ x, energyDensity he A x ∂frameVolume e :=
    integral_nonneg (energyDensity_nonneg he A)
  rw [hA.integral_energyDensity_eq] at h1
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

/-- **Solutions without charge are flat.** -/
theorem IsSolution.curvature_eq_zero_of_charge [BoundarylessManifold I M]
    (hA : IsSolution he (0 : Perturbation e q) A) (hc : charge he A = 0) (i j : Fin 4) (x : M) :
    curvature he A i j x = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have h1 := hA.integral_energyDensity_eq
  rw [hc, mul_zero] at h1
  have h2 : energyDensity he A = 0 :=
    (hA.isConnection.continuous_energyDensity.ae_eq_iff_eq _ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (energyDensity_nonneg he A) hA.integrable).1 h1)
  have h3 := sq_norm_curvature_le he A i j x
  rw [h2, Pi.zero_apply] at h3
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

end Charge

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {ϑ : Type}

/-- An empty list has no places. -/
local instance isEmpty_fin_length_nil {α : Type*} : IsEmpty (Fin ([] : List α).length) :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- **Data without insertions.** -/
theorem TwistedHalf.isCountData_nil (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (hN : ∀ (g : Fin 2 → ℤˣ) (y : N), g • y ∈ connectedComponent y)
    {S : SliceTerm hf pairTwist} (hS : ∀ B, S.toFun B = 0) (hS' : ∀ B b, S.deriv B b = 0)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place L.toPiece)).length) ϑ ℂ) :
    L.IsCountData S univ [] 0 C where
  isEndTerm :=
    { isLocalOver := Perturbation.isLocalOver_zero
      toFun_eq := fun i y _ _ => by simp [hS]
      deriv_eq := fun i y _ _ _ => by simp [hS'] }
  exists_hasDomain := ⟨0, fun _ _ _ => rfl⟩
  exists_isSlicedBy := ⟨0, L.endSlicing hf hN 0, fun y => ⟨_, y, rfl⟩,
    { mem_neck := fun y ht => ⟨(_, y), ⟨ht, mem_connectedComponent⟩, rfl⟩
      time_eq := fun {t} y ht => (sub_zero _).trans (L.isProductEnd.height (t, y) ht)
      pos := fun {x} _ _ hx => hx.trans_eq (sub_zero _)
      Ioi_subset := fun _ => (congrArg Ioi neg_zero).superset }, .zero⟩
  isAdmissible := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    isEmptyElim⟩
  isAt := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    fun {i} => isEmptyElim i, fun {i} => isEmptyElim i⟩
  runsIn := isEmptyElim
  exists_region_subset := ⟨0, isEmptyElim⟩
  exists_isFreePart := ⟨univ,
    { isOpen := isOpen_univ
      smul_mem := fun _ _ _ => trivial
      isPreconnected := fun _ => by
        rw [univ_inter]
        exact isPreconnected_connectedComponent
      neck_mem_iff := fun _ => Iff.rfl
      disjoint := disjoint_bot_right
      exists_subset := ⟨0, subset_univ _⟩ }, isEmptyElim⟩

/-- **Data without insertions are in general position** if the flat connections are regular and all
limits on the neck have the same level. -/
theorem TwistedHalf.isRegularData_nil (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (hN : ∀ (g : Fin 2 → ℤˣ) (y : N), g • y ∈ connectedComponent y)
    {S : SliceTerm hf pairTwist} (hS : ∀ B, S.toFun B = 0) (hS' : ∀ B b, S.deriv B b = 0)
    {κ : Type*} (x : κ → Fin 3 → N → ℍ[ℝ]) (m : ℝ) [Fintype ϑ]
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place L.toPiece)).length) ϑ ℂ)
    (h : C.IsAdmissible (0 : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) →
      ∀ B, IsConnection (𝓡 4) pairTwist B → (∃ K : ℝ, ∀ i y, ‖B i y‖ ≤ K) →
        (∀ i j y, curvature L.toPiece.isLocalFrameOn B i j y = 0) → ∀ z, IsRegularInsertion
          L.toPiece.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) _ pairTwist) C B z) :
    L.IsRegularData S univ x (fun _ => m) m [] 0 C := by
  have h1 := L.isCountData_nil hN hS hS' C
  refine ⟨h1, ⟨h1.isAdmissible, isEmptyElim, fun y => ?_, fun {k B K y} hB _ _ _ => ?_⟩, ?_⟩
  · rw [eq_empty_of_isEmpty {i | ∃ g : Fin 2 → ℤˣ, g • y ∈ C.region i}, ncard_empty]
    exact Nat.card_pos
  · rw [Finset.eq_empty_of_isEmpty K]
    simpa using hB.charge_nonneg
  · rintro k b z hb ⟨hB, hB', -, hc, -⟩
    have hb0 : b = 0 := by simpa using hb
    exact h h1.isAdmissible _ hB.isConnection hB' (hB.curvature_eq_zero_of_charge (hc.trans hb0)) _

/-! ### The product of a torus and a covering of the plane -/

variable {k : ℕ} [NeZero k] (Z : PuncturedPlane k) (n : Fin 2 → ℤ)

omit [NeZero k] in
/-- The half translations preserve the tori. -/
theorem smul_mem_connectedComponent_halfTori (g : Fin 2 → ℤˣ) (y : HalfTori k) :
    g • y ∈ connectedComponent y := by
  obtain ⟨ζ, x, rfl⟩ := isTorusUnion_slicePoint.exists_eq y
  rw [smul_slicePoint]
  have h : Continuous (slicePoint (k := k) ζ) :=
    (isTorusUnion_slicePoint.isLocalDiffeomorph ζ).contMDiff.continuous
  exact (isPreconnected_range h).subset_connectedComponent ⟨x, rfl⟩ ⟨_, rfl⟩

variable [MeasurableSpace (torusHalf Z n).toPiece] [BorelSpace (torusHalf Z n).toPiece]
  [MeasurableSpace (HalfTori k)] [BorelSpace (HalfTori k)]
  {hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -slicesFrame k i y) univ}
  {κ : Type*} (x : κ → Fin 3 → HalfTori k → ℍ[ℝ]) (m : ℝ) [Fintype ϑ]
  (C : Insertions (torusHalf Z n).toPiece.frame (Fin 2 → ℤˣ)
    (Fin ([] : List (Place (torusHalf Z n).toPiece)).length) ϑ ℂ)

/-- It is so with every later start of the neck. -/
theorem isRegularData_later_torusHalf (b : ℝ≥0) :
    ((torusHalf Z n).later b).IsRegularData
      ((0 : SliceTerm (isLocalFrameOn_slicesFrame k) pairTwist).reverse hf') univ x (fun _ => m) m
      [] 0 C :=
  ((torusHalf Z n).later b).isRegularData_nil smul_mem_connectedComponent_halfTori (fun _ => rfl)
    (fun _ _ => rfl) x m C fun hC _ hB hB' hF z =>
      (isRegularInsertion_torusHalf Z n hC hB hB' hF z (isComplexField_torusHalf Z n)).1

end FurtherProofs.PropertyP
