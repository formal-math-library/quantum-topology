/-
The twist forms of a core subalgebra are the pairings with the powers of the ribbon element.
-/
import Canon.Lemmas.Checks.Hadic.ClaspForm

/-!
# The twist forms of a ribbon Hopf algebra

Let `A` be a topological ribbon Hopf algebra over `k⟦X⟧` with ribbon element `r`, and let `B` be a
core subalgebra of `A`.  The twist forms `T₊` and `T₋` of `B` are the forms `y ↦ ⟨r, y⟩` and
`y ↦ ⟨r⁻¹, y⟩` for the clasp form of `B`.  They do not depend on the presentation of the clasp
element by two families of elements of `B`.

## Main results

* `Hadic.isTwistForm_iff_apply_zpow`: the twist form for the sign `σ` is `y ↦ ⟨r ^ σ, y⟩`.
* `Hadic.IsTwistForm.unique`: it does not depend on the presentation.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g r : A}
  {B : Subalgebra k⟦X⟧ A} {ι κ : Type*} {c' c'' : ι → B} {d' d'' : κ → B}

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- For a clasp form `L` an element `x` of the closure of `B` is the sum `∑ L(x, c'(i)) c''(i)`. -/
theorem IsClaspForm.hasSum_apply_smul
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (x : closure k (Subalgebra.toSubmodule B)) :
    HasSum k (fun i => L x (c' i) • (c'' i : A)) (x : A) := by
  obtain ⟨a, ha⟩ := hL.exists_hasSum x
  simpa only [Checks.HadicClaspForm.apply_basis hL x ha] using ha

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- A presentation `∑ c'(i) ⊗ c''(i)` of the clasp element converges already in `B ⊗̂ A`. -/
theorem IsClaspPresentation.exists_hasSum_tmul (hc : IsClaspPresentation k S R B c' c'') :
    ∃ z : completedTensor k B A, HasSum k (fun i => tmul k (c' i) (c'' i : A)) z ∧
      completionLinearMap k (TensorProduct.map B.val.toLinearMap LinearMap.id) z =
        claspElement k S R := by
  have h1 : IsZeroConvergent k fun i => tmul k (c' i) (c'' i : A) :=
    (isZeroConvergent_iff k).2 fun n => by
      obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 hc.isZeroConvergent_right n
      refine ⟨F, fun i hi => ?_⟩
      obtain ⟨y, hy⟩ := hF i hi
      exact ⟨tmul k (c' i) y, by rw [hy, tmul_smul]⟩
  obtain ⟨z, hz⟩ := h1.exists_hasSum k
  obtain ⟨Φ, hΦ, hΦt⟩ : ∃ Φ : completedTensor k B A →ₗ[k⟦X⟧] completedTensor k A A,
      Φ = completionLinearMap k (TensorProduct.map B.val.toLinearMap LinearMap.id) ∧
        ∀ (b : B) (c : A), Φ (tmul k b c) = tmul k (b : A) c :=
    ⟨_, rfl, completionLinearMap_map_tmul k _ _⟩
  have h2 := hz.map k Φ
  simp only [hΦt] at h2
  exact ⟨z, hz, hΦ ▸ h2.unique k hc.hasSum⟩

/-- **The twist forms are the pairings with the ribbon element and its inverse.**  For a core
subalgebra `B` of a topological ribbon Hopf algebra with ribbon element `r`, the elements `r` and
`r⁻¹` lie in the closure of `B`, and the twist form of `B` for the sign `σ` is `T(y) = ⟨r ^ σ, y⟩`
for the clasp form of `B`: `T₊(y) = ⟨r, y⟩` and `T₋(y) = ⟨r⁻¹, y⟩`. -/
theorem isTwistForm_iff_apply_zpow (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R)
    (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r)
    (hrr : r * r = drinfeldElement k S R * S (drinfeldElement k S R))
    (hg : g * r = drinfeldElement k S R) (hB : IsCoreSubalgebra k Δ S R g B) (c' c'' : ι → B) :
    ∃ hmem : ∀ σ : ℤˣ, ((hr.unit ^ (σ : ℤ) : Aˣ) : A) ∈ closure k (Subalgebra.toSubmodule B),
      ∀ (σ : ℤˣ) (T : B →ₗ[k⟦X⟧] k⟦X⟧), IsTwistForm k hB c' c'' σ T ↔
        IsClaspPresentation k S R B c' c'' ∧
          ∃ L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧,
            IsClaspForm k B c' c'' L ∧
              ∀ y : B, T y = L ⟨((hr.unit ^ (σ : ℤ) : Aˣ) : A), hmem σ⟩ y := by
  have e (σ : ℤˣ) : twistElement k S R g σ = ((hr.unit ^ (σ : ℤ) : Aˣ) : A) := by
    obtain rfl | rfl := Int.units_eq_one_or σ
    · have h1 : ribbonFormula k S R g = r :=
        hR.completionLinearLift_antipode_mul_mul_eq k h hr hc hrr hg
      simp [twistElement, h1]
    · rw [twistElement, if_neg (by decide), Units.val_neg, Units.val_one, zpow_neg, zpow_one]
      exact Units.eq_inv_of_mul_eq_one_left (u := hr.unit)
        (hR.mul_completionLinearLift_mul_mul_eq_one k h hr hc hg)
  refine ⟨fun σ => e σ ▸ hB.twistElement_mem_closure k σ, fun σ T => ?_⟩
  simp only [IsTwistForm, e]
  refine and_congr_right fun _ => ⟨fun ⟨_, L, hL, hT⟩ => ⟨L, hL, LinearMap.ext_iff.1 hT⟩,
    fun ⟨L, hL, hT⟩ => ⟨fun x => ?_, L, hL, LinearMap.ext hT⟩⟩
  obtain ⟨a, ha⟩ := hL.exists_hasSum x
  exact ⟨a, ha, fun b hb => funext fun j => by
    rw [← Checks.HadicClaspForm.apply_basis hL x ha, Checks.HadicClaspForm.apply_basis hL x hb]⟩

/-- **The twist forms do not depend on the presentation of the clasp element**, in a core
subalgebra of a topologically free algebra. -/
theorem IsTwistForm.unique (hA : IsTopologicallyFree k A) {hB : IsCoreSubalgebra k Δ S R g B}
    {σ : ℤˣ} {T T' : B →ₗ[k⟦X⟧] k⟦X⟧} (hT : IsTwistForm k hB c' c'' σ T)
    (hT' : IsTwistForm k hB d' d'' σ T') : T = T' := by
  obtain ⟨hc, -, L, hL, rfl⟩ := hT
  obtain ⟨hd, -, L', hL', rfl⟩ := hT'
  -- both presentations converge to one element of `B ⊗̂ A`
  obtain ⟨z, hz, hzc⟩ := hc.exists_hasSum_tmul
  obtain ⟨w, hw, hwc⟩ := hd.exists_hasSum_tmul
  obtain rfl : z = w := completionLinearMap_map_injective k hB.isTopologicallyFree hA hA hA
    B.val.toLinearMap LinearMap.id Subtype.val_injective Function.injective_id (hzc.trans hwc.symm)
  have key (x) (j : κ) : L x (d' j) = L' x (d' j) := by
    have e (b : B) (a : A) : completedTensorSliceRight (B := A) (L x) (tmul k b a) = L x b • a :=
      completionLinearLift_lift_tmul k _ b a
    have h1 := hz.map k (completedTensorSliceRight (B := A) (L x))
    have h2 := hw.map k (completedTensorSliceRight (B := A) (L x))
    simp only [e] at h1 h2
    rw [h1.unique k (hL.hasSum_apply_smul k x)] at h2
    exact (Checks.HadicClaspForm.apply_basis hL' x h2 j).symm
  refine LinearMap.ext fun y => ?_
  obtain ⟨b, ⟨-, hb⟩, -⟩ := hd.isTopologicalBasis_left.existsUnique_coord y
  have h1 := hb.map k (L ⟨_, hB.twistElement_mem_closure k σ⟩)
  have h2 := hb.map k (L' ⟨_, hB.twistElement_mem_closure k σ⟩)
  simp only [map_smul, key] at h1 h2
  exact h1.unique k h2

end Hadic
