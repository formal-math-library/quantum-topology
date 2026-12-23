/-
Products and shifted cotangent spaces as odd symplectic spaces.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.HalfDensity

/-!
# Examples of odd symplectic spaces

The product of two odd symplectic spaces is odd symplectic for the sum of their forms, and the
shifted cotangent space `A ⊕ A^*` of a finite-dimensional graded space `A` is odd symplectic for the
evaluation pairing.

## Main results

* `FurtherNotions.OddSymplectic.isOddSymplectic_prodForm`
* `FurtherNotions.OddSymplectic.isOddSymplectic_cotangentForm`
-/

open Module BVBFV

universe u

noncomputable section

namespace FurtherNotions.OddSymplectic

section Product

variable {V V' : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]

/-- The sum of two forms, on the product. -/
def prodForm (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ) (g h : ℤ) :
    V g × V' g →ₗ[ℝ] V h × V' h →ₗ[ℝ] ℝ :=
  (b g h).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
    (b' g h).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

/-- The sum of two forms at two vectors of the product. -/
@[simp] theorem prodForm_apply (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ)
    (b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ) {g h : ℤ} (v : V g × V' g) (w : V h × V' h) :
    prodForm b b' g h v w = b g h v.1 w.1 + b' g h v.2 w.2 := rfl

/-- **The product of two odd symplectic spaces is odd symplectic.** -/
theorem isOddSymplectic_prodForm {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b') :
    IsOddSymplectic (prodForm b b') := by
  refine ⟨fun g => ?_, (hb.2.1.union hb'.2.1).subset fun g hg => ?_, fun g h hgh => ?_,
    fun g h v w => ?_, fun g v hv => Prod.ext ?_ ?_⟩
  · have := hb.1 g
    have := hb'.1 g
    infer_instance
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_nontrivial_iff_subsingleton] at h
    have := h.1
    have := h.2
    exact not_nontrivial (V g × V' g) hg
  · ext <;> simp [hb.2.2.1 g h hgh, hb'.2.2.1 g h hgh]
  · simp [hb.2.2.2.1 g h, hb'.2.2.2.1 g h]
  · exact hb.2.2.2.2 g _ fun h w => by simpa using hv h (w, 0)
  · exact hb'.2.2.2.2 g _ fun h w => by simpa using hv h (0, w)

end Product

section Cotangent

variable {A : ℤ → Type u} [∀ g, AddCommGroup (A g)] [∀ g, Module ℝ (A g)]

/-- The evaluation of linear forms on `A k` at vectors of `A g`, zero unless `k = g`. -/
def evaluation (g k : ℤ) : A g →ₗ[ℝ] Dual ℝ (A k) →ₗ[ℝ] ℝ :=
  if h : g = k then h ▸ Dual.eval ℝ (A g) else 0

/-- A linear form is evaluated at vectors of its own degree. -/
theorem evaluation_self (g : ℤ) (v : A g) (φ : Dual ℝ (A g)) : evaluation g g v φ = φ v := by
  simp [evaluation]

/-- The evaluation is zero at vectors of another degree. -/
theorem evaluation_of_ne {g k : ℤ} (h : g ≠ k) : evaluation (A := A) g k = 0 := dif_neg h

/-- The evaluation pairing of the shifted cotangent space. -/
def cotangentForm (g h : ℤ) : Cotangent A g →ₗ[ℝ] Cotangent A h →ₗ[ℝ] ℝ :=
  (evaluation g (-1 - h)).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.snd ℝ _ _) +
    (evaluation h (-1 - g)).flip.compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.fst ℝ _ _)

/-- The evaluation pairing of two vectors of the shifted cotangent space. -/
theorem cotangentForm_apply {g h : ℤ} (v : Cotangent A g) (w : Cotangent A h) :
    cotangentForm g h v w = evaluation g (-1 - h) v.1 w.2 + evaluation h (-1 - g) w.1 v.2 := rfl

/-- **The shifted cotangent space is odd symplectic.** -/
theorem isOddSymplectic_cotangentForm [∀ g, FiniteDimensional ℝ (A g)]
    (hfin : {g | Nontrivial (A g)}.Finite) : IsOddSymplectic (cotangentForm (A := A)) := by
  refine ⟨fun g => inferInstance, (hfin.union (hfin.preimage
    (Equiv.subLeft (-1 : ℤ)).injective.injOn)).subset fun g hg => ?_, fun g h hgh => ?_,
    fun g h v w => ?_, fun g v hv => Prod.ext ?_ ?_⟩
  · by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or,
      not_nontrivial_iff_subsingleton, Equiv.subLeft_apply] at h
    have := h.1
    have := h.2
    exact not_nontrivial (Cotangent A g) hg
  · ext <;> simp [cotangentForm_apply, evaluation_of_ne (A := A) (show g ≠ -1 - h by omega),
      evaluation_of_ne (A := A) (show h ≠ -1 - g by omega)]
  · rw [cotangentForm_apply, cotangentForm_apply, add_comm]
  · have key : ∀ k, k = g → ∀ φ : Dual ℝ (A k), evaluation g k v.1 φ = 0 := fun k hk φ => by
      obtain ⟨h, rfl⟩ : ∃ h, k = -1 - h := ⟨-1 - k, by omega⟩
      simpa [cotangentForm_apply] using hv h (0, φ)
    exact (Module.forall_dual_apply_eq_zero_iff ℝ v.1).1 fun φ => by
      rw [← evaluation_self, key g rfl]
  · refine LinearMap.ext fun w => ?_
    have := hv (-1 - g) (w, 0)
    rwa [cotangentForm_apply, map_zero, zero_add, evaluation_self] at this

end Cotangent

end FurtherNotions.OddSymplectic
