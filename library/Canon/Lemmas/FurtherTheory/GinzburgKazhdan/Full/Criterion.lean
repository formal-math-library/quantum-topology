/-
A criterion for full modules over a weight system.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Product

/-!
# A criterion for full modules

Let `S` be a weight system and `N` a module with a form in `R` whose top component at `i` is `p`,
such that every stable multiple of `p` is the composite of `p` with an endomorphism of `N`.  If the
possible top components at `i` of a module `C` are the combinations of forms `p ∘ φ j`, for maps
`φ j` from `C` to `N`, and if these forms have dual elements, then all of them are top components of
forms with values in `R`, and they have a finite dual basis with stable coefficients.

## Main results

* `WeightSystem.isFull_of_forall_exists`: the criterion.
* `WeightSystem.isFull_of_forall_exists_conj`: the criterion for conjugate characters.
-/

noncomputable section

namespace FurtherTheory.GinzburgKazhdan.WeightSystem

variable {R H O W L C N : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W] [LinearOrder L]
  [LocallyFiniteOrderBot L] {S : WeightSystem R H O W L} [AddCommGroup C] [Module R C] [Module O C]

/-- The stabiliser of a character of a weight system. -/
def stabiliser (S : WeightSystem R H O W L) (i : L) : Subgroup W where
  carrier := {w | conjChar w (S.char i) = S.char i}
  mul_mem' {w w'} hw hw' := by
    change conjChar (w * w') (S.char i) = S.char i
    rw [conjChar_mul, hw', hw]
  one_mem' := conjChar_one _
  inv_mem' {w} hw := by
    change conjChar w⁻¹ (S.char i) = S.char i
    conv_lhs => rw [← hw, ← conjChar_mul, inv_mul_cancel, conjChar_one]

/-- The pairing of a combination of elements with a form that is a combination of forms with dual
elements. -/
theorem sum_mul_eq_of_eq_sum {n : ℕ} {β : Fin n → C →ₗ[R] H} {T : Fin n → C →₀ H}
    (hT : ∀ j l, ((T j).sum fun c h ↦ h * β l c) = if j = l then 1 else 0) {f : Fin n → H}
    {α : C →ₗ[R] H} (hα : α = ∑ l, f l • β l) (j : Fin n) :
    ((T j).sum fun c h ↦ h * α c) = f j := by
  have h (c : C) (a : H) : a * α c = ∑ l, f l * (a * β l c) := by
    rw [hα, LinearMap.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _
  simp only [h, Finsupp.sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hT (l) : ∑ c ∈ (T j).support, T j c * β l c = if j = l then 1 else 0 := hT j l
  simp [hT]

/-- The coefficients of a possible top component, for forms with dual elements, are stable. -/
theorem isStable_of_eq_sum {i : L} {n : ℕ} {β : Fin n → C →ₗ[R] H} (hβ : ∀ j, S.IsTopForm i (β j))
    {T : Fin n → C →₀ H} (hT : ∀ j l, ((T j).sum fun c h ↦ h * β l c) = if j = l then 1 else 0)
    {f : Fin n → H} {α : C →ₗ[R] H} (hα : S.IsTopForm i α) (h : α = ∑ l, f l • β l) (j : Fin n) :
    S.IsStable i (f j) := fun w hw ↦ by
  have h' : α = ∑ l, (w • f l) • β l := LinearMap.ext fun c ↦ by
    rw [← hα.2 c w hw, h]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.smul_sum, smul_mul',
      (hβ _).2 c w hw]
  exact (sum_mul_eq_of_eq_sum hT h' j).symm.trans (sum_mul_eq_of_eq_sum hT h j)

open scoped Classical in
/-- Forms at an index with dual elements have dual elements with stable coefficients, when the
positive integers are invertible. -/
theorem exists_stable_dual {i : L} {n : ℕ} {β : Fin n → C →ₗ[R] H}
    (hβ : ∀ j, S.IsTopForm i (β j)) {T : Fin n → C →₀ H}
    (hT : ∀ j l, ((T j).sum fun c h ↦ h * β l c) = if j = l then 1 else 0)
    (hspan : ∀ α, S.IsTopForm i α → ∃ f : Fin n → H, α = ∑ j, f j • β j)
    (hW : ∀ m : ℕ, m ≠ 0 → IsUnit (m : H)) :
    ∃ t : Fin n → C →₀ H, (∀ j c, S.IsStable i (t j c)) ∧
      ∀ α, S.IsTopForm i α → α = ∑ j, ((t j).sum fun c h ↦ h * α c) • β j := by
  obtain ⟨r, hr⟩ := (hW _ (Fintype.card_ne_zero (α := S.stabiliser i))).exists_left_inv
  have hrw (w : W) : w • r = r := by
    have h := congrArg (w • ·) hr
    have hc : w • (Fintype.card (S.stabiliser i) : H) = Fintype.card (S.stabiliser i) :=
      map_natCast (MulSemiringAction.toRingHom W H w) _
    simp only [smul_mul', smul_one, hc] at h
    linear_combination r * h - w • r * hr
  let t (j : Fin n) : C →₀ H :=
    r • ∑ w : S.stabiliser i, (T j).mapRange (w.1 • ·) (smul_zero w.1)
  have ht (j c) : t j c = r * ∑ w : S.stabiliser i, w.1 • T j c := by
    simp [t]
  refine ⟨t, fun j c v hv ↦ ?_, fun α hα ↦ ?_⟩
  · rw [ht, smul_mul', hrw, Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨v, hv⟩ : S.stabiliser i)) _
      (fun w ↦ w.1 • T j c) fun w ↦ smul_smul v w.1 _
  · obtain ⟨f, hf⟩ := hspan α hα
    refine hf.trans (Finset.sum_congr rfl fun j _ ↦ congrArg (· • β j) ?_)
    have h (x : C →₀ H) : (x.sum fun c h ↦ h * α c) = Finsupp.linearCombination H α x := rfl
    have hw (w : S.stabiliser i) : Finsupp.linearCombination H α
        ((T j).mapRange (w.1 • ·) (smul_zero w.1)) = f j := by
      rw [← isStable_of_eq_sum hβ hT hα hf j w.1 w.2, ← sum_mul_eq_of_eq_sum hT hf j, ← h,
        Finsupp.sum_mapRange_index (h := fun c a ↦ a * α c) fun c ↦ zero_mul (α c), Finsupp.sum,
        Finsupp.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [smul_mul', hα.2 c w.1 w.2]
    rw [h, map_smul, map_sum, Finset.sum_congr rfl fun w _ ↦ hw w, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hr, one_mul]

variable [AddCommGroup N] [Module R N] [Module O N] [IsScalarTower R O N] [IsScalarTower R O C]
  [IsDomain H]

/-- Stable combinations of composites with one top component are top components. -/
theorem exists_hasTop_of_eq_sum {i : L} {p : N →ₗ[R] H} {z₀ : N →ₗ[R] R}
    (hz₀ : S.HasTop i (extendForm H z₀) p)
    (hend : ∀ f, S.IsStable i f → ∃ ψ : N →ₗ[O] N, ∀ c, p (ψ c) = f * p c) {n : ℕ}
    {φ : Fin n → C →ₗ[O] N} {f : Fin n → H} (hf : ∀ j, S.IsStable i (f j)) {α : C →ₗ[R] H}
    (hα : α = ∑ j, f j • pullForm (φ j) p) :
    ∃ z : C →ₗ[R] R, S.HasTop i (extendForm H z) α := by
  choose ψ hψ using fun j ↦ hend (f j) (hf j)
  refine ⟨∑ j, pullForm (φ j) (pullForm (ψ j) z₀), ?_⟩
  have h (j) : f j • pullForm (φ j) p = pullForm (φ j) (pullForm (ψ j) p) :=
    LinearMap.ext fun c ↦ (hψ j (φ j c)).symm
  rw [hα, map_sum, Finset.sum_congr rfl fun j _ ↦ h j]
  exact hasTop_sum _ fun j _ ↦ (hz₀.pull (ψ j)).pull (φ j)

/-- **A criterion for full modules.**  For every index `i` there is a module with a form in `R`
whose top component at `i` is `p`, such that every stable multiple of `p` is the composite of `p`
with an endomorphism; and the possible top components of `C` at `i` are combinations of the
composites of `p` with some maps, which have dual elements. -/
theorem isFull_of_forall_exists (hW : ∀ m : ℕ, m ≠ 0 → IsUnit (m : H))
    (h : ∀ i, ∃ (N : Type*) (_ : AddCommGroup N) (_ : Module R N) (_ : Module O N)
      (_ : IsScalarTower R O N) (p : N →ₗ[R] H) (z₀ : N →ₗ[R] R) (n : ℕ) (φ : Fin n → C →ₗ[O] N)
      (T : Fin n → C →₀ H), S.HasTop i (extendForm H z₀) p ∧
      (∀ f, S.IsStable i f → ∃ ψ : N →ₗ[O] N, ∀ c, p (ψ c) = f * p c) ∧
      (∀ j l, ((T j).sum fun c h ↦ h * p (φ l c)) = if j = l then 1 else 0) ∧
      ∀ α, S.IsTopForm i α → ∃ f : Fin n → H, ∀ c, α c = ∑ j, f j * p (φ j c)) :
    S.IsFull C where
  exists_basis i := by
    obtain ⟨N, _, _, _, _, p, z₀, n, φ, T, hz₀, -, hT, hα⟩ := h i
    obtain ⟨t, ht⟩ := exists_stable_dual (β := fun j ↦ pullForm (φ j) p)
      (fun j ↦ hz₀.isTopForm.pull (φ j)) hT (fun α h ↦ (hα α h).imp fun f hf ↦
        LinearMap.ext fun c ↦ by simp [hf, LinearMap.sum_apply]) hW
    exact ⟨n, _, t, fun j ↦ hz₀.isTopForm.pull (φ j), ht⟩
  exists_hasTop i α hαi := by
    obtain ⟨N, _, _, _, _, p, z₀, n, φ, T, hz₀, hend, hT, hα⟩ := h i
    obtain ⟨f, hf⟩ := hα α hαi
    have hf : α = ∑ j, f j • pullForm (φ j) p :=
      LinearMap.ext fun c ↦ by simp [hf, LinearMap.sum_apply]
    exact exists_hasTop_of_eq_sum hz₀ hend (isStable_of_eq_sum (fun j ↦ hz₀.isTopForm.pull (φ j))
      hT hαi hf) hf

/-- **A criterion for full modules**, with a conjugate `χ` of the character of every index: there is
a form `p` on a module `N` whose conjugate is the top component of a form in `R`; the multiples of
`p` by the elements that the stabiliser of `χ` fixes are composites of `p` with endomorphisms; and
the eigenforms of `C` for `χ` are combinations of the composites of `p` with some maps, which have
dual elements. -/
theorem isFull_of_forall_exists_conj (hW : ∀ m : ℕ, m ≠ 0 → IsUnit (m : H))
    (h : ∀ i, ∃ (N : Type*) (_ : AddCommGroup N) (_ : Module R N) (_ : Module O N)
      (_ : IsScalarTower R O N) (w : W) (χ : O →ₐ[R] H) (p : N →ₗ[R] H) (z₀ : N →ₗ[R] R) (n : ℕ)
      (φ : Fin n → C →ₗ[O] N) (T : Fin n → C →₀ H), conjChar w χ = S.char i ∧
      S.HasTop i (extendForm H z₀) (conjForm w p) ∧
      (∀ f : H, (∀ v : W, conjChar v χ = χ → v • f = f) →
        ∃ ψ : N →ₗ[O] N, ∀ c, p (ψ c) = f * p c) ∧
      (∀ j l, ((T j).sum fun c h ↦ h * pullForm (φ l) p c) = if j = l then 1 else 0) ∧
      ∀ α ∈ eigenforms C χ, ∀ c, α c = ∑ j, ((T j).sum fun c h ↦ h * α c) * pullForm (φ j) p c) :
    S.IsFull C := by
  refine isFull_of_forall_exists hW fun i ↦ ?_
  obtain ⟨N, _, _, _, _, w, χ, p, z₀, n, φ, T, hw, hz₀, hend, hT, hα⟩ := h i
  have hχ : conjChar w⁻¹ (S.char i) = χ := by
    rw [← hw, ← conjChar_mul, inv_mul_cancel, conjChar_one]
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, conjForm w p, z₀, n, φ,
    fun j ↦ (T j).mapRange (w • ·) (smul_zero w), hz₀, fun f hf ↦ ?_, fun j l ↦ ?_, fun α hαi ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := hend (w⁻¹ • f) fun v hv ↦ by
      have h1 := hf (w * v * w⁻¹) (by rw [conjChar_mul, conjChar_mul, hχ, hv, hw])
      rwa [mul_smul, mul_smul, ← eq_inv_smul_iff] at h1
    exact ⟨ψ, fun c ↦ by rw [conjForm_apply, hψ, smul_mul', smul_inv_smul, conjForm_apply]⟩
  · rw [Finsupp.sum_mapRange_index (h := fun c a ↦ a * conjForm w p (φ l c)) fun c ↦ zero_mul _]
    have h1 := congrArg (w • ·) (hT j l)
    simp only [Finsupp.sum, Finset.smul_sum, smul_mul', smul_ite, smul_one, smul_zero] at h1
    exact h1
  · refine ⟨fun j ↦ w • (T j).sum fun c h ↦ h * conjForm w⁻¹ α c, fun c ↦ ?_⟩
    have h1 := congrArg (w • ·) (hα (conjForm w⁻¹ α) (hχ ▸ conjForm_mem_eigenforms hαi.1) c)
    simpa only [conjForm_apply, smul_inv_smul, Finset.smul_sum, smul_mul', pullForm_apply] using h1

end FurtherTheory.GinzburgKazhdan.WeightSystem
