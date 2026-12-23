/-
The wall condition for characters that take derivatives of invariants.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Top
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.Coprime

/-!
# The condition at the walls

Characters of a commutative algebra with values in the polynomial algebra of a reflection group are
given such that some element of the algebra takes the derivatives of a given invariant as its
values.  With the products of the reversed vectors as denominators they satisfy the condition at the
walls of a weight system.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.orbitForms`: the translates of linear forms.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_wall_of_gradients`: the condition at the walls.
-/

noncomputable section

namespace FurtherTheory.GinzburgKazhdan

open scoped Classical in
/-- The translates of the linear forms with index in a finite set. -/
def orbitForms {K Q W L : Type*} [Field K] [AddCommGroup Q] [Module K Q] [Group W] [Fintype W]
    (ρ : Representation K W Q) (wt : L → Module.Dual K Q) (s : Finset L) :
    Finset (Module.Dual K Q) :=
  (s ×ˢ (Finset.univ : Finset W)).image fun p ↦ wt p.1 ∘ₗ ρ p.2

variable {K Q R H O W L ι : Type*} [Field K] [CharZero K] [AddCommGroup Q] [Module K Q]
  [CommRing R] [CommRing H] [Algebra R H] [Algebra K H] [CommRing O] [Algebra R O] [Group W]
  [Fintype W] [MulSemiringAction W H] [SMulCommClass W R H] [SMulCommClass W K H]
  [Algebra.IsInvariant R H W] [IsDomain H] [UniqueFactorizationMonoid H]
  {ρ : Representation K W Q} {j : Q →ₗ[K] H} {D : Module.Dual K Q →ₗ[K] Derivation K H H}
  {s : ι → W} {root : ι → Module.Dual K Q} {c : ι → Q}

omit [CharZero K] in
/-- Membership in the translates of linear forms. -/
theorem mem_orbitForms {wt : L → Module.Dual K Q} {s : Finset L} {μ : Module.Dual K Q} :
    μ ∈ orbitForms ρ wt s ↔ ∃ i ∈ s, ∃ w, wt i ∘ₗ ρ w = μ := by
  simp [orbitForms]

omit [UniqueFactorizationMonoid H] [Algebra.IsInvariant R H W] [SMulCommClass W R H] [Algebra R H]
  [CommRing R] in
/-- The derivatives of the invariants separate the linear forms. -/
theorem eq_of_forall_derivation_eq (h : IsPolynomialModel ρ j D)
    (hs : IsReflectionFamily ρ s root c) {μ μ' : Module.Dual K Q}
    (hf : ∀ f : H, (∀ w : W, w • f = f) → D μ f = D μ' f) : μ = μ' := by
  by_contra hne
  obtain ⟨f, hinv, h0⟩ := exists_forall_not_mul_wallFactor_dvd h hs (S := ∅) (by simp)
    (V := {μ - μ'}) (by simpa [eq_comm, sub_eq_zero] using hne)
  refine (h0 _ (Finset.mem_singleton_self _)).1 ?_
  rw [map_sub, Derivation.sub_apply, hf f hinv, sub_self]

open scoped Classical in
/-- **The wall condition.**  Let some characters take the derivatives of the invariants along linear
forms that are pairwise not conjugate.  Then the denominators that are the products of the vectors
belonging to the reflections among the differences satisfy the condition at the walls. -/
theorem exists_wall_of_gradients [LinearOrder L] [LocallyFiniteOrderBot L]
    (h : IsPolynomialModel ρ j D) (hs : IsReflectionFamily ρ s root c)
    {char : L → O →ₐ[R] H} {wt : L → Module.Dual K Q}
    (hwt : ∀ i i' w, wt i ∘ₗ ρ w = wt i' → i = i')
    (hstab : ∀ i w, wt i ∘ₗ ρ w = wt i → conjChar w (char i) = char i)
    (hgrad : ∀ f : H, (∀ w : W, w • f = f) → ∃ ξ : O, ∀ i, char i ξ = D (wt i) f) (i : L) {e : H}
    (he : Associated e (∏ μ ∈ (orbitForms ρ wt (Finset.Iic i)).erase (wt i),
      wallFactor root c j (wt i - μ)))
    (hew : ∀ w, wt i ∘ₗ ρ w = wt i → w • e = e) :
    ∃ (ξ : Fin 2 → O) (f : Fin 2 → H) (a : Fin 2 → R),
      (∀ k (w : W), conjChar w (char i) = char i → w • f k = f k) ∧
      (∀ k, Set.InjOn (fun χ : O →ₐ[R] H ↦ χ (ξ k)) (orbitChars W char (Finset.Iic i))) ∧
      (∀ k, algebraMap R H (a k) * e =
        f k * ∏ χ ∈ (orbitChars W char (Finset.Iic i)).erase (char i), (char i (ξ k) - χ (ξ k))) ∧
      algebraMap R H (a 0) ≠ 0 ∧
      ∀ b : H, algebraMap R H (a 0) ∣ algebraMap R H (a 1) * b → algebraMap R H (a 0) ∣ b := by
  -- the values of a conjugate character at a gradient
  have hval {f : H} (hf : ∀ w : W, w • f = f) {ξ : O} (hξ : ∀ i, char i ξ = D (wt i) f) (i' : L)
      (w : W) : conjChar w (char i') ξ = D (wt i' ∘ₗ ρ w⁻¹) f := by
    rw [conjChar_apply, hξ, h.smul_derivation, hf]
  -- conjugate characters are equal if their forms are
  have hiff (i₁ i₂ : L) (w₁ w₂ : W) : conjChar w₁ (char i₁) = conjChar w₂ (char i₂) ↔
      wt i₁ ∘ₗ ρ w₁⁻¹ = wt i₂ ∘ₗ ρ w₂⁻¹ := by
    refine ⟨fun heq ↦ eq_of_forall_derivation_eq h hs fun f hf ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨ξ, hξ⟩ := hgrad f hf
      rw [← hval hf hξ, ← hval hf hξ, heq]
    · have h1 : wt i₁ ∘ₗ ρ (w₁⁻¹ * w₂) = wt i₂ := by
        rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, heq]
        exact LinearMap.ext fun q ↦ by simp
      obtain rfl := hwt _ _ _ h1
      have h2 := hstab _ _ h1
      rw [conjChar_mul] at h2
      have h3 := congrArg (conjChar w₁) h2
      rw [← conjChar_mul, mul_inv_cancel, conjChar_one] at h3
      exact h3.symm
  obtain ⟨f, g, a, hf, hinj, hg, ha, hprod, ha0, hdvd⟩ := exists_coprime_invariants h hs
    (F := orbitForms ρ wt (Finset.Iic i)) (μ₀ := wt i)
    (mem_orbitForms.2 ⟨i, Finset.mem_Iic.2 le_rfl, 1, by rw [map_one]; rfl⟩)
    (fun w _ μ hμ ↦ by
      obtain ⟨i', hi', w', rfl⟩ := mem_orbitForms.1 hμ
      exact mem_orbitForms.2 ⟨i', hi', w' * w, by rw [map_mul]; rfl⟩) he hew
  choose a' ha' using fun k ↦ Algebra.IsInvariant.isInvariant (A := R) (G := W) (a k) (ha k)
  choose ξ hξ using fun k ↦ hgrad (f k) (hf k)
  refine ⟨ξ, g, a', fun k w hw ↦ hg k w ?_, fun k χ hχ χ' hχ' heq ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · have h1 := (hiff i i w 1).1 (by rw [hw, conjChar_one])
    rw [inv_one, map_one, Module.End.one_eq_id, LinearMap.comp_id] at h1
    conv_lhs => rw [← h1]
    exact LinearMap.ext fun q ↦ by simp
  · obtain ⟨i₁, hi₁, w₁, rfl⟩ := mem_orbitChars.1 hχ
    obtain ⟨i₂, hi₂, w₂, rfl⟩ := mem_orbitChars.1 hχ'
    refine (hiff _ _ _ _).2 (hinj k (mem_orbitForms.2 ⟨i₁, hi₁, w₁⁻¹, rfl⟩)
      (mem_orbitForms.2 ⟨i₂, hi₂, w₂⁻¹, rfl⟩) ?_)
    dsimp only at heq ⊢
    rwa [hval (hf k) (hξ k), hval (hf k) (hξ k)] at heq
  · rw [ha', hprod]
    congr 1
    let T : (O →ₐ[R] H) → Module.Dual K Q := Function.extend
      (fun p : L × W ↦ conjChar p.2 (char p.1)) (fun p ↦ wt p.1 ∘ₗ ρ p.2⁻¹) 0
    have hT (i' : L) (w : W) : T (conjChar w (char i')) = wt i' ∘ₗ ρ w⁻¹ :=
      Function.FactorsThrough.extend_apply (f := fun p : L × W ↦ conjChar p.2 (char p.1))
        (fun p p' hp ↦ (hiff _ _ _ _).1 hp) 0 (i', w)
    have hTi : T (char i) = wt i := by
      have := hT i 1
      rwa [conjChar_one, inv_one, map_one, Module.End.one_eq_id, LinearMap.comp_id] at this
    refine (Finset.prod_nbij T (fun χ hχ ↦ ?_) (fun χ hχ χ' hχ' heq ↦ ?_) (fun μ hμ ↦ ?_)
      fun χ hχ ↦ ?_).symm
    · obtain ⟨hne, hχ⟩ := Finset.mem_erase.1 hχ
      obtain ⟨i', hi', w, rfl⟩ := mem_orbitChars.1 hχ
      rw [hT]
      refine Finset.mem_erase.2 ⟨fun heq ↦ hne ?_, mem_orbitForms.2 ⟨i', hi', w⁻¹, rfl⟩⟩
      rw [← conjChar_one (W := W) (char i), hiff, heq, ← hT, conjChar_one, hTi]
    · obtain ⟨i₁, -, w₁, rfl⟩ := mem_orbitChars.1 (Finset.mem_of_mem_erase hχ)
      obtain ⟨i₂, -, w₂, rfl⟩ := mem_orbitChars.1 (Finset.mem_of_mem_erase hχ')
      rwa [hT, hT, ← hiff] at heq
    · obtain ⟨hne, hμ⟩ := Finset.mem_erase.1 hμ
      obtain ⟨i', hi', w, rfl⟩ := mem_orbitForms.1 hμ
      refine ⟨conjChar w⁻¹ (char i'), Finset.mem_coe.2 (Finset.mem_erase.2
        ⟨fun heq ↦ hne ?_, mem_orbitChars.2 ⟨i', hi', w⁻¹, rfl⟩⟩), by rw [hT, inv_inv]⟩
      rw [← hTi, ← heq, hT, inv_inv]
    · obtain ⟨i', -, w, rfl⟩ := mem_orbitChars.1 (Finset.mem_of_mem_erase hχ)
      rw [hT, map_sub, Derivation.sub_apply, hξ, hval (hf k) (hξ k)]
  · rwa [ha']
  · rwa [ha', ha']

end FurtherTheory.GinzburgKazhdan
