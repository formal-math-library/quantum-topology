/-
The stable ideals of the moduli algebra over a point.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LoopQuotient
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.StableIdeals

/-!
# Stable ideals over a point

For a factorisable braiding, let `π` and `π'` be algebra maps of the moduli algebra which have the
same numbers as values on the entries on the objects fixed by the small quantum group `u_q`.  If
the kernel of `π` is stable under `u_q` and not everything, then it is contained in that of `π'`.
So over a point there is only one proper ideal that is stable under `u_q`.

* `FurtherTheorems.PuncturedSurface.apply_eq_zero_of_stable`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization ShortProofs
open ShortProofs.CharacterVariety.Vacuum ShortProofs.CharacterVariety.Model

noncomputable section

namespace FurtherTheorems.PuncturedSurface

/-- A linear map on a subspace that vanishes where `f` does factors through `f`. -/
theorem exists_apply_apply_eq {K E B B' : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup B] [Module K B] [AddCommGroup B'] [Module K B'] {f : E →ₗ[K] B} {f' : E →ₗ[K] B'}
    {p : Submodule K E} (h : ∀ x ∈ p, f x = 0 → f' x = 0) :
    ∃ θ : B →ₗ[K] B', ∀ x ∈ p, θ (f x) = f' x := by
  obtain ⟨r, hr⟩ := (f ∘ₗ p.subtype).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨θ, hθ⟩ := (f' ∘ₗ p.subtype ∘ₗ r).exists_extend
  refine ⟨θ, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun hθ ((f ∘ₗ p.subtype).rangeRestrict ⟨x, hx⟩)
  refine h1.trans ?_
  have h2 := congrArg Subtype.val
    (LinearMap.congr_fun hr ((f ∘ₗ p.subtype).rangeRestrict ⟨x, hx⟩))
  have h3 := h _ (r ((f ∘ₗ p.subtype).rangeRestrict ⟨x, hx⟩) - ⟨x, hx⟩).2 (by
    rw [Submodule.coe_sub, map_sub]
    exact sub_eq_zero.2 h2)
  rw [Submodule.coe_sub, map_sub] at h3
  exact sub_eq_zero.1 h3

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The products of elements of `E` with entries of a loop are values at `1` of translations. -/
theorem exists_mem_translates {E : Submodule ℂ (moduliAlgebra D g)} {l : SurfaceLoop g}
    {a : moduliAlgebra D g} (ha : a ∈ E * loopEntries D g l) :
    ∃ T ∈ translates D g E l, T 1 = a := by
  have h1 : E * loopEntries D g l ≤
      (translates D g E l).map (LinearMap.applyₗ (R := ℂ) (1 : G.smallSubalgebra q)) := by
    refine Submodule.mul_le.2 fun b hb x hx => ?_
    suffices h : loopEntries D g l ≤ ((translates D g E l).map (LinearMap.applyₗ (R := ℂ)
        (1 : G.smallSubalgebra q))).comap (LinearMap.mulLeft ℂ b) from h hx
    refine iSup_le fun W => ?_
    rintro _ ⟨ξ, rfl⟩
    refine ⟨translate b l W ξ, Submodule.subset_span ⟨b, hb, W, ξ, rfl⟩, ?_⟩
    rw [LinearMap.applyₗ_apply_apply, translate_apply, OneMemClass.coe_one, map_one]
    rfl
  exact h1 ha

/-- The entries of a matrix times a matrix with one entry. -/
theorem entriesOf_mul_tmul {E C : Type*} [Ring E] [Algebra ℂ E] [Ring C] [Algebra ℂ C]
    (X : E ⊗[ℂ] C) (e : E) (c : C) (ξ : Module.Dual ℂ E) :
    entriesOf (X * e ⊗ₜ[ℂ] c) ξ = entriesOf X (ξ ∘ₗ LinearMap.mulRight ℂ e) * c := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e' c' => simp [entriesOf_tmul]
  | add s t hs ht => simp only [add_mul, map_add, LinearMap.add_apply, hs, ht]

/-- The step from the products of entries of some loops to those with a further loop. -/
theorem apply_one_eq_zero_of_translates (hq : G.IsFrobeniusOrder q)
    (hD : D.qRoot ^ orderOf q = 1) {E : Submodule ℂ (moduliAlgebra D g)} {l : SurfaceLoop g}
    {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B'] {π : moduliAlgebra D g →ₐ[ℂ] B}
    {π' : moduliAlgebra D g →ₐ[ℂ] B'}
    (h : ∀ t ∈ transparentSubalgebra D g,
      ∃ c : ℂ, π t = algebraMap ℂ B c ∧ π' t = algebraMap ℂ B' c)
    (hE : ∀ b ∈ E, π b = 0 → π' b = 0) {T : G.smallSubalgebra q →ₗ[ℂ] moduliAlgebra D g}
    (hT : T ∈ translates D g E l) (h0 : ∀ u, π (T u) = 0) : π' (T 1) = 0 := by
  let π₁ : moduliAlgebra D g →ₐ[ℂ] B ⊗[ℂ] B' := Algebra.TensorProduct.includeLeft.comp π
  let π₂ : moduliAlgebra D g →ₐ[ℂ] B ⊗[ℂ] B' := Algebra.TensorProduct.includeRight.comp π'
  obtain ⟨t, ht⟩ := exists_map_loopMatrix_eq (π₁ := π₁) (π₂ := π₂) l hq hD fun t ht => by
    obtain ⟨c, h1, h2⟩ := h t ht
    change π t ⊗ₜ[ℂ] (1 : B') = (1 : B) ⊗ₜ[ℂ] π' t
    rw [h1, h2, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  obtain ⟨θ, hθ⟩ := exists_apply_apply_eq (f := π.toLinearMap) (f' := π'.toLinearMap) hE
  let Φ : (G.smallSubalgebra q →ₗ[ℂ] moduliAlgebra D g) → B ⊗[ℂ] B' := fun T =>
    LinearMap.mul' ℂ (B ⊗[ℂ] B') ((π₁.toLinearMap ∘ₗ T).rTensor (B ⊗[ℂ] B') t)
  let m : B ⊗[ℂ] B' →ₗ[ℂ] B' := LinearMap.mul' ℂ B' ∘ₗ θ.rTensor B'
  have key : ∀ T ∈ translates D g E l, m (Φ T) = π' (T 1) := by
    intro T hT
    induction hT using Submodule.span_induction with
    | zero => simp [Φ]
    | add S T _ _ hS hT =>
      have h1 : Φ (S + T) = Φ S + Φ T := by
        simp only [Φ, LinearMap.comp_add, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
      rw [h1, map_add, hS, hT, LinearMap.add_apply, map_add]
    | smul c T _ hT =>
      have h1 : Φ (c • T) = c • Φ T := by
        simp only [Φ, LinearMap.comp_smul, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul]
      rw [h1, map_smul, hT, LinearMap.smul_apply, map_smul]
    | mem T h' =>
      obtain ⟨b, hb, W, ξ, rfl⟩ := h'
      have h1 : ∀ s : G.smallSubalgebra q ⊗[ℂ] (B ⊗[ℂ] B'),
          LinearMap.mul' ℂ (B ⊗[ℂ] B')
            ((π₁.toLinearMap ∘ₗ translate b l W ξ).rTensor (B ⊗[ℂ] B') s) =
          π₁ b * entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ _) π₁ (loopMatrix D g l W) *
            Algebra.TensorProduct.map (W.obj.ρ.comp (G.smallSubalgebra q).val)
              (AlgHom.id ℂ (B ⊗[ℂ] B')) s) ξ := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s s' hs hs' => simp only [map_add, hs, hs', mul_add, LinearMap.add_apply]
        | tmul u c =>
          rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply, Algebra.TensorProduct.map_tmul,
            entriesOf_mul_tmul, entriesOf_map, LinearMap.comp_apply, translate_apply]
          change π₁ (_ * _) * c = _
          rw [map_mul, mul_assoc]
          rfl
      have h2 : Φ (translate b l W ξ) = π b ⊗ₜ[ℂ] π' (entriesOf (loopMatrix D g l W) ξ) := by
        refine (h1 t).trans ?_
        rw [← ht W, entriesOf_map]
        change π b ⊗ₜ[ℂ] (1 : B') * (1 : B) ⊗ₜ[ℂ] π' _ = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h2, translate_apply, OneMemClass.coe_one, map_one, map_mul]
      exact congrArg (· * _) (hθ b hb)
  rw [← key T hT]
  have h2 : π₁.toLinearMap ∘ₗ T = 0 := LinearMap.ext fun u => by
    change π (T u) ⊗ₜ[ℂ] (1 : B') = 0
    rw [h0, TensorProduct.zero_tmul]
  simp only [Φ, h2, LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero]

/-- The entries of one more loop. -/
theorem earlierEntries_succ (k : ℕ) (hk : k < 2 * g) :
    earlierEntries D g (k + 1) hk =
      earlierEntries D g k hk.le * loopEntries D g (orderedLoop ⟨k, hk⟩) := by
  rw [earlierEntries, List.ofFn_succ_last, List.prod_append, List.prod_singleton]
  rfl

/-- **Over a point there is one proper ideal stable under the small quantum group**: if `π` and `π'`
have the same numbers as values on the transparent entries, and the kernel of `π` is stable and
proper, then it is contained in that of `π'`. -/
theorem apply_eq_zero_of_stable (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    (hf : ∀ x : Λ, (∀ y, D.bicharacter x y ^ 2 = 1) → ∃ z, x = orderOf q • z)
    {B B' : Type*} [Ring B] [Nontrivial B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
    {π : moduliAlgebra D g →ₐ[ℂ] B} {π' : moduliAlgebra D g →ₐ[ℂ] B'}
    (hπ : ∀ u ∈ G.smallSubalgebra q, ∀ a, π a = 0 → π ((moduliAlgebra.action D g).act u a) = 0)
    (h : ∀ t ∈ transparentSubalgebra D g,
      ∃ c : ℂ, π t = algebraMap ℂ B c ∧ π' t = algebraMap ℂ B' c)
    {a : moduliAlgebra D g} (ha : π a = 0) : π' a = 0 := by
  have key : ∀ (k : ℕ) (hk : k ≤ 2 * g), ∀ a ∈ earlierEntries D g k hk, π a = 0 → π' a = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk a ha h0
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha
      rw [AlgHom.commutes] at h0
      rw [AlgHom.commutes, (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℂ B)).1 h0,
        map_zero]
    | succ k ih =>
      intro hk a ha h0
      rw [earlierEntries_succ] at ha
      obtain ⟨T, hT, rfl⟩ := exists_mem_translates ha
      exact apply_one_eq_zero_of_translates hq hD h (ih _) hT
        (apply_eq_zero_of_mem_translates (hq := hq) (hD := hD) hf
          (fun V => exists_isTranslating V hq hD k hk) hπ hT h0)
  refine key (2 * g) le_rfl a ?_ ha
  have h1 : earlierEntries D g (2 * g) le_rfl = ⊤ := prod_loopEntries_eq_top
  rw [h1]
  exact Submodule.mem_top

end FurtherTheorems.PuncturedSurface

end
