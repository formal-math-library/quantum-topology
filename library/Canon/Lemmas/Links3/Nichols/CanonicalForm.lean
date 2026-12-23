import Canon.Lemmas.Links3.Nichols.Pairing
import Canon.Published3.Nichols.Pairing

/-!
# The canonical form of a diagonal braiding exists and is unique

The canonical form of the tensor algebra is the form of the free algebra which is constructed by
means of the skew derivations.

## Main result

* `Published3.Nichols.isCanonicalForm_iff`: the canonical form is the form of the free algebra.
-/

namespace Published3.Nichols

open LinearMap TensorProduct

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [DecidableEq I] {q : I → I → kˣ}
  {B : I → kˣ} {c : V ⊗[k] V →ₗ[k] V ⊗[k] V}
  {x : Module.Basis I k V} {F : LinearMap.BilinForm k (TensorAlgebra k V)}

/-- The value at `1` is the constant term. -/
theorem IsCanonicalForm.apply_one (hF : IsCanonicalForm c x B F) (a : TensorAlgebra k V) :
    F a 1 = TensorAlgebra.algebraMapInv a := by
  obtain ⟨-, h, -, hr, hl⟩ := hF
  induction a using TensorAlgebra.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, h]
  | ι v => simpa [braidedComul_ι, h, TensorAlgebra.algebraMapInv] using hr (TensorAlgebra.ι k v) 1 1
  | mul a b ha hb => simp [hl, braidedComul_one, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- There is at most one canonical form. -/
theorem IsCanonicalForm.eq (hF : IsCanonicalForm c x B F)
    {G : LinearMap.BilinForm k (TensorAlgebra k V)} (hG : IsCanonicalForm c x B G) : F = G := by
  have h₀ {F : LinearMap.BilinForm k (TensorAlgebra k V)} (hF : IsCanonicalForm c x B F) (v : V) :
      F 1 (TensorAlgebra.ι k v) = 0 := by
    simpa [braidedComul_ι, hF.2.1] using hF.2.2.2.2 1 1 (TensorAlgebra.ι k v)
  have h (v : V) (a : TensorAlgebra k V) :
      F a (TensorAlgebra.ι k v) = G a (TensorAlgebra.ι k v) := by
    induction a using TensorAlgebra.induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, h₀ hF, h₀ hG]
    | ι w =>
      have h : F.compl₁₂ (TensorAlgebra.ι k) (TensorAlgebra.ι k) =
          G.compl₁₂ (TensorAlgebra.ι k) (TensorAlgebra.ι k) :=
        x.ext fun i => x.ext fun j => (hF.2.2.1 i j).trans (hG.2.2.1 i j).symm
      exact LinearMap.congr_fun₂ h w v
    | mul a b ha hb =>
      simp [hF.2.2.2.2, hG.2.2.2.2, braidedComul_ι, ha, hb, hF.apply_one, hG.apply_one]
    | add a b ha hb => simp [ha, hb]
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  induction b using TensorAlgebra.induction generalizing a with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, hF.apply_one, hG.apply_one]
  | ι v => exact h v a
  | mul b b' hb hb' =>
    rw [hF.2.2.2.1, hG.2.2.2.1, show F.flip b = G.flip b from LinearMap.ext hb,
      show F.flip b' = G.flip b' from LinearMap.ext hb']
  | add b b' hb hb' => simp [hb, hb']

/-- **The canonical form exists and is unique.** -/
theorem isCanonicalForm_iff (hq : ∀ i j, q i j = q j i)
    (hc : ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i) : IsCanonicalForm c x B F ↔
      ∀ a b, F a b = bilinForm q B (TensorAlgebra.equivFreeAlgebra x a)
        (TensorAlgebra.equivFreeAlgebra x b) := by
  obtain ⟨G, hG, h⟩ := exists_bilinForm B hc hq
  have hG' : IsCanonicalForm c x B G := ⟨⟨q, hq, hc⟩, h⟩
  refine ⟨fun hF => hF.eq hG' ▸ hG, fun hF => ?_⟩
  rwa [show F = G from LinearMap.ext fun a => LinearMap.ext fun b => (hF a b).trans (hG a b).symm]

/-- The matrix of a braiding with a canonical form is symmetric. -/
theorem IsCanonicalForm.matrix_comm (hF : IsCanonicalForm c x B F)
    (hc : ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i) (i j : I) : q i j = q j i := by
  obtain ⟨p, hp, h⟩ := hF.1
  have hqp (i j : I) : q i j = p i j := by
    refine Units.ext (smul_left_injective k ?_ ((hc i j).symm.trans (h i j)))
    rw [← Module.Basis.tensorProduct_apply]
    exact (x.tensorProduct x).ne_zero (j, i)
  rw [hqp, hp, hqp]

/-- The canonical form is the form of the free algebra. -/
theorem IsCanonicalForm.apply (hF : IsCanonicalForm c x B F)
    (hc : ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i) (a b : TensorAlgebra k V) :
    F a b = bilinForm q B (TensorAlgebra.equivFreeAlgebra x a)
      (TensorAlgebra.equivFreeAlgebra x b) :=
  (isCanonicalForm_iff (hF.matrix_comm hc) hc).1 hF a b

end Published3.Nichols
