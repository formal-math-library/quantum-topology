/-
Automorphisms of a matrix bundle.
-/
import Canon.Gauge.MatrixBundle.Isomorphism
import Canon.Lemmas.Gauge.Stabilizer

/-!
# Automorphisms of a bundle

An automorphism of a bundle is a family of functions on the members of the cover with values in the
structure group, which the transition functions conjugate into each other.

## Main definitions

* `FurtherNotions.NahmPole.ofLocal`: the automorphism with given local values.
* `FurtherNotions.NahmPole.product`: the product of two automorphisms.
* `FurtherNotions.NahmPole.inverse`: the inverse of an automorphism.
-/

open Set Filter Gauge
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {Q : MatrixBundle.{w} I M G}

omit [IsManifold I ∞ M] in
/-- Products of smooth functions with values in an algebra are smooth. -/
theorem contMDiffOn_mul {s : Set M} {f g : M → 𝔸} (hf : ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ f s)
    (hg : ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ g s) : ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (fun x => f x * g x) s :=
  ((ContinuousLinearMap.mul ℝ 𝔸).contDiff.contMDiff.comp_contMDiffOn hf).clm_apply hg

/-- The transition functions are inverse to each other. -/
theorem transition_inverse (i j : Q.ι) {x : M} (hx : x ∈ Q.baseSet i ∩ Q.baseSet j) :
    Q.transition i j x * Q.transition j i x = 1 :=
  (Q.transition_mul i j i x ⟨hx, hx.1⟩).trans (Q.transition_self i x hx.1)

/-- The automorphism of a bundle with the values `a i` in the members `i` of its cover; `b i` are
the inverses. -/
def ofLocal (a b : Q.ι → M → 𝔸) (ha : ∀ i, ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (a i) (Q.baseSet i))
    (hab : ∀ i, ∀ x ∈ Q.baseSet i, a i x ∈ G ∧ b i x ∈ G ∧ a i x * b i x = 1 ∧ b i x * a i x = 1)
    (hc : ∀ i j, ∀ x ∈ Q.baseSet i ∩ Q.baseSet j,
      a j x = Q.transition j i x * a i x * Q.transition i j x) : Q.IsomorphismOn Q univ :=
  have hu : ∀ i j, ∀ x ∈ Q.baseSet i ∩ Q.baseSet j ∩ univ, ∃ u : 𝔸ˣ,
      (u : 𝔸) = a i x * Q.transition i j x ∧
        ((u⁻¹ : 𝔸ˣ) : 𝔸) = Q.transition j i x * b i x := fun i j x hx => by
    obtain ⟨-, -, h1, h2⟩ := hab i x hx.1.1
    have h3 := transition_inverse i j hx.1
    have h4 := transition_inverse j i hx.1.symm
    exact ⟨⟨a i x * Q.transition i j x, Q.transition j i x * b i x,
      by rw [mul_assoc, ← mul_assoc (Q.transition i j x), h3, one_mul, h1],
      by rw [mul_assoc, ← mul_assoc (b i x), h2, one_mul, h4]⟩, rfl, rfl⟩
  { toFun := fun i j x => a i x * Q.transition i j x
    smoothOn := fun i j => contMDiffOn_mul ((ha i).mono fun x hx => hx.1.1)
      ((Q.contMDiffOn_transition i j).mono inter_subset_left)
    mem := fun i j x hx => mul_mem (hab i x hx.1.1).1 (Q.transition_mem i j x hx.1)
    isUnit := fun i j x hx => by
      obtain ⟨u, hu1, -⟩ := hu i j x hx
      exact ⟨u, hu1⟩
    inverse_mem := fun i j x hx => by
      obtain ⟨u, hu1, hu2⟩ := hu i j x hx
      rw [← hu1, Ring.inverse_unit, hu2]
      exact mul_mem (Q.transition_mem j i x hx.1.symm) (hab i x hx.1.1).2.1
    compatible := fun i j a' b' x hx => by
      obtain ⟨⟨⟨hi, hj⟩, ha', hb'⟩, -⟩ := hx
      rw [hc i j x ⟨hi, hj⟩, ← mul_assoc, mul_assoc _ (Q.transition i a' x),
        Q.transition_mul i a' b' x ⟨⟨hi, ha'⟩, hb'⟩, mul_assoc _ (Q.transition i j x),
        Q.transition_mul i j b' x ⟨⟨hi, hj⟩, hb'⟩] }

/-- The values of an automorphism given by its local values. -/
theorem ofLocal_toFun {a b : Q.ι → M → 𝔸} {ha : ∀ i, ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (a i) (Q.baseSet i)}
    {hab : ∀ i, ∀ x ∈ Q.baseSet i, a i x ∈ G ∧ b i x ∈ G ∧ a i x * b i x = 1 ∧ b i x * a i x = 1}
    {hc : ∀ i j, ∀ x ∈ Q.baseSet i ∩ Q.baseSet j,
      a j x = Q.transition j i x * a i x * Q.transition i j x} {i : Q.ι} {x : M}
    (hx : x ∈ Q.baseSet i) : (ofLocal a b ha hab hc).toFun i i x = a i x := by
  rw [show (ofLocal a b ha hab hc).toFun i i x = a i x * Q.transition i i x from rfl,
    Q.transition_self i x hx, mul_one]

/-- The product of two automorphisms of a bundle. -/
def product (h h' : Q.IsomorphismOn Q univ) : Q.IsomorphismOn Q univ where
  toFun i j x := h.toFun i i x * h'.toFun i j x
  smoothOn i j := contMDiffOn_mul ((h.smoothOn i i).mono fun x hx => ⟨⟨hx.1.1, hx.1.1⟩, hx.2⟩)
    (h'.smoothOn i j)
  mem i j x hx := mul_mem (h.mem i i x ⟨⟨hx.1.1, hx.1.1⟩, hx.2⟩) (h'.mem i j x hx)
  isUnit i j x hx := (h.isUnit i i x ⟨⟨hx.1.1, hx.1.1⟩, hx.2⟩).mul (h'.isUnit i j x hx)
  inverse_mem i j x hx := by
    obtain ⟨u, hu⟩ := h.isUnit i i x ⟨⟨hx.1.1, hx.1.1⟩, hx.2⟩
    obtain ⟨u', hu'⟩ := h'.isUnit i j x hx
    have h1 := h.inverse_mem i i x ⟨⟨hx.1.1, hx.1.1⟩, hx.2⟩
    have h2 := h'.inverse_mem i j x hx
    rw [← hu, Ring.inverse_unit] at h1
    rw [← hu', Ring.inverse_unit] at h2
    rw [← hu, ← hu', ← Units.val_mul, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
    exact mul_mem h2 h1
  compatible i j a b x hx := by
    obtain ⟨⟨hij, hab⟩, -⟩ := hx
    rw [h.compatible i j i j x ⟨⟨hij, hij⟩, mem_univ x⟩,
      h'.compatible i j a b x ⟨⟨hij, hab⟩, mem_univ x⟩]
    simp only [mul_assoc]
    rw [← mul_assoc (Q.transition i j x) (Q.transition j i x), transition_inverse i j hij, one_mul]

/-- The local maps of an automorphism in two members of the cover. -/
theorem transition_mul_toFun (h : Q.IsomorphismOn Q univ) (i j : Q.ι) {x : M}
    (hx : x ∈ Q.baseSet i ∩ Q.baseSet j) :
    Q.transition i j x * h.toFun j j x = h.toFun i i x * Q.transition i j x ∧
      Ring.inverse (h.toFun j j x) * Q.transition j i x =
        Q.transition j i x * Ring.inverse (h.toFun i i x) := by
  have h1 := transition_inverse i j hx
  have hui := h.isUnit i i x (by simpa using hx.1)
  have huj := h.isUnit j j x (by simpa using hx.2)
  have hc : Q.transition i j x * h.toFun j j x = h.toFun i i x * Q.transition i j x := by
    rw [h.compatible i j i j x ⟨⟨hx, hx⟩, mem_univ x⟩, ← mul_assoc, ← mul_assoc, h1, one_mul]
  refine ⟨hc, ?_⟩
  calc Ring.inverse (h.toFun j j x) * Q.transition j i x
      = Ring.inverse (h.toFun j j x) * Q.transition j i x * (h.toFun i i x * Q.transition i j x) *
          (Q.transition j i x * Ring.inverse (h.toFun i i x)) := by
        rw [mul_assoc _ (h.toFun i i x * _), mul_assoc (h.toFun i i x),
          ← mul_assoc (Q.transition i j x), h1, one_mul, Ring.mul_inverse_cancel _ hui, mul_one]
    _ = _ := by
        rw [← hc, mul_assoc _ (Q.transition j i x), ← mul_assoc (Q.transition j i x),
          transition_inverse j i hx.symm, one_mul, Ring.inverse_mul_cancel _ huj, one_mul]

variable [CompleteSpace 𝔸] (h : Q.IsomorphismOn Q univ) {i : Q.ι} {x : M}

/-- The local maps of an automorphism are smooth at the points of their member of the cover. -/
theorem contMDiffAt_toFun (hx : x ∈ Q.baseSet i) :
    ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (h.toFun i i) x ∧
      ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (fun y => Ring.inverse (h.toFun i i y)) x := by
  have h1 : ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (h.toFun i i) x :=
    (h.smoothOn i i).contMDiffAt (by simpa using (Q.isOpen_baseSet i).mem_nhds hx)
  refine ⟨h1, ?_⟩
  obtain ⟨u, hu⟩ := h.isUnit i i x (by simpa using hx)
  have h2 : ContDiffAt ℝ ∞ Ring.inverse (h.toFun i i x) := hu ▸ contDiffAt_ringInverse ℝ u
  exact h2.contMDiffAt.comp x h1

/-- Conjugation by the values of an automorphism keeps the Lie algebra. -/
theorem conj_toFun_mem (hx : x ∈ Q.baseSet i) {X : 𝔸}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    Ring.inverse (h.toFun i i x) * X * h.toFun i i x ∈ Submodule.span ℝ (lieAlgebra G) := by
  have hx' : x ∈ Q.baseSet i ∩ Q.baseSet i ∩ univ := by simpa using hx
  obtain ⟨u, hu⟩ := h.isUnit i i x hx'
  have h1 := h.mem i i x hx'
  have h2 := h.inverse_mem i i x hx'
  rw [← hu] at h1 h2 ⊢
  rw [Ring.inverse_unit] at h2 ⊢
  simpa using units_conj_mem_span_lieAlgebra u⁻¹ h2 (by simpa using h1) hX

/-- The inverse of an automorphism of a bundle. -/
def inverse : Q.IsomorphismOn Q univ :=
  ofLocal (fun i x => Ring.inverse (h.toFun i i x)) (fun i x => h.toFun i i x)
    (fun _ _ hx => (contMDiffAt_toFun h hx).2.contMDiffWithinAt)
    (fun i x hx => by
      have hx' : x ∈ Q.baseSet i ∩ Q.baseSet i ∩ univ := by simpa using hx
      exact ⟨h.inverse_mem i i x hx', h.mem i i x hx',
        Ring.inverse_mul_cancel _ (h.isUnit i i x hx'),
        Ring.mul_inverse_cancel _ (h.isUnit i i x hx')⟩)
    fun i j x hx => by
      rw [← (transition_mul_toFun h i j hx).2, mul_assoc, transition_inverse j i hx.symm, mul_one]

/-- The values of the inverse of an automorphism. -/
theorem inverse_toFun (hx : x ∈ Q.baseSet i) :
    (inverse h).toFun i i x = Ring.inverse (h.toFun i i x) :=
  ofLocal_toFun hx

end FurtherNotions.NahmPole

end
