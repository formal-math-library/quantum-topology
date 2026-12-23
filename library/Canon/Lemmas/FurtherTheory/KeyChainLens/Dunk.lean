/-
Slam dunks of the rings of a key chain.
-/
import Canon.Lemmas.FurtherTheory.KeyChainLens.Rings
import Canon.Lemmas.FloerTheory.SurgeryChain.KnotStep
import Canon.Lemmas.Manifold3.KeyChainSurgery
import Canon.Lemmas.Manifold3.SlamDunk.Step

/-!
# Slam dunks of rings

Surgeries on key chains along zero-framed tubes.  A ring with the coefficient `c / d` may be
removed when the circle has an integral coefficient `a`, which then becomes `a - d / c`.

## Main definitions

* `FurtherTheory.KeyChainLens.IsChainSurgery p q o`: surgery on the key chain.

## Main results

* `FurtherTheory.KeyChainLens.isChainSurgery_succ_iff`: the slam dunk.
* `FurtherTheory.KeyChainLens.IsChainSurgery.exists_diffeomorph`: uniqueness.
* `FurtherTheory.KeyChainLens.IsChainSurgery.swap_one`,
  `FurtherTheory.KeyChainLens.IsChainSurgery.swap_two`: symmetries.
-/

open scoped Manifold ContDiff
open Manifold3

noncomputable section

namespace FurtherTheory.KeyChainLens

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {p q : Fin (n + 1) → ℤ}

/-- The oriented manifold is the surgery on the key chain with the coefficients `p i / q i`,
relative to zero-framed tubes. -/
def IsChainSurgery (p q : Fin (n + 1) → ℤ) (o : Manifold.Orientation (𝓡 3) M) : Prop :=
  ∃ T : Knot.Tube (Knot.keyChain n).toSphere, T.IsZeroFramed ∧
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q o

/-- Surgeries exist for coprime coefficients. -/
theorem exists_isChainSurgery (h : ∀ i, IsCoprime (p i) (q i)) :
    ∃ N : BordismB.ClosedOrientedManifold 3, IsChainSurgery p q N.orientation := by
  obtain ⟨T, N, hT, hN⟩ := KeyChainSurgery.exists_closed_surgery_keyChain n h
  exact ⟨N, T, hT, hN⟩

/-- **Uniqueness.** -/
theorem IsChainSurgery.exists_diffeomorph {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o' : Manifold.Orientation (𝓡 3) N} (h : IsChainSurgery p q o) (h' : IsChainSurgery p q o') :
    ∃ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, o.Preserves o' φ := by
  obtain ⟨T, hT, hM⟩ := h
  obtain ⟨T', hT', hN⟩ := h'
  exact hM.exists_diffeomorph (hN.of_isZeroFramed_sphere hT' hT hM.2.1)

/-- Surgery is kept by orientation-preserving diffeomorphisms. -/
theorem IsChainSurgery.of_diffeomorph {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o' : Manifold.Orientation (𝓡 3) N} (h : IsChainSurgery p q o) (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hφ : o.Preserves o' φ) : IsChainSurgery p q o' := by
  obtain ⟨T, hT₀, -, hT, e, g, r, s, he, hes, ⟨oU, hoU, hoe⟩, hgs, hgo, hcov, hdet, hglue⟩ := h
  refine ⟨T, hT₀, inferInstance, hT, φ ∘ e, fun i => φ ∘ g i, r, s,
    φ.toHomeomorph.isOpenEmbedding.comp he, φ.contMDiff.comp hes, ⟨oU, hoU, fun x => ?_⟩,
    fun i => φ.contMDiff.comp (hgs i), fun i x => ?_, ?_, hdet,
    fun i y t u θ hy => congrArg φ (hglue i y t u θ hy)⟩
  · exact (hφ (e x)).comp (hoe x) (φ.contMDiff.mdifferentiableAt (by simp))
      (hes.mdifferentiableAt (by simp))
  · exact (hφ (g i x)).comp (hgo i x) (φ.contMDiff.mdifferentiableAt (by simp))
      ((hgs i).mdifferentiableAt (by simp))
  · refine Set.eq_univ_of_forall fun y => ?_
    rcases (hcov ▸ Set.mem_univ (φ.symm y) : φ.symm y ∈ _ ∪ _) with ⟨x, hx⟩ | hx
    · exact Or.inl ⟨x, by rw [Function.comp_apply, hx, φ.apply_symm_apply]⟩
    · obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 hx
      exact Or.inr (Set.mem_iUnion.2 ⟨i, x, (congrArg φ hx).trans (φ.apply_symm_apply y)⟩)

/-- Adding a ring with the coefficient `c / d` to the key chain with the coefficient `a - d / c` on
its circle, which becomes `a`. -/
theorem IsChainSurgery.snoc {a c d : ℤ} {p q : Fin n → ℤ}
    (h : IsChainSurgery (Fin.cons (a * c - d) p) (Fin.cons c q) o) :
    IsChainSurgery (n := n + 1) (Fin.cons a (Fin.snoc p c)) (Fin.cons 1 (Fin.snoc q d)) o := by
  obtain ⟨T, hT, hM⟩ := h
  obtain ⟨K, K', hK, hm, hK'⟩ := exists_hasMeridian_keyChain n
  obtain ⟨T', hT', hM'⟩ := hM.exists_of_hasMeridian hT (a := a) (c := c) (d := d) rfl rfl hK hm
  obtain ⟨T'', hT'', hM''⟩ := hM'.exists_of_isotopicB hT' hK'.toSphere
  refine ⟨T'', hT'', ?_⟩
  rwa [Fin.update_cons_zero, Fin.update_cons_zero, ← Fin.cons_snoc_eq_snoc_cons,
    ← Fin.cons_snoc_eq_snoc_cons] at hM''

/-- **The slam dunk.**  With an integral coefficient `a` on the circle, a ring with the coefficient
`c / d` may be removed, and the coefficient of the circle becomes `a - d / c`. -/
theorem isChainSurgery_succ_iff [T2Space M] {a c d : ℤ} {p q : Fin n → ℤ}
    (hpq : ∀ i, IsCoprime (p i) (q i)) (hcd : IsCoprime c d) :
    IsChainSurgery (n := n + 1) (Fin.cons a (Fin.snoc p c)) (Fin.cons 1 (Fin.snoc q d)) o ↔
      IsChainSurgery (Fin.cons (a * c - d) p) (Fin.cons c q) o := by
  refine ⟨fun h => ?_, .snoc⟩
  obtain ⟨u, v, huv⟩ := hcd
  obtain ⟨N, hN⟩ := exists_isChainSurgery (p := Fin.cons (a * c - d) p) (q := Fin.cons c q)
    (Fin.cases ⟨-v, u + v * a, by simp only [Fin.cons_zero]; linear_combination huv⟩ hpq)
  obtain ⟨φ, hφ⟩ := hN.snoc.exists_diffeomorph h
  exact hN.of_diffeomorph φ hφ

/-- Permuting the components when the key chain is isotopic to the permuted one. -/
theorem IsChainSurgery.perm (h : IsChainSurgery p q o) (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : ((Knot.keyChain n).toSphere.sublink σ.toEmbedding).IsotopicB
      (Knot.keyChain n).toSphere) : IsChainSurgery (p ∘ σ) (q ∘ σ) o := by
  obtain ⟨T, hT, hM⟩ := h
  have hM' := FloerTheory.SurgeryChain.isOrientedDehnSurgery_sublink_perm hM σ
  have hT' : (T.sublink σ.toEmbedding).IsZeroFramed := by
    rw [Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair] at hT ⊢
    intro i
    rw [show (T.sublink σ.toEmbedding).corePair i = T.corePair (σ i) from
      Knot.Link.ext fun _ _ => rfl]
    exact hT (σ i)
  obtain ⟨T', hT'', hM''⟩ := hM'.exists_of_isotopicB hT' hσ
  exact ⟨T', hT'', hM''⟩

/-- The circle and a single ring may be exchanged. -/
theorem IsChainSurgery.swap_one {a b c d : ℤ} (h : IsChainSurgery (n := 1) ![a, c] ![b, d] o) :
    IsChainSurgery (n := 1) ![c, a] ![d, b] o := by
  have h1 := h.perm (Equiv.swap 0 1) isotopicB_keyChain_one_swap
  convert h1 using 1 <;> funext i <;> fin_cases i <;> rfl

/-- Two rings may be exchanged. -/
theorem IsChainSurgery.swap_two {a b c d c' d' : ℤ}
    (h : IsChainSurgery (n := 2) ![a, c, c'] ![b, d, d'] o) :
    IsChainSurgery (n := 2) ![a, c', c] ![b, d', d] o := by
  have h1 := h.perm (Equiv.swap 1 2) (by
    rw [show (Knot.keyChain 2).toSphere.sublink (Equiv.swap 1 2).toEmbedding =
      ((Knot.keyChain 2).sublink (Equiv.swap 1 2).toEmbedding).toSphere from
        Knot.Link.ext fun _ _ => rfl]
    exact isotopicB_keyChain_two_swap.toSphere)
  convert h1 using 1 <;> funext i <;> fin_cases i <;> rfl

end FurtherTheory.KeyChainLens

end
