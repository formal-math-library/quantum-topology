/-
The join of a cylinder over two parts is cut along the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Extend

/-!
# The neck in the join

If the two copies of the surface lie in different parts of the three-manifold, the join of the
cylinder is cut along the product of the surface and the unit circle.

## Main result

* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.isCut_ring`: the cut.
-/

open scoped Manifold ContDiff
open Set Real Manifold

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}

/-- The join is cut along the unit circle into the parts that belong to two parts of `Y`. -/
theorem IsCylinderJoin.isCut_ring (hΨ : IsCrossing oS o o' u v Ψ)
    (h : IsCylinderJoin o oZ u i r t) {D : Set Y} (hD : IsClopen D) (hl : ∀ s x, u (.inl s, x) ∈ D)
    (hr : ∀ s x, u (.inr s, x) ∉ D) {K : Type} [TopologicalSpace K] {e : K ≃ₜ S × Circle}
    {c : OpenPartialHomeomorph (ℝ × K) Z} (hs : c.source = Ioo (-1) 1 ×ˢ univ)
    (hc : ∀ p, c p = r ((e p.2).1, (exp (2 * π * p.1) : ℝ) * (e p.2).2)) {η : Type*}
    [IsEmpty η] {K' : η → Type*} [∀ k, TopologicalSpace (K' k)]
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × K' k) Z) :
    IsCut (fun _ : Unit => c) c' (i '' {q ∈ i.source | q.2 ∉ D})
      (i '' {q ∈ i.source | q.2 ∈ D}) := by
  have hnorm (x : ℝ) (a : Circle) : ‖((exp (2 * π * x) : ℝ) * a : ℂ)‖ = exp (2 * π * x) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
  have hne (x : ℝ) (a : Circle) : ((exp (2 * π * x) : ℝ) * a : ℂ) ≠ 0 :=
    norm_pos_iff.1 ((exp_pos _).trans_eq (hnorm x a).symm)
  refine ⟨i.isOpen_image_of_subset_source (i.open_source.inter
      (hD.compl.isOpen.preimage continuous_snd)) inter_subset_left,
    i.isOpen_image_of_subset_source (i.open_source.inter
      (hD.isOpen.preimage continuous_snd)) inter_subset_left, disjoint_left.2 ?_, ?_, fun _ => hs,
    fun k => isEmptyElim k, fun _ x y _ hx => ?_, fun _ x y hx _ => ?_,
    fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h'⟩
    exact hq.2 (i.injOn hq'.1 hq.1 h' ▸ hq'.2)
  · have h1 : i '' {q ∈ i.source | q.2 ∉ D} ∪ i '' {q ∈ i.source | q.2 ∈ D} = i.target := by
      rw [← image_union, ← i.image_source_eq_target]
      congr 1
      ext q
      by_cases hq : q.2 ∈ D <;> simp [hq]
    rw [h1, h.compl_target, iUnion_of_empty (ι := η), union_empty, iUnion_const]
    ext z
    constructor
    · rintro ⟨⟨s, w⟩, hw, rfl⟩
      refine ⟨e.symm (s, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), ?_⟩
      simp [hc]
    · rintro ⟨y, rfl⟩
      exact ⟨((e y).1, (e y).2), Circle.norm_coe _, by simp [hc]⟩
  · have hx' : exp (2 * π * x) < 1 := exp_lt_one_iff.2 (mul_neg_of_pos_of_neg two_pi_pos hx)
    rw [hc, h.apply_eq_inr _ _ (hne x _) ((hnorm x _).trans_lt hx')]
    exact ⟨_, ⟨hΨ.mem_source h (hne x _) ((hnorm x _).trans_ne hx'.ne), hr _ _⟩, rfl⟩
  · have hx' : 1 < exp (2 * π * x) := one_lt_exp_iff.2 (mul_pos two_pi_pos hx)
    rw [hc, h.apply_eq_inl _ _ (hx'.trans_eq (hnorm x _).symm)]
    exact ⟨_, ⟨hΨ.mem_source h (hne x _) ((hnorm x _).trans_ne hx'.ne'), hl _ _⟩, rfl⟩

end FurtherProofs.InstantonKnot.Join
