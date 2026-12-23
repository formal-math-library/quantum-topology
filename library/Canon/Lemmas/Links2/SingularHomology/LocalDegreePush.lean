/-
Local degrees of maps on affine simplices around a point.
-/
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Links2.SingularHomology.LocalDegreeBoundary

/-!
# Local degrees and affine simplices

Let a function on `ℝⁿ` take a value only at the point `p`.  Its local degrees along the affine
simplices around `p` agree up to the signs of these simplices.  An injective map which is affine
near a point multiplies the local degrees there by the sign of its determinant.

## Main results

* `Published2.SingularHomology.sign_mul_localDegree_eq`
* `Published2.SingularHomology.localDegree_push`
-/

noncomputable section

namespace Published2.SingularHomology

open AlgebraicTopology Module Topology Set

variable {n : ℕ}

/-- A function which is continuous along an embedding is continuous on its image. -/
theorem continuousOn_range_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} (hf : IsEmbedding f) {g : Y → Z} (h : Continuous (g ∘ f)) :
    ContinuousOn g (range f) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (h.comp hf.toHomeomorph.symm.continuous).congr fun y => ?_
  exact congrArg (fun y : range f => g y) (hf.toHomeomorph.apply_symm_apply y)

variable {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p x : EuclideanSpace ℝ (Fin n)}
  {w w' : C(stdSimplex ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin n))}
  {a a' : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} {t t' : stdSimplex ℝ (Fin (n + 1))}
  {b b' : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}

/-- A function which is continuous along an affine simplex is continuous on its image. -/
theorem continuousOn_range_affine (hb : ∀ i, b i = a i.succ - a 0)
    (hw : ∀ s, w s = v (SingularSimplex.affine a s)) :
    ContinuousOn v (range (SingularSimplex.affine a)) :=
  continuousOn_range_of_comp ((SingularSimplex.affine a).continuous.isClosedEmbedding
    (affine_injective_of_basis a b hb)).isEmbedding (w.continuous.congr hw)

/-- A function on an affine simplex around `p` that takes the value `x` only at `p` gives a cycle
relative to the complement of `x`. -/
theorem single_mem_relativeCycles (hb : ∀ i, b i = a i.succ - a 0) (ht : ∀ i, 0 < t i)
    (hp : SingularSimplex.affine a t = p) (hw : ∀ s, w s = v (SingularSimplex.affine a s))
    (h0 : ∀ s, w s = x → SingularSimplex.affine a s = p) :
    Finsupp.single (SingularSimplex.ofMap w) 1 ∈ relativeCycles ℤ {x}ᶜ n := by
  have h := singularChainBoundary_single_affineSimplexOn_mem (continuousOn_range_affine hb hw) a
    (fun s => ⟨s, rfl⟩) 1 (S := {x}ᶜ) fun s ⟨i, hi⟩ hs => (ht i).ne' (by
      rw [← hi, affine_injective_of_basis a b hb ((h0 s ((hw s).trans hs)).trans hp.symm)])
  have e : affineSimplexOn (continuousOn_range_affine hb hw) a (fun s => ⟨s, rfl⟩) =
      SingularSimplex.ofMap w :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => (hw s).symm)
  rw [e] at h
  exact mem_relativeCycles_int.2 h

/-- The local degrees of a function along two affine simplices around the point agree up to the
signs of the simplices. -/
theorem sign_mul_localDegree_eq (hb : ∀ i, b i = a i.succ - a 0) (ht : ∀ i, 0 < t i)
    (hp : SingularSimplex.affine a t = p) (hw : ∀ s, w s = v (SingularSimplex.affine a s))
    (h0 : ∀ s, w s = x → SingularSimplex.affine a s = p)
    (hb' : ∀ i, b' i = a' i.succ - a' 0) (ht' : ∀ i, 0 < t' i)
    (hp' : SingularSimplex.affine a' t' = p) (hw' : ∀ s, w' s = v (SingularSimplex.affine a' s))
    (h0' : ∀ s, w' s = x → SingularSimplex.affine a' s = p)
    (h : Finsupp.single (SingularSimplex.ofMap w) 1 ∈ relativeCycles ℤ {x}ᶜ n)
    (h' : Finsupp.single (SingularSimplex.ofMap w') 1 ∈ relativeCycles ℤ {x}ᶜ n) :
    SignType.sign ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b) * localDegree x ⟨_, h⟩ =
      SignType.sign ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b') *
        localDegree x ⟨_, h'⟩ := by
  have hv := (continuousOn_range_affine hb hw).union_of_isClosed (continuousOn_range_affine hb' hw')
    (isCompact_range (SingularSimplex.affine a).continuous).isClosed
    (isCompact_range (SingularSimplex.affine a').continuous).isClosed
  have hD : range (SingularSimplex.affine a) ∪ range (SingularSimplex.affine a') ∈ 𝓝 p := by
    refine Filter.mem_of_superset ((isOpen_openSimplex a b hb).mem_nhds
      (hp ▸ affine_mem_openSimplex a ht)) (subset_union_of_subset_left ?_ _)
    rintro _ ⟨s, -, rfl⟩
    exact ⟨s, rfl⟩
  have key := homologousRel_affineSimplexOn hv hD (x := x) (fun q hq hx => ?_) a a'
    (fun s => .inl ⟨s, rfl⟩) (fun s => .inr ⟨s, rfl⟩) t t' ht ht' hp hp' b b' hb hb'
  · have e : affineSimplexOn hv a (fun s => .inl ⟨s, rfl⟩) = SingularSimplex.ofMap w :=
      congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => (hw s).symm)
    have e' : affineSimplexOn hv a' (fun s => .inr ⟨s, rfl⟩) = SingularSimplex.ofMap w' :=
      congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => (hw' s).symm)
    rw [e, e'] at key
    have h1 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation_eq_iff_det_pos b
    have h1' := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation_eq_iff_det_pos b'
    have hne := (Basis.isUnit_det (EuclideanSpace.basisFun (Fin n) ℝ).toBasis b).ne_zero
    have hne' := (Basis.isUnit_det (EuclideanSpace.basisFun (Fin n) ℝ).toBasis b').ne_zero
    rcases eq_or_ne b.orientation b'.orientation with ho | ho
    · rw [localDegree_eq_of_homologousRel h h' (key.1 ho)]
      rw [← ho, h1] at h1'
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [sign_neg hlt, sign_neg (lt_of_le_of_ne (not_lt.1 (mt h1'.2 hlt.not_gt)) hne')]
      · rw [sign_pos hlt, sign_pos (h1'.1 hlt)]
    · have h2 := localDegree_eq_of_homologousRel (Submodule.add_mem _ h h') (Submodule.zero_mem _)
        (key.2 ho)
      have h3 : localDegree x ⟨_, h⟩ + localDegree x ⟨_, h'⟩ = 0 :=
        ((map_add _ _ _).symm.trans h2).trans (map_zero _)
      have h4 : SignType.sign ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b') =
          -SignType.sign ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b) := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h5 := (b.orientation_ne_iff_eq_neg _).1 (mt h1.1 hlt.not_gt)
          have h6 := (b.orientation_ne_iff_eq_neg _).1 ho.symm
          rw [sign_neg hlt, neg_neg, sign_pos (h1'.1 (h5.trans h6.symm))]
        · rw [sign_pos hlt, sign_neg (lt_of_le_of_ne (not_lt.1 fun h5 =>
            ho ((h1.2 hlt).symm.trans (h1'.2 h5))) hne')]
      rw [h4, SignType.coe_neg, neg_mul, ← mul_neg, eq_neg_of_add_eq_zero_left h3]
  · rcases hq with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact h0 s ((hw s).trans hx)
    · exact h0' s ((hw' s).trans hx)

/-- The local degree of an affine simplex around a point is the sign of the determinant of its edge
vectors. -/
theorem localDegree_single_affine (hb : ∀ i, b i = a i.succ - a 0) (ht : ∀ i, 0 < t i)
    (hp : SingularSimplex.affine a t = p)
    (h : Finsupp.single (SingularSimplex.ofMap (SingularSimplex.affine a)) 1 ∈
      relativeCycles ℤ {p}ᶜ n) :
    localDegree p ⟨_, h⟩ = SignType.sign ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b) := by
  obtain ⟨τ, a', t', hτ, hdet, -, ht', hp'⟩ := exists_isPositiveSimplex
    (φ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (y := p) trivial
  obtain ⟨b', hb', hbo'⟩ := exists_basis_of_det_pos hdet
  obtain ⟨h', h1⟩ := IsPositiveSimplex.localDegree_single
    (τ := τ) ⟨a', t', hτ, hdet, trivial, ht', hp'⟩ 1
  have h2 := sign_mul_localDegree_eq (v := id) hb ht hp (fun _ => rfl) (fun _ => id) hb' ht'
    hp'.symm (fun s => (hτ s).2) (fun s hs => (hτ s).2.symm.trans hs) h h'
  rw [h1, sign_pos hbo'] at h2
  rcases lt_or_gt_of_ne (Basis.isUnit_det (EuclideanSpace.basisFun (Fin n) ℝ).toBasis b).ne_zero
    with hlt | hlt
  · rw [sign_neg hlt] at h2 ⊢
    rw [SignType.coe_neg_one] at h2 ⊢
    rw [neg_one_mul, SignType.coe_one, one_mul] at h2
    exact neg_eq_iff_eq_neg.1 h2
  · rw [sign_pos hlt] at h2 ⊢
    rwa [SignType.coe_one, one_mul, one_mul] at h2

/-- An injective map which is affine near the point multiplies the local degree by the sign of the
determinant. -/
theorem localDegree_push
    {f : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))} (hf : Function.Injective f)
    {A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)} (hA : ∀ᶠ y in 𝓝 p, f y = A y)
    (hdet : LinearMap.det A.linear ≠ 0) (hx : f p = x)
    {c : singularChain (EuclideanSpace ℝ (Fin n)) n} (hc : c ∈ relativeCycles ℤ {p}ᶜ n)
    (h : singularChainPush n f c ∈ relativeCycles ℤ {x}ᶜ n) :
    localDegree x ⟨_, h⟩ = SignType.sign (LinearMap.det A.linear) * localDegree p ⟨c, hc⟩ := by
  subst hx
  obtain ⟨σ, hσ0⟩ : ∃ σ : singularChain (EuclideanSpace ℝ (Fin n)) n, IsOrientationCycleAt id σ p :=
    ⟨_, isOrientationCycleAt_simplexAround p⟩
  obtain ⟨a, _, t, b, b', ht, hp, hb', hb, hbb', hσ⟩ :=
    hσ0.exists_homologousRel_singularChainPush_of_eventually hf
      (π' := id) (e' := OpenPartialHomeomorph.refl _) trivial (fun _ _ => rfl) hA hdet
  have h1 : HomologousRel {p}ᶜ c (localDegree p ⟨c, hc⟩ • σ) :=
    (localDegree_eq_iff_homologousRel hσ0 (z := ⟨c, hc⟩)).1 rfl
  generalize localDegree p ⟨c, hc⟩ = d at h1 ⊢
  have h2 := h1.singularChainPush_compl hf
  rw [image_singleton, map_zsmul] at h2
  have hdet' : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b' =
      LinearMap.det A.linear * (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b := by
    rw [← Basis.det_comp]
    exact congrArg _ (funext hbb')
  have h3 : Finsupp.single (SingularSimplex.ofMap (SingularSimplex.affine a)) 1 ∈
      relativeCycles ℤ {f p}ᶜ n :=
    single_mem_relativeCycles (v := id) hb' ht hp (fun _ => rfl) fun _ => id
  have h4 := localDegree_single_affine hb' ht hp h3
  rw [hdet', sign_mul, sign_pos hb, mul_one] at h4
  rw [← h4, mul_comm, ← smul_eq_mul, ← map_zsmul]
  exact localDegree_eq_of_homologousRel _ _ (h2.trans (hσ.zsmul d).symm)

end Published2.SingularHomology

end
