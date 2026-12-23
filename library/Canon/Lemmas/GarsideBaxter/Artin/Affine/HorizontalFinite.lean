import Canon.Lemmas.GarsideBaxter.Artin.Affine.HorizontalOrder
import Canon.Lemmas.GarsideBaxter.Artin.Affine.VerticalOrbit
import Canon.Lemmas.GarsideBaxter.Artin.Affine.EllipticSubspace
import Canon.Lemmas.GarsideBaxter.Artin.Finiteness

/-!
# Finitely many horizontal reflections below an affine Coxeter element

Every vertical reflection is conjugate under the Coxeter element `c` to the reflection of a
projective root and a power of `c` fixes the horizontal vectors, so only finitely many horizontal
reflections lie below `c`.

* `GarsideBaxter.finite_isReflectionBelow_horizontal`: the finiteness.
-/

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

/-- Only finitely many horizontal reflections lie below the Coxeter element. -/
theorem finite_isReflectionBelow_horizontal (hM : M.IsIrreducibleAffine) (hl : l.Nodup)
    (hmem : ∀ b, b ∈ l) :
    {t | IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) t ∧
      eulerForm M l (nullVector M) (positiveRoot M t) = 0}.Finite := by
  obtain ⟨h, hpos, hper⟩ := exists_pow_coxeter_eq_self hM hl hmem
  obtain ⟨s₀⟩ := hM.1.nonempty
  refine finite_horizontal (ker_cartanForm_eq_span_nullVector hM) hl hmem
    (finite_image_mkQ_isRoot hM) (fun h0 => (nullVector_pos hM s₀).ne' (congrFun h0 s₀))
    (Set.finite_range fun s => reflectionOf M (projectiveRoot M l s)) (fun t ht hd => ?_) hpos hper
  obtain ⟨hα, -, hrefl⟩ := positiveRoot_spec ht.isReflection
  -- a root of positive defect with the reflection `t`
  obtain ⟨α, hα', hαd, hαt⟩ : ∃ α, IsRoot M α ∧ 0 < eulerForm M l (nullVector M) α ∧
      reflectionOf M α = t := by
    rcases hd.lt_or_gt with hn | hp
    · refine ⟨_, hα.neg, by simpa using hn, ?_⟩
      exact ((reflectionOf_eq_iff hα.neg hα).2 (Or.inr (neg_neg _).symm)).trans hrefl
    · exact ⟨_, hα, hp, hrefl⟩
  obtain ⟨m, s, hs⟩ := exists_orbitRoot_eq hM hl hmem hα' hαd
  set c := M.toCoxeterSystem.wordProd l
  have e : c ^ (-m) * t * (c ^ (-m))⁻¹ = reflectionOf M (projectiveRoot M l s) := by
    rw [← hαt, ← hs, orbitRoot,
      reflectionOf_titsRepresentation (isRoot_projectiveRoot M l s)]
    simp only [c]
    group
  refine ⟨-m, ⟨s, e.symm⟩, ⟨ht.isReflection.conj _, ?_⟩, ?_⟩
  · rw [show c ^ (-m) * t * (c ^ (-m))⁻¹ * c = c ^ (-m) * (t * c) * (c ^ (-m))⁻¹ by group,
      reflectionLength_conj, ht.length_mul]
  · rw [e, positiveRoot_reflectionOf (isRoot_projectiveRoot M l s)
      (projectiveRoot_nonneg M hl hmem s), eulerForm_projectiveRoot M hl hmem]
    exact (nullVector_pos hM s).ne'

end GarsideBaxter
