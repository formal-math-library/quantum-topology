import Canon.Lemmas.GarsideBaxter.AffineKPiOne.ParabolicInterval
import Canon.Lemmas.GarsideBaxter.Artin.Affine.VerticalOrbit
import Canon.Lemmas.GarsideBaxter.Artin.Affine.EllipticSubspace
import Canon.Lemmas.GarsideBaxter.Artin.PositiveRoot

/-!
# Moving elliptic elements into a maximal parabolic

Let `c` be the product of an ordering of the indices of an irreducible affine Coxeter matrix. An
element of `[1, c]` whose complement has a root of nonzero defect is carried by a power of `c`
below the product of all letters but one, and every reflection with a root of nonzero defect lies
below `c`.

* `GarsideBaxter.exists_zpow_conj_windowReflection`: vertical reflections are translates of the
  `t_s`.
* `GarsideBaxter.exists_conj_mem_belowParabolic`: the frame of an elliptic element.
-/

namespace GarsideBaxter

open CoxeterSystem Module Submodule

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Conjugation carries reflections below an element to reflections below the conjugate. -/
theorem IsReflectionBelow.conj {u t : W} (h : IsReflectionBelow cs u t) (g : W) :
    IsReflectionBelow cs (g * u * g⁻¹) (g * t * g⁻¹) :=
  ⟨h.isReflection.conj g, by
    rw [show g * t * g⁻¹ * (g * u * g⁻¹) = g * (t * u) * g⁻¹ by group, reflectionLength_conj,
      reflectionLength_conj, h.length_mul]⟩

/-- The powers of `w` act on the interval below `w` by conjugation. -/
theorem zpow_conj_mem_reflectionInterval {w u : W} (hu : u ∈ reflectionInterval cs w) (k : ℤ) :
    w ^ k * u * (w ^ k)⁻¹ ∈ reflectionInterval cs w := by
  rw [mem_reflectionInterval] at hu ⊢
  rwa [show (w ^ k * u * (w ^ k)⁻¹)⁻¹ * w = w ^ k * (u⁻¹ * w) * (w ^ k)⁻¹ by group,
    reflectionLength_conj, reflectionLength_conj]

variable [Fintype B] [DecidableEq B] {l : List B}
variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- A reflection with a root of nonzero defect is a translate of some `t_s` by a power of `c`. -/
theorem exists_zpow_conj_windowReflection {t : M.Group} (ht : M.toCoxeterSystem.IsReflection t)
    (hd : eulerForm M l (nullVector M) (positiveRoot M t) ≠ 0) :
    ∃ (m : ℤ) (s : B), M.toCoxeterSystem.wordProd l ^ m * windowReflection M l s *
      (M.toCoxeterSystem.wordProd l ^ m)⁻¹ = t := by
  obtain ⟨hα, -, hrefl⟩ := positiveRoot_spec ht
  obtain ⟨α, hα', hd', he⟩ : ∃ α, IsRoot M α ∧ 0 < eulerForm M l (nullVector M) α ∧
      reflectionOf M α = t := by
    rcases hd.lt_or_gt with h | h
    · exact ⟨_, hα.neg, by simpa using h,
        ((reflectionOf_eq_iff hα.neg hα).2 (Or.inr (neg_neg _).symm)).trans hrefl⟩
    · exact ⟨_, hα, h, hrefl⟩
  obtain ⟨m, s, hs⟩ := exists_orbitRoot_eq hM hl hmem hα' hd'
  exact ⟨m, s, by rw [← he, ← hs, orbitRoot, windowReflection,
    reflectionOf_titsRepresentation (isRoot_projectiveRoot M l s)]⟩

include hM hl hmem in
/-- A reflection with a root of nonzero defect lies below the Coxeter element. -/
theorem isReflectionBelow_of_defect_ne_zero {t : M.Group}
    (ht : M.toCoxeterSystem.IsReflection t)
    (hd : eulerForm M l (nullVector M) (positiveRoot M t) ≠ 0) :
    IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) t := by
  obtain ⟨m, s, rfl⟩ := exists_zpow_conj_windowReflection hM hl hmem ht hd
  have h := (isReflectionBelow_windowReflection hl hmem
    (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) s).conj
    (M.toCoxeterSystem.wordProd l ^ m)
  rwa [show M.toCoxeterSystem.wordProd l ^ m * M.toCoxeterSystem.wordProd l *
    (M.toCoxeterSystem.wordProd l ^ m)⁻¹ = M.toCoxeterSystem.wordProd l by group] at h

include hM hl hmem in
/-- An element whose complement has a root of nonzero defect is carried below the product of all
letters but one by a power of the Coxeter element. -/
theorem exists_conj_mem_belowParabolic {a : M.Group}
    (ha : a ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    (hv : ¬ intervalSpace M (a⁻¹ * M.toCoxeterSystem.wordProd l) ≤
      LinearMap.ker (eulerForm M l (nullVector M))) :
    ∃ (k : ℤ) (s : B), M.toCoxeterSystem.wordProd l ^ k * a *
      (M.toCoxeterSystem.wordProd l ^ k)⁻¹ ∈ belowParabolic M l {s}ᶜ := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  set c := M.toCoxeterSystem.wordProd l with hc
  obtain ⟨L, hL⟩ := exists_isReducedFactorization M.toCoxeterSystem (a⁻¹ * c)
  obtain ⟨t, ht, htd⟩ : ∃ t ∈ L, eulerForm M l (nullVector M) (positiveRoot M t) ≠ 0 := by
    by_contra h
    push Not at h
    refine hv ?_
    rw [hL.intervalSpace_eq hl hmem hker (complement_mem_reflectionInterval ha), span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  obtain ⟨m, s, hms⟩ := exists_zpow_conj_windowReflection hM hl hmem (hL.isReflection t ht) htd
  refine ⟨-(m + 1), s, ?_⟩
  have h := ((hL.isReflectionBelow ht).conj c).conj (c ^ (-(m + 1)))
  rw [← hms] at h
  have h1 : c ^ (-(m + 1)) * (c * (c ^ m * windowReflection M l s * (c ^ m)⁻¹) * c⁻¹) *
      (c ^ (-(m + 1)))⁻¹ = windowReflection M l s := by group
  have h2 : c ^ (-(m + 1)) * (c * (a⁻¹ * c) * c⁻¹) * (c ^ (-(m + 1)))⁻¹ =
      c * (c ^ (-(m + 1)) * a * (c ^ (-(m + 1)))⁻¹)⁻¹ := by group
  rw [h1, h2] at h
  change _ + _ = _
  rw [show parabolicCoxeter M l {s}ᶜ = M.toCoxeterSystem.wordProd (l.erase s) by
    rw [parabolicCoxeter, hl.erase_eq_filter s]
    exact congrArg _ (List.filter_congr fun b _ => by by_cases h : b = s <;> simp [h])]
  exact (le_wordProd_erase_iff hl hmem hker (zpow_conj_mem_reflectionInterval ha _) s).2 h

end GarsideBaxter
