/-
Two families of curves and their conjugates: tangent vectors and corner angles.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct

/-!
# Conjugate families of curves

An antiholomorphic homeomorphism that exchanges two families of curves, in any order inside
the families, carries tangent vectors to tangent vectors and keeps the corner angles at the
common points of the tori: it reverses both the orientation and the order of the two families.

## Main results

* `HeegaardFloer.Conjugation.IsConjugateCurves`: the hypothesis on the families.
* `HeegaardFloer.Conjugation.isCornerAngle_symHomeomorph`: the corner angles agree.
-/

open Set Topology SymmetricProductSpace Filter
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d : ℕ}

/-- The families `a'`, `b'` are the images, each in some order, of `b` and `a` under the
antiholomorphic homeomorphism `h`; the curves of each of `a`, `b` are closed and disjoint. -/
structure IsConjugateCurves (h : S ≃ₜ S') (a b : Fin d → Set S) (a' b' : Fin d → Set S') :
    Prop where
  /-- The homeomorphism is antiholomorphic with injective differentials. -/
  anti : IsAntiBiholomorphic h
  /-- The first new family consists of the images of the second family. -/
  lower : ∃ σ : Equiv.Perm (Fin d), ∀ k, a' k = h '' b (σ k)
  /-- The second new family consists of the images of the first family. -/
  upper : ∃ σ : Equiv.Perm (Fin d), ∀ k, b' k = h '' a (σ k)
  /-- The curves of the first family are closed. -/
  isClosed_lower : ∀ k, IsClosed (a k)
  /-- The curves of the second family are closed. -/
  isClosed_upper : ∀ k, IsClosed (b k)
  /-- The curves of the first family are disjoint. -/
  disjoint_lower : Pairwise fun i j => Disjoint (a i) (a j)
  /-- The curves of the second family are disjoint. -/
  disjoint_upper : Pairwise fun i j => Disjoint (b i) (b j)

variable {h : S ≃ₜ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}

/-- Conjugation of families of curves is symmetric. -/
theorem IsConjugateCurves.symm [RiemannSurface S] [RiemannSurface S']
    (H : IsConjugateCurves h a b a' b') : IsConjugateCurves h.symm a' b' a b := by
  obtain ⟨σ, hσ⟩ := H.lower
  obtain ⟨τ, hτ⟩ := H.upper
  refine ⟨H.anti.symm, ⟨τ.symm, fun k => ?_⟩, ⟨σ.symm, fun k => ?_⟩, fun k => ?_, fun k => ?_,
    fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [hτ, τ.apply_symm_apply, ← image_comp]
    simp
  · rw [hσ, σ.apply_symm_apply, ← image_comp]
    simp
  · rw [hσ]
    exact h.isClosed_image.2 (H.isClosed_upper _)
  · rw [hτ]
    exact h.isClosed_image.2 (H.isClosed_lower _)
  · show Disjoint (a' i) (a' j)
    rw [hσ, hσ]
    exact (disjoint_image_iff h.injective).2 (H.disjoint_upper (σ.injective.ne hij))
  · show Disjoint (b' i) (b' j)
    rw [hτ, hτ]
    exact (disjoint_image_iff h.injective).2 (H.disjoint_lower (τ.injective.ne hij))

/-- Tangent vectors of a set are carried to tangent vectors of its image. -/
theorem isTangentVector_image (hh : IsAntiholomorphic h) {A : Set S} {p : S} {τ : ℂ}
    (hτ : IsTangentVector A p τ) :
    IsTangentVector (h '' A) (h p) (surfaceDeriv h p τ) := by
  obtain ⟨γ, h0, hA, hc, hd⟩ := hτ
  refine ⟨fun t => h (γ t), congrArg h h0, fun t => ⟨_, hA t, rfl⟩,
    h.continuous.continuousAt.comp hc, ?_⟩
  have h1 : HasFDerivWithinAt (chartAt ℂ (h p) ∘ h ∘ (chartAt ℂ p).symm) (surfaceDeriv h p)
      (Set.range 𝓘(ℝ, ℂ)) (chartAt ℂ p p) :=
    ((hh.1 p).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [ModelWithCorners.Boundaryless.range_eq_univ] at h1
  have h2 := (hasFDerivWithinAt_univ.1 h1).comp_hasDerivAt_of_eq (0 : ℝ) hd (by rw [h0])
  refine h2.congr_of_eventuallyEq ?_
  have hsrc : γ 0 ∈ (chartAt ℂ p).source := by
    rw [h0]
    exact mem_chart_source ℂ p
  filter_upwards [hc.preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds hsrc)] with t ht
  simp [(chartAt ℂ p).left_inv ht]

omit [TopologicalSpace S'] [ChartedSpace ℂ S'] in
/-- A tangent vector of a subset is one of the set. -/
theorem isTangentVector_mono {A B : Set S} (hAB : A ⊆ B) {p : S} {τ : ℂ}
    (hτ : IsTangentVector A p τ) : IsTangentVector B p τ :=
  let ⟨γ, h0, hA, hc, hd⟩ := hτ
  ⟨γ, h0, fun t => hAB (hA t), hc, hd⟩

omit [TopologicalSpace S'] [ChartedSpace ℂ S'] in
/-- A tangent vector of a union of disjoint closed curves at a point of one of them is a tangent
vector of that curve. -/
theorem isTangentVector_of_iUnion (hcl : ∀ j, IsClosed (b j))
    (hdisj : Pairwise fun i j => Disjoint (b i) (b j)) {j : Fin d} {p : S} {τ : ℂ} (hp : p ∈ b j)
    (hτ : IsTangentVector (⋃ i, b i) p τ) : IsTangentVector (b j) p τ := by
  classical
  obtain ⟨γ, h0, hA, hc, hd⟩ := hτ
  have hU : (⋃ i : {i // i ≠ j}, b i.1)ᶜ ∈ 𝓝 p :=
    (isClosed_iUnion_of_finite fun i : {i // i ≠ j} => hcl i.1).isOpen_compl.mem_nhds fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (hdisj i.2) hi hp
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ b j := by
    filter_upwards [hc.preimage_mem_nhds (h0.symm ▸ hU)] with t ht
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hA t)
    by_cases hij : i = j
    · exact hij ▸ hi
    · exact absurd (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩) ht
  have heq : (fun t => if γ t ∈ b j then γ t else p) =ᶠ[𝓝 (0 : ℝ)] γ :=
    hev.mono fun t ht => if_pos ht
  refine ⟨fun t => if γ t ∈ b j then γ t else p, ?_, fun t => ?_, hc.congr heq.symm,
    hd.congr_of_eventuallyEq (heq.mono fun t ht => congrArg (chartAt ℂ p) ht)⟩
  · simp [h0]
  · beta_reduce
    split_ifs with ht
    exacts [ht, hp]

/-- An antilinear map reverses the angle of two lines and exchanges them. -/
theorem lineAngle_conj_mul {c u v : ℂ} (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    lineAngle (conj v * c) (conj u * c) = lineAngle u v := by
  have hu' : conj u ≠ 0 := by simpa using hu
  have hv' : conj v ≠ 0 := by simpa using hv
  have hpos : 0 < Complex.normSq (v / u) := Complex.normSq_pos.2 (div_ne_zero hv hu)
  have hratio : conj u * c / (conj v * c) = ((Complex.normSq (v / u))⁻¹ : ℝ) * (v / u) := by
    rw [Complex.normSq_div, inv_div, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self]
    field_simp
  have hinv : 0 < (Complex.normSq (v / u))⁻¹ := inv_pos.2 hpos
  unfold lineAngle
  rw [hratio, Complex.im_ofReal_mul, ← mul_neg]
  simp only [mul_pos_iff_of_pos_left hinv, Complex.arg_real_mul _ hinv]

/-- **The corner angle at a common point of the tori is the corner angle at its image.** -/
theorem isCornerAngle_symHomeomorph (H : IsConjugateCurves h a b a' b')
    {x : SymmetricProductSpace S d} (hx : x ∈ torus b) {Θ : ℝ}
    (hΘ : IsCornerAngle SymmetricProductSpace.mk a b x Θ) :
    IsCornerAngle SymmetricProductSpace.mk a' b' (symHomeomorph h d x) Θ := by
  obtain ⟨p, ta, tb, hp, hk, rfl⟩ := hΘ
  obtain ⟨σ, hσ⟩ := H.lower
  obtain ⟨τ, hτ⟩ := H.upper
  obtain ⟨r, hr, hrx⟩ := hx
  obtain ⟨π, rfl⟩ := (mk_eq_mk_iff p r).1 (hp.trans hrx.symm)
  set e : Equiv.Perm (Fin d) := σ.trans π with he
  refine ⟨fun k => h (p (e k)), fun k => surfaceDeriv h (p (e k)) (tb (e k)),
    fun k => surfaceDeriv h (p (e k)) (ta (e k)), ?_, fun k => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hp, symHomeomorph_mk]
    exact mk_comp_perm (h ∘ p) e
  · rw [hσ]
    exact ⟨_, hr (σ k), rfl⟩
  · rw [hσ]
    exact isTangentVector_image H.anti.apply
      (isTangentVector_of_iUnion H.isClosed_upper H.disjoint_upper (hr (σ k)) (hk (e k)).2.2.2.1)
  · exact fun h0 => (hk (e k)).2.2.2.2
      (H.anti.injective_mfderiv _ (h0.trans (map_zero _).symm))
  · refine isTangentVector_mono (fun y hy => ?_)
      (isTangentVector_image H.anti.apply (hk (e k)).2.1)
    refine mem_iUnion.2 ⟨τ.symm (e k), ?_⟩
    rwa [hτ, τ.apply_symm_apply]
  · exact fun h0 => (hk (e k)).2.2.1
      (H.anti.injective_mfderiv _ (h0.trans (map_zero _).symm))
  · refine (Equiv.sum_comp e fun k => lineAngle (ta k) (tb k)).symm.trans
      (Finset.sum_congr rfl fun k _ => ?_)
    beta_reduce
    rw [mfderiv_apply_eq H.anti.apply _ (tb (e k)), mfderiv_apply_eq H.anti.apply _ (ta (e k))]
    exact (lineAngle_conj_mul (fun h0 => one_ne_zero (α := ℂ)
      (H.anti.injective_mfderiv (p (e k)) (h0.trans (map_zero _).symm)))
      (hk (e k)).2.2.1 (hk (e k)).2.2.2.2).symm

end Conjugation
end HeegaardFloer
