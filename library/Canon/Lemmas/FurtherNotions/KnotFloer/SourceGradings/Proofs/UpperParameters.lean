/-
The zero surgery of a marked diagram does not depend on the parameters of the upper circles.
-/
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Reparametrisation
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Basic

/-!
# The parameters of the upper circles

The upper circles of a marked diagram enter into the zero surgery on its knot as sets: another
parameter, also one in the other direction, changes nothing.

## Main results

* `FurtherNotions.KnotFloer.isAttachingFamily_of_range_eq`, `isTransversePair_of_range_eq`: families.
* `FurtherNotions.KnotFloer.isTwoHandleTriple_of_range_eq`: triples of two-handles.
* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple.of_range_eq`: the circles of zero surgery.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function HeegaardFloer FloerAnalysis Manifold3
open FloerTheory.MirrorDegree (exists_sign_velocity crossingSign_ne_zero_of_range_eq)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
  {a b b' c : Fin d → Circle → S} {w z : S}
  (hb' : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' k))
  (hr : ∀ k, range (b' k) = range (b k))

include hb' hr

/-- Attaching circles stay such with other parameters. -/
theorem isAttachingFamily_of_range_eq (h : IsAttachingFamily b w) : IsAttachingFamily b' w := by
  have hs : circleSet b' = circleSet b := iUnion_congr hr
  refine ⟨hb', fun i j hij => ?_, hs ▸ h.2.2.1, hs ▸ h.2.2.2⟩
  simpa only [onFun, comp_apply, hr] using h.2.1 hij

/-- Circles transverse to a family are so with other parameters of the family. -/
theorem isTransversePair_of_range_eq
    (hb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k)) (h : IsTransversePair a b) :
    IsTransversePair a b' := fun i j s t e => by
  rw [← neg_ne_zero, ← Reflection.crossingSign_swap]
  refine crossingSign_ne_zero_of_range_eq (hb j) (hb' j) (hr j) (fun t u e => ?_) e.symm
  rw [Reflection.crossingSign_swap, neg_ne_zero]
  exact h i j u t e.symm

/-- **A triple of two-handles stays one** when its second family gets other parameters. -/
theorem isTwoHandleTriple_of_range_eq (h : IsTwoHandleTriple a b c w n) :
    IsTwoHandleTriple a b' c w n := by
  obtain ⟨⟨hS, ha, hb, hc, hab, hac, hbc, habc⟩, σ, L, hL, hdis, hone, htwo⟩ := h
  have hs : circleSet b' = circleSet b := iUnion_congr hr
  refine ⟨⟨hS, ha, isAttachingFamily_of_range_eq hb' hr hb, hc,
    isTransversePair_of_range_eq hb' hr hb.1 hab, hac,
    fun i j s t e => crossingSign_ne_zero_of_range_eq (hb.1 i) (hb' i) (hr i) (hbc i j) e,
    hs ▸ habc⟩,
    σ, L, hL, fun i j hj => hr i ▸ hdis i j hj, fun i hi => hr i ▸ hone i hi, fun i hi => ?_⟩
  obtain ⟨h2, F, hF, hF0, hinj, hrange, hoff⟩ := htwo i hi
  have hmem : ∀ u, b' i u ∈ range (b i) := fun u => hr i ▸ mem_range_self u
  have hmem' : ∀ u, b i u ∈ range (b' i) := fun u => hr i ▸ mem_range_self u
  set φ : Circle → Circle := fun u => (hb.1 i).isEmbedding.toHomeomorph.symm ⟨b' i u, hmem u⟩
  have hφ : ∀ u, b i (φ u) = b' i u := fun u =>
    congrArg Subtype.val ((hb.1 i).isEmbedding.toHomeomorph.apply_symm_apply ⟨b' i u, hmem u⟩)
  have hφc : Continuous φ := (hb.1 i).isEmbedding.toHomeomorph.symm.continuous.comp
    ((hb' i).isEmbedding.continuous.subtype_mk _)
  have hφi : Injective φ := fun u v e => (hb' i).isEmbedding.injective (by rw [← hφ, e, hφ])
  have hφs : Surjective φ := fun u => by
    obtain ⟨v, hv⟩ := hmem' u
    exact ⟨v, (hb.1 i).isEmbedding.injective ((hφ v).trans hv)⟩
  refine ⟨hr i ▸ h2, fun p => F (p.1, φ p.2), hF.comp (by fun_prop), fun u => (hF0 _).trans (hφ u),
    hinj.comp hφi, (hφs.range_comp fun u => F (1, u)).trans hrange, fun p => ?_⟩
  simpa only [otherCircles, hr] using hoff (p.1, φ p.2)

/-- **The circles of zero surgery** do not depend on the parameters of the upper circles. -/
theorem IsZeroSurgeryTriple.of_range_eq [Nonempty S] {i j : Fin d} {P : S → ℤ}
    (h : IsZeroSurgeryTriple a b c w z i j P) : IsZeroSurgeryTriple a b' c w z i j P := by
  have hs : circleSet b' = circleSet b := iUnion_congr hr
  have hr' : range ∘ b' = range ∘ b := funext hr
  obtain ⟨s, t, m, hst, hinter, hm, hside⟩ := h.crosses
  obtain ⟨ε, hε, hv⟩ := exists_sign_velocity (hb' i) (h.isTwoHandleTriple.1.1.2.2.1.1 i) (hr i).symm
  obtain ⟨s', r, hs', hrs, hvs⟩ := hv s
  obtain ⟨m', q, hm', hqs, hvm⟩ := hv m
  refine ⟨h.isTwoHandleTriple.imp (isTwoHandleTriple_of_range_eq hb' hr)
    (isTwoHandleTriple_of_range_eq hb' hr), hr' ▸ h.isTorsion,
    ⟨s', t, m', hs'.symm.trans hst, ?_, hm' ▸ hm, ?_⟩, h.isPeriodicDomain, h.hasCircleJump⟩
  · rw [hr, hinter, hs']
  · have hq : q ≠ 0 := fun h0 => hε (by rw [← hqs, h0, sign_zero])
    have hbes : ∀ y : ℝ, besideCurve (b i) m y = besideCurve (b' i) m' (y * q) := fun y => by
      rw [besideCurve, besideCurve, hvm, hm', Complex.ofReal_mul, mul_left_comm Complex.I, mul_assoc]
    have hsign : crossingSign (b i) (c j) s t = ε * crossingSign (b' i) (c j) s' t := by
      simp only [crossingSign]
      rw [hvs, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, sign_mul, hrs,
        SignType.coe_mul]
    have ht : Tendsto (fun x : ℝ => x * |q|⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_pos hx (inv_pos.2 (abs_pos.2 hq))
    rw [offTriple, hs, ← offTriple]
    filter_upwards [ht.eventually hside] with x hx
    have e : crossingSign (b i) (c j) s t * (x * |q|⁻¹) * q = crossingSign (b' i) (c j) s' t * x := by
      have h1 : |q|⁻¹ * q = ((ε : ℤ) : ℝ) := by
        rw [SignType.intCast_cast, ← hqs, inv_mul_eq_iff_eq_mul₀ (abs_ne_zero.2 hq), mul_comm,
          sign_mul_abs]
      have h2 : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
        revert hε
        cases ε <;> simp
      rw [hsign, Int.cast_mul]
      linear_combination ((ε : ℤ) * crossingSign (b' i) (c j) s' t * x : ℝ) * h1 +
        (crossingSign (b' i) (c j) s' t * x : ℝ) * h2
    rwa [hbes, hbes, neg_mul, e] at hx

end FurtherNotions.KnotFloer

end
