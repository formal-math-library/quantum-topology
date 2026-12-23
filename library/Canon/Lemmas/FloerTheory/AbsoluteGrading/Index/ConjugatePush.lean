/-
Pushes conjugated by a diffeomorphism of a compact surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedPush
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedValue
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SmallPush

/-!
# Conjugated pushes

On a compact surface the conjugate of a push by a diffeomorphism is a push along the image of the
field by the derivative, and it keeps the images of sets apart as the push keeps the sets.

## Main results

* `FloerTheory.AbsoluteGrading.exists_conjugatePush`: the push.
* `FloerTheory.AbsoluteGrading.pushApart_conjugate`: the separation.
* `FloerTheory.AbsoluteGrading.IsSystemData.conjugate`, `FloerTheory.AbsoluteGrading.IsTether.conjugate`:
  data on the moved systems against the same section.

## Main definitions

* `FloerTheory.AbsoluteGrading.IndexData.conjugate`: the data with the conjugate push.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.TransverseField FloerAnalysis.IND HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {Φ : ℝ → S → S} {V : S → ℂ}

omit [RiemannSurface S] [CompactSpace S] in
/-- The field of a push is continuous. -/
theorem isContinuousField_of_isPush (hΦ : IsPush Φ V) : IsContinuousField V := fun φ hφ => by
  obtain ⟨W, H, -, h0, -, hH, -, hval⟩ := hΦ.exists_quotient φ hφ
  refine (hH.comp (f := fun p : S => ((0 : ℝ), p))
    (continuous_const.prodMk continuous_id).continuousOn fun p hp => h0 p hp).congr fun p hp => ?_
  exact (hval p hp).symm

/-- **The conjugate of a push is a push.** -/
theorem exists_conjugatePush (f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (hΦ : IsPush Φ V) :
    ∃ V', IsPush (fun t q => f (Φ t (f.symm q))) V' ∧
      ∀ p, V' (f p) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) (V p) := by
  obtain ⟨Φ', V', hΦ', ⟨ε, hε, hagree⟩, hV'⟩ := exists_carriedPush
    f.toHomeomorph.toOpenPartialHomeomorph (f.contMDiff.of_le (by simp)).contMDiffOn hΦ
    isCompact_univ (subset_univ _)
  refine ⟨V', ⟨f.continuous.comp (hΦ.continuous.comp
      (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd))),
    fun q => by simp [hΦ.apply_zero], fun ψ hψ => ?_⟩, fun p => hV' p (mem_univ p)⟩
  obtain ⟨W, H, hW, h0, hsrc, hH, hquot, hval⟩ := hΦ'.exists_quotient ψ hψ
  have e : ∀ t q, |t| < ε → Φ' t q = f (Φ t (f.symm q)) := fun t q ht => by
    obtain ⟨-, h⟩ := hagree t ht.le (f.symm q) (mem_univ _)
    rwa [show f.toHomeomorph.toOpenPartialHomeomorph (f.symm q) = q from f.apply_symm_apply q] at h
  refine ⟨W ∩ {x | |x.1| < ε}, H, hW.inter (isOpen_lt continuous_fst.abs continuous_const),
    fun p hp => ⟨h0 p hp, by simpa using hε⟩, fun x hx => ?_, hH.mono inter_subset_left,
    fun x hx => ?_, hval⟩
  · rw [← e _ _ hx.2]
    exact hsrc x hx.1
  · rw [← e _ _ hx.2]
    exact hquot x hx.1

omit [RiemannSurface S] [CompactSpace S] [RiemannSurface T] in
/-- **The conjugate keeps images apart.** -/
theorem pushApart_conjugate (f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) {A B : Set S} {A' B' : Set T} {s : ℝ}
    (h : PushApart Φ A B s) (hA : A' ⊆ f '' A) (hB : B' ⊆ f '' B) :
    PushApart (fun t q => f (Φ t (f.symm q))) A' B' s := by
  intro t t' ht ht' hts h0 p hp q hq
  obtain ⟨a, ha, rfl⟩ := hA hp
  obtain ⟨b, hb, rfl⟩ := hB hq
  simp only [f.symm_apply_apply]
  exact fun e => h t t' ht ht' hts h0 a ha b hb (f.injective e)

variable {U : Type*} [TopologicalSpace U] [ChartedSpace ℂ U] {d : ℕ} {I : IndexData U} {W : Set U}
  {z : U} {g : Fin d → Circle → U}

/-- The push and the field conjugated, the section kept. -/
def IndexData.conjugate (f : U ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ U) (I : IndexData U) : IndexData U :=
  ⟨fun t q => f (I.push t (f.symm q)), I.time,
    fun q => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm q) : ℂ →L[ℝ] ℂ) (I.field (f.symm q)),
    I.sect, I.zeros, I.sign⟩

/-- The conjugated field at a moved point. -/
theorem IndexData.conjugate_field (f : U ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ U) (I : IndexData U) (p : U) :
    (I.conjugate f).field (f p) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) (I.field p) := by
  show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm (f p)) : ℂ →L[ℝ] ℂ) (I.field (f.symm (f p))) = _
  rw [f.symm_apply_apply]

variable [RiemannSurface U] (f : U ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ U)

/-- The conjugate data. -/
theorem IsIndexData.conjugate [CompactSpace U] (hI : IsIndexData I W z) :
    IsIndexData (I.conjugate f) (f '' W) (f z) := by
  obtain ⟨V', hV', hval⟩ := exists_conjugatePush f hI.push
  have e : V' = (I.conjugate f).field := funext fun q => by
    rw [← f.apply_symm_apply q, hval, IndexData.conjugate_field]
  exact ⟨e ▸ hV', isContinuousField_of_isPush (e ▸ hV'), hI.ne_zero, hI.sect, hI.zero_iff, hI.sign,
    mem_image_of_mem f hI.basepoint_mem⟩

omit [RiemannSurface U] in
/-- **A moved system** with the conjugate data, where the section has no zero on it. -/
theorem IsSystemData.conjugate (hf : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ).det)
    (hg : IsSystemData I W z g) (hG : IsCurveFamily fun k => f ∘ g k)
    (hσ : ∀ k t, I.sect (f (g k t)) ≠ 0) :
    IsSystemData (I.conjugate f) (f '' W) (f z) fun k => f ∘ g k := by
  have hU : ⋃ k, range (f ∘ g k) = f '' ⋃ k, range (g k) := by
    simp only [image_iUnion, range_comp]
  refine ⟨hG, fun k t => ?_, hσ, ?_, ?_, ?_⟩
  · rw [velocity_map (hg.family.contMDiff k) (f.mdifferentiable (by simp) _), Function.comp_apply,
      IndexData.conjugate_field]
    exact mul_pos (by norm_num) (lt_of_lt_of_eq
      (mul_pos (hf _) (by simpa only [one_mul] using hg.pointsTo k t))
      (MOV.im_conj_mul_apply _ _ _).symm)
  · rw [hU]
    rintro ⟨p, hp, e⟩
    exact hg.basepoint_notMem (f.injective e ▸ hp)
  · rw [hU]
    exact pushApart_conjugate f hg.self subset_rfl subset_rfl
  · rw [hU]
    exact pushApart_conjugate f hg.points subset_rfl subset_rfl

omit [RiemannSurface U] in
/-- **A moved tether** with the conjugate data. -/
theorem IsTether.conjugate {τ : Tether U d} (hτ : IsTether I.push I.time W g z τ) :
    IsTether (I.conjugate f).push (I.conjugate f).time (f '' W) (fun k => f ∘ g k) (f z)
      (τ.map f) := by
  classical
  refine ⟨fun h => ?_, fun γ hγ => ?_, fun k => mem_image_of_mem f (hτ.base_mem k)⟩
  · refine Eq.trans ?_ (hτ.boundary fun p => h (f p))
    rw [Tether.map, chainBoundary, chainBoundary, Finsupp.linearCombination_mapDomain]
    rfl
  · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hγ)
    have hp := hτ.pushable δ hδ
    exact ⟨f.continuous.comp hp.continuous, mem_image_of_mem f hp.start_mem,
      mem_image_of_mem f hp.end_mem,
      pushApart_conjugate f hp.apart subset_rfl (range_comp f δ).subset⟩

end FloerTheory.AbsoluteGrading

end
