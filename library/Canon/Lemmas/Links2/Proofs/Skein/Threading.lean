/-
The two notions of threading a polynomial along a framed link agree.
-/
import Canon.Bridge.Proofs.Export.Skein.SpaceThreading
import Canon.Lemmas.Links2.Proofs.Skein.WithBoundary
import Canon.Skein.Threading

/-!
# Threading a polynomial along a framed link

A framed link is given by its components with a framing field, or by parametrised bands in the
interior. In an oriented three-manifold, with or without boundary and corners, a skein threads a
polynomial along the framed link of the cores of some bands exactly if the comparison of skein
modules sends it to the element threaded along the bands. Without boundary every framed link has
bands whose cores it is.

## Main results

* `Published2.Links.Skein.exists_isBandFamily_longitude`: bands of a framed link.
* `Published2.Links.Skein.isThreading_iff_moduleEquiv_eq_thread`: the two threadings agree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless]

/-- The components of a framed link, with their framing, are the middle curves of the bands of
some family, with the derivative across the band. -/
theorem exists_isBandFamily_longitude (K : Canon.FramedLink I M) :
    ∃ b : Fin K.numComponents → ℝ × ℝ → M, IsBandFamily I b ∧
      ∀ c t, K.band c t = Canon.bandLongitude I (b c) 0 t := by
  obtain ⟨e, δ, hδ, he, hd, hK⟩ := K.exists_bands
  -- the height `s` is squeezed into the band
  let φ : ℝ → ℝ := fun s => δ * s / √(δ ^ 2 + s ^ 2)
  have hpos : ∀ s : ℝ, 0 < δ ^ 2 + s ^ 2 := fun s => by positivity
  have hφs : ContDiff ℝ ∞ φ :=
    (contDiff_const.mul contDiff_id).div
      ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => (hpos s).ne')
      fun s => (Real.sqrt_pos.2 (hpos s)).ne'
  have hφ' : ∀ s, HasDerivAt φ (δ ^ 3 / √(δ ^ 2 + s ^ 2) ^ 3) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => √(δ ^ 2 + s ^ 2)) (2 * s / (2 * √(δ ^ 2 + s ^ 2))) s := by
      have := ((hasDerivAt_pow 2 s).const_add (δ ^ 2)).sqrt (hpos s).ne'
      simpa using this
    have h2 := ((hasDerivAt_id s).const_mul δ).div h1 (Real.sqrt_pos.2 (hpos s)).ne'
    refine h2.congr_deriv ?_
    have h3 := Real.sqrt_pos.2 (hpos s)
    have h4 : √(δ ^ 2 + s ^ 2) ^ 2 = δ ^ 2 + s ^ 2 := Real.sq_sqrt (hpos s).le
    field_simp
    simp only [id]
    nlinarith [h4]
  have hlt : ∀ s, |φ s| < δ := fun s => by
    have h3 := Real.sqrt_pos.2 (hpos s)
    rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos h3, div_lt_iff₀ h3]
    refine mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt ?_) hδ
    rw [sq_abs]
    linarith [pow_pos hδ 2]
  have hinj : Function.Injective φ := by
    refine (strictMono_of_deriv_pos fun s => ?_).injective
    rw [(hφ' s).deriv]
    have h3 := Real.sqrt_pos.2 (hpos s)
    positivity
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hd0 : δ ^ 3 / √(δ ^ 2 + (0 : ℝ) ^ 2) ^ 3 = 1 := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hδ.le, div_self (by positivity)]
  let b : Fin K.numComponents → ℝ × ℝ → M := fun c p => e c (p.1, φ p.2)
  have hb : ∀ c t s, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (b c) (t, s)
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (e c) (t, φ s)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((δ ^ 3 / √(δ ^ 2 + s ^ 2) ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ))) := fun c t s => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.1, φ p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((δ ^ 3 / √(δ ^ 2 + s ^ 2) ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, s) :=
      hasFDerivAt_fst.prodMk (HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.2) (t, s)
        (hφ' s) hasFDerivAt_snd)
    exact (((he c).smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp (t, s) h1.hasMFDerivAt
  refine ⟨b, ⟨fun c => (he c).smooth.comp
      (contDiff_fst.prodMk (hφs.comp contDiff_snd)).contMDiff,
    fun c t s => (he c).periodic (φ s) t, fun c t s _ => ?_, fun c c' t s t' s' _ _ h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩, fun c t => ?_⟩
  · rw [(hb c t s).mfderiv]
    refine ((he c).immersion t (φ s) (hlt s).le).comp fun x y hxy => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    have h3 := Real.sqrt_pos.2 (hpos s)
    exact Prod.ext h1 (mul_left_cancel₀ (by positivity) h2)
  · obtain rfl := hd c c' t t' (φ s) (φ s') (hlt s).le (hlt s').le h
    obtain ⟨h1, h2⟩ := (he c).injective t t' (φ s) (φ s') (hlt s).le (hlt s').le h
    exact ⟨rfl, hinj h1, h2⟩
  · have key : Canon.bandLongitude I (b c) 0 t = Canon.bandLongitude I (e c) (φ 0) t := by
      refine congrArg (Bundle.TotalSpace.mk (e c (t, φ 0))) ?_
      rw [(hb c t 0).mfderiv, hd0]
      exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I (e c) (t, φ 0)) (Prod.ext rfl (one_smul ℝ _))
    rw [hK c t, key, hφ0]

omit [I.Boundaryless] in
/-- **The two threadings of a polynomial along a framed link agree**, in every oriented
three-manifold, with or without boundary and corners: whatever the bands `b` whose middle curves are
the components of `K`, framed across the band, a skein threads `P` along `K` if and only if the
comparison of skein modules sends it to the element threaded along the bands. -/
theorem isThreading_iff_moduleEquiv_eq_thread [FiniteDimensional ℝ E]
    [SecondCountableTopology M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {R : Type*} [CommRing R] (A : Rˣ) (P : Polynomial R) (K : Canon.FramedLink I M)
    {b : Fin K.numComponents → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hK : ∀ c t, K.band c t = Canon.bandLongitude I (b c) 0 t)
    (x : Canon.SkeinModule o.toOther R A) :
    Canon.SkeinModule.IsThreading o.toOther A P K x ↔
      SkeinBoundary.moduleEquiv o hE R A x = thread o A P b := by
  have e : K = Canon.bandCoreLink hb := by
    obtain ⟨n, B, hB⟩ := K
    congr
    exact funext fun c => funext fun t => hK c t
  have h : ∀ K', K' = Canon.bandCoreLink hb →
      (Canon.SkeinModule.IsThreading o.toOther A P K' x ↔
        SkeinBoundary.moduleEquiv o hE R A x = thread o A P b) := by
    rintro _ rfl
    choose C hC hCl hCi using Export.exists_isParallelCopies_linkClass_cable hb
    have hsum : SkeinBoundary.moduleEquiv o hE R A (∑ i ∈ Fintype.piFinset fun _ => P.support,
        (∏ c, P.coeff (i c)) • Canon.SkeinModule.mk o.toOther R A (C i)) = thread o A P b := by
      rw [map_sum, thread, threadFamily]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, SkeinBoundary.moduleEquiv_mk o hE R A (hCi i) (hCl i)]
    rw [← hsum, EmbeddingLike.apply_eq_iff_eq]
    refine ⟨?_, fun hx => ⟨C, hC, hx⟩⟩
    rintro ⟨L, hL, rfl⟩
    exact Finset.sum_congr rfl fun i _ => congrArg _
      (Canon.SkeinModule.mk_eq_mk_of_isIsotopic ((hL i).isIsotopic (hC i)))
  exact h K e

end Published2.Links.Skein
