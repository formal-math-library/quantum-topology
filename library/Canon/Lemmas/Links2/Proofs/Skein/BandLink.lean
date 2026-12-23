import Canon.Lemmas.Diagram.MarkedShadow.Reorient
import Canon.Lemmas.Links2.Proofs.Skein.InwardBand
import Canon.Lemmas.Skein.MarkedReidemeister.Unique
import Canon.Skein.HalfFramed

/-!
# Links of annuli and Möbius bands: curves with vectors, and sets of bands

The proofs describe a link of annuli and Möbius bands by its cores, with vectors across the bands
(`Canon.BandLink`), the library by the union of the bands (`Skein.HalfSkeinModule.Link`), which lies
in the interior. In an oriented three-manifold, with or without boundary, both have the same isotopy
classes.

## Main results

* `Published2.Links.BandLink.isIsotopic_coreLink_iff`: the cores of two families of bands are
  isotopic exactly when the unions of the bands are ambient isotopic.
* `Published2.Links.BandLink.exists_isIsotopic_coreLink`: every link of the proofs is isotopic to
  the cores of a family of bands.
* `Published2.Links.BandLink.exists_linkClass`: the bijection between the isotopy classes.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.BandLink

open Canon (IsBandFamily negVector)
open Skein (IsTwistedBandFamily IsTwistedBandGerm AmbientIsotopic ThinCarries bandSet)
open Skein.HalfSkeinModule (Link LinkClass)
open Diagram.PlaneDiagram (flipParam)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

omit [T2Space M] in
/-- A link of the proofs with the cores and vectors of germs of bands. -/
theorem coreLink_eq_mk (hb : IsTwistedBandGerm I b) {β : Fin n → ℝ → TangentBundle I M}
    (hβ : IsBandFamily β)
    (h : ∀ i t, pushVector I (b i) (2 * Real.pi * t, 0) (0, 1) = β i t) :
    coreLink hb = ⟨n, β, hβ⟩ := by
  obtain rfl : _ = β := funext₂ h
  rfl

/-- Families of bands with ambient isotopic unions have isotopic cores. -/
theorem isIsotopic_coreLink_of_ambientIsotopic (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsTwistedBandFamily I b) (hb' : IsTwistedBandFamily I b')
    (h : AmbientIsotopic I (bandSet b) (bandSet b')) :
    (coreLink hb.isTwistedBandGerm).IsIsotopic (coreLink hb'.isTwistedBandGerm) := by
  obtain ⟨Φ, h1, h0, -, hT⟩ := h
  have s1 := isotopyStep_coreLink_of_family (G := fun u i q => (Φ (u, b i q)).2)
    (fun i => Skein.contMDiff_stage_comp (hb.1 i) Φ)
    fun u _ => (hb.stage Φ h1 u).isTwistedBandGerm
  have s2 := isotopyStep_coreLink_of_bandSet o hE (hb.stage Φ h1 1) hb' (by
    rw [← hT]
    ext x
    exact ⟨fun ⟨i, s, t, ht, hx⟩ => ⟨b i (s, t), ⟨i, s, t, ht, rfl⟩, hx⟩,
      fun ⟨_, ⟨i, s, t, ht, hy⟩, hx⟩ => ⟨i, s, t, ht, by rw [← hx, ← hy]⟩⟩)
  rw [coreLink_eq_mk _ (isBandFamily_core hb.isTwistedBandGerm) fun i t => by simp only [h0]] at s1
  exact .trans _ _ _ (.rel _ _ s1) (.rel _ _ s2)

/-- The core of a band with renumbered bands and reflected parameters. -/
theorem pushVector_flip (hb' : IsTwistedBandFamily I b') (i : Fin n') (r s : Bool) (t : ℝ) :
    pushVector I (fun q : ℝ × ℝ => b' i (flipParam r q.1, (if s then -1 else 1) * q.2))
        (2 * Real.pi * t, 0) (0, 1) =
      if s then negVector I (pushVector I (b' i) (2 * Real.pi * (if r then -t else t), 0) (0, 1))
      else pushVector I (b' i) (2 * Real.pi * (if r then -t else t), 0) (0, 1) := by
  have h1 : (fun q : ℝ × ℝ => b' i (flipParam r q.1, (if s then -1 else 1) * q.2)) =
      fun q : ℝ × ℝ => b' i ((if r then -1 else 1) * q.1, (if s then -1 else 1) * q.2) := by
    funext q
    cases r <;> simp [flipParam]
  rw [h1, pushVector_reflect (hb'.1 i), ← pushVector_neg]
  cases r <;> cases s <;> simp

omit [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] in
/-- Renumbering bands and reflecting their parameters does not change their union. -/
theorem bandSet_reflect (b' : Fin n' → ℝ × ℝ → M) (e : Fin n ≃ Fin n') (r s : Fin n → Bool) :
    bandSet (fun i (q : ℝ × ℝ) => b' (e i) (flipParam (r i) q.1, (if s i then -1 else 1) * q.2)) =
      bandSet b' := by
  rw [Skein.bandSet_flip (fun i (q : ℝ × ℝ) => b' (e i) (flipParam (r i) q.1, q.2))
    (ε := fun i => if s i then -1 else 1) fun i => by cases s i <;> simp]
  ext x
  refine ⟨fun ⟨i, s, t, ht, hx⟩ => ⟨e i, _, t, ht, hx⟩, ?_⟩
  rintro ⟨j, s, t, ht, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  refine ⟨i, flipParam (r i) s, t, ht, ?_⟩
  simp only [Diagram.PlaneDiagram.flipParam_involutive (r i) s]

variable [FiniteDimensional ℝ E]

/-- Families of bands with isotopic cores have ambient isotopic unions. -/
theorem ambientIsotopic_of_isotopyStep (hE : Module.finrank ℝ E = 3)
    (hb : IsTwistedBandFamily I b) (hb' : IsTwistedBandFamily I b')
    (h : (coreLink hb.isTwistedBandGerm).IsotopyStep (coreLink hb'.isTwistedBandGerm)) :
    AmbientIsotopic I (bandSet b) (bandSet b') := by
  obtain ⟨e, r, s, Φ, hs, hband, h0, h1⟩ : ∃ (e : Fin n ≃ Fin n') (r s : Fin n → Bool)
      (Φ : Fin n → ℝ × ℝ → TangentBundle I M), (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧
      (∀ u, IsBandFamily fun i t => Φ i (u, t)) ∧
      (∀ i t, Φ i (0, t) = pushVector I (b i) (2 * Real.pi * t, 0) (0, 1)) ∧
      ∀ i t, Φ i (1, t) = if s i then
        negVector I (pushVector I (b' (e i)) (2 * Real.pi * (if r i then -t else t), 0) (0, 1))
        else pushVector I (b' (e i)) (2 * Real.pi * (if r i then -t else t), 0) (0, 1) := h
  obtain ⟨V, g, hg, hint⟩ := exists_push hs fun u _ => hband u
  have hg1 := hg.contMDiff_apply 1
  obtain ⟨B, hBs, hB, hB0⟩ := exists_germ_family (fun i p => tangentMap I I (g 1) (Φ i p))
    (fun i => (hg1.contMDiff_tangentMap (by simp)).comp (hs i))
    (fun v _ => isBandFamily_tangentMap (hband v) hg1 (hg.injective 1) (hg.injective_mfderiv 1))
    hint
  let c : Fin n → ℝ × ℝ → M := fun i q =>
    b' (e i) (flipParam (r i) q.1, (if s i then -1 else 1) * q.2)
  have hc : IsTwistedBandFamily I c := ((hb'.comp_equiv e).flipParam r).flip
    (ε := fun i => if s i then -1 else 1) fun i => by cases s i <;> simp
  have s1 : ThinCarries I b (B 0) := (thinCarries_inward hE hg hb.isTwistedBandGerm).trans
    (thinCarries_of_pushVector_eq hE (isTwistedBandGerm_inward hg hb.isTwistedBandGerm 1) (hB 0)
      fun i t => by rw [hB0, Real.smoothTransition.zero, h0, tangentMap_pushVector hg1 (hb.1 i)])
  have s2 := s1.trans (Skein.thinCarries_of_germ_family hE hBs fun u _ => hB u)
  have s3 := (s2.trans (thinCarries_of_pushVector_eq hE (hB 1)
    (isTwistedBandGerm_inward hg hc.isTwistedBandGerm 1) fun i t => by
      rw [hB0, Real.smoothTransition.one, h1, tangentMap_pushVector hg1 (hc.1 i)]
      exact congrArg _ (pushVector_flip hb' (e i) (r i) (s i) t).symm)).trans
    (thinCarries_inward hE hg hc.isTwistedBandGerm).symm
  have himg : ∀ {m : ℕ} (c : Fin m → ℝ × ℝ → M),
      (fun x : Fin m × ℝ × ℝ => c x.1 x.2) '' {x | |x.2.2| ≤ 1} = bandSet c := fun c => by
    ext x
    exact ⟨fun ⟨⟨i, s, t⟩, ht, hx⟩ => ⟨i, s, t, ht, hx⟩, fun ⟨i, s, t, ht, hx⟩ =>
      ⟨⟨i, s, t⟩, ht, hx⟩⟩
  have s4 := (s3.isotopyCarries hE hb hc).ambientIsotopic
  rwa [himg, himg, bandSet_reflect b' e r s] at s4

/-- **Isotopy of links of annuli and Möbius bands.** In an oriented three-manifold the cores of two
families of bands, with the vectors across the bands, are isotopic exactly when the unions of the
bands are ambient isotopic. -/
theorem isIsotopic_coreLink_iff (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (hb : IsTwistedBandFamily I b) (hb' : IsTwistedBandFamily I b') :
    (coreLink hb.isTwistedBandGerm).IsIsotopic (coreLink hb'.isTwistedBandGerm) ↔
      AmbientIsotopic I (bandSet b) (bandSet b') :=
  ⟨fun h => ambientIsotopic_of_isotopyStep hE hb hb'
    (Canon.BandLink.isIsotopic_iff_isotopyStep.1 h),
    isIsotopic_coreLink_of_ambientIsotopic o hE hb hb'⟩

/-- **Every link of the proofs is a link of annuli and Möbius bands**, up to isotopy. -/
theorem exists_isIsotopic_coreLink (L : Canon.BandLink I M) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsTwistedBandFamily I b),
      L.IsIsotopic (coreLink hb.isTwistedBandGerm) := by
  obtain ⟨⟨n, β, hβ⟩, hL, hint⟩ := exists_isotopyStep_interior L
  obtain ⟨B, hBs, hB, hB0⟩ := exists_germ_family (fun i p => β i p.2)
    (fun i => (hβ.smooth i).comp contDiff_snd.contMDiff) (fun _ _ => hβ) fun i _ _ t => hint i t
  obtain ⟨w, hw, hthin⟩ := Skein.exists_pos_forall_isTwistedBandFamily_thinBand hBs fun u _ => hB u
  have h1 := isotopyStep_coreLink_of_family
    (G := fun u i (q : ℝ × ℝ) => B 0 i (q.1, ((1 - u) + u * w) * q.2))
    (fun i => ((hB 0).1 i).comp (ContDiff.contMDiff
      (f := fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * w) * p.2.2)) (by fun_prop)))
    fun u hu => isTwistedBandGerm_comp_width (hB 0) (h := fun a => ((1 - u) + u * w) * a)
      (by fun_prop) (c := (1 - u) + u * w) (by
        rcases hu.2.lt_or_eq with h | h
        · have := mul_nonneg hu.1 hw.le
          linarith
        · rw [h]
          linarith) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((1 - u) + u * w))
      fun a => mul_neg _ a
  have h2 := hthin w ⟨hw, le_rfl⟩ 0 (left_mem_Icc.2 zero_le_one)
  rw [coreLink_eq_mk _ hβ fun i t => by
    simp only [sub_zero, zero_mul, add_zero, one_mul]
    rw [hB0], coreLink_eq_mk _ (isBandFamily_core h2.isTwistedBandGerm) fun i t => by
    simp only [sub_self, one_mul, zero_add]] at h1
  exact ⟨n, _, h2, .trans _ _ _ (.rel _ _ hL) (.rel _ _ h1)⟩

/-- **The isotopy classes of links of annuli and Möbius bands** in an oriented three-manifold: a
bijection from the classes of the proofs to those of the library takes the cores of a family of
bands, with the vectors across, to the union of the bands. -/
theorem exists_linkClass (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) :
    ∃ f : Canon.BandLink I M → LinkClass I M, Surjective f ∧
      (∀ L L', f L = f L' ↔ L.IsIsotopic L') ∧
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsTwistedBandFamily I b),
        f (coreLink hb.isTwistedBandGerm) = Link.classOf ⟨bandSet b, n, b, hb, rfl⟩ := by
  choose N B hB hL using exists_isIsotopic_coreLink (I := I) (M := M)
  have key : ∀ L L', AmbientIsotopic I (bandSet (B L)) (bandSet (B L')) ↔ L.IsIsotopic L' :=
    fun L L' => by
      rw [← isIsotopic_coreLink_iff o hE (hB L) (hB L')]
      exact ⟨fun h => .trans _ _ _ (.trans _ _ _ (hL L) h) (.symm _ _ (hL L')),
        fun h => .trans _ _ _ (.trans _ _ _ (.symm _ _ (hL L)) h) (hL L')⟩
  have h3 : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsTwistedBandFamily I b),
      Link.classOf (⟨bandSet (B (coreLink hb.isTwistedBandGerm)), _, _, hB _, rfl⟩ : Link I M) =
        Link.classOf ⟨bandSet b, n, b, hb, rfl⟩ := fun n b hb =>
    Quotient.sound ((isIsotopic_coreLink_iff o hE (hB _) hb).1 (.symm _ _ (hL _)))
  refine ⟨fun L => Link.classOf ⟨bandSet (B L), N L, B L, hB L, rfl⟩, fun x => ?_,
    fun L L' => ?_, h3⟩
  · induction x using Quotient.inductionOn with
    | h K =>
      obtain ⟨S, n, b, hb, rfl⟩ := K
      exact ⟨_, h3 n b hb⟩
  · exact Quotient.eq.trans (key L L')

end Published2.Links.BandLink
