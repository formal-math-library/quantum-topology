import Canon.Lemmas.Links2.Proofs.Skein.CoreLink
import Canon.Lemmas.Links2.Proofs.Skein.GermFamily
import Canon.Lemmas.Manifold.InwardPush

/-!
# Pushing annuli and Möbius bands into the interior

A smooth family of injective immersions that starts at the identity and pushes a manifold with
boundary into its interior moves germs of annuli and Möbius bands, and links of the proofs
(`Canon.BandLink`).

## Main results

* `Published2.Links.BandLink.thinCarries_inward`: the germs at the two ends of a push.
* `Published2.Links.BandLink.exists_push`: a push of a moving link into the interior.
* `Published2.Links.BandLink.exists_isotopyStep_interior`: every link is isotopic to one in the
  interior.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.BandLink

open Canon (IsBandFamily curveVelocity negVector)
open Manifold (IsPushOn)
open Skein (IsTwistedBandGerm ThinCarries)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M} {V : Set M} {g : ℝ → M → M}

omit [IsManifold I ∞ M] in
/-- The image of a vector under a map of the manifold. -/
theorem tangentMap_pushVector {f : M → M} (hf : ContMDiff I I ∞ f) {c : ℝ × ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ c) (p v : ℝ × ℝ) :
    pushVector I (fun q => f (c q)) p v = tangentMap I I f (pushVector I c p v) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact DFunLike.congr_fun (mfderiv_comp p (hf.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))) v

/-- The image of a link of the proofs under a smooth injective immersion. -/
theorem isBandFamily_tangentMap {β : Fin n → ℝ → TangentBundle I M} (h : IsBandFamily β) {f : M → M}
    (hf : ContMDiff I I ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I I f x)) :
    IsBandFamily fun i t => tangentMap I I f (β i t) := by
  refine ⟨fun i => (hf.contMDiff_tangentMap (by simp)).comp (h.smooth i),
    fun i => (h.periodic i).imp (fun h t => congrArg (tangentMap I I f) (h t)) fun h t => ?_,
    fun i j s t hst => h.injective i j s t (hinj hst), fun i t => ?_⟩
  · rw [h t]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (map_neg (mfderiv I I f (β i t).proj) (β i t).2))
  · set γ : ℝ → M := fun u => (β i u).proj with hγ
    have hd : MDifferentiableAt 𝓘(ℝ) I γ t := ((Bundle.contMDiff_proj (IB := I)
      (TangentSpace I : M → Type _)).comp (h.smooth i)).mdifferentiableAt (by simp)
    have hv : curveVelocity I (f ∘ γ) t = mfderiv I I f (γ t) (curveVelocity I γ t) := by
      rw [curveVelocity, mfderiv_comp t (hf.mdifferentiableAt (by simp)) hd]
      rfl
    have hli := (h.independent i t).map' (mfderiv I I f (γ t)).toLinearMap
      (LinearMap.ker_eq_bot.2 (himm _))
    show LinearIndependent ℝ (M := TangentSpace I (f (γ t)))
      ![curveVelocity I (f ∘ γ) t, mfderiv I I f (γ t) (β i t).2]
    rw [hv]
    have e : (![mfderiv I I f (γ t) (curveVelocity I γ t), mfderiv I I f (γ t) (β i t).2] :
        Fin 2 → TangentSpace I (f (γ t))) =
        (mfderiv I I f (γ t)).toLinearMap ∘ ![curveVelocity I γ t, (β i t).2] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hli

omit [IsManifold I ∞ M] in
/-- A push into the interior takes germs to germs. -/
theorem isTwistedBandGerm_inward (hg : IsPushOn I V g) (hb : IsTwistedBandGerm I b) (u : ℝ) :
    IsTwistedBandGerm I fun i q => g u (b i q) := by
  refine ⟨fun i => (hg.contMDiff_apply u).comp (hb.1 i), fun i => (hb.2.1 i).imp
    (fun h s a => congrArg (g u) (h s a)) fun h s a => congrArg (g u) (h s a), fun i s => ?_,
    fun x hx y hy h => hb.2.2.2.1 hx hy (hg.injective u h),
    fun i s => hg.isInteriorPoint u _ (hb.2.2.2.2 i s)⟩
  have h := mfderiv_comp ((s, 0) : ℝ × ℝ)
    ((hg.contMDiff_apply u).mdifferentiableAt (x := b i (s, 0)) (by simp))
    ((hb.1 i).mdifferentiableAt (by simp))
  change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g u ∘ b i) (s, 0))
  rw [h]
  exact (hg.injective_mfderiv u _).comp (hb.2.2.1 i s)

/-- **Thin bands are carried along a push** into the interior. -/
theorem thinCarries_inward [T2Space M] (hE : Module.finrank ℝ E = 3) (hg : IsPushOn I V g)
    (hb : IsTwistedBandGerm I b) : ThinCarries I b fun i q => g 1 (b i q) := by
  have h := Skein.thinCarries_of_germ_family hE (G := fun u i q => g u (b i q))
    (fun i => hg.contMDiff.comp (contDiff_fst.contMDiff.prodMk ((hb.1 i).comp
      contDiff_snd.contMDiff))) fun u _ => isTwistedBandGerm_inward hg hb u
  simpa only [hg.zero] using h

/-- **A moving link can be pushed into the interior**, at all the times from `0` to `1` by one
map. -/
theorem exists_push [T2Space M] [FiniteDimensional ℝ E] {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily fun i t => Φ i (u, t)) :
    ∃ (V : Set M) (g : ℝ → M → M), IsPushOn I V g ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, I.IsInteriorPoint (g 1 (Φ i (u, t)).proj) := by
  obtain ⟨V, g, -, hV, hg⟩ := Manifold.exists_isPushOn_of_isCompact (I := I) <|
    isCompact_iUnion fun i =>
      (isCompact_Icc.prod isCompact_Icc).image (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        ((FiberBundle.continuous_proj E _).comp (hΦ i).continuous)
  refine ⟨V, g, hg, fun i u hu t => hg.isInteriorPoint_of_mem 1 one_pos _ <| hV <|
    mem_iUnion.2 ⟨i, (u, Int.fract t), ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩⟩
  have h1 : Periodic (fun t => (Φ i (u, t)).proj) 1 := fun t => by
    rcases (hband u hu).periodic i with h | h
    · exact congrArg Bundle.TotalSpace.proj (h t)
    · exact (congrArg Bundle.TotalSpace.proj (h t)).trans rfl
  have h2 := h1.int_mul ⌊t⌋ (Int.fract t)
  rw [mul_one, Int.fract_add_floor] at h2
  exact h2.symm

/-- **Every link of annuli and Möbius bands is isotopic to one in the interior.** -/
theorem exists_isotopyStep_interior [T2Space M] [FiniteDimensional ℝ E] (L : Canon.BandLink I M) :
    ∃ L' : Canon.BandLink I M, L.IsotopyStep L' ∧ ∀ i t, I.IsInteriorPoint (L'.curve i t) := by
  obtain ⟨V, g, hg, hint⟩ := exists_push (Φ := fun i p => L.band i p.2)
    (fun i => (L.isBandFamily.smooth i).comp contDiff_snd.contMDiff) fun _ _ => L.isBandFamily
  have hband : ∀ u, IsBandFamily fun i t => tangentMap I I (g u) (L.band i t) := fun u =>
    isBandFamily_tangentMap L.isBandFamily (hg.contMDiff_apply u) (hg.injective u)
      (hg.injective_mfderiv u)
  refine ⟨⟨L.numComponents, _, hband 1⟩, ⟨Equiv.refl _, fun _ => false, fun _ => false,
    fun i p => tangentMap I I (g p.1) (L.band i p.2), fun i => ?_, hband, fun i t => ?_,
    fun _ _ => rfl⟩, fun i t => hint i 0 (left_mem_Icc.2 zero_le_one) t⟩
  · exact (Canon.contMDiff_tangentMap_family hg.contMDiff).comp
      (f := fun p : ℝ × ℝ => (p.1, L.band i p.2))
      (contDiff_fst.contMDiff.prodMk ((L.isBandFamily.smooth i).comp contDiff_snd.contMDiff))
  · show tangentMap I I (g 0) (L.band i t) = L.band i t
    rw [show g 0 = id from funext hg.zero, tangentMap_id, id]

end Published2.Links.BandLink
