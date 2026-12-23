/-
Slice terms on a slab of a closed four-manifold which detect the cokernel of the linearised equation
of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.FreeCoefficients
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlabTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.UniversalSurjective
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Gap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalMap

/-!
# Detection on closed manifolds

At an irreducible solution on a closed four-manifold a pair orthogonal to the range of the
linearised equation of anti-self-duality is a self-dual form.  So slice terms on one slab suffice to
make the linearised equation surjective, if the slices of the solution are irreducible there.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSolution.ae_apply_zero_of_isIrreducible`:
  the first part of the pair vanishes.
* `FurtherProofs.InstantonKnot.Family.isDetectedAt_of_detects`: detection on a slab.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A : M → FormSpace}

/-- **The section in the cokernel vanishes** at an irreducible solution. -/
theorem QuaternionBundle.IsSolution.ae_apply_zero_of_isIrreducible [SigmaCompactSpace M]
    {P : Perturbation F} {C : ℝ≥0} {p : Lp (ImaginaryForm 4) 2 T.volume}
    (hA : F.IsSolution P.toFun A) (hirr : F.IsIrreducible A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {R : ℝ}
    (hR : F.imaginaryValues.IsCurvatureBound R)
    (hp : ∀ K, ⟪p, P.sliceDeriv hA.isConnection hb hC 0 K⟫ = 0) :
    ∀ᵐ x ∂T.volume, toForm (p x) 0 = 0 := by
  obtain ⟨f, hf, hf0, hpf⟩ := hA.exists_covForm_eq_zero hb hC hτ hR hp
  have h1 : (fun x => (f x).im) = 0 := hirr _ (F.isParallel_im.isSmooth hf) (fun _ => rfl)
    (funext fun x => PiLp.ext fun i => by rw [covForm_im (hf.isDiffAt x), hf0]; rfl)
  filter_upwards [hpf] with x hx
  have h2 : (toForm (p x) 0).re = 0 := re_toForm _ _
  rw [← Quaternion.re_add_im (toForm (p x) 0), h2, hx, congrFun h1 x]
  simp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N]
  [BorelSpace N] {T' : MetricFrame J N 3} {G : QuaternionBundle T'}
  {j : OpenPartialHomeomorph (ℝ × N) M}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l : Λ}

namespace Family

omit [BoundarylessManifold I M] [T2Space M] in
/-- Perturbations with support where the metrics are that of the manifold. -/
theorem isSeparatedFrom_of_subset {Q : Perturbation F} (hQ : IsClosed Q.support) {U : Set M}
    (hU : IsOpen U) (hQU : Q.support ⊆ U) (h : ∀ l, ∀ x ∈ U, (P.metric l).toFun x = 1) :
    P.IsSeparatedFrom Q := fun l x => by
  by_cases hx : x ∈ Q.support
  · refine .inl ?_
    filter_upwards [(hU.preimage continuous_snd).mem_nhds
      (show (l, x) ∈ Prod.snd ⁻¹' U from hQU hx)] with z hz
    rw [h _ _ hz, h _ _ hz]
  · exact .inr (hQ.isOpen_compl.mem_nhds hx)

/-- **Detection on a slab.**  The map `j` identifies a part of the cylinder over `N` with a part of
a closed four-manifold, where the metric of the parameter is that of the manifold.  If the slices of
a solution are irreducible at the times between `c` and `d`, then smooth perturbations with support
in these slices detect the obstruction. -/
theorem isDetectedAt_of_detects [CompactSpace M] [PreconnectedSpace M]
    (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j) {O : Set ℝ}
    (hO : j.source = O ×ˢ univ) (h1 : ∀ x ∈ j.target, (P.metric l).toFun x = 1)
    (hz : (P.problem fun _ _ => ()).IsSolution (l, A)) {C : ℝ≥0} (hC : F.HasGap A C)
    {κ : Type*} {Ω : Set M} {t : κ → M → ℝ} {L : κ → Set M} {J' : κ → Set ℝ} {k : κ}
    (hL : (T.stretch (P.metric l)).IsProductSystem Ω t L J') (hk : L k = j.target)
    (htk : ∀ q ∈ j.source, t k (j q) = q.1) (hne : (Ω ∩ L k).Nonempty)
    (hP : F.IsSliced Ω t L (P.term l)) {c d : ℝ} (hcd : c < d) (hcdO : Ioo c d ⊆ O)
    (hs : ∀ Q : Perturbation F, Q.toFun = P.term l →
      Q.IsSymmetricOn (j '' (Prod.fst ⁻¹' Ioo c d)))
    (hirr : ∀ t ∈ Ioo c d, QuaternionBundle.sliceForm j t A ∈ G.irreducibles)
    {𝓣 : Set (SliceTerm G)} (h𝓣 : SliceTerm.Detects 𝓣) (h𝓣' : ∀ S ∈ 𝓣, S.IsSmoothTerm) :
    P.IsDetectedAt {Q | Q.HasSmoothBounds ∧ IsCompact Q.support ∧
      Q.support ⊆ j '' (Prod.fst ⁻¹' Ioo c d)} l A := by
  intro L₀ hL₀ p hp hp'
  obtain ⟨e, v, L', hv, hL', hz', hL''⟩ := P.exists_rebase hz hL₀
  obtain ⟨Q, -, hQ, -, -⟩ := (P.rebase l).exists_perturbation l
  obtain ⟨Q', -, hQ', -, -⟩ := P.exists_perturbation l
  obtain ⟨B, hB⟩ := (T.stretch (P.metric l)).exists_isSobolevPiece_of_isCompact isCompact_univ
  have hB := (F.stretch (P.metric l)).imaginaryForms.isEmbedded hB
  obtain ⟨R, hR⟩ := (F.stretch (P.metric l)).imaginaryValues.exists_isCurvatureBound
  have hsol := isSolution_of_metric_eq_one (P.rebase_metric_self l) hQ hz'
  have hb := hz'.isField.2
  have hO' : IsOpen O := by
    obtain ⟨x, -, -⟩ := id hne
    have h2 : O = (fun t => (t, (j.symm x).2)) ⁻¹' j.source := by ext t; simp [hO]
    exact h2 ▸ j.open_source.preimage (Continuous.prodMk_left _)
  have hOj (t) (ht : t ∈ O) (y) : (t, y) ∈ j.source := hO ▸ ⟨ht, mem_univ y⟩
  have hj' := (hj.trans (F.isIdentification_stretch j.open_target h1)).of_eqOnSource (i := j)
    ⟨(inter_eq_left.2 fun _ => j.map_source).symm, fun _ _ => rfl⟩
  have hA {t : ℝ} (ht : t ∈ O) :
      timeSlice ((P.metric l).components A ∘ j) t = timeSlice (A ∘ j) t := funext fun y =>
    congrArg (tailForm 3 ℍ[ℝ])
      ((P.metric l).components_of_eq_one A (h1 _ (j.map_source (hOj t ht y))))
  obtain ⟨β, hβ, hβc, hβO, hβ'⟩ := exists_seq_bump (Ioo c d)
  have hirr' : (F.stretch (P.metric l)).IsIrreducible ((P.metric l).components A) := by
    refine fun f hf hf0 h => hC.isIrreducible f hf hf0 ?_
    rw [QuaternionBundle.covForm_components] at h
    rw [← (P.metric l).components_inv (F.covForm A f), h]
    exact funext fun x => by rw [← (P.metric l).inv.componentMap_apply, Pi.zero_apply, map_zero]
  have hpQ (K) : ⟪p, Q.sliceDeriv hsol.isConnection hb hB 0 K⟫ = 0 := by
    obtain ⟨K, rfl⟩ := e.surjective K
    rw [← linearization_apply_zero (P.rebase_metric_self l) hQ hz'.isField.1 hL'' hb hB, hL',
      L2.inner_def]
    refine (integral_congr_ae ?_).trans (hp (0, K))
    filter_upwards [hv (L₀ (0, K)).1] with x hx
    rw [hx]
  have hPZ : (F.stretch (P.metric l)).DependsOn
      (QuaternionBundle.sliceThrough Ω t L) Q.toFun := by
    rw [hQ]
    exact (hP.dependsOn hL).stretch
  have hτ := (T.stretch (P.metric l)).isExhaustion_zero
  have key := hPZ.ae_eq_zero_of_detects (hL.isProduct k) (fun x y hy hxy => by
      obtain ⟨-, l, hx, hy, hyt⟩ := hy
      obtain rfl : l = k := hxy.elim (hL.eq_of_mem l k x hx) (hL.eq_of_mem l k y hy)
      exact ⟨hx, hy, hyt⟩) hj' hO hk htk hτ hR hsol.isConnection hb hB hpQ
    (hsol.ae_apply_zero_of_isIrreducible hirr' hb hB hτ hR hpQ) hcd hcdO ?_ (𝓣 := 𝓣)
      (fun t ht b hb hdiv hS => ?_) hβ' (fun S hS i => ?_)
  · obtain ⟨g, hg⟩ := hPZ.exists_isSolutionAlong hsol.isConnection hB hτ hR hb hpQ
    refine Lp.eq_zero_iff_ae_eq_zero.2 ((F.stretch (P.metric l)).hasContinuation_sliceThrough hL
      (U := L k) (fun U hU hne' => ⟨k, ?_, univ, isOpen_univ,
        ⟨_, (hL.isProduct k).mapsTo hne.some_mem.2, trivial⟩, inter_subset_left⟩) _ _ hg key)
    rwa [hU.eq_univ hne', univ_inter]
  · refine ((hs Q' hQ').stretch P.isCompact_core (fun _ => P.metric_eq_one l) ?_).congr
      fun B _ => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact h1 _ (j.map_source (hOj _ (hcdO hq) _))
    · rw [hQ]
      exact (congrFun hQ' _).symm
  · rw [hA (hcdO ht)] at hdiv hS
    exact h𝓣 _ b (hirr t ht).1 hb (fun ψ hψ => (hirr t ht).2 ψ hψ.isSmooth hψ.re_eq_zero) hdiv hS
  · obtain ⟨R, hR, hRs, hR'⟩ := QuaternionBundle.exists_isWeightedTermAlong hj hO' hOj (hβ i)
      (hβc i) ((hβO i).trans hcdO) S
    have h2 : R.support ⊆ j '' (Prod.fst ⁻¹' Ioo c d) :=
      hRs ▸ image_mono (preimage_mono (hβO i))
    have h3 : IsCompact R.support := by
      rw [hRs, ← prod_univ]
      exact ((hβc i).isCompact.prod isCompact_univ).image_of_continuousOn
        (j.continuousOn.mono fun q hq => hOj _ (hcdO (hβO i hq.1)) _)
    refine ⟨R.stretch P.isCompact_core fun _ => P.metric_eq_one l, ?_, ⟨R.support, h3, ?_⟩, ?_⟩ <;>
      rw [Perturbation.stretch_toFun]
    · intro q hq
      rw [hA (hO.subset hq).1]
      exact hR A hz.isField.1 _ (hO.subset hq).1 _
    · refine fun x hx => R.eq_zero fun h => hx ⟨h, ?_⟩
      obtain ⟨q, hq, rfl⟩ := h2 h
      exact j.map_source (hOj _ (hcdO hq) _)
    · exact hp' R ⟨hR' (h𝓣' S hS), h3, h2⟩

end Family

end FurtherProofs.InstantonKnot
