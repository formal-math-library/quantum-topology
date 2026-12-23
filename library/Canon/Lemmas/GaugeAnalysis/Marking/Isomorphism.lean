/-
Bifold bundles with convergent cocycles are eventually isomorphic to one another.
-/
import Canon.Lemmas.Gauge.Patching.LimitCocycle
import Canon.Lemmas.GaugeAnalysis.Marking.Rotations
import Canon.Lemmas.GaugeAnalysis.Marking.Sections

/-!
# Isomorphisms of bifold bundles from local data

Rotations on the sets of finitely many sections that conjugate the changes of frames of one bundle
to those of another glue to an isomorphism of the two bundles.  With the patching of cocycles this
gives the step of Uhlenbeck's compactness theorem for bundles on a closed bifold without singular
set: bundles whose changes of frames, read in local frames such as gauges of connections, converge
with all derivatives are eventually isomorphic to one another.  No bundle of the limit cocycle is
needed.

## Main results

* `GaugeAnalysis.Marking.exists_isBundleIso_of_sections`: gluing of local isomorphisms.
* `GaugeAnalysis.Marking.eventually_isBundleIso_of_tendsto`: convergent bundles are eventually
  isomorphic.
-/

open scoped Manifold ContDiff Topology Ring
open Set Filter InstantonWeb SmoothConvergence

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} {κ : Type*}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The algebra that makes the glued isomorphism independent of the section. -/
theorem glue_algebra {R : Type*} [Monoid R] {qia qib qab hb pbi ha pab pai : R}
    (hq : qib = qia * qab) (hp : pai = pab * pbi) (hc : ha * pab = qab * hb) :
    qia * ha * pai = qib * hb * pbi := by
  rw [hq, hp, ← mul_assoc, mul_assoc qia ha, hc]
  simp only [mul_assoc]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The algebra that makes conjugations of two cocycles to one an isomorphism, read in frames. -/
theorem frames_algebra {R : Type*} [Monoid R] {hia hib hja hjb sja sjb cp cq fib fja fjb sia
    sib sfja g : R} (hi : hia * (sia * cp * fib) = g * hib) (hj : hja * (sfja * cq * fjb) = g * hjb)
    (hja' : sja * hja = 1) (hjb' : hjb * sjb = 1) (hfib : fib * sib = 1)
    (hfja : fja * sfja = 1) :
    fja * (sja * hia) * sia * cp = cq * (fjb * (sjb * hib) * sib) := by
  have e : g = hja * (sfja * cq * fjb) * sjb := by rw [hj, mul_assoc, hjb', mul_one]
  calc fja * (sja * hia) * sia * cp
      = fja * sja * (hia * (sia * cp * fib)) * sib := by
        simp only [mul_assoc, hfib, mul_one]
    _ = fja * (sja * hja) * (sfja * cq * fjb) * sjb * hib * sib := by
        rw [hi, e]; simp only [mul_assoc]
    _ = fja * sfja * cq * (fjb * (sjb * hib) * sib) := by
        rw [hja', mul_one]; simp only [mul_assoc]
    _ = cq * (fjb * (sjb * hib) * sib) := by rw [hfja, one_mul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Products of smooth maps to the endomorphisms of the fibre are smooth. -/
theorem contMDiffAt_mul {f g : M → End3} {p : M} (hf : ContMDiffAt I 𝓘(ℝ, End3) ∞ f p)
    (hg : ContMDiffAt I 𝓘(ℝ, End3) ∞ g p) :
    ContMDiffAt I 𝓘(ℝ, End3) ∞ (fun q => f q * g q) p :=
  ContMDiffAt.clm_comp hf hg

/-- **Gluing of local isomorphisms.**  Rotations on a cover by sections that conjugate the changes
of frames of `P` to those of `Q` are the values of an isomorphism of bundles. -/
theorem exists_isBundleIso_of_sections {P Q : BifoldBundle A} (s : κ → ChartSection A)
    {V : κ → Set M} (hV : ∀ a, IsOpen (V a)) (hVs : ∀ a, V a ⊆ (s a).baseSet)
    (hcov : ∀ p, ∃ a, p ∈ V a) (h : κ → M → End3)
    (hrot : ∀ a, ∀ p ∈ V a, IsRotation (h a p))
    (hsm : ∀ a, ∀ p ∈ V a, ContMDiffAt I 𝓘(ℝ, End3) ∞ (h a) p)
    (hconj : ∀ a b, ∀ p ∈ V a, p ∈ V b →
      h a p * cocycle P (s a) (s b) p = cocycle Q (s a) (s b) p * h b p) :
    ∃ τ, P.IsBundleIso Q τ ∧ ∀ a, ∀ p ∈ V a, τ (s a).index ((s a).toFun p) = h a p := by
  choose c hc using hcov
  -- the value in any section
  let val : A.Index → Coord n → κ → End3 := fun i x a =>
    Q.transition (s a).index i ((s a).toFun (A.chart i x)) x * h a (A.chart i x) *
      P.transition i (s a).index x ((s a).toFun (A.chart i x))
  have hval : ∀ i, ∀ x ∈ A.domain i, ∀ a b, A.chart i x ∈ V a → A.chart i x ∈ V b →
      val i x a = val i x b := by
    intro i x hx a b ha hb
    have hxr := isRegularPoint_of_mem_domain hx
    have hca := (s a).chart_toFun _ (hVs a ha)
    have hcb := (s b).chart_toFun _ (hVs b hb)
    exact glue_algebra
      (Q.transition_comp _ _ _ _ _ _ ((s b).isRegularPoint (hVs b hb))
        ((s a).isRegularPoint (hVs a ha)) hxr (by rw [hcb, hca]) hca).symm
      (P.transition_comp _ _ _ _ _ _ hxr ((s b).isRegularPoint (hVs b hb))
        ((s a).isRegularPoint (hVs a ha)) hcb.symm (by rw [hcb, hca])).symm
      (hconj a b _ ha hb)
  refine ⟨fun i x => val i x (c (A.chart i x)), ⟨fun i => ?_, fun i x hx => ?_,
    fun i j x y hx hy hxy => ?_⟩, fun a p hp => ?_⟩
  · intro x hx
    obtain ⟨σ, hσi, hxσ, hσx, W, hW, -, hWσ⟩ := exists_injOn_chartSection i hx
    subst hσi
    set a := c (A.chart σ.index x)
    have hpa := hc (A.chart σ.index x)
    have hev1 : ∀ᶠ r in 𝓝 x, A.chart σ.index r ∈ V a :=
      ((A.continuousOn_chart σ.index).continuousAt ((A.isOpen_domain σ.index).mem_nhds hx))
        |>.preimage_mem_nhds ((hV a).mem_nhds hpa)
    have hg : ContMDiffAt I 𝓘(ℝ, End3) ∞
        (fun q => cocycle Q σ (s a) q * h a q * cocycle P (s a) σ q) (A.chart σ.index x) :=
      contMDiffAt_mul (contMDiffAt_mul (contMDiffAt_cocycle hxσ (hVs a hpa)) (hsm a _ hpa))
        (contMDiffAt_cocycle (hVs a hpa) hxσ)
    refine (contMDiffAt_iff_contDiffAt.1 ((hg.comp x
      (A.contMDiffAt_chart σ.index x hx (isFree_of_mem_domain hx))).congr_of_eventuallyEq
        ?_)).contDiffWithinAt
    filter_upwards [hW, hev1, (A.isOpen_domain σ.index).mem_nhds hx] with r hrW hra hrd
    show val σ.index r (c (A.chart σ.index r)) = _
    rw [hval _ r hrd _ a (hc _) hra]
    simp only [val, cocycle, Function.comp_apply, (hWσ r hrW).2]
  · have ha := hc (A.chart i x)
    have hca := (s (c (A.chart i x))).chart_toFun _ (hVs _ ha)
    have hr : ∀ {u v : End3}, IsRotation u → IsRotation v → IsRotation (u * v) := fun hu hv =>
      isRotation_iff_isRot.2 ((isRotation_iff_isRot.1 hu).mul (isRotation_iff_isRot.1 hv))
    exact hr (hr (Q.isRotation _ _ _ _ ((s _).isRegularPoint (hVs _ ha))
        (isRegularPoint_of_mem_domain hx) hca) (hrot _ _ ha))
      (P.isRotation _ _ _ _ (isRegularPoint_of_mem_domain hx) ((s _).isRegularPoint (hVs _ ha))
        hca.symm)
  · show Q.transition i j x y * val i x (c (A.chart i x)) =
      val j y (c (A.chart j y)) * P.transition i j x y
    rw [← hxy]
    simp only [val, ← hxy]
    set a := c (A.chart i x)
    have ha := (s a).isRegularPoint (hVs a (hc (A.chart i x)))
    have hca := (s a).chart_toFun _ (hVs a (hc (A.chart i x)))
    rw [← mul_assoc, ← mul_assoc, Q.transition_comp _ _ _ _ _ _ ha hx hy hca hxy,
      mul_assoc (Q.transition (s a).index j _ y * _),
      P.transition_comp _ _ _ _ _ _ hx hy ha hxy (by rw [← hxy, hca])]
  · have hp' := hVs a hp
    show val _ _ (c (A.chart (s a).index ((s a).toFun p))) = h a p
    rw [hval _ _ ((s a).mapsTo hp') _ a (hc _) (by rwa [(s a).chart_toFun p hp'])]
    simp only [val, (s a).chart_toFun p hp', P.transition_self _ _ ((s a).isRegularPoint hp'),
      Q.transition_self _ _ ((s a).isRegularPoint hp'), one_mul, mul_one]

variable [T2Space M] [CompactSpace M] [I.Boundaryless] [Fintype κ] {ι : Type*} {l : Filter ι}
  [l.NeBot]

/-- **Convergent bundles are eventually isomorphic.**  Let the changes of frames of the bundles
`P i` between finitely many sections, read in frames `f i a` on the sets of the sections, tend with
all derivatives to `g`, where compact subsets of these sets cover the closed manifold.  Then there
are rotations `h i` tending to one near those subsets such that for all late `i` and `j` the
rotations `f j * (h j)⁻¹ * h i * (f i)⁻¹` are the values of an isomorphism from `P i` to `P j`. -/
theorem eventually_isBundleIso_of_tendsto (P : ι → BifoldBundle A) (s : κ → ChartSection A)
    {K : κ → Set M} (hK : ∀ a, IsCompact (K a)) (hKs : ∀ a, K a ⊆ (s a).baseSet)
    (hcov : ∀ p, ∃ a, p ∈ K a) (f : ι → κ → M → End3)
    (hf : ∀ᶠ i in l, ∀ a, ∀ p ∈ (s a).baseSet,
      IsRotation (f i a p) ∧ ContMDiffAt I 𝓘(ℝ, End3) ∞ (f i a) p)
    (g : κ → κ → M → End3)
    (hconv : ∀ a b, ∀ p ∈ (s a).baseSet ∩ (s b).baseSet, TendstoNearM I l
      (fun i q => star (f i a q) * cocycle (P i) (s a) (s b) q * f i b q) (g a b) p) :
    ∃ (V : κ → Set M) (h : ι → κ → M → End3),
      (∀ a, IsOpen (V a) ∧ K a ⊆ V a ∧ V a ⊆ (s a).baseSet) ∧
        (∀ a, ∀ p ∈ V a, TendstoNearM I l (fun i => h i a) (fun _ => 1) p) ∧
        (∀ᶠ i in l, ∀ a, ∀ p ∈ V a, IsRotation (h i a p) ∧
          ContMDiffAt I 𝓘(ℝ, End3) ∞ (h i a) p ∧
            ∀ b, p ∈ V b → h i a p * (star (f i a p) * cocycle (P i) (s a) (s b) p * f i b p) =
              g a b p * h i b p) ∧
        ∀ᶠ ij : ι × ι in l ×ˢ l, ∃ τ, (P ij.1).IsBundleIso (P ij.2) τ ∧
          ∀ a, ∀ p ∈ V a, τ (s a).index ((s a).toFun p) =
            f ij.2 a p * (star (h ij.2 a p) * h ij.1 a p) * star (f ij.1 a p) := by
  obtain ⟨N, r, hS⟩ := exists_isRetractGroup_rotations
  have hclosed : IsClosed {h : End3 | IsRotation h} := by
    simpa only [isRotation_iff_isRot] using Gauge.CylinderDecay.isClosed_setOf_isRot
  have hmul : ∀ {u v : End3}, IsRotation u → IsRotation v → IsRotation (u * v) := fun hu hv =>
    isRotation_iff_isRot.2 ((isRotation_iff_isRot.1 hu).mul (isRotation_iff_isRot.1 hv))
  have hstar : ∀ {u : End3}, IsRotation u → IsRotation (star u) := fun hu =>
    isRotation_iff_isRot.2 (isRotation_iff_isRot.1 hu).star_isRot
  have hrot : ∀ᶠ i in l, ∀ a b, ∀ p ∈ (s a).baseSet ∩ (s b).baseSet,
      IsRotation (star (f i a p) * cocycle (P i) (s a) (s b) p * f i b p) :=
    hf.mono fun i hi a b p hp => hmul (hmul (hstar (hi a p hp.1).1)
      (isRotation_cocycle hp.1 hp.2)) (hi b p hp.2).1
  have hlaw : ∀ᶠ i in l, ∀ a b c, ∀ p ∈ (s a).baseSet ∩ (s b).baseSet ∩ (s c).baseSet,
      star (f i a p) * cocycle (P i) (s a) (s b) p * f i b p *
          (star (f i b p) * cocycle (P i) (s b) (s c) p * f i c p) =
        star (f i a p) * cocycle (P i) (s a) (s c) p * f i c p :=
    hf.mono fun i hi a b c p hp => by
      rw [← cocycle_mul (P := P i) hp.1.1 hp.1.2 hp.2]
      simp only [mul_assoc]
      rw [← mul_assoc (f i b p) (star (f i b p)),
        (isRotation_iff_isRot.1 (hi b p hp.1.2).1).self_mul_star, one_mul]
  have hg : ∀ a b, ∀ p ∈ (s a).baseSet ∩ (s b).baseSet, g a b p ∈ {h : End3 | IsRotation h} :=
    fun a b p hp => hclosed.mem_of_tendsto (hconv a b p hp).tendsto_apply
      (hrot.mono fun i hi => hi a b p hp)
  have hgc : ∀ a b c, ∀ p ∈ (s a).baseSet ∩ (s b).baseSet ∩ (s c).baseSet,
      g a b p * g b c p = g a c p := fun a b c p hp =>
    tendsto_nhds_unique
      ((hconv a b p hp.1).tendsto_apply.mul (hconv b c p ⟨hp.1.2, hp.2⟩).tendsto_apply)
      ((hconv a c p ⟨hp.1.1, hp.2⟩).tendsto_apply.congr'
        (hlaw.mono fun i hi => (hi a b c p hp).symm))
  obtain ⟨V, h, hV, hlim, hev⟩ := GaugePatching.exists_conjugation_of_tendsto (I := I) (l := l) hS
    (fun a => (s a).isOpen_baseSet) hconv hrot hg hlaw hgc Finset.univ K hK hKs
  have hev' : ∀ᶠ i in l, ∀ a, ∀ p ∈ V a, IsRotation (h i a p) ∧
      ContMDiffAt I 𝓘(ℝ, End3) ∞ (h i a) p ∧
        ∀ b, p ∈ V b → h i a p * (star (f i a p) * cocycle (P i) (s a) (s b) p * f i b p) =
          g a b p * h i b p :=
    hev.mono fun i hi a p hp =>
      have := hi a (Finset.mem_univ a) p hp
      ⟨this.1, this.2.1, fun b => this.2.2 b (Finset.mem_univ b)⟩
  refine ⟨V, h, hV, fun a => hlim a (Finset.mem_univ a), hev', ?_⟩
  filter_upwards [(hev'.and hf).prod_mk (hev'.and hf)] with ⟨i, j⟩ ⟨⟨hi, hfi⟩, ⟨hj, hfj⟩⟩
  have hst : ∀ {u : M → End3} {p : M}, ContMDiffAt I 𝓘(ℝ, End3) ∞ u p →
      ContMDiffAt I 𝓘(ℝ, End3) ∞ (fun q => star (u q)) p := fun hu =>
    ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contMDiff.contMDiffAt).comp _ hu
  refine exists_isBundleIso_of_sections s (fun a => (hV a).1) (fun a => (hV a).2.2)
    (fun p => (hcov p).imp fun a ha => (hV a).2.1 ha)
    (fun a p => f j a p * (star (h j a p) * h i a p) * star (f i a p))
    (fun a p hp => ?_) (fun a p hp => ?_) (fun a b p hpa hpb => ?_)
  · exact hmul (hmul (hfj a p ((hV a).2.2 hp)).1 (hmul (hstar (hj a p hp).1) (hi a p hp).1))
      (hstar (hfi a p ((hV a).2.2 hp)).1)
  · exact contMDiffAt_mul (contMDiffAt_mul (hfj a p ((hV a).2.2 hp)).2
      (contMDiffAt_mul (hst (hj a p hp).2.1) (hi a p hp).2.1))
      (hst (hfi a p ((hV a).2.2 hp)).2)
  · exact frames_algebra ((hi a p hpa).2.2 b hpb) ((hj a p hpa).2.2 b hpb)
      (isRotation_iff_isRot.1 (hj a p hpa).1).star_mul_self
      (isRotation_iff_isRot.1 (hj b p hpb).1).self_mul_star
      (isRotation_iff_isRot.1 (hfi b p ((hV b).2.2 hpb)).1).self_mul_star
      (isRotation_iff_isRot.1 (hfj a p ((hV a).2.2 hpa)).1).self_mul_star

end GaugeAnalysis.Marking

end
