/-
Frames of the two subsets of the suspension.
-/
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Moved
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.TangentFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Coordinates
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ImageTangents
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductStructure
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.StraightProduct
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedPath

/-!
# Frames of the suspension

The two planes of the suspension add the two real directions after which the tangent spaces of the
subsets of the fibre have a frame.  So both subsets of the suspension are framed.

## Main results

* `SeidelSmith.exists_isTangentFrame_restingSet`
* `SeidelSmith.exists_isTangentFrame_movingSet`
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation EmbeddedKahler
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- A frame of the subset `L` after two directions are added gives one of its product with curves in
the planes, whose velocities are the real multiples of `c z`. -/
theorem IsStablyFramed.exists_frame_planes {L : Set E} (hf : IsStablyFramed d L) {c : ℂ → ℂ}
    (hc : ContDiff ℝ ∞ c) :
    ∃ f : E × (ℂ × ℂ) → (Fin (d + (1 + 1)) → ℝ) →L[ℝ] E × (ℂ × ℂ), ContDiff ℝ ∞ f ∧
      ∀ y ∈ L, ∀ z z', c z ≠ 0 → c z' ≠ 0 → BijOn (f (y, (z, z'))) univ
        {v | v.1 ∈ tangent L y ∧ (∃ x : ℝ, (x : ℂ) * c z = v.2.1) ∧
          ∃ x : ℝ, (x : ℂ) * c z' = v.2.2} := by
  obtain ⟨f, hfs, hfb⟩ := hf
  let B : ℂ × ℂ → E × (Fin 2 → ℝ) →L[ℝ] E × (ℂ × ℂ) := fun z =>
    (ContinuousLinearMap.fst ℝ E (Fin 2 → ℝ)).prod
      ((((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ E (Fin 2 → ℝ))).smulRight
        (c z.1)).prod (((ContinuousLinearMap.proj 1).comp
          (ContinuousLinearMap.snd ℝ E (Fin 2 → ℝ))).smulRight (c z.2)))
  refine ⟨fun p => (B p.2).comp (f p.1), contDiff_clm_apply_iff.2 fun w => ?_,
    fun y hy z z' hz hz' => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : E × (ℂ × ℂ) => f p.1 w :=
      (hfs.comp contDiff_fst).clm_apply contDiff_const
    have h2 : ∀ j, ContDiff ℝ ∞ fun p : E × (ℂ × ℂ) => (f p.1 w).2 j := fun j =>
      contDiff_pi.1 (contDiff_snd.comp h1) j
    exact (contDiff_fst.comp h1).prodMk
      (((h2 0).smul (hc.comp (contDiff_fst.comp contDiff_snd))).prodMk
        ((h2 1).smul (hc.comp (contDiff_snd.comp contDiff_snd))))
  · refine BijOn.comp (g := B (z, z')) ⟨fun v hv => ⟨hv, ⟨v.2 0, rfl⟩, ⟨v.2 1, rfl⟩⟩, ?_, ?_⟩
      (hfb y hy)
    · intro v _ w _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      refine Prod.ext h1 (funext fun j => ?_)
      fin_cases j
      · exact smul_left_injective ℝ hz h3
      · exact smul_left_injective ℝ hz' h4
    · rintro ⟨v, w, w'⟩ ⟨hv, ⟨x, hx⟩, x', hx'⟩
      exact ⟨(v, ![x, x']), hv, Prod.ext rfl (Prod.ext hx hx')⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {F F' : ℝ → M → M} {L L₀ L₁ : Set M}

/-- The tangent spaces of the image of a flattened subset. -/
theorem tangent_image_eq (hι : IsKahlerEmbedding (d := d) ι) (hL : GLUB.IsFlattened (d := d) L)
    {m : M} (hm : m ∈ L) :
    (tangent (ι '' L) (ι m) : Set E) =
      derivAt (E := Fin d → ℂ) ι m '' tangentVectors (d := d) L m := by
  apply Subset.antisymm
  · obtain ⟨χ, hχ, hmχ, hT⟩ := hL m hm
    have h1 : tangentVectors L m = invDeriv χ (χ m) '' (CR.realSubspace d : Set (Fin d → ℂ)) :=
      tangentVectors_eq_of_isFlatIn hχ hT hmχ hm
    let D : (Fin d → ℂ) →L[ℝ] E := derivAt ι m
    have h2 : D '' tangentVectors (d := d) L m =
        (CR.realSubspace d).map (D.comp (invDeriv χ (χ m)) : (Fin d → ℂ) →ₗ[ℝ] E) := by
      rw [h1, image_image]
      rfl
    show _ ⊆ D '' _
    rw [h2]
    refine Submodule.span_le.2 fun w hw => ?_
    rw [← h2]
    exact exists_mem_tangentVectors hL hι.1.contMDiff hι.1.isEmbedding hm
      (injective_mfderiv_of_isKahlerEmbedding hι m) hw
  · rintro _ ⟨v, hv, rfl⟩
    exact differentialAt_mem_tangent hι (by rwa [preimage_image_eq _ hι.1.isEmbedding.injective])

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- The coordinates of the fibre and of the two planes. -/
def fibreAndPlanes (ι : M → E) (p : M × PlanePair) : E × (ℂ × ℂ) := (ι p.1, (p.2.1.1 0, p.2.2.1 0))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The coordinates are smooth, with the expected derivative. -/
theorem contMDiff_fibreAndPlanes (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) :
    ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, E × (ℂ × ℂ)) ∞ (fibreAndPlanes (M := M) ι) ∧
      ∀ (p : M × PlanePair) (v : Fin d → ℂ) (t t' : Fin 1 → ℂ),
        derivAt (fibreAndPlanes ι) p (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t'))) =
          (derivAt ι p.1 v, (t 0, t' 0)) := by
  let A : SuspensionSpace E →L[ℝ] E × (ℂ × ℂ) :=
    (ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.prodMap
      (ContinuousLinearMap.fst ℝ ℂ ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ))).comp
        (ContinuousLinearMap.fst ℝ _ (ℝ × ℝ))
  have h0 : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ fun _ : M × PlanePair => (0 : ℝ) :=
    contMDiff_const
  have h1 := contMDiff_suspensionMap hι h0
  refine ⟨A.contDiff.contMDiff.comp h1, fun p v t t' => ?_⟩
  have h2 := (A.hasFDerivAt (x := suspensionMap ι (fun _ => 0) p)).hasMFDerivAt.comp p
    (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := congrArg (fun L : (Fin (d + (1 + 1)) → ℂ) →L[ℝ] E × (ℂ × ℂ) =>
    L (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t')))) h2.mfderiv
  refine h3.trans ((congrArg A (derivAt_suspensionMap_join hι h0 p v t t')).trans ?_)
  exact congrArg (Prod.mk _) (Prod.ext (mfderiv_planeEmbedding_fst _ t)
    (mfderiv_planeEmbedding_fst _ t'))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The derivative of a left inverse. -/
theorem mfderiv_apply_of_leftInverse {g g' : M → M}
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ g)
    (hg' : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ g') (h : LeftInverse g' g) (x : M)
    (v : Fin d → ℂ) : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g' (g x)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g x v) = v := by
  have h1 := ((hg'.mdifferentiableAt (by simp)).hasMFDerivAt (x := g x)).comp x
    (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h.comp_eq_id] at h1
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => L v)
    (hasMFDerivAt_unique h1 (hasMFDerivAt_id x))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The tangent vectors of the preimage of a subset under a diffeomorphism. -/
theorem image_tangentVectors_eq {g g' : M → M}
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ g)
    (hg' : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ g') (hl : LeftInverse g' g)
    (hr : RightInverse g' g) {S T : Set M} (hT : ∀ x, x ∈ T ↔ g x ∈ S) (x : M) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g x : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ''
      tangentVectors (d := d) T x = tangentVectors (d := d) S (g x) := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact mfderiv_mem_tangentVectors hg (fun z hz => (hT z).1 hz) hv
  · rintro _ ⟨c, hc, hcS, hc0, rfl⟩
    obtain rfl : g' (c 0) = x := by rw [hc0, hl x]
    refine ⟨_, ⟨fun t => g' (c t), hg'.comp hc, ?_, rfl, rfl⟩, ?_⟩
    · rintro _ ⟨t, rfl⟩
      rw [hT, hr (c t)]
      exact hcS ⟨t, rfl⟩
    · have h1 := ((hg.mdifferentiableAt (by simp)).hasMFDerivAt (x := g' (c 0))).comp (0 : ℝ)
        ((hg'.comp hc).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 : g ∘ (g' ∘ c) = c := funext fun t => hr (c t)
      rw [h2] at h1
      exact congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) h1.mfderiv.symm

/-- **Frames of a product with curves in the planes**, moved by a diffeomorphism. -/
theorem exists_isTangentFrame_preimage (hι : IsKahlerEmbedding (d := d) ι)
    (hL : GLUB.IsFlattened (d := d) L) (hf : IsStablyFramed d (ι '' L)) {S : Set puncturedPlane}
    {c : ℂ → ℂ} (hc : ContDiff ℝ ∞ c) (hc0 : ∀ ζ ∈ S, c (ζ.1 0) ≠ 0)
    (hS : ∀ ζ ∈ S, ∀ t : Fin 1 → ℂ,
      t ∈ tangentVectors (d := 1) S ζ ↔ ∃ x : ℝ, (x : ℂ) * c (ζ.1 0) = t 0)
    {Θ Θ' : M × PlanePair → M × PlanePair}
    (hΘ : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) ∞ Θ)
    (hΘ' : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) ∞ Θ')
    (hl : LeftInverse Θ' Θ) (hr : RightInverse Θ' Θ) {T : Set (M × PlanePair)}
    (hT : ∀ p, p ∈ T ↔ Θ p ∈ L ×ˢ (S ×ˢ S))
    (hreal : ∀ p ∈ T, ∀ v ∈ tangentVectors (d := d + (1 + 1)) T p,
      Complex.I • v ∈ tangentVectors (d := d + (1 + 1)) T p → v = 0) :
    ∃ a, IsTangentFrame (d := d + (1 + 1)) T a := by
  obtain ⟨f, hfs, hfb⟩ := hf.exists_frame_planes hc
  obtain ⟨hes, hed⟩ := contMDiff_fibreAndPlanes (d := d) hι.1.contMDiff
  have hei : ∀ q, Injective (derivAt (E := Fin (d + (1 + 1)) → ℂ) (fibreAndPlanes ι) q) := by
    intro q V V' h
    obtain ⟨v, t, s, rfl⟩ := exists_eq_joinEquiv V
    obtain ⟨v', t', s', rfl⟩ := exists_eq_joinEquiv V'
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((hed q v t s).symm.trans (h.trans (hed q v' t' s')))
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have h5 : ∀ {t t' : Fin 1 → ℂ}, t 0 = t' 0 → t = t' := fun {t t'} h => funext fun j => by
      rwa [Subsingleton.elim j 0]
    rw [show v = v' from injective_mfderiv_of_isKahlerEmbedding hι q.1 h1, h5 h3, h5 h4]
  have hchain := fun p v => mfderiv_comp_apply (f := fibreAndPlanes ι) hes hΘ p v
  refine exists_isTangentFrame_of_immersion (f := fun p => f (fibreAndPlanes ι (Θ p)))
    (isAlmostComplexPath_complexStructurePath_suspension hι) (hes.comp hΘ)
    (hfs.contMDiff.comp (hes.comp hΘ)) (fun p hp => ?_) (fun p hp => ?_) hreal
  · intro v w h
    have h1 := hei (Θ p) ((hchain p v).symm.trans (h.trans (hchain p w)))
    have h2 := mfderiv_apply_of_leftInverse (d := d + (1 + 1)) hΘ hΘ' hl p
    exact (h2 v).symm.trans ((congrArg (mfderiv 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) Θ' (Θ p)) h1).trans (h2 w))
  · have hq := (hT p).1 hp
    have h1 : derivAt (E := Fin (d + (1 + 1)) → ℂ) (fibreAndPlanes ι ∘ Θ) p ''
        tangentVectors (d := d + (1 + 1)) T p =
          {v | v.1 ∈ tangent (ι '' L) (ι (Θ p).1) ∧ (∃ x : ℝ, (x : ℂ) * c ((Θ p).2.1.1 0) = v.2.1) ∧
            ∃ x : ℝ, (x : ℂ) * c ((Θ p).2.2.1 0) = v.2.2} := by
      have h2 := image_tangentVectors_eq (d := d + (1 + 1)) hΘ hΘ' hl hr hT p
      rw [tangentVectors_prod (d := d) (n := 1 + 1), tangentVectors_prod (d := 1) (n := 1)] at h2
      have h3 : ∀ (V : Fin (d + (1 + 1)) → ℂ) (v : Fin d → ℂ) (t t' : Fin 1 → ℂ),
          joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t')) = mfderiv 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
            𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) Θ p V →
          derivAt (E := Fin (d + (1 + 1)) → ℂ) (fibreAndPlanes ι ∘ Θ) p V =
            (derivAt ι (Θ p).1 v, (t 0, t' 0)) := fun V v t t' h =>
        (hchain p V).trans ((congrArg (derivAt (fibreAndPlanes ι) (Θ p)) h.symm).trans
          (hed (Θ p) v t t'))
      ext u
      constructor
      · rintro ⟨V, hV, rfl⟩
        obtain ⟨⟨v, _⟩, ⟨hv, ⟨t, t'⟩, ⟨ht, ht'⟩, rfl⟩, h4⟩ := h2.subset (mem_image_of_mem _ hV)
        rw [h3 V v t t' h4]
        exact ⟨(tangent_image_eq hι hL hq.1).symm.subset (mem_image_of_mem _ hv),
          (hS _ hq.2.1 t).1 ht, (hS _ hq.2.2 t').1 ht'⟩
      · rintro ⟨hu, ⟨x, hx⟩, x', hx'⟩
        obtain ⟨v, hv, hvu⟩ := (tangent_image_eq hι hL hq.1).subset hu
        have h4 : (v, joinEquiv 1 1 (fun _ => u.2.1, fun _ => u.2.2)) ∈
            tangentVectors (d := d) L (Θ p).1 ×ˢ (joinEquiv 1 1 ''
              (tangentVectors (d := 1) S (Θ p).2.1 ×ˢ tangentVectors (d := 1) S (Θ p).2.2)) :=
          ⟨hv, mem_image_of_mem _ ⟨(hS _ hq.2.1 _).2 ⟨x, hx⟩, (hS _ hq.2.2 _).2 ⟨x', hx'⟩⟩⟩
        obtain ⟨V, hV, h4⟩ := h2.symm.subset (mem_image_of_mem _ h4)
        exact ⟨V, hV, (h3 V v _ _ h4.symm).trans (Prod.ext hvu rfl)⟩
    rw [h1]
    exact hfb (ι (Θ p).1) (mem_image_of_mem ι hq.1) _ _ (hc0 _ hq.2.1) (hc0 _ hq.2.2)

/-- The velocities of curves in the axis. -/
theorem mem_tangentVectors_realLine_iff {ζ : puncturedPlane} (hζ : ζ ∈ realLine) (t : Fin 1 → ℂ) :
    t ∈ tangentVectors (d := 1) realLine ζ ↔ ∃ x : ℝ, (x : ℂ) * 1 = t 0 := by
  have e : realLine = ((↑) : puncturedPlane → Fin 1 → ℂ) ⁻¹' PlaneModel.realAxisTorus :=
    ext mem_realLine_iff
  have h1 := tangentVectors_realAxisTorus (z := ζ.1 0) hζ
  rw [show single (ζ.1 0) = ζ.1 from funext fun j => by rw [Subsingleton.elim j 0]; rfl] at h1
  rw [e, FarFloer.Sutured.tangentVectors_preimage_val, h1]
  exact ⟨fun h => ⟨(t 0).re, by rw [mul_one]; exact Complex.ext rfl h.symm⟩,
    fun ⟨x, hx⟩ => by rw [mem_ofPred, ← hx, mul_one]; exact Complex.ofReal_im x⟩

/-- The velocities of curves in the circle. -/
theorem mem_tangentVectors_unitCircle_iff {ζ : puncturedPlane} (hζ : ζ ∈ unitCircle)
    (t : Fin 1 → ℂ) : t ∈ tangentVectors (d := 1) unitCircle ζ ↔
      ∃ x : ℝ, (x : ℂ) * (Complex.I * ζ.1 0) = t 0 := by
  have e : unitCircle = ((↑) : puncturedPlane → Fin 1 → ℂ) ⁻¹' PlaneModel.puncturedCircleTorus :=
    ext mem_unitCircle_iff
  have h0 : ζ.1 0 * (starRingEnd ℂ) (ζ.1 0) = 1 := by
    rw [Complex.mul_conj', show ‖ζ.1 0‖ = 1 from hζ]
    simp
  have h1 := tangentVectors_puncturedCircleTorus (z := ζ.1 0) hζ ζ.2
  rw [show single (ζ.1 0) = ζ.1 from funext fun j => by rw [Subsingleton.elim j 0]; rfl] at h1
  rw [e, FarFloer.Sutured.tangentVectors_preimage_val, h1]
  constructor
  · intro h
    refine ⟨(t 0 * (starRingEnd ℂ) (ζ.1 0)).im, ?_⟩
    have h2 : (((t 0 * (starRingEnd ℂ) (ζ.1 0)).im : ℝ) : ℂ) * Complex.I =
        t 0 * (starRingEnd ℂ) (ζ.1 0) := by
      conv_rhs => rw [← Complex.re_add_im (t 0 * (starRingEnd ℂ) (ζ.1 0)),
        show (t 0 * (starRingEnd ℂ) (ζ.1 0)).re = 0 from h, Complex.ofReal_zero, zero_add]
    rw [← mul_assoc, h2, mul_assoc, mul_comm _ (ζ.1 0), h0, mul_one]
  · rintro ⟨x, hx⟩
    rw [mem_ofPred, ← hx, mul_assoc, mul_assoc, h0]
    simp

/-- **The first subset of the suspension is framed.** -/
theorem exists_isTangentFrame_restingSet (hι : IsKahlerEmbedding (d := d) ι)
    (hL : GLUB.IsFlattened (d := d) L₀)
    (hω : ∀ m ∈ L₀, ∀ v ∈ tangentVectors (d := d) L₀ m, ∀ w ∈ tangentVectors (d := d) L₀ m,
      inducedForm ι m v w = 0) (hf : IsStablyFramed d (ι '' L₀)) :
    ∃ a, IsTangentFrame (d := d + (1 + 1)) (restingSet L₀) a := by
  refine exists_isTangentFrame_preimage hι hL hf contDiff_const (fun _ _ => one_ne_zero)
    (fun ζ hζ => mem_tangentVectors_realLine_iff hζ) contMDiff_id contMDiff_id (fun _ => rfl)
    (fun _ => rfl) (fun p => Iff.rfl) fun p hp v hv hIv => ?_
  by_contra h0
  exact ((isTamingForm_shearForm (isTamingForm_kahlerForm hι p.1) 0 one_pos).pos v h0).ne'
    (shearForm_eq_zero_of_restingSet hω 1 hp hv hIv)

/-- **The second subset of the suspension is framed.** -/
theorem exists_isTangentFrame_movingSet (hι : IsKahlerEmbedding (d := d) ι)
    (hF : IsExactMotion (d := d) ι F F' L₁) (hL : GLUB.IsFlattened (d := d) L₁)
    (hf : IsStablyFramed d (ι '' L₁)) :
    ∃ b, IsTangentFrame (d := d + (1 + 1)) (movingSet F L₁) b := by
  have h0 : ∀ ζ ∈ unitCircle, Complex.I * ζ.1 0 ≠ 0 := fun ζ hζ => mul_ne_zero Complex.I_ne_zero
    (norm_pos_iff.1 (show (0 : ℝ) < ‖ζ.1 0‖ from (show ‖ζ.1 0‖ = 1 from hζ) ▸ one_pos))
  have hmove : ∀ {G : ℝ → M → M},
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry G) →
      ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) ∞
        fun p : M × PlanePair => (G (bend p.2) p.1, p.2) := fun {G} hG => by
    have h1 := contMDiff_ofJoined (M := M) (B := PlanePair) (d := d) (n := 1 + 1)
    have h2 := contMDiff_snd.comp h1
    exact contMDiff_toJoined.comp ((hG.comp ((contMDiff_bend.comp h2).prodMk
      (contMDiff_fst.comp h1))).prodMk h2)
  have hL₁ : GLUB.IsFlattened (d := d) (F 0 '' L₁) := by
    have h1 := isFlattened_preimage (g := F' 0) (g' := F 0)
      (hF.contMDiff_inv.comp (contMDiff_const.prodMk contMDiff_id))
      (hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) (hF.rightInverse 0)
      (hF.leftInverse 0) hL
    rwa [← image_eq_preimage_of_inverse (hF.leftInverse 0) (hF.rightInverse 0)] at h1
  refine exists_isTangentFrame_preimage hι hL hf (c := fun z => Complex.I * z)
    (contDiff_const.mul contDiff_id) h0
    (fun ζ hζ => mem_tangentVectors_unitCircle_iff hζ) (hmove hF.contMDiff_inv)
    (hmove hF.contMDiff) (fun p => Prod.ext (hF.rightInverse _ _) rfl)
    (fun p => Prod.ext (hF.leftInverse _ _) rfl) (fun p => ?_) fun p hp v hv hIv => ?_
  · rw [mem_prod, mem_prod, ← mem_preimage (f := F' (bend p.2)),
      ← image_eq_preimage_of_inverse (hF.leftInverse _) (hF.rightInverse _)]
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  · obtain ⟨c, -, hc⟩ := exists_shearForm_eq_zero_of_movingSet hι hF hL₁ hp
    by_contra h1
    exact ((isTamingForm_shearForm (isTamingForm_kahlerForm hι p.1) c one_pos).pos v h1).ne'
      (hc 1 v hv _ hIv)

end SeidelSmith
