import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Pushforward

/-!
# Diagrams under smooth maps of marked surfaces

A smooth map of marked surfaces which is an injective immersion at the unmarked interior points
carries the curves of a diagram to those of a diagram, provided that the ends of the arcs stay
allowed. Then it carries isotopic diagrams to isotopic ones.

## Main statements

* `Published.Links.IntegerLamination.isTransverseMulticurve_comp`: the image of a diagram.
* `Published.Links.IntegerLamination.isTransverseMulticurve_of_comp`: a diagram read off its image.
* `Published.Links.IntegerLamination.isIsotopic_of_image_eq`: the image of an isotopy.
-/

open Set
open scoped Manifold ContDiff

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface

variable {F M : Canon.MarkedSurface} {f : F.carrier → M.carrier} {n : ℕ} {isArc : Fin n → Bool}
  {c : Fin n → ℝ → F.carrier}

/-- The velocity of the image of a curve is the image of its velocity. -/
theorem curveVelocityWithin_comp {a : Bool} {c : ℝ → F.carrier} {t : ℝ}
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f (c t))
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) t) (ht : t ∈ paramDomain a) :
    curveVelocityWithin M a (fun u ↦ f (c u)) t =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c t) (curveVelocityWithin F a c t) :=
  DFunLike.congr_fun ((hf.hasMFDerivAt.comp_hasMFDerivWithinAt t
    hc.hasMFDerivWithinAt).mfderivWithin (uniqueDiffOn_paramDomain a t ht).uniqueMDiffWithinAt) 1

/-- The inward velocity of the image of an arc at an end. -/
theorem endVelocity_comp {c : ℝ → F.carrier} {b : Bool}
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f (c (endParam b)))
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true)) :
    endVelocity M (fun u ↦ f (c u)) b =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c (endParam b)) (endVelocity F c b) := by
  have hb := endParam_mem_paramDomain b
  rw [endVelocity, endVelocity, curveVelocityWithin_comp hf
    ((hc _ hb).mdifferentiableWithinAt (by simp)) hb]
  exact (map_smul (mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c (endParam b))) _ _).symm

/-- An arc of a diagram leaves its ends with non-zero velocity. -/
theorem endVelocity_ne_zero (h : IsTransverseMulticurve F isArc c) {i : Fin n}
    (hi : isArc i = true) (b : Bool) : endVelocity F (c i) b ≠ 0 := by
  have h1 := h.2.2.1 i (endParam b) (by rw [hi]; exact endParam_mem_paramDomain b)
  rw [hi] at h1
  exact smul_ne_zero (by cases b <;> simp) h1

/-- Curves which agree with those of a diagram on the domains of the parameters form a diagram. -/
theorem isTransverseMulticurve_congr {c' : Fin n → ℝ → F.carrier}
    (h : IsTransverseMulticurve F isArc c) (e : ∀ i, EqOn (c' i) (c i) (paramDomain (isArc i))) :
    IsTransverseMulticurve F isArc c' := by
  have hv : ∀ i, ∀ t ∈ paramDomain (isArc i), curveVelocityWithin F (isArc i) (c' i) t =
      curveVelocityWithin F (isArc i) (c i) t := fun i t ht ↦
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L 1)
      (mfderivWithin_congr (e i) (e i ht))
  have hp : ∀ i, isArc i = true → ∀ b, endParam b ∈ paramDomain (isArc i) := fun i hi b ↦ by
    rw [hi]
    exact endParam_mem_paramDomain b
  have he : ∀ i, isArc i = true → ∀ b, endVelocity F (c' i) b = endVelocity F (c i) b :=
    fun i hi b ↦ by
      have h1 := hv i _ (hp i hi b)
      rw [hi] at h1
      rw [endVelocity, endVelocity, h1]
  have hi : ∀ i, ∀ t ∈ innerDomain (isArc i), c' i t = c i t := fun i t ht ↦
    e i (innerDomain_subset _ ht)
  refine ⟨fun i h0 t ↦ ?_, fun i ↦ (h.contMDiffOn i).congr (e i), fun i t ht ↦ ?_,
    fun i h0 b ↦ ?_, fun i t ht ↦ ?_, fun i j s hs t ht hst ↦ ?_, fun i j k r hr s hs t ht ↦ ?_,
    fun i j h0 h0' a b ↦ ?_⟩
  · have : ∀ t, t ∈ paramDomain (isArc i) := fun t ↦ by
      rw [h0]
      exact mem_univ t
    rw [e i (this _), e i (this _), h.periodic h0]
  · rw [hv i t ht]
    exact h.2.2.1 i t ht
  · rw [he i h0, e i (hp i h0 b)]
    exact h.2.2.2.1 i h0 b
  · rw [hi i t ht]
    exact h.2.2.2.2.1 i t ht
  · rw [hi i s hs, hi j t ht] at hst
    rw [hv i s (innerDomain_subset _ hs), hv j t (innerDomain_subset _ ht)]
    exact h.2.2.2.2.2.1 i j s hs t ht hst
  · rw [hi i r hr, hi j s hs, hi k t ht]
    exact h.2.2.2.2.2.2.1 i j k r hr s hs t ht
  · rw [he i h0, he j h0', e i (hp i h0 a), e j (hp j h0' b)]
    exact h.2.2.2.2.2.2.2 i j h0 h0' a b

/-- The image of a diagram under a map which is an injective immersion at the unmarked interior
points and keeps the ends of the arcs allowed. -/
theorem isTransverseMulticurve_comp (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hinj : InjOn f F.freePoints)
    (hfree : ∀ x ∈ F.freePoints, f x ∈ M.freePoints)
    (himm : ∀ x ∈ F.freePoints, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x))
    (h : IsTransverseMulticurve F isArc c)
    (hend : ∀ i, isArc i = true → ∀ b, f (c i (endParam b)) ∈ M.marked ∧
      endVelocity M (fun t ↦ f (c i t)) b ≠ 0 ∧
      ((𝓡∂ 2).IsBoundaryPoint (f (c i (endParam b))) →
        endVelocity M (fun t ↦ f (c i t)) b 0 ≠ 0))
    (hdir : ∀ i j, isArc i = true → isArc j = true → ∀ a b,
      f (c i (endParam a)) = f (c j (endParam b)) → ¬(i = j ∧ a = b) → ∀ r : ℝ, 0 < r →
        endVelocity M (fun t ↦ f (c i t)) a ≠ r • endVelocity M (fun t ↦ f (c j t)) b) :
    IsTransverseMulticurve M isArc fun i t ↦ f (c i t) := by
  have hd : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x := fun x ↦ hf.mdifferentiableAt (by simp)
  have hc : ∀ i, ∀ t ∈ innerDomain (isArc i),
      curveVelocityWithin M (isArc i) (fun u ↦ f (c i u)) t =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c i t) (curveVelocityWithin F (isArc i) (c i) t) := fun i t ht ↦
    curveVelocityWithin_comp (hd _) ((h.contMDiffOn i _
      (innerDomain_subset _ ht)).mdifferentiableWithinAt (by simp)) (innerDomain_subset _ ht)
  refine ⟨fun i hi ↦ (h.periodic hi).comp f, fun i ↦ hf.comp_contMDiffOn (h.contMDiffOn i),
    fun i t ht ↦ ?_, fun i hi b ↦ ⟨(hend i hi b).1, (hend i hi b).2.2⟩,
    fun i t ht ↦ hfree _ (h.mem_freePoints ht), fun i j s hs t ht hst hne ↦ ?_,
    fun i j k r hr s hs t ht hrs hst ↦ h.2.2.2.2.2.2.1 i j k r hr s hs t ht
      (hinj (h.mem_freePoints hr) (h.mem_freePoints hs) hrs)
      (hinj (h.mem_freePoints hs) (h.mem_freePoints ht) hst), hdir⟩
  · rcases mem_innerDomain_or_eq_endParam ht with hi | ⟨hi, b, rfl⟩
    · rw [hc i t hi]
      exact (map_ne_zero_iff _ (himm _ (h.mem_freePoints hi))).2 (h.2.2.1 i t ht)
    · intro h0
      refine (hend i hi b).2.1 ?_
      rw [hi] at h0
      rw [endVelocity, h0, smul_zero]
  · have e := hinj (h.mem_freePoints hs) (h.mem_freePoints ht) hst
    rw [hc i s hs, hc j t ht, ← e]
    have hli := h.2.2.2.2.2.1 i j s hs t ht e hne
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ LinearIndependent.pair_iff.1 hli a b
      (himm _ (h.mem_freePoints hs) ?_)
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_smul _ a _) (map_smul _ b _)).trans
      (hab.trans (map_zero _).symm))

/-- An immersion of surfaces that takes a boundary point to the boundary takes vectors across the
boundary to vectors across the boundary. -/
theorem mfderiv_apply_zero_ne {x : F.carrier} (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x)
    (himm : Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)) (hx : (𝓡∂ 2).IsBoundaryPoint x)
    (hy : (𝓡∂ 2).IsBoundaryPoint (f x)) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ≠ 0) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v) 0 ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) f x
  have hL : ∀ w, w 0 = 0 → L w 0 = 0 :=
    Canon.Skein.mfderiv_apply_zero_of_isBoundaryPoint hf hx hy
  have himm : Function.Injective L := himm
  change L v 0 ≠ 0
  intro h0
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he : L e 1 ≠ 0 := fun h ↦ by
    have : L e = L 0 := by
      rw [map_zero]
      ext i
      fin_cases i
      · exact hL e (by simp [e])
      · exact h
    simpa [e] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (himm this)
  have : v = (L v 1 / L e 1) • e := himm (by
    rw [map_smul]
    ext i
    fin_cases i
    · simp [h0, hL e (by simp [e])]
    · simp [he])
  exact hv (by rw [this]; simp [e])

/-- The image of a diagram under an injective immersion. -/
theorem isTransverseMulticurve_comp_of_injective (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x))
    (hfree : ∀ x ∈ F.freePoints, f x ∈ M.freePoints) (hint : ∀ x, (𝓡∂ 2).IsInteriorPoint x →
      (𝓡∂ 2).IsInteriorPoint (f x)) (h : IsTransverseMulticurve F isArc c)
    (hend : ∀ i, isArc i = true → ∀ b, f (c i (endParam b)) ∈ M.marked) :
    IsTransverseMulticurve M isArc fun i t ↦ f (c i t) := by
  have hd : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x := fun x ↦ hf.mdifferentiableAt (by simp)
  have hv : ∀ i, isArc i = true → ∀ b, endVelocity M (fun t ↦ f (c i t)) b =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c i (endParam b)) (endVelocity F (c i) b) := fun i hi b ↦
    endVelocity_comp (hd _) (hi ▸ h.contMDiffOn i)
  refine isTransverseMulticurve_comp hf hinj.injOn hfree (fun x _ ↦ himm x) h (fun i hi b ↦
    ⟨hend i hi b, ?_, fun hb ↦ ?_⟩) fun i j hi hj a b hab hne r hr e ↦ ?_
  · rw [hv i hi]
    exact (map_ne_zero_iff _ (himm _)).2 (endVelocity_ne_zero h hi b)
  · have hb' : (𝓡∂ 2).IsBoundaryPoint (c i (endParam b)) := by
      by_contra hc
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hint _ (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hc)) hb
    rw [hv i hi]
    exact mfderiv_apply_zero_ne (hd _) (himm _) hb' hb ((h.2.2.2.1 i hi b).2 hb')
  · have hab' := hinj hab
    rw [hv i hi, hv j hj, ← hab'] at e
    exact h.2.2.2.2.2.2.2 i j hi hj a b hab' hne r hr
      (himm _ (e.trans (map_smul (mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c i (endParam a))) _ _).symm))

/-- Curves whose images form a diagram form a diagram, provided that their inner points and their
ends are allowed; at a boundary point which goes to a boundary point the end is allowed because its
image is. -/
theorem isTransverseMulticurve_of_comp (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hper : ∀ i, isArc i = false → Function.Periodic (c i) 1)
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c i) (paramDomain (isArc i)))
    (hfree : ∀ i, ∀ t ∈ innerDomain (isArc i), c i t ∈ F.freePoints)
    (hend : ∀ i, isArc i = true → ∀ b, c i (endParam b) ∈ F.marked ∧
      ((𝓡∂ 2).IsBoundaryPoint (c i (endParam b)) →
        (𝓡∂ 2).IsBoundaryPoint (f (c i (endParam b))) ∨ endVelocity F (c i) b 0 ≠ 0))
    (h : IsTransverseMulticurve M isArc fun i t ↦ f (c i t)) :
    IsTransverseMulticurve F isArc c := by
  have hd : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x := fun x ↦ hf.mdifferentiableAt (by simp)
  have hv : ∀ i, ∀ t ∈ paramDomain (isArc i),
      curveVelocityWithin M (isArc i) (fun u ↦ f (c i u)) t =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c i t) (curveVelocityWithin F (isArc i) (c i) t) := fun i t ht ↦
    curveVelocityWithin_comp (hd _) ((hc i _ ht).mdifferentiableWithinAt (by simp)) ht
  refine ⟨hper, hc, fun i t ht h0 ↦ h.2.2.1 i t ht ?_, fun i hi b ↦ ⟨(hend i hi b).1, fun hb ↦
    ((hend i hi b).2 hb).elim (fun hb' h0 ↦ (h.2.2.2.1 i hi b).2 hb' ?_) id⟩, hfree,
    fun i j s hs t ht hst hne ↦ ?_,
    fun i j k r hr s hs t ht hrs hst ↦ h.2.2.2.2.2.2.1 i j k r hr s hs t ht
      (congrArg f hrs) (congrArg f hst), fun i j hi hj a b hab hne r hr e ↦ ?_⟩
  · rw [hv i t ht, h0]
    exact map_zero _
  · rw [endVelocity_comp (hd _) (hi ▸ hc i)]
    exact Canon.Skein.mfderiv_apply_zero_of_isBoundaryPoint (hd _) hb hb' _ h0
  · have hli := h.2.2.2.2.2.1 i j s hs t ht (congrArg f hst) hne
    rw [hv i s (innerDomain_subset _ hs), hv j t (innerDomain_subset _ ht), ← hst] at hli
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ LinearIndependent.pair_iff.1 hli a b ?_
    refine Eq.trans ?_ ((congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c i s)) hab).trans (map_zero _))
    exact ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ a _) (map_smul _ b _))).symm
  · refine h.2.2.2.2.2.2.2 i j hi hj a b (congrArg f hab) hne r hr ?_
    rw [endVelocity_comp (hd _) (hi ▸ hc i), endVelocity_comp (hd _) (hj ▸ hc j), e, ← hab]
    exact map_smul (mfderiv (𝓡∂ 2) (𝓡∂ 2) f (c i (endParam a))) _ _

/-- A smooth map carries isotopic diagrams to isotopic diagrams if it carries all diagrams with
ends at the marked points in question to diagrams. -/
theorem isIsotopic_of_image_eq (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hmap : ∀ (n : ℕ) (isArc : Fin n → Bool) (c : Fin n → ℝ → F.carrier),
      IsTransverseMulticurve F isArc c →
      (∀ i, isArc i = true → ∀ b, f (c i (endParam b)) ∈ M.marked) →
        IsTransverseMulticurve M isArc fun i t ↦ f (c i t))
    {E E' : CurveDiagram F} (h : E.IsIsotopic E')
    (hE : ∀ x ∈ E.image ∩ F.marked, f x ∈ M.marked) {D D' : CurveDiagram M}
    (hD : D.image = f '' E.image) (hD' : D'.image = f '' E'.image) : D.IsIsotopic D' := by
  have hex : ∀ E : CurveDiagram F, (∀ x ∈ E.image ∩ F.marked, f x ∈ M.marked) →
      ∃ D : CurveDiagram M, D.image = f '' E.image := fun E hE ↦ by
    refine ⟨⟨E.numCurves, E.isArc, fun i t ↦ f (E.curve i t), hmap _ _ _ E.isTransverse
      fun i hi b ↦ hE _ ⟨E.apply_mem_image i (by rw [hi]; exact endParam_mem_paramDomain b),
        E.isTransverse.end_mem_marked hi b⟩⟩, ?_⟩
    simp only [CurveDiagram.image, CurveDiagram.component, image_iUnion, image_image]
  induction h generalizing D D' with
  | rel E E' h =>
    obtain ⟨Φ, hΦ, himg⟩ := h
    have hi : ∀ (i : Fin E.numCurves), E.isArc i = true → ∀ b,
        f (E.curve i (endParam b)) ∈ M.marked := fun i hi b ↦
      hE _ ⟨E.apply_mem_image i (by rw [hi]; exact endParam_mem_paramDomain b),
        E.isTransverse.end_mem_marked hi b⟩
    let D₀ : CurveDiagram M := ⟨E.numCurves, E.isArc, fun i t ↦ f (E.curve i t),
      hmap _ _ _ E.isTransverse hi⟩
    have h0 : D.image = D₀.image := by
      rw [hD]
      simp only [CurveDiagram.image, CurveDiagram.component, image_iUnion, image_image, D₀]
    refine (CurveDiagram.IsIsotopic.of_image_eq h0).trans _ _ _ (.rel _ _
      ⟨fun i s t ↦ f (Φ i s t), ⟨fun i ↦ hf.comp_contMDiffOn (hΦ.1 i), fun s ↦ hmap _ _ _ (hΦ.2.1 s)
        fun i h b ↦ ?_, fun i t ht ↦ congrArg f (hΦ.2.2 i ht)⟩, ?_⟩)
    · rw [hΦ.apply_endParam h b s]
      exact hi i h b
    · rw [hD', ← himg]
      simp only [image_iUnion, image_image, D₀]
  | refl E => exact .of_image_eq (hD.trans hD'.symm)
  | symm E E' h ih => exact (ih (CurveDiagram.IsIsotopic.image_inter_marked h ▸ hE) hD' hD).symm _ _
  | trans E₁ E₂ E₃ h _ ih ih' =>
    have hE₂ : ∀ x ∈ E₂.image ∩ F.marked, f x ∈ M.marked :=
      CurveDiagram.IsIsotopic.image_inter_marked h ▸ hE
    obtain ⟨D₂, hD₂⟩ := hex E₂ hE₂
    exact (ih hE hD hD₂).trans _ _ _ (ih' hE₂ hD₂ hD')

end Published.Links.IntegerLamination
