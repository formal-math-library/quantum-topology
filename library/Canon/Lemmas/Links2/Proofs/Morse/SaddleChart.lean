/-
Saddle charts of functions on 4-manifolds and oriented Morse charts.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Bordism.MorseChart
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleLevelTubes
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleTurn
import Canon.Published2.Morse.OrientedChart

/-!
# Saddle charts and oriented Morse charts

A saddle chart of the proofs is a map `g` to an oriented 4-manifold from an open set of pairs
`(z, w)` of complex numbers, in which a function is `c - |z|² + |w|²`.  In the coordinates
`(Im z, Re z, Re w, Im w)` its inverse is an official oriented Morse chart of index two.

## Main result

* `Published2.Links.Morse.isOrientedSaddleChart_iff`
-/

open Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Morse

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X]

/-- The coordinates `(Im z, Re z, Re w, Im w)` of a pair `(z, w)` of complex numbers. -/
def saddleCoordinates : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.im, p.1.re, p.2.re, p.2.im]
      invFun := fun v => (⟨v 1, v 0⟩, ⟨v 2, v 3⟩)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

/-- A map with bijective differential preserves the standard orientation of Euclidean space at a
point when it carries the standard basis to a positive frame. -/
theorem preservesOrientationAt_iff_frame {oX : Canon.ManifoldOrientation (𝓡 4) X}
    {G : EuclideanSpace ℝ (Fin 4) → X} {v : EuclideanSpace ℝ (Fin 4)}
    (hb : Function.Bijective (Canon.differential (𝓡 4) (𝓡 4) G v)) :
    Canon.PreservesOrientationAt (Canon.standardOrientation 4) oX G v ↔
      Canon.IsPositiveTangentFrame oX fun k : Fin 4 => tangentMap (𝓡 4) (𝓡 4) G
        ⟨v, EuclideanSpace.single k (1 : ℝ)⟩ := by
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hstd : Canon.IsPositiveFrame ((Canon.standardOrientation 4).orient v)
      fun i => EuclideanSpace.single (Fin.cast h4 i) (1 : ℝ) := by
    have h := Canon.isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 4)
      ℝ).toBasis.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm))
    refine (iff_of_eq (congrArg _ (funext fun i => ?_))).1 h
    simp
  constructor
  · rintro ⟨h, hA⟩
    exact ⟨G v, h4, fun _ => rfl, (hA _).1 hstd⟩
  · rintro ⟨x, h, hx, hpos⟩
    obtain rfl : G v = x := hx 0
    refine (Canon.preservesOrientationAt_or_neg hb).resolve_right fun hneg => ?_
    exact hpos.not_neg ((hneg.2 _).1 hstd)

omit [IsManifold (𝓡 4) ∞ X] in
/-- A local diffeomorphism from pairs of complex numbers is differentiable in the coordinates. -/
theorem mdifferentiableAt_comp_symm {g : ℂ × ℂ → X} {p : ℂ × ℂ}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ g p) :
    MDifferentiableAt (𝓡 4) (𝓡 4) (g ∘ saddleCoordinates.symm) (saddleCoordinates p) := by
  refine MDifferentiableAt.comp _ ?_
    (saddleCoordinates.symm.contDiff.contMDiff.mdifferentiable one_ne_zero _)
  rw [saddleCoordinates.symm_apply_apply]
  exact hg.mdifferentiableAt (by simp)

/-- A local diffeomorphism from pairs of complex numbers preserves the standard orientation, in the
coordinates `(Im z, Re z, Re w, Im w)`, exactly when it carries the turned axes of the first plane
and the axes of the second to a positive frame. -/
theorem preservesOrientationAt_comp_iff {oX : Canon.ManifoldOrientation (𝓡 4) X} {g : ℂ × ℂ → X}
    {p : ℂ × ℂ} (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ g p) :
    Canon.PreservesOrientationAt (Canon.standardOrientation 4) oX (g ∘ saddleCoordinates.symm)
        (saddleCoordinates p) ↔
      Canon.IsPositiveTangentFrame oX fun k => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g
        ⟨p, (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] k : ℂ × ℂ)⟩ := by
  obtain ⟨v, rfl⟩ := saddleCoordinates.symm.surjective p
  rw [saddleCoordinates.apply_symm_apply]
  have hL : IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ saddleCoordinates.symm v :=
    saddleCoordinates.symm.toDiffeomorph.isLocalDiffeomorph v
  have hframe (k : Fin 4) : saddleCoordinates.symm (EuclideanSpace.single k (1 : ℝ)) =
      ![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] k := by
    fin_cases k <;> simp [saddleCoordinates, Complex.ext_iff]
  rw [preservesOrientationAt_iff_frame
    (Canon.bijective_differential (hL.comp _ _ hg) (by simp))]
  refine iff_of_eq (congrArg _ (funext fun k => ?_))
  rw [tangentMap_comp_at _ (hg.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp))]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv (𝓡 4) 𝓘(ℝ, ℂ × ℂ) saddleCoordinates.symm v _ = _
  rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  exact hframe k

/-- **Saddle charts.**  A map from pairs of complex numbers to an oriented 4-manifold is a saddle
chart of a function exactly when, on the domain of saddle charts and in the coordinates
`(Im z, Re z, Re w, Im w)`, it is the inverse of an official oriented Morse chart of index two at a
point with the critical value. -/
theorem isOrientedSaddleChart_iff (oX : Canon.ManifoldOrientation (𝓡 4) X) (f : X → ℝ)
    (δ lo hi c : ℝ) (g : ℂ × ℂ → X) :
    Canon.IsOrientedSaddleChart oX f δ lo hi c g ↔ 0 < δ ∧ c ∈ Ioo lo hi ∧ f (g 0) = c ∧
      ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)),
        Published2.Morse.IsOrientedMorseChart (Manifold.Orientation.ofOther oX) f (g 0) 2 φ ∧
          φ.target = saddleCoordinates '' Canon.saddleDomain δ lo hi c ∧
          ∀ p ∈ Canon.saddleDomain δ lo hi c, φ.symm (saddleCoordinates p) = g p := by
  have hquad (p : ℂ × ℂ) : ∑ i : Fin 4, (if (i : ℕ) < 2 then -saddleCoordinates p i ^ 2 else
      saddleCoordinates p i ^ 2) = -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    simp only [Fin.sum_univ_four, saddleCoordinates]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    ring
  have hzero (hδ : 0 < δ) (hc : c ∈ Ioo lo hi) : (0 : ℂ × ℂ) ∈ Canon.saddleDomain δ lo hi c := by
    simpa [Canon.saddleDomain] using ⟨hδ, hc⟩
  have heuclid : Manifold.Orientation.euclidean 4 =
      Manifold.Orientation.ofOther (Canon.standardOrientation 4) := by
    rw [← Manifold.Orientation.toOther_euclidean, Manifold.Orientation.ofOther_toOther]
  constructor
  · intro h
    have h0 := hzero h.width_pos h.value_mem
    have hval : f (g 0) = c := by simpa using h.height 0 h0
    let Φ := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn
      (fun p => h.isLocalDiffeomorphAt p p.2) h.injOn (Canon.isOpen_saddleDomain δ lo hi c)
    let φ := Φ.toOpenPartialHomeomorph.symm.transHomeomorph saddleCoordinates.toHomeomorph
    have hφ {p : ℂ × ℂ} (hp : p ∈ Canon.saddleDomain δ lo hi c) : φ (g p) = saddleCoordinates p :=
      congrArg saddleCoordinates (Φ.left_inv hp)
    have hsource {x : X} (hx : x ∈ φ.source) : ∃ p ∈ Canon.saddleDomain δ lo hi c, g p = x :=
      ⟨Φ.symm x, Φ.map_target hx, Φ.right_inv hx⟩
    have hc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ φ.source :=
      saddleCoordinates.contDiff.contMDiff.comp_contMDiffOn Φ.contMDiffOn_invFun
    refine ⟨h.width_pos, h.value_mem, hval, φ, ⟨⟨⟨hc, ?_, ?_, ?_⟩, by norm_num, fun x hx => ?_⟩,
      fun x hx => ?_⟩, ?_, ?_⟩
    · exact Φ.contMDiffOn_toFun.comp saddleCoordinates.symm.contDiff.contMDiff.contMDiffOn
        fun v hv => hv
    · exact Φ.map_source h0
    · rw [hφ h0, map_zero]
    · obtain ⟨p, hp, rfl⟩ := hsource hx
      rw [hφ hp, hquad, hval, h.height p hp]
      ring
    · obtain ⟨p, hp, rfl⟩ := hsource hx
      have hp' : saddleCoordinates.symm (saddleCoordinates p) = p :=
        saddleCoordinates.symm_apply_apply p
      have hx' : (g ∘ saddleCoordinates.symm) (saddleCoordinates p) = g p := congrArg g hp'
      rw [heuclid, Manifold.Orientation.preservesAt_iff_other]
      have key := Canon.PreservesOrientationAt.of_comp_right (g := φ) (x := saddleCoordinates p)
        ((preservesOrientationAt_comp_iff (h.isLocalDiffeomorphAt p hp)).2 (h.oriented p hp))
        ((Canon.preservesOrientationAt_id _).congr ?_) ?_
        (mdifferentiableAt_comp_symm (h.isLocalDiffeomorphAt p hp))
      · rw [hx'] at key
        exact key
      · have hS := (Canon.isOpen_saddleDomain δ lo hi c).preimage saddleCoordinates.symm.continuous
        filter_upwards [hS.mem_nhds (hp'.symm ▸ hp :
          saddleCoordinates p ∈ saddleCoordinates.symm ⁻¹' _)] with v hv
        exact (hφ hv).trans (saddleCoordinates.apply_symm_apply v)
      · rw [hx']
        exact (hc.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    · exact (saddleCoordinates.toEquiv.image_eq_preimage_symm _).symm
    · exact fun p _ => congrArg g (saddleCoordinates.symm_apply_apply p)
  · rintro ⟨hδ, hc, hval, φ, h, htarget, hφ⟩
    have hmem {p : ℂ × ℂ} (hp : p ∈ Canon.saddleDomain δ lo hi c) :
        saddleCoordinates p ∈ φ.target := htarget ▸ mem_image_of_mem _ hp
    have hd {p : ℂ × ℂ} (hp : p ∈ Canon.saddleDomain δ lo hi c) :
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ g p := by
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := φ.symm ∘ saddleCoordinates) ?_ ?_
      · exact (saddleCoordinates.toDiffeomorph.isLocalDiffeomorph p).comp _ _
          (Manifold.isLocalDiffeomorphAt_of_contMDiffOn h.contMDiffOn_symm h.contMDiffOn (hmem hp))
      · filter_upwards [(Canon.isOpen_saddleDomain δ lo hi c).mem_nhds hp] with q hq
        exact (hφ q hq).symm
    refine ⟨hδ, hc, fun p hp => hd hp, fun p hp q hq e => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [← hφ p hp, ← hφ q hq] at e
      exact saddleCoordinates.injective (φ.symm.injOn (hmem hp) (hmem hq) e)
    · rw [← hφ p hp, h.apply_eq _ (φ.map_target (hmem hp)), φ.right_inv (hmem hp), hquad, hval]
      ring
    · refine (preservesOrientationAt_comp_iff (hd hp)).1 ?_
      have hx := φ.map_target (hmem hp)
      have hpres := h.preservesAt _ hx
      rw [heuclid, Manifold.Orientation.preservesAt_iff_other] at hpres
      have key := Canon.PreservesOrientationAt.of_comp_right (g := g ∘ saddleCoordinates.symm)
        (o := oX) (o' := Canon.standardOrientation 4) (o'' := oX) hpres
        ((Canon.preservesOrientationAt_id _).congr ?_) ?_
        ((h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
      · rw [φ.right_inv (hmem hp)] at key
        exact key
      · filter_upwards [φ.open_source.mem_nhds hx] with y hy
        obtain ⟨q, hq, hqy⟩ : φ y ∈ saddleCoordinates '' Canon.saddleDomain δ lo hi c :=
          htarget ▸ φ.map_source hy
        show g (saddleCoordinates.symm (φ y)) = y
        rw [← hqy, saddleCoordinates.symm_apply_apply, ← hφ q hq, hqy, φ.left_inv hy]
      · rw [φ.right_inv (hmem hp)]
        exact mdifferentiableAt_comp_symm (hd hp)

end Published2.Links.Morse
