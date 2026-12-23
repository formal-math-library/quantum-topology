import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Charts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Straighten
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Wall.SumCollapse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Structures

/-!
# The pair of a blow-up

A pair without a puncture at the blown-up point is made standard near it.  Carried to the
blow-up it is then multiplication by `i` in both charts near the exceptional sphere, so it
extends over the sphere as that.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.exists_pair`: the pair on
  the blow-up. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Metric BordismB Kirby Kirby.ProjectivePlane

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.LoopSurgery

open FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp (C2 planeChart collapseAt affineCoord)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

/-- A structure written as the complex one is one inducing the orientation. -/
theorem structure_of_eq_complexTube {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {f : EuclideanSpace ℝ (Fin 4) → X}
    (hA : IsTubeReading oX f (ballFrame f)) (v : EuclideanSpace ℝ (Fin 4))
    (L : TangentSpace (𝓡∂ 4) (f v) →L[ℝ] TangentSpace (𝓡∂ 4) (f v))
    (e : L = tubeWrite (ballFrame f v) complexTube) :
    (∀ w, L (L w) = -w) ∧ InducesOrientationAt oX (f v) L := by
  subst e
  exact structure_of_tubeWrite hA v (M := complexTube) complexTube_sq isPositiveTubeMap_complexTube

/-- A one-to-one map with a tube reading has a field which is the complex one in that reading. -/
theorem exists_complexField {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {f : EuclideanSpace ℝ (Fin 4) → X}
    (hA : IsTubeReading oX f (ballFrame f)) (hi : Injective f) :
    ∃ c : ∀ y : X, TangentSpace (𝓡∂ 4) y →L[ℝ] TangentSpace (𝓡∂ 4) y,
      ∀ v a : EuclideanSpace ℝ (Fin 4), c (f v) (mfderiv (𝓡 4) (𝓡∂ 4) f v a) =
        mfderiv (𝓡 4) (𝓡∂ 4) f v (complexR4 a) := by
  refine ⟨fun y => (tubeWrite (ballFrame f (invFun f y)) complexTube :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)), fun v a => ?_⟩
  have key : ∀ w, w = v →
      (tubeWrite (ballFrame f w) complexTube :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) =
        tubeWrite (ballFrame f v) complexTube := fun w hw => by rw [hw]
  show (tubeWrite (ballFrame f (invFun f (f v))) complexTube :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) _ = _
  rw [key _ (leftInverse_invFun hi v)]
  exact tubeWrite_complexTube hA a

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {A B : ClosedOrientedManifold 3} {W W' : BordismB A B} {i : R4 → W.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : reversedPlane.carrier → W'.carrier}

/-- The bordism less the point has open image. -/
theorem isOpen_image_left (h : IsBlowUp W W' i j₁ j₂) : IsOpen (j₁ '' {i 0}ᶜ) := by
  simpa [Set.range_domRestrict] using
    (HandleCalculus.Wall.isNeck_of_sumData h).emb₁.isOpen_range

/-- The differential of a chart in four-space. -/
theorem mfderiv_chartMap_comp (h : IsBlowUp W W' i j₁ j₂) {k : Fin 3} (hk : k ≠ 2) (v a : R4) :
    (mfderiv (𝓡 4) (𝓡∂ 4) (chartMap j₂ k ∘ toR4.symm) v a : R4) =
      mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) (chartMap j₂ k) (toR4.symm v) (toR4.symm a) := by
  rw [mfderiv_comp v ((h.isLocalDiffeomorph_chartMap hk _).mdifferentiableAt (by simp))
    toR4.symm.hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
    toR4.symm.hasFDerivAt.hasMFDerivAt.mfderiv]
  rfl

/-- Each chart carries a field which is multiplication by `i` at all of its points. -/
theorem exists_isComplexAt (h : IsBlowUp W W' i j₁ j₂) {k : Fin 3} (hk : k ≠ 2) :
    ∃ c, ∀ q, IsComplexAt j₂ c k q := by
  have hf : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ (chartMap j₂ k ∘ toR4.symm) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (toR4.symm.toDiffeomorph.isLocalDiffeomorph v)
      (h.isLocalDiffeomorph_chartMap hk _)
  obtain ⟨c, hc⟩ := exists_complexField (isTubeReading_ballFrame hf (h.preserves_chartMap hk))
    ((h.injective_chartMap hk).comp toR4.symm.injective)
  refine ⟨c, fun q a => ?_⟩
  obtain ⟨p, rfl⟩ := toR4.symm.surjective q
  obtain ⟨b, rfl⟩ := toR4.symm.surjective a
  have e' : toR4.symm (complexR4 b) = Complex.I • toR4.symm b :=
    toR4.injective ((toR4.apply_symm_apply _).trans
      ((congrArg complexR4 (toR4.apply_symm_apply b)).symm.trans (complexR4_toR4 _)))
  have e := hc p b
  rw [h.mfderiv_chartMap_comp hk, h.mfderiv_chartMap_comp hk, e'] at e
  exact e

/-- The inverse of the gluing map inverts its differential. -/
theorem mfderiv_invFunOn_left [Nonempty W.carrier] (h : IsBlowUp W W' i j₁ j₂) {x : W.carrier}
    (hx : x ≠ i 0) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (invFunOn j₁ {i 0}ᶜ) (j₁ x) ∧ ∀ u : R4,
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (invFunOn j₁ {i 0}ᶜ) (j₁ x)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x u) : R4) = u := by
  have hL : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ x := h.smooth₁ ⟨x, hx⟩
  have hA : IsOpen ({i 0}ᶜ : Set W.carrier) := isOpen_compl_singleton
  have hLx : hL.localInverse (j₁ x) = x := hL.localInverse_left_inv hL.localInverse_mem_target
  have hev : invFunOn j₁ {i 0}ᶜ =ᶠ[𝓝 (j₁ x)] hL.localInverse := by
    filter_upwards [hL.localInverse.open_source.mem_nhds hL.localInverse_mem_source,
      hL.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
        (hA.mem_nhds (show hL.localInverse (j₁ x) ∈ ({i 0}ᶜ : Set W.carrier) from
          hLx.symm ▸ hx))] with z hz hzc
    have hr : j₁ (hL.localInverse z) = z := hL.localInverse_right_inv hz
    exact h.injOn₁ (invFunOn_mem (f := j₁) ⟨_, hzc, hr⟩) hzc
      ((invFunOn_eq (f := j₁) ⟨_, hzc, hr⟩).trans hr.symm)
  have hs : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (invFunOn j₁ {i 0}ᶜ) (j₁ x) :=
    hL.localInverse_contMDiffAt.congr_of_eventuallyEq hev
  refine ⟨hs, fun u => ?_⟩
  have hd : (mfderiv (𝓡∂ 4) (𝓡∂ 4) (invFunOn j₁ {i 0}ᶜ ∘ j₁) x u : R4) = u := by
    have h1 : invFunOn j₁ {i 0}ᶜ ∘ j₁ =ᶠ[𝓝 x] id :=
      eventually_of_mem (hA.mem_nhds hx) fun z hz => h.injOn₁.leftInvOn_invFunOn hz
    rw [h1.mfderiv_eq, mfderiv_id]
    rfl
  rwa [mfderiv_comp x (hs.mdifferentiableAt (by simp))
    (hL.contMDiffAt.mdifferentiableAt (by simp))] at hd

/-- **A pair goes to a blow-up**: when the blown-up point is no puncture, the structure is joined
off it and the punctures, within the ball, to one which the gluing map carries to a pair on the
blow-up that is multiplication by `i` in both charts on the exceptional sphere. -/
theorem exists_pair (h : IsBlowUp W W' i j₁ j₂) (S : AlmostComplexPair W.orientation)
    (h0 : i 0 ∉ S.punctures) :
    ∃ (S' : AlmostComplexPair W'.orientation)
      (H : ℝ → ∀ x : W.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x),
      IsAlmostComplexFamilyOn W.orientation ((S.punctures : Set W.carrier) ∪ {i 0})ᶜ H ∧
      (∀ x ∈ ((S.punctures : Set W.carrier) ∪ {i 0})ᶜ, j₁ x ∉ S'.punctures ∧ H 0 x = S.J x ∧
        ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x (H 1 x v) =
          S'.J (j₁ x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x v)) ∧
      (∀ x ∉ range i, ∀ t, H t x = S.J x) ∧
      ∀ (k : Fin 3) (q : C2), k ≠ 2 → q.2 = 0 →
        chartMap j₂ k q ∉ S'.punctures ∧ IsComplexAt j₂ S'.J k q := by
  classical
  obtain ⟨H, r, hr, hH, hH0, hHout, hH1⟩ := exists_straightened h.left h.left_inj h.preserves S h0
  set U : Set W.carrier := ((S.punctures : Set W.carrier) ∪ {i 0})ᶜ with hU
  have hUmem : ∀ {x}, x ∈ U → x ∉ S.punctures ∧ x ≠ i 0 := fun hx =>
    ⟨fun hc => hx (Or.inl hc), fun hc => hx (Or.inr hc)⟩
  have hHU : IsAlmostComplexFamilyOn W.orientation U H :=
    ⟨hH.1.mono (prod_mono_right (preimage_mono (compl_subset_compl.2 subset_union_left))),
      fun t ht x hx => hH.2 t ht x (hUmem hx).1⟩
  have : Nonempty W.carrier := ⟨i 0⟩
  let g : W'.carrier → W.carrier := invFunOn j₁ {i 0}ᶜ
  have hg : ∀ x, x ≠ i 0 → g (j₁ x) = x := fun x hx => h.injOn₁.leftInvOn_invFunOn hx
  let P' : Finset W'.carrier := S.punctures.image j₁
  have hPne : ∀ x ∈ S.punctures, x ≠ i 0 := fun x hx e => h0 (e ▸ hx)
  have hPA : (P' : Set W'.carrier) ⊆ j₁ '' {i 0}ᶜ := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact mem_image_of_mem _ (hPne x hx)
  have hP' : ∀ {x}, x ≠ i 0 → (j₁ x ∈ P' ↔ x ∈ S.punctures) := fun {x} hx =>
    ⟨fun hm => by
      obtain ⟨x', hx', e⟩ := Finset.mem_image.1 hm
      exact h.injOn₁ (hPne x' hx') hx e ▸ hx', fun hm => Finset.mem_image_of_mem _ hm⟩
  let f : Fin 3 → R4 → W'.carrier := fun k => chartMap j₂ k ∘ toR4.symm
  have hfd : ∀ k, k ≠ 2 → IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ (f k) := fun k hk v =>
    IsLocalDiffeomorphAt.comp _ _ (toR4.symm.toDiffeomorph.isLocalDiffeomorph v)
      (h.isLocalDiffeomorph_chartMap hk _)
  have hfi : ∀ k, k ≠ 2 → Injective (f k) := fun k hk =>
    (h.injective_chartMap hk).comp toR4.symm.injective
  have hfA : ∀ k, k ≠ 2 → IsTubeReading W'.orientation (f k) (ballFrame (f k)) := fun k hk =>
    isTubeReading_ballFrame (hfd k hk) (h.preserves_chartMap hk)
  obtain ⟨c₀, hc₀⟩ := h.exists_isComplexAt (k := 0) (by decide)
  obtain ⟨c₁, hc₁⟩ := h.exists_isComplexAt (k := 1) (by decide)
  let J' : ∀ y : W'.carrier, TangentSpace (𝓡∂ 4) y →L[ℝ] TangentSpace (𝓡∂ 4) y := fun y =>
    if y ∈ P' then 0 else if y ∈ j₁ '' {i 0}ᶜ then
      ((mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (g y)).comp ((H 1 (g y)).comp
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (g y)).inverse) : R4 →L[ℝ] R4)
    else if y ∈ range (f 1) then c₁ y else c₀ y
  have hdinv : ∀ {x}, x ≠ i 0 →
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x).IsInvertible := fun {x} hx =>
    ⟨(IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (h.smooth₁ ⟨x, hx⟩) (by simp)),
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe _ _⟩
  have hleft : ∀ x, x ≠ i 0 → x ∉ S.punctures → ∀ u : R4,
      (J' (j₁ x) : R4 →L[ℝ] R4) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x u) =
        mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x (H 1 x u) := fun x hx hxP u => by
    have hJ : (J' (j₁ x) : R4 →L[ℝ] R4) = (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (g (j₁ x))).comp
        ((H 1 (g (j₁ x))).comp (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (g (j₁ x))).inverse) :=
      (if_neg (mt (hP' hx).1 hxP)).trans (if_pos ⟨x, hx, rfl⟩)
    rw [hJ]
    show (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (g (j₁ x))) ((H 1 (g (j₁ x)))
      ((mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (g (j₁ x))).inverse (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x u))) = _
    rw [hg x hx]
    exact congrArg (fun w : R4 => mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x (H 1 x w))
      ((hdinv hx).inverse_apply_self u)
  -- the charts near the sphere
  have hnear : ∀ (k : Fin 3) (q : C2), k ≠ 2 → ‖toR4 (collapseAt k q)‖ < r →
      chartMap j₂ k q ∉ P' ∧ IsComplexAt j₂ J' k q := by
    intro k q hk hq
    by_cases hq2 : q.2 = 0
    · have hn := h.notMem_image_left hk hq2
      have hnP : chartMap j₂ k q ∉ P' := fun hm => hn (hPA hm)
      refine ⟨hnP, ?_⟩
      by_cases hr1 : chartMap j₂ k q ∈ range (f 1)
      · have hJ : J' (chartMap j₂ k q) = c₁ (chartMap j₂ k q) :=
          (if_neg hnP).trans ((if_neg hn).trans (if_pos hr1))
        suffices IsComplexAt j₂ c₁ k q by
          intro a
          exact (DFunLike.congr_fun hJ _).trans (this a)
        rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp_all) with rfl | rfl
        · obtain ⟨v, hv⟩ := hr1
          obtain ⟨hv1, rfl⟩ := h.eq_transition (q := toR4.symm v) hv
          exact (h.isComplexAt_transition hv1).1 (hc₁ _)
        · exact hc₁ q
      · obtain rfl : k = 0 := by
          fin_cases k
          · rfl
          · exact absurd ⟨toR4 q, by simp [f]⟩ hr1
          · exact absurd rfl hk
        have hJ : J' (chartMap j₂ 0 q) = c₀ (chartMap j₂ 0 q) :=
          (if_neg hnP).trans ((if_neg hn).trans (if_neg hr1))
        exact fun a => (DFunLike.congr_fun hJ _).trans (hc₀ q a)
    · have hne := collapseAt_ne hk hq2
      obtain ⟨hvP, hvJ⟩ := hH1 _ hq
      refine ⟨fun hm => hvP ((hP' (h.ball_ne hne)).1 (h.chartMap_eq hk hq2 ▸ hm)), fun a => ?_⟩
      have key : ∀ y, y = chartMap j₂ k q →
          (J' y : R4 →L[ℝ] R4) = J' (chartMap j₂ k q) := fun y hy => by rw [hy]
      have kJ := key _ (h.chartMap_eq hk hq2).symm
      rw [← kJ, h.mfderiv_chartMap hk hq2, h.mfderiv_chartMap hk hq2]
      refine (hleft _ (h.ball_ne hne) hvP _).trans (congrArg
        (fun w : R4 => mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (i (toR4 (collapseAt k q))) w) ?_)
      refine (hvJ _).trans ?_
      rw [complexR4_toR4, fderiv_collapseAt_smul]
  have hwrite : ∀ (k : Fin 3) (v : R4), k ≠ 2 →
      ‖toR4 (collapseAt k (toR4.symm v))‖ < r →
      J' (f k v) = tubeWrite (ballFrame (f k) v) complexTube := fun k v hk hv => by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨a, rfl⟩ := ((hfd k hk v).mfderivToContinuousLinearEquiv (by simp)).surjective w
    refine Eq.trans ?_ (tubeWrite_complexTube (hfA k hk) a).symm
    show J' (f k v) (mfderiv (𝓡 4) (𝓡∂ 4) (f k) v a) = _
    have e := fun b : R4 => h.mfderiv_chartMap_comp hk v b
    refine (congrArg (J' (f k v) : R4 →L[ℝ] R4) (e a)).trans
      (((hnear k (toR4.symm v) hk hv).2 (toR4.symm a)).trans (Eq.trans ?_ (e _).symm))
    exact congrArg _ (toR4.symm_apply_apply _).symm
  have hout : ∀ y, y ∉ P' → y ∉ j₁ '' {i 0}ᶜ → ∃ k v, k ≠ 2 ∧ f k v = y ∧
      ‖toR4 (collapseAt k (toR4.symm v))‖ < r := fun y _ hy => by
    rcases h.exists_eq y with ⟨x, hx, rfl⟩ | ⟨k, q, hk, rfl⟩
    · exact absurd (mem_image_of_mem j₁ hx) hy
    · refine ⟨k, toR4 q, hk, by simp [f], ?_⟩
      have hq2 : q.2 = 0 := by
        by_contra hq2
        exact hy ⟨_, h.ball_ne (collapseAt_ne hk hq2), (h.chartMap_eq hk hq2).symm⟩
      simp [collapseAt_eq_zero k hq2, hr]
  -- continuity
  have hA : IsOpen ({i 0}ᶜ : Set W.carrier) := isOpen_compl_singleton
  have hP'c : IsOpen ((P' : Set W'.carrier)ᶜ) := P'.finite_toSet.isClosed.isOpen_compl
  have hO : IsOpen (j₁ '' {i 0}ᶜ ∩ (P' : Set W'.carrier)ᶜ) := h.isOpen_image_left.inter hP'c
  have hproj : Continuous fun p : TangentBundle (𝓡∂ 4) W'.carrier => p.1 :=
    FiberBundle.continuous_proj _ _
  have hΦ : ∀ p : TangentBundle (𝓡∂ 4) W'.carrier, p.1 ∈ j₁ '' {i 0}ᶜ ∩ (P' : Set W'.carrier)ᶜ →
      ContinuousAt (fun q : TangentBundle (𝓡∂ 4) W'.carrier =>
        (⟨q.1, J' q.1 q.2⟩ : TangentBundle (𝓡∂ 4) W'.carrier)) p := by
    rintro ⟨y, v⟩ hy
    have hmem : ∀ z ∈ j₁ '' {i 0}ᶜ ∩ (P' : Set W'.carrier)ᶜ, g z ∈ U ∧ j₁ (g z) = z := by
      rintro _ ⟨⟨x, hx, rfl⟩, hxP⟩
      rw [hg x hx]
      exact ⟨fun hc => hc.elim (fun hc => hxP ((hP' hx).2 hc)) hx, rfl⟩
    have hgs : ∀ z ∈ j₁ '' {i 0}ᶜ, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) 1 g z := by
      rintro _ ⟨x, hx, rfl⟩
      exact (h.mfderiv_invFunOn_left hx).1.of_le (by simp)
    let Q : Set (TangentBundle (𝓡∂ 4) W'.carrier) :=
      Bundle.TotalSpace.proj ⁻¹' (j₁ '' {i 0}ᶜ ∩ (P' : Set W'.carrier)ᶜ)
    have hQ : Q ∈ 𝓝 (⟨y, v⟩ : TangentBundle (𝓡∂ 4) W'.carrier) :=
      (hO.preimage hproj).mem_nhds hy
    have h1 := continuousAt_tangentMap h.isOpen_image_left hgs
      (p := (⟨y, v⟩ : TangentBundle (𝓡∂ 4) W'.carrier)) hy.1
    have h2 : ContinuousAt (fun p : TangentBundle (𝓡∂ 4) W'.carrier =>
        (⟨g p.1, H 1 (g p.1) (tangentMap (𝓡∂ 4) (𝓡∂ 4) g p).2⟩ :
          TangentBundle (𝓡∂ 4) W.carrier)) ⟨y, v⟩ := by
      refine ContinuousWithinAt.continuousAt ?_ hQ
      exact (hHU.1 (1, tangentMap (𝓡∂ 4) (𝓡∂ 4) g ⟨y, v⟩)
        ⟨right_mem_Icc.2 zero_le_one, (hmem y hy).1⟩).comp
        (f := fun p => ((1 : ℝ), tangentMap (𝓡∂ 4) (𝓡∂ 4) g p))
        (continuousAt_const.prodMk h1).continuousWithinAt
        fun p hp => ⟨right_mem_Icc.2 zero_le_one, (hmem p.1 hp).1⟩
    have h3 := ContinuousAt.comp_of_eq (g := tangentMap (𝓡∂ 4) (𝓡∂ 4) j₁)
      (continuousAt_tangentMap hA
        (fun z hz => (IsLocalDiffeomorphAt.contMDiffAt (h.smooth₁ ⟨z, hz⟩)).of_le (by simp))
        (p := (⟨g y, H 1 (g y) (tangentMap (𝓡∂ 4) (𝓡∂ 4) g ⟨y, v⟩).2⟩ :
          TangentBundle (𝓡∂ 4) W.carrier)) (hUmem (hmem y hy).1).2) h2 rfl
    refine h3.congr (eventually_of_mem hQ fun p hp => ?_)
    obtain ⟨hgU, hgy⟩ := hmem p.1 hp
    refine tangentBundle_mk_eq hgy ?_
    have key : ∀ z, z = p.1 → (J' z : R4 →L[ℝ] R4) = J' p.1 := fun z hz => by rw [hz]
    rw [← key _ hgy]
    obtain ⟨u, hu⟩ := ((hdinv (hUmem hgU).2).bijective).2 (p.2 : R4)
    refine Eq.trans ?_ ((hleft _ (hUmem hgU).2 (hUmem hgU).1 u).symm.trans
      (congrArg (J' (j₁ (g p.1)) : R4 →L[ℝ] R4) hu))
    refine congrArg (fun u : R4 => mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (g p.1) (H 1 (g p.1) u)) ?_
    have e₁ : (mfderiv (𝓡∂ 4) (𝓡∂ 4) g p.1 (p.2 : R4) : R4) =
        mfderiv (𝓡∂ 4) (𝓡∂ 4) g p.1 (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (g p.1) u : R4) :=
      congrArg (fun w : R4 => (mfderiv (𝓡∂ 4) (𝓡∂ 4) g p.1 w : R4)) hu.symm
    have e₂ : ∀ z, z = j₁ (g p.1) →
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) g z (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (g p.1) u : R4) : R4) = u :=
      fun z hz => by subst hz; exact (h.mfderiv_invFunOn_left (hUmem hgU).2).2 u
    exact e₁.trans (e₂ _ hgy.symm)
  refine ⟨⟨P', fun y hy => ?_, J', fun y hy => if_pos hy, fun q hq => ?_, fun t ht y hy => ?_⟩, H,
    hHU, fun x hx => ⟨mt (hP' (hUmem hx).2).1 (hUmem hx).1, hH0 x (hUmem hx).1,
      fun v => (hleft x (hUmem hx).2 (hUmem hx).1 v).symm⟩, hHout,
    fun k q hk hq => hnear k q hk (by simp [collapseAt_eq_zero k hq, hr])⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hd : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ x := h.smooth₁ ⟨x, hPne x hx⟩
    exact (hd.isInteriorPoint_iff (by simp)).1 (S.isInterior x hx)
  · by_cases hy : q.2.1 ∈ j₁ '' {i 0}ᶜ
    · exact ((hΦ q.2 ⟨hy, hq.2⟩).comp continuousAt_snd).continuousWithinAt
    · obtain ⟨k, v, hk, hv, hvr⟩ := hout _ hq.2 hy
      have hR : IsOpen {v : R4 | ‖toR4 (collapseAt k (toR4.symm v))‖ < r} :=
        isOpen_lt (toR4.continuous.comp ((contDiff_collapseAt k).continuous.comp
          toR4.symm.continuous)).norm continuous_const
      refine continuousWithinAt_of_readings (hfA k hk)
        (.of_continuous_injective_isOpenMap (hfd k hk).contMDiff.continuous (hfi k hk)
          (hfd k hk).isOpenMap) (K := fun _ => complexTube) (H := fun _ => J')
        continuousOn_const ((hfd k hk).isOpenMap _ hR) (image_subset_range _ _)
        (fun _ _ w _ hw => ?_) hq ⟨v, hvr, hv⟩
      obtain ⟨w', hw', e⟩ := hw
      exact hwrite k w hk (hfi k hk e ▸ hw')
  · show (∀ v, J' y (J' y v) = -v) ∧ InducesOrientationAt W'.orientation y (J' y)
    by_cases hy' : y ∈ j₁ '' {i 0}ᶜ
    · obtain ⟨x, hx, rfl⟩ := hy'
      have hxP : x ∉ S.punctures := mt (hP' hx).2 hy
      obtain ⟨hsq, hor⟩ := hH.2 1 (right_mem_Icc.2 zero_le_one) x hxP
      have hsq' : ∀ v : R4, (J' (j₁ x) : R4 →L[ℝ] R4) (J' (j₁ x) v) = -v := fun v => by
        obtain ⟨u, rfl⟩ := (hdinv hx).bijective.2 v
        refine (congrArg (J' (j₁ x) : R4 →L[ℝ] R4) (hleft x hx hxP u)).trans
          ((hleft x hx hxP _).trans ?_)
        exact (congrArg (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x) (hsq u)).trans (map_neg _ _)
      exact ⟨hsq', InducesOrientationAt.push (h.preserves₁ x hx) hsq hsq'
        (hleft x hx hxP) hor⟩
    · obtain ⟨k, v, hk, rfl, hvr⟩ := hout y hy hy'
      exact structure_of_eq_complexTube (hfA k hk) v _ (hwrite k v hk hvr)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp

end
