/-
Motions of the pointed curves of a moving Fuchsian group as vector fields on the half-plane.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Path
import Canon.Lemmas.FurtherProofs.LaszloRoute.PointedCurves

/-!
# Vector fields that move Fuchsian groups

A motion of the quotients of the upper half-plane by a smooth family of groups, read in the branches
of the inverse of the covering, is a holomorphic vector field on the half-plane, off the orbit of
the marked point, which differentiates the deck transformations.

## Main results

* `LaszloRoute.IsCurveFamily.exists_isVectorFieldLift`: the vector field of a motion.
* `LaszloRoute.IsCurveFamily.exists_isMotion`: the motion of a vector field.
-/

noncomputable section

open BordismB FarTopology.ConformalBlocks FarTopology.ConformalBlocks.PointedCurve
  FurtherTheory.Faithful FlatConnection Filter Function LowDimensionalTopology.TwistedHodge QuantumRep.SUn
  Set UpperHalfPlane
open scoped ComplexConjugate Manifold ContDiff MatrixGroups Pointwise Topology

namespace LaszloRoute

variable {M : MarkedSurface} {g : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {U : Set T} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {w v : T → ℂ → ℂ}
  {P : ℂ → M.surface.carrier} {V : Set M.surface.carrier} {σ : M.surface.carrier → ℂ}
  {c : T → PointedCurve M 1}

namespace IsCurveFamily

/-- The covering by the half-plane at a parameter. -/
theorem isSmoothUniformisation_at (hc : IsCurveFamily U h t₀ w v P V σ c) {t : T} (ht : t ∈ U) :
    IsSmoothUniformisation M.surface (h t).range fun z => P (v t z) :=
  hc.isHalfPlaneFamily.isSmoothUniformisation hc.inverse ht (hc.contDiffOn_inverse.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz => ⟨ht, hz⟩) hc.isSmoothUniformisation

/-- The points of the half-plane over the marked point are those of the orbit of `i`. -/
theorem mem_range_point_iff [IsEmpty M.points] (hc : IsCurveFamily U h t₀ w v P V σ c) {t : T}
    (ht : t ∈ U) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    P (v t z) ∈ range (c t).point ↔ z ∈ markedOrbit (h t) := by
  have h1 : P (v t z) ∈ range (c t).point ↔ P (v t z) = P (v t Complex.I) := by
    rw [← (hc.isUniformisedBy t ht).point_eq]
    refine ⟨fun ⟨i, hi⟩ => ?_, fun hi => ⟨_, hi.symm⟩⟩
    rw [← hi, (Equiv.emptySum M.points (Fin 1)).subsingleton.elim i (Sum.inr 0)]
  refine h1.trans (((hc.isSmoothUniformisation_at ht).isQuotientCoveringMap.apply_eq_iff_mem_orbit
    (e₁ := ⟨z, hz⟩) (e₂ := UpperHalfPlane.I)).trans ?_)
  constructor
  · rintro ⟨⟨_, y, rfl⟩, ha⟩
    exact ⟨y, congrArg ((↑) : ℍ → ℂ) ha⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨_, y, rfl⟩, UpperHalfPlane.ext hy⟩

/-- The complement of the orbit of `i` is open. -/
theorem diff_markedOrbit_mem_nhds [IsEmpty M.points] (hc : IsCurveFamily U h t₀ w v P V σ c)
    {t : T} (ht : t ∈ U) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (hzo : z ∉ markedOrbit (h t)) :
    {z | 0 < z.im} \ markedOrbit (h t) ∈ 𝓝 z := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz,
    ((hc.isSmoothUniformisation_at ht).continuousAt hz).preimage_mem_nhds
      ((finite_range (c t).point).isClosed.isOpen_compl.mem_nhds fun hr =>
        hzo ((hc.mem_range_point_iff ht hz).1 hr))] with x hx hxr
  exact ⟨hx, fun hm => hxr ((hc.mem_range_point_iff ht hx).2 hm)⟩

/-- Near `i` only `i` lies in its orbit. -/
theorem eventually_notMem_markedOrbit [IsEmpty M.points] (hc : IsCurveFamily U h t₀ w v P V σ c)
    {t : T} (ht : t ∈ U) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + z).im ∧ Complex.I + z ∉ markedOrbit (h t) := by
  have hI : Complex.I ∈ upperHalfPlaneSet := UpperHalfPlane.I.im_pos
  obtain ⟨O, hO, hinj⟩ := (hc.isSmoothUniformisation_at ht).exists_injOn hI
  have h1 : Tendsto (fun z : ℂ => Complex.I + z) (𝓝 0) (𝓝 Complex.I) :=
    (continuous_const_add Complex.I).tendsto' _ _ (add_zero _)
  filter_upwards [self_mem_nhdsWithin, (h1.eventually hO).filter_mono nhdsWithin_le_nhds,
    (h1.eventually (isOpen_upperHalfPlaneSet.mem_nhds hI)).filter_mono nhdsWithin_le_nhds]
    with z hz hzO hzH
  refine ⟨hzH, fun hm => hz ?_⟩
  obtain ⟨i, hi⟩ := (hc.mem_range_point_iff ht hzH).2 hm
  rw [(Equiv.emptySum M.points (Fin 1)).subsingleton.elim i (Sum.inr 0),
    (hc.isUniformisedBy t ht).point_eq] at hi
  exact add_eq_left.1 (hinj hzO (mem_of_mem_nhds hO) hi.symm)

/-- The moved branches are coordinates of the path of curves. -/
theorem isCoordinateFamilyAt (hc : IsCurveFamily U h t₀ w v P V σ c) {γ : ℝ → T} {s : ℝ}
    (hs : γ s ∈ U) (hγ : ContDiff ℝ ∞ γ) {V' : Set M.surface.carrier} {σ' : M.surface.carrier → ℂ}
    (hσ' : IsBranch M.surface P V' σ') {y : M.surface.carrier} (hy : y ∈ V') :
    IsCoordinateFamilyAt (fun τ => c (γ τ)) (fun τ x => w (γ τ) (σ' x)) s y := by
  have hw := hc.isHalfPlaneFamily
  refine ⟨(γ ⁻¹' U) ×ˢ V', prod_mem_nhds (hγ.continuous.continuousAt.preimage_mem_nhds
    (hw.isOpen.mem_nhds hs)) (hσ'.isOpen.mem_nhds hy), ?_, fun τ x hx => ?_, ?_⟩
  · exact hw.contDiffOn.contMDiffOn.comp ((hγ.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk_space
      (hσ'.contMDiffOn.comp contMDiffOn_snd fun q hq => hq.2))
        fun q hq => ⟨hq.1, hσ'.mapsTo hq.2⟩
  · exact (hc.isUniformisedBy _ hx.1).isStructureOf _ _ (hw.isBranch hc.inverse hσ' hx.1) x hx.2
  · exact bijective_coordinateDifferential_of_preservesAt
      ((hw.isBranch hc.inverse hσ' hs).preservesAt (hc.isSmoothUniformisation_at hs) hy)

/-- **The speeds of two branches** that differ by a deck transformation. -/
theorem hasDerivAt_deck (hc : IsCurveFamily U h t₀ w v P V σ c) {γ : ℝ → T} {s : ℝ}
    (hs : γ s ∈ U) (hγ : ContDiff ℝ ∞ γ) (X : ∀ y : M.surface.carrier, TangentSpace (𝓡 2) y)
    {V' : Set M.surface.carrier} {σ' : M.surface.carrier → ℂ} (hσ' : IsBranch M.surface P V' σ')
    {y : M.surface.carrier} (hy : y ∈ V') (a : SurfaceGroupExtension g) :
    HasDerivAt (fun τ => moebius (h (γ τ) a) (w (γ s) (σ' y)))
      (flowSpeed (fun τ y => w (γ τ) (moebius (h t₀ a) (σ' y))) s X y -
        deriv (moebius (h (γ s) a)) (w (γ s) (σ' y)) *
          flowSpeed (fun τ y => w (γ τ) (σ' y)) s X y) s := by
  have hw := hc.isHalfPlaneFamily
  have hx : σ' y ∈ upperHalfPlaneSet := hσ'.mapsTo hy
  set z := w (γ s) (σ' y) with hz
  have hzH : z ∈ upperHalfPlaneSet := (hw.bijOn _ hs).mapsTo hx
  have hγU : ∀ᶠ τ in 𝓝 s, γ τ ∈ U :=
    hγ.continuous.continuousAt.preimage_mem_nhds (hw.isOpen.mem_nhds hs)
  let G : ℝ × ℂ → ℂ := fun q => w (γ q.1) (moebius (h t₀ a) (v (γ q.1) q.2))
  have hGm : ∀ τ x, γ τ ∈ U → x ∈ upperHalfPlaneSet → G (τ, x) = moebius (h (γ τ) a) x := by
    intro τ x hτ hx
    obtain ⟨h1, h2, -⟩ := hc.inverse _ hτ x hx
    exact (hw.map_moebius _ hτ a _ h1).trans (congrArg _ h2)
  have hG : DifferentiableAt ℝ G (s, z) := by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => v (γ q.1) q.2) (s, z) :=
      (hc.contDiffOn_inverse.contDiffAt ((hw.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds
        (x := (γ s, z)) ⟨hs, hzH⟩)).comp (s, z) (f := fun q : ℝ × ℂ => (γ q.1, q.2))
          ((hγ.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hvz := (hc.inverse _ hs z hzH).1
    have h2 : ContDiffAt ℝ ∞ G (s, z) := (hw.contDiffOn.contDiffAt
      ((hw.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds
        (x := (γ s, moebius (h t₀ a) (v (γ s) z))) ⟨hs, moebius_mem _ hvz⟩)).comp (s, z)
          (f := fun q : ℝ × ℂ => (γ q.1, moebius (h t₀ a) (v (γ q.1) q.2)))
          ((hγ.contDiffAt.comp _ contDiffAt_fst).prodMk (ContDiffAt.comp (s, z)
            (g := moebius (h t₀ a)) ((contDiffOn_moebius _).contDiffAt
              (isOpen_upperHalfPlaneSet.mem_nhds hvz)) h1))
    exact h2.differentiableAt (by simp)
  set D := fderiv ℝ G (s, z)
  -- the deck transformation in time and in the point
  have hD1 : HasDerivAt (fun τ => moebius (h (γ τ) a) z) (D (1, 0)) s :=
    (hG.hasFDerivAt.comp_hasDerivAt s (f := fun τ : ℝ => (τ, z))
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z))).congr_of_eventuallyEq
        (hγU.mono fun τ hτ => (hGm τ z hτ hzH).symm)
  have hM := (differentiableAt_moebius (h (γ s) a) hzH).hasDerivAt
  have hD2 : ∀ u : ℂ, D (0, u) = deriv (moebius (h (γ s) a)) z * u := fun u => by
    have h1 : HasFDerivAt (fun x => G (s, x)) (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z :=
      hG.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
    have h2 : HasFDerivAt (fun x => G (s, x)) _ z :=
      hM.complexToReal_fderiv.congr_of_eventuallyEq (by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hzH] with x hx using hGm s x hs hx)
    exact DFunLike.congr_fun (h1.unique h2) u
  -- the speeds
  have hω : DifferentiableAt ℝ (fun τ => w (γ τ) (σ' y)) s :=
    ((hw.contDiffOn.contDiffAt ((hw.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds
      (x := (γ s, σ' y)) ⟨hs, hx⟩)).differentiableAt (by simp)).comp s
        (f := fun τ => (γ τ, σ' y))
        ((hγ.differentiable (by simp) s).prodMk (differentiableAt_const _))
  have h1 : HasDerivAt (fun τ => w (γ τ) (moebius (h t₀ a) (σ' y)))
      (D (1, deriv (fun τ => w (γ τ) (σ' y)) s)) s :=
    (hG.hasFDerivAt.comp_hasDerivAt s (f := fun τ : ℝ => (τ, w (γ τ) (σ' y)))
      ((hasDerivAt_id' s).prodMk hω.hasDerivAt)).congr_of_eventuallyEq
        (hγU.mono fun τ hτ => by
          show _ = w (γ τ) (moebius _ (v (γ τ) (w (γ τ) (σ' y))))
          rw [(hc.inverse _ hτ _ hx).2.2])
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun y => w (γ s) (σ' y)) y :=
    ((((hw.contDiffOn_slice hs).contMDiffOn.comp hσ'.contMDiffOn hσ'.mapsTo).contMDiffAt
      (hσ'.isOpen.mem_nhds hy)).mdifferentiableAt (by simp))
  have h2 : coordinateDifferential (fun y => w (γ s) (moebius (h t₀ a) (σ' y))) y (X y) =
      deriv (moebius (h (γ s) a)) z *
        coordinateDifferential (fun y => w (γ s) (σ' y)) y (X y) := by
    have hev : (fun y => w (γ s) (moebius (h t₀ a) (σ' y))) =ᶠ[𝓝 y]
        fun y => moebius (h (γ s) a) (w (γ s) (σ' y)) := by
      filter_upwards [hσ'.isOpen.mem_nhds hy] with x hx
      exact hw.map_moebius _ hs a _ (hσ'.mapsTo hx)
    rw [coordinateDifferential, hev.mfderiv_eq]
    exact DFunLike.congr_fun (hM.complexToReal_fderiv.hasMFDerivAt.comp y
      hd.hasMFDerivAt).mfderiv (X y)
  refine hD1.congr_deriv (Eq.symm ?_)
  change deriv (fun τ => w (γ τ) (moebius (h t₀ a) (σ' y))) s +
      coordinateDifferential (fun y => w (γ s) (moebius (h t₀ a) (σ' y))) y (X y) -
    deriv (moebius (h (γ s) a)) z * (deriv (fun τ => w (γ τ) (σ' y)) s +
      coordinateDifferential (fun y => w (γ s) (σ' y)) y (X y)) = _
  have h3 : D (1, deriv (fun τ => w (γ τ) (σ' y)) s) =
      D (1, 0) + D (0, deriv (fun τ => w (γ τ) (σ' y)) s) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [h1.deriv, h2, h3, hD2]
  ring

/-- The speed along `X` of the coordinates `w ∘ σ'`, for a branch `σ'` of the inverse of the
uniformisation, as a function on the half-plane, with its transformation law. -/
theorem exists_speed (hc : IsCurveFamily U h t₀ w v P V σ c) {γ : ℝ → T} {s : ℝ} (hs : γ s ∈ U)
    (hγ : ContDiff ℝ ∞ γ) (X : ∀ y : M.surface.carrier, TangentSpace (𝓡 2) y) :
    ∃ f : ℂ → ℂ, (∀ V' σ', IsBranch M.surface P V' σ' → ∀ y ∈ V',
      f (w (γ s) (σ' y)) = flowSpeed (fun τ y => w (γ τ) (σ' y)) s X y) ∧
        (∀ (a : SurfaceGroupExtension g) (z : ℍ),
          HasDerivAt (fun τ => ((h (γ τ) a • z : ℍ) : ℂ))
            (f ((h (γ s) a • z : ℍ) : ℂ) - f z / automorphyFactor (h (γ s) a) z ^ 2) s) ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), flowSpeed (fun τ => (c (γ τ)).coord (Sum.inr 0)) s X
          ((c (γ s)).coordInv (Sum.inr 0) z) = f (Complex.I + z) := by
  have hw := hc.isHalfPlaneFamily
  have hP := hc.isSmoothUniformisation
  choose Vb σb hb hmem hval using hP.exists_isBranch
  let F : ℂ → ℂ := fun x => if hx : 0 < x.im then
    flowSpeed (fun τ y => w (γ τ) (σb ⟨x, hx⟩ y)) s X (P x) else 0
  have hF : ∀ V' σ', IsBranch M.surface P V' σ' → ∀ y ∈ V',
      F (v (γ s) (w (γ s) (σ' y))) = flowSpeed (fun τ y => w (γ τ) (σ' y)) s X y := by
    intro V' σ' hσ' y hy
    have hx : 0 < (σ' y).im := hσ'.mapsTo hy
    rw [(hc.inverse _ hs _ hx).2.2]
    simp only [F, dif_pos hx]
    have hPy : P (σ' y) = y := hσ'.apply_eq y hy
    have h1 := hmem ⟨σ' y, hx⟩
    have h2 := hval ⟨σ' y, hx⟩
    change P (σ' y) ∈ _ at h1
    change σb ⟨σ' y, hx⟩ (P (σ' y)) = σ' y at h2
    rw [hPy] at h1 h2 ⊢
    refine flowSpeed_congr ?_
    have h3 := (hb ⟨σ' y, hx⟩).eventually_eq hσ' hP h1 hy h2
    exact (continuous_snd.continuousAt.eventually h3).mono fun a ha => congrArg (w (γ a.1)) ha
  refine ⟨fun z => F (v (γ s) z), hF, fun a z => ?_, ?_⟩
  swap
  · set e := (c (γ s)).insertion.coord (Sum.inr 0)
    have h0 : (0 : ℂ) ∈ e.target := by
      have h1 := e.map_source ((c (γ s)).insertion.2 (Sum.inr 0)).2.1
      rwa [((c (γ s)).insertion.2 (Sum.inr 0)).2.2] at h1
    have h1 : e.symm 0 ∈ V := by
      have h2 := (hc.point_mem _ hs).1
      rwa [← (hc.isUniformisedBy _ hs).point_eq, ← coordInv_zero] at h2
    filter_upwards [e.open_target.mem_nhds h0,
      (e.continuousAt_symm h0).preimage_mem_nhds (hc.isBranch.isOpen.mem_nhds h1)] with z hz hzV
    have h2 : w (γ s) (σ (e.symm z)) = Complex.I + z := eq_add_of_sub_eq'
      ((hc.coord_eq _ hs (e.symm z)).symm.trans (e.right_inv hz))
    rw [← h2, hF V σ hc.isBranch _ hzV]
    have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun y => w (γ s) (σ y)) (e.symm z) :=
      ((hw.isBranch hc.inverse hc.isBranch hs).contMDiffOn.contMDiffAt
        (hc.isBranch.isOpen.mem_nhds hzV)).mdifferentiableAt (by simp)
    have h3 : flowSpeed (fun τ => (c (γ τ)).coord (Sum.inr 0)) s X (e.symm z) =
        flowSpeed (fun τ y => w (γ τ) (σ y) - Complex.I) s X (e.symm z) :=
      flowSpeed_congr ((continuous_fst.continuousAt.eventually
        (hγ.continuous.continuousAt.preimage_mem_nhds (hw.isOpen.mem_nhds hs))).mono
          fun q hq => hc.coord_eq _ hq q.2)
    refine h3.trans (congrArg₂ (· + ·) (deriv_sub_const _) ?_)
    exact (DFunLike.congr_fun (hd.hasMFDerivAt.sub (hasMFDerivAt_const _ _)).mfderiv _).trans
      (sub_zero _)
  obtain ⟨hzv, hwv, -⟩ := hc.inverse _ hs z z.im_pos
  obtain ⟨V', σ', hσ', hm, hσv⟩ := hP.exists_isBranch ⟨_, hzv⟩
  change P (v (γ s) z) ∈ V' at hm
  change σ' (P (v (γ s) z)) = v (γ s) z at hσv
  have h1 := hc.hasDerivAt_deck hs hγ X hσ' hm a
  rw [← hF V' σ' hσ' _ hm, ← hF V' _ (hσ'.moebius_comp hP ⟨a, rfl⟩) _ hm, hσv,
    hw.map_moebius _ hs a _ hzv, hwv,
    (hasDerivAt_moebius _ z.im_pos).deriv] at h1
  simp only [moebius_coe] at h1
  refine h1.congr_deriv (congrArg _ ?_)
  rw [div_eq_inv_mul]
  rfl

/-- **The vector field of a motion** on the half-plane. -/
theorem exists_isVectorFieldLift [IsEmpty M.points] (hc : IsCurveFamily U h t₀ w v P V σ c)
    {γ : ℝ → T} {s : ℝ} (hs : γ s ∈ U) (hγ : ContDiff ℝ ∞ γ)
    {X : ∀ y : M.surface.carrier, TangentSpace (𝓡 2) y} {ℓ : PointIndex M 1 → LaurentSeries ℂ}
    (hX : IsMotion (fun τ => c (γ τ)) s X ℓ) :
    ∃ f : ℂ → ℂ, IsVectorFieldLift (fun τ => h (γ τ)) s f ∧
      (ℓ (Sum.inr 0)).IsExpansionAtZero fun z => f (Complex.I + z) := by
  have hP := hc.isSmoothUniformisation
  obtain ⟨f, hf, hlaw, hexp⟩ := hc.exists_speed hs hγ X
  refine ⟨f, ⟨fun z hz => ?_, fun x z _ => hlaw _ z⟩,
    (hX.2 (Sum.inr 0)).of_eventuallyEq (hexp.filter_mono nhdsWithin_le_nhds)⟩
  have hzv := (hc.inverse _ hs z hz.1).1
  obtain ⟨V', σ', hσ', hm, hσv⟩ := hP.exists_isBranch ⟨_, hzv⟩
  change P (v (γ s) z) ∈ V' at hm
  change σ' (P (v (γ s) z)) = v (γ s) z at hσv
  obtain ⟨ζ, hζ, W, hW, hhol⟩ := hX.1 _ fun hr => hz.2 ((hc.mem_range_point_iff hs hz.1).1 hr)
  obtain ⟨O, hO, hOs, hOh, -⟩ := hc.isCoordinateFamilyAt hs hγ hσ' hm
  have h1 := (eventually_mdifferentiableAt_flowSpeed hζ hW hhol hO hOs hOh).self_of_nhds.comp z
    ((hc.isUniformisedBy _ hs).isStructureOf.mdifferentiableAt (hc.isSmoothUniformisation_at hs)
      hz.1)
  refine (mdifferentiableAt_iff_differentiableAt.1
    (h1.congr_of_eventuallyEq ?_)).differentiableWithinAt
  have hcv : ContinuousAt (v (γ s)) z := ((hc.contDiffOn_inverse.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hs, hz⟩).contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz.1)).continuousAt
  have h2 := hσ'.eventually_left_inv hP hm
  rw [hσv] at h2
  filter_upwards [hcv.eventually h2, isOpen_upperHalfPlaneSet.mem_nhds hz.1,
    hcv.preimage_mem_nhds ((hP.continuousAt hzv).preimage_mem_nhds (hσ'.isOpen.mem_nhds hm))]
    with x hx hxH hxV
  refine Eq.trans ?_ (hf V' σ' hσ' _ hxV)
  rw [hx, (hc.inverse _ hs _ hxH).2.1]

/-- **The motion of a vector field** on the half-plane which moves the groups. -/
theorem exists_isMotion [IsEmpty M.points] (hc : IsCurveFamily U h t₀ w v P V σ c) {γ : ℝ → T}
    {s : ℝ} (hs : γ s ∈ U) (hγ : ContDiff ℝ ∞ γ)
    (hcen : h (γ s) (SurfaceGroupExtension.centre g) = 1) {f : ℂ → ℂ} {ℓ : LaurentSeries ℂ}
    (hf : IsVectorFieldLift (fun τ => h (γ τ)) s f)
    (hℓ : ℓ.IsExpansionAtZero fun z => f (Complex.I + z)) :
    ∃ X, IsMotion (fun τ => c (γ τ)) s X fun _ => ℓ := by
  have hw := hc.isHalfPlaneFamily
  have hP := hc.isSmoothUniformisation
  have hex : ∀ y, ∃ V' σ', IsBranch M.surface P V' σ' ∧ y ∈ V' := fun y => by
    obtain ⟨z, rfl⟩ := hP.isQuotientCoveringMap.surjective y
    obtain ⟨V', σ', hσ', hz, -⟩ := hP.exists_isBranch z
    exact ⟨V', σ', hσ', hz⟩
  choose Vb σb hb hmem using hex
  have hX : ∀ y, ∃ ξ : TangentSpace (𝓡 2) y,
      coordinateDifferential (fun x => w (γ s) (σb y x)) y ξ =
        f (w (γ s) (σb y y)) - deriv (fun τ => w (γ τ) (σb y y)) s := fun y =>
    (bijective_coordinateDifferential_of_preservesAt ((hw.isBranch hc.inverse (hb y) hs).preservesAt
      (hc.isSmoothUniformisation_at hs) (hmem y))).2 _
  choose X hX using hX
  obtain ⟨F, hF, hlaw, hexp⟩ := hc.exists_speed hs hγ X
  -- the points where the speeds are those of the vector field
  let Z : Set ℍ := {z | (z : ℂ) ∉ markedOrbit (h (γ s)) → F z = f z}
  have hZ : ∀ a, h (γ s) a ∈ MulAction.stabilizer SL(2, ℝ) Z := by
    have horb : ∀ (a : SurfaceGroupExtension g) (z : ℍ),
        ((h (γ s) a • z : ℍ) : ℂ) ∈ markedOrbit (h (γ s)) ↔ (z : ℂ) ∈ markedOrbit (h (γ s)) := by
      refine fun a z => ⟨fun ⟨y, hy⟩ => ⟨a⁻¹ * y, ?_⟩, fun ⟨y, hy⟩ => ⟨a * y, ?_⟩⟩
      · simp only [map_mul, map_inv, mul_smul, UpperHalfPlane.ext hy, inv_smul_smul]
      · simp only [map_mul, mul_smul, UpperHalfPlane.ext hy]
    suffices (⊤ : Subgroup (SurfaceGroupExtension g)) ≤
        (MulAction.stabilizer SL(2, ℝ) Z).comap (h (γ s)) from fun a => this (Subgroup.mem_top a)
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨x | x, rfl⟩
    · exact Subgroup.mem_comap.2 (hcen.symm ▸ one_mem _)
    · refine MulAction.mem_stabilizer_set.2 fun z => ?_
      show (_ → _) ↔ (_ → _)
      rw [horb]
      refine forall_congr' fun hz => ?_
      have h1 := (hlaw (PresentedGroup.of (some x)) z).unique (hf.2 x z hz)
      have h2 : automorphyFactor (h (γ s) (PresentedGroup.of (some x))) z ≠ 0 :=
        denom_moebius_ne_zero _ z.im_pos
      change _ - _ = f ((h (γ s) (PresentedGroup.of (some x)) • z : ℍ) : ℂ) -
        f z / automorphyFactor (h (γ s) (PresentedGroup.of (some x))) z ^ 2 at h1
      rw [← sub_eq_zero, ← sub_eq_zero (a := F z), show F _ - f _ =
        (F z - f z) / automorphyFactor (h (γ s) (PresentedGroup.of (some x))) z ^ 2 by
          rw [sub_div]; linear_combination h1, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 h2)]
  have hall : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit (h (γ s)) → F z = f z := fun z => by
    set y := P (v (γ s) z)
    have hy := (hb y).mapsTo (hmem y)
    obtain ⟨⟨_, a, rfl⟩, ha⟩ := (hc.isSmoothUniformisation_at hs).isQuotientCoveringMap
      |>.apply_eq_iff_mem_orbit (e₁ := z) (e₂ := ⟨_, (hw.bijOn _ hs).mapsTo hy⟩) |>.1 <| by
        show y = P (v (γ s) (w (γ s) (σb y y)))
        rw [(hc.inverse _ hs _ hy).2.2, (hb y).apply_eq y (hmem y)]
    have h1 : z ∈ Z := by
      rw [← ha]
      refine (MulAction.mem_stabilizer_set.1 (hZ a) _).2 fun _ => ?_
      exact (hF _ _ (hb y) y (hmem y)).trans (add_eq_of_eq_sub' (hX y))
    exact h1
  refine ⟨X, fun x hx => ⟨_, hc.isCoordinateFamilyAt hs hγ (hb x) (hmem x), Vb x ∩
    (range (c (γ s)).point)ᶜ, inter_mem ((hb x).isOpen.mem_nhds (hmem x)) ((finite_range
      (c (γ s)).point).isClosed.isOpen_compl.mem_nhds hx), fun y hy => ?_⟩, fun i => ?_⟩
  · have hω := (hc.isUniformisedBy _ hs).isStructureOf _ _ (hw.isBranch hc.inverse (hb x) hs)
    have hoff : ∀ y' ∈ Vb x ∩ (range (c (γ s)).point)ᶜ,
        w (γ s) (σb x y') ∉ markedOrbit (h (γ s)) := fun y' hy' hm => hy'.2 <| by
      have h1 := (hc.mem_range_point_iff hs ((hw.bijOn _ hs).mapsTo ((hb x).mapsTo hy'.1))).2 hm
      rwa [(hc.inverse _ hs _ ((hb x).mapsTo hy'.1)).2.2, (hb x).apply_eq y' hy'.1] at h1
    have hd : DifferentiableAt ℂ f (w (γ s) (σb x y)) :=
      hf.1.differentiableAt (hc.diff_markedOrbit_mem_nhds hs
        ((hw.bijOn _ hs).mapsTo ((hb x).mapsTo hy.1)) (hoff y hy))
    refine (hd.mdifferentiableAt.comp (M := (c (γ s)).complexStructure.Curve) y
      (hω y hy.1)).congr_of_eventuallyEq ?_
    filter_upwards [((hb x).isOpen.inter (finite_range
      (c (γ s)).point).isClosed.isOpen_compl).mem_nhds hy] with y' hy'
    exact (hF _ _ (hb x) y' hy'.1).symm.trans
      (hall ⟨_, (hw.bijOn _ hs).mapsTo ((hb x).mapsTo hy'.1)⟩ (hoff y' hy'))
  · obtain rfl : i = Sum.inr 0 := (Equiv.emptySum M.points (Fin 1)).subsingleton.elim _ _
    refine hℓ.of_eventuallyEq ?_
    filter_upwards [hexp.filter_mono nhdsWithin_le_nhds, hc.eventually_notMem_markedOrbit hs]
      with z hz hzo
    exact (hall ⟨_, hzo.1⟩ hzo.2).symm.trans hz.symm

end IsCurveFamily

end LaszloRoute

end
