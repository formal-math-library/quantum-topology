/-
Framed links of the sphere moved to the vertical mirrors of plane records.
-/
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainPole
import Canon.Lemmas.Lasagna.SphereSquare.Cut.EndLink
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.PlaneRecord
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.Transport
import Canon.Lemmas.Lasagna.Twist.Reduction.Framed
import Canon.Lemmas.Lasagna.Twist.ShellTransport

/-!
# From framed links of the sphere to plane records

A framed link of the sphere that misses the pole is the image of a framed link of space, and a
compactly supported isotopy of space moves it to the vertical mirror of a plane record.  A
rotation takes a point off any link to the pole, so the end of an isotopy of the sphere takes
every framed link to such a mirror.

## Main results

* `Lasagna.exists_isSphereImage_of_notMem`: the framed link of space.
* `Knot.FramedLink.IsotopicB.exists_supportedFamily`: isotopy extension with compact support.
* `Lasagna.exists_planeRecord_of_notMem`: the plane record of a link off the pole.
* `Lasagna.exists_isotopic_verticalMirror`: the plane record of any link.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **A framed link of the sphere that misses the pole is the image of a framed link of space.** -/
theorem exists_isSphereImage_of_notMem {K : SphereLink} (hK : Knot.spherePole ∉ K.carrier) :
    ∃ (n : ℕ) (M : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n), IsSphereImage K M := by
  obtain ⟨n, L, ν, hν, hper, hproj, htan, hT, hF⟩ := K.exists_parametrization'
  have hL : ∀ i t, L i t ≠ Knot.spherePole := fun i t e => hK <| by
    rw [← e, OrientedFramedLink.carrier, hT]
    exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  obtain ⟨N, hN, -⟩ := Knot.Link.exists_toSphere_eq L hL
  subst hN
  let f : S3 → E3 := fun y => Knot.stereoProj y
  -- the field in the coordinates of space
  have hf : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) f (Knot.stereoInv x) := fun x =>
    (Knot.contMDiffOn_stereoProj_coe.contMDiffAt (isOpen_compl_singleton.mem_nhds fun e =>
      Knot.stereoInv_ne_pole x (by simpa [Knot.spherePole] using congrArg Subtype.val e)))
      |>.mdifferentiableAt (by simp)
  have hleft : ∀ x w, tangentMap (𝓡 3) (𝓡 3) f (spaceVec x w) = ⟨x, w⟩ := fun x w => by
    rw [spaceVec, ← tangentMap_comp_at (⟨x, w⟩ : TangentBundle (𝓡 3) E3) (hf x)
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp) x),
      show f ∘ Knot.stereoInv = id from funext Knot.stereoProj_stereoInv, tangentMap_id]
    rfl
  let V : Fin n → ℝ → E3 := fun i t => (tangentMap (𝓡 3) (𝓡 3) f (ν i t)).2
  have hV : ∀ i t, ν i t = spaceVec (N i t) (V i t) := fun i t => by
    have hbij : ∀ T : E3 →L[ℝ] E3, Function.Injective T → Function.Bijective T := fun T h =>
      ⟨h, LinearMap.injective_iff_surjective.1 (show Function.Injective T.toLinearMap from h)⟩
    have hb : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (N i t)) :=
      hbij (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (N i t)) (Knot.mfderiv_stereoInv_injective _)
    have e : (ν i t).proj = Knot.stereoInv (N i t) := hproj i t
    obtain ⟨w, hw⟩ : ∃ w, ν i t = spaceVec (N i t) w := by
      revert e
      generalize ν i t = v
      obtain ⟨p, a⟩ := v
      rintro rfl
      obtain ⟨w, rfl⟩ := hb.2 a
      exact ⟨w, rfl⟩
    simp only [V]
    rw [hw, hleft]
  refine ⟨n,
    { toLink := N
      framing := V
      contDiff_framing' := fun i => ?_
      periodic_framing' := fun i t => by
        simp only [V]
        rw [hper i t]
      not_tangent' := fun i t c h => htan i t c ?_ }, ?_, ?_⟩
  · refine contMDiff_iff_contDiff.1 fun t => ?_
    have hne : (ν i t).proj ∈ ({Knot.spherePole}ᶜ : Set S3) := by
      rw [hproj i t]
      exact hL i t
    have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' ({Knot.spherePole}ᶜ : Set S3) :
        Set (TangentBundle (𝓡 3) S3)) :=
      isOpen_compl_singleton.preimage (FiberBundle.continuous_proj _ _)
    have hw : ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) f) (ν i t) := by
      refine ((Knot.contMDiffOn_stereoProj_coe.contMDiffOn_tangentMapWithin le_rfl
        isOpen_compl_singleton.uniqueMDiffOn).contMDiffAt (hopen.mem_nhds hne))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hne] with v hv
      exact (tangentMapWithin_eq_tangentMap (isOpen_compl_singleton.uniqueMDiffWithinAt hv)
        (Knot.contMDiffOn_stereoProj_coe.contMDiffAt (isOpen_compl_singleton.mem_nhds hv)
          |>.mdifferentiableAt (by simp))).symm
    have h := (Bundle.contMDiffAt_totalSpace.1 (hw.comp t (hν i t))).2
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [V]; rfl)
  · refine (hV i t).trans ?_
    rw [show V i t = c • deriv (N i) t from h]
    exact (toSphere_velocity N i t c).symm
  · rw [hT]
    simp only [toSphere_velocity]
  · rw [hF]
    simp only [hV]
    rfl

/-- **Framed links carried by a map of space.**  If near the points of a framed link of space a
diffeomorphism of the sphere is a map of space that carries the framed link to another one, then it
carries the image of the one to that of the other. -/
theorem isMappedTo_of_isSphereImage {n : ℕ} {M M' : Knot.FramedLink E3 n} {θ : E3 → E3}
    (hd : ∀ i t, DifferentiableAt ℝ θ (M.toFun i t)) (h : ∀ i t, θ (M.toFun i t) = M'.toFun i t)
    (hf : ∀ i t, fderiv ℝ θ (M.toFun i t) (M.framing i t) = M'.framing i t)
    {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hΞ : ∀ i t, ∀ᶠ x in 𝓝 (M.toFun i t), Ξ (Knot.stereoInv x) = Knot.stereoInv (θ x))
    {K K' : SphereLink} (hK : IsSphereImage K M) (hK' : IsSphereImage K' M') :
    K.IsMappedTo Ξ K' := by
  have key : ∀ i t (w : E3), tangentMap (𝓡 3) (𝓡 3) Ξ
      (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv (⟨M.toFun i t, w⟩ : TangentBundle (𝓡 3) E3)) =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨M'.toFun i t, fderiv ℝ θ (M.toFun i t) w⟩ :=
    fun i t w => by
    have hθm : MDifferentiableAt (𝓡 3) (𝓡 3) θ (M.toFun i t) := (hd i t).mdifferentiableAt
    have hι := fun z => Knot.contMDiff_stereoInv.mdifferentiableAt (x := z) (n := ∞) (by simp)
    refine (tangentMap_comp_at (⟨M.toFun i t, w⟩ : TangentBundle (𝓡 3) E3)
      (Ξ.mdifferentiable (by simp) _) (hι _)).symm.trans ?_
    have hev : Ξ ∘ Knot.stereoInv =ᶠ[𝓝 (M.toFun i t)] Knot.stereoInv ∘ θ := hΞ i t
    have e : tangentMap (𝓡 3) (𝓡 3) (Ξ ∘ Knot.stereoInv)
        (⟨M.toFun i t, w⟩ : TangentBundle (𝓡 3) E3) =
        tangentMap (𝓡 3) (𝓡 3) (Knot.stereoInv ∘ θ) ⟨M.toFun i t, w⟩ :=
      Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq w))
    rw [e, tangentMap_comp_at _ (hι _) hθm]
    refine congrArg _ (Bundle.TotalSpace.ext (h i t) (heq_of_eq ?_))
    exact DFunLike.congr_fun mfderiv_eq_fderiv w
  have hv : ∀ i t, fderiv ℝ θ (M.toFun i t) (deriv (M.toFun i) t) = deriv (M'.toFun i) t :=
    fun i t => ((hd i t).hasFDerivAt.comp_hasDerivAt t
      ((M.toLink.contDiff i).differentiable (by simp) t).hasDerivAt).unique
      (((M'.toLink.contDiff i).differentiable (by simp) t).hasDerivAt
        |>.congr_of_eventuallyEq (Eventually.of_forall fun s => h i s))
  constructor
  · rw [hK.1, hK'.1]
    ext v
    constructor
    · rintro ⟨_, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact ⟨i, t, a, ha, by rw [key, map_smul, hv]⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, ⟨i, t, a, ha, rfl⟩, by rw [key, map_smul, hv]⟩
  · rw [hK.2, hK'.2]
    ext v
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, by rw [key, hf]⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, by rw [key, hf]⟩

end Lasagna

namespace Knot.FramedLink

/-- **Isotopy extension for framed links of space, with compact support.**  A compactly supported
family of space carries one framed link to an isotopic one, point by point. -/
theorem IsotopicB.exists_supportedFamily_fderiv {n : ℕ}
    {M M' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : M.IsotopicB M') :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Manifold.IsSupportedFamily univ Θ ∧ (∀ i t, Θ 1 (M.toFun i t) = M'.toFun i t) ∧
      ∀ i t, fderiv ℝ (Θ 1) (M.toFun i t) (M.framing i t) = M'.framing i t := by
  obtain ⟨G, hc, hv, rfl, rfl⟩ := h
  obtain ⟨δ, hδ, hsm, hband⟩ := exists_bandFamily_of_isSmoothFamily (I := 𝓡 3) (j := id)
    contMDiff_id injective_id (fun x => by rw [mfderiv_id]; exact injective_id) hc hv
  obtain ⟨Φ, hΦ1, hΦ0, ⟨C, hC, hCfix⟩, hΦA⟩ := Skein.isotopyCarries_family (I := 𝓡 3)
    finrank_euclideanSpace_fin
    (G := fun u i q => id ((G u).toFun i q.1 + (δ * q.2) • (G u).framing i q.1)) hsm hband
  have hΦ1' : ∀ q, (Φ.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← Φ.apply_symm_apply q]
    exact (hΦ1 _).symm
  have hinv : ∀ t x, (Φ.symm (t, (Φ (t, x)).2)).2 = x ∧ (Φ (t, (Φ.symm (t, x)).2)).2 = x :=
    fun t x => by
    constructor
    · rw [show ((t, (Φ (t, x)).2) : ℝ × EuclideanSpace ℝ (Fin 3)) = Φ (t, x) from
        Prod.ext (hΦ1 (t, x)).symm rfl, Φ.symm_apply_apply]
    · rw [show ((t, (Φ.symm (t, x)).2) : ℝ × EuclideanSpace ℝ (Fin 3)) = Φ.symm (t, x) from
        Prod.ext (hΦ1' (t, x)).symm rfl, Φ.apply_symm_apply]
  have hsmooth : ∀ g : (ℝ × EuclideanSpace ℝ (Fin 3)) → (ℝ × EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g →
      ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (g p).2 := fun g hg => by
    have h2 := contMDiff_snd.comp hg
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact contMDiff_iff_contDiff.1 h2
  refine ⟨fun t x => (Φ (t, x)).2, ⟨hsmooth _ Φ.contMDiff, fun x => congrArg Prod.snd (hΦ0 x),
    ⟨fun t x => (Φ.symm (t, x)).2, hsmooth _ Φ.symm.contMDiff, hinv⟩, C, hC, subset_univ _,
    fun t x hx => congrArg Prod.snd (hCfix t x hx)⟩, fun i t => ?_, fun i t => ?_⟩
  · simpa using congrArg Prod.snd (hΦA (i, t, 0) (by simp))
  set θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => (Φ (1, x)).2
  have hθ : ContDiff ℝ ∞ θ :=
    (hsmooth _ Φ.contMDiff).comp (contDiff_const.prodMk contDiff_id)
  have hA : ∀ a : ℝ, |a| ≤ δ → θ ((G 0).toFun i t + a • (G 0).framing i t) =
      (G 1).toFun i t + a • (G 1).framing i t := fun a ha => by
    have hmem : |(a / δ)| ≤ 1 := by rwa [abs_div, abs_of_pos hδ, div_le_one hδ]
    have e := congrArg Prod.snd (hΦA (i, t, a / δ) hmem)
    simp only [mul_div_cancel₀ a hδ.ne'] at e
    exact e
  have hθd := (hθ.differentiable (by simp) ((G 0).toFun i t)).hasFDerivAt
  have hl : ∀ u : ℝ, HasDerivAt (fun a : ℝ => (G u).toFun i t + a • (G u).framing i t)
      ((G u).framing i t) 0 := fun u => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((G u).framing i t)).const_add
      ((G u).toFun i t)
  refine ((hθd.comp_hasDerivAt_of_eq (0 : ℝ) (hl 0) (by simp))).unique ?_
  refine (hl 1).congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with a ha
  exact hA a (by simpa [Real.dist_eq] using ha)

/-- Every map of the sphere that extends the end of this family carries the image of the one framed
link to that of the other. -/
theorem IsotopicB.exists_supportedFamily_apply {n : ℕ}
    {M M' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : M.IsotopicB M') :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Manifold.IsSupportedFamily univ Θ ∧ (∀ i t, Θ 1 (M.toFun i t) = M'.toFun i t) ∧
      ∀ (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (Θ 1 x)) →
        ∀ {K K' : Lasagna.SphereLink}, Lasagna.IsSphereImage K M → Lasagna.IsSphereImage K' M' →
          K.IsMappedTo Ξ K' :=
  let ⟨Θ, hΘ, h0, h1⟩ := h.exists_supportedFamily_fderiv
  ⟨Θ, hΘ, h0, fun _ hΞ _ _ => Lasagna.isMappedTo_of_isSphereImage
    (fun _ _ => (hΘ.contDiff 1).differentiable (by simp) _) h0 h1
    fun _ _ => Eventually.of_forall hΞ⟩

/-- The same with the maps of the sphere alone. -/
theorem IsotopicB.exists_supportedFamily {n : ℕ}
    {M M' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : M.IsotopicB M') :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Manifold.IsSupportedFamily univ Θ ∧
      ∀ (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (Θ 1 x)) →
        ∀ {K K' : Lasagna.SphereLink}, Lasagna.IsSphereImage K M → Lasagna.IsSphereImage K' M' →
          K.IsMappedTo Ξ K' :=
  let ⟨Θ, hΘ, _, hmap⟩ := h.exists_supportedFamily_apply
  ⟨Θ, hΘ, hmap⟩

/-- Every framed link has a total linking number with its push-off. -/
theorem exists_hasFramingNumber {n : ℕ} (M : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ w : ℤ, Lasagna.SphereSquare.HasFramingNumber M w := by
  have hev : ∀ i j, ∃ k : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Knot.linkingIntegral (M.toFun i) (M.pushoff j ε) = 4 * Real.pi * k := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨k, δ, hδ, hd⟩ := M.exists_int_forall_linkingIntegral_pushoff
      exact ⟨k i, by filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε using (hd ε hε.1 hε.2 i).1⟩
    · obtain ⟨k, hk⟩ := Knot.exists_int_linkingIntegral
        ((M.toLink.contDiff i).of_le (by exact_mod_cast le_top))
        ((M.toLink.contDiff j).of_le (by exact_mod_cast le_top))
        (M.toLink.periodic i) (M.toLink.periodic j)
        fun s t e => hij (M.toLink.injective e).1
      refine ⟨k, ?_⟩
      filter_upwards [M.toLink.eventually_linkingIntegral_pushOff_of_ne (v := M.framing)
        (fun l => ⟨M.contDiff_framing l, M.periodic_framing l⟩) M.not_tangent hij] with ε hε
      exact hε.trans hk
  choose k hk using hev
  refine ⟨∑ i, ∑ j, k i j, ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => hk i j] with ε hε
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hε i j]
  push_cast
  simp only [Finset.mul_sum]

end Knot.FramedLink

namespace Lasagna

/-- The mirror map of space is its own inverse on framed links. -/
private theorem mirrorMap_mirrorMap (x : EuclideanSpace ℝ (Fin 3)) :
    Knot.mirrorMap (Knot.mirrorMap x) = x := by
  simp only [Knot.mirrorMap_apply]
  ext i
  fin_cases i <;> simp

/-- **A framed link off the pole is moved to the vertical mirror of a plane record** by every
extension to the sphere of the end of a compactly supported family of space. -/
theorem exists_planeRecord_of_notMem {K : SphereLink} (hK : Knot.spherePole ∉ K.carrier) :
    ∃ (D : BarNatan.OrientedTangleDiagram []) (F : Knot.Frame D.toCode) (K₁ : SphereLink)
      (Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      D.IsPlaneRecord F ∧ IsVerticalMirror K₁ F.link ∧ Manifold.IsSupportedFamily univ Θ ∧
      ∀ (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (Θ 1 x)) → K.IsMappedTo Ξ K₁ := by
  obtain ⟨n, M, hM⟩ := exists_isSphereImage_of_notMem hK
  obtain ⟨w, hw⟩ := (M.mapEquiv Knot.mirrorMap).exists_hasFramingNumber
  obtain ⟨D, F, σ, G, hD, hG, hiso, -, -⟩ :=
    SphereSquare.exists_isPlaneRecord_isotopicB (M.mapEquiv Knot.mirrorMap) hw
  obtain ⟨K₁, hK₁⟩ := exists_isSphereImage (G.mapEquiv Knot.mirrorMap)
  have hMM : (M.mapEquiv Knot.mirrorMap).mapEquiv Knot.mirrorMap = M :=
    Knot.FramedLink.ext' (fun _ _ => mirrorMap_mirrorMap _) fun _ _ => mirrorMap_mirrorMap _
  have hiso' : M.IsotopicB (G.mapEquiv Knot.mirrorMap) := by
    obtain ⟨H, h1, h2, h0, h1'⟩ := hiso
    exact ⟨fun u => (H u).mapEquiv Knot.mirrorMap, fun i => Knot.mirrorMap.contDiff.comp (h1 i),
      fun i => Knot.mirrorMap.contDiff.comp (h2 i), by simp only [h0, hMM], by simp only [h1']⟩
  obtain ⟨Θ, hΘ, hmap⟩ := hiso'.exists_supportedFamily
  exact ⟨D, F, K₁, Θ, hD, SphereSquare.isVerticalMirror_of_isSphereImage σ hG hK₁, hΘ,
    fun Ξ hΞ => hmap Ξ hΞ hM hK₁⟩

/-- A smooth curve from a point of the sphere to another one that is not opposite to it. -/
private theorem exists_curve {p q : S3} (hq : (q : E4) ≠ -(p : E4)) :
    ∃ γ : ℝ → S3, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧ γ 0 = p ∧ γ 1 = q := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let z : ℝ → E4 := fun t =>
    (1 - Real.smoothTransition t) • (p : E4) + Real.smoothTransition t • (q : E4)
  have hz : ∀ t, z t ≠ 0 := fun t h => by
    have h1 : (1 - Real.smoothTransition t) • (p : E4) = -(Real.smoothTransition t • (q : E4)) :=
      eq_neg_of_add_eq_zero_left h
    have h2 := congrArg norm h1
    rw [norm_neg, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
      Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one t)),
      Real.norm_of_nonneg (Real.smoothTransition.nonneg t), mul_one, mul_one] at h2
    rw [h2, ← smul_neg] at h1
    have hne : Real.smoothTransition t ≠ 0 := fun h0 => by rw [h0] at h2; norm_num at h2
    exact hq (neg_eq_iff_eq_neg.1 (smul_right_injective E4 hne h1).symm)
  have hzs : ContDiff ℝ ∞ z :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  have hu : ContDiff ℝ ∞ fun t => ‖z t‖⁻¹ • z t :=
    ((hzs.norm ℝ hz).inv fun t => norm_ne_zero_iff.2 (hz t)).smul hzs
  refine ⟨fun t => ⟨‖z t‖⁻¹ • z t,
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (hz t))⟩,
    hu.contMDiff.codRestrict_sphere _, Subtype.ext ?_, Subtype.ext ?_⟩
  · simp [z]
  · simp [z]

/-- The rotations that move a point to the pole are ends of isotopies. -/
theorem isSmoothlyIsotopicRefl_sphereTurn {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : (q : EuclideanSpace ℝ (Fin 4)) ≠ -(Pole.pole : EuclideanSpace ℝ (Fin 4))) :
    Manifold.IsSmoothlyIsotopicRefl (Pole.sphereTurn q) := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_curve hq
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      fun x : ℝ × S3 => (γ x.1, x.2) := (hγ.comp contMDiff_fst).prodMk contMDiff_snd
  have h := Pole.contMDiff_sphereTurn.comp hg
  simp only [Function.comp_def] at h
  refine .of_family (Ψ := fun t => Pole.sphereTurn (γ t)) h (fun x => ?_) fun x => ?_
  · simp only [h0, Pole.sphereTurn_pole]
  · simp only [h1]

/-- The image of the pole-free set. -/
private theorem exists_pole_free (K : SphereLink) :
    ∃ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (K₀ : SphereLink), Manifold.IsSmoothlyIsotopicRefl g ∧
      K.IsMappedTo g K₀ ∧ Knot.spherePole ∉ K₀.carrier := by
  have hmem : -(Pole.pole : E4) ∈ sphere (0 : E4) 1 := by simp
  obtain ⟨q, hq, hqS⟩ := GlTwo.exists_notMem_carrier_of_finite K
    (finite_singleton (⟨_, hmem⟩ : S3))
  obtain ⟨K₀, hK₀⟩ := K.exists_isMappedTo (Pole.sphereTurn q)
  refine ⟨_, K₀, isSmoothlyIsotopicRefl_sphereTurn fun e => hqS (Subtype.ext e), hK₀,
    fun hm => ?_⟩
  rw [spherePole_eq_pole, OrientedFramedLink.carrier_eq_image hK₀] at hm
  obtain ⟨y, hy, e⟩ := hm
  exact hq ((Pole.sphereTurn_eq_pole_iff q y).1 e ▸ hy)

/-- The composite of two maps of links. -/
theorem isMappedTo_trans {g h : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {K K' K'' : SphereLink}
    (hg : K.IsMappedTo g K') (hh : K'.IsMappedTo h K'') : K.IsMappedTo (g.trans h) K'' := by
  have e : ∀ v, tangentMap (𝓡 3) (𝓡 3) (g.trans h) v =
      tangentMap (𝓡 3) (𝓡 3) h (tangentMap (𝓡 3) (𝓡 3) g v) := fun v =>
    tangentMap_comp_at v (h.mdifferentiable (by simp) _) (g.mdifferentiable (by simp) _)
  constructor
  · rw [← hh.1, ← hg.1, image_image]
    exact image_congr fun v _ => e v
  · rw [← hh.2, ← hg.2, image_image]
    exact image_congr fun v _ => e v

/-- **The end of an isotopy of the sphere takes every framed link to one given by a link of
space and a field along it.** -/
theorem exists_isotopic_isFramedBy (K : SphereLink) :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (K₁ : SphereLink) (n : ℕ)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (V : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)),
      Manifold.IsSmoothlyIsotopicRefl g ∧ K.IsMappedTo g K₁ ∧ IsFramingField L V ∧
        IsFramedBy K₁ L V := by
  obtain ⟨g, K₀, hg, hK, hp⟩ := exists_pole_free K
  obtain ⟨n, M, hM⟩ := exists_isSphereImage_of_notMem hp
  exact ⟨g, K₀, n, M.toLink, M.framing, hg, hK,
    ⟨M.contDiff_framing, M.periodic_framing, fun i t m e => M.not_tangent i t m e.symm⟩,
    ⟨hM.1, hM.2⟩⟩

/-- **The end of an isotopy of the sphere takes every framed link to the vertical mirror of a
plane record.** -/
theorem exists_isotopic_verticalMirror (K : SphereLink) :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (D : BarNatan.OrientedTangleDiagram []) (F : Knot.Frame D.toCode) (K₁ : SphereLink),
      Manifold.IsSmoothlyIsotopicRefl g ∧ D.IsPlaneRecord F ∧ IsVerticalMirror K₁ F.link ∧
        K.IsMappedTo g K₁ := by
  obtain ⟨g, K₀, hg, hK, hp⟩ := exists_pole_free K
  obtain ⟨D, F, K₁, Θ, hD, hv, hΘ, hmap⟩ := exists_planeRecord_of_notMem hp
  obtain ⟨h, Ξ, hh, hΞ, hΞx⟩ := hΘ.exists_sphereEnd
  exact ⟨g.trans Ξ, D, F, K₁, hg.trans hΞ, hD, hv, isMappedTo_trans hK (hmap Ξ hΞx)⟩

end Lasagna

end
