/-
The framed links of tubes in space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.MeridianTubes
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.CoreBand
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Family
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink

/-!
# The framed links of tubes

Tubes in space frame their cores by their velocities across the cores.  The framing numbers are
those which the tubes realise, and the tubes carried into a three-manifold by a chart have these
framed cores.

## Main definitions

* `HandleCalculus.tubesLink`: the framed link of tubes in space.
* `HandleCalculus.meridianRing`, `HandleCalculus.splitRing`: the tubes about the two circles in a
  tube.

## Main results

* `HandleCalculus.hasTubeFramings_tubesLink`: the tubes realise its framing numbers.
* `HandleCalculus.isTubes_pushTube`, `HandleCalculus.coreBand_pushTube`: tubes carried by a chart.
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold IsTubeSystem)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ} {τ : Fin m → ℝ × ℂ → E3} {σ : Fin n → ℝ × ℂ → E3}

/-- The cores of tubes in space, framed by the velocities across them. -/
def tubesLink (h : IsTubeSystem τ) : SpatialFramedLink :=
  ⟨h.coreLink, Canon.Link.tubeVector (L := h.coreLink) τ, h.isOpenTubeFamily.isFraming_tubeVector⟩

/-- The tubes realise the framing numbers of their link. -/
theorem hasTubeFramings_tubesLink (h : IsTubeSystem τ) :
    (tubesLink h).toLink.HasTubeFramings τ (tubesLink h).framingNumber :=
  Canon.Link.hasTubeFramings_of_hasPushOffLinking h.isOpenTubeFamily
    fun i => (tubesLink h).hasPushOffLinking_framingNumber i

/-- The framing numbers are those which the tubes realise. -/
theorem framingNumber_tubesLink (h : IsTubeSystem τ) {f : Fin m → ℤ}
    (hf : h.coreLink.HasTubeFramings τ f) (i : Fin m) : (tubesLink h).framingNumber i = f i :=
  (tubesLink h).framingNumber_eq_of_hasPushOffLinking i (hf.hasPushOffLinking i)

/-- The framing number of a tube depends on the tube alone. -/
theorem framingNumber_tubesLink_congr (h : IsTubeSystem τ) (h' : IsTubeSystem σ) {i : Fin m}
    {k : Fin n} (e : τ i = σ k) :
    (tubesLink h).framingNumber i = (tubesLink h').framingNumber k := by
  have hc : (tubesLink h).curve i = (tubesLink h').curve k := funext fun t => congrFun e (t, 0)
  have hv : (tubesLink h).framing i = (tubesLink h').framing k := funext fun t => by
    show fderiv ℝ (τ i) (t, 0) (0, 1) = fderiv ℝ (σ k) (t, 0) (0, 1)
    rw [e]
  refine ((tubesLink h').framingNumber_eq_of_hasPushOffLinking k ?_).symm
  rw [← hc, ← hv]
  exact (tubesLink h).hasPushOffLinking_framingNumber i

/-- Tubes which never meet have links apart. -/
theorem isApart_tubesLink (h : IsTubeSystem τ) (h' : IsTubeSystem σ)
    (hd : ∀ i k p q, τ i p ≠ σ k q) : (tubesLink h).IsApart (tubesLink h') :=
  fun i k s t => hd i k (s, 0) (t, 0)

/-- The tube about the meridian circle over the parameter zero of a tube. -/
def meridianRing (T : ℝ × ℂ → E3) : ℝ × ℂ → E3 :=
  Canon.Link.onSolidTorus T ∘ Canon.SlamDunk.pairTube true ∘ Canon.Link.tubeCover

/-- The tube about the meridian circle over the parameter one half of a tube. -/
def splitRing (T : ℝ × ℂ → E3) : ℝ × ℂ → E3 :=
  Canon.Link.onSolidTorus T ∘ Canon.SlamDunk.newTube false ∘ Canon.Link.tubeCover

variable {T : ℝ × ℂ → E3}

/-- The meridian circle has a tube. -/
theorem isTubeSystem_meridianRing (hT : IsTubeSystem fun _ : Fin 1 => T) :
    IsTubeSystem fun _ : Fin 1 => meridianRing T :=
  hT.comp_solidTorus (Canon.SlamDunk.isLocalDiffeomorph_pairTube true)
    (Canon.SlamDunk.injective_pairTube true)

/-- The second circle has a tube. -/
theorem isTubeSystem_splitRing (hT : IsTubeSystem fun _ : Fin 1 => T) :
    IsTubeSystem fun _ : Fin 1 => splitRing T :=
  hT.comp_solidTorus (Canon.SlamDunk.isLocalDiffeomorph_newTube false)
    (Canon.SlamDunk.injective_newTube false)

/-- The first ring lies in the tube. -/
theorem meridianRing_mem_range (p : ℝ × ℂ) : meridianRing T p ∈ range T := ⟨_, rfl⟩

/-- The second ring lies in the tube. -/
theorem splitRing_mem_range (p : ℝ × ℂ) : splitRing T p ∈ range T := ⟨_, rfl⟩

section Chart

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {χ : E3 → Y} {U : Set E3}

/-- Tubes in the domain of a chart are carried to tubes. -/
theorem isTubes_pushTube (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x)
    (hinj : InjOn χ U) (h : IsTubeSystem τ) (hm : ∀ i p, τ i p ∈ U) :
    Cerf.IsTubes (pushTube χ τ) := by
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1 / (2 * π), p.2) := by fun_prop
  refine ⟨fun i => ?_, fun i t w => ?_, fun i p => ?_, fun i k s t w w' e => ?_⟩
  · have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        fun p : ℝ × ℂ => τ i (p.1 / (2 * π), p.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((h.contDiff i).comp hA).contMDiff
    exact fun p => ContMDiffAt.comp p (hχ _ (hm i (p.1 / (2 * π), p.2))).contMDiffAt (hg p)
  · show χ (τ i ((t + 2 * π) / (2 * π), w)) = χ (τ i (t / (2 * π), w))
    rw [add_div, div_self two_pi_pos.ne', h.periodic]
  · refine bijective_mfderiv_chart_comp (g := τ i ∘ fun p : ℝ × ℂ => (p.1 / (2 * π), p.2)) hχ
      ((h.contDiff i).comp hA) (hm i _) ?_
    let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
    rw [show (fun p : ℝ × ℂ => (p.1 / (2 * π), p.2)) = ⇑A from
      funext fun q => by simp [A, div_eq_inv_mul], fderiv_comp p
        ((h.contDiff i).differentiable (by simp) _) A.differentiableAt, A.fderiv]
    exact (h.bijective_fderiv i _).1.comp fun u v e => by
      simpa [A, Prod.ext_iff, two_pi_pos.ne'] using e
  · obtain ⟨rfl, hw, n, hn⟩ := h.eq_imp i k _ _ (hinj (hm i _) (hm k _) e)
    refine ⟨rfl, hw, -n, ?_⟩
    field_simp at hn
    push_cast
    linarith

/-- The framed cores of the carried tubes are those of the tubes, carried. -/
theorem coreBand_pushTube {Y : ClosedOrientedManifold 3} {χ : E3 → Y.carrier}
    (h : IsTubeSystem τ) {i : Fin m} {t : ℝ}
    (hχ : MDifferentiableAt (𝓡 3) (𝓡 3) χ (τ i (t, 0))) :
    coreBand (pushTube χ τ) i t = tangentMap (𝓡 3) (𝓡 3) χ
      (⟨(tubesLink h).curve i t, (tubesLink h).framing i t⟩ : TangentBundle (𝓡 3) E3) := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hA : A (2 * π * t, 0) = (t, 0) := by
    simp [A]
    field_simp
  have e : pushTube χ τ i = χ ∘ (τ i ∘ A) := funext fun q => by
    simp [pushTube, A, div_eq_inv_mul]
  have hd : HasFDerivAt (τ i ∘ A) ((fderiv ℝ (τ i) (t, 0)).comp A) (2 * π * t, 0) := by
    refine HasFDerivAt.comp _ ?_ A.hasFDerivAt
    rw [hA]
    exact ((h.contDiff i).differentiable (by simp) _).hasFDerivAt
  have hp : (τ i ∘ A) (2 * π * t, 0) = τ i (t, 0) := congrArg (τ i) hA
  unfold coreBand
  rw [e, show (χ ∘ (τ i ∘ A)) (2 * π * t, 0) = χ (τ i (t, 0)) from congrArg χ hp]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (χ ∘ (τ i ∘ A)) (2 * π * t, 0) ((0 : ℝ), (1 : ℂ)) =
    mfderiv (𝓡 3) (𝓡 3) χ (τ i (t, 0)) (fderiv ℝ (τ i) (t, 0) (0, 1))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
    mfderiv_comp (2 * π * t, (0 : ℂ)) (hp.symm ▸ hχ) hd.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, hd.fderiv, hp]
  show mfderiv (𝓡 3) (𝓡 3) χ (τ i (t, 0)) (fderiv ℝ (τ i) (t, 0) (A (0, 1))) = _
  rw [show A ((0 : ℝ), (1 : ℂ)) = (0, 1) by simp [A]]

end Chart

end HandleCalculus

end
