/-
The linearisation between the doubly weighted spaces along a link.
-/
import Canon.Lemmas.Gauge.NahmPole.Operator
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Conjugation

/-!
# The linearisation on the doubly weighted spaces

Where `y L` has coefficients continuous up to `y = 0` the linearisation acts on the recorded
classes of both pairs of weights by the same bounded field of maps, as a power of the distance to
the link commutes with it.

## Main results

* `KapustinWitten.unweight_iteratedRep_ae_eq`: the rule of change of the jets of an element.
* `KapustinWitten.exists_isIteratedLinearisationOn_of_bound`: the operator, from bounds.
* `KapustinWitten.exists_isIteratedLinearisationOn`: the operator, for every pair of weights.
-/

open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W] {𝔸 : Type*} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ} {hρ : IsKnotDistance K ρ}
  {mu nu : ℝ}

/-- The unweighted jets of an element change by the rule of change. -/
theorem unweight_iteratedRep_ae_eq (u : IteratedEdgeSobolev 𝒰 hρ mu nu) (c d : Fin 𝒰.size) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d →
      unweight nu (z 3) (u.rep c z).1 =
          𝒰.changeJet c d z (unweight nu (𝒰.change c d z 3) (u.rep d (𝒰.change c d z)).1) ∧
        unweight nu (z 3) (u.rep c z).2 =
          𝒰.changeJet c d z (unweight nu (𝒰.change c d z 3) (u.rep d (𝒰.change c d z)).2) := by
  obtain ⟨f, hf⟩ := exists_isLogWeight hρ (mu - nu)
  obtain ⟨e, he⟩ := exists_equiv_iteratedSobolev hρ hf 𝒰
  obtain ⟨w1, w2⟩ := isWeightedForm_coe (e u).2
  have hm : ∀ c, MemLp (fun z => (e u).1 c z) 2 (volume.restrict (𝒰.region c)) := fun c =>
    Lp.memLp _
  filter_upwards [w1.unweight_ae_eq
      (fun c => (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)) c d,
    w2.unweight_ae_eq
      (fun c => (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (hm c)) c d,
    he u c, 𝒰.ae_comp_change c d (he u d),
    ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z e1 e2 hc hd hzc hcore
  have hz : z ∈ 𝒰.overlap c d := ⟨hzc, hcore⟩
  have hy' : (0 : ℝ) < 𝒰.change c d z 3 := (𝒰.change_mem_region hz).2
  have hd' := hd hcore
  set ε := Real.exp (-f (param (𝒰.chart c) z))
  have hε : ε ≠ 0 := (Real.exp_pos _).ne'
  have hx : Real.exp (-f (param (𝒰.chart d) (𝒰.change c d z))) = ε := by
    rw [𝒰.param_change hz]
  have hu : ∀ (c' : Fin 𝒰.size) (w : Coord), 0 < w 3 → ∀ j : OneJet 𝔸,
      shiftJet (chartGrad (𝒰.chart c') f w)
        (unweight nu (w 3) (shiftJet (fun μ => -(w 3 * chartGrad (𝒰.chart c') f w μ)) j)) =
        unweight nu (w 3) j := fun c' w hw j => by
    rw [show (fun μ => -(w 3 * chartGrad (𝒰.chart c') f w μ)) =
        fun μ => w 3 * (-chartGrad (𝒰.chart c') f w μ) by funext μ; ring,
      unweight_shiftJet nu hw, shiftJet_neg_shiftJet]
  have key : ∀ (a a' : OneJet 𝔸),
      unweight nu (z 3) (ε • shiftJet (fun μ => -(z 3 * chartGrad (𝒰.chart c) f z μ)) a) =
        𝒰.changeJet c d z (unweight nu (𝒰.change c d z 3) (ε • shiftJet
          (fun μ => -(𝒰.change c d z 3 * chartGrad (𝒰.chart d) f (𝒰.change c d z) μ)) a')) →
      unweight nu (z 3) a = 𝒰.changeJet c d z (unweight nu (𝒰.change c d z 3) a') := by
    intro a a' h
    have h' := congrArg (shiftJet (chartGrad (𝒰.chart c) f z)) h
    rw [← 𝒰.changeJet_shiftJet z (𝒰.chartGrad_change hf.isInteriorSmooth hz)] at h'
    simp only [unweight_smul, shiftJet_smul, hu c z hzc.2, hu d _ hy', 𝒰.changeJet_smul] at h'
    exact smul_right_injective _ hε h'
  have E1 : unweight nu (z 3) ((e u).rep c z).1 = 𝒰.changeJet c d z
      (unweight nu (𝒰.change c d z 3) ((e u).rep d (𝒰.change c d z)).1) := e1 hcore
  have E2 : unweight nu (z 3) ((e u).rep c z).2 = 𝒰.changeJet c d z
      (unweight nu (𝒰.change c d z 3) ((e u).rep d (𝒰.change c d z)).2) := e2 hcore
  rw [hx] at hd'
  rw [hc, hd'] at E1 E2
  exact ⟨key _ _ E1, key _ _ E2⟩

/-- **The linearisation between the doubly weighted spaces exists** when `y^{1-ν} L y^ν` has bounded
coefficients in the charts of the atlas. -/
theorem exists_isIteratedLinearisationOn_of_bound
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (𝒰 : Atlas P o) (hρ : IsKnotDistance K ρ) (mu : ℝ) {nu : ℝ}
    (h : ∀ c, ∃ Λ : Coord → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] Target 𝔸, ContinuousOn Λ (𝒰.region c) ∧
      (∃ C, ∀ z ∈ 𝒰.region c, ‖Λ z‖ ≤ C) ∧ ∀ z ∈ 𝒰.region c, ∀ j, IsLieJet G j →
        Λ z j = z 3 ^ (1 - nu) • linearization g F (𝒰.chart c) (𝒰.triv c) z
          (unweight nu (z 3) j.1, unweight nu (z 3) j.2)) :
    ∃ T : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1),
      IsIteratedLinearisationOn g F T := by
  choose Λ hΛc hΛb hΛ using h
  have hbound : ∀ c, ∃ Tc : Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c)) →L[ℝ]
      Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c)),
      ∀ u, Tc u =ᵐ[volume.restrict (𝒰.region c)] fun z => Λ c z (u z) := by
    intro c
    obtain ⟨C, hC⟩ := hΛb c
    exact exists_clm_Lp_of_bound ((hΛc c).aestronglyMeasurable (𝒰.isOpen_region c).measurableSet)
      ((ae_restrict_iff' (𝒰.isOpen_region c).measurableSet).2 (Eventually.of_forall hC))
  choose Tc hTc using hbound
  set p := fun (c : Fin 𝒰.size) (z : Coord) => 𝒰.radialPower ρ (mu - nu) c z
  have hp : mu - 1 - (nu - 1) = mu - nu := by ring
  set S := (ContinuousLinearMap.pi fun c => (Tc c).comp (ContinuousLinearMap.proj c)).comp
    (iteratedEdgeSobolevSubmodule 𝒰 hρ mu nu).subtypeL
  set L := fun (c : Fin 𝒰.size) (z : Coord) (j : OneJet 𝔸 × OneJet 𝔸) => z 3 ^ (1 - nu) •
    linearization g F (𝒰.chart c) (𝒰.triv c) z (unweight nu (z 3) j.1, unweight nu (z 3) j.2)
    with hL
  have hLsmul : ∀ c z (r : ℝ) j, L c z (r • j) = r • L c z j := fun c z r j => by
    simp only [hL, Prod.smul_fst, Prod.smul_snd, unweight_smul,
      show linearization g F (𝒰.chart c) (𝒰.triv c) z = jetLinearization _ _ _ _ from rfl,
      ← Prod.smul_mk, linearization_smul, smul_comm r]
  -- the jets of an element have values in the Lie algebra
  have hjet : ∀ (u : IteratedEdgeSobolev 𝒰 hρ mu nu) c,
      ∀ᵐ z ∂volume.restrict (𝒰.region c), IsLieJet G (u.rep c z) ∧ IsLieJet G (u.1 c z) := by
    intro u c
    obtain ⟨v, hv, h1, h2⟩ := u.2
    filter_upwards [hv c, h1.1 c, h2.1 c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet]
      with z hz g1 g2 hzr
    have hr : p c z ≠ 0 := (Real.rpow_pos_of_pos (hρ.pos_of_mem_interior
      ((param_mem_interior_iff (𝒰.isOrientedChart c).1 hzr.1.1).2 hzr.2)) _).ne'
    have hrep : IsLieJet G (p c z • v c z) :=
      ⟨fun ν => ⟨g1.1 ν, g2.1 ν⟩, fun μ ν => ⟨g1.2 μ ν, g2.2 μ ν⟩⟩
    refine ⟨?_, ?_⟩
    · show IsLieJet G (p c z • u.1 c z)
      rw [hz]
      exact hrep
    · rw [show u.1 c z = (p c z)⁻¹ • (p c z • v c z) by rw [inv_smul_smul₀ hr]; exact hz]
      exact ⟨fun ν => ⟨Submodule.smul_mem _ _ (hrep.1 ν).1, Submodule.smul_mem _ _ (hrep.1 ν).2⟩,
        fun μ ν => ⟨Submodule.smul_mem _ _ (hrep.2 μ ν).1, Submodule.smul_mem _ _ (hrep.2 μ ν).2⟩⟩
  have hval : ∀ (u : IteratedEdgeSobolev 𝒰 hρ mu nu) c,
      S u c =ᵐ[volume.restrict (𝒰.region c)] fun z => L c z (u.1 c z) := by
    intro u c
    filter_upwards [hTc c (u.1 c), hjet u c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet]
      with z h1 h2 hz
    exact h1.trans (hΛ c z hz _ h2.2)
  have hmem : ∀ u : IteratedEdgeSobolev 𝒰 hρ mu nu,
      S u ∈ iteratedEdgeLebesgueSubmodule 𝒰 ρ (mu - 1) (nu - 1) := by
    intro u
    refine ⟨fun c z => L c z (u.1 c z), hval u, fun c => ?_, fun c d => ?_⟩
    · filter_upwards [hjet u c] with z hz
      rw [hp, ← hLsmul]
      have hj := hz.1.unweight nu (z 3)
      exact Submodule.smul_mem (equationValues G) _ (linearization_mem _ hlie _ _
        (fun μ => (connectionIn_higgsIn_mem F (𝒰.chart c) (𝒰.triv c) z μ).1)
        (fun μ => (connectionIn_higgsIn_mem F (𝒰.chart c) (𝒰.triv c) z μ).2) hj.1 hj.2)
    · filter_upwards [unweight_iteratedRep_ae_eq u c d,
        ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hu hzc hd
      have hz : z ∈ 𝒰.overlap c d := ⟨hzc, hd⟩
      have hy : (0 : ℝ) < z 3 := hzc.2
      have hy' : (0 : ℝ) < 𝒰.change c d z 3 := (𝒰.change_mem_region hz).2
      have hone : ∀ r : ℝ, 0 < r → r ^ (nu - 1) * r ^ (1 - nu) = 1 := fun r hr => by
        rw [← Real.rpow_add hr, show nu - 1 + (1 - nu) = (0 : ℝ) by ring, Real.rpow_zero]
      have E1 : unweight nu (z 3) (p c z • u.1 c z).1 = 𝒰.changeJet c d z
          (unweight nu (𝒰.change c d z 3)
            (p d (𝒰.change c d z) • u.1 d (𝒰.change c d z)).1) := (hu hd).1
      have E2 : unweight nu (z 3) (p c z • u.1 c z).2 = 𝒰.changeJet c d z
          (unweight nu (𝒰.change c d z 3)
            (p d (𝒰.change c d z) • u.1 d (𝒰.change c d z)).2) := (hu hd).2
      rw [hp, ← hLsmul, ← hLsmul]
      simp only [hL]
      rw [E1, E2, 𝒰.linearizationAt_change g F hz
          (unweight nu (𝒰.change c d z 3) (p d (𝒰.change c d z) • u.1 d (𝒰.change c d z)).1,
            unweight nu (𝒰.change c d z 3) (p d (𝒰.change c d z) • u.1 d (𝒰.change c d z)).2)]
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_smul, hone _ hy, hone _ hy',
        one_smul]
      refine ⟨fun μ ν => ?_, rfl, rfl⟩
      simp only [conjTarget, pullTarget, pullTwo, map_sum, map_smul, Atlas.conjMap_apply,
        Atlas.jacobianOf_change, p]
  refine ⟨S.codRestrict (iteratedEdgeLebesgueSubmodule 𝒰 ρ (mu - 1) (nu - 1)) hmem, fun u c => ?_⟩
  filter_upwards [hval u c] with z hz
  show 𝒰.radialPower ρ (mu - 1 - (nu - 1)) c z • S u c z = L c z (p c z • u.1 c z)
  rw [hp, hz, hLsmul]

/-- **The linearisation between the doubly weighted spaces exists for every pair of weights** when
`y L` has coefficients continuous up to `y = 0`. -/
theorem exists_isIteratedLinearisationOn
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {F : Fields P} (hell : IsEdgeElliptic g o F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (𝒰 : Atlas P o) (hρ : IsKnotDistance K ρ) (mu nu : ℝ) :
    ∃ T : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1),
      IsIteratedLinearisationOn g F T := by
  refine exists_isIteratedLinearisationOn_of_bound hlie 𝒰 hρ mu fun c => ?_
  obtain ⟨Λ, hΛc, hΛ⟩ := exists_clm_eq_smul_linearizationAt hell (𝒰.isOrientedChart c)
    (𝒰.source_subset c) nu
  have hK : IsCompact (coords (𝒰.chart c) '' closure (𝒰.core c)) :=
    (𝒰.isCompact_closure_core c).image_of_continuousOn
      ((contMDiffOn_coords (𝒰.isOrientedChart c).1).continuousOn.mono (𝒰.closure_core_subset c))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hΛc.mono (image_subset_iff.2 fun x hx =>
    coords_mem_domain (𝒰.closure_core_subset c hx)))
  exact ⟨Λ, hΛc.mono fun z hz => hz.1.1, ⟨C, fun z hz => hC z
    ⟨param (𝒰.chart c) z, subset_closure hz.1.2, coords_param hz.1.1⟩⟩,
    fun z hz => hΛ z hz.1.1 hz.2⟩

end KapustinWitten

end
