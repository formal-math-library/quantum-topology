/-
Necks with a flow that is cut off.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EdgeTerm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckCoordinates

/-!
# Necks with a flow that is cut off

The data of a neck have to be trivial off a compact subset, so the flow that pushes the fibres and
its velocity are cut off.  Solutions that do not leave the region where the cut-off is one solve the
equation for the flow itself.

## Main definitions

* `SeidelSmith.cutOffNeck F ψ Y K σ`: the data.

## Main results

* `SeidelSmith.IsTamedStructure.isTamed_cutOffNeck`: they are tamed.
* `SeidelSmith.NeckData.IsTamed.comp_edgePoint`: solutions about the point of the edges.
* `SeidelSmith.IsTermSolution.exists_of_cutOffNeck`: the solutions over the half disc.
-/

open Set EmbeddedKahler HeegaardFloer HeegaardFloer.PathCoefficients Function FloerAnalysis
open SymplecticKhovanov (pushTime pushAngle)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {B₀ B : Set M} {F : ℝ → M → M}
  {ψ : M → ℝ} {Y : M → Fin d → ℂ} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {σ a r : ℝ}

/-- The carried structure at a point depends only on the time and the structures there. -/
theorem carriedFamily_congr {c c' : (ℝ × ℝ) × M → ℝ}
    {K K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {r s r' s' : ℝ} {x : M}
    (hc : c ((r, s), x) = c' ((r', s'), x)) (hK : K r s = K' r' s') :
    carriedFamily F c K r s x = carriedFamily F c' K' r' s' x := by
  let G (t : ℝ) (L : M → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (flowDeriv F t (F (-t) x)).comp ((L (F (-t) x)).comp (flowDeriv F (-t) x))
  exact congrArg₂ G hc hK

/-- Structures carried by two flows that agree on an open set. -/
theorem carriedFamily_eq_of_eqOn {F₁ : ℝ → M → M} {U : Set M} (hU : IsOpen U)
    (hF : ∀ t, EqOn (F₁ t) (F t) U) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (r s : ℝ) {t : ℝ}
    {x : M} (hx : x ∈ U) (hx' : F (-t) x ∈ U) :
    carriedFamily F₁ (fun _ => t) K r s x = carriedFamily F (fun _ => t) K r s x := by
  have h1 (t : ℝ) {x : M} (hx : x ∈ U) : flowDeriv (d := d) F₁ t x = flowDeriv F t x :=
    ((hF t).eventuallyEq_of_mem (hU.mem_nhds hx)).mfderiv_eq
  let G (y : M) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (flowDeriv F₁ t y).comp ((K r s y : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp A)
  refine (congrArg₂ G (hF (-t) hx) (h1 (-t) hx)).trans ?_
  exact congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => A.comp
    ((K r s (F (-t) x) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (flowDeriv F (-t) x))) (h1 t hx')

/-- The structures over the half disc. -/
theorem NeckData.fibres_eq_carriedFamily {N : NeckData d M} {b : Bool} (ha : 0 < a) (hr : 0 < r)
    (hr' : r ≤ 1 / 16) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) {z : ℂ}
    (hz : z = q.1 + q.2 * Complex.I) (x : M) :
    N.fibres a r b (bend (rightCorner, stripForm planeBigon q)) q.1 x =
      carriedFamily N.flow (fun _ => N.time a r b z * N.cutoff x)
        (fun _ => N.family (neckCutoff a r ‖edgeCoordinate b z‖)) 0
        (1 / 2 + neckAngle a r (edgeCoordinate b z)) x := by
  have h1 {k : ℂ → ℝ} (hk : IsShortFunction k) :
      bendFunction k (bend (rightCorner, stripForm planeBigon q), q.1) = k z :=
    (bendFunction_planeBigon hk.2 hq).trans (congrArg k hz.symm)
  rw [fibres, bigonFamily]
  refine carriedFamily_congr (d := d) ?_ ?_
  · rw [h1 (isShortFunction_time ha hr hr')]
  · rw [h1 (isShortFunction_cutoff ha hr hr'), h1 (isShortFunction_angle ha hr hr')]

/-- The data of a neck on which the flow `F` with the velocity `Y` pushes for the time `σ`, cut off
by the function `ψ`, and the structures are `K`. -/
def cutOffNeck (F : ℝ → M → M) (ψ : M → ℝ) (Y : M → Fin d → ℂ)
    (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (σ : ℝ) : NeckData d M where
  flow := F
  cutoff := ψ
  velocity x := ψ x • Y x
  family t s := K (Real.smoothTransition t * s)
  push := σ

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- These data are tamed. -/
theorem IsTamedStructure.isTamed_cutOffNeck (hK : IsTamedStructure ι B₀ K)
    (hK0 : K 0 = complexStructurePath (d := d) M 0) (hF : IsSymplecticFlow (d := d) ι F)
    (hψ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψB : ∀ x ∉ B, ψ x = 0)
    (hY : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M)) :
    (cutOffNeck F ψ Y K σ).IsTamed ι (B₀ ∪ B) where
  isSymplecticFlow := hF
  contMDiff_cutoff := hψ
  cutoff_eq_zero x hx := hψB x fun h => hx (Or.inr h)
  contMDiff_velocity := hψ.smul_section hY
  velocity_eq_zero x hx := smul_eq_zero_of_left (hψB x fun h => hx (Or.inr h)) _
  isTamedFamily := by
    have h1 : IsTamedFamily ι (B₀ ∪ B) fun _ => K := by
      refine ⟨fun x₀ => ?_, fun _ => ⟨hK.isAlmostComplexPath, hK.pos, fun s hs x hx =>
        hK.eq_complexStructure s hs x fun h => hx (Or.inl h)⟩⟩
      exact ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hK.isAlmostComplexPath).2 x₀).comp
        contDiff_snd.contDiffOn fun q hq => hq.2
    refine h1.reparam (f := fun _ => 0) (g := fun q => Real.smoothTransition q.1 * q.2)
      contDiffOn_const ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_snd).contDiffOn fun q hq => ⟨mul_nonneg (Real.smoothTransition.nonneg _) hq.2.1,
          mul_le_one₀ (Real.smoothTransition.le_one _) hq.2.1 hq.2.2⟩
  family_zero := funext fun s => by
    change K (Real.smoothTransition 0 * s) = _
    rw [Real.smoothTransition.zero, zero_mul]
    exact hK0

variable [Nonempty M] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} (hj : Manifold.IsChartExtension (Fin d → ℂ) j)

/-- Squares of the continued structures. -/
theorem _root_.Manifold.IsChartExtension.extendPath_extendPath
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {s : ℝ}
    (hJ : ∀ x (u : Fin d → ℂ), (J s x (J s x u) : Fin d → ℂ) = -u) (p : X) (u : Fin d → ℂ) :
    (hj.extendPath J s p (hj.extendPath J s p u) : Fin d → ℂ) = -u := by
  by_cases hp : p ∈ range j
  · obtain ⟨x, rfl⟩ := hp
    rw [hj.extendPath_apply]
    exact hJ x u
  · rw [hj.extendPath_of_notMem hp]
    change Complex.I • Complex.I • u = -u
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]

variable {D : Set (ℝ × ℝ)} {w : ℝ × ℝ → X} {b : Bool}

/-- Solutions over the half disc, in the coordinate about the point of the edges. -/
theorem NeckData.IsTamed.comp_edgePoint {N : NeckData d M} (hN : N.IsTamed ι B) (ha : 0 < a)
    (hr : 0 < r) (hr' : r ≤ 1 / 16) {T : Bool → Set X} {Y : X → Fin d → ℂ} {κ : ℝ × ℝ → ℝ}
    (hw : IsTermSolution (T false) (T true) (fun z => hj.extendPath (N.fibres a r b
      (bend (rightCorner, stripForm planeBigon z))) z.1) Y κ D w) :
    IsTermSolution (T b) (T !b) (fun z => hj.extendPath (N.fibres a r b
        (bend (rightCorner, stripForm planeBigon (edgePoint b z)))) (edgePoint b z).1) Y
      (fun z => κ (edgePoint b z)) (edgePoint b ⁻¹' D) fun z => w (edgePoint b z) :=
  hw.comp_edgePoint (fun z hz u => hj.extendPath_extendPath (fun x u =>
    ((hN.isTamedFamily_fibres ha hr hr' b).isTamedStructure _).isAlmostComplexPath.1 z.1
      (Ioo_subset_Icc_self hz.2.1) x u) _ u) b

/-- **Solutions over the half disc.**  The part of the solution in the manifold solves the equation
for the flow itself if it does not see the cut-off. -/
theorem IsTermSolution.exists_of_cutOffNeck (hN : (cutOffNeck F ψ Y K σ).IsTamed ι B) (ha : 0 < a)
    (hr : 0 < r) (hr' : r ≤ 1 / 16) {V : Bool → Set M}
    (hw : IsTermSolution (j '' V false) (j '' V true)
      (fun z => hj.extendPath ((cutOffNeck F ψ Y K σ).fibres a r b
        (bend (rightCorner, stripForm planeBigon z))) z.1)
      (extend j (cutOffNeck F ψ Y K σ).velocity 0)
      (fun z => (cutOffNeck F ψ Y K σ).time a r b (z.1 + z.2 * Complex.I)) D w)
    (hψ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x, j x = w (edgePoint b z) →
      neckPush a r (z.1 + z.2 * Complex.I) = 0 ∨ ψ x = 1) :
    ∃ (U : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), IsTermSolution (V b) (V !b)
        (fun z => carriedFamily F (fun _ => pushTime σ a r z) (fun _ => K) 0 (pushAngle a r z)) Y
        (pushTime σ a r) U v ∧ (∀ z x, j x = w (edgePoint b z) → v z = x) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), edgePoint b z ∈ D → w (edgePoint b z) ∈ range j →
        z ∈ U := by
  have h1 := hN.comp_edgePoint hj ha hr hr' (T := fun b => j '' V b) hw
  obtain ⟨U, hU, hU'⟩ := continuousOn_iff'.1 h1.contMDiffOn.continuousOn _
    hj.isOpenEmbedding.isOpen_range
  have h2 (z : ℝ × ℝ) (x : M) (hx : j x = w (edgePoint b z)) : invFun j (w (edgePoint b z)) = x :=
    hx ▸ leftInverse_invFun hj.isOpenEmbedding.injective x
  have h3 : ∀ z ∈ edgePoint b ⁻¹' D ∩ U ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      j (invFun j (w (edgePoint b z))) = w (edgePoint b z) := fun z hz =>
    invFun_eq (hU'.ge ⟨hz.1.2, hz.1.1, hz.2⟩).1
  refine ⟨edgePoint b ⁻¹' D ∩ U, fun z => invFun j (w (edgePoint b z)), ?_, h2,
    fun z hz hzD hzj => ⟨hzD, (hU'.le ⟨hzj, hzD, hz⟩).1⟩⟩
  have h4 (z : ℝ × ℝ) : (cutOffNeck F ψ Y K σ).time a r b
      ((edgePoint b z).1 + (edgePoint b z).2 * Complex.I) = pushTime σ a r z := by
    rw [NeckData.time, edgeCoordinate_edgePoint]
    rfl
  have h5 : ∀ z ∈ edgePoint b ⁻¹' D ∩ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      neckPush a r (z.1 + z.2 * Complex.I) = 0 ∨ ψ (invFun j (w (edgePoint b z))) = 1 :=
    fun z hz => have hz' := ⟨Ioo_subset_Icc_self hz.2.1, mem_univ z.2⟩
      hψ z hz' _ (h3 z ⟨hz.1, hz'⟩)
  refine ((h1.mono (h1.isOpen.inter hU) fun z hz => hz.1.1).of_isChartExtension hj h3).congr
    (fun z _ => (h4 z).symm) (fun z hz => ?_) fun z hz => ?_
  · have hs := edgePoint_mem_Icc b ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
    refine Eq.trans ?_ (hj.extendPath_apply _).symm
    refine Eq.trans ?_ (NeckData.fibres_eq_carriedFamily ha hr hr' hs rfl _).symm
    refine carriedFamily_congr (d := d) ?_ ?_
    · rw [h4]
      rcases h5 z hz with h | h
      · simp [pushTime, h]
      · exact (mul_one _).symm.trans (congrArg (_ * ·) h.symm)
    · rw [edgeCoordinate_edgePoint]
      rfl
  · rcases h5 z hz with h | h
    · left
      have h6 : DifferentiableAt ℝ (fun z : ℝ × ℝ => neckPush a r (z.1 + z.2 * Complex.I)) z :=
        ((contDiff_neckPush ha).differentiable (by simp) _).comp z
          (by fun_prop : DifferentiableAt ℝ (fun z : ℝ × ℝ => (z.1 + z.2 * Complex.I : ℂ)) z)
      exact ((hasFDerivAt_mul_sq σ h).comp z h6.hasFDerivAt).fderiv.trans
        (ContinuousLinearMap.zero_comp _)
    · right
      refine Eq.trans ?_ (hj.isOpenEmbedding.injective.extend_apply _ _ _).symm
      exact ((congrArg (· • Y _) h).trans (one_smul ℝ _)).symm

end SeidelSmith
