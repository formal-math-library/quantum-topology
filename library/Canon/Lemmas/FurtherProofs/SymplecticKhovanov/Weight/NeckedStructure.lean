/-
Structures on the total space with necks at the edges of the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.FixedShears
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Drift
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedShear
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckFamily

/-!
# Structures with necks

The structure of a suspension may be changed in two half discs about the points `0` and `1` of the
edges of the bigon.  There the structures on the fibres become those of two necks, and the fibres
move along vector fields.  Off the half discs the sections over the bigon solve the same equation as
before.  In them their parts in the fibre solve Floer's equation with a term, so without it they are
strips between a subset and its image under a flow.

## Main definitions

* `SeidelSmith.withNecks J J' Y k σ A`: the suspension `A` with other fibres, which move.
* `SeidelSmith.neckedStructure hj J N a r A`: the suspension `A` with two necks.

## Main results

* `Manifold.IsChartExtension.contMDiff_extend`: vector fields are continued by zero.
* `SeidelSmith.IsSuspension.withNecks`: suspensions whose fibres change and move.
* `SeidelSmith.IsSuspension.neckedStructure`: the structure with necks.
-/

open Set EmbeddedKahler HeegaardFloer HeegaardFloer.PathCoefficients Function FloerAnalysis Filter
open FloerAnalysis.GLUB (flatPath)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.IsChartExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M X : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {j : M → X}

/-- A vector field that is zero off a subset which is closed in the extension is continued by
zero. -/
theorem contMDiff_extend (hj : IsChartExtension E j) {Y : M → E}
    (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, E) M))
    {K : Set M} (hK : IsClosed (j '' K)) (hYK : ∀ x ∉ K, Y x = 0) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x => (⟨x, extend j Y 0 x⟩ : TangentBundle 𝓘(ℝ, E) X) := fun q => by
  by_cases hq : q ∈ j '' K
  · obtain ⟨x, -, rfl⟩ := hq
    refine hj.contMDiffAt_of_comp (((hj.contMDiff ∞).contMDiff_tangentMap (m := ∞) (by simp)).comp
      hY x |>.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_))
    exact congrArg (Bundle.TotalSpace.mk (j x'))
      ((hj.isOpenEmbedding.injective.extend_apply _ _ _).trans
        (congrArg (fun L : E →L[ℝ] E => L (Y x')) (hj.mfderiv_eq x').symm))
  · refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : X → Type _)) q
      ).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hq] with x hx
    refine congrArg (Bundle.TotalSpace.mk x) ?_
    by_cases h : ∃ x', j x' = x
    · obtain ⟨x', rfl⟩ := h
      exact (hj.isOpenEmbedding.injective.extend_apply _ _ _).trans
        (hYK x' fun h => hx (mem_image_of_mem j h))
    · exact extend_apply' _ _ _ h

/-- Extended structures agree where the structures do. -/
theorem extendPath_congr {d : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Nonempty M] {j : M → X}
    (hj : IsChartExtension (Fin d → ℂ) j) {K K' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {s : ℝ}
    (h : ∀ x, K s x = K' s x) (q : X) : hj.extendPath K s q = hj.extendPath K' s q := by
  by_cases hq : q ∈ range j
  · obtain ⟨x, rfl⟩ := hq
    rw [hj.extendPath_apply, hj.extendPath_apply, h]
  · rw [hj.extendPath_of_notMem hq, hj.extendPath_of_notMem hq]

end Manifold.IsChartExtension

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- Sheared structures with a larger region of shears. -/
theorem IsSheared.mono {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {O O' : Set (M × B)} {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}
    (hA : IsSheared J O A) (h : O ⊆ O') : IsSheared J O' A :=
  ⟨hA.1, hA.2, fun s hs p hp => hA.3 s hs p fun hp' => hp (h hp')⟩

/-- The equation with a term depends only on the data along the strip. -/
theorem IsTermSolution.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] {T₀ T₁ : Set X}
    {J J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {Y Y' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {κ κ' : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}
    (h : IsTermSolution T₀ T₁ J Y κ D v) (hκ : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, κ' z = κ z)
    (hJ : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, J' z (v z) = J z (v z))
    (hY : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, fderiv ℝ κ' z = 0 ∨ Y' (v z) = Y (v z)) :
    IsTermSolution T₀ T₁ J' Y' κ' D v where
  isOpen := h.isOpen
  contMDiffOn := h.contMDiffOn
  contDiffOn_term := h.contDiffOn_term.congr hκ
  edge_zero := h.edge_zero
  edge_one := h.edge_one
  equation z hz := by
    have h1 : fderiv ℝ κ' z = fderiv ℝ κ z := EventuallyEq.fderiv_eq <| by
      filter_upwards [(h.isOpen.inter (isOpen_Ioo.prod isOpen_univ)).mem_nhds hz] with z' hz'
      exact hκ z' ⟨hz'.1, Ioo_subset_Icc_self hz'.2.1, hz'.2.2⟩
    have h2 (ξ : ℝ × ℝ) : fderiv ℝ κ' z ξ • Y' (v z) = fderiv ℝ κ z ξ • Y (v z) := by
      rcases hY z hz with h3 | h3
      · rw [← h1, h3, zero_apply, zero_smul, zero_smul]
      · rw [h1, h3]
    rw [hJ z hz, h2, h2]
    exact h.equation z hz

variable {d : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P] {J J' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) P}
  {O : Set (P × PlanePair)} {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)}
  {Y : Bool → P → Fin d → ℂ} {k : Bool → ℂ → ℝ}

/-- The suspension `A` with the parts `J'` on the fibres in place of `J`.  The fibres move along the
vector fields `Y b`, for the times `σ b * k b ^ 2` over the bigon. -/
def withNecks (J J' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) P) (Y : Bool → P → Fin d → ℂ)
    (k : Bool → ℂ → ℝ) (σ : Bool → ℝ)
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)) :
    EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair) :=
  drift (fun ζ => σ true * bigonFunction (k true) ζ ^ 2) (Y true)
    (drift (fun ζ => σ false * bigonFunction (k false) ζ ^ 2) (Y false)
      (changeFibres (fun ζ => J (bend ζ)) (fun ζ => J' (bend ζ)) A))

/-- The derivative of a multiple of the square is zero at zero. -/
theorem hasFDerivAt_mul_sq {x : ℝ} (c : ℝ) (hx : x = 0) :
    HasFDerivAt (fun x : ℝ => c * x ^ 2) (0 : ℝ →L[ℝ] ℝ) x := by
  simpa [hx] using ((hasDerivAt_pow 2 x).const_mul c).hasFDerivAt

/-- So the fibres do not move where the function of the bigon is zero. -/
theorem timeDeriv_bigonFunction {κ : ℂ → ℝ} (hκ : ContDiff ℝ ∞ κ) (c : ℝ) {ζ : PlanePair}
    (h : bigonFunction κ ζ = 0) :
    timeDeriv (n := 1 + 1) (fun ζ => c * bigonFunction κ ζ ^ 2) ζ = 0 :=
  ((hasFDerivAt_mul_sq c h).hasMFDerivAt.comp ζ ((contMDiff_bigonFunction hκ).mdifferentiableAt
    (x := ζ) (by simp)).hasMFDerivAt).mfderiv.trans (ContinuousLinearMap.zero_comp _)

/-- Where the fibres do not move, the drift changes nothing. -/
theorem drift_of_timeDeriv_eq_zero {n : ℕ} {M B : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {φ : B → ℝ}
    {Y : M → Fin d → ℂ} {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {s : ℝ} {p : M × B}
    (h : timeDeriv (n := n) φ p.2 = 0) : drift φ Y A s p = A s p := by
  have h1 : flatPath (driftField (n := n) φ Y) s p = 0 := by
    change shearMap ((timeDeriv (n := n) φ p.2).smulRight (Y p.1)) = 0
    rw [h, show (0 : (Fin n → ℂ) →L[ℝ] ℝ).smulRight (Y p.1) = 0 by ext; simp, shearMap_zero]
  change flatPath A s p + (flatPath (driftField (n := n) φ Y) s p * flatPath A s p -
    flatPath A s p * flatPath (driftField (n := n) φ Y) s p) = flatPath A s p
  rw [h1, zero_mul, mul_zero, sub_zero, add_zero]

/-- **Two necks.**  The parts of a suspension on the fibres may be changed where it is not sheared,
and over the bigon the fibres may move along vector fields. -/
theorem IsSuspension.withNecks (hA : IsSuspension J O A)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      (shearedPath (n := 1 + 1) fun ζ : PlanePair => J' (bend ζ)))
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, J' (bend p.2) s p.1 = J (bend p.2) s p.1)
    (hY : ∀ b, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      fun x => (⟨x, Y b x⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) P))
    (hk : ∀ b, ContDiff ℝ ∞ (k b)) (hk' : ∀ b β, k b β ≠ 0 → |β.im| ≤ 1 / 4) (σ : Bool → ℝ) :
    IsSuspension J' (O ∪ shearRegion {x | ∃ b, Y b x ≠ 0}) (withNecks J J' Y k σ A) ∧
      ∀ (T₀ T₁ : Set (P × PlanePair)) (D : Set (ℝ × ℝ)) (w : ℝ × ℝ → P × PlanePair),
        IsStripSolution T₀ T₁ (fun z => withNecks J J' Y k σ A z.1) D w →
        (∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, (w z).2 = (rightCorner, stripForm planeBigon z)) →
        ((∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, (∀ b, k b (z.1 + z.2 * Complex.I) = 0) ∧
            J' (bend (w z).2) z.1 (w z).1 = J (bend (w z).2) z.1 (w z).1) →
          IsStripSolution T₀ T₁ (fun z => A z.1) D w) ∧
        ∀ b, (∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, w z ∉ O ∧ k (!b) (z.1 + z.2 * Complex.I) = 0) →
          IsTermSolution (Prod.fst '' T₀) (Prod.fst '' T₁) (fun z => J' (bend (w z).2) z.1) (Y b)
            (fun z => σ b * k b (z.1 + z.2 * Complex.I) ^ 2) D fun z => (w z).1 := by
  set ψ : Bool → PlanePair → ℝ := fun b ζ => σ b * bigonFunction (k b) ζ ^ 2 with hψ
  have h1 (b : Bool) : ContMDiff 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) ∞ (ψ b) :=
    contMDiff_const.mul ((contMDiff_bigonFunction (hk b)).pow 2)
  set A₁ := changeFibres (fun ζ : PlanePair => J (bend ζ)) (fun ζ => J' (bend ζ)) A with hA₁
  have h2 : IsSuspension J' O A₁ := hA.changeFibres hA.isAlmostComplexPath_shearedPath hJ' hO
  set O' : Set (P × PlanePair) := O ∪ shearRegion {x | ∃ b, Y b x ≠ 0} with hO'
  have h3 {A₂ : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)}
      (hA₂ : IsSuspension J' O' A₂) (b : Bool) : IsSuspension J' O' (drift (ψ b) (Y b) A₂) := by
    refine hA₂.drift (h1 b) (hY b) fun p hp => ?_
    by_contra! h4
    refine hp (Or.inr ⟨⟨b, h4.1⟩, fun h5 => h4.2 (timeDeriv_bigonFunction (hk b) _
      (bigonFunction_eq_zero ?_))⟩)
    rcases h5 with h5 | h5 | h5
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (h5.trans (le_abs_self _)))
    · exact Or.inr (Or.inl (by linarith [neg_le_abs (position p.2.2), h5.2]))
  have h4 := h2.mono (subset_union_left : O ⊆ O')
  refine ⟨h3 (h3 h4 false) true, fun T₀ T₁ D w hw hw2 => ?_⟩
  have h5 (b : Bool) {z : ℝ × ℝ} (hz : z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ)
      (h : k b (z.1 + z.2 * Complex.I) = 0) : fderiv ℝ (fun z => ψ b (w z).2) z = 0 := by
    have h6 : (fun z => ψ b (w z).2) =ᶠ[𝓝 z] fun z => σ b * k b (z.1 + z.2 * Complex.I) ^ 2 := by
      filter_upwards [(hw.isOpen.inter (isOpen_Ioo.prod isOpen_univ)).mem_nhds hz] with z' hz'
      have h7 : z' ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ := ⟨hz'.1, Ioo_subset_Icc_self hz'.2.1, hz'.2.2⟩
      rw [hw2 z' h7, hψ]
      simp only
      rw [bigonFunction_planeBigon (hk' b) h7.2]
    have h7 : DifferentiableAt ℝ (fun z : ℝ × ℝ => k b (z.1 + z.2 * Complex.I)) z :=
      ((hk b).differentiable (by simp)).differentiableAt.comp z (by fun_prop)
    rw [h6.fderiv_eq]
    exact ((hasFDerivAt_mul_sq (σ b) h).comp z h7.hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.zero_comp _)
  refine ⟨fun hD => ?_, fun b hD => ?_⟩
  · have h6 := (h3 h4 false).isStripSolution_of_drift (h1 true) hw fun z hz =>
      ⟨h5 true hz ((hD z hz).1 true), rfl⟩
    exact h4.isStripSolution_of_drift (h1 false) h6 fun z hz => ⟨h5 false hz ((hD z hz).1 false),
      (changeFibres_of_eq (J := fun ζ : PlanePair => J (bend ζ))
        (J' := fun ζ : PlanePair => J' (bend ζ)) (hD z hz).2).symm⟩
  · have h6 : IsStripSolution T₀ T₁
        (fun z => drift (ψ !b) (Y !b) (drift (ψ b) (Y b) A₁) z.1) D w := by
      cases b
      · exact hw
      · exact { hw with
          equation := fun z hz => by
            rw [drift_comm ⟨_, h2.exists_shear z.1 (Ioo_subset_Icc_self hz.2.1) (w z)⟩]
            exact hw.equation z hz }
    have h7 := (h3 h4 b).isStripSolution_of_drift (h1 !b) h6 fun z hz =>
      ⟨h5 _ hz (hD z hz).2, rfl⟩
    exact (h2.isTermSolution_drift (h1 b) h7 (fun z hz => (hD z hz).1) (fun p => mem_image_of_mem _)
      fun p => mem_image_of_mem _).congr (fun z hz => by
        rw [hw2 z hz, hψ]
        simp only
        rw [bigonFunction_planeBigon (hk' b) hz.2]) (fun _ _ => rfl) fun _ _ => Or.inr rfl

section Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [Nonempty Z] {ι : Z → E} {C : Set Z}
  {j : Z → P} (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}

/-- The products of the structures of a tamed family, extended to `P`, are smooth. -/
theorem IsTamedFamily.isAlmostComplexPath_extendPath (hJ : IsTamedFamily ι C J)
    (hP : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) P))
    (hC : IsClosed (j '' C)) : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      (shearedPath (n := 1 + 1) fun ζ : PlanePair => hj.extendPath (J (bend ζ))) := by
  have : Nonempty PlanePair := ⟨corners (true, true)⟩
  have h := isAlmostComplexPath_shearedPath (fun r => (hJ.isTamedStructure r).isAlmostComplexPath)
    hJ.contDiffOn contMDiff_bend isAlmostComplexPath_complexStructurePath_planePair
  exact ((isSheared_shearedPath (O := ∅) h).extend hj hP
    isAlmostComplexPath_complexStructurePath_planePair hC (fun _ h => h.elim) fun ζ s hs x hx =>
      (hJ.isTamedStructure (bend ζ)).eq_complexStructure s hs x hx).isAlmostComplexPath_shearedPath

/-- The suspension `A` with necks at the points `0` and `1` of the edges of the bigon. -/
def neckedStructure (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
    (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z) (N : Bool → NeckData d Z) (a r : ℝ)
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)) :
    EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair) :=
  withNecks (fun t => hj.extendPath (J t)) (fun t => hj.extendPath (neckedFamily J N a r t))
    (fun b => extend j (N b).velocity 0) (fun b β => neckPush a r (edgeCoordinate b β))
    (fun b => (N b).push) A

/-- **The structure with necks.** -/
theorem IsSuspension.neckedStructure (hι : IsKahlerEmbedding (d := d) ι)
    (hP : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) P))
    (hC : IsClosed (j '' C)) (hJ : IsTamedFamily ι C J)
    (hJi : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), J t = complexStructurePath (d := d) Z)
    (hA : IsSuspension (fun t => hj.extendPath (J t)) O A)
    (hO : ∀ p ∈ O, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4)) {N : Bool → NeckData d Z}
    (hN : ∀ b, (N b).IsTamed ι C) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1 / 16) :
    IsSuspension (fun t => hj.extendPath (neckedFamily J N a r t))
        (O ∪ shearRegion {x | ∃ b, extend j (N b).velocity 0 x ≠ 0})
        (neckedStructure hj J N a r A) ∧
      ∀ (T₀ T₁ : Set (P × PlanePair)) (D : Set (ℝ × ℝ)) (w : ℝ × ℝ → P × PlanePair),
        IsStripSolution T₀ T₁ (fun z => neckedStructure hj J N a r A z.1) D w →
        (∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, (w z).2 = (rightCorner, stripForm planeBigon z)) →
        ((∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, ∀ b, r ≤ ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖) →
          IsStripSolution T₀ T₁ (fun z => A z.1) D w) ∧
        ∀ b, (∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
            ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ ≤ 1 / 16) →
          IsTermSolution (Prod.fst '' T₀) (Prod.fst '' T₁)
            (fun z => hj.extendPath ((N b).fibres a r b (bend (w z).2)) z.1)
            (extend j (N b).velocity 0) (fun z => (N b).time a r b (z.1 + z.2 * Complex.I)) D
            fun z => (w z).1 := by
  have h3 (b : Bool) {β : ℂ} (hβ : neckPush a r (edgeCoordinate b β) ≠ 0) : |β.im| ≤ 1 / 4 :=
    (abs_im_le_of_neckPush_ne_zero hr hβ).trans (hr'.trans (by norm_num))
  obtain ⟨hA', h2⟩ := hA.withNecks (J' := fun t => hj.extendPath (neckedFamily J N a r t))
    (Y := fun b => extend j (N b).velocity 0) (k := fun b β => neckPush a r (edgeCoordinate b β))
    ((isTamedFamily_neckedFamily hN hr hr' hJi hι hJ ha).isAlmostComplexPath_extendPath hj hP hC)
    (fun s _ p hp => hj.extendPath_congr (neckedFamily_of_notMem hN hr hr' (hO p hp)) p.1)
    (fun b => hj.contMDiff_extend (hN b).contMDiff_velocity hC (hN b).velocity_eq_zero)
    (fun b => (contDiff_neckPush ha).comp (contDiff_edgeCoordinate b)) (fun b β hβ => h3 b hβ)
    fun b => (N b).push
  refine ⟨hA', fun T₀ T₁ D w hw hw2 => ?_⟩
  obtain ⟨h4, h5⟩ := h2 T₀ T₁ D w hw hw2
  have h6 {z : ℝ × ℝ} (hz : z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ) : z ∈ HeegaardFloer.strip ∧
      (w z).2 = (rightCorner, stripForm planeBigon z) :=
    have h : z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ := ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
    ⟨h.2, hw2 z h⟩
  refine ⟨fun hD => h4 fun z hz => ⟨fun b => neckPush_of_ge hr (hD z hz b), ?_⟩,
    fun b hD => ?_⟩
  · obtain ⟨h7, h8⟩ := h6 hz
    refine hj.extendPath_congr (neckedFamily_of_le hN hr fun b ht => ?_) _
    rw [h8] at ht ⊢
    rw [stripTime_bend h7 ht]
    exact hD z hz b
  · have h7 {z : ℝ × ℝ} (hz : z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ) : bend (w z).2 ∈ Ioo (0 : ℝ) 1 ∧
        ‖edgeCoordinate b (z.1 + stripTime (bend (w z).2) * Complex.I)‖ ≤ 1 / 16 := by
      obtain ⟨h8, h9⟩ := h6 hz
      have h10 := hD z hz
      have h11 : |z.2| ≤ 1 / 3 := by simpa using
        (abs_im_le_edgeCoordinate b _).trans (h10.trans (by norm_num : _ ≤ (1 / 3 : ℝ)))
      have h12 := bend_planeBigon_mem h8 h11
      rw [h9, stripTime_bend h8 h12]
      exact ⟨h12, h10⟩
    refine (h5 b fun z hz => ⟨fun h => hO _ h (mem_Icc_of_norm_edgeCoordinate_le (h7 hz).1
      (h7 hz).2), neckPush_of_ge hr (hr'.trans (le_norm_edgeCoordinate_not (by norm_num)
        (hD z hz)))⟩).congr (fun _ _ => rfl) (fun z hz => ?_) fun _ _ => Or.inr rfl
    exact hj.extendPath_congr
      (fun x => (neckedFamily_of_mem hN hr hr' hJi (h7 hz).1 (h7 hz).2 x).symm) _

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P] [Nonempty Z] in
include hj in
/-- The fibres move over the given part only. -/
theorem mem_image_of_mem_shearRegion {N : Bool → NeckData d Z} (hN : ∀ b, (N b).IsTamed ι C)
    {p : P × PlanePair} (hp : p ∈ shearRegion {x | ∃ b, extend j (N b).velocity 0 x ≠ 0}) :
    p.1 ∈ j '' C := by
  obtain ⟨⟨b, hb⟩, -⟩ := hp
  obtain ⟨x, hx⟩ : ∃ x, j x = p.1 := not_not.1 fun h => hb (extend_apply' _ _ _ h)
  rw [← hx, hj.isOpenEmbedding.injective.extend_apply] at hb
  exact ⟨x, not_not.1 fun h => hb ((hN b).velocity_eq_zero x h), hx⟩

/-- Where nothing is pushed and the fibres are the old ones, the structure with necks is the old
one. -/
theorem neckedStructure_eq {N : Bool → NeckData d Z} {a r : ℝ} (ha : 0 < a) {s : ℝ}
    {p : P × PlanePair}
    (h : ∀ b, bigonFunction (fun β => neckPush a r (edgeCoordinate b β)) p.2 = 0)
    (h' : ∀ x, neckedFamily J N a r (bend p.2) s x = J (bend p.2) s x) :
    neckedStructure hj J N a r A s p = A s p := by
  have h1 (b : Bool) := timeDeriv_bigonFunction ((contDiff_neckPush (r := r) ha).comp
    (contDiff_edgeCoordinate b)) (N b).push (h b)
  exact (drift_of_timeDeriv_eq_zero (h1 true)).trans ((drift_of_timeDeriv_eq_zero (h1 false)).trans
    (changeFibres_of_eq (hj.extendPath_congr h' p.1)))

/-- **The structure with necks** is the old one except halfway. -/
theorem neckedStructure_of_notMem {N : Bool → NeckData d Z} (hN : ∀ b, (N b).IsTamed ι C) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1 / 16) {s : ℝ} {p : P × PlanePair}
    (hp : bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4)) : neckedStructure hj J N a r A s p = A s p := by
  refine neckedStructure_eq hj ha (fun b => ?_) (neckedFamily_of_notMem hN hr hr' hp)
  by_contra h
  rw [bend_eq_of_bigonFunction_ne_zero h] at hp
  exact hp (mem_Icc_of_abs_le ((abs_im_le_of_neckPush_ne_zero hr fun h' =>
    h (bigonFunction_eq_zero (.inr (.inr h')))).trans hr'))

end Extension

end SeidelSmith
