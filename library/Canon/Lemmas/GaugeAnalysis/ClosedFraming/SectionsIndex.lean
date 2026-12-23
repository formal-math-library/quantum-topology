/-
The index on decaying sections is the index of the equation on bounded paths.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense

/-!
# The index on decaying sections

An operator `d/dt - T + K(t)` whose term of order zero converges exponentially to two ends with
gaps around zero has on the decaying sections the kernel of the equation on bounded paths in the
completion, as bounded solutions decay, and its cokernel, as every class of bounded right hand
sides has a decaying smooth one.  So its index there is the index of that equation.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.boundedFields hA`: the fields of a decaying section.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.index_sections`: the index.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.hasIndexOne_iff_index`: index one of a
  path of connections.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A₀ : Form M} (hA : IsConnection A₀)

include hA in
/-- A bump of the time times smooth fields is a decaying section. -/
theorem smul_toPair_mem_sections [ConnectedSpace M] {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (v : PairFields e) : (fun t => χ t • toPair v) ∈ sections e := by
  refine mem_sections_iff.2 ⟨1, one_pos, ?_⟩
  set c : ℝ → ℝ := fun t => Real.exp (weightExponent (-1) 1 t) * χ t
  have hc : ∀ j, IsBddSmooth j c := isBddSmooth_of_hasCompactSupport
    ((contDiff_weightExponent _ _).exp.mul hχ) hs.mul_left
  have hb : IsBddFieldPath (solvableOperator_extendedHessianEnd hA) fun t => c t • v := fun n j =>
    by
    simp only [map_smul]
    exact (hc j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight _)
  have h := isBddPairPath_toPair hA hb
  simpa only [map_smul, c, ← smul_smul] using h

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The elements of the submodule of decaying sections are decaying sections. -/
theorem mem_sections (u : sectionsSubmodule e) : (u : PairPath M) ∈ sections e :=
  (Set.ext_iff.1 coe_sectionsSubmodule _).1 u.2

include hA in
/-- The fields of a decaying section are bounded. -/
theorem coe_smoothField_mem_bounded (u : sectionsSubmodule e) :
    (fun t => (smoothField e ⟨u, sectionsSubmodule_le_smoothPaths u.2⟩ t :
      Completion (PairFields e))) ∈ weightedBounded (weightExponent 0 0) := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 (mem_sections u)
  exact coe_smoothField_mem_weightedBounded hA
    (u := ⟨u, sectionsSubmodule_le_smoothPaths u.2⟩)
    (isBddPairPath_exp_smul_of_le (a := -δ) (b := δ) (by linarith) hδ.le hb)

/-- The fields of a decaying section as a bounded path in the completion. -/
def boundedFields : sectionsSubmodule e →ₗ[ℝ] ℝ →ᵇ Completion (PairFields e) where
  toFun u := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (smoothField e ⟨u, sectionsSubmodule_le_smoothPaths u.2⟩ t :
      Completion (PairFields e)))
    (coe_smoothField_mem_bounded hA u).1 (coe_smoothField_mem_bounded hA u).2.choose
    fun t => by simpa [weightExponent] using (coe_smoothField_mem_bounded hA u).2.choose_spec t
  map_add' u v := BoundedContinuousFunction.ext fun t => by
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      BoundedContinuousFunction.coe_add, Pi.add_apply, ← Completion.coe_add]
    exact congrArg _ (toPair_injective (by simp only [toPair_smoothField, map_add]; rfl))
  map_smul' c u := BoundedContinuousFunction.ext fun t => by
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, RingHom.id_apply,
      BoundedContinuousFunction.coe_smul, ← Completion.coe_smul]
    exact congrArg _ (toPair_injective (by simp only [toPair_smoothField, map_smul]; rfl))

/-- The fields determine the section. -/
theorem injective_boundedFields : Function.Injective (boundedFields (e := e) hA) := fun u v h =>
  Subtype.ext (funext fun t => by
    have := congrArg toPair (Completion.coe_injective _ (DFunLike.congr_fun h t))
    simpa using this)

/-- Every bump times a vector of the dense set of fields is reached. -/
theorem exists_boundedFields_bump [ConnectedSpace M] (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) :
    ∀ v ∈ range ((↑) : PairFields e → Completion (PairFields e)),
      ∃ u, ∀ t, boundedFields hA u t = χ t • v := by
  rintro _ ⟨φ, rfl⟩
  refine ⟨⟨_, (Set.ext_iff.1 coe_sectionsSubmodule _).2 (smul_toPair_mem_sections hA hχ hs φ)⟩,
    fun t => ?_⟩
  rw [← Completion.coe_smul]
  exact congrArg ((↑) : PairFields e → Completion (PairFields e))
    (toPair_injective (by rw [toPair_smoothField, map_smul]))

namespace IsZeroOrderPath

variable {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μp μm κ C : ℝ}
  {D : PairPath M → PairPath M}
  (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
    toPair (K t (smoothField e u t) - extendedHessianEnd hA (smoothField e u t)))

include hD

/-- The operator keeps decaying sections. -/
theorem maps_sections [ConnectedSpace M] (hK : IsZeroOrderPath hA K B) :
    ∀ u ∈ sectionsSubmodule e, D u ∈ sectionsSubmodule e := fun u hu => by
  have hsm := sectionsSubmodule_le_smoothPaths hu
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 (mem_sections ⟨u, hu⟩)
  rw [← SetLike.mem_coe, coe_sectionsSubmodule]
  exact mem_sections_iff.2 ⟨δ, hδ, hK.isBddPairPath_apply hA hD (u := ⟨u, hsm⟩) hb⟩

/-- The fields solve weakly. -/
theorem isWeak_boundedFields [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    {u f : sectionsSubmodule e} (hf : D u = f) :
    IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B
      (boundedFields hA f) (boundedFields hA u) := by
  obtain ⟨δ, -, hb⟩ := mem_sections_iff.1 (mem_sections u)
  exact hK.isWeak_smoothField hA hD (u := ⟨u, sectionsSubmodule_le_smoothPaths u.2⟩)
    (f := ⟨f, sectionsSubmodule_le_smoothPaths f.2⟩) hb hf

/-- **Bounded solutions for decaying right hand sides are decaying sections.** -/
theorem exists_section_of_isWeak [ConnectedSpace M] (hK : IsZeroOrderPath hA K B) (hκ : 0 < κ)
    (hBp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hBm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bp μp)
    (hm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bm μm)
    (g : sectionsSubmodule e) (x : ℝ →ᵇ Completion (PairFields e))
    (hx : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B (boundedFields hA g) x) :
    ∃ u, boundedFields hA u = x ∧ D (u : sectionsSubmodule e) = g := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 (mem_sections g)
  obtain ⟨r, hr, hrδ, hxr⟩ := exists_decay_of_bounded hκ hBp hBm hp hm hx hδ
    (coe_smoothField_mem_weightedBounded hA (u := ⟨g, sectionsSubmodule_le_smoothPaths g.2⟩) hb)
  obtain ⟨w, hw, hDw, hwx⟩ := hK.exists_weightedSolution hA hD
    (f := ⟨g, sectionsSubmodule_le_smoothPaths g.2⟩) (a := -r) (b := r)
    (isBddPairPath_exp_smul_of_le (a := -δ) (b := δ)
      (neg_le_neg hrδ) hrδ hb) hxr hx
  refine ⟨⟨w, ?_⟩, BoundedContinuousFunction.ext fun t => hwx t, hDw⟩
  rw [← SetLike.mem_coe, coe_sectionsSubmodule]
  exact mem_sections_iff.2 ⟨_, hr, hw⟩

/-- **The index on decaying sections.** -/
theorem index_sections [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    (hlin : IsLinearMap ℝ fun u : sectionsSubmodule e => D u) (hκ : 0 < κ)
    (hBp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hBm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bp μp)
    (hm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bm μm) :
    FiniteDimensional ℝ (restrictMap hlin (hK.maps_sections hA hD)).ker ∧
      FiniteDimensional ℝ (sectionsSubmodule e ⧸
        (restrictMap hlin (hK.maps_sections hA hD)).range) ∧
      (restrictMap hlin (hK.maps_sections hA hD)).index =
        index toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B := by
  obtain ⟨Gp, hGp⟩ := hp.exists_end 0 (by simpa using hp.pos)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hm.pos)
  rw [zero_smul, add_zero] at hGp hGm
  exact index_eq_index hGp hGm (tendsto_atTop_of_norm_sub_le hκ hBp)
    (tendsto_atBot_of_norm_sub_le hκ hBm) _ (injective_boundedFields hA)
    (fun u => hK.isWeak_boundedFields hA hD rfl)
    (fun g x hx => by
      obtain ⟨u, hu, hDu⟩ := hK.exists_section_of_isWeak hA hD hκ hBp hBm hp hm g x hx
      exact ⟨u, hu, Subtype.ext hDu⟩)
    Completion.denseRange_coe (exists_boundedFields_bump hA)

/-- **Index one on decaying sections** is index one of the equation on bounded paths. -/
theorem hasIndexOne_iff_index [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
    {A : ℝ → Form M} (hDA : D = linearizedOperator P π A) (hK : IsZeroOrderPath hA K B)
    (hlin : IsLinearMap ℝ fun u : sectionsSubmodule e => D u) (hκ : 0 < κ)
    (hBp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hBm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bp μp)
    (hm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bm μm) :
    HasIndexOne P π A ↔
      index toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B = 1 := by
  obtain ⟨hk, hc, hi⟩ := hK.index_sections hA hD hlin hκ hBp hBm hp hm
  subst hDA
  rw [hasIndexOne_iff (coe_sectionsSubmodule) hlin (hK.maps_sections hA hD), hi]
  exact ⟨fun h => h.2.2, fun h => ⟨hk, hc, h⟩⟩

end IsZeroOrderPath

end FarTopology.InstantonClosed.Cylinder

end
