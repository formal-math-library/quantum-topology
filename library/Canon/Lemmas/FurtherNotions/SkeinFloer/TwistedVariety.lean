/-
The complex symplectic structure of the twisted character variety.
-/
import Canon.FurtherTheory.LagrangianFloer.FramedLagrangians.TwistedVariety
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Unique
import Canon.Lemmas.Manifold.HomeomorphPullback

/-!
# The twisted character variety is a complex symplectic manifold

The space of classes of twisted representations is homeomorphic to every complex symplectic manifold
whose points are these classes, and so it has such a structure itself.

## Main results

* `FurtherNotions.exists_homeomorph`: the classes form every such manifold.
* `FurtherNotions.exists_symplecticStructure`: they have a complex symplectic structure.
-/

open Filter Function Manifold Set Topology
open FarTopology.SkeinFloer hiding Coord
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions

open FurtherTheory.LagrangianFloer

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] [TopologicalSpace M']

/-- A holomorphic symplectic form pulled back along a homeomorphism. -/
theorem isHolomorphicSymplecticForm_pullback (e : M' ≃ₜ M)
    {σ : (x : M) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ} (hσ : IsHolomorphicSymplecticForm σ) :
    letI := e.chartedSpacePullback (H := E)
    haveI := e.isManifold_pullback 𝓘(ℂ, E) ω
    IsHolomorphicSymplecticForm (X := M') fun x => σ (e x) := by
  let _ := e.chartedSpacePullback (H := E)
  have _ := e.isManifold_pullback 𝓘(ℂ, E) ω
  have ht : ∀ x₀ x : M', tangentCoordChange 𝓘(ℂ, E) x₀ x x =
      tangentCoordChange 𝓘(ℂ, E) (e x₀) (e x) (e x) := fun x₀ x => by
    have h : extChartAt 𝓘(ℂ, E) x ∘ (extChartAt 𝓘(ℂ, E) x₀).symm =
        extChartAt 𝓘(ℂ, E) (e x) ∘ (extChartAt 𝓘(ℂ, E) (e x₀)).symm :=
      funext fun z => congrArg (chartAt E (e x)) (e.apply_symm_apply _)
    exact congrArg (fun f : E → E => fderivWithin ℂ f (range 𝓘(ℂ, E)) (chartAt E (e x₀) (e x))) h
  have h : ∀ x₀ : M', twoFormInChart x₀ (fun x => σ (e x)) = twoFormInChart (e x₀) σ := fun x₀ => by
    funext z
    have h1 : e ((extChartAt 𝓘(ℂ, E) x₀).symm z) = (extChartAt 𝓘(ℂ, E) (e x₀)).symm z :=
      e.apply_symm_apply _
    show (show E [⋀^Fin 2]→L[ℂ] ℂ from σ (e _)).compContinuousLinearMap
      (tangentCoordChange 𝓘(ℂ, E) x₀ _ _ : E →L[ℂ] E) = _
    rw [ht, h1]
    rfl
  refine ⟨⟨fun x₀ => ?_, fun x v hv => hσ.1.2 (e x) v hv⟩, fun x => ?_⟩
  · rw [h]
    refine (hσ.1.1 (e x₀)).mono fun z hz => ?_
    have hz' : z ∈ (chartAt E x₀).target := by simpa using hz
    replace hz' : z ∈ (e.toOpenPartialHomeomorph.trans (chartAt E (e x₀))).target := hz'
    simpa using hz'
  · rw [h]
    exact hσ.2 (e x)

end Pullback

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M]
  [IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M]
  {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ}

omit [IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M] in
/-- Representations with nearby matrices have nearby classes. -/
theorem eventually_classOf_mem {π : Type*} [Group π]
    {e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π} {c : TwistedRep e → M}
    (hc : IsTwistedCharacterVariety σ c) (ρ : TwistedRep e) {V : Set M} (hV : V ∈ 𝓝 (c ρ)) :
    ∀ᶠ z in 𝓝 ρ.matrices, ∀ ρ' : TwistedRep e, ρ'.matrices = z → c ρ' ∈ V := by
  classical
  obtain ⟨ψ, hψ, h0, hT, -, -, hloc⟩ := exists_slice ρ.matrices_mem
  let L : Coord (n * 3 + n * 3) ≃L[ℂ] Coord (n * 3) × Coord (n * 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  let r : Coord (n * 3 + n * 3) → TwistedRep e := fun u =>
    if h : ψ (L u) ∈ twistedRepresentations (n + 1) then
      (TwistedRep.exists_matrices_eq e h).choose else ρ
  have hr : ∀ u, ψ (L u) ∈ twistedRepresentations (n + 1) → (r u).matrices = ψ (L u) :=
    fun u h => by
      simp only [r, dif_pos h]
      exact (TwistedRep.exists_matrices_eq e h).choose_spec
  have hr0 : (r 0).matrices = ρ.matrices := by
    rw [hr 0 (by rw [map_zero]; exact hT.self_of_nhds), map_zero, h0]
  have hc0 : c (r 0) = c ρ := (hc.2.1 _ _).2 ⟨1, TwistedRep.conjugation_matrices_eq_iff.1
    (by rw [conjugation_one, hr0])⟩
  have hana : AnalyticAt ℂ (fun u => (r u).matrices) 0 := by
    refine AnalyticAt.congr (f := ψ ∘ L) (hψ.comp_of_eq (L.analyticAt 0) (map_zero L)) ?_
    filter_upwards [hL.eventually hT] with u hu using (hr u hu).symm
  have hcr : ContinuousAt (fun u => c (r u)) 0 := ((hc.2.2 _ r 0 hana.contDiffAt).1).continuousAt
  have hN : L '' ((fun u => c (r u)) ⁻¹' V ∩ {u | ψ (L u) ∈ twistedRepresentations (n + 1)}) ∈
      𝓝 (0 : Coord (n * 3) × Coord (n * 3)) := by
    rw [← map_zero L]
    exact L.toHomeomorph.isOpenMap.image_mem_nhds
      (inter_mem (hcr (show V ∈ 𝓝 (c (r 0)) by rwa [hc0])) (hL.eventually hT))
  filter_upwards [hloc _ hN] with z hz ρ' hρ'
  obtain ⟨A, _, ⟨u, ⟨hu, hu'⟩, rfl⟩, hA⟩ := hz (hρ' ▸ ρ'.matrices_mem)
  have h : c ρ' = c (r u) := (hc.2.1 _ _).2 ⟨A, TwistedRep.conjugation_matrices_eq_iff.1
    (by rw [hρ', hA, hr u hu'])⟩
  exact h ▸ hu

/-- Classes close to that of a representation are classes of representations with nearby
matrices. -/
theorem image_classOf_mem_nhds {π : Type*} [Group π]
    {e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π} {c : TwistedRep e → M}
    (hc : IsTwistedCharacterVariety σ c) (ρ : TwistedRep e) {W : Set (SurfaceTuple (n + 1))}
    (hW : W ∈ 𝓝 ρ.matrices) : c '' {ρ' | ρ'.matrices ∈ W} ∈ 𝓝 (c ρ) := by
  obtain ⟨ψ, hψ, h0, hψt, hψs⟩ := exists_symplecticFamily ρ.matrices_mem
  choose r hr using fun u => TwistedRep.exists_matrices_eq e (hψt u)
  have hrf : (fun u => (r u).matrices) = ψ := funext hr
  have hl := isLocalDiffeomorphAt_classes hc (r := r) (hrf ▸ hψ) (hrf ▸ hψs)
  have hc0 : c (r 0) = c ρ := (hc.2.1 _ _).2 ⟨1, TwistedRep.conjugation_matrices_eq_iff.1
    (by rw [conjugation_one, hr, h0])⟩
  have h1 : (fun u => c (r u)) '' (ψ ⁻¹' W) ∈ 𝓝 (c (r 0)) := by
    obtain ⟨Φ, h, hΦ⟩ := hl
    have h2 := Φ.toOpenPartialHomeomorph.map_nhds_eq h
    have h3 : Φ.toOpenPartialHomeomorph 0 = c (r 0) := (hΦ h).symm
    rw [← h3, ← h2]
    refine mem_of_superset (image_mem_map (inter_mem
      (hψ.continuousAt (by rwa [h0])) (Φ.open_source.mem_nhds h))) ?_
    rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
    exact ⟨u, hu, hΦ hu'⟩
  rw [← hc0]
  refine mem_of_superset h1 ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨r u, by rwa [mem_ofPred_eq, hr], rfl⟩

/-- The space of classes is homeomorphic to every manifold with these classes as its points. -/
theorem exists_homeomorph
    {c : TwistedRep (MulEquiv.refl (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))) → M}
    (hc : IsTwistedCharacterVariety σ c) :
    ∃ F : TwistedCharacterVariety (n + 1) ≃ₜ M, ∀ ρ, F (TwistedCharacterVariety.mk ρ) = c ρ := by
  let _ : TopologicalSpace (TwistedRep (MulEquiv.refl (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))))) :=
    .induced TwistedRep.matrices inferInstance
  let F : TwistedCharacterVariety (n + 1) → M := Quot.lift c fun ρ ρ' h => (hc.2.1 ρ ρ').2 h
  have hF : Bijective F := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨ρ⟩ ⟨ρ'⟩ h
      exact Quot.sound ((hc.2.1 ρ ρ').1 h)
    · obtain ⟨ρ, rfl⟩ := hc.1 x
      exact ⟨TwistedCharacterVariety.mk ρ, rfl⟩
  have hcont : Continuous F := by
    refine continuous_coinduced_dom.2 (continuous_iff_continuousAt.2 fun ρ V hV => ?_)
    rw [nhds_induced]
    exact ⟨_, eventually_classOf_mem hc ρ hV, fun ρ' h => h ρ' rfl⟩
  have hopen : IsOpenMap F := by
    refine IsOpenMap.of_nhds_le fun x V hV => ?_
    obtain ⟨ρ⟩ := x
    obtain ⟨O, hOV, hO, hρ⟩ := mem_nhds_iff.1 hV
    obtain ⟨W, hW, hWO⟩ := isOpen_induced_iff.1 (isOpen_coinduced.1 hO)
    refine mem_of_superset (image_classOf_mem_nhds hc ρ (hW.mem_nhds ?_)) ?_
    · exact (hWO.symm ▸ hρ : ρ ∈ TwistedRep.matrices ⁻¹' W)
    · rintro _ ⟨ρ', hρ', rfl⟩
      exact hOV (hWO ▸ hρ' : ρ' ∈ TwistedCharacterVariety.mk ⁻¹' O)
  exact ⟨(Equiv.ofBijective F hF).toHomeomorphOfContinuousOpen hcont hopen, fun _ => rfl⟩

/-- The twisted character variety is a Hausdorff space. -/
theorem t2Space_twistedCharacterVariety (n : ℕ) : T2Space (TwistedCharacterVariety (n + 1)) := by
  obtain ⟨M, _, _, _, _, σ, c, -, hc⟩ :=
    exists_isTwistedCharacterVariety (MulEquiv.refl (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))))
  exact (exists_homeomorph hc).choose.symm.t2Space

/-- **The twisted character variety is a complex symplectic manifold.** -/
theorem exists_symplecticStructure (n : ℕ) :
    ∃ (_ : ChartedSpace (Coord (n * 3) × Coord (n * 3)) (TwistedCharacterVariety (n + 1)))
      (_ : IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω (TwistedCharacterVariety (n + 1)))
      (σ : (x : TwistedCharacterVariety (n + 1)) →
        TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ),
      IsHolomorphicSymplecticForm σ ∧ IsTwistedCharacterVariety σ TwistedCharacterVariety.mk := by
  obtain ⟨M, _, _, _, _, σ, c, hσ, hc⟩ :=
    exists_isTwistedCharacterVariety (MulEquiv.refl (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))))
  obtain ⟨F, hF⟩ := exists_homeomorph hc
  let _ : ChartedSpace (Coord (n * 3) × Coord (n * 3)) (TwistedCharacterVariety (n + 1)) :=
    F.chartedSpacePullback
  have _ : IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω (TwistedCharacterVariety (n + 1)) :=
    F.isManifold_pullback _ _
  refine ⟨inferInstance, inferInstance, fun x => σ (F x), isHolomorphicSymplecticForm_pullback F hσ,
    Quot.mk_surjective, fun ρ ρ' => ?_, fun m ρ t hρ => ?_⟩
  · rw [← hc.2.1, ← hF, ← hF, F.injective.eq_iff]
  · have h := hc.2.2 m ρ t hρ
    have hFc : (fun t => c (ρ t)) = F ∘ (fun t => TwistedCharacterVariety.mk (ρ t)) :=
      funext fun t => (hF (ρ t)).symm
    rw [hFc] at h
    have h1 : ContMDiffAt 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω
        (fun t => TwistedCharacterVariety.mk (ρ t)) t :=
      ⟨(F.comp_continuousWithinAt_iff _ univ t).2 h.1.1, h.1.2⟩
    have h2 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := hasMFDerivWithinAt_univ.1 ((F.hasMFDerivWithinAt_pullback_iff
      𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, Coord m)).1 (hasMFDerivWithinAt_univ.2 h2))
    refine ⟨h1, fun v w => ?_⟩
    have h4 := h.2 v w
    rw [h3.mfderiv] at h4
    have key : ∀ p : M, c (ρ t) = p → ∀ a b : Coord (n * 3) × Coord (n * 3),
        σ p ![a, b] = σ (c (ρ t)) ![a, b] := by
      rintro _ rfl a b
      rfl
    exact (key _ (hF _).symm _ _).trans h4

end FurtherNotions

end
