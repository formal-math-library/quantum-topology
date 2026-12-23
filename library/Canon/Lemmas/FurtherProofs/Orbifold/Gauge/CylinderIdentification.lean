/-
Identifications of cylinders over orbifolds, and identifications near every point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification

/-!
# Identifications of cylinders over orbifolds

An identification of two Riemannian orbifolds, with bundles over them, gives one of the cylinders.
A partial homeomorphism is an identification if it is one near every point.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.cylinder`: products with the line.
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.of_forall_exists`: identifications near
  every point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

/-- The product of the line with a lift. -/
theorem OrbifoldSpace.IsLift.cylinder (h : OrbifoldSpace.IsLift j x e) (t : ℝ) :
    OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ).prod I')
      ((OpenPartialHomeomorph.refl ℝ).prod j) (t, x) ((OpenPartialHomeomorph.refl ℝ).prod e) where
  contMDiffOn := contMDiffOn_id.prodMap h.contMDiffOn
  contMDiffOn_symm := contMDiffOn_id.prodMap h.contMDiffOn_symm
  lift_mem_source := ⟨mem_univ t, h.lift_mem_source⟩
  apply_lift := Prod.ext rfl h.apply_lift
  proj_mem_source hy := ⟨mem_univ _, h.proj_mem_source hy.2⟩
  proj_apply hy := Prod.ext rfl (h.proj_apply hy.2)
  mem_regular_iff hy := and_congr Iff.rfl (h.mem_regular_iff hy.2)

/-- The product of the line with a lift which carries frames to frames. -/
theorem MetricFrame.IsLift.cylinder (h : T'.IsLift T j x e) (t : ℝ) :
    T'.cylinder.IsLift T.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) (t, x)
      ((OpenPartialHomeomorph.refl ℝ).prod e) where
  toIsLift := h.toIsLift.cylinder t
  mfderiv_frame i p hp hp' := by
    have hp2 : p.2 ∈ insert (lift x) regular := hp'.imp (congrArg Prod.snd) And.right
    have h1 := (h.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp.2)).mdifferentiableAt (by simp)
    have h2 := ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.1).prodMap h1.hasMFDerivAt).mfderiv
    rw [mfderiv_id] at h2
    refine (congrArg (fun L : ℝ × E' →L[ℝ] ℝ × E => L (T'.cover.cylinder.frame i p)) h2).trans ?_
    refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl ?_) i
    · exact map_zero (mfderiv I' I e p.2)
    · exact h.mfderiv_frame i hp.2 hp2

/-- The product of the line with an identification. -/
theorem MetricFrame.IsIdentification.cylinder (h : T'.IsIdentification T j) :
    T'.cylinder.IsIdentification T.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) :=
  fun p hp => (h p.2 hp.2).imp' _ fun _ he => he.cylinder p.1

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V}

/-- The product of the line with a lift which carries bundles to bundles. -/
theorem IsLift.cylinder (h : F'.IsLift F j x e) (t : ℝ) :
    F'.cylinder.IsLift F.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) (t, x)
      ((OpenPartialHomeomorph.refl ℝ).prod e) where
  toFrameLift := h.toFrameLift.cylinder t
  isIdentification := h.isIdentification.cylinder.of_eqOnSource
    ⟨by ext; simp [OrbifoldSpace.regular], fun _ _ => rfl⟩
  exists_transition_index := by
    obtain ⟨A, hA, h1⟩ := h.exists_transition_index
    have h2 : Tendsto Prod.snd (𝓝[insert (t, lift x) (univ ×ˢ regular)] (t, (lift x : Cover I' X')))
        (𝓝[insert (lift x) regular] lift x) :=
      continuousWithinAt_snd.tendsto_nhdsWithin fun _ hp => hp.imp (congrArg Prod.snd) And.right
    exact ⟨fun p => A p.2, (continuousAt_snd.eventually hA).mono fun p hp =>
      hp.comp p contMDiffAt_snd, h2.eventually h1⟩

/-- **The product of the line with an identification of bundles.** -/
theorem IsIdentification.cylinder (h : F'.IsIdentification F j) :
    F'.cylinder.IsIdentification F.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) :=
  fun p hp => (h p.2 hp.2).imp' _ fun _ he => he.cylinder p.1

/-- A partial homeomorphism which is an identification near every point is one. -/
theorem IsIdentification.of_forall_exists {g : OpenPartialHomeomorph X' X} (h : ∀ x ∈ g.source,
    ∃ j : OpenPartialHomeomorph X' X, F'.IsIdentification F j ∧ x ∈ j.source ∧ g =ᶠ[𝓝 x] j) :
    F'.IsIdentification F g := fun x hx => by
  obtain ⟨j, hj, hxj, hg⟩ := h x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 ((g.open_source.eventually_mem hx).and hg)
  obtain ⟨e, he⟩ := hj.restrOpen hUo x ⟨hxj, hxU⟩
  refine ⟨e, ⟨he.toIsLift.congr fun y hy => ?_, he.mfderiv_frame⟩, he.isIdentification, ?_⟩
  · exact hU _ (he.proj_mem_source hy).2
  · rw [(hU x hxU).2]
    exact he.exists_transition_index

end MetricBundle

end FurtherProofs.Orbifold
