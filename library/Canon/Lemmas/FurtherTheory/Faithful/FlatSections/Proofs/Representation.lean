/-
The quantum representations of the mapping classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Action
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Exists
import Canon.Lemmas.QuantisationTheory.ClosedSurfaceKernel

/-!
# The quantum representations

Where the mapping classes carry flat sections of the projectivised Verlinde bundle to flat sections,
their action on these is a projective representation: at every point of Teichmüller space parallel
transport makes it linear up to scalars.

## Main results

* `FurtherTheory.Faithful.exists_isQuantumRepresentation`
-/

open FurtherTheory.Faithful.Marking FlatConnection QuantumRep.SUn Set
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

section Linear

variable (hu : Q.IsConnectionForm k u)
  (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
    DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
  (hCJ : ∀ h h', ∀ e : SameMarkedStructure h h', ∀ m,
    Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
  (hfr : HasSmoothFrames Q k) (C : TeichmullerCoordinates g N)

include hu hJ hCJ hfr C

/-- A translation of flat sections is linear up to scalars on their values at a point. -/
theorem exists_linearEquiv_translate {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint (h.comp α.1.toMonoidHom))
    (hmem : ∀ s ∈ Q.verlindeFibre k _ hh', s ∘ Ψ.restrict.symm ∈ Q.verlindeFibre k h hh) :
    ∃ L : Q.verlindeFibre k h hh ≃ₗ[ℂ] Q.verlindeFibre k h hh,
      ∀ T, ∀ hT : Q.IsFlatSection k u T,
        ∃ a : ℂ, Q.translate α Ψ T h = a • (L ⟨T h, (hT.1 h hh).1⟩ : IrrTotal Q → ℂ) := by
  set y₀ := C.coord h
  set y₁ := C.coord (h.comp α.1.toMonoidHom)
  set c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ) := fun r => C.lift (y₀ + r • (y₁ - y₀))
  have hc : IsSmoothMarkingCurve c := C.isSmoothMarkingCurve_line y₀ (y₁ - y₀)
  have e₀ : SameMarkedStructure (c 0) h := by
    rw [show c 0 = C.lift y₀ by simp [c]]
    exact C.same_lift_coord h hh
  have e₁ : SameMarkedStructure (c 1) (h.comp α.1.toMonoidHom) := by
    rw [show c 1 = C.lift y₁ by simp [c]]
    exact C.same_lift_coord _ hh'
  have hV₀ := verlindeFibre_congr (k := k) hh (hc.1 0) fun m => (hCJ _ _ e₀ m).symm
  have hV₁ := verlindeFibre_congr (k := k) (hc.1 1) hh' (hCJ _ _ e₁)
  have := finiteDimensional_verlindeFibre_of_frames hfr h hh
  obtain ⟨P, hP⟩ := exists_parallelTransport hu hJ hfr hc
  let L₀ : Q.verlindeFibre k h hh →ₗ[ℂ] Q.verlindeFibre k h hh := LinearMap.codRestrict _
    ((LinearMap.funLeft ℂ ℂ Ψ.restrict.symm).comp ((Submodule.subtype _).comp
      (P.toLinearMap.comp (LinearEquiv.ofEq _ _ hV₀).toLinearMap)))
    fun s => hmem _ (hV₁ ▸ (P (LinearEquiv.ofEq _ _ hV₀ s)).2)
  have hL₀ : Function.Injective L₀ := (LinearMap.injective_codRestrict_iff _).2 <|
    (LinearMap.funLeft_injective_of_surjective ℂ ℂ _ Ψ.restrict.symm.surjective).comp
      (Subtype.val_injective.comp (P.injective.comp (LinearEquiv.injective _)))
  refine ⟨LinearEquiv.ofInjectiveEndo L₀ hL₀, fun T hT => ?_⟩
  obtain ⟨R, hR0, hR⟩ := exists_isParallelAlong hu hJ hfr hc (hT.1 _ (hc.1 0)).1
  obtain ⟨b, hb⟩ := exists_eq_smul_of_isFlatSection hu hJ hfr hc hT hR hR0
  obtain ⟨a₀, ha₀⟩ := hT.2.1 _ _ e₀.1 hh e₀
  obtain ⟨a₁, ha₁⟩ := hT.2.1 _ _ e₁.1 hh' e₁
  have hne : a₀ ≠ 0 := fun h0 => (hT.1 h hh).2 (by rw [ha₀, h0, zero_smul])
  have hL : (L₀ ⟨T h, (hT.1 h hh).1⟩ : IrrTotal Q → ℂ) = a₀ • (R 1 ∘ Ψ.restrict.symm) := by
    have e : LinearEquiv.ofEq _ _ hV₀ ⟨T h, (hT.1 h hh).1⟩ =
        a₀ • (⟨T (c 0), (hT.1 _ (hc.1 0)).1⟩ : Q.verlindeFibre k (c 0) (hc.1 0)) :=
      Subtype.ext ha₀
    change (P (LinearEquiv.ofEq _ _ hV₀ ⟨T h, (hT.1 h hh).1⟩) : IrrTotal Q → ℂ) ∘
      Ψ.restrict.symm = _
    rw [e, map_smul, Submodule.coe_smul, hP _ R hR hR0]
    rfl
  refine ⟨a₁ * b * a₀⁻¹, ?_⟩
  rw [LinearEquiv.coe_ofInjectiveEndo, hL, smul_smul, inv_mul_cancel_right₀ hne]
  show T (h.comp α.1.toMonoidHom) ∘ Ψ.restrict.symm = _
  rw [ha₁, hb, smul_smul]
  rfl

end Linear

/-- A value at a point of a section of the projectivised bundle is one of a representative. -/
theorem exists_of_isValueAt {hu : Q.IsProjectiveHitchinConnection k u}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {x : Q.FlatProjectiveSection k u hu}
    {v : IrrTotal Q → ℂ} (hv : Q.IsValueAt k u hu h x v) :
    ∃ T, (Quotient.mk _ T : Q.FlatProjectiveSection k u hu) = x ∧ T.1 h = v := by
  unfold QuantumModuli.IsValueAt at hv
  grind

/-- **The quantum representation exists**, where flat sections pass through every vector and the
mapping classes carry flat sections to flat sections. -/
theorem exists_isQuantumRepresentation [PreconnectedSpace (IrrTotal Q)]
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} (hg : 2 ≤ g) (hn : 1 ≤ n)
    (hμ : MarkingPreservesOrientation Sg.orientation μ)
    (hlift : ∀ α : SurfaceGroupExtension.centreAut g,
      Nonempty (Q.BundleLift fun m m' => m' = α • m))
    (hind : ∀ φ : Surface.Mod Sg.orientation ({p} : Set S),
      ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α)
    (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
      DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
    (hCJ : ∀ h h', ∀ e : SameMarkedStructure h h', ∀ m,
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
    (hfr : HasSmoothFrames Q k) (C : TeichmullerCoordinates g N)
    (hu : Q.IsProjectiveHitchinConnection k u)
    (hflat : Q.HasFlatSections k u hu.toIsHitchinOperator)
    (htr : ∀ α (Ψ : Q.BundleLift fun m m' => m' = α • m) T,
      Q.IsCovariantConstant k u hu.toIsHitchinOperator T →
        Q.IsCovariantConstant k u hu.toIsHitchinOperator (Q.translate α Ψ T)) :
    ∃ ρ, Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ := by
  obtain ⟨ρ, hρ⟩ := exists_action (Sg := Sg) (μ := μ) hu htr hlift hind
  have hdesc : ∀ φ α, Surface.Mod.InducesExtensionAut Sg μ φ α →
      ∀ Ψ : Q.BundleLift fun m m' => m' = α • m,
        Descends (Q.proportional k u hu.toIsHitchinOperator) (Q.translate α Ψ) (ρ φ) :=
    fun φ α hα Ψ T => ⟨htr α Ψ T.1 T.2, hρ φ α hα Ψ _⟩
  refine ⟨ρ, FurtherNotions.ClosedSurface.isQuantumRepresentation_singleton_iff.2
    ⟨hflat, fun φ => (hind φ).imp fun α hα => ⟨hα, hlift α⟩, hdesc, fun φ h hh => ?_⟩⟩
  obtain ⟨α, hα⟩ := hind φ
  obtain ⟨Ψ⟩ := hlift α
  have hh' := isTeichmullerPoint_comp hh α
  obtain ⟨L, hL⟩ := exists_linearEquiv_translate hu.toIsConnectionForm hJ hCJ hfr C Ψ hh
    hh' fun s hs => by
      rcases eq_or_ne s 0 with rfl | h0
      · exact zero_mem _
      · obtain ⟨T, hT, rfl⟩ := hflat _ hh' s hs h0
        exact ((htr α Ψ T hT).1 h hh).1
  refine ⟨L, fun x v w hv hw => ?_⟩
  obtain ⟨T, rfl, hTv⟩ := exists_of_isValueAt hv
  obtain ⟨T', hT', rfl⟩ := exists_of_isValueAt hw
  obtain ⟨hT₁, e⟩ := hdesc φ α hα Ψ T
  obtain ⟨a, ha⟩ := Quotient.exact ((hT'.trans e).symm) h hh
  obtain ⟨b, hb⟩ := hL T.1 T.2
  refine ⟨a * b, ha.trans ?_⟩
  change a • Q.translate α Ψ T.1 h = _
  rw [hb, smul_smul, show (⟨T.1 h, (T.2.1 h hh).1⟩ : Q.verlindeFibre k h hh) = v from
    Subtype.ext hTv]

end FurtherTheory.Faithful

end
