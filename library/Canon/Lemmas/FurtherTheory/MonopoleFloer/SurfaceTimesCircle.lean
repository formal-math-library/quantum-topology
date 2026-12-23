/-
Monopole Floer groups with one critical class: the product of a surface and the circle in the top
degree.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FloerData
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ProductDatum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Homology
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Parity

/-!
# The product of a surface and the circle in the top degree

The dimension of a moduli space of trajectories from a critical class to itself is the value of the
first Chern class on a surface, which is even.  So there is no rigid trajectory of this kind.  On
the product of a closed surface of genus `g ≥ 2` and the circle one metric and one perturbation have
a single critical class in the spin-c structures with value `2g - 2` on the surface, so the
monopole Floer groups have rank one.

## Main results

* `FurtherTheory.even_flow_gaugeField`: the flow to a gauge transform is even.
* `FurtherTheory.rigidTrajectories_self`: no rigid trajectory from a class to itself.
* `FurtherTheory.groups_of_rigidTrajectories_eq_empty`: groups without rigid trajectories.
* `FurtherTheory.exists_isFloerDatum_product`: the datum on the product with one critical class.
* `FurtherTheory.exists_isCheckHomology_product`: the groups of the product in the top degree.
-/

open scoped Manifold ContDiff Polynomial Matrix
open MonopoleFloer Set Manifold MeasureTheory SeibergWitten SeibergWitten.Cylinder
open FurtherProofs.MonopoleKnot

noncomputable section

namespace FurtherTheory

section Degree

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {θ : Y → ℂ}
include hu hu0

/-- The degree of a map to the product of the circle and the sphere is an integer. -/
theorem exists_int_degree_eq {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1) :
    ∃ m : ℤ, IsTuraevClass.degree o he θ u = m := by
  borelize Y
  have h0 {x : Y} {p : Prop} (hx : x ∉ univ) : p := (hx trivial).elim
  -- a constant map to the sphere has the degree zero
  obtain ⟨m, hm⟩ := exists_int_integral_pairing_sub_of_isOpen he hθ h1
    (contMDiff_direction he u hu hu0) (contMDiff_const (c := ![1, 0, 0]))
    (fun x => dotProduct_direction_self he u (hu0 x)) (fun x => by simp) isCompact_univ
    (fun x hx => h0 hx) (fun x hx => h0 hx) (by simp)
  have h2 (i j : Fin 3) (x : Y) : areaComponent e (fun _ => ![1, 0, 0]) i j x = 0 :=
    areaComponent_eq_zero_of_horizontal mdifferentiableAt_const (.of_forall fun _ => rfl) i j
  simp only [h2, mul_zero, Finset.sum_const_zero, integral_zero, sub_zero] at hm
  refine ⟨m, ?_⟩
  rw [degree_eq_integral_of_horizontal o he ho he hθ hu hu0 isCompact_univ fun x hx => h0 hx, hm]
  field_simp

/-- The unit quaternions of a gauge transformation have minus twice the degree of the map to the
product of the circle and the sphere. -/
theorem gaugeDegree_gaugeQuaternion_eq [MeasurableSpace Y] [BorelSpace Y]
    (e : InstantonFloer.Closed.OrientedFrame o) (hθ : θ ∈ gaugeGroup Y) :
    InstantonFloer.Closed.gaugeDegree e (gaugeQuaternion e.isFrame u θ) =
      -2 * IsTuraevClass.degree o e.isFrame θ u := by
  rw [gaugeDegree_gaugeQuaternion e hu0 (contMDiff_direction e.isFrame u hu hu0) hθ,
    IsTuraevClass.degree, integral_wedgeOne_angularForm_halfChernForm o e.isFrame e.positive hθ.1
      e.isFrame u hu hu0, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 (k : Fin 3) : curvature e.isFrame u y 0 0 (k + 1) (k + 2) =
      -areaComponent e.toFun (direction e.isFrame u) (k + 1) (k + 2) y := by
    have h0 : (fun i j : Fin 3 => frameDeriv e.toFun i (fun z : Y => (0 : Y → Fin 3 → ℝ) z j) y) =
        0 := funext fun i => funext fun j => frameDeriv_fun_const e.toFun i (0 : ℝ) y
    have h := starCurvature_eq_frameCurl_sub e.isFrame u 0 y k
    rw [starCurvature, h0] at h
    refine h.trans ?_
    simp [frameCurl, frameDeriv_fun_const]
  have h2 (k : Fin 3) : angularForm (𝓡 3) θ y (fun _ => e.toFun k y) =
      (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ y) * frameDeriv e.toFun k θ y).im := rfl
  simp only [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

end Degree

/-- **The flow to a gauge transform is even.** -/
theorem even_flow_gaugeField {D : SliceDatum} {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
    Even (D.flow x (gaugeField D.isLocalFrameOn D.field g x)) := by
  let o : Manifold.Orientation (𝓡 3) D.Slice :=
    { toFun := fun y => ((D.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation
      locally_const := Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
        (fun y => D.isLocalFrameOn.toBasisAt (mem_univ y)) fun i => by
          simp only [IsLocalFrameOn.toBasisAt_coe]
          exact (contMDiffOn_univ.1 (D.isLocalFrameOn.contMDiffOn i)).continuous }
  let e : InstantonFloer.Closed.OrientedFrame o := ⟨D.frame, D.isLocalFrameOn, fun _ => rfl⟩
  obtain ⟨m, hm⟩ := exists_int_degree_eq (o := o) D.contMDiff_field D.field_ne_zero
    D.isLocalFrameOn (fun _ => rfl) hg.1 hg.2
  have h1 := chernSimonsDirac_gaugeField_sub e D.contMDiff_field D.field_ne_zero hg hx
  rw [gaugeDegree_gaugeQuaternion_eq D.contMDiff_field D.field_ne_zero e hg] at h1
  have h2 := D.flow_gaugeField hg hx
  rw [SliceDatum.functional, SliceDatum.functional,
    D.isTame.exists_gradient.choose_spec.1 g hg x hx, add_sub_add_right_eq_sub] at h2
  refine ⟨m, ?_⟩
  have h3 : (D.flow x (gaugeField D.isLocalFrameOn D.field g x) : ℝ) = m + m := by
    refine mul_left_cancel₀ (a := 2 * Real.pi ^ 2) (by positivity) (h2.trans (h1.trans ?_))
    rw [show IsTuraevClass.degree o e.isFrame g D.field = m from hm]
    ring
  exact_mod_cast h3

/-- **There is no rigid trajectory from a class to itself** for regular data. -/
theorem rigidTrajectories_self {D : SliceDatum} (hD : D.IsRegular) (a : D.CriticalClass) :
    rigidTrajectories D.isLocalFrameOn D.field D.perturbation a a = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨γ, hγ, -, h1, -⟩
  obtain ⟨x, y, z, ha, hb, hz, rfl⟩ := SliceDatum.isTrajectory_iff.1 hγ
  obtain ⟨g, hg, rfl⟩ := ha.iff.1 hb
  have h2 := (hD.hasDimension_iff ha.isGenerator hb.isGenerator hz).1 h1
  have h3 := even_flow_gaugeField hg ha.isMonopole.smooth
  rw [← h2] at h3
  exact absurd h3 (by decide)

/-- The endomorphism of the matrix zero is zero. -/
theorem matrixEndomorphism_zero {R G : Type*} [CommRing R] :
    matrixEndomorphism (0 : G → G → R) = 0 :=
  Finsupp.lhom_ext fun x r => by simp [matrixEndomorphism]

/-- The homology of a vanishing matrix is free on the generators. -/
theorem nonempty_matrixHomology_equiv_of_eq_zero {R G : Type*} [CommRing R] {k : G → G → R}
    (hk : k = 0) : Nonempty (matrixHomology k ≃ₗ[R] (G →₀ R)) := by
  have h0 : matrixEndomorphism k = 0 := by rw [hk, matrixEndomorphism_zero]
  have h1 : (LinearMap.range (matrixEndomorphism k)).submoduleOf
      (LinearMap.ker (matrixEndomorphism k)) = ⊥ := by
    rw [h0, LinearMap.range_zero, Submodule.submoduleOf, Submodule.comap_bot,
      Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ h1).trans (LinearEquiv.ofTop _ (by
    rw [h0, LinearMap.ker_zero]))⟩

/-- The same homology with the action of a matrix is free as a group. -/
theorem nonempty_matrixModuleHomology_addEquiv_of_eq_zero {R G : Type*} [CommRing R]
    {k v : G → G → R} (hk : k = 0) : Nonempty (matrixModuleHomology k v ≃+ (G →₀ R)) := by
  have h0 : matrixEndomorphism k = 0 := by rw [hk, matrixEndomorphism_zero]
  obtain ⟨φ⟩ := nonempty_matrixHomology_equiv_of_eq_zero hk
  obtain ⟨ψ⟩ := nonempty_matrixModuleHomology_addEquiv (k := k) (v := v)
    (fun x _ => by rw [h0]; rfl) fun x => ⟨0, by rw [h0]; simp⟩
  exact ⟨ψ.trans φ.toAddEquiv⟩

/-- **The groups of data without reducible critical points and rigid trajectories** are free on the
critical classes. -/
theorem groups_of_rigidTrajectories_eq_empty {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [m : MeasurableSpace Y] [hm : BorelSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsFloerDatum o s he u q) (d : OrientationData he u q) {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsGenericSection he u q p σ) (hi : IsIrreducible he u q)
    (h0 : ∀ a b : CriticalClass he u q, rigidTrajectories he u q a b = ∅) (R : Type) [CommRing R] :
    (∀ V : ModuleCat.{0} R, Nonempty ((CriticalClass he u q →₀ R) ≃ₗ[R] V) →
        IsHatCohomology o s V) ∧
      ∃ V : ModuleCat.{0} R[X], IsCheckHomology o s V ∧
        Nonempty (V ≃+ (CriticalClass he u q →₀ R)) := by
  have hO (b : CriticalClass he u q) : b ∈ irreducibleClasses he u q := by
    rw [irreducibleClasses_eq_univ hi]
    trivial
  have hn (b c : CriticalClass he u q) : integralRigid d b c = 0 := by
    rw [integralRigid, stableClasses_eq_empty hi, unstableClasses_eq_empty hi, h0, signedCount]
    simp
  obtain ⟨φ⟩ := nonempty_matrixHomology_equiv_of_eq_zero (R := R)
    (k := fun x y => hatMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (fun a b => (integralRigid d a b : R))
      (fun a b => (integralRigidReducible d a b : R)) y x)
    (funext fun x => funext fun y => by
      rw [hatMatrix, if_pos (hO _), hn]
      simp)
  obtain ⟨ψ⟩ := nonempty_matrixModuleHomology_addEquiv_of_eq_zero (R := R)
    (k := checkMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
      (fun a b => (integralRigid d a b : R)) fun a b => (integralRigidReducible d a b : R))
    (v := checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (fun a b => (integralRigid d a b : R))
      (fun a b => (integralRigidReducible d a b : R))
      (fun a b => (integralCut d ⟨σ, hσ⟩ a b : R))
      fun a b => (integralCutReducible d ⟨σ, hσ⟩ a b : R))
    (funext fun x => funext fun y => by
      rw [checkMatrix, if_pos (hO _), hn]
      simp)
  obtain rfl : m = borel Y := hm.measurable_eq
  exact ⟨fun V ⟨χ⟩ => ⟨inferInstance, e, he, u, q, hq, d, ⟨φ.trans ((Finsupp.domLCongr
    (Equiv.subtypeUnivEquiv fun b => Or.inl (hO b))).trans χ)⟩⟩, _, ⟨inferInstance, e, he, u, q, hq,
      d, _, ⟨σ, hσ⟩, ⟨LinearEquiv.refl _ _⟩⟩, ⟨ψ.trans (Finsupp.domLCongr (R := R)
        (Equiv.subtypeUnivEquiv fun b => Or.inl (hO b))).toAddEquiv⟩⟩

section Product

open FurtherProofs.PropertyP (IsCircleMap)

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (o : Manifold.Orientation (𝓡 3) Y) {g : ℕ} (hS : Surface.IsOfType S g 0 0) {η : Y → ℂ}
  {f : S × ℝ → Y} (hη : IsCircleMap η) (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
  (hper : ∀ p t, f (p, t + 1) = f (p, t)) (hbij : BijOn f (univ ×ˢ Ico 0 1) univ)
  (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I))
include hS hη hf hper hbij hηf

/-- **The product of a closed surface and the circle has one critical class in the top degree**, it
is irreducible, has an orientation and no rigid trajectories. -/
theorem exists_isFloerDatum_product (hg : 2 ≤ g) :
    ∃ (s : Manifold.VectorFieldClass (𝓡 3) Y) (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y),
      HasChernValue o s η (2 * g - 2) ∧ IsFloerDatum o s he u q ∧
      Nonempty (OrientationData he u q) ∧ (∀ p, ∃ σ, IsGenericSection he u q p σ) ∧
      IsIrreducible he u q ∧ ∃ a : CriticalClass he u q, (∀ b, b = a) ∧
        rigidTrajectories he u q a a = ∅ := by
  borelize Y
  have := hS.connectedSpace
  have : ConnectedSpace Y := Function.Surjective.connectedSpace
    (fun y => (hbij.surjOn (mem_univ y)).imp fun _ h => h.2) hf.contMDiff.continuous
  obtain ⟨e, he, ξ, v, hv, ho, hξ, hvs, hvη, -, ⟨a⟩, hall⟩ :=
    exists_exactPerturbation_of_product hS (o := o) hη hf hper hbij hηf hg
  let K : FramedSlice := ⟨Y, e, he⟩
  have hdeg : IsTuraevClass.degree o he η v ≠ 0 := fun h0 => by
    have h1 := hasChernValue_eq_degree hvη he ho hv rfl hvs
    rw [h0, mul_zero] at h1
    have h2 : (2 * g - 2 : ℤ) = 0 := by exact_mod_cast h1
    omega
  obtain ⟨N, rfl, ⟨ψ⟩⟩ := exists_floerData_of_exact (K := K) ho hvs hv.2.1 hη.contMDiff
    hη.norm_eq_one hdeg hξ fun p hp =>
      ⟨((hall v hv hvs hvη).2 p hp).1, ((hall v hv hvs hvη).2 p hp).2.1⟩
  have := (hall N.field hv hvs hvη).1
  exact ⟨_, e, he, N.field, N.perturbation, hvη, ⟨ho, ⟨hv, rfl⟩, hvs, N.isTame,
    N.isAdmissiblePerturbation⟩, ⟨N.orientation⟩,
    N.isRegular.exists_isGenericSection rfl N.isIrreducible, N.isIrreducible,
    N.classEquiv (ψ.symm a), fun b => (N.classEquiv.symm.trans ψ).injective (Subsingleton.elim _ _),
    rigidTrajectories_self N.isRegular _⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **The monopole Floer groups of the product in the top degree have rank one**, over every
ring. -/
theorem exists_isCheckHomology_product (hg : 2 ≤ g) :
    ∃ s : Manifold.VectorFieldClass (𝓡 3) Y, HasChernValue o s η (2 * g - 2) ∧
      ∀ (R : Type) [CommRing R], IsHatCohomology o s (ModuleCat.of R R) ∧
        ∃ V : ModuleCat.{0} R[X], IsCheckHomology o s V ∧ Nonempty (V ≃+ R) := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have := hS.connectedSpace
  have : ConnectedSpace Y := Function.Surjective.connectedSpace
    (fun y => (hbij.surjOn (mem_univ y)).imp fun _ h => h.2) hf.contMDiff.continuous
  obtain ⟨s, e, he, u, q, hs, hq, ⟨d⟩, hσ, hi, a, ha, h0⟩ :=
    exists_isFloerDatum_product o hS hη hf hper hbij hηf hg
  obtain ⟨σ, hσ⟩ := hσ (Classical.arbitrary Y)
  let _ : Unique (CriticalClass he u q) := ⟨⟨a⟩, ha⟩
  refine ⟨s, hs, fun R _ => ?_⟩
  obtain ⟨h1, V, hV, ⟨φ⟩⟩ := groups_of_rigidTrajectories_eq_empty hq d hσ hi
    (fun b c => by rw [ha b, ha c, h0]) R
  exact ⟨h1 _ ⟨Finsupp.uniqueLinearEquiv R R default⟩, V, hV,
    ⟨φ.trans (Finsupp.uniqueLinearEquiv R R default).toAddEquiv⟩⟩

end Product

end FurtherTheory
