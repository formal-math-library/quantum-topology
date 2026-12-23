/-
Perturbed critical classes of the trivial bundle and the perturbed critical set of the empty link.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation
import Canon.Lemmas.FurtherTheory.EmptyLink.CriticalClasses
import Canon.Lemmas.InstantonFloer.PerturbationSeries

/-!
# Perturbed critical classes for the empty link

On a closed framed three-manifold let a holonomy perturbation of the trivial bundle and one of the
singular connections for the empty link have the same gradient at smooth connections.  Then the
gauge classes of the smooth critical points are the classes of the perturbed singular critical set
that contain a smooth connection.

* `FurtherTheory.EmptyLink.isPerturbedCriticalPoint_iff`: smooth critical points.
* `FurtherTheory.EmptyLink.exists_equiv_smooth_classes`: the bijection.
-/

open Set MeasureTheory Module Manifold InstantonFloer.Closed
open InstantonFloer (HolonomyPerturbationData IsPerturbedCriticalPoint IsSingularGaugeTransform
  perturbedCriticalSet)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {B₀ A : Form M} {k : ℕ}
  {P : PerturbationFamily e} {π : P.Element} {d : HolonomyPerturbationData e.isFrame B₀ k}
  {ρ : d.PerturbationSpace}

/-- A smooth connection at which the two perturbations have the same gradient is critical for the
one exactly when it is critical for the other. -/
theorem isPerturbedCriticalPoint_iff (hB₀ : IsConnection B₀) (hA : IsConnection A)
    (h : ∀ a, d.formalGradient ρ A a =ᵐ[frameVolume e.toFun] P.gradient π A a) :
    IsPerturbedCriticalPoint d ρ A ↔ A ∈ criticalSet P π := by
  have := isOpenPosMeasure_frameVolume e.isFrame
  have hd : ∀ a b, IsWeakFrameDeriv e.isFrame a (A b) (e.deriv a (A b)) := fun a b =>
    isWeakFrameDeriv_frameDeriv e.isFrame a ((hA b).1.of_le (by simp))
  constructor
  · rintro ⟨-, D, hD, hF⟩
    refine ⟨hA, funext fun i => ?_⟩
    have hc : Continuous (vectorField P π A i) := (continuous_starCurvature e hA i).add
      ((P.isGradient_gradient π hA).1 i).1.continuous
    refine (hc.ae_eq_iff_eq (frameVolume e.toFun) continuous_const).1 ?_
    filter_upwards [hF i, h i, (hD (i + 1) (i + 2)).ae_eq (hd (i + 1) (i + 2)),
      (hD (i + 2) (i + 1)).ae_eq (hd (i + 2) (i + 1))] with x hx h0 h1 h2
    rw [InstantonFloer.starCurvature, h1, h2, h0] at hx
    exact hx
  · rintro ⟨-, h0⟩
    refine ⟨⟨fun i => ae_of_all _ (hA i).2, (memCovariantL2Sobolev_iff (fun a => (hB₀ a).1) k).2
      fun J => memFrameL2Sobolev_of_contMDiff e.isFrame k ((hA _).1.sub (hB₀ _).1)⟩, _, hd,
      fun i => ?_⟩
    filter_upwards [h i] with x hx
    rw [hx]
    exact congrFun (congrFun h0 i) x

/-- **The perturbed critical classes of the trivial bundle** are those classes of the perturbed
critical set of the empty link which contain a smooth connection, the class of `A` being the one
that contains `A`. -/
theorem exists_equiv_smooth_classes (hB₀ : IsConnection B₀)
    (h : ∀ A : Form M, IsConnection A → ∀ a,
      d.formalGradient ρ A a =ᵐ[frameVolume e.toFun] P.gradient π A a) :
    ∃ φ : CriticalClass P π ≃ {c // c ∈ perturbedCriticalSet d ρ ∧ ∃ A ∈ c, IsConnection A},
      ∀ A : {A : Form M // A ∈ criticalSet P π}, A.1 ∈ (φ (.mk A)).1 := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B₀ a) := fun a => (hB₀ a).1
  have hcrit : ∀ A : {A : Form M // A ∈ criticalSet P π}, IsPerturbedCriticalPoint d ρ A.1 :=
    fun A => (isPerturbedCriticalPoint_iff hB₀ A.2.1 (h _ A.2.1)).2 A.2
  set cls : Form M → Set (Form M) := fun B =>
    {B' | IsPerturbedCriticalPoint d ρ B' ∧ IsSingularGaugeTransform e.isFrame B₀ k B B'}
  have hcls : ∀ {B B' : Form M}, IsSingularGaugeTransform e.isFrame B₀ k B B' → cls B = cls B' :=
    fun h => ext fun C => and_congr_right fun _ =>
      ⟨isSingularGaugeTransform_trans hE hs (isSingularGaugeTransform_symm hs h),
        isSingularGaugeTransform_trans hE hs h⟩
  have hmem : ∀ A : {A : Form M // A ∈ criticalSet P π}, A.1 ∈ cls A.1 := fun A =>
    ⟨hcrit A, (isSingularGaugeTransform_iff_exists_gaugeGroup hB₀ A.2.1 A.2.1).2
      ⟨_, one_mem_gaugeGroup, funext fun a => funext fun x => by
        simp [gaugeTransform, OrientedFrame.deriv, frameDeriv_fun_const]⟩⟩
  set F : CriticalClass P π → {c // c ∈ perturbedCriticalSet d ρ ∧ ∃ A ∈ c, IsConnection A} :=
    Quot.lift (fun A => ⟨cls A.1, ⟨A.1, hcrit A, rfl⟩, A.1, hmem A, A.2.1⟩) fun A A' h =>
      Subtype.ext (hcls ((isSingularGaugeTransform_iff_exists_gaugeGroup hB₀ A.2.1 A'.2.1).2 h))
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, hmem⟩
  · rintro ⟨A⟩ ⟨A'⟩ h
    have h' : cls A.1 = cls A'.1 := congrArg Subtype.val h
    exact Quot.sound ((isSingularGaugeTransform_iff_exists_gaugeGroup hB₀ A.2.1 A'.2.1).1
      (h' ▸ hmem A' : A'.1 ∈ cls A.1).2)
  · rintro ⟨_, ⟨B, hB, rfl⟩, A, ⟨hA, hBA⟩, hAs⟩
    exact ⟨.mk ⟨A, (isPerturbedCriticalPoint_iff hB₀ hAs (h _ hAs)).1 hA⟩,
      Subtype.ext (hcls hBA).symm⟩

end FurtherTheory.EmptyLink
