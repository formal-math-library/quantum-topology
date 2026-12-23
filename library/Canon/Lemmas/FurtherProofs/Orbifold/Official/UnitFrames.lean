/-
Unit frames over the regular part of a bifold with a lift.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ParallelFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularPart

/-!
# Unit frames over the regular part

A lift of a bifold bundle gives unit frames of the bundle of quaternion algebras over the regular
part of the orbifold.  The values of cylinder functions are functions of the holonomies in these
frames.

## Main result

* `FurtherProofs.Orbifold.Official.exists_unitFrames`: the frames.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.Official

open BifoldPart RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] [T2Space M] {K U w : Set M}
  {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) (L : SpinLift P (U \ (K ∪ w)))

/-- **Unit frames over the regular part.**  Cylinder functions are functions of the holonomies in
these frames. -/
theorem exists_unitFrames :
    ∃ (κ : Type) (G : (quaternionBundle g ho hA hB).onRegular.UnitFrames κ),
      (∀ z, ((toRegular A).symm z : M) ∈ U \ w → ∃ k, z ∈ G.dom k) ∧
        ∀ (D : CylinderDatum A U w) {a}, 0 < D.l → (quaternionBundle g ho hA hB).IsConnection a →
          ∀ {y : InstantonKnot.Plane}, ‖y‖ < 1 → ∀ c : Fin D.l → ℝ → RegularPart (𝓡 3) (Bifold A),
            (∀ k t, ((toRegular A).symm (c k t) : M) = D.q k t y) →
              ∃ V m, G.IsHolonomy (fun z => a z.1) c {k | D.marked k = true} V m ∧
                D.value L (B + ofForm g hA P a) y =
                  D.h (fun k => if D.marked k = true then m k else 1,
                    fun k => FarTopology.Excision.ParallelFrame.conjTurn (m k)) := by
  have hO := disjoint_regularPart A
  obtain ⟨W, R, h, hform⟩ := exists_isBundleMap_toRegular g ho hA hB
  have hp := (isIsometry_toRegular (I := I) g ho hA).isPositive
  refine ⟨_, (InstantonKnot.Official.unitFrames (I := I) (spinLift hO L (marked_eq hO))
    (metric hO g) (isOriented_atlas hO ho) (fun p => p.convex_domain)
      (isConnection_oneForm hO hB)).comap (h.symm hp) rfl, fun z hz => ?_,
        fun D a hl ha y hy c hc => ?_⟩
  · obtain ⟨p, hp, x, hx, hpx⟩ := (spinLift hO L (marked_eq hO)).exists_piece ((toRegular A).symm z)
      ⟨hz.1, fun h => h.elim id fun h => hz.2 h⟩
    exact ⟨⟨p, hp⟩, x, hx, hpx⟩
  · obtain ⟨χ⟩ := nonempty_discBump D
    have hb := isOneForm_ofForm g ho hA hB ha.1
    have hb' := isOneForm_oneForm hO hb
    obtain ⟨V, m, h1, h2⟩ := InstantonKnot.Official.exists_value_eq_quaternionFunction (I := I)
      (metric hO g) (isOriented_atlas hO ho) (fun p => p.convex_domain) (isConnection_oneForm hO hB)
        (datum hO χ) (spinLift hO L (marked_eq hO)) hl
          ⟨InstantonKnot.Official.isSmooth_toForm _ _ _ _ hb', fun _ _ => FlatModel.spin_re _⟩ hy
    rw [InstantonKnot.Official.ofForm_toForm (I := I) (metric hO g) (isOriented_atlas hO ho)
      (fun p => p.convex_domain) (isConnection_oneForm hO hB) hb', ← oneForm_add,
      value_datum hO χ L ⟨_, (χ.loop ⟨0, hl⟩ 0 0).2⟩ (GaugeAnalysis.isConnection_add hB hb) hy.le] at h2
    have h3 := funext (hform _ hb)
    rw [toForm_ofForm g hA P ha.2] at h3
    rw [h3] at h1
    have h4 : c = fun k => toRegular A ∘ fun t => χ.loop k t y := by
      refine funext fun k => funext fun t => (toRegular A).symm_apply_eq.1 (Subtype.ext ?_)
      rw [hc, χ.coe_loop k t hy.le]
    subst h4
    have h5 : (fun x : regularPart A => formMap (R x) (W x).symm (a (x : M))) =
        fun x => formMap (R x) (W x).symm ((fun z : RegularPart (𝓡 3) (Bifold A) => a z.1)
          ((toRegular A).toOpenPartialHomeomorph x)) +
            (0 : regularPart A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) x :=
      funext fun x => (add_zero _).symm
    rw [h5] at h1
    have h6 := InstantonKnot.QuaternionBundle.UnitFrames.IsHolonomy.map
      (G := InstantonKnot.Official.unitFrames (I := I) (spinLift hO L (marked_eq hO)) (metric hO g)
        (isOriented_atlas hO ho) (fun p => p.convex_domain) (isConnection_oneForm hO hB))
      (A := fun z : RegularPart (𝓡 3) (Bifold A) => a z.1)
        (c := fun (k : Fin D.l) t => χ.loop k t y) (s := {k | D.marked k = true}) (V := V) (m := m)
          h hp rfl rfl
    exact ⟨_, m, h6 h1, h2⟩

end FurtherProofs.Orbifold.Official
