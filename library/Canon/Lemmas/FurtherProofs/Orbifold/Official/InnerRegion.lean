/-
Irreducibility of flat connections on a bifold over a region, and of critical ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BundleIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.InnerRegion

/-!
# Flat connections over a region of a bifold

Let the flat connections on all marked bundles over a closed bifold be irreducible over an open
region.  Then they are irreducible over a smaller region whose closure lies in the first one, and
the critical connections of small perturbations are irreducible over the region, too.

## Main results

* `FurtherProofs.Orbifold.Official.exists_inner_region`
* `FurtherProofs.Orbifold.Official.exists_forall_isIrreducibleOver`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {K U w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {Ω : Set M}

/-- The critical points of the term zero are the flat connections. -/
private theorem isCritical_zero_iff {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
    [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : (0 : SliceTerm F).IsCritical a ↔
      F.IsConnection a ∧ ∀ i x, F.curvature a (i + 1) (i + 2) x = 0 :=
  and_congr_right fun _ => forall_congr' fun i => forall_congr' fun x => by
    rw [show (0 : SliceTerm F).toFun a x i = 0 from rfl, add_zero]

/-- A flat connection on a marked bundle is that of another reference connection. -/
private theorem exists_isIrreducibleOver_iff (c : MarkedConnection A U w)
    {a : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (0 : SliceTerm (quaternionBundle g ho hA c.isConnection)).IsCritical a) :
    ∃ c' : MarkedConnection A U w,
      (0 : SliceTerm (quaternionBundle g ho hA c'.isConnection)).IsCritical 0 ∧
        ∀ R, (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver R a ↔
          (quaternionBundle g ho hA c'.isConnection).IsIrreducibleOver R 0 := by
  have h1 := isConnection_add_ofForm g ho hA c.isConnection ha.1
  have h2 := toForm_add_ofForm_sub g ho hA c.isConnection ha.1
  refine ⟨{ c with form := _, isConnection := h1 }, isCritical_zero_iff.2
    ⟨QuaternionBundle.isConnection_zero, fun i p => ?_⟩, fun R => ?_⟩
  · have h3 := (isCritical_zero_iff.1 ha).2 i p
    have h0 : toForm g hA (0 : FrameOneForm A) = 0 := by
      simpa using toForm_add g hA (0 : FrameOneForm A) 0
    rw [← h2, curvature_toForm g ho hA c.isConnection h1,
      ← curvature_toForm g ho hA h1 h1 (i + 1) (i + 2) p, sub_self, h0] at h3
    exact h3
  · exact (isBundleMap_turn g ho hA c.isConnection h1 (BifoldConnection.isBundleIso_refl _) h1
      (BifoldConnection.carries_refl _)).isIrreducibleOver_iff fun x => by
        rw [h2]
        simp

/-- **Smaller regions** over which the flat connections on all marked bundles are irreducible. -/
theorem exists_inner_region (hΩ : IsOpen Ω) (hΩ' : ∀ x, IsPreconnected (Ω ∩ connectedComponent x))
    (hΩ0 : ∀ x, (Ω ∩ connectedComponent x).Nonempty)
    (hirr : ∀ c : MarkedConnection A U w,
      (0 : SliceTerm (quaternionBundle g ho hA c.isConnection)).IsCritical 0 →
        (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver Ω 0) :
    ∃ R, IsOpen R ∧ closure R ⊆ Ω ∧ (∀ x, IsPreconnected (R ∩ connectedComponent x)) ∧
      (∀ x, (R ∩ connectedComponent x).Nonempty) ∧ ∀ c : MarkedConnection A U w,
        (0 : SliceTerm (quaternionBundle g ho hA c.isConnection)).IsCritical 0 →
          (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver R 0 := by
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := Orbifold.exists_inner_region (X := Bifold A)
    (T := metricFrame g ho hA) (isSlight_compl_regular A) hΩ hΩ' hΩ0
    (𝓕 := range fun c : MarkedConnection A U w => quaternionBundle g ho hA c.isConnection) (by
      rintro _ ⟨c, rfl⟩ a ha
      obtain ⟨c', h0, h⟩ := exists_isIrreducibleOver_iff g ho hA c ha
      exact (h Ω).2 (hirr c' h0))
  exact ⟨R, h1, h2, h3, h4, fun c => h5 _ ⟨c, rfl⟩ 0⟩

/-- **Critical connections of small perturbations** on all marked bundles are irreducible over a
region if the flat connections are. -/
theorem exists_forall_isIrreducibleOver (hΩ : IsOpen Ω)
    (hΩ' : ∀ x, IsPreconnected (Ω ∩ connectedComponent x))
    (hΩ0 : ∀ x, (Ω ∩ connectedComponent x).Nonempty)
    (hirr : ∀ c : MarkedConnection A U w,
      (0 : SliceTerm (quaternionBundle g ho hA c.isConnection)).IsCritical 0 →
        (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver Ω 0) :
    ∃ r > 0, ∀ (c : MarkedConnection A U w)
      (S : SliceTerm (quaternionBundle g ho hA c.isConnection)), S.IsCritical 0 →
        (∀ x, ‖S.toFun 0 x‖ ≤ r) →
          (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver Ω 0 := by
  obtain ⟨r, hr, h⟩ := Orbifold.exists_forall_isIrreducibleOver (X := Bifold A)
    (T := metricFrame g ho hA) (isSlight_compl_regular A) hΩ hΩ' hΩ0
  refine ⟨r, hr, fun c S hS hSr => h _ 0 hS.1 (fun x => ?_) fun a ha => ?_⟩
  · refine Eq.trans_le ?_ (hSr x)
    rw [← norm_neg (S.toFun 0 x)]
    exact congrArg norm (PiLp.ext fun i => (add_zero _).trans
      (eq_neg_of_add_eq_zero_left (hS.2 i x)))
  · obtain ⟨c', h0, h⟩ := exists_isIrreducibleOver_iff g ho hA c ha
    exact (h Ω).2 (hirr c' h0)

end FurtherProofs.Orbifold.Official
