/-
Further cylinder functions make a perturbation good.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Isolated
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.KernelLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Induction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.Append
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.Detection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.Direction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.GoodInstantons
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Automorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Perturbation

/-!
# Good perturbations

Let all critical connections of a perturbed Chern-Simons function be non-degenerate.  Then further
cylinder functions, which vanish near the critical connections, make all gradient lines up to a
given index regular.  Their loops can avoid a given knot.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isGoodUpTo_append`: good perturbations.
* `FurtherProofs.InstantonKnot.Official.exists_isTermOf_isGoodUpTo_append`: good perturbations
  with a further property of the gradient.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (IsTransverseCurve)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {g : BifoldMetric A} {π : InstantonWeb.Perturbation A univ w}

omit [ConnectedSpace M] in
/-- **Refined slice terms** are those of longer perturbations with the same critical connections. -/
theorem exists_isTermOf_of_isRefinement [MeasurableSpace M] [BorelSpace M] {ho : A.IsOriented}
    {hA : ∀ i, Convex ℝ (A.domain i)} {P : BifoldBundle A} {B : FrameOneForm A}
    {hB : P.IsConnection B} {L : SpinLift P (univ \ (∅ ∪ w))}
    {S S' : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    {𝓓 : Set (SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB))}
    {q : CylinderDatum A univ w → Prop}
    (h𝓓 : ∀ R ∈ 𝓓, ∃ D, q D ∧ IsTermOf g ho hA [(1, D)] L hB R) (h : S.IsRefinement 𝓓 S') :
    ∃ π' : InstantonWeb.Perturbation A univ w,
      List.Forall (fun t : ℝ × CylinderDatum A univ w => q t.2) π' ∧
        IsTermOf g ho hA (List.append π π') L hB S' ∧
          criticalForms g (List.append π π') L = criticalForms g π L := by
  obtain ⟨⟨n, R, a, hR, rfl⟩, -, hc⟩ := h
  choose D hD hRD using fun j => h𝓓 _ (hR j)
  have h1 := isTermOf_append g ho hA hB hS (isTermOf_combination g ho hA _ D a _ hRD)
  refine ⟨combination D a, List.forall_iff_forall_mem.2 ((List.forall_mem_ofFn_iff ..).2 hD), h1,
    Set.ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩⟩
  · rwa [← isCritical_toForm_iff g ho hA hB hS hβ.1, ← hc,
      isCritical_toForm_iff g ho hA hB h1 hβ.1]
  · rwa [← isCritical_toForm_iff g ho hA hB h1 hβ.1, hc,
      isCritical_toForm_iff g ho hA hB hS hβ.1]

/-- **Further cylinder functions make a perturbation good**, if its critical connections are
non-degenerate.  Their loops can avoid a knot, and the new gradient differs from the old one by
directions, so that the critical connections and their Hessians stay the same.  An open property `p`
of the gradient can be kept. -/
theorem exists_isTermOf_isGoodUpTo_append [MeasurableSpace M] [BorelSpace M] (e : OrientedFrame o)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {θ θ' : M → ℂ} {K : Set M}
    (hw : IsTransverseCurve (𝓡 3) θ w) (hK : IsTransverseCurve (𝓡 3) θ' (w ∪ K))
    (hπ : AllAvoid π K) (c : MarkedConnection A univ w)
    (h : ∀ α ∈ criticalForms g π c.spin, IsNondegenerate g π c.spin α)
    {S : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection)} (hs : S.IsSmoothTerm)
    (hS : IsTermOf g ho hA π c.spin c.isConnection S)
    {p : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection) → Prop} (hp : p S)
    (hp' : ∀ S₁ S₂ : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection),
      (∀ X, S₁.toFun X = S₂.toFun X) → p S₁ → p S₂)
    (hpR : ∀ S', p S' → ∀ (n : ℕ)
      (R : Fin n → SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection)),
      ∀ᶠ a in 𝓝 0, p (S' + SliceTerm.combination R a)) (k : ℤ) :
    ∃ (π' : InstantonWeb.Perturbation A univ w)
      (S' : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection)), AllAvoid π' K ∧
        S.IsRefinement {R | S.IsDirection R} S' ∧
          criticalForms g (List.append π π') c.spin = criticalForms g π c.spin ∧
            IsGoodUpTo g (List.append π π') k ∧
              IsTermOf g ho hA (List.append π π') c.spin c.isConnection S' ∧ p S' := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hr := (isRegular_iff g ho hA c.isConnection hS).2 h
  -- one critical connection of each class
  have := S.finite_criticalClass hr
  have hform (x : S.CriticalClass) : ∃ B, c.bundle.IsConnection B ∧
      toForm (I := 𝓡 3) g ho hA (B - c.form) = x.out.1 :=
    ⟨_, isConnection_add c.isConnection (isOneForm_ofForm g ho hA c.isConnection x.out.2.1.1), by
      rw [add_sub_cancel_left, toForm_ofForm g ho hA c.bundle x.out.2.1.2]⟩
  choose γ hγ hγ' using hform
  let C : Finset (FrameOneForm A) := (finite_range γ).toFinset
  have hC : ∀ β ∈ C, β ∈ criticalForms g π c.spin := by
    intro β hβ
    obtain ⟨x, rfl⟩ := (finite_range γ).mem_toFinset.1 hβ
    exact (isCritical_toForm_iff g ho hA c.isConnection hS (hγ x)).1 (hγ' x ▸ x.out.2)
  have hC' : ∀ β ∈ criticalForms g π c.spin, ∃ β' ∈ C, ∃ τ, c.bundle.IsBundleIso c.bundle τ ∧
      c.spin.IsCompatible c.spin (univ \ (∅ ∪ w)) τ ∧ InstantonWeb.Carries τ β β' := by
    intro β hβ
    have hβ' := (isCritical_toForm_iff g ho hA c.isConnection hS hβ.1).2 hβ
    let x : S.CriticalClass := ⟦⟨_, hβ'⟩⟧
    have h1 := Quotient.exact (Quotient.out_eq x)
    obtain ⟨τ, hτ, hc, hL⟩ := (isGaugeEquivalent_iff (J := 𝓡 3) g ho hA hw c hβ.1 (hγ x)).1
      (hγ' x ▸ h1)
    exact ⟨γ x, (finite_range γ).mem_toFinset.2 ⟨x, rfl⟩, τ, hτ, hL, hc⟩
  -- the directions
  let 𝓓 := {R : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection) |
    R.IsSmoothTerm ∧ ∃ D : CylinderDatum A univ w, Avoids D K ∧ VanishesNear g c.spin C D ∧
      IsTermOf g ho hA [(1, D)] c.spin c.isConnection R}
  have h𝓓 : ∀ R ∈ 𝓓, S.IsDirection R := fun R ⟨hR, D, _, hD, hRD⟩ =>
    isDirection_of_vanishesNear ho hA c.isConnection hS (isCompactUpToIso_of_finite C.finite_toSet)
      (fun γ hγ => (hC γ hγ).1) hC' hD hR hRD
  have hterm {S' : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection)}
      (hv : S.IsRefinement 𝓓 S') := exists_isTermOf_of_isRefinement (𝓓 := 𝓓)
    (q := fun D => Avoids D K) hS (fun R ⟨_, D, hDK, _, hRD⟩ => ⟨D, hDK, hRD⟩) hv
  obtain ⟨E, hE⟩ : ∃ E : ℝ≥0,
      (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).cylinder.imaginaryForms.IsEmbedded E :=
    (frameCover (I := 𝓡 3) g ho hA).toMetricFrame.exists_isSobolevPiece_cylinder.imp' _ fun _ h =>
      MetricBundle.isEmbedded _ h
  obtain ⟨S', hv, hpS, hm⟩ := hr.exists_isRefinement finrank_euclideanSpace_fin hs h𝓓 hp hp'
    (fun S' _ hpS n R _ => hpR S' hpS n R) (fun S' hv _ A' hA' h0 => by
      obtain ⟨π', hπ', hS', hc⟩ := hterm hv
      exact isRegularWith_of_allAvoid e hK ((List.forall_append ..).2 ⟨hπ, hπ'⟩) hS' hv.isRegular
        (fun β hβ => hc ▸ hC β hβ) hA' h0) hE k
  obtain ⟨π', hπ', hS', hc⟩ := hterm hv
  exact ⟨π', S', hπ', hv.mono h𝓓, hc, (isGoodUpTo_iff hS' hE hw).2 ⟨hv.isRegular, hm⟩, hS', hpS⟩

/-- **Further cylinder functions make a perturbation good**, if its critical connections are
non-degenerate.  Their loops can avoid a knot, and the critical connections stay the same. -/
theorem exists_isGoodUpTo_append (e : OrientedFrame o) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {θ θ' : M → ℂ} {K : Set M} (hw : IsTransverseCurve (𝓡 3) θ w)
    (hK : IsTransverseCurve (𝓡 3) θ' (w ∪ K)) (hπ : AllAvoid π K) (c : MarkedConnection A univ w)
    (h : ∀ α ∈ criticalForms g π c.spin, IsNondegenerate g π c.spin α) (k : ℤ) :
    ∃ π' : InstantonWeb.Perturbation A univ w, AllAvoid π' K ∧
      criticalForms g (List.append π π') c.spin = criticalForms g π c.spin ∧
        IsGoodUpTo g (List.append π π') k := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨S, ⟨hs, -⟩, hS⟩ := exists_isSmoothTerm g ho hA π c.spin c.isConnection
  obtain ⟨π', -, h1, -, h2, h3, -⟩ := exists_isTermOf_isGoodUpTo_append e ho hA hw hK hπ c h hs hS
    (p := fun _ => True) trivial (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => .of_forall fun _ => trivial) k
  exact ⟨π', h1, h2, h3⟩

end FurtherProofs.InstantonKnot.Official
