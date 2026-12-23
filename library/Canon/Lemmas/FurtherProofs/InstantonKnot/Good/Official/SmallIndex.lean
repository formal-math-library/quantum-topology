/-
Better perturbations with the same trajectories of small index.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.CommonSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.GoodPerturbations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.SameInstantons
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.SmallSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.NearPerturbation

/-!
# Better perturbations with the same trajectories

A `k`-good perturbation with `k ≤ 7` can be made `m`-good for each `m`, without a change near the
critical connections and near the trajectories of index at most `k`.  There are no new trajectories
of such an index.

## Main results

* `FurtherProofs.InstantonKnot.Official.agreeNear_of_eventually_near`: perturbations whose slice
  terms agree near a connection.
* `FurtherProofs.InstantonKnot.Official.exists_isGoodUpTo_agreeNear`: better perturbations.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (IsTransverseCurve)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {w : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {g : BifoldMetric A}
  {π π' : InstantonWeb.Perturbation A univ w}

/-- **Perturbations whose slice terms agree near a connection** have one gradient there. -/
theorem agreeNear_of_eventually_near [MeasurableSpace M] [BorelSpace M] {ho : A.IsOriented}
    {hA : ∀ i, Convex ℝ (A.domain i)} {P : BifoldBundle A} {B γ : FrameOneForm A}
    {hB : P.IsConnection B} {L : SpinLift P (univ \ (∅ ∪ w))}
    {S S' : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    (hS' : IsTermOf g ho hA π' L hB S') (hγ : P.IsConnection γ)
    (h : ∀ᶠ X in (quaternionBundle (I := 𝓡 3) g ho hA hB).near (toForm (I := 𝓡 3) g ho hA (γ - B)),
      S'.toFun X = S.toFun X) : AgreeNear g π π' L γ := by
  intro b hb
  have h1 := isConnection_toForm (I := 𝓡 3) g ho hA hB (isOneForm_sub hγ hB)
  filter_upwards [(h1.tendsto_near (isConnection_toForm (I := 𝓡 3) g ho hA hB hb)).eventually h]
    with s hs
  have h2 := isConnection_add hγ (isOneForm_smul s hb)
  rw [← toForm_smul, ← toForm_add, ← add_sub_right_comm, hS _ h2, hS' _ h2] at hs
  rw [← ofForm_toForm (I := 𝓡 3) g ho hA hB (isOneForm_gradient π' g L h2), hs,
    ofForm_toForm (I := 𝓡 3) g ho hA hB (isOneForm_gradient π g L h2)]

/-- **Better perturbations with the same trajectories of small index**: further cylinder functions
are added. -/
theorem exists_isGoodUpTo_agreeNear [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (e : OrientedFrame o) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {θ : M → ℂ}
    (hw : IsTransverseCurve (𝓡 3) θ w) (c : MarkedConnection A univ w) {k : ℤ} (hk0 : 0 ≤ k)
    (hk : k < 8) (hg : IsGoodUpTo g π k) (m : ℤ) :
    ∃ π' : InstantonWeb.Perturbation A univ w, IsGoodUpTo g (List.append π π') m ∧
      criticalForms g (List.append π π') c.spin = criticalForms g π c.spin ∧
      (∀ α ∈ criticalForms g π c.spin, AgreeNear g π (List.append π π') c.spin α) ∧
      ∀ α ∈ criticalForms g π c.spin, ∀ β ∈ criticalForms g π c.spin, ∀ C, ∀ j ≤ k,
        (IsFlowLine g π c.spin α β C ∧ HasIndex g π c.spin C j ∨
          IsFlowLine g (List.append π π') c.spin α β C ∧
            HasIndex g (List.append π π') c.spin C j) →
        ∀ t, AgreeNear g π (List.append π π') c.spin (C t) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨S, ⟨hs, -⟩, hS⟩ := exists_isSmoothTerm g ho hA π c.spin c.isConnection
  let F := quaternionBundle (I := 𝓡 3) g ho hA c.isConnection
  obtain ⟨E, hE⟩ : ∃ E : ℝ≥0, F.cylinder.imaginaryForms.IsEmbedded E :=
    (frameCover (I := 𝓡 3) g ho hA).toMetricFrame.exists_isSobolevPiece_cylinder.imp' _ fun _ h =>
      MetricBundle.isEmbedded _ h
  obtain ⟨hr, hr'⟩ := (isGoodUpTo_iff hS hE hw).1 hg
  have h3 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  -- the slices of the instantons of small index
  let Γ := (fun A' => timeSlice A' 0) '' S.smallInstantons hE k
  have hΓ : F.IsCompactUpToGauge Γ := hr.isCompactUpToGauge h3 hE hk fun A' hA' =>
    hr' A' (SliceTerm.smallInstantons_mono hk0 hA')
  have hΓ' : ∀ X ∈ Γ, F.IsConnection X := forall_mem_image.2 fun A' hA' =>
    hA'.1.isConnection.isConnectionPath_timeSlice.isConnection 0
  have hcrit {X} (hX : S.IsCritical X) : X ∈ Γ :=
    ⟨_, SliceTerm.constant_mem_smallInstantons hr hX hk0, rfl⟩
  -- the directions
  let 𝓓 := {R : SliceTerm F | R.IsSmoothTerm ∧ (∃ r > 0, ∀ X ∈ Γ, ∀ Y, F.IsConnection Y →
    (∀ p, ‖Y p - X p‖ ≤ r) → R.toFun Y = 0) ∧ ∃ D : CylinderDatum A univ w, Avoids D ∅ ∧
      VanishesNear g c.spin ((fun X => c.form + ofForm (I := 𝓡 3) g ho hA c.bundle X) '' Γ) D ∧
        IsTermOf g ho hA [(1, D)] c.spin c.isConnection R}
  have h𝓓 : ∀ R ∈ 𝓓, S.IsDirection R := fun R ⟨hR, _, D, _, hD, hRD⟩ =>
    isDirection_of_vanishesNear ho hA c.isConnection hS (isCompactUpToIso_image hw c hΓ hΓ')
      (forall_mem_image.2 fun X hX => isConnection_add c.isConnection
        (isOneForm_ofForm g ho hA c.isConnection (hΓ' X hX).1))
      (fun β hβ => ⟨β, ⟨_, hcrit ((isCritical_toForm_iff g ho hA c.isConnection hS hβ.1).2 hβ), by
        beta_reduce
        rw [ofForm_toForm g ho hA c.isConnection (isOneForm_sub hβ.1 c.isConnection),
          add_sub_cancel]⟩, _, BifoldConnection.isBundleIso_refl _,
        BifoldConnection.isCompatible_refl _, BifoldConnection.carries_refl _⟩) hD hR hRD
  have h𝓓' : ∀ R ∈ 𝓓, ∀ A' ∈ S.smallInstantons hE k,
      ∀ᶠ X in F.near (timeSlice A' 0), R.toFun X = 0 := fun R ⟨_, ⟨r, hr, h⟩, _⟩ A' hA' =>
    QuaternionBundle.hasBasis_near.eventually_iff.2
      ⟨r, hr, fun X hX => h _ (mem_image_of_mem _ hA') X hX.1 hX.2⟩
  have hterm {S' : SliceTerm F} (hv : S.IsRefinement 𝓓 S') :=
    exists_isTermOf_of_isRefinement (𝓓 := 𝓓) (q := fun _ => True) hS
      (fun R ⟨_, _, D, _, _, hRD⟩ => ⟨D, trivial, hRD⟩) hv
  obtain ⟨S', hv, hm, hnear⟩ := hr.exists_isRefinement_near h3 hs hk0 hk hr' h𝓓 h𝓓'
    (fun S' hv A' hA' h0 hne => by
      obtain ⟨π', -, hS', -⟩ := hterm hv
      exact isRegularWith_of_isCompactUpToGauge e hw (by rwa [union_empty])
        (List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ => notMem_empty _) c hS' hv.isRegular hΓ hΓ'
        hA' h0 fun t => forall_mem_image.2 (hne t))
    (fun S' hv A₁ A₂ h₁ h₂ t ⟨u, hu, h⟩ hA₂ => by
      obtain ⟨π', -, hS', -⟩ := hterm hv
      exact isRegularWith_of_timeSlice hS' hv.isRegular h₁ h₂ hu h hA₂) m
  obtain ⟨π', -, hS', hc⟩ := hterm hv
  refine ⟨π', (isGoodUpTo_iff hS' hE hw).2 ⟨hv.isRegular, hm⟩, hc, fun α hα => ?_,
    fun α hα β hβ C j hj h t => ?_⟩
  · have h1 := (isCritical_toForm_iff g ho hA c.isConnection hS hα.1).2 hα
    exact agreeNear_of_eventually_near hS hS' hα.1
      (hnear _ (.inl (SliceTerm.constant_mem_smallInstantons hr h1 hk0)) 0)
  · have hn := (isRegular_iff g ho hA c.isConnection hS).1 hr
    have hn' := (isRegular_iff g ho hA c.isConnection hS').1 hv.isRegular
    rw [hc] at hn'
    exact agreeNear_of_eventually_near hS hS' (h.elim (fun h => h.1.1 t) fun h => h.1.1 t) <|
      hnear _ (h.imp (fun h => mem_smallInstantons_of_isFlowLine hS hE hα.1 hβ.1 (hn α hα) (hn β hβ)
        h.1 hr h.2 hj) fun h => mem_smallInstantons_of_isFlowLine hS' hE hα.1 hβ.1 (hn' α hα)
          (hn' β hβ) h.1 hv.isRegular h.2 hj) t

end FurtherProofs.InstantonKnot.Official
