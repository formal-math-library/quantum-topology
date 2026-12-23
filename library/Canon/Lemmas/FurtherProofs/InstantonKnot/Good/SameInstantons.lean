/-
Perturbations can be made better and keep their instantons of small index.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Induction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Unchanged

/-!
# Better perturbations with the same instantons of small index

Let all instantons of index at most `k ≤ 7` be regular.  Then all instantons of index at most some
`m` become regular, if directions are added to the perturbation which vanish near the slices of the
former ones.  So these stay the same.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.constant_mem_smallInstantons`: constant instantons have
  index zero.
* `FurtherProofs.InstantonKnot.SliceTerm.IsRegular.exists_isRefinement_near`: better
  perturbations.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S S' : SliceTerm F}
  {𝓓 : Set (SliceTerm F)} {C : ℝ≥0} {hC : F.cylinder.imaginaryForms.IsEmbedded C} {k : ℤ}

omit [ConnectedSpace N] in
/-- **Constant instantons have index zero** at non-degenerate critical connections. -/
theorem constant_mem_smallInstantons {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hS : S.IsRegular)
    (hX : S.IsCritical X) (hk : 0 ≤ k) : pathForm (fun _ => X) ∈ S.smallInstantons hC k := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  let _ := borel N
  have h1 : S.IsTrajectory X X fun _ => X :=
    { isFlowLine := ⟨hX.1.path, fun t _ x => by
        rw [(S.isCritical_iff.1 hX).2 x, neg_zero]
        exact hasDerivAt_const t (X x)⟩
      exists_velocity_le := ⟨1, one_pos, 0, fun t x => by simp [pathVelocity]⟩
      tendsto_atBot := fun x => tendsto_const_nhds
      tendsto_atTop := fun x => tendsto_const_nhds }
  have hf := SliceDatum.isField_constant (N := ⟨N, T, F, S⟩) hX.1
  refine ⟨h1.isInstanton, hf.2, ?_⟩
  obtain ⟨e, he⟩ := SliceDatum.isInvertible_sliceDeriv (N := ⟨N, T, F, S⟩) hX.1 (hS X hX) hf.1 hf.2
    (fun _ => rfl) hC
  have h2 : (S.line.sliceDeriv hf.1 hf.2 hC 0).toLinearMap.index = 0 :=
    (congrArg (fun D : _ →L[ℝ] _ => D.toLinearMap.index) he).symm.trans
      e.toLinearEquiv.index_eq_zero
  exact h2.trans_le hk

/-- The terms agree near the slices of the instantons of small index. -/
private theorem eventually_near_add (hE : finrank ℝ E = 3) (hS : S.IsRegular) (hk : k < 8)
    (h : ∀ A ∈ S.smallInstantons hC 0, S.IsRegularWith ∅ A) {n : ℕ} {R : Fin n → SliceTerm F}
    (hR : ∀ j, S.IsDirection (R j)) (hR' : ∀ j, ∀ A ∈ S.smallInstantons hC k,
      ∀ᶠ B in F.near (timeSlice A 0), (R j).toFun B = 0) (c : Fin n → ℝ) :
    ∀ A ∈ S.smallInstantons hC k, ∀ t, ∀ᶠ B in F.near (timeSlice A t),
      (S + combination R c).toFun B = S.toFun B := by
  intro A hA t
  have h1 := (hS.eventually_near hE hC hk h hR hR').self_of_nhds A
    (mem_smallInstantons_congr (fun t => .of_forall fun B => ?_) hA)
  · filter_upwards [eventually_all.2 fun j => h1 j t] with B hB
    exact add_combination_toFun c hB
  · simp [add_toFun, combination_toFun]

/-- **Better perturbations with the same instantons of small index.** -/
theorem IsRegular.exists_isRefinement_near (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (hS' : S.IsSmoothTerm) (hk0 : 0 ≤ k) (hk : k < 8)
    (hr : ∀ A ∈ S.smallInstantons hC k, S.IsRegularWith ∅ A) (h𝓓 : ∀ R ∈ 𝓓, S.IsDirection R)
    (h𝓓' : ∀ R ∈ 𝓓, ∀ A ∈ S.smallInstantons hC k, ∀ᶠ B in F.near (timeSlice A 0), R.toFun B = 0)
    (h : ∀ S', S.IsRefinement 𝓓 S' → ∀ A, S'.IsInstanton A → ∫ t, F.sliceEnergy A t ≠ 0 →
      (∀ t, ∀ B ∈ S.smallInstantons hC k,
        ¬ F.IsGaugeEquivalent (timeSlice A t) (timeSlice B 0)) → S'.IsRegularWith 𝓓 A)
    (h' : ∀ S', S.IsRefinement 𝓓 S' → ∀ A B, S'.IsInstanton A → S'.IsInstanton B → ∀ t,
      F.IsGaugeEquivalent (timeSlice A t) (timeSlice B 0) → S'.IsRegularWith 𝓓 B →
        S'.IsRegularWith 𝓓 A) (m : ℤ) :
    ∃ S', S.IsRefinement 𝓓 S' ∧ (∀ A ∈ S'.smallInstantons hC m, S'.IsRegularWith ∅ A) ∧
      ∀ A ∈ S.smallInstantons hC k ∪ S'.smallInstantons hC k, ∀ t,
        ∀ᶠ B in F.near (timeSlice A t), S'.toFun B = S.toFun B := by
  have hmono {S : SliceTerm F} := smallInstantons_mono (S := S) (hC := hC) hk0
  have hsub {S' : SliceTerm F} (hv : S.IsRefinement 𝓓 S') : ∀ A ∈ S.smallInstantons hC k, ∀ t,
      ∀ᶠ B in F.near (timeSlice A t), S'.toFun B = S.toFun B := by
    obtain ⟨⟨n, R, c, hR, rfl⟩, -, -⟩ := hv
    exact eventually_near_add hE hS hk (fun A hA => hr A (hmono hA)) (fun j => h𝓓 _ (hR j))
      (fun j => h𝓓' _ (hR j)) c
  let p (S' : SliceTerm F) : Prop := ∀ A ∈ S'.smallInstantons hC k, ∀ t,
    ∀ᶠ B in F.near (timeSlice A t), S'.toFun B = S.toFun B
  have hsmall {S' : SliceTerm F} (hp : p S') {A} (hA : A ∈ S'.smallInstantons hC k) :
      A ∈ S.smallInstantons hC k :=
    mem_smallInstantons_congr (fun t => (hp A hA t).mono fun _ => Eq.symm) hA
  refine (hS.exists_isRefinement hE hS' h𝓓 (p := p) (fun _ _ _ => .of_forall fun _ => rfl)
    (fun S₁ S₂ h12 hp A hA t => ?_) (fun S' hv hp n R hR => ?_) (fun S' hv hp A hA h0 => ?_) hC
    m).imp fun S' ⟨hv, hp, hm⟩ => ⟨hv, hm, fun A hA => hA.elim (hsub hv A) (hp A)⟩
  · exact (hp A (mem_smallInstantons_congr (fun _ => .of_forall h12) hA) t).mono fun B hB =>
      (h12 B).symm.trans hB
  · have h1 (A) (hA : A ∈ S'.smallInstantons hC 0) : S'.IsRegularWith ∅ A :=
      isRegularWith_empty_congr (hp A (hmono hA)) hA.1.isConnection (hr A (hsmall hp (hmono hA)))
    filter_upwards [hv.isRegular.eventually_near hE hC hk h1
      (fun j => (h𝓓 _ (hR j)).congr hv.isCritical_iff)
      fun j A hA => h𝓓' _ (hR j) A (hsmall hp hA)] with c hc A hA t
    have h2 (t) : ∀ᶠ B in F.near (timeSlice A t), S'.toFun B = (S' + combination R c).toFun B :=
      (eventually_all.2 fun j => hc A hA j t).mono fun B hB => (add_combination_toFun c hB).symm
    filter_upwards [h2 t, hp A (mem_smallInstantons_congr h2 hA) t] with B hB hB'
    exact hB.symm.trans hB'
  · by_cases h1 : ∃ t, ∃ B ∈ S.smallInstantons hC k,
        F.IsGaugeEquivalent (timeSlice A t) (timeSlice B 0)
    · obtain ⟨t, B, hB, hAB⟩ := h1
      have h2 := hsub hv B hB
      exact h' S' hv A B hA (hB.1.congr_near h2) t hAB ((isRegularWith_empty_congr h2
        hB.1.isConnection (hr B hB)).mono (empty_subset _))
    · push Not at h1
      exact h S' hv A hA h0 h1

end FurtherProofs.InstantonKnot.SliceTerm
