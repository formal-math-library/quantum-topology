/-
Comparison of numbers of solutions on bordisms whose signs belong to one two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Laws
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalDegrees
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FormComparison

/-!
# Numbers of solutions whose signs belong to one two-form

Two data on a four-orbifold with ends have numbers of solutions which are homotopic, up to a sign.
If the signs of both belong to one self-dual two-form, then there is no sign.

## Main result

* `FurtherProofs.Orbifold.Bordism.exists_entries_sub_eq`
-/

open Function Set

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {r : ι → ℕ} {r' : κ → ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends (slice N N') (endSign ι κ)}
  {D : ∀ e, (slice N N' e).NormalSigns} {w : F.TwoForm} {P P' : Family F Unit}
  {o : ∀ x, P.Signs (W.withLimits x)} {o' : ∀ x, P'.Signs (W.withLimits x)}

/-- The numbers of solutions are those of data which contain a given late term. -/
private theorem exists_isRegularIn (hP : P.IsCylindrical W)
    (h : ∃ R, (P.metric (), P.term ()) ∈ W.continuationData R)
    (h0 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    (hc : IsCoherent r r' P o) (ho : W.IsOrientedBy D (Sum.elim r r') w o) :
    ∃ R₀, ∀ R ≥ R₀, ∀ {Q : Perturbation F}, (∀ x ∈ Q.support, R ≤ W.time x) →
      Q.IsLocalOver W.time → ∀ {R'}, (∀ e, (W.toEnd e).IsSliceTermAfter Q.toFun R') →
      ∀ σ : SignSystem W Q r r', σ.BelongsTo D w →
      ∃ (P' : Family F Unit) (hP' : P'.IsRegularIn W Q (W.continuationData R) 0), ∀ x y,
        entries o (P.problem fun _ _ => ()) univ x y =
          σ.number hP'.toIsOver univ (limits x y) := by
  obtain ⟨R₁, hR₁⟩ := h
  obtain ⟨R₂, hR₂⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max R₁ (R₂ + 1), fun R hR Q hQR hQl R' hQ σ hσ => ?_⟩
  obtain ⟨P', h1, h2⟩ := hP.exists_isOver (fun x hx =>
    (hR₂ (mem_image_of_mem _ hx)).trans_lt (by linarith [(max_le_iff.1 hR).2])) hQR hQl hQ
  have h3 : (P.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ()) :=
    ⟨funext fun l => (h2 l).1, rfl,
      fun l hA hw => (h2 l).2 _ (hA.1.add (QuaternionBundle.isConnection_toForm hw))⟩
  refine ⟨P', ⟨⟨h1, fun l => ?_⟩, fun x => h3.isRegularTo_iff.2 (h0 x)⟩, fun x y => ?_⟩
  · rw [(h2 l).1]
    exact QuaternionBundle.Ends.mem_continuationData_congr
      (QuaternionBundle.Ends.continuationData_mono ((le_max_left _ _).trans hR) hR₁) (h2 l).2
  · exact (h3.number_eq_mul (e := 1) ((hσ h1).isMultiple (ho.signs h3)
      (σ.isCoherent h1) (hc.signs h3) h1.toIsCylindrical
      (fun e => (Sum.elim N N' e).isRegular) (limits x y))).trans (one_mul _)

/-- **The numbers of solutions for two data** whose signs belong to one two-form differ by a
boundary. -/
theorem exists_entries_sub_eq (hr : Injective r) (hr' : Injective r') {ν : ℕ}
    (hM : HasIndexStep ν I M) (hν : 1 < ν)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hD : ∀ e, (D e).Gives (Sum.elim N N' e).degree (Sum.elim N N' e).signs)
    (hw : W.IsAtEnds (fun e => (D e).unitForm) w) (hP : P.IsCylindrical W)
    (hP' : P'.IsCylindrical W) (h : ∃ R, (P.metric (), P.term ()) ∈ W.continuationData R)
    (h' : ∃ R, (P'.metric (), P'.term ()) ∈ W.continuationData R)
    (h0 : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    (h0' : ∀ x, (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    (hc : IsCoherent r r' P o) (hc' : IsCoherent r r' P' o')
    (ho : W.IsOrientedBy D (Sum.elim r r') w o) (ho' : W.IsOrientedBy D (Sum.elim r r') w o') :
    ∃ a : Entries N N', entries o' (P'.problem fun _ _ => ()) univ -
      entries o (P.problem fun _ _ => ()) univ = Entries.boundary r r' a := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  obtain ⟨R₁, h1⟩ := exists_isRegularIn hP h h0 hc ho
  obtain ⟨R₂, h2⟩ := exists_isRegularIn hP' h' h0' hc' ho'
  obtain ⟨Q, hQR, hQl, hQ, hQ'⟩ := W.exists_isLate (R := max 1 (max R₁ R₂)) (by positivity)
  obtain ⟨σ, hσ⟩ := hw.exists_signSystem (r := Sum.elim r r')
    (fun e => (Sum.elim N N' e).isRegular) (eq_of_order_eq hr hr')
    (fun e => (hD e).degree_inl) (fun e => (hD e).isNormal.isGivenBy (Sum.elim N N' e).isRegular) Q
  obtain ⟨p, hp, hp'⟩ := h1 _ (by simp) hQR hQl hQ' σ hσ
  obtain ⟨q, hq, hq'⟩ := h2 _ (by simp) hQR hQl hQ' σ hσ
  have h4 := comparisonLaws_of_isContinuationClass σ hM hν hW
    QuaternionBundle.Ends.isContinuationClass_continuationData
    (QuaternionBundle.Ends.isPathClosed_continuationData
      (fun U hU => hW U (isClopenOnStrata hU)) hQ)
  obtain ⟨a, ha⟩ := h4.exists_isPathNumber hp hq
  have h5 := h4.number_sub_eq hp.toIsOver hq.toIsOver ha
  refine ⟨homotopySign Unit • a, ?_⟩
  rw [map_zsmul]
  funext x y
  rw [Pi.sub_apply, Pi.sub_apply, hp', hq', h5]
  rfl

end FurtherProofs.Orbifold.Bordism
