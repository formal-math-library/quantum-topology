/-
One perturbation for several families of metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.PathCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.ExistsRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Path

/-!
# One perturbation for several families of metrics

Finitely many families of metrics on a four-manifold with ends are given, which are products late on
the ends.  Then there is one perturbation, which begins later still, such that the solutions for all
these metrics are regular up to dimension one.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsLateTerm W Q R`: the perturbation `Q`
  begins after the time `R` on the ends.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_forall_isRegularIn`: **the
  perturbation**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {ρ R : ℝ}

/-- The perturbation `Q` begins after the time `R` on the ends `W`.  There it only depends on the
slices, and from some time on it is that of the slices. -/
structure QuaternionBundle.Ends.IsLateTerm (W : F.Ends N ε) (Q : Perturbation F) (R : ℝ) :
    Prop where
  le_time : ∀ x ∈ Q.support, R ≤ W.time x
  isLocalOver : Q.IsLocalOver W.time
  isLate : W.IsLate Q.toFun R
  exists_isSliceTermAfter : ∃ R', ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R'

/-- Late perturbations only depend on the connection late on the ends. -/
private theorem isWithin_of_isLocalOver (hQR : ∀ x ∈ Q.support, R ≤ W.time x)
    (hQ : Q.IsLocalOver W.time) : Q.IsWithin {x | R ≤ W.time x} :=
  ⟨hQR, fun {f g} hfg x hx => hQ f g x fun _ hy => hfg (hx.trans_eq hy.symm)⟩

/-- They are off the beginning of the ends. -/
private theorem isOff_of_isLocalOver (hR : ρ < R) (hQR : ∀ x ∈ Q.support, R ≤ W.time x)
    (hQ : Q.IsLocalOver W.time) : Q.IsOff {x | W.time x ≤ ρ} where
  disjoint_closure := disjoint_left.2 fun _ hx hx' => (hR.trans_le (closure_minimal hQR
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous) hx)).not_ge hx'
  congr hA hB hAB := (isWithin_of_isLocalOver hQR hQ).toFun_eq hA hB fun x hx =>
    hAB x (not_le.2 (hR.trans_le hx))

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [Finite κ]
  [∀ k, PreconnectedSpace (N k).Slice] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ]

/-- **One late perturbation for several families of metrics** which makes all of them regular up to
dimension one. -/
theorem QuaternionBundle.Ends.exists_forall_isRegularIn (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hρ : 0 ≤ ρ) (hR : ρ < R) (hQ : W.IsLateTerm Q R) {α : Type*} [Finite α]
    {G : α → Λ → T.Stretch} (hG : ∀ a, MetricFrame.IsSmoothFamily (G a))
    (hGp : ∀ a l x, ((G a l).toFun x).PosDef)
    (hGR : ∀ a l x, ρ < W.time x → (G a l).toFun x = 1) :
    ∃ (τ : (M → FormSpace) → M → FormSpace) (P : α → Family F Λ), ∀ a, (P a).metric = G a ∧
      (∀ l, (P a).term l = τ) ∧ (P a).IsWithin {x | R ≤ W.time x} ∧
        (∀ r, ρ < r → (P a).IsSliced W r) ∧ (P a).IsRegularIn W Q (W.slicedData R) 1 := by
  obtain ⟨hQR, hQl, hQ, R', hQ'⟩ := hQ
  obtain ⟨R₀, hR₀, hR₀'⟩ : ∃ R₀, R ≤ R₀ ∧ R' ≤ R₀ := ⟨max R R', le_max_left _ _, le_max_right _ _⟩
  choose 𝓣 h𝓣 hd using h𝓣
  obtain ⟨D, hD⟩ := W.exists_isDetecting h𝓣 R₀
  have hoff : (Q.family Unit).IsOff {x | W.time x ≤ ρ} :=
    Family.isOff (isOff_of_isLocalOver hR hQR hQl) Empty.rec
  have hover : (Q.family Unit).IsOver W Q := by
    refine ⟨⟨fun _ _ => Matrix.PosDef.one, ⟨_, hQ'⟩, 0, hQl.mono fun x y hxy => by rw [hxy],
      Empty.rec⟩, rfl, fun _ _ _ => .of_forall fun _ => rfl⟩
  have hC := W.isEndSystem.isCompact_le ρ
  let S (a : α) : Family F Λ := Family.withMetrics hoff hC () (hG a) fun l x hx =>
    hGR a l x (not_le.1 hx)
  have hS (a : α) : (S a).IsOver W Q := hover.withMetrics hoff hC () (hG a) _ (hGp a)
  have hSt (a : α) (l : Λ) : (S a).term l = Q.toFun := Q.family_term ()
  have hSR (a : α) (x : M) (hx : x ∈ (S a).core) : W.time x ≤ ρ := hx.elim (fun h => h.elim) id
  have hSs (a : α) {r : ℝ} (hr : ρ < r) (hrR : r ≤ R) : (S a).IsSlicedAfter W ρ r := fun l => by
    obtain ⟨t, N', J', h1⟩ := W.exists_isProductSystem (hGR a l) hρ hr
    have h2 : F.IsSliced {x | W.time x < r} t N' Q.toFun :=
      (hQ.isSliced h1 hρ hr hrR).mono fun x hx => ⟨hx, hx⟩
    exact ⟨κ, _, t, N', J', h1, h2, hSt a l ▸ h2⟩
  have hPD (a : α) : Disjoint (S a).core D.domain := disjoint_left.2 fun x hx hx' =>
    ((hSR a x hx).trans (hR.le.trans hR₀)).not_gt (hD.lt_time hx')
  have hb (_ : Unit) : ContDiff ℝ ∞ fun _ : Λ => (1 : ℝ) := contDiff_const
  choose G₀ hG₀ hGd h using fun a => Family.exists_isGδ_withTerms (f := fun _ : Λ => ()) (hPD a) hb
    (Family.IsSliced.mem_continuationData ⟨ρ, R, hρ, hR, hR₀, hSs a hR le_rfl⟩ hM) (fun x hx => (hSR a x hx).trans (hR.le.trans hR₀))
      (fun k A hA t y ht => hQ' k A hA t y (hR₀'.trans_lt ht)) hM hN hD hd contDiff_const
        fun _ _ _ => ⟨0, rfl⟩
  obtain ⟨w, hw⟩ := (dense_iInter_of_Gδ hG₀ hGd).nonempty
  have hDl := PerturbationSpace.isLocalOver_perturbation hD.isLocalOver (w ())
  have hsl (a : α) {r : ℝ} (hr : ρ < r) : ((S a).withTerms D w (hPD a) hb).IsSliced W r :=
    have h1 := lt_min hr hR
    ⟨ρ, min r R, hρ, h1, min_le_left _ _, (hSs a h1 (min_le_right _ _)).withTerms (hPD a) hb w hρ h1
      ((min_le_right _ _).trans hR₀) hD⟩
  refine ⟨fun A x => Q.toFun A x + (D.perturbation (w ())).toFun A x,
    fun a => (S a).withTerms D w (hPD a) hb, fun a => ⟨rfl, fun l => ?_, ⟨?_, ?_⟩,
      fun r hr => hsl a hr, ⟨⟨⟨(hS a).toIsCylindrical.withTerms _ _ w hD.isLocalOver,
        (hS a).fixedTerm_eq, (hS a).eventually_eq_one⟩, fun l => (hsl a hR).mem_slicedData l⟩,
          fun x => ?_⟩⟩⟩
  · refine funext fun A => ((S a).addTerms_term _ _ _ _ _ l A).trans ?_
    rw [hSt, Fintype.sum_unique, one_smul]
    rfl
  · exact isWithin_of_isLocalOver hQR hQl
  · refine Sum.rec Empty.rec fun i => isWithin_of_isLocalOver (fun x hx => ?_) hDl
    exact hR₀.trans (hD.lt_time hx).le
  · exact (h a w (mem_iInter.1 hw a) x).mono fun z hz => ⟨hz, (), one_ne_zero⟩

end FurtherProofs.InstantonKnot
