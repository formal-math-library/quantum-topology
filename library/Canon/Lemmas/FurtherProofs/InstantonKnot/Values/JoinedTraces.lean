/-
Traces on the homology of a three-manifold from closed manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Signed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.TurnedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TurnedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.BordismNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TurnedTraces

/-!
# Traces from closed manifolds with long necks

A closed manifold consists of two bent cylinders over a three-manifold `N`, with long necks between
them.  If its numbers do not depend on the length of the necks, they are traces on the homology of
`N`.

## Main result

* `FurtherProofs.InstantonKnot.SliceIso.hasTraces`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Module
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {o₀ : ∀ N : FloerSlice, N.datum.Signs} (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
  (hσ : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}, Injective r → Injective r' →
    ∀ Q : Perturbation m.bundle, Nonempty (Bordism.SignSystem m.ends Q o₀ r r'))
include hσ

/-- The numbers of solutions for regular data. -/
private theorem exists_isCount {ι κ : Type} [Finite ι] [Finite κ] {A : ι → FloerSlice}
    {B : κ → FloerSlice} {X : Bordism A B} {m : X.Model} {P : Perturbation m.bundle} {r : ι → ℕ}
    {r' : κ → ℕ} (hr : Injective r) (hr' : Injective r')
    (hs : ∃ R > 0, (P.family Unit).IsSlicedAfter m.ends 0 R) (hP : m.ends.IsRegularUpTo P 4) :
    ∃ o : ∀ x, (P.family Unit).Signs (m.ends.withLimits x),
      Bordism.IsCoherent o₀ r r' (P.family Unit) o ∧
        X.IsCount o₀ r r' (Bordism.entries o P.problem univ) := by
  obtain ⟨o, ho⟩ := m.exists_isCoherent (hσ m hr hr') hP.isCylindrical
  exact ⟨o, ho, hr, hr', m, P.family Unit, o, rfl, hs,
    (hP.mono (by norm_num)).isRegularOver (by norm_num), ho, rfl⟩

variable (hS : ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
    Official.IsCarried N.orientation d τ)
  {K N : FloerSlice} {e : SliceIso K N} {f : SliceIso N N} {he : e.HasSign false}
  {hf : f.HasSign true} {m : (e.coevaluation he).toBordism.Model}
  {m' : ((e.trans f).evaluation (he.trans hf)).toBordism.Model}
  {W : m.bundle.Ends
    (Sum.elim (fun k => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).datum)
      fun i => (Sum.elim noSlice noSlice i).datum) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W' : m'.bundle.Ends
    (Sum.elim (fun k => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).datum)
      fun i => (Sum.elim noSlice noSlice i).datum) (Sum.elim (fun _ => -1) fun _ => 1)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {T : ℕ → MetricFrame I M 4} {F : ∀ i, QuaternionBundle (T i)} {ρ : ℕ → ℝ}
  {s : (e.coevaluation he).toBordism.Space → ℝ}
  {s' : ((e.trans f).evaluation (he.trans hf)).toBordism.Space → ℝ}
  {X : ∀ i, LongNeck m.frame s m'.frame s' (T i) (ρ i)}
  {V : ∀ i, (F i).Ends (Sum.elim (fun i => (Sum.elim noSlice noSlice i).datum)
    fun i => (Sum.elim noSlice noSlice i).datum) (Sum.elim (fun _ => -1) fun _ => 1)} {a : ℝ}
  {ha : 0 ≤ a} {P : Perturbation m.bundle} {P' : Perturbation m'.bundle}
  {Q : ∀ i, Perturbation (F i)}
include ho₀ hS

/-- **Numbers of closed manifolds are traces** if they do not depend on the length of the necks
between the two bent cylinders of which the manifolds consist. -/
theorem SliceIso.hasTraces (hff : e.IsConjugate ((e.trans f).trans f))
    (hW : W.IsReindexed m.ends (Equiv.sumComm _ _)) (hW' : W'.IsReindexed m'.ends (Equiv.refl _))
    (hs : ∃ R > 0, (P.family Unit).IsSlicedAfter m.ends 0 R)
    (hs' : ∃ R > 0, (P'.family Unit).IsSlicedAfter m'.ends 0 R) (hP : m.ends.IsRegularUpTo P 4)
    (hP' : m'.ends.IsRegularUpTo P' 4) (hPs : P.IsSmoothTerm) (hPs' : P'.IsSmoothTerm)
    (hE : finrank ℝ E = 4)
    (h : LongNeck.IsStretching atTop X (W.late ha) (W'.late ha) V (P.family Unit) (P'.family Unit)
      (fun i => (Q i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hQ : ∀ i, (Q i).IsSmoothTerm) (hQc : ∀ i, ((Q i).family Unit).IsCylindrical (V i))
    (hQd : ∀ i, ∃ A, (F i).IsConnection A ∧ (Q i).problem.HasDimension ((), A) 4) {p q : ℝ}
    {β : ∀ _ : ℕ, M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hpq : ∀ᶠ i in atTop, ((Q i).family Unit).IsProperAt () ∧ (Q i).HasNumbers (β i) p q)
    {θ : N.Space → ℂ} (hθ : IsCircleMap θ)
    (hβ : ∀ a₁, ∀ᶠ i in atTop, (X i).IsNeckSurface (W.late ha) a₁ (k := .inl ())
      (fun y : N.datum.Slice =>
        dualForm (N.datum.frame.formComponents (angularForm (𝓡 3) θ) y)) (β i)) :
    HasTraces (N.orientation.muOfMap θ) N.orientation.muPoint p q := by
  have hr₀ : Injective (sumOrder Empty Empty) := sumOrder_injective
  have hr : Injective (sumOrder Unit Unit) := sumOrder_injective
  obtain ⟨o, ho, hc⟩ := exists_isCount hσ hr₀ hr hs hP
  obtain ⟨o', ho', hc'⟩ := exists_isCount hσ hr hr₀ hs' hP'
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hpq
  have hψ : Tendsto (fun i => i + i₀) atTop atTop := tendsto_add_atTop_nat i₀
  have hL : ConnectedSpace (e.coevaluation he).toBordism.Space :=
    inferInstanceAs (ConnectedSpace (ℝ × N.Space))
  have hR : ConnectedSpace ((e.trans f).evaluation (he.trans hf)).toBordism.Space :=
    inferInstanceAs (ConnectedSpace (ℝ × N.Space))
  have hK (k : Unit ⊕ Unit) :
      Nonempty ((Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).datum).Slice :=
    inferInstanceAs (Nonempty (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).Space)
  obtain ⟨χ, h1, h2⟩ := Bordism.exists_tendsto_numbers hW hW' (h.comp hψ) hP hP' hPs hPs' hE
    (fun i => hQd _) ho₀ hS ho ho' (fun i => hQ _) (fun i => (hi₀ (i + i₀) (Nat.le_add_left _ _)).1)
    (fun i => hQc _) (fun i => (hi₀ (i + i₀) (Nat.le_add_left _ _)).2) (.inl ()) hθ
    (fun a₁ => hψ.eventually (hβ a₁)) (Sum.rec (fun i => i.elim) fun i => i.elim)
    (Sum.rec (fun i => i.elim) fun i => i.elim)
  rw [(W.late ha).card_neckSigns_sum (W'.late ha)] at h1 h2
  refine ((signedNumbers ho₀ hσ hS).eventually_hasTraces e (hf := hf) hc hc'
    (fun {c c'} h3 h4 => ?_) hθ (p₀ := p) (q₀ := q) (.of_forall fun _ => ⟨1, by simp, by simp⟩) _ _
    h1 h2).exists.choose_spec
  obtain ⟨m₁, h3⟩ := Bordism.IsCount.exists_model h3
  obtain ⟨m₂, h4⟩ := Bordism.IsCount.exists_model h4
  exact (hff.isTurnedIsomorphism he _).isHomotopic ho₀ (fun m => hσ m hr hr₀) h3 h4

end FurtherProofs.InstantonKnot
