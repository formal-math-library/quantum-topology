/-
Orientations at monopoles on a manifold whose ends are put in another order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GaugeSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.ReorderedEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# Orientations over ends in another order

Let the linearised monopole equations over a four-manifold with ends be oriented, and near monopoles
with given limits let the orientations be given by signs of classes of operators.  If the ends are
put in another order, the same orientations are given by the same signs.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isGivenBy_reorder`
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ κ' : Type*} {N : κ → SliceDatum}
  {N' : κ' → SliceDatum} {ε : κ → ℝ} {ε' : κ' → ℝ} {W : S.Ends N ε} {W' : S.Ends N' ε'}
  {f : κ' → κ} (hf : f.Bijective) (hW : ∀ k, W'.toEnd k = W.toEnd (f k))

include hf hW in
/-- Pairs near monopoles at the ends do not see their order. -/
private theorem near_subset_reorder {B : ∀ k, (N' k).Monopole} {B' : ∀ k, (N k).Monopole}
    (h : ∀ k, HEq (B k) (B' (f k))) : W'.near B ⊆ W.near B' := by
  rintro v ⟨v₀, R, hv₀, hv, hB⟩
  refine ⟨v₀, R, hv₀, hv, hf.2.forall.2 fun k => ?_⟩
  have key (e e' : S.End) (he : e' = e) (a : e'.datum.Monopole) (b : e.datum.Monopole)
      (h : HEq a b) (hv : ∀ t, R < e'.sign * t → e'.time v₀ t = 0 ∧ e'.slice v₀ t = a.1) :
      ∀ t, R < e.sign * t → e.time v₀ t = 0 ∧ e.slice v₀ t = b.1 := by
    subst he
    exact eq_of_heq h ▸ hv
  exact key _ _ (hW k) _ _ (h k) (hB k)

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : S.Family Λ} {o : ∀ x, P.Signs (withLimits W.toEnd x)}
  {𝒟 : (∀ k, (N k).Monopole) → Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume)}
  {σ : (∀ k, (N k).Monopole) → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}

include hf hW in
/-- **Orientations which are given near monopoles** do not see the order of the ends. -/
theorem exists_isGivenBy_reorder
    (ho : ∀ B, (W.nearSigns o univ B).IsGivenBy (fun _ => 𝒟 B) fun _ => σ B) :
    ∃ (o' : ∀ x, P.Signs (withLimits W'.toEnd x))
      (g : (∀ k, (N' k).Monopole) → ∀ k, (N k).Monopole),
      (∀ x y, (∀ k, HEq (x k) (y (f k))) → ∀ {Ψ : Type} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
        [FiniteDimensional ℝ Ψ] (z) (L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Ψ),
          (o' x).sgn z L = (o y).sgn z L) ∧
      (∀ B k, HEq (B k) (g B (f k))) ∧
      ∀ B, (W'.nearSigns o' univ B).IsGivenBy (fun _ => 𝒟 (g B)) fun _ => σ (g B) := by
  obtain rfl : N' = fun k => N (f k) := funext fun k => congrArg (fun e : S.End => e.datum) (hW k)
  let e := (Equiv.ofBijective f hf).piCongrLeft fun k => (N k).CriticalClass
  let g := (Equiv.ofBijective f hf).piCongrLeft fun k => (N k).Monopole
  have he (x) (k) : e x (f k) = x k :=
    (Equiv.ofBijective f hf).piCongrLeft_apply_apply (fun k => (N k).CriticalClass) x k
  have hg (B) (k) : g B (f k) = B k :=
    (Equiv.ofBijective f hf).piCongrLeft_apply_apply (fun k => (N k).Monopole) B k
  have h1 (x) : withLimits W'.toEnd x = withLimits W.toEnd (e x) :=
    withLimits_reorder hf hW fun k => heq_of_eq (he x k).symm
  have h2 (x) {z : Λ × (M → PairSpace)} (hz : z ∈ P.solutions (withLimits W'.toEnd x)) :
      z ∈ P.solutions (withLimits W.toEnd (e x)) := h1 x ▸ hz
  refine ⟨fun x => Problem.Signs.mono (o (e x)) fun _ => h2 x, g, fun x y h Ψ _ _ _ z L => ?_,
    fun B k => heq_of_eq (hg B k).symm, fun B => ?_⟩
  · obtain rfl : e x = y := funext (hf.2.forall.2 fun k => (he x k).trans (eq_of_heq (h k)))
    have key (K : Set (M → PairSpace)) (hK : K = withLimits W.toEnd (e x))
        (h : P.solutions K ⊆ P.solutions (withLimits W.toEnd (e x))) :
        Problem.Signs.sgn (Problem.Signs.mono (o (e x)) h) z L = (o (e x)).sgn z L := by
      subst hK
      rfl
    exact key _ (h1 x) fun _ => h2 x
  · have h3 : e (fun k => (B k).toClass) = fun k => (g B k).toClass :=
      funext (hf.2.forall.2 fun k => (he _ k).trans (congrArg _ (hg B k).symm))
    have h4 := near_subset_reorder hf hW fun k => heq_of_eq (hg B k).symm
    have key (x) (hx : x = fun k => (g B k).toClass) (z : Λ × (M → PairSpace))
        (hz : z ∈ P.solutions (withLimits W.toEnd x)) (hz' : z.2 ∈ W.near (g B)) {p q : ℕ}
        {L : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)}
        (hL : corner L = (P.problem fun _ _ => ()).fieldOperator z) (hi : L.IsInvertible) :
        (o x).sign ⟨z, hz⟩ L = σ (g B) L := by
      subst hx
      exact (ho (g B)).sign_eq (y := ⟨z, hz.1, trivial, hz'⟩) hL hi
    exact ⟨fun z => (ho (g B)).mem ⟨z.1, z.2.1, trivial, h4 z.2.2.2⟩,
      fun {z p q L} hL hi => key _ h3 z.1 _ (h4 z.2.2.2) hL hi⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
