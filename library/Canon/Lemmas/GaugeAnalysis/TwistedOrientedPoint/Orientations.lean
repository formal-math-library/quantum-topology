/-
The two orientations of a critical point of a twisted instanton complex.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.TransportOne
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockBorder
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Conjugation
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Covariance
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# The orientations of a critical point form a free torsor of the signs

Framings of a linear operator on the orienting sections compare by a sign that multiplies along
three framings, and on a bifold with a point every framing has an opposite one.  So the operator
has exactly two classes of framings, exchanged by the sign `-1`.  An isomorphism of bundles that
commutes with the operators carries framings to framings and keeps their relative sign.  For the
perturbation with no terms both hypotheses hold for the operators of critical points and for the
isomorphisms of the enlarged gauge group.

## Main results

* `GaugeAnalysis.TwistedOrientation.exists_opposite_framing`: there are exactly two orientations.
* `GaugeAnalysis.TwistedOrientation.relSign_transport_conjugateBy`: isomorphisms keep relative signs.
* `GaugeAnalysis.TwistedOrientation.isUnit_relSign_transport_nil`,
  `GaugeAnalysis.TwistedOrientation.relSign_transport_nil`: the case of no perturbation.
-/

open scoped Manifold ContDiff
open Set
open InstantonWeb FarTopology.Excision GaugeAnalysis.BifoldConnection
open SingularInstanton (Border IsLinearOn relSign)
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}
  {P Q : BifoldBundle A} {D D' : PairPaths A → PairPaths A}
  {f f' g g' : Border (PairPaths A) (PairPaths A)}

/-- Two framings of a linear operator on the orienting sections differ by a unit sign. -/
theorem isUnit_relSign_orienting (hD : IsLinearOn D (orientingSections P) (orientingSections P))
    (hf : f.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A))
    (hg : g.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A)) :
    IsUnit (relSign D (orientingSections P) (orientingSections P) (pointEvaluations A) f g) := by
  obtain ⟨⟨E, hE, hlin⟩, F, hF⟩ := hD
  rw [SetLike.coe_injective (hF.trans hE.symm)] at hF
  rw [← hE] at hf hg ⊢
  exact SingularInstanton.isUnit_relSign hlin hf hg

/-- The signs of three framings of a linear operator on the orienting sections multiply, and a
framing has the sign `1` with itself. -/
theorem relSign_orienting_mul {k : Border (PairPaths A) (PairPaths A)}
    (hD : IsLinearOn D (orientingSections P) (orientingSections P))
    (hf : f.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A))
    (hg : g.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A))
    (hk : k.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A)) :
    relSign D (orientingSections P) (orientingSections P) (pointEvaluations A) f g *
          relSign D (orientingSections P) (orientingSections P) (pointEvaluations A) g k =
        relSign D (orientingSections P) (orientingSections P) (pointEvaluations A) f k ∧
      relSign D (orientingSections P) (orientingSections P) (pointEvaluations A) f f = 1 := by
  obtain ⟨⟨E, hE, hlin⟩, -⟩ := hD
  rw [← hE] at hf hg hk ⊢
  exact ⟨FloerAnalysis.Orientation.relSign_trans hlin hf hg hk,
    SingularInstanton.relSign_self hf E.zero_mem E.zero_mem hlin.map_zero⟩

/-- **There are exactly two orientations**: on a bifold with a point each framing has an opposite
one, and every framing agrees with exactly one of the two. -/
theorem exists_opposite_framing (hA : ∃ i, (A.domain i).Nonempty)
    (hD : IsLinearOn D (orientingSections P) (orientingSections P))
    (hf : f.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A)) :
    ∃ g : Border (PairPaths A) (PairPaths A),
      g.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A) ∧
      relSign D (orientingSections P) (orientingSections P) (pointEvaluations A) g f = -1 ∧
      ∀ k : Border (PairPaths A) (PairPaths A),
        k.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A) →
          Xor
            (relSign D (orientingSections P) (orientingSections P) (pointEvaluations A) k f = 1)
            (relSign D (orientingSections P) (orientingSections P) (pointEvaluations A) k g = 1) :=
    by
  obtain ⟨⟨E, hE, hlin⟩, -⟩ := hD
  rw [← hE] at hf ⊢
  have h0 : (fun _ => (0 : ℝ)) ∈ pointEvaluations A := by
    obtain ⟨i, x, hx⟩ := hA
    exact ⟨0, i, x, 0, 0, hx, funext fun u => by simp [innerEnd]⟩
  have hneg : ∀ q ∈ pointEvaluations A, (fun u => -q u) ∈ pointEvaluations A := fun q hq =>
    neg_mem_pointEvaluations hq
  have hs := FloerAnalysis.Orientation.isFraming_stabilise h0 hf 1
  let r : Fin (FloerAnalysis.Orientation.stabilise f 1).n :=
    ⟨f.n, by rw [(FloerAnalysis.Orientation.stabilise_level f 1).2]; exact Nat.lt_succ_self _⟩
  have hg := hs.negRow hneg r
  have hgf : relSign D (E : Set (PairPaths A)) E (pointEvaluations A)
      ((FloerAnalysis.Orientation.stabilise f 1).negRow r) f = -1 := by
    rw [← FloerAnalysis.Orientation.relSign_trans hlin hg hs hf,
      SingularInstanton.relSign_negRow hs hneg E.zero_mem E.zero_mem hlin.map_zero r,
      FloerAnalysis.Orientation.relSign_stabilise hlin h0 hf 1]
    rfl
  refine ⟨_, hg, hgf, fun k hk => ?_⟩
  have e := FloerAnalysis.Orientation.relSign_trans hlin hk hg hf
  rw [hgf] at e
  rcases Int.isUnit_eq_one_or (SingularInstanton.isUnit_relSign hlin hk hg) with h | h <;>
    rw [h] at e <;> simp [Xor, h, ← e]

/-- **Carried framings frame the carried operator and keep their relative sign.** -/
theorem relSign_transport_conjugateBy {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ)
    (hD : IsLinearOn D (orientingSections P) (orientingSections P))
    (hD' : IsLinearOn D' (orientingSections Q) (orientingSections Q))
    (hcov : ∀ u ∈ orientingSections P, D' (conjugateBy τ u) = conjugateBy τ (D u))
    (hcov' : ∀ u ∈ orientingSections Q, D (conjugateBy (fun i r => star (τ i r)) u) =
      conjugateBy (fun i r => star (τ i r)) (D' u))
    (hf : f.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A))
    (hg : g.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A)) :
    (f.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))).IsFraming D'
        (orientingSections Q) (orientingSections Q) (pointEvaluations A) ∧
      relSign D' (orientingSections Q) (orientingSections Q) (pointEvaluations A)
          (f.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r)))
          (g.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))) =
        relSign D (orientingSections P) (orientingSections P) (pointEvaluations A) f g := by
  obtain ⟨⟨E, hE, hlin⟩, -⟩ := hD
  obtain ⟨⟨E', hE', hlin'⟩, -⟩ := hD'
  have hm : ∀ u, u ∈ E ↔ u ∈ orientingSections P := fun u => by rw [← hE]; rfl
  have hm' : ∀ u, u ∈ E' ↔ u ∈ orientingSections Q := fun u => by rw [← hE']; rfl
  have hi := fun u hu => (hm' _).2 (conjugateBy_mem hτ ((hm u).1 hu))
  have hr := fun u hu => (hm _).2 (conjugateBy_mem (isBundleIso_star hτ) ((hm' u).1 hu))
  have hri := fun u hu => (conjugateBy_star_conjugateBy hτ.2.1 ((hm u).1 hu)).1
  have h : FarFloer.Signs.IsStabilisedMap D D' E E E' E' (conjLinear τ)
      (conjLinear fun i r => star (τ i r)) (conjLinear τ) (conjLinear fun i r => star (τ i r)) :=
    ⟨hlin', hi, hr, hi, hr, hri, hri, fun u hu => hcov u ((hm u).1 hu),
      fun u hu => (hcov' u ((hm' u).1 hu)).symm, fun w hw hz => by
        have e := (conjugateBy_star_conjugateBy hτ.2.1 ((hm' w).1 hw)).2
        obtain rfl : w = 0 := by
          rw [← e, show conjugateBy (fun i r => star (τ i r)) w = 0 from hz]
          exact (conjLinear τ).map_zero
        exact ⟨0, ⟨E'.zero_mem, (conjLinear _).map_zero, hlin'.map_zero⟩, fun v hv => by
          have e' := (conjugateBy_star_conjugateBy hτ.2.1 ((hm' v).1 hv.1)).2
          rw [← e', show conjugateBy (fun i r => star (τ i r)) v = 0 from hv.2.1]
          exact (conjLinear τ).map_zero⟩⟩
  have hQ : ∀ q ∈ pointEvaluations A,
      (fun u => q (conjLinear (fun i r => star (τ i r)) u)) ∈ pointEvaluations A := fun q hq =>
    pointEvaluation_conjugateBy _ hq
  rw [← hE] at hf hg ⊢
  rw [← hE']
  have e1 : ∀ b : Border (PairPaths A) (PairPaths A),
      b.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r)) =
        FarFloer.Signs.carryBorder (conjLinear τ) (conjLinear fun i r => star (τ i r)) b :=
    fun ⟨_, _, _, _, _⟩ => rfl
  rw [e1, e1]
  exact ⟨h.isFraming_transport hQ hf, h.relSign_transport hQ hlin hf hg⟩

variable {w : Set Y} {g₀ : BifoldMetric A} (ξ : OrbifoldField g₀)
  {φ : AddSubgroup (signClasses Y)} {c c' : MarkedConnection A univ w} {τ : FrameZeroForm A}

/-- **Without perturbation, isomorphisms of the enlarged gauge group carry framings of critical
points to framings, and keep relative signs.** -/
theorem relSign_transport_nil (hτ : IsTwistedIso φ c c' τ)
    (hf : f.IsFraming (endOperator ξ ([] : Perturbation A univ w) c.spin c.form)
      (orientingSections c.bundle) (orientingSections c.bundle) (pointEvaluations A))
    (hg : g.IsFraming (endOperator ξ ([] : Perturbation A univ w) c.spin c.form)
      (orientingSections c.bundle) (orientingSections c.bundle) (pointEvaluations A)) :
    (f.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))).IsFraming
        (endOperator ξ ([] : Perturbation A univ w) c'.spin c'.form)
        (orientingSections c'.bundle) (orientingSections c'.bundle) (pointEvaluations A) ∧
      relSign (endOperator ξ ([] : Perturbation A univ w) c'.spin c'.form)
          (orientingSections c'.bundle) (orientingSections c'.bundle) (pointEvaluations A)
          (f.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r)))
          (g.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))) =
        relSign (endOperator ξ ([] : Perturbation A univ w) c.spin c.form)
          (orientingSections c.bundle) (orientingSections c.bundle) (pointEvaluations A) f g :=
  relSign_transport_conjugateBy hτ.1 (isLinearOn_endOperator_nil ξ c.spin c.form)
    (isLinearOn_endOperator_nil ξ c'.spin c'.form)
    (fun _ hu => endOperator_conjugateBy ξ c.spin c'.spin hτ.1 hτ.2.1 hu)
    (fun _ hu => endOperator_conjugateBy ξ c'.spin c.spin (isBundleIso_star hτ.1)
      (carries_symm hτ.1.1 hτ.1.2.1 hτ.2.1) hu) hf hg

/-- **Without perturbation the sign between oriented representatives of one point is a unit, and
it changes with each framing by the relative sign.** -/
theorem isUnit_relSign_transport_nil (hτ : IsTwistedIso φ c c' τ)
    (hf : f.IsFraming (endOperator ξ ([] : Perturbation A univ w) c.spin c.form)
      (orientingSections c.bundle) (orientingSections c.bundle) (pointEvaluations A))
    (hf' : f'.IsFraming (endOperator ξ ([] : Perturbation A univ w) c.spin c.form)
      (orientingSections c.bundle) (orientingSections c.bundle) (pointEvaluations A))
    (hg : g.IsFraming (endOperator ξ ([] : Perturbation A univ w) c'.spin c'.form)
      (orientingSections c'.bundle) (orientingSections c'.bundle) (pointEvaluations A))
    (hg' : g'.IsFraming (endOperator ξ ([] : Perturbation A univ w) c'.spin c'.form)
      (orientingSections c'.bundle) (orientingSections c'.bundle) (pointEvaluations A)) :
    let s := fun a b => relSign (endOperator ξ ([] : Perturbation A univ w) c'.spin c'.form)
      (orientingSections c'.bundle) (orientingSections c'.bundle) (pointEvaluations A)
      (a.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))) b
    IsUnit (s f g) ∧
      s f' g' = relSign (endOperator ξ ([] : Perturbation A univ w) c.spin c.form)
          (orientingSections c.bundle) (orientingSections c.bundle) (pointEvaluations A) f' f *
        s f g * relSign (endOperator ξ ([] : Perturbation A univ w) c'.spin c'.form)
          (orientingSections c'.bundle) (orientingSections c'.bundle) (pointEvaluations A) g g' :=
    by
  intro s
  have hl := isLinearOn_endOperator_nil (P := c'.bundle) ξ c'.spin c'.form
  obtain ⟨hF, -⟩ := relSign_transport_nil ξ hτ hf hf'
  obtain ⟨hF', e⟩ := relSign_transport_nil ξ hτ hf' hf
  refine ⟨isUnit_relSign_orienting hl hF hg, ?_⟩
  rw [← e, (relSign_orienting_mul hl hF' hF hg).1, (relSign_orienting_mul hl hF' hg hg').1]

end GaugeAnalysis.TwistedOrientation

end
