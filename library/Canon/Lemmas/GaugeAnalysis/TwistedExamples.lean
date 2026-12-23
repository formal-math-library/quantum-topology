/-
Comparison of the twisted chain groups for two gauge groups, and the differential of one trajectory.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex

/-!
# Change of the group of classes in twisted instanton complexes

Data for a group `φ` of classes are data for each smaller group `ψ`.  An isomorphism in the gauge
group enlarged by `φ` identifies, up to sign, two generators which are generators for `ψ`, so the
chains for `φ` are a quotient of those for `ψ`.  A single trajectory gives the differential the
value sign times end point.

## Main results

* `GaugeAnalysis.exists_data_of_le`: data for the smaller group with the same charts and perturbation.
* `GaugeAnalysis.exists_chainMap_of_le`: the chains for the larger group are a quotient.
* `GaugeAnalysis.differential_point_of_unique`: the value of the differential at a point with one
  trajectory.
-/

noncomputable section

namespace GaugeAnalysis

open Set
open FarTopology.Excision InstantonWeb
open scoped Manifold

variable {X : TwistedLink} {φ ψ : AddSubgroup (signClasses X.Y)}

/-- A larger group of classes has more isomorphisms. -/
theorem isTwistedIso_of_le {A : BifoldAtlas 3 (𝓡 3) X.Y X.link} (h : ψ ≤ φ)
    {c c' : MarkedConnection A univ X.curve} {τ : FrameZeroForm A} (hτ : IsTwistedIso ψ c c' τ) :
    IsTwistedIso φ c c' τ :=
  let ⟨h₁, h₂, s, hs, h₃⟩ := hτ
  ⟨h₁, h₂, s, h hs, h₃⟩

/-- Data for a group of classes are data for each smaller one, with the same charts, metric,
perturbation and field. -/
theorem exists_data_of_le (a : TwistedFloerData X φ) (h : ψ ≤ φ) :
    ∃ b : TwistedFloerData X ψ, b.bifold = a.bifold ∧ HEq b.metric a.metric ∧
      HEq b.perturbation a.perturbation ∧ HEq b.field a.field :=
  ⟨{ a with
      invariantPerturbation := ⟨a.perturbation, fun c c' τ hτ =>
        a.invariantPerturbation.2 c c' τ (isTwistedIso_of_le h hτ)⟩
      isGood := a.isGood
      actsFreely := fun c τ hc hτ => a.actsFreely c τ hc (isTwistedIso_of_le h hτ) },
    rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The chains for a larger group are a quotient of those for a smaller one with the same data:
an oriented point goes to itself, so two of them that an isomorphism of the larger group joins
go to one generator up to sign. -/
theorem exists_chainMap_of_le (a : TwistedFloerData X φ) (h : ψ ≤ φ) :
    let b : TwistedFloerData X ψ := { a with
      invariantPerturbation := ⟨a.perturbation, fun c c' τ hτ =>
        a.invariantPerturbation.2 c c' τ (isTwistedIso_of_le h hτ)⟩
      isGood := a.isGood
      actsFreely := fun c τ hc hτ => a.actsFreely c τ hc (isTwistedIso_of_le h hτ) }
    ∃ r : b.Chain →+ a.Chain, Function.Surjective r ∧
      ∀ p : b.OrientedPoint, r (SignedQuotient.point _ p) =
        SignedQuotient.point _ ⟨p.point, p.framing, p.isFraming⟩ := by
  intro b
  let e : b.OrientedPoint → a.OrientedPoint := fun p => ⟨p.point, p.framing, p.isFraming⟩
  let f : (b.OrientedPoint →₀ ℤ) →+ a.Chain :=
    Finsupp.liftAddHom fun p => zmultiplesHom a.Chain (SignedQuotient.point _ (e p))
  have hle : signedRelations (TwistedFloerData.SamePoint (a := b)) ≤ f.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨p, q, ε, ⟨τ, hτ, he⟩, hε, rfl⟩
    have hpq : SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) (e p) =
        ε • SignedQuotient.point _ (e q) :=
      SignedQuotient.point_eq_zsmul (R := TwistedFloerData.SamePoint (a := a))
        ⟨τ, isTwistedIso_of_le h hτ, he⟩ hε
    simp only [f, SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul, hpq, sub_self]
  refine ⟨QuotientAddGroup.lift _ _ hle, fun x => ?_, fun p => ?_⟩
  · induction x using QuotientAddGroup.induction_on with
    | _ x => ?_
    refine ⟨QuotientAddGroup.mk (x.mapDomain fun p => ⟨p.point, p.framing, p.isFraming⟩), ?_⟩
    rw [QuotientAddGroup.lift_mk]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, hx, hy]; rfl
    | single p n =>
      rw [Finsupp.mapDomain_single]
      simp only [f, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
      rw [SignedQuotient.point, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul,
        mul_one]
  · rw [SignedQuotient.point, QuotientAddGroup.lift_mk]
    simp [f, e]

/-- When the count respects the relations, a point that exactly one trajectory leaves goes to the
end point of that trajectory with its sign. -/
theorem differential_point_of_unique (a : TwistedFloerData X φ)
    (hrel : ∀ p q ε, TwistedFloerData.SamePoint (a := a) p q ε → IsUnit ε →
      countValue (TwistedFloerData.SamePoint (a := a)) TwistedFloerData.IsIncidence p =
        ε • countValue _ TwistedFloerData.IsIncidence q)
    {p q : a.OrientedPoint} {O : Set (ℝ → FrameOneForm a.atlas)} {σ : ℤ} (hσ : IsUnit σ)
    (hO : TwistedFloerData.IsIncidence p O q σ)
    (hu : ∀ q' σ', TwistedFloerData.IsIncidence p O q' σ' → IsUnit σ' →
      σ' • SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) q' =
        σ • SignedQuotient.point _ q)
    (honly : ∀ O' q' σ', TwistedFloerData.IsIncidence p O' q' σ' → O' = O) :
    a.differential (SignedQuotient.point _ p) = σ • SignedQuotient.point _ q := by
  rw [TwistedFloerData.differential, countHom_point hrel, countValue,
    finsum_eq_single _ O fun x hx => dif_neg fun hv =>
      let ⟨_, ⟨q', σ', h, _⟩, _⟩ := hv; hx (honly x q' σ' h)]
  have hex : ∃! v, ∃ q' σ', TwistedFloerData.IsIncidence p O q' σ' ∧ IsUnit σ' ∧
      v = σ' • SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) q' :=
    ⟨_, ⟨q, σ, hO, hσ, rfl⟩, fun v ⟨q', σ', h, hu', hv⟩ => hv.trans (hu q' σ' h hu')⟩
  rw [dif_pos hex]
  obtain ⟨q', σ', h, hu', hv⟩ := hex.choose_spec.1
  exact hv.trans (hu q' σ' h hu')

end GaugeAnalysis

end
