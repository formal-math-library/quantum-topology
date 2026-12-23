/-
The matrix elements of a bordism in finite gauge theory: the sums over fields of the proofs and the
official integral.
-/
import Canon.FiniteGauge.IntegrationLine
import Canon.FiniteGauge.MatrixElement
import Canon.Lemmas.CategoryTheory.CostructuredArrowCore
import Canon.Lemmas.FiniteGauge.RelativeBundleIntegral
import Canon.Lemmas.Links2.FiniteGauge.AmplitudeLaws
import Canon.Lemmas.Links2.Proofs.FiniteGauge.BoundaryAction
import Canon.Lemmas.Links2.Proofs.FiniteGauge.EndsIntegral

/-!
# Matrix elements of bordisms

A bordism has a number for every two bundles over its two ends with a point chosen in every fibre.
In the proofs it is a sum over the isomorphism classes of fields with these boundary values, and
officially an integral over the path transports on the bordism with given restrictions.  The two
numbers agree for ends of even dimension; in odd dimension the proofs have the opposite orientation.

## Main definitions

* `Published2.Links.FiniteGauge.relativeAction`: the action of a bundle with a boundary value.

## Main results

* `Published2.Links.FiniteGauge.finsum_relativeAction`: the sum of the actions as an integral.
* `Published2.Links.FiniteGauge.isMatrixElement_iff`: the matrix elements agree.
-/

open AlgebraicTopology BordismB CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB
open groupCohomology
open Canon.FiniteGauge (BoundaryField)
open Published2.Bordism (boundaryInclusion)
open scoped Manifold

noncomputable section

namespace Published2.Links.FiniteGauge

variable {d : ℕ} {G : Type} [Group G] {α : (Fin (d + 1) → G) → Circle}

/-! ### The action of a bundle with a boundary value -/

section Relative

variable {M N : ClosedOrientedManifold d} {V : BordismB M N} {y₀ : FundamentalCycle M}
  {y₁ : FundamentalCycle N} (w : V.FundamentalChain y₀ y₁)

/-- A gauge transformation that is `1` on both ends does not change the action. -/
theorem chainPhase_gauge_ends (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (ρ : PathTransport V.carrier G) (k : V.carrier → G)
    (hk : ∀ x ∈ Set.range (boundaryInclusion V), k x = 1) :
    chainPhase ((ρ.gauge k).cochain α) w.chain = chainPhase (ρ.cochain α) w.chain := by
  have h := Published2.FiniteGauge.chainPhase_gauge_of_eq_one hα V w.chain y₀.chain y₁.chain
    y₁.isFundamentalCycle w.boundary_eq ρ k fun z => hk _ ⟨Sum.inr z, rfl⟩
  have h' : k ∘ V.inEnd = fun _ => 1 := funext fun x => hk _ ⟨Sum.inl x, rfl⟩
  rw [h', chainPhase_prism_fun_one hα _
    (Manifold.IsFundamentalCycle.boundary_eq_zero y₀.isFundamentalCycle), Circle.coe_one,
    div_one] at h
  exact Circle.ext h

/-- The action is the same on all fundamental chains between the same cycles. -/
theorem chainPhase_fundamentalChain_eq (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (w' : V.FundamentalChain y₀ y₁) (ρ : PathTransport V.carrier G) :
    chainPhase (ρ.cochain α) w'.chain = chainPhase (ρ.cochain α) w.chain := by
  obtain ⟨⟨b, hb⟩⟩ := w.nonempty_chainBetween w'
  have e : w'.chain = HAdd.hAdd (β := singularChain V.carrier (d + 1)) w.chain
      (singularChainBoundary V.carrier (d + 2) b) := by
    rw [hb]
    exact (add_sub_cancel _ _).symm
  rw [e, chainPhase_add_right, chainPhase_cochain_boundary hα, mul_one]

variable (α) {Q : PrincipalBundleB G (M.carrier ⊕ N.carrier)} (T : ∀ z, Q.proj ⁻¹' {z})

/-- The action of a bundle over a bordism with a given boundary value, for chosen points of the
boundary value and a fundamental chain. -/
def relativeAction (b : CostructuredArrow (pullbackFunctor G (boundaryInclusion V)) Q) : Circle :=
  chainPhase ((b.left.toPathTransport
    (exists_mapPoints_pullbackPoints_eq (injective_ends V) b T).choose).cochain α) w.chain

variable {α T}

/-- The action of a bundle with a boundary value for any points that extend the chosen ones. -/
theorem relativeAction_eq (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (b : CostructuredArrow (pullbackFunctor G (boundaryInclusion V)) Q)
    {S : ∀ x, b.left.proj ⁻¹' {x}}
    (hS : Hom.mapPoints b.hom (b.left.pullbackPoints (boundaryInclusion V) S) = T) :
    relativeAction α w T b = chainPhase ((b.left.toPathTransport S).cochain α) w.chain := by
  obtain ⟨k, hk, h⟩ := exists_gauge_of_mapPoints_eq b hS
    (exists_mapPoints_pullbackPoints_eq (injective_ends V) b T).choose_spec
  rw [relativeAction, h]
  exact chainPhase_gauge_ends w hα _ k hk

/-- Isomorphic bundles with the same boundary value have the same action. -/
theorem relativeAction_eq_of_iso (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {b b' : CostructuredArrow (pullbackFunctor G (boundaryInclusion V)) Q} (φ : b ≅ b') :
    relativeAction α w T b = relativeAction α w T b' := by
  obtain ⟨S, hS⟩ := exists_mapPoints_pullbackPoints_eq (injective_ends V) b T
  rw [relativeAction_eq w hα b hS, relativeAction_eq w hα b' (mapPoints_left_mapPoints_eq φ.hom hS)]
  exact congrArg (fun ρ => chainPhase (PathTransport.cochain ρ α) w.chain)
    (toPathTransport_mapPoints φ.hom.left S).symm

/-- **The sum over the bundles with a boundary value** of their actions, divided by the numbers of
their automorphisms, is an integral over the flat bundles. -/
theorem finsum_relativeAction (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    ∑ᶠ c : Quotient (isIsomorphicSetoid
        (CostructuredArrow (pullbackFunctor G (boundaryInclusion V)).core (Core.mk Q))),
        (Nat.card (Aut c.out) : ℂ)⁻¹ *
          (relativeAction α w T ((CostructuredArrow.ofCore _ _).obj c.out) : ℂ) =
      bundleIntegral (Set.range (boundaryInclusion V))
        {ρ | ρ.comap (boundaryInclusion V) = Q.toPathTransport T} fun ρ =>
          (chainPhase (ρ.cochain α) w.chain : ℂ) := by
  have : LocallyPathConnectedSpace V.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (d + 1)) V.carrier
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) M.carrier
  have : LocallyPathConnectedSpace N.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) N.carrier
  let K : ℕ → Circle → ℂ := fun n z => (n : ℂ)⁻¹ * (z : ℂ)
  refine Eq.trans (finsum_congr fun c => ?_) ((CostructuredArrow.finsum_isoClass_ofCore
    (pullbackFunctor G (boundaryInclusion V)) Q
      (fun b => K (Nat.card (Aut b)) (relativeAction α w T b)) fun b b' ⟨φ⟩ => ?_).trans
    (finsum_isoClass_costructuredArrow_eq_bundleIntegral
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (d + 1)) V.carrier)
      (injective_ends V) Q T (fun ρ => (chainPhase (ρ.cochain α) w.chain : ℂ))
      (fun ρ k _ hk => congrArg (fun z : Circle => (z : ℂ)) (chainPhase_gauge_ends w hα ρ k hk))
      (fun b => (relativeAction α w T b : ℂ)) fun b S hS =>
        congrArg (fun z : Circle => (z : ℂ)) (relativeAction_eq w hα b hS)))
  · exact congrArg (K · (relativeAction α w T _))
      (Nat.card_congr (CostructuredArrow.autMulEquivOfCore _ _ c.out).toEquiv)
  · exact congrArg₂ K (Nat.card_congr φ.conjAut.toEquiv) (relativeAction_eq_of_iso w hα φ)

/-- The matrix element as an integral over the flat bundles with a given restriction to the whole
boundary. -/
theorem matrixElement_eq_bundleIntegral_ends [Finite G]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (τ : PathTransport M.carrier G)
    (τ' : PathTransport N.carrier G) :
    matrixElement α hα w τ τ' = bundleIntegral (Set.range (boundaryInclusion V))
      {ρ | ρ.comap (boundaryInclusion V) = PathTransport.sum τ τ'} fun ρ =>
        (chainPhase (ρ.cochain α) w.chain : ℂ) := by
  have h : Set.range (boundaryInclusion V) = Set.range V.inEnd ∪ Set.range V.outEnd :=
    Set.Sum.elim_range _ _
  have h' : {ρ : PathTransport V.carrier G |
        ρ.comap (boundaryInclusion V) = PathTransport.sum τ τ'} =
      {ρ | ρ.comap V.inEnd = τ ∧ ρ.comap V.outEnd = τ'} :=
    Set.ext fun _ => comap_ends_eq_sum_iff V
  rw [h, h']
  rfl

end Relative

/-! ### The fields on a bordism -/

section Fields

variable {X Y : Canon.ClosedOrientedManifold d} {W : Canon.Bordism X Y}
  {Qin : Canon.FiniteGauge.PrincipalBundle G X.carrier}
  {Qout : Canon.FiniteGauge.PrincipalBundle G Y.carrier}

/-- The chosen points over the two ends, as points over the whole boundary. -/
def boundaryPoints (S₀ : ∀ x, Qin.proj ⁻¹' {x}) (S₁ : ∀ y, Qout.proj ⁻¹' {y}) :
    ∀ z, (boundaryValue Qin Qout).proj ⁻¹' {z}
  | .inl x => ⟨Sum.inl (S₀ x).1, congrArg Sum.inl (S₀ x).2⟩
  | .inr y => ⟨Sum.inr (S₁ y).1, congrArg Sum.inr (S₁ y).2⟩

/-- The path transport of the boundary value is given by those of its two parts. -/
theorem toPathTransport_boundaryPoints (S₀ : ∀ x, Qin.proj ⁻¹' {x}) (S₁ : ∀ y, Qout.proj ⁻¹' {y}) :
    (boundaryValue Qin Qout).toPathTransport (boundaryPoints S₀ S₁) =
      PathTransport.sum ((official Qin).toPathTransport S₀)
        ((official Qout).toPathTransport S₁) :=
  (PathTransport.eq_sum_comap _).trans (congrArg₂ PathTransport.sum
    (toPathTransport_eq_comap (boundaryValue Qin Qout) (official Qin) ContinuousMap.sumInl
      continuous_inl (fun _ _ => rfl) (fun _ => rfl) (boundaryPoints S₀ S₁) S₀ fun _ => rfl).symm
    (toPathTransport_eq_comap (boundaryValue Qin Qout) (official Qout) ContinuousMap.sumInr
      continuous_inr (fun _ _ => rfl) (fun _ => rfl) (boundaryPoints S₀ S₁) S₁ fun _ => rfl).symm)

variable {S₀ : ∀ x, Qin.proj ⁻¹' {x}} {S₁ : ∀ y, Qout.proj ⁻¹' {y}}

/-- The identification of the boundary value of a field carries the points over the boundary that
restrict to chosen points over both ends to the chosen points. -/
theorem mapPoints_inv_boundaryHom {A : BoundaryField W Qin Qout}
    {S : ∀ w, (fieldBundle A).proj ⁻¹' {w}}
    (hin : (fieldBundle A).pullbackPoints (Bordism.official W).inEnd S = inPoints A S₀)
    (hout : (fieldBundle A).pullbackPoints (Bordism.official W).outEnd S = outPoints A S₁) :
    Hom.mapPoints (inv (boundaryHom A))
      ((fieldBundle A).pullbackPoints (boundaryInclusion (Bordism.official W)) S) =
        boundaryPoints S₀ S₁ := by
  have h : (fieldBundle A).pullbackPoints (boundaryInclusion (Bordism.official W)) S =
      Hom.mapPoints (boundaryHom A) (boundaryPoints S₀ S₁) := funext fun z => by
    rcases z with x | y
    · exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Sum.inl (S₀ x).2).symm
        (congrArg (fun q => q.1.1.2) (congrFun hin x))))
    · exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Sum.inr (S₁ y).2).symm
        (congrArg (fun q => q.1.1.2) (congrFun hout y))))
  rw [h]
  exact mapPoints_inv_mapPoints (boundaryHom A) _

variable {y₀ : FundamentalCycle (ClosedOrientedManifold.ofOther X)}
  {y₁ : FundamentalCycle (ClosedOrientedManifold.ofOther Y)}
  (w : (Bordism.official W).FundamentalChain y₀ y₁)

/-- For ends of even dimension, the action of a field with given boundary values is the value of the
pulled back cocycle on any fundamental chain. -/
theorem isAction_iff_of_even (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (hd : Even d)
    {A : BoundaryField W Qin Qout} {u : Circle} :
    A.IsAction (fun g => Additive.ofMul (α g)) (choiceEquiv Qin (S₀, y₀))
        (choiceEquiv Qout (S₁, y₁)) u ↔
      u = relativeAction α w (boundaryPoints S₀ S₁)
        ((CostructuredArrow.ofCore _ _).obj (fieldEquiv A)) := by
  have key : ∀ {S : ∀ w, (fieldBundle A).proj ⁻¹' {w}},
      (fieldBundle A).pullbackPoints (Bordism.official W).inEnd S = inPoints A S₀ →
      (fieldBundle A).pullbackPoints (Bordism.official W).outEnd S = outPoints A S₁ →
        relativeAction α w (boundaryPoints S₀ S₁)
            ((CostructuredArrow.ofCore _ _).obj (fieldEquiv A)) =
          chainPhase (((fieldBundle A).toPathTransport S).cochain α) w.chain :=
    fun hin hout => relativeAction_eq w hα ((CostructuredArrow.ofCore _ _).obj (fieldEquiv A))
      (mapPoints_inv_boundaryHom hin hout)
  rw [isAction_iff_exists, hd.neg_one_pow, zpow_one]
  constructor
  · rintro ⟨S, w', hin, hout, rfl⟩
    exact (chainPhase_fundamentalChain_eq w hα w' ((fieldBundle A).toPathTransport S)).trans
      (key hin hout).symm
  · rintro rfl
    obtain ⟨S, hin, hout⟩ := exists_points A S₀ S₁
    exact ⟨S, w, hin, hout, key hin hout⟩

/-- The chosen member of the class of a field is isomorphic to the field. -/
theorem isIsomorphic_out_fieldClassEquiv (A : BoundaryField W Qin Qout) :
    IsIsomorphic (fieldClassEquiv W Qin Qout (Quot.mk _ A)).out (fieldEquiv A) :=
  Quotient.exact (s := isIsomorphicSetoid _) (Quotient.out_eq (Quotient.mk _ (fieldEquiv A)))

/-- **The matrix elements agree.**  For ends of even dimension, a number is the matrix element of
the proofs between two bundles, in the trivialisations of their lines by chosen points and
fundamental cycles, exactly when it is the official matrix element between the path transports of
the bundles relative to the chosen points. -/
theorem isMatrixElement_iff [Finite G] (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (hd : Even d) {z : ℂ} :
    Canon.FiniteGauge.IsMatrixElement W (fun g => Additive.ofMul (α g)) (choiceEquiv Qin (S₀, y₀))
        (choiceEquiv Qout (S₁, y₁)) z ↔
      z = matrixElement α hα w ((official Qin).toPathTransport S₀)
        ((official Qout).toPathTransport S₁) := by
  let R : CostructuredArrow (pullbackFunctor G (boundaryInclusion (Bordism.official W)))
    (boundaryValue Qin Qout) → Circle := relativeAction α w (boundaryPoints S₀ S₁)
  have key : ∀ a : BoundaryField.Classes W Qin Qout → Circle,
      (∀ A, a (Quot.mk _ A) = R ((CostructuredArrow.ofCore _ _).obj (fieldEquiv A))) →
        ∑ᶠ q : BoundaryField.Classes W Qin Qout, (q.mass : ℂ) * (a q : ℂ) =
          matrixElement α hα w ((official Qin).toPathTransport S₀)
            ((official Qout).toPathTransport S₁) := by
    intro a ha
    rw [matrixElement_eq_bundleIntegral_ends, ← toPathTransport_boundaryPoints]
    refine (finsum_eq_of_bijective (fieldClassEquiv W Qin Qout)
      (fieldClassEquiv W Qin Qout).bijective fun q => ?_).trans (finsum_relativeAction w hα)
    induction q using Quot.inductionOn with | _ A =>
    obtain ⟨φ⟩ := isIsomorphic_out_fieldClassEquiv A
    rw [mass_eq, ha, Rat.cast_inv, Rat.cast_natCast]
    exact (congrArg₂ (fun (n : ℕ) (z : Circle) => (n : ℂ)⁻¹ * (z : ℂ))
      (Nat.card_congr φ.conjAut.toEquiv)
      (relativeAction_eq_of_iso w hα ((CostructuredArrow.ofCore _ _).mapIso φ))).symm
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact key a fun A => (isAction_iff_of_even w hα hd).1 (ha A)
  · rintro rfl
    have h : ∀ A, R ((CostructuredArrow.ofCore _ _).obj
        (fieldClassEquiv W Qin Qout (Quot.mk _ A)).out) =
          R ((CostructuredArrow.ofCore _ _).obj (fieldEquiv A)) := fun A => by
      obtain ⟨φ⟩ := isIsomorphic_out_fieldClassEquiv A
      exact relativeAction_eq_of_iso w hα ((CostructuredArrow.ofCore _ _).mapIso φ)
    exact ⟨fun q => R ((CostructuredArrow.ofCore _ _).obj (fieldClassEquiv W Qin Qout q).out),
      fun A => (isAction_iff_of_even w hα hd).2 (h A), (key _ h).symm⟩

end Fields

end Published2.Links.FiniteGauge
