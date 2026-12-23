/-
Coherent orientations and freeness of the twisted chain group.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.TransportTrans
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Generators
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.GaugeAnalysis.TwistedChain

/-!
# The twisted chain group is free on the critical points of the quotient

As the enlarged gauge group acts freely, two critical connections of one point of the quotient are
joined by one isomorphism only, read on the charts.  So a framing is carried to a well defined
orientation of each representative, and one framing on one representative of each class orients
all of them coherently: the chain group is the free abelian group on the classes, each with
generators of the two orientations.  For the trivial group of classes and no perturbation every
hypothesis but the existence of framings is proved.

## Main results

* `GaugeAnalysis.TwistedOrientation.exists_equiv_chain_of_free`: the chain group is free on classes.
* `GaugeAnalysis.TwistedOrientation.exists_equiv_chain_bot`: the case of determinant one.
-/

open scoped Manifold
open Set
open InstantonWeb FarTopology.Excision GaugeAnalysis.BifoldConnection
open SingularInstanton (Border IsLinearOn relSign)

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}

/-- **The chain group is free on the classes of critical points**, each class giving the two
generators of its orientations, when the operators of the critical points are linear and commute
with the isomorphisms, the isomorphisms form a groupoid and every critical point has a framing. -/
theorem exists_equiv_chain_of_free
    (hlin : ∀ c : a.CriticalPoint,
      IsLinearOn (endOperator a.field a.perturbation c.1.spin c.1.form)
        (orientingSections c.1.bundle) (orientingSections c.1.bundle))
    (hcov : ∀ (c c' : a.CriticalPoint) (τ : FrameZeroForm a.atlas), IsTwistedIso φ c.1 c'.1 τ →
      ∀ u ∈ orientingSections c.1.bundle,
        endOperator a.field a.perturbation c'.1.spin c'.1.form (conjugateBy τ u) =
          conjugateBy τ (endOperator a.field a.perturbation c.1.spin c.1.form u))
    (hdiv : ∀ (c c' c'' : a.CriticalPoint) (τ τ' : FrameZeroForm a.atlas),
      IsTwistedIso φ c.1 c'.1 τ → IsTwistedIso φ c.1 c''.1 τ' →
        IsTwistedIso φ c'.1 c''.1 fun i x => τ' i x * star (τ i x))
    (hframe : ∀ c : a.CriticalPoint, ∃ p : a.OrientedPoint, p.point = c) :
    ∃ e : a.Chain ≃+ (Quotient (classSetoid a) →₀ ℤ), ∀ p, ∃ σ : ℤˣ,
      e (SignedQuotient.point _ p) =
        Finsupp.single (Quotient.mk (classSetoid a) p.point) (σ : ℤ) := by
  have hsymm : ∀ {c c' : a.CriticalPoint} {τ : FrameZeroForm a.atlas},
      IsTwistedIso φ c.1 c'.1 τ → IsTwistedIso φ c'.1 c.1 fun i x => star (τ i x) :=
    fun {c c' τ} h => by simpa only [one_mul] using hdiv c c' c τ _ h (isTwistedIso_one c.1)
  have htrans : ∀ {c c' c'' : a.CriticalPoint} {τ τ' : FrameZeroForm a.atlas},
      IsTwistedIso φ c.1 c'.1 τ → IsTwistedIso φ c'.1 c''.1 τ' →
        IsTwistedIso φ c.1 c''.1 fun i x => τ' i x * τ i x :=
    fun {c c' c'' τ τ'} h h' => by
      simpa only [star_star] using hdiv c' c c'' _ τ' (hsymm h) h'
  have hjoin : ∀ c c' : a.CriticalPoint,
      Quotient.mk (classSetoid a) c = Quotient.mk (classSetoid a) c' →
        ∃ τ, IsTwistedIso φ c.1 c'.1 τ := fun c c' h => by
    have h' : Relation.EqvGen (fun c c' : a.CriticalPoint => ∃ τ, IsTwistedIso φ c.1 c'.1 τ) c c' :=
      Quotient.exact h
    induction h' with
    | rel x y hxy => exact hxy
    | refl x => exact ⟨_, isTwistedIso_one x.1⟩
    | symm x y hxy ih => exact ⟨_, hsymm (ih (Quotient.sound hxy)).choose_spec⟩
    | trans x y z hxy hyz ih ih' =>
      exact ⟨_, htrans (ih (Quotient.sound hxy)).choose_spec (ih' (Quotient.sound hyz)).choose_spec⟩
  have hcarry : ∀ (c c' : a.CriticalPoint) (τ : FrameZeroForm a.atlas),
      IsTwistedIso φ c.1 c'.1 τ → ∀ f g : Border (PairPaths a.atlas) (PairPaths a.atlas),
      f.IsFraming (endOperator a.field a.perturbation c.1.spin c.1.form)
        (orientingSections c.1.bundle) (orientingSections c.1.bundle) (pointEvaluations a.atlas) →
      g.IsFraming (endOperator a.field a.perturbation c.1.spin c.1.form)
        (orientingSections c.1.bundle) (orientingSections c.1.bundle) (pointEvaluations a.atlas) →
      _ := fun c c' τ h f g hf hg =>
    relSign_transport_conjugateBy (D' := endOperator a.field a.perturbation c'.1.spin c'.1.form)
      h.1 (hlin c) (hlin c') (hcov c c' τ h) (hcov c' c _ (hsymm h)) hf hg
  choose fr hfr using hframe
  let rep : a.OrientedPoint → a.OrientedPoint := fun p =>
    fr (Quotient.mk (classSetoid a) p.point).out
  have hrep : ∀ p, ∃ τ, IsTwistedIso φ p.connection (rep p).connection τ := fun p =>
    hjoin p.point (rep p).point (by rw [hfr, Quotient.out_eq])
  choose σ hσ using hrep
  let S : a.OrientedPoint → a.OrientedPoint → FrameZeroForm a.atlas → ℤ := fun p r τ =>
    relSign (endOperator a.field a.perturbation r.connection.spin r.connection.form)
      (orientingSections r.connection.bundle) (orientingSections r.connection.bundle)
      (pointEvaluations a.atlas)
      (p.framing.transport (conjugateBy τ) (conjugateBy fun i x => star (τ i x))) r.framing
  have hS : ∀ (p r : a.OrientedPoint) τ, IsTwistedIso φ p.connection r.connection τ →
      IsUnit (S p r τ) := fun p r τ h =>
    isUnit_relSign_orienting (hlin r.point)
      (hcarry p.point r.point τ h p.framing p.framing p.isFraming p.isFraming).1 r.isFraming
  have hind : ∀ (p r : a.OrientedPoint) τ τ', IsTwistedIso φ p.connection r.connection τ →
      IsTwistedIso φ p.connection r.connection τ' → S p r τ = S p r τ' := fun p r τ τ' h h' => by
    have h1 := a.actsFreely r.connection _ r.point.2 (hdiv p.point r.point r.point τ τ' h h')
    simp only [S]
    rw [transport_conjugateBy_congr p.isFraming fun i x hx => ?_]
    have e := congrArg (· * τ i x) (h1 i x hx)
    simp only [mul_assoc, (h.1.2.1 i x hx).1, mul_one, one_mul] at e
    exact e.symm
  let u : a.OrientedPoint → ℤˣ := fun p => (hS p (rep p) (σ p) (hσ p)).unit
  refine (exists_equiv_chain u (fun p q ε hpq _ => ?_) (fun c => ⟨fr c, hfr c⟩)
    (fun p q h => ?_)).elim fun e he => ⟨e, fun p => ⟨u p, he p⟩⟩
  · obtain ⟨τ, hτ, rfl⟩ := hpq
    have hr : rep p = rep q := congrArg (fun k => fr k.out)
      (Quotient.sound (Relation.EqvGen.rel _ _ ⟨τ, hτ⟩) :
        Quotient.mk (classSetoid a) p.point = Quotient.mk (classSetoid a) q.point)
    have hcomp : IsTwistedIso φ p.connection (rep q).connection fun i x => σ q i x * τ i x :=
      htrans (c := p.point) (c' := q.point) (c'' := (rep q).point) hτ (hσ q)
    have hp := hσ p
    show S p (rep p) (σ p) = _ * S q (rep q) (σ q)
    generalize hσ' : σ p = τp at hp ⊢
    rw [hr] at hp ⊢
    rw [hind p (rep q) _ _ hp hcomp]
    obtain ⟨hT, -⟩ := hcarry p.point q.point τ hτ p.framing p.framing p.isFraming p.isFraming
    obtain ⟨hTT, hsign⟩ := hcarry q.point (rep q).point (σ q) (hσ q) _ q.framing hT q.isFraming
    obtain ⟨hqT, -⟩ :=
      hcarry q.point (rep q).point (σ q) (hσ q) q.framing q.framing q.isFraming q.isFraming
    rw [← hsign]
    simp only [S]
    rw [(relSign_orienting_mul (hlin (rep q).point) hTT hqT (rep q).isFraming).1,
      transport_conjugateBy_trans]
  · obtain ⟨τ, hτ⟩ := hjoin p.point q.point h
    exact ⟨_, SignedQuotient.point_eq_zsmul (R := TwistedFloerData.SamePoint (a := a))
      ⟨τ, hτ, rfl⟩ (hS p q τ hτ)⟩

/-- **For the trivial group of classes and no perturbation the chain group is free on the
isomorphism classes of critical points**, as soon as each has a framing. -/
theorem exists_equiv_chain_bot (b : TwistedFloerData X ⊥) (hπ : b.perturbation = [])
    (hframe : ∀ c : b.CriticalPoint, ∃ p : b.OrientedPoint, p.point = c) :
    ∃ e : b.Chain ≃+ (Quotient (classSetoid b) →₀ ℤ), ∀ p, ∃ σ : ℤˣ,
      e (SignedQuotient.point _ p) =
        Finsupp.single (Quotient.mk (classSetoid b) p.point) (σ : ℤ) := by
  have hK : IsClosed X.link := by
    obtain ⟨n, e, he, -, hK⟩ := X.isSmoothLink
    exact hK ▸ isClosed_iUnion_of_finite fun i =>
      (isCompact_range (he i).isEmbedding.continuous).isClosed
  have hR : IsOpen (univ \ (X.link ∪ X.curve)) := isOpen_univ.sdiff (hK.union X.isLinkLocus.1)
  have hiso : ∀ {c c' : MarkedConnection b.atlas univ X.curve} {τ : FrameZeroForm b.atlas},
      IsTwistedIso ⊥ c c' τ → c.IsIso c' τ := fun {c c' τ} ⟨h1, h2, s, hs, h3⟩ => by
    rw [AddSubgroup.mem_bot] at hs
    subst hs
    exact ⟨h1, h2, (h3 _ hR subset_rfl).2 fun _ _ _ => rfl⟩
  have hl : ∀ (π : Perturbation b.atlas univ X.curve), π = [] →
      ∀ c : MarkedConnection b.atlas univ X.curve,
        IsLinearOn (endOperator b.field π c.spin c.form) (orientingSections c.bundle)
          (orientingSections c.bundle) := fun π h c => by
    subst h
    exact isLinearOn_endOperator_nil _ _ _
  have hc : ∀ (π : Perturbation b.atlas univ X.curve), π = [] →
      ∀ (c c' : MarkedConnection b.atlas univ X.curve) (τ : FrameZeroForm b.atlas),
        IsTwistedIso ⊥ c c' τ → ∀ u ∈ orientingSections c.bundle,
          endOperator b.field π c'.spin c'.form (conjugateBy τ u) =
            conjugateBy τ (endOperator b.field π c.spin c.form u) := fun π h c c' τ hτ u hu => by
    subst h
    exact endOperator_conjugateBy _ _ _ hτ.1 hτ.2.1 hu
  refine exists_equiv_chain_of_free (fun c => hl _ hπ c.1) (fun c c' => hc _ hπ c.1 c'.1)
    (fun c c' c'' τ τ' h h' => ?_) hframe
  obtain ⟨h1, h2, h3⟩ := isIso_trans (isIso_symm (hiso h)) (hiso h')
  exact ⟨h1, h2, 0, zero_mem _, fun N _ hN =>
    ⟨fun _ _ _ _ => rfl, fun _ => isCompatible_mono hN h3⟩⟩

end GaugeAnalysis.TwistedOrientation

end
