/-
The chain group of twisted singular instanton homology by the orientations of determinant lines.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Free
import Canon.Lemmas.Supplements.DeterminantLine.FramingSigns
import Canon.Lemmas.FurtherProofs.Excision.FramedPoints
import Canon.Lemmas.FurtherProofs.Excision.TwistedLifts

/-!
# The chain group of twisted instanton homology and determinant lines

The critical points of the quotient by the enlarged gauge group are the critical connections up to
its isomorphisms.  The operator which orients a critical connection has a determinant line, with two
orientations.  The chain group is the sum over the critical points of the quotient of the infinite
cyclic groups whose generators are these orientations.

## Main results

* `FarTopology.Excision.TwistedFloerData.exists_equiv_quotient`: the chain group is free on the
  critical points of the quotient.
* `FarTopology.Excision.TwistedFloerData.exists_equiv_chain_orientations`: **its generators are the
  orientations of determinant lines.**
-/

open scoped Manifold
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FurtherProofs.Orbifold.Official
open SingularInstanton (IsLinearOn relSign)

noncomputable section

/-- The operator which orients a critical connection is linear on the slow paths. -/
theorem FurtherProofs.Orbifold.SlowOperators.isLinearMap_endOperator {N : SliceDatum (𝓡 3)}
    {v : N.UnitForm} {hv : v.IsSmooth} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (𝒮 : SlowOperators hv E) (A : {B // N.term.IsCritical B}) :
    IsLinearMap ℝ fun u : 𝒮.space => 𝒮.endOperator A.1 u := by
  have h (u v : 𝒮.space) := (((𝒮.eventually_realises_endOperator A).and
    (((𝒮.isSlowSpace N.solvableOperator).eventually_mem_fasterPart u.2).and
      ((𝒮.isSlowSpace N.solvableOperator).eventually_mem_fasterPart v.2))).and
        self_mem_nhdsWithin).exists
  refine ⟨fun u v => ?_, fun r u => ?_⟩
  · obtain ⟨δ, ⟨h1, h2, h3⟩, hδ⟩ := h u v
    exact (h1 hδ).isLinearMap.map_add ⟨u, h2⟩ ⟨v, h3⟩
  · obtain ⟨δ, ⟨h1, h2, -⟩, hδ⟩ := h u u
    exact (h1 hδ).isLinearMap.map_smul r ⟨u, h2⟩

namespace FarTopology.Excision

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}

/-- Isomorphisms in an enlarged gauge group can be divided. -/
theorem isTwistedIso_div {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
    {c c' c'' : MarkedConnection A univ X.curve} {τ σ : FrameZeroForm A}
    (h : IsTwistedIso φ c c' τ) (h' : IsTwistedIso φ c c'' σ) :
    IsTwistedIso φ c' c'' fun i x => σ i x * star (τ i x) := by
  obtain ⟨h1, h2, s, hs, h3⟩ := h
  obtain ⟨h1', h2', t, ht, h3'⟩ := h'
  have h4 := isBundleIso_star h1
  refine ⟨isBundleIso_trans h4 h1', carries_trans h4.1 h1'.1 (carries_symm h1.1 h1.2.1 h2) h2',
    s + t, φ.add_mem hs ht, hasObstruction_trans h4 h1' (fun N hN hNR => ?_) h3'⟩
  rw [← h3 N hN hNR]
  refine ⟨fun h => ?_, isCompatible_symm h1⟩
  simpa only [star_star] using isCompatible_symm h4 h

namespace TwistedFloerData

variable {a : TwistedFloerData X φ}

/-- The operator which orients a critical connection is linear. -/
theorem isLinearMap_endOperator [Nonempty X.Y] (c : a.CriticalPoint) :
    IsLinearMap ℝ fun u : orientingSubmodule c.1.bundle =>
      endOperator a.field a.perturbation c.1.spin c.1.form u := by
  let N := a.bundleSlice a.isConvex c.1
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm N.metric N.isOriented N.convex_domain a.perturbation
    c.1.spin N.isConnection
  have h1 := (BifoldSlice.slowOperators a.field hS).isLinearMap_endOperator
      ⟨_, (isCritical_toForm_iff _ _ _ _ hS c.1.isConnection).2 c.2⟩
  have h2 := BifoldSlice.endOperator_eq a.field hS c.1.isConnection
  exact ⟨fun u v => (congrFun h2 (u + v).1).symm.trans ((h1.map_add u v).trans
    (congrArg₂ (· + ·) (congrFun h2 u.1) (congrFun h2 v.1))), fun r u =>
      (congrFun h2 _).symm.trans ((h1.map_smul r u).trans (congrArg (r • ·) (congrFun h2 u.1)))⟩

/-- The operator which orients a critical connection is linear on the orienting sections. -/
theorem isLinearOn_endOperator [Nonempty X.Y] (c : a.CriticalPoint) :
    IsLinearOn (endOperator a.field a.perturbation c.1.spin c.1.form)
      (orientingSections c.1.bundle) (orientingSections c.1.bundle) :=
  ⟨⟨orientingSubmodule c.1.bundle, rfl, isLinearMap_endOperator c⟩, orientingSubmodule _, rfl⟩

variable (a) in
/-- **The chain group is free** on the critical points of the quotient. -/
theorem exists_equiv_quotient [Nonempty X.Y] :
    ∃ e : a.Chain ≃+ (Quotient (classSetoid a) →₀ ℤ), ∀ p, ∃ σ : ℤˣ,
      e (SignedQuotient.point _ p) =
        Finsupp.single (Quotient.mk (classSetoid a) p.point) (σ : ℤ) :=
  TwistedOrientation.exists_equiv_chain_of_free isLinearOn_endOperator
    (fun c c' _ h _ hu => (keeps_of_isTwistedIso h).pathOperator_conjugateBy a.field h.1
      a.bifold.isOriented (fun _ => c.1.isConnection) (fun _ => c'.1.isConnection)
      (fun _ => h.2.1) _ hu)
    (fun _ _ _ _ _ => isTwistedIso_div) (exists_point_eq a.isConvex)

open Supplements.DeterminantLine (IsInducedBy Line)

/-- Zero is an evaluation. -/
theorem zero_mem_pointEvaluations [Nonempty X.Y] : (fun _ => 0) ∈ pointEvaluations a.atlas := by
  obtain ⟨i, x, hx, -⟩ := a.atlas.exists_chart (Classical.arbitrary X.Y)
  exact mem_pointEvaluations_iff.2 ⟨0, i, x, 0, hx, rfl⟩

/-- Signs of the framings of a critical connection are signs of the orientations of the determinant
line. -/
theorem exists_equiv_units [Nonempty X.Y] (c : a.CriticalPoint) {u : a.OrientedPoint → ℤˣ}
    (hu : ∀ f hf g hg, relSign (endOperator a.field a.perturbation c.1.spin c.1.form)
      (orientingSections c.1.bundle) (orientingSections c.1.bundle) (pointEvaluations a.atlas)
        f g = 1 ↔ u ⟨c, f, hf⟩ = u ⟨c, g, hg⟩) :
    ∃ σ : Module.Ray ℝ (Line (isLinearMap_endOperator c) (orientingSubmodule c.1.bundle)) ≃ ℤˣ,
      ∀ f hf o, IsInducedBy f o → σ o = u ⟨c, f, hf⟩ := by
  have h1 := exists_point_eq a.isConvex c
  obtain ⟨p, rfl⟩ := h1
  have h := Supplements.DeterminantLine.exists_equiv_units (isLinearMap_endOperator p.point)
    (orientingSubmodule _) (fun q hq => TwistedOrientation.neg_mem_pointEvaluations hq)
      zero_mem_pointEvaluations p.isFraming (u := fun f => u ⟨p.point, f.1, f.2⟩)
        fun f g => hu f.1 f.2 g.1 g.2
  exact h.imp fun σ h f hf => h ⟨f, hf⟩

variable (a) in
/-- **The chain group is the sum over the critical points of the quotient of the infinite cyclic
groups on the orientations of determinant lines.** -/
theorem exists_equiv_chain_orientations [Nonempty X.Y] :
    ∃ e : a.Chain ≃+
        (Quot (fun c c' : a.CriticalPoint => ∃ τ, IsTwistedIso φ c.1 c'.1 τ) →₀ ℤ),
      ∀ c : a.CriticalPoint, ∃ σ :
        Module.Ray ℝ (Line (isLinearMap_endOperator c) (orientingSubmodule c.1.bundle)) ≃ ℤˣ,
          ∀ f hf o, IsInducedBy f o → e (SignedQuotient.point _ (⟨c, f, hf⟩ : a.OrientedPoint)) =
            Finsupp.single (Quot.mk _ c) (σ o : ℤ) := by
  have h0 := exists_equiv_quotient a
  obtain ⟨e, he⟩ := h0
  choose u hu using he
  have h1 : Equivalence fun c c' : a.CriticalPoint => ∃ τ, IsTwistedIso φ c.1 c'.1 τ :=
    ⟨fun c => ⟨_, TwistedOrientation.isTwistedIso_one c.1⟩,
      fun {c c'} ⟨_, h⟩ => ⟨_, isTwistedIso_div h (TwistedOrientation.isTwistedIso_one c.1)⟩,
      fun {c c' c''} ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, isTwistedIso_div
        (isTwistedIso_div h (TwistedOrientation.isTwistedIso_one c.1)) h'⟩⟩
  have h2 (c : a.CriticalPoint) := exists_equiv_units c (u := u) fun f hf g hg => by
    have h3 := congrArg e (TwistedOrientation.point_eq_relSign_zsmul ⟨c, f, hf⟩ ⟨c, g, hg⟩ rfl
      (isLinearOn_endOperator c))
    rw [map_zsmul, hu, hu, Finsupp.smul_single] at h3
    have h4 := Finsupp.single_injective _ h3
    exact ⟨fun h => Units.ext (h4.trans ((congrArg (· * _) h).trans (one_mul _))),
      fun h => mul_right_cancel₀ (u ⟨c, g, hg⟩).ne_zero
        (h4.symm.trans ((congrArg Units.val h).trans (one_mul _).symm))⟩
  refine ⟨e.trans (Finsupp.domCongr (Quot.congrRight fun c c' => h1.eqvGen_iff)), fun c =>
    (h2 c).imp fun σ h f hf o ho => ?_⟩
  rw [h f hf o ho]
  exact (congrArg (Finsupp.domCongr _) (hu _)).trans (Finsupp.equivMapDomain_single ..)

end TwistedFloerData

end FarTopology.Excision
