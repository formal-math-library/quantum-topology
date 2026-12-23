/-
Top generators of exchanges of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeDescent
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HandleSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HomotopicCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.NeckTops
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.SystemDiagrams
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.TorsionSpanning
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.TriangleSystems
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy

/-!
# Top generators of exchanges

Two handlebodies of one surface are exchanged when complete systems of them agree up to circles
exchanged for dual ones. A diagram that reads two such handlebodies has a top generator: circle by
circle the surface is sewn from a smaller one and a torus with two dual circles, until all circles
agree or a torus is left.  This holds for every property of diagrams that is kept by such handles.

## Main definitions

* `FurtherProofs.FloerNaturality.IsKeptByHandles Q`: properties of diagrams that hold for related
  families and on a torus and that are kept by handles.
* `FurtherProofs.FloerNaturality.Body.HaveDiagram Q X Y`: some diagram that reads `X` and `Y` has
  the property `Q`.

## Main results

* `FurtherProofs.FloerNaturality.IsExchangeSystem.haveDiagram`: exchanged handlebodies.
* `FurtherProofs.FloerNaturality.isKeptByHandles_hasTopClass`: top generators.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A single generator with torsion is a top generator. -/
theorem isTopGenerator_of_unique {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {z : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x : ↥(torus a ∩ torus b)} (hx : ∀ y, y = x) (ht : IsTorsionGenerator a b z x)
    (h1 : AreInOneSpinClass a b z x x) :
    IsTopGenerator a b z J (Finsupp.single (x, ⟨0, mem_Iic.2 le_rfl⟩) 1) := by
  have h0 : nonPositiveDifferential a b z J = 0 := by
    refine Finsupp.lhom_ext fun p r => ?_
    refine levelDifferential_single_of_forall_eq_zero _ p.1 p.2 r fun q => ?_
    by_contra hne
    rw [hx p.1, hx q.1, levelCount] at hne
    split_ifs at hne with hn
    · exact hne rfl
    obtain ⟨φ, hμ, h2, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
    have := ht φ 1 _ hμ ((h2.2 _).2 rfl)
    omega
  have hhom : ∀ {e : ℤ} {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2},
      IsHomogeneousTorsion a b z (fun _ => 0) e θ → ∀ p ∈ θ.support, 2 * (p.2 : ℤ) = e :=
    fun hθ p hp => (zero_add _).symm.trans (hθ p hp).2
  refine ⟨fun y y' _ _ => hx y ▸ hx y' ▸ h1, fun _ => 0, 0, fun y y' hy _ φ μ n hμ hn => ?_,
    fun p hp => ?_, ?_, ?_, fun θ' hθ' _ => ?_, fun e' θ' he' hθ' _ => ?_⟩
  · obtain rfl := hx y
    obtain rfl := hx y'
    rw [ht φ μ n hμ hn, sub_self, sub_self]
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
    exact ⟨ht, rfl⟩
  · rw [h0, LinearMap.zero_apply]
  · rw [h0, LinearMap.range_zero, Submodule.mem_bot]
    simp
  · rw [h0, LinearMap.range_zero, Submodule.mem_bot, Submodule.mem_bot, sub_eq_zero]
    have hsub : θ'.support ⊆ {(x, ⟨0, mem_Iic.2 le_rfl⟩)} := fun p hp =>
      Finset.mem_singleton.2 (Prod.ext (hx p.1) (Subtype.ext (by linarith [hhom hθ' p hp])))
    have h2 := Finsupp.support_subset_singleton.1 hsub
    have h3 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    refine (h3 (θ' (x, ⟨0, mem_Iic.2 le_rfl⟩))).imp (fun h => ?_) fun h => ?_
    · rw [h2, h, Finsupp.single_zero]
    · rw [h2, h]
  · rw [h0, LinearMap.range_zero, Submodule.mem_bot]
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun p hp => ?_)
    have := hhom hθ' p hp
    have : (p.2 : ℤ) ≤ 0 := p.2.2
    omega

section Top

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1)
include hk

/-- Related families of an admissible diagram have a top generator. -/
theorem hasTopClass_of_areEquivalentFamilies (hE : E.IsAdmissible)
    (h : AreEquivalentFamilies (E.w m) E.lower E.upper) : HasTopClass E m := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (twoFamilies E)
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ h01
  exact hasTopClass_of_isRegularPath hQ ((isSide_pair (D := twoFamilies E) h h01
    hE).exists_isTopGenerator hk h01 (by simp) (by simp) hQ)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Without periodic domains all generators are torsion generators, each in one structure with
itself. -/
theorem isTorsionGenerator_of_isPeriodicDomain (x : E.Generator)
    (hper : ∀ P : E.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet E.lower)
      (Manifold3.circleSet E.upper) (range E.w) P →
        ∀ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), P p = 0) :
    IsTorsionGenerator (range ∘ E.lower) (range ∘ E.upper) (E.w m) x ∧
      AreInOneSpinClass (range ∘ E.lower) (range ∘ E.upper) (E.w m) x x := by
  obtain ⟨φ⟩ := nonempty_discClass_self (D := twoFamilies E) (a := 0) (b := 1) x
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex E.isCurveFamily_lower
    E.isCurveFamily_upper E.crosses φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (p := E.w m)
    (fun k h => E.w_notMem m (.inl (mem_iUnion.2 ⟨k, h⟩)))
    (fun k h => E.w_notMem m (.inr (mem_iUnion.2 ⟨k, h⟩))) φ
  exact ⟨(isTorsionAt_iff_isTorsionGenerator hk m x).1
    (FloerTheory.TorsionNonvanishing.isTorsionAt_of_spanning hk (s := (∅ : Finset Empty))
      (P := fun _ _ => 0) (by simp) (by simp) fun f hf => ⟨0, fun p hp => by
        simpa using hper f hf p hp⟩), φ, μ, n, hμ, hn⟩

/-- A single generator without periodic domains is a top generator. -/
theorem hasTopClass_of_unique {x : E.Generator} (hx : ∀ y : E.Generator, y = x)
    (hper : ∀ P : E.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet E.lower)
      (Manifold3.circleSet E.upper) (range E.w) P →
        ∀ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), P p = 0) :
    HasTopClass E m := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (twoFamilies E)
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨ht, h1⟩ := isTorsionGenerator_of_isPeriodicDomain (m := m) hk x hper
  exact hasTopClass_of_isRegularPath hQ ⟨_, isTopGenerator_of_unique (x := x) hx ht h1⟩

end Top

section Bodies

variable {F : BasedSurface} {n : ℕ} {X Y : Body F}

/-- Every based surface is a closed Riemann surface with a point. -/
theorem BasedSurface.exists_reading (hF : Surface.IsOfType F n 0 0) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S) (w : S)
      (d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F), Surface.IsOfType S n 0 0 ∧ F.IsReadOn w d := by
  obtain ⟨S, _, _, _, _, _, _, _, o, d, ho, hS, hd, -⟩ :=
    FloerAnalysis.Diag.exists_generic_complexStructure hF (.ofOther F.surface.orientation)
      (finite_empty (α := F))
  exact ⟨S, ‹_›, ‹_›, ‹_›, d.symm F.point, d, hS, d.apply_symm_apply _, o, ho, hd⟩

/-- Properties of diagrams with one basepoint that hold for related families of circles and for a
single generator without periodic domains, and that one more handle with two dual circles keeps. -/
structure IsKeptByHandles (Q : ∀ E : PointedDiagram, Fin E.k → Prop) : Prop where
  /-- Related families. -/
  of_areEquivalentFamilies {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1) (hE : E.IsAdmissible)
    (h : AreEquivalentFamilies (E.w m) E.lower E.upper) : Q E m
  /-- A single generator. -/
  of_unique {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1) {x : E.Generator}
    (hx : ∀ y : E.Generator, y = x)
    (hper : ∀ P : E.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet E.lower)
      (Manifold3.circleSet E.upper) (range E.w) P →
        ∀ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), P p = 0) : Q E m
  /-- One more handle. -/
  exists_modelDiagram {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1) (hE : E.IsAdmissible)
    (h : Q E m) :
    ∃ (c : BoundaryCoordinates E.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w)),
      (modelDiagram E c hc hdis).IsAdmissible ∧ Q (modelDiagram E c hc hdis) m

/-- Complete systems of the two handlebodies, read on a Riemann surface, are an admissible diagram
with the property `Q`. -/
def Body.HaveDiagram (Q : ∀ E : PointedDiagram, Fin E.k → Prop) (X Y : Body F) : Prop :=
  ∃ (E : PointedDiagram) (m : Fin E.k) (d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F), E.k = 1 ∧
    F.IsReadOn (E.w m) d ∧ X.IsReadBy d E.lower ∧ Y.IsReadBy d E.upper ∧ E.IsAdmissible ∧ Q E m

variable {Q : ∀ E : PointedDiagram, Fin E.k → Prop} (hQ : IsKeptByHandles Q)
include hQ

/-- Two complete systems of one handlebody. -/
theorem Body.IsCompleteSystem.haveDiagram_self {b : Fin n → SimpleClosedCurve (𝓡 2) F}
    (h : X.IsCompleteSystem b) : X.HaveDiagram Q X := by
  obtain ⟨S, _, _, _, w, d, hS, hd⟩ := BasedSurface.exists_reading h.isOfType
  have := hS.compactSpace
  have := hS.connectedSpace
  have : Nonempty S := ⟨w⟩
  have hw : d.symm F.point = w := by rw [← hd.map_point, d.symm_apply_apply]
  choose c hc hcr using fun i => Sutured.Slides.exists_circle_of_curve d (b i)
  have hsys : MOV.IsSystem {w} c := hw ▸ h.isOfSystem.isSystem d.symm hc fun i => by
    rw [← hcr, ← image_comp]
    simp
  obtain ⟨c', hsys', hiso, hadm⟩ := MOV.exists_isSmoothCircleIsotopy_admissible (finite_singleton w)
    (mem_singleton w) (α := fun _ : Unit => c) (fun _ => hsys) hsys
  obtain ⟨D, hD, hD', h0, hfix, hr⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
    (isClosed_singleton (x := w)) isCompact_univ (subset_univ _) hiso
  obtain ⟨g, hg, hgd⟩ := BasedSurface.exists_isTrivial_of_diffeotopy d D hD hD' h0 fun t =>
    hfix t _ hw
  obtain ⟨τ, hτ⟩ := Transport.exists_perm_of_range_eq (σ := D 1) (D 1).injective hsys.disjoint
    hsys'.disjoint
    (by simpa only [range_comp] using hr)
  have hX := h.map g (a' := fun i => (b i).mapDiffeomorph g.toDiffeomorph) fun i =>
    ((b i).range_mapDiffeomorph _).symm
  rw [BasedSurface.Diffeo.loops_of_isTrivial hg, Subgroup.map_id] at hX
  have hE : (systemDiagram hS h.pos hsys hsys' (hadm ()).1).IsAdmissible := by
    have := (hadm ()).2.1
    rwa [← range_const (ι := Fin 1)] at this
  refine ⟨systemDiagram hS h.pos hsys hsys' (hadm ()).1, 0, d, rfl, hd,
    ⟨b, h, fun i => (hcr i).symm⟩,
    ⟨_, ⟨h.pos, h.isOfType, hX.isOfSystem.comp_equiv τ⟩, fun i => ?_⟩, hE,
    hQ.of_areEquivalentFamilies rfl hE (.single (.inl hiso))⟩
  refine ((b (τ i)).range_mapDiffeomorph _).trans (Eq.trans ?_ (congrArg (image d) (hτ i)).symm)
  rw [← hcr, ← image_comp, ← image_comp]
  exact image_congr fun x _ => hgd x

/-- On a torus, two circles that cross once. -/
theorem Body.IsCompleteSystem.haveDiagram_of_inter {a b : Fin 1 → SimpleClosedCurve (𝓡 2) F}
    (ha : X.IsCompleteSystem a) (hb : Y.IsCompleteSystem b) (hab : (a 0).IsTransverse (b 0))
    (hx : ∃ x, (a 0).range ∩ (b 0).range = {x}) : X.HaveDiagram Q Y := by
  obtain ⟨S, _, _, _, w, d, hS, hd⟩ := BasedSurface.exists_reading ha.isOfType
  have := hS.compactSpace
  have := hS.connectedSpace
  have : Nonempty S := ⟨w⟩
  have hw : d.symm F.point = w := by rw [← hd.map_point, d.symm_apply_apply]
  choose c hc hcr using fun i => Sutured.Slides.exists_circle_of_curve d (a i)
  choose c' hc' hcr' using fun i => Sutured.Slides.exists_circle_of_curve d (b i)
  have hr : ∀ i, range (c i) = d.symm '' (a i).range := fun i => by
    rw [← hcr, ← image_comp]
    simp
  have hr' : ∀ i, range (c' i) = d.symm '' (b i).range := fun i => by
    rw [← hcr', ← image_comp]
    simp
  have hsys : MOV.IsSystem {w} c := hw ▸ ha.isOfSystem.isSystem d.symm hc hr
  have hsys' : MOV.IsSystem {w} c' := hw ▸ hb.isOfSystem.isSystem d.symm hc' hr'
  have hcc : CurveFamily.Crosses c c' := MinusParity.crosses_of_isTransverse
    (C := { Surface := S }) (fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact hab) d.symm hc hr hc' hr'
  obtain ⟨x, hx⟩ := hx
  have hU : ∀ {T : Type} (s : Fin 1 → Set T), ⋃ i, s i = s 0 := fun s => iSup_unique s
  have hcon : IsPreconnected (Manifold3.circleSet c ∪ Manifold3.circleSet c')ᶜ := by
    let K : Cut F :=
      { curve := a 0
        notMem := ha.isOfSystem.2.1 0
        isConnected := hU (fun i => (a i).range) ▸ ha.isOfSystem.2.2.1
        cap := (a 0).nonempty_cutAndCap.some }
    let e : K.Dual := ⟨b 0, hb.isOfSystem.2.1 0, hab, x, hx⟩
    have h : Manifold3.circleSet c ∪ Manifold3.circleSet c' =
        d.symm '' (K.curve.range ∪ e.curve.range) := by
      rw [image_union, Manifold3.circleSet, Manifold3.circleSet, hU, hU, hr, hr']
    rw [h, ← image_compl_eq (f := d.symm) d.symm.bijective]
    exact e.isPreconnected_compl.image _ d.symm.continuous.continuousOn
  have hper : ∀ P : S → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet c)
      (Manifold3.circleSet c') (range fun _ : Fin 1 => w) P →
        ∀ p ∉ Manifold3.circleSet c ∪ Manifold3.circleSet c', P p = 0 := fun P hP p hp => by
    have hw' : w ∉ Manifold3.circleSet c ∪ Manifold3.circleSet c' := by
      rintro (h | h)
      all_goals
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exacts [disjoint_left.1 (hsys.disjoint_avoid i) hi rfl,
        disjoint_left.1 (hsys'.disjoint_avoid i) hi rfl]
    refine (hP.1 w ⟨mem_univ w, hw'⟩ p ?_).trans (hP.2.1 w ⟨0, rfl⟩)
    rw [← compl_eq_univ_sdiff]
    exact hcon.subset_connectedComponentIn hw' Subset.rfl hp
  have hE : (systemDiagram hS one_pos hsys hsys' hcc).IsAdmissible := fun P hP _ p hp =>
    hper P hP p hp.2
  refine ⟨systemDiagram hS one_pos hsys hsys' hcc, 0, d, rfl, hd, ⟨a, ha, fun i => (hcr i).symm⟩,
    ⟨b, hb, fun i => (hcr' i).symm⟩, hE, ?_⟩
  have hcx : ∀ {q : S}, q ∈ range (c 0) ∩ range (c' 0) ↔ q = d.symm x := fun {q} => by
    rw [hr, hr', ← image_inter (f := d.symm) d.symm.injective, hx, image_singleton,
      mem_singleton_iff]
  obtain ⟨h1, h2⟩ := hcx.2 (rfl : d.symm x = _)
  have hmem : SymmetricProductSpace.mk (fun _ : Fin 1 => d.symm x) ∈
      torus (range ∘ c) ∩ torus (range ∘ c') :=
    ⟨⟨_, fun k => Subsingleton.elim 0 k ▸ h1, rfl⟩, _, fun k => Subsingleton.elim 0 k ▸ h2, rfl⟩
  refine hQ.of_unique (x := ⟨_, hmem⟩) rfl (fun y => Subtype.ext ?_) fun P hP p hp => hper P hP p hp
  obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, hqp⟩ := y
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hqp
  have h3 : ∀ k : Fin 1, p k = d.symm x := fun k => hcx.1 ⟨Subsingleton.elim k 0 ▸ hp k, by
    have h4 : p k = q (σ k) := congrFun hσ k
    rw [h4]
    exact Subsingleton.elim (σ k) 0 ▸ hq (σ k)⟩
  exact congrArg SymmetricProductSpace.mk (funext h3)

/-- **Stabilisation**: one more handle with two dual circles. -/
theorem Body.HaveDiagram.add {K : Cut F} (e : K.Dual) {X Y : Body K.base}
    (h : X.HaveDiagram Q Y) : Body.HaveDiagram Q (K.addCut X) (K.addDual e Y) := by
  obtain ⟨E, m, d, hk, hd, hX, hY, hE, ht⟩ := h
  obtain ⟨c, hc, hdis, hE', ht'⟩ := hQ.exists_modelDiagram hk hE ht
  obtain ⟨d', hd', -, -, hX', hY'⟩ := exists_isReadBy_modelDiagram hc hdis e hd
  exact ⟨modelDiagram E c hc hdis, m, d', hk, hd', hX' hX, hY' hY, hE', ht'⟩

/-- **Exchanges of circles for dual ones** have a diagram with the property. -/
theorem IsExchangeSystem.haveDiagram : ∀ {n : ℕ} {F : BasedSurface} {V X Y : Body F}
    {b b' : Fin n → SimpleClosedCurve (𝓡 2) F}, IsExchangeSystem V X Y b b' → X.HaveDiagram Q Y
  | 0, _, _, _, _, _, _, h => absurd h.left.pos (lt_irrefl 0)
  | n + 1, F, V, X, Y, b, b', h => by
    by_cases hall : ∀ i, (b i).range = (b' i).range
    · obtain rfl := h.left.isOfSystem.eq_of_range_eq h.right.isOfSystem hall
      exact h.left.haveDiagram_self hQ
    · obtain ⟨j, hj⟩ := not_forall.1 hall
      have h' := h.comp_equiv (Equiv.swap 0 j)
      have hex := (h'.exchange 0).resolve_left (by simpa using hj)
      rcases n.eq_zero_or_pos with rfl | hn
      · exact h'.left.haveDiagram_of_inter hQ h'.right hex.2.1 hex.2.2
      · obtain ⟨K, e, X₀, Y₀, γ, γ', h₀, -, rfl, rfl⟩ := h'.exists_base hn hex.2.1 hex.2.2
        exact (h₀.haveDiagram).add hQ e

end Bodies

/-- **Top generators** are kept by handles. -/
theorem isKeptByHandles_hasTopClass [Fact (1 ≤ (3 : ℝ≥0∞))] : IsKeptByHandles HasTopClass where
  of_areEquivalentFamilies := hasTopClass_of_areEquivalentFamilies
  of_unique := hasTopClass_of_unique
  exists_modelDiagram hk hE h := h.exists_modelDiagram hk hE

end FurtherProofs.FloerNaturality
