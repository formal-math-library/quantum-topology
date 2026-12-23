/-
The dimension of the vacua of a curve whose functions agree across a node.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PlumbedBound
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.SewingTensors
import Canon.Lemmas.FurtherProofs.LevelVacua.Pointed
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing.NodalBound
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing.Span
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Vacua

/-!
# Vacua near a node

For the families of functions of a nodal curve tensors spanning its coinvariants still span at
nearby values of the parameter.  So let the functions of a pointed curve on the glued surface be, by
their expansions, the functions on the curve at the node which agree across `ξ η = t`.  For small
`t` its vacua are at most as many as those of the curve at the node, summed over the labels there.

## Main results

* `LevelVacua.eventually_finrank_vacua_le_of_matched`.
* `LevelVacua.eventually_finrank_vacua_le`: the bound for plumbed curves.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT CFT.Propagation LieAlgebra ModularFunctor FarTopology.ConformalBlocks
  Filter Module

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

attribute [local instance] parameterCommRing

variable {D : LevelData}

/-- **The coinvariants of nearby smoothed curves are bounded** by those of the normalisation,
summed over the labels at the node. -/
theorem eventually_finrank_familyRelations_le {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
    (Q : InsertionData X (Option (Option ι)))
    (hx : ∀ y : X, ∃ i, Q.point (some (some i)) ∈ connectedComponent y) {r S r₀ : ℝ} (hr₀ : 0 < r₀)
    {n₀ : ℤ}
    (hE : ∀ i, ∀ k < 0, ∃ c ∈ nodalFamilies Q r S r₀,
      ∀ z j, ∀ m < n₀, (monomialAt i k j - c.1 z j).coeff m = 0)
    (hext : ∀ f ∈ nodalFunctions Q (some none) none,
      ∃ c ∈ nodalFamilies Q r S r₀, c.1 0 = otherExpansions Q f)
    [Fintype D.Label] (lab : ι → D.Label) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      Module.Finite ℂ ((⨂[ℂ] i, D.module (lab i)) ⧸
        familyRelations (fun i => D.rep (lab i)) (nodalFamilies Q r S r₀) z) ∧
      finrank ℂ ((⨂[ℂ] i, D.module (lab i)) ⧸
          familyRelations (fun i => D.rep (lab i)) (nodalFamilies Q r S r₀) z) ≤
        ∑ μ, finrank ℂ (coinvariants D Q (branchLabels D lab μ)) := by
  obtain ⟨hfin, hle⟩ := finite_and_finrank_nodal_le D Q hx lab
  obtain ⟨w, hw⟩ := exists_span_module D lab hE
  set W := tupleRelations (fun i => D.rep (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)
  set b := Module.finBasis ℂ (nodalCoinvariants D Q lab)
  choose u hu using fun i => W.mkQ_surjective (b i)
  have htop : familyRelations (fun i => D.rep (lab i)) (nodalFamilies Q r S r₀) 0 ⊔
      Submodule.span ℂ (Set.range u) = ⊤ := by
    rw [familyRelations_nodalFamilies_zero _ hext, ← Submodule.comap_map_mkQ, Submodule.map_span,
      ← Set.range_comp, show W.mkQ ∘ u = b from funext hu, b.span_eq, Submodule.comap_top]
  obtain ⟨δ, hδ0, hδ⟩ := exists_smul_mem_of_span_at
    (fun i => D.isSmoothModule_rep (lab i)) hw htop
  have hcont := (analyticAt_zero hr₀ δ).continuousAt.eventually_ne
    (show δ.1 0 ≠ 0 by rw [hδ0]; exact one_ne_zero)
  filter_upwards [hcont] with z hz
  obtain ⟨hf, hd⟩ := finite_and_finrank_quotient_le_of_span
    (familyRelations_sup_span_eq_top (fun i => D.isSmoothModule_rep (lab i)) hδ hz)
  exact ⟨hf, hd.trans hle⟩

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The vacua of a pointed curve are counted by its coinvariants at relabelled points. -/
theorem finrank_vacua_eq_coinvariants {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : PointedCurve S m) (l : S.points → D.Label) (e : κ ≃ PointIndex S m) :
    finrank ℂ (vacua D c l) =
      finrank ℂ (coinvariants D (c.insertion.reindex e) fun k => pointWeight D l (e k)) := by
  classical
  rw [finrank_vacua_eq_quotient, finrank_coinvariants_eq]
  exact (Submodule.Quotient.equiv _ _
    (PiTensorProduct.reindex ℂ (fun i => D.module (pointWeight D l i)) e.symm)
    (map_reindex_tupleRelations (fun i => D.rep (pointWeight D l i)) e
      fun d => c.insertion.mem_expansions_reindex e)).finrank_eq

/-- The vacua at the node are counted by the coinvariants with a label and its dual at the
branches. -/
theorem finrank_pi_vacua_eq (G : S.Glueing p q g S') (c : PointedCurve S m)
    (l : S'.points → D.Label) [DecidableEq (PointIndex S' m)] [Fintype D.Label] :
    finrank ℂ (∀ μ, vacua D c (G.label l μ)) =
      ∑ μ, finrank ℂ (coinvariants D (c.insertion.reindex (branchPointEquiv (m := m) G))
        (branchLabels D (pointWeight D l) μ)) := by
  have : ∀ μ, Module.Finite ℂ (vacua D c (G.label l μ)) := fun μ => finiteDimensional_vacua D c _
  refine (finrank_pi_fintype ℂ).trans (Finset.sum_congr rfl fun μ _ => ?_)
  refine (finrank_vacua_eq_coinvariants c _ (branchPointEquiv G)).trans ?_
  refine finrank_coinvariants_congr D _ fun j => ?_
  rcases j with _ | _ | i
  · exact branchWeight_none G l μ
  · exact branchWeight_some_none G l μ
  · exact branchWeight_some_some G l μ i

/-- **At most the vacua at the node.**  For small `t`, a curve on the glued surface whose
functions are those which agree across the node at `t` has at most as many vacua as the curve at
the node for all the labels there. -/
theorem eventually_finrank_vacua_le_of_matched (G : S.Glueing p q g S') (c : PointedCurve S m)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x) {r : ℝ}
    (hr : IsDiscRadius c.insertion r) (l : S'.points → D.Label) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ c' : PointedCurve S' m,
      (∀ d, d ∈ c'.insertion.expansions ↔
        ∃ f : c.complexStructure.Curve → ℂ,
          IsMatched c.insertion (Sum.inl p) (Sum.inl q) r (t : ℂ) f ∧
          ∀ i, (d i).IsExpansionAtZero
            (f ∘ (c.insertion.coord (glueingPointIndex G i)).symm)) →
      finrank ℂ (vacua D c' l) ≤ finrank ℂ (∀ μ, vacua D c (G.label l μ)) := by
  classical
  let := Fintype.ofFinite D.Label
  set Q := c.insertion.reindex (branchPointEquiv (m := m) G)
  have hx : ∀ y : c.complexStructure.Curve, ∃ i, Q.point (some (some i)) ∈ connectedComponent y :=
    fun y => let ⟨k, hk⟩ := hp y; ⟨Sum.inr k, hk⟩
  have hrQ : IsDiscRadius Q r := hr.reindex (branchPointEquiv G)
  obtain ⟨s, t₀, n₀, -, ht₀, -, hE, hext, hval⟩ := exists_nodalFamilies Q hx hrQ
  set lab := pointWeight (m := m) D l
  have hbound := eventually_finrank_familyRelations_le Q hx ht₀ hE hext lab
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by simp)
  filter_upwards [htend.eventually (hbound.and (Metric.ball_mem_nhds (0 : ℂ) ht₀)),
    self_mem_nhdsWithin] with t ⟨⟨hfin, hle⟩, ht⟩ htpos c' hc'
  have hrel : tupleRelations (fun i => D.rep (lab i)) c'.insertion.expansions =
      familyRelations (fun i => D.rep (lab i)) (nodalFamilies Q r s t₀) (t : ℂ) := by
    refine congrArg (Submodule.span ℂ) (Set.ext fun w => ?_)
    have hiff : ∀ d, (∃ F ∈ nodalFamilies Q r s t₀, F.1 (t : ℂ) = d) ↔
        d ∈ c'.insertion.expansions := fun d => by
      rw [hval _ ht (Complex.ofReal_ne_zero.2 (ne_of_gt htpos)) d, hc' d]
      exact exists_congr fun f => and_congr (isMatched_reindex_iff _ _) Iff.rfl
    constructor
    · rintro ⟨d, hd, x, v, rfl⟩
      obtain ⟨F, hF, rfl⟩ := (hiff d).2 hd
      exact ⟨F, hF, x, v, rfl⟩
    · rintro ⟨F, hF, x, v, rfl⟩
      exact ⟨_, (hiff _).1 ⟨F, hF, rfl⟩, x, v, rfl⟩
  exact ((finrank_vacua_eq_quotient c').trans_le
    ((Submodule.quotEquivOfEq _ _ hrel).finrank_eq.trans_le hle)).trans_eq
    (finrank_pi_vacua_eq G c l).symm

/-- **At most the vacua at the node**, on the plumbed curves: for small parameters the vacua of a
plumbed curve are at most those of the normalisation, summed over the labels at the node. -/
theorem eventually_finrank_vacua_le (G : S.Glueing p q g S') (c : PointedCurve S m)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (l : S'.points → D.Label) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ c' : PointedCurve S' m, PointedCurve.IsPlumbed G c t c' →
      finrank ℂ (vacua D c' l) ≤ finrank ℂ (∀ μ, vacua D c (G.label l μ)) := by
  obtain ⟨r, hr⟩ := exists_isDiscRadius c.insertion
  filter_upwards [eventually_finrank_vacua_le_of_matched G c hp hr l,
    nhdsWithin_le_nhds (eventually_lt_nhds (mul_pos hr.pos hr.pos))] with t hle htr c' hpl
  exact hle c' (mem_expansions_iff_isMatched hpl hr htr)

end LevelVacua

end
