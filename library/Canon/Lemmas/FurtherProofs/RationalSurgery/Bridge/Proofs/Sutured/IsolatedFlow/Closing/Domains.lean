/-
An isolated state of a side flow of a knot exterior gives an isolated generator of the diagram of
its completion.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Corners
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift
import Mathlib.Topology.Separation.Connected

/-!
# Domains of a completed side flow

A generator of the diagram read on the middle surface is a state: the lines of the collar over its
points.  The domain of a class of discs, taken below, is a domain of the side flow when it vanishes
at the two basepoints, and if it vanishes under the regular points its index is zero.  So an
isolated state gives a generator with no non-negative domain of index one from it or to it which
vanishes at both basepoints.

## Main results

* `Canon.Sutured.FilledFlow.Reading.isState_stateOf`, `exists_stateOf_eq`
* `Canon.Sutured.FilledFlow.Reading.isDomain_back`
* `Canon.Sutured.FilledFlow.Reading.exists_generator_of_isolated`
-/

noncomputable section

open Set Filter Function Module HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.Canon.Sutured.FilledFlow.Reading

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
  {D : PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)

/-- The connected components of the connecting orbits are the lines over single crossings. -/
theorem connectedComponentIn_connection (hh : Continuous h) {i j : Fin F.size} {p : M.carrier}
    (hp : p ∈ F.connection i j) :
    connectedComponentIn (F.connection i j) p =
      {q ∈ range G.middle.collar | R.back q = R.back p} := by
  have hsub := G.connection_subset_range hh i j
  refine Subset.antisymm (fun q hq => ?_) ?_
  · have hmem := (connectedComponentIn_subset (F.connection i j) p)
    refine ⟨hsub (hmem hq), ?_⟩
    have hconn : IsPreconnected (R.back '' connectedComponentIn (F.connection i j) p) :=
      isPreconnected_connectedComponentIn.image _ fun u hu =>
        (R.continuousAt_back (hsub (hmem hu))).continuousWithinAt
    have hfin : (R.back '' connectedComponentIn (F.connection i j) p).Finite := by
      refine (finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses).subset ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hb, ht⟩ := (G.mem_connection_iff hh).1 (hmem hu)
      exact ⟨mem_iUnion.2 ⟨R.lowIndex.symm i, (R.back_mem_lower_iff (hsub (hmem hu)) _).2
          (by rwa [Equiv.apply_symm_apply])⟩,
        mem_iUnion.2 ⟨R.highIndex.symm j, (R.back_mem_upper_iff (hsub (hmem hu)) _).2
          (by rwa [Equiv.apply_symm_apply])⟩⟩
    by_contra hne
    exact hfin.not_infinite (hconn.infinite_of_nontrivial
      ⟨_, mem_image_of_mem _ hq, _, mem_image_of_mem _ (mem_connectedComponentIn hp), hne⟩)
  · have hline : {q ∈ range G.middle.collar | R.back q = R.back p} =
        range fun u => G.middle.collar (R.foot (R.back p), u) := by
      refine Subset.antisymm (fun q ⟨hq, he⟩ => ⟨_, he ▸ R.collar_back hq⟩) ?_
      rintro _ ⟨u, rfl⟩
      exact ⟨mem_range_self _, R.back_collar _ u⟩
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨hsub hp, rfl⟩ fun q ⟨hq, he⟩ => ?_
    · rw [hline]
      exact isPreconnected_range (G.middle.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id))
    · obtain ⟨hb, ht⟩ := (G.mem_connection_iff hh).1 hp
      refine (G.mem_connection_iff hh).2 ⟨?_, ?_⟩
      · rw [← R.lowIndex.apply_symm_apply i] at hb ⊢
        rwa [← R.back_mem_lower_iff hq, he, R.back_mem_lower_iff (hsub hp)]
      · rw [← R.highIndex.apply_symm_apply j] at ht ⊢
        rwa [← R.back_mem_upper_iff hq, he, R.back_mem_upper_iff (hsub hp)]

/-- The state of a generator: the lines over its points. -/
def stateOf (t : D.Generator) : Set M.carrier :=
  {q ∈ range G.middle.collar | R.back q ∈ SymmetricProductSpace.points t.1}

/-- The state of a generator is a state. -/
theorem isState_stateOf (hh : Continuous h) (t : D.Generator) : F.IsState (R.stateOf t) := by
  obtain ⟨⟨P, hP, hPt⟩, P', hP', hPt'⟩ := t.2
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P P').1 (hPt.trans hPt'.symm)
  set p : Fin F.size → M.carrier := fun i => G.middle.collar (R.foot (P (R.lowIndex.symm i)), 0)
  have hp : ∀ i, p i ∈ F.connection i
      (R.highIndex (τ.symm (R.lowIndex.symm i))) := fun i => by
    refine (G.mem_connection_iff hh).2 ⟨?_, ?_⟩
    · conv => enter [3, 1]; rw [← R.lowIndex.apply_symm_apply i]
      exact (R.back_mem_lower_iff (mem_range_self _) _).1
        (by rw [R.back_collar]; exact hP _)
    · exact (R.back_mem_upper_iff (mem_range_self _) _).1 (by
        rw [R.back_collar]
        have := hP' (τ.symm (R.lowIndex.symm i))
        simpa only [hτ, Function.comp_apply, Equiv.apply_symm_apply] using this)
  refine ⟨R.lowIndex.symm.trans (τ.symm.trans R.highIndex), p, hp, ?_⟩
  ext q
  simp only [stateOf, mem_ofPred_eq, mem_iUnion, Equiv.trans_apply,
    R.connectedComponentIn_connection hh (hp _), ← hPt, SymmetricProductSpace.mem_points_mk, p,
    R.back_collar]
  exact ⟨fun ⟨hq, k, hk⟩ => ⟨R.lowIndex k, hq, by rw [Equiv.symm_apply_apply]; exact hk.symm⟩,
    fun ⟨i, hq, hi⟩ => ⟨hq, _, hi.symm⟩⟩

/-- Every state is that of a generator. -/
theorem exists_stateOf_eq (hh : Continuous h) {x : Set M.carrier} (hx : F.IsState x) :
    ∃ t : D.Generator, R.stateOf t = x := by
  obtain ⟨σ, p, hp, rfl⟩ := hx
  set P : Fin D.d → D.Surface := fun a => R.back (p (R.lowIndex a))
  set τ : Equiv.Perm (Fin D.d) := R.lowIndex.trans (σ.trans R.highIndex.symm)
  have hlo : ∀ a, P a ∈ range (D.lower a) := fun a =>
    (R.back_mem_lower_iff (G.connection_subset_range hh _ _ (hp _)) _).2
      ((G.mem_connection_iff hh).1 (hp _)).1
  have hup : ∀ b, P (τ.symm b) ∈ range (D.upper b) := fun b => by
    refine (R.back_mem_upper_iff (G.connection_subset_range hh _ _ (hp _)) _).2 ?_
    have := ((G.mem_connection_iff hh).1 (hp (R.lowIndex (τ.symm b)))).2
    rwa [show σ (R.lowIndex (τ.symm b)) = R.highIndex b by simp [τ]] at this
  refine ⟨⟨SymmetricProductSpace.mk P, ⟨P, hlo, rfl⟩, ⟨P ∘ τ.symm, hup,
    ((SymmetricProductSpace.mk_eq_mk_iff P _).2 ⟨τ.symm, rfl⟩).symm⟩⟩, ?_⟩
  ext q
  simp only [stateOf, mem_ofPred_eq, mem_iUnion, R.connectedComponentIn_connection hh (hp _),
    SymmetricProductSpace.mem_points_mk, P]
  exact ⟨fun ⟨hq, a, ha⟩ => ⟨_, hq, ha.symm⟩,
    fun ⟨i, hq, hi⟩ => ⟨hq, R.lowIndex.symm i, by rw [Equiv.apply_symm_apply]; exact hi.symm⟩⟩

open Classical in
/-- A generator passes through a point at most once. -/
theorem count_points (t : D.Generator) (P : D.Surface) :
    ((SymmetricProductSpace.points t.1).count P : ℤ) =
      if P ∈ SymmetricProductSpace.points t.1 then 1 else 0 := by
  obtain ⟨Q, hQ, hQt⟩ := t.2.1
  have hnd : (SymmetricProductSpace.points t.1).Nodup := by
    rw [← hQt, SymmetricProductSpace.points_mk, Multiset.coe_nodup, List.nodup_ofFn]
    intro a b hab
    by_contra hne
    exact disjoint_left.1 (D.lower_disjoint hne) (hQ a) (hab ▸ hQ b)
  split_ifs with hP
  · simp [Multiset.count_eq_one_of_mem hnd hP]
  · simp [Multiset.count_eq_zero.2 hP]

variable {T : Knot.Tube K} {r : ℝ} (he : IsExteriorSide T r h s)

include he

/-- **The domain of a class that vanishes at the basepoints is a domain of the side flow**, taken
below. -/
theorem isDomain_back {t t' : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (t : SymmetricProductSpace D.Surface D.d) t'}
    {f : D.Surface → ℤ} (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hw : ∀ m, f (D.w m) = 0) (hz : ∀ m, f (z m) = 0) :
    F.IsDomain (R.stateOf t) (R.stateOf t') fun q => f (R.back q) := by
  classical
  have hh := he.contMDiff_height.continuous
  have hev : ∀ P ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ᶠ Q in 𝓝 P, f Q = f P :=
    fun P hP => hf.eventually_eq D.isCurveFamily_lower D.isCurveFamily_upper hP
  refine ⟨fun q hq => ?_, fun q hq hs => ?_, fun i j p hp => ?_⟩
  · obtain ⟨-, hr, ho⟩ := (R.mem_regular_iff hh).1 hq
    exact nhdsWithin_le_nhds ((R.continuousAt_back hr).eventually (hev _ ho))
  · obtain ⟨hr, ho⟩ := R.back_mem_offCurves_of_outside he hq.le hs
    have h0 := R.apply_back_eq_zero he hev hw hz hq.le hs
    filter_upwards [nhdsWithin_le_nhds ((R.continuousAt_back hr).eventually (hev _ ho))] with u hu
    exact hu.trans h0
  · have hreg : ∀ P ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
        ∀ P' ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ P,
          f P' = f P := fun P hP P' hP' =>
      hf.eq_of_mem_connectedComponentIn
        (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
        (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed) hP hP'
    obtain ⟨e, he, hpe, he0, hb, hfield, v, hv, hsum⟩ := R.exists_corner hh hreg
      (hf.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses) hp
    refine ⟨e, he, hpe, he0, hb, hfield, v, hv, hsum.trans ?_⟩
    have hpr := G.connection_subset_range hh i j hp
    simp only [count_points, stateOf, mem_ofPred_eq, hpr, true_and]

/-- A class of index one does not have a domain that vanishes at the basepoints and under all
regular points. -/
theorem not_eq_zero_of_isMaslovIndex_one {t t' : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (t : SymmetricProductSpace D.Surface D.d) t'}
    {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hw : ∀ m, f (D.w m) = 0) (hz : ∀ m, f (z m) = 0) :
    ¬ ∀ q ∈ F.regular, f (R.back q) = 0 := by
  intro h0
  have hzero := R.eqOn_zero he
    (fun P hP => hf.eventually_eq D.isCurveFamily_lower D.isCurveFamily_upper hP) hw hz h0
  have h1 := D.maslovIndex_eq_measures t t' hμ hf
  have hR : ∀ S : Set D.Surface, regionValue (0 : D.Surface → ℤ) S = 0 := fun S => by
    simp [regionValue]
  have hP : ∀ P, pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (0 : D.Surface → ℤ) P = 0 :=
    fun P => by simp [pointMeasureAt]
  rw [eulerMeasure_congr hzero, pointMeasure_congr hzero, pointMeasure_congr hzero] at h1
  simp [eulerMeasure, pointMeasure, hR, funext hP] at h1

/-- **An isolated state gives an isolated generator.**  It is the tuple of the feet of the state,
and no non-negative domain of index one from it or to it vanishes at both basepoints. -/
theorem exists_generator_of_isolated {x : Set M.carrier} (hx : F.IsIsolated x) :
    ∃ x₀ : D.Generator,
      (∀ (y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x₀ : SymmetricProductSpace D.Surface D.d) y)
        (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
        (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0) ∧
      (∀ (y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (y : SymmetricProductSpace D.Surface D.d) x₀)
        (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
        (∀ m, f (D.w m) = 0) → ¬ ∀ m, f (z m) = 0) ∧
      ∀ p, p ∈ SymmetricProductSpace.points x₀.1 ↔ G.middle.collar (R.foot p, 0) ∈ x := by
  have hh := he.contMDiff_height.continuous
  obtain ⟨x₀, rfl⟩ := R.exists_stateOf_eq hh hx.1
  refine ⟨x₀, fun y φ f hμ hf hpos hw hz => ?_, fun y φ f hμ hf hpos hw hz => ?_, fun p => ?_⟩
  · refine R.not_eq_zero_of_isMaslovIndex_one he hμ hf hw hz (hx.2 _ _
      (R.isState_stateOf hh y) (.inl (R.isDomain_back he hf hw hz)) fun q hq => ?_)
    exact hpos _ ((R.mem_regular_iff hh).1 hq).2.2
  · refine R.not_eq_zero_of_isMaslovIndex_one he hμ hf hw hz (hx.2 _ _
      (R.isState_stateOf hh y) (.inr (R.isDomain_back he hf hw hz)) fun q hq => ?_)
    exact hpos _ ((R.mem_regular_iff hh).1 hq).2.2
  · simp [stateOf]

end FurtherProofs.RationalSurgery.Canon.Sutured.FilledFlow.Reading

end
