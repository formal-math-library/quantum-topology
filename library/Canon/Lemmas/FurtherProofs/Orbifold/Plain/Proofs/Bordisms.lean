/-
Bordisms between closed three-manifolds as bordisms between orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Proofs.FloerSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Regular

/-!
# Bordisms between closed three-manifolds as bordisms between orbifolds

A bordism between closed three-manifolds with data of their instanton homology is a bordism of
orbifolds.  The numbers of solutions on it are the same.

## Main definition

* `FurtherProofs.Orbifold.plainBordism X`: the bordism `X` over orbifolds.

## Main result

* `FurtherProofs.Orbifold.exists_isCount_plainBordism`: **the numbers of solutions.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold
open FurtherProofs.InstantonKnot (officialSigns)

noncomputable section

namespace FurtherProofs.Orbifold

section Plain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
  {S : InstantonKnot.MetricFrame I M n}

attribute [local instance] plainSpace

/-- Sets which are open and closed in the strata of a manifold are open and closed. -/
private theorem isClopen_of_isClopenOnStrata {U : Set M} (hU : IsClopenOnStrata I U) :
    IsClopen U := by
  have h1 (x : M) : ∀ᶠ y in 𝓝 x, (y ∈ U ↔ x ∈ U) := by
    obtain ⟨W, s, h1, h2, -, h4⟩ := hU x
    filter_upwards [h2.isOpen.mem_nhds h1] with y hy using h4 y hy fun _ _ => rfl
  exact ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => (h1 x).mono fun y hy => mt hy.1 hx),
    isOpen_iff_mem_nhds.2 fun x hx => (h1 x).mono fun y hy => hy.2 hx⟩

private theorem isProduct_plainFrame [I.Boundaryless] {t : M → ℝ} {N : Set M} {J : Set ℝ}
    (h : (S.stretch 1).IsProduct t N J) : ((plainFrame S).stretch 1).IsProduct t N J :=
  ⟨h.isOpen, h.contMDiffOn, h.exists_ne_zero, h.isOpen_times, h.ordConnected, h.mapsTo,
    h.isCompact_inter⟩

end Plain

attribute [local instance] plainSpace

variable {ι κ : Type} {A : ι → InstantonKnot.FloerSlice} {A' : κ → InstantonKnot.FloerSlice}

/-- **A bordism between closed three-manifolds** as a bordism between orbifolds. -/
def plainBordism (X : InstantonKnot.Bordism A A') :
    Bordism (fun i => plainFloer (A i)) fun k => plainFloer (A' k) where
  Space := X.Space
  hasIndexStep := IsLocallyDouble.hasIndexStep fun y => ⟨univ, Filter.univ_mem, fun u _ => by
    refine (encard_le_encard (t := {u}) fun z hz => hz.2).trans ?_
    rw [encard_singleton]
    exact one_le_two⟩
  frame := plainFrame X.frame
  bundle := plainQuaternions X.bundle
  incoming := X.incoming
  outgoing := X.outgoing
  source_incoming := X.source_incoming
  source_outgoing := X.source_outgoing
  agreesAlong_incoming i := (isPlain_plainBundle _).agreesAlong
    (isPlain_plainSlice (N := (A i).datum)).cylinder (X.agreesAlong_incoming i)
  agreesAlong_outgoing k := (isPlain_plainBundle _).agreesAlong
    (isPlain_plainSlice (N := (A' k).datum)).cylinder (X.agreesAlong_outgoing k)
  isClosed_incoming := X.isClosed_incoming
  isClosed_outgoing := X.isClosed_outgoing
  disjoint := X.disjoint
  isCompact := X.isCompact
  exists_mem_target U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, h⟩ := X.exists_mem_target x
    exact ⟨y, (isClopen_of_isClopenOnStrata hU).connectedComponent_subset hx hy, h⟩

private theorem plainSlice_slice (e : ι ⊕ κ) : plainSlice (InstantonKnot.Bordism.slice A A' e) =
    Bordism.slice (fun i => plainFloer (A i)) (fun k => plainFloer (A' k)) e := by
  rcases e with i | k <;> rfl

variable {X : InstantonKnot.Bordism A A'} (m : X.Model)

private theorem isPlain_bundle :
    (plainQuaternions m.bundle).toMetricBundle.IsPlain m.bundle.toMetricBundle :=
  isPlain_plainBundle m.bundle.toMetricBundle

private theorem agreesAlong_bundle : (plainQuaternions X.bundle).AgreesAlong
    (plainQuaternions m.bundle).toMetricBundle (.refl X.Space) :=
  (isPlain_bundle m).agreesAlong (isPlain_plainBundle X.bundle.toMetricBundle) m.agreesAlong

/-- The ends with the metric and the connection. -/
private def plainEnds : (plainQuaternions m.bundle).Ends
    (Bordism.slice (fun i => plainFloer (A i)) fun k => plainFloer (A' k))
      (Bordism.endSign ι κ) :=
  (isPlain_bundle m).ends m.ends plainSlice_slice

private theorem isPlain_plainEnds : (plainEnds m).IsPlain m.ends :=
  MetricBundle.IsPlain.isPlain_ends _ _ _

/-- A metric and a connection which are products on the ends. -/
private def plainModel : (plainBordism X).Model where
  frame := plainFrame (M := X.Space) m.frame
  bundle := plainQuaternions (M := X.Space) m.bundle
  agreesAlong := agreesAlong_bundle m
  ends := plainEnds m
  exists_incoming := m.exists_incoming
  exists_outgoing := m.exists_outgoing

variable {m} {P : InstantonKnot.Family m.bundle Unit} (hP : ∀ l, P.metric l = 1)
include hP

private theorem isSlicedAfter_family {R R' : ℝ} (h : P.IsSlicedAfter m.ends R R') :
    ((isPlain_bundle m).family P).IsSlicedAfter (plainEnds m) R R' := by
  have hF := isPlain_bundle m
  intro l
  obtain ⟨η, Ω, t, N', J', h1, h2, h3⟩ := h l
  have h4 := h1.toIsProductSystem
  rw [hP] at h4
  refine ⟨η, Ω, t, N', J', ⟨⟨h4.isOpen, fun k => isProduct_plainFrame (h4.isProduct k),
    h4.mem_or_exists_mem, h4.eq_of_mem, h4.exists_inter_eq, h4.isPreconnected⟩, fun _ => rfl,
      h1.mem, fun e => ?_⟩, ⟨fun hA => h2.eq_zero (hF.isConnection_iff.1 hA), fun k A B x hA hB =>
        h2.eq_of_slice k (hF.isConnection_iff.1 hA) (hF.isConnection_iff.1 hB)⟩,
          ⟨fun {A x} hA hx => ?_, fun k A B x hA hB hx hAB => ?_⟩⟩
  · rcases e with i | k
    exacts [h1.exists_eq (.inl i), h1.exists_eq (.inr k)]
  · exact (congrFun ((hF.isPlain_family hP (C := fun _ _ => ())).term_eq l hA) x).trans
      (h3.eq_zero (hF.isConnection_iff.1 hA) hx)
  · have h5 {A} (hA) := congrFun ((hF.isPlain_family hP (C := fun _ _ => ())).term_eq (A := A) l hA)
    exact (h5 hA x).trans ((h3.eq_of_slice k (hF.isConnection_iff.1 hA) (hF.isConnection_iff.1 hB)
      hx hAB).trans (h5 hB x).symm)

omit hP in
/-- **The numbers of solutions** on a bordism between closed three-manifolds are the same over
orbifolds. -/
theorem exists_isCount_plainBordism {r : ι → ℕ} {r' : κ → ℕ} {c₀ : InstantonKnot.Entries A A'}
    (h : InstantonKnot.Bordism.IsCount officialSigns X r r' c₀) :
    ∃ c, (plainBordism X).IsCount r r' c ∧ ∀ x y, (c x y : ℂ) =
      c₀ (fun i => plainGenerator (A i) (x i)) fun k => plainGenerator (A' k) (y k) := by
  obtain ⟨hr, hr', m, P, o, hP, ⟨R, hR, hs⟩, hreg, hco, rfl⟩ := h
  have hF := isPlain_bundle m
  have hW := isPlain_plainEnds m
  have hQ := hF.isPlain_family (fun _ => hP) (C := fun _ _ => ())
  refine ⟨_, ⟨hr, hr', plainModel m, hF.family P, hW.signs hF hQ o, rfl,
    ⟨R, hR, isSlicedAfter_family (fun _ => hP) hs⟩,
      hF.isRegularOver_family plainSlice_slice (fun _ => hP) hreg, ?_, rfl⟩, fun x y => ?_⟩
  · exact (congrArg₂ (fun d o₁ => QuaternionBundle.Ends.IsCoherent (plainEnds m) _ d o₁ _ _)
      (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
        (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mpr (hW.isCoherent_signs hF hQ hco)
  · have h0 : (fun e => (hW.classes e).symm (Bordism.limits x y e)) = InstantonKnot.Bordism.limits
        (fun i => plainGenerator (A i) (x i)) fun k => plainGenerator (A' k) (y k) :=
      funext (Sum.rec (fun i => ((A i).classEquiv.symm_apply_apply _).symm)
        fun k => ((A' k).classEquiv.symm_apply_apply _).symm)
    have key (z) (hz : z = InstantonKnot.Bordism.limits (fun i => plainGenerator (A i) (x i))
        fun k => plainGenerator (A' k) (y k)) (K) (hK : K = m.ends.withLimits z) :
        (((P.problem fun _ _ => ()).number {w | w.2 ∈ K ∧ w.1 ∈ univ} (o z).sgn : ℤ) : ℂ) =
          InstantonKnot.Bordism.entries o (P.problem fun _ _ => ()) univ
            (fun i => plainGenerator (A i) (x i)) fun k => plainGenerator (A' k) (y k) := by
      subst hz hK
      rfl
    exact (congrArg (Int.cast (R := ℂ)) (hQ.number_signs hF hQ _ fun _ hw => hw.1)).trans
      (key _ h0 _ (hW.withLimits_eq hF _))

end FurtherProofs.Orbifold
