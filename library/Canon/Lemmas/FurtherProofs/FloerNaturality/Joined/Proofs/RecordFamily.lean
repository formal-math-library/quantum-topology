/-
Regular choices from smooth families of complex structures.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.CarriedRegular
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.FamilyStructures
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.Proofs.MarkedRecord
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Precomposition
import Canon.Lemmas.FurtherNotions.JoinedChoices.Agreement
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedDiagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily

/-!
# Smooth families of records

The records of a diagram with other complex structures have its generators and are admissible with
it.  When the complex structures of a smooth family, and nearly symmetric paths over them, lead
from one record to another, and all discs of index at most one are regular on the way, then regular
choices join the ends.

## Main results

* `FurtherProofs.FloerNaturality.isAdmissibleFor_record_iff` and
  `FurtherProofs.FloerNaturality.spinGenerators_record`: admissibility and generators.
* `FurtherProofs.FloerNaturality.areJoinedByRegularChoices_record`: the ends are joined.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : BasedThreeManifold} (D : AnalyticDiagram N.orientation) (hd : 0 < D.genus + 1 - 1)

section Record

variable {Y : MarkedSurface D.Surface} (hY : Y.IsSphereFree (crossingTuples D))

/-- The record lies in the manifold as the diagram does. -/
theorem inclusion_comp_record {T : Type*} (c : T → D.Surface) :
    (record D hd Y hY).inclusion ∘ (Y.map ∘ c) = D.inclusion ∘ c :=
  funext fun t => congrArg D.inclusion (Y.map.symm_apply_apply (c t))

/-- A record is admissible when the diagram is. -/
theorem isAdmissibleFor_record_iff {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) N.carrier} :
    (record D hd Y hY).IsAdmissibleFor f s ↔ D.IsAdmissibleFor f s := by
  have hw : (record D hd Y hY).inclusion (record D hd Y hY).basepoint = D.inclusion D.basepoint :=
    congrArg D.inclusion (Y.map.symm_apply_apply D.basepoint)
  have hl : (fun i => (record D hd Y hY).inclusion ∘ (record D hd Y hY).lower i) =
      fun i => D.inclusion ∘ D.lower i := funext fun i => inclusion_comp_record D hd hY _
  have hu : (fun i => (record D hd Y hY).inclusion ∘ (record D hd Y hY).upper i) =
      fun i => D.inclusion ∘ D.upper i := funext fun i => inclusion_comp_record D hd hY _
  unfold AnalyticDiagram.IsAdmissibleFor
  rw [hw, hl, hu]

/-- The generators of a `Spin^c` structure on a record are those of the diagram. -/
theorem spinGenerators_record (s : Manifold.VectorFieldClass (𝓡 3) N.carrier) :
    (record D hd Y hY).spinGenerators s =
      markedGenerator (AnalyticBridge.pointed D hd) Y '' D.spinGenerators s := by
  have hw : (record D hd Y hY).inclusion (record D hd Y hY).basepoint = D.inclusion D.basepoint :=
    congrArg D.inclusion (Y.map.symm_apply_apply D.basepoint)
  have hl : (fun i => (record D hd Y hY).inclusion ∘ (record D hd Y hY).lower i) =
      fun i => D.inclusion ∘ D.lower i := funext fun i => inclusion_comp_record D hd hY _
  have hu : (fun i => (record D hd Y hY).inclusion ∘ (record D hd Y hY).upper i) =
      fun i => D.inclusion ∘ D.upper i := funext fun i => inclusion_comp_record D hd hY _
  ext y
  unfold AnalyticDiagram.spinGenerators
  rw [hw, hl, hu]
  constructor
  · rintro ⟨q, hq, hs⟩
    obtain ⟨p, rfl⟩ : ∃ p : Fin (D.genus + 1 - 1) → D.Surface, q = Y.map ∘ p :=
      ⟨Y.map.symm ∘ q, funext fun i => (Y.map.apply_symm_apply (q i)).symm⟩
    rw [inclusion_comp_record] at hs
    obtain ⟨x, rfl⟩ := (markedGenerator (AnalyticBridge.pointed D hd) Y).surjective y
    exact ⟨x, ⟨p, (symmetricHomeomorph Y.map).injective ((symmetricMap_mk Y.map p).trans hq), hs⟩,
      rfl⟩
  · rintro ⟨x, ⟨p, hpx, hs⟩, rfl⟩
    exact ⟨Y.map ∘ p, (symmetricMap_mk Y.map p).symm.trans
      (congrArg (symmetricHomeomorph Y.map) hpx), by rwa [inclusion_comp_record]⟩

end Record

/-- The identities from a marked surface to the members of a smooth family are a smooth family. -/
theorem isSurfaceFamily_between {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {c : ℝ → MarkedSurface S} (hc : IsSurfaceFamily univ fun t => (c t).map)
    (X : MarkedSurface S) : IsSurfaceFamily univ fun t => X.between (c t) :=
  hc.precomp (ψ := fun _ => X.map.symm)
    (X.map.symm.contMDiff.comp contMDiff_snd).contMDiffOn
    fun _ _ p _ => BP.det_mfderiv_symm_pos X.map
      (fun x => X.isOrientationPreservingOn x (mem_univ x)) p

/-- The map of a marked surface keeps tuples of distinct points. -/
theorem mapsTo_map_symm_repeatedTuples {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [Nonempty S] (X : MarkedSurface S) (d : ℕ) :
    MapsTo (SymmetricProductSpace.map X.map.symm) (repeatedTuples X.Carrier d)ᶜ
      (repeatedTuples S d)ᶜ := by
  rintro x hx ⟨q, hq, h⟩
  refine hx ⟨X.map ∘ q, fun hi => hq hi.of_comp, ?_⟩
  refine (SymmetricProductSpace.map_mk X.map q).symm.trans ?_
  rw [h, SymmetricProductSpace.map_map]
  exact (SymmetricProductSpace.map_congr fun p _ => X.map.apply_symm_apply p).trans
    (SymmetricProductSpace.map_id' x)

variable {s : Manifold.VectorFieldClass (𝓡 3) N.carrier} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A smooth family of records joins its ends by regular choices**, in both directions, when the
discs of index at most one are regular for all its paths. -/
theorem areJoinedByRegularChoices_record (hadm : D.IsAdmissibleFor Flavour.minus s) (hp : 2 < p)
    (hp' : p ≠ ⊤) {c : ℝ → MarkedSurface D.Surface} (hc : IsSurfaceFamily univ fun t => (c t).map)
    (hs : ∀ t, (c t).IsSphereFree (crossingTuples D))
    {K : ∀ t, EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (c t).Carrier (D.genus + 1 - 1))}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (recordData D hd (c t)).IsPath (K t) ∧
      IsLowRegular (D := recordDiagram D hd (c t)) p
        (markedGenerator (AnalyticBridge.pointed D hd) (c t) '' D.spinGenerators s) (K t))
    (hsm : DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun _ : ℝ × ℝ => Fin (D.genus + 1 - 1) → ℂ)
      (Y := fun q => SymmetricProductSpace (c q.1).Carrier (D.genus + 1 - 1))
      (fun q => SymmetricProductSpace.map (c q.1).map) (fun q => K q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ) :
    AreJoinedByRegularChoices s (record D hd (c 0) (hs 0)) (K 0) (record D hd (c 1) (hs 1)) (K 1) ∧
      AreJoinedByRegularChoices s (record D hd (c 1) (hs 1)) (K 1) (record D hd (c 0) (hs 0))
        (K 0) := by
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → MapsTo φ (Icc 0 1) (Icc 0 1) →
      AreJoinedByRegularChoices s (record D hd (c (φ 0)) (hs (φ 0))) (K (φ 0))
        (record D hd (c (φ 1)) (hs (φ 1))) (K (φ 1)) := fun φ hφ hφI => by
    refine ⟨(isAdmissibleFor_record_iff D hd (hs (φ 0))).2 hadm,
      fun t => record D hd (c (φ t)) (hs (φ t)), fun t => K (φ t),
      fun t => ((c (φ 0)).between (c (φ t))).toHomeomorph,
      fun t => SymmetricProductSpace.map ((c (φ 0)).between (c (φ t))), rfl, rfl,
      fun t ht => ⟨agreeUpToStructure_record D hd (hs (φ 0)) (hs (φ t)), (hK _ (hφI ht)).1, ?_⟩,
      fun t _ => FurtherNotions.isLocalDiffeomorph_of_agree
        (agreeUpToStructure_record D hd (hs (φ 0)) (hs (φ t))),
      ((isSurfaceFamily_between hc (c (φ 0))).dependsSmoothly.mono (subset_univ _)
        Subset.rfl).comp_param hφ hφI, ?_⟩
    · have hr := (hK _ (hφI ht)).2
      rw [← spinGenerators_record D hd (hs (φ t))] at hr
      exact hr.hasRegularLowDiscs hp hp' (hK _ (hφI ht)).1
    · have h := (hsm.comp_param (φ := Prod.map φ id) (T' := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        (hφ.prodMap contDiff_id) (hφI.prodMap (mapsTo_id _))).comp
        (m := SymmetricProductSpace.map (c (φ 0)).map.symm)
        (mapsTo_map_symm_repeatedTuples (c (φ 0)) _)
        (fun z hz => isLocalDiffeomorphAt_map (c (φ 0)).map.symm hz)
        fun q _ z hz => (isLocalDiffeomorphAt_map (c (φ q.1)).map hz).mdifferentiableAt (by simp)
      exact h.congr (fun q _ z _ => .of_forall fun x => (SymmetricProductSpace.map_map
        (c (φ q.1)).map (c (φ 0)).map.symm x).symm) fun _ _ _ _ _ => rfl
  refine ⟨key id contDiff_id (mapsTo_id _), ?_⟩
  have h := key (fun t => 1 - t) (contDiff_const.sub contDiff_id)
    fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  rwa [sub_zero, sub_self] at h

end FurtherProofs.FloerNaturality
