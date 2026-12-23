/-
The peripheral subgroup of a knot is its own centraliser.
-/
import Canon.Bridge.Proofs.Knot.ExteriorAtlas
import Canon.Bridge.Proofs.Knot.ExteriorInjective
import Canon.Bridge.Proofs.Knot.ExteriorMarking
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Knot.Quandle.Proofs.KnotGroup
import Canon.Lemmas.Gauge.KirkKlassen.ExteriorGroup
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Manifold3.Waldhausen.Proofs

/-!
# The centraliser of the peripheral subgroup of a knot

An element of the group of a knot that commutes with the loops on the boundary of a tube is the
class of such a loop.  Otherwise the group of the boundary torus would have index two in the group
of the exterior, which a meridian on the torus normally generates.

## Main results

* `FurtherProofs.HaydenSundberg.exists_torusLoop_eq_of_commute`
-/

open scoped Manifold Topology.Homotopy
open Set Metric Topology FundamentalGroup Canon

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {K : Knot.Link (𝓡 3) S3 1}

/-- The boundary torus of a tube of a knot, seen in the exterior. -/
private def torusIncl (T : Knot.Tube K) : C(Torus, ↥T.exterior) :=
  ⟨fun x => (T.boundaryTorusHomeomorph x).1,
    continuous_subtype_val.comp T.boundaryTorusHomeomorph.continuous⟩

private theorem torusIncl_one (T : Knot.Tube K) :
    T.exteriorInclusion (torusIncl T 1) = T.basePoint 0 :=
  Subtype.ext ((T.coe_boundaryTorusHomeomorph 1).trans (by simp [Knot.Tube.basePoint]))

private theorem range_torusIncl (T : Knot.Tube K) :
    range (torusIncl T) = manifoldBoundary 3 ↥T.exterior := by
  rw [← TopManifold.boundary_eq_other_of_other T.isIrreducible_exterior_other.1]
  exact Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ (T.boundaryTorusHomeomorph y).2,
    fun hx => ⟨T.boundaryTorusHomeomorph.symm ⟨x, hx⟩, by
      show ((T.boundaryTorusHomeomorph (T.boundaryTorusHomeomorph.symm _)) : ↥T.exterior) = x
      rw [Homeomorph.apply_symm_apply]⟩⟩

private theorem bijective_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {x : X} {y : Y} (h : f x = y) (hf : Function.Bijective (map f x)) :
    Function.Bijective (mapOfEq f h) := by
  subst h
  exact (funext fun α => ((mapOfEq_apply f rfl α).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm : ⇑(map f x) = mapOfEq f rfl) ▸ hf

/-- A subgroup of a commutative group, or of index two in a group, that contains a generator of the
abelianised group is the whole group. -/
private theorem eq_top_of_abelianization {G : Type*} [Group G] {P : Subgroup G} {m : G} (hm : m ∈ P)
    (h : Subgroup.zpowers (Abelianization.of m) = ⊤)
    (hP : (∀ a b : G, Commute a b) ∨ P.index = 2) : P = ⊤ := by
  have hc : commutator G ≤ P := Subgroup.commutator_le.2 fun a _ b _ => by
    rcases hP with hP | hP
    · exact commutatorElement_eq_one_iff_commute.2 (hP a b) ▸ P.one_mem
    · simp only [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two hP, inv_mem_iff]
      tauto
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨k, hk⟩ := h.symm ▸ Subgroup.mem_top (Abelianization.of c)
  exact (P.mul_mem_cancel_left (inv_mem (P.zpow_mem hm k))).1
    (hc (QuotientGroup.eq.1 ((map_zpow _ _ _).trans hk)))

/-- **The peripheral subgroup of a knot is its own centraliser.**  An element of the group of a
knot that commutes with the loops on the boundary of a tube is the class of such a loop. -/
theorem exists_torusLoop_eq_of_commute (T : Knot.Tube K)
    {c : FundamentalGroup K.complement (T.basePoint 0)}
    (hc : ∀ p q, Commute c (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q)))) :
    ∃ p q, c = fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q)) := by
  have := K.pathConnectedSpace_complement_knot
  have := T.pathConnectedSpace_exterior
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have : SimplyConnectedSpace S3 := EuclideanSpace.simplyConnectedSpace_sphere (by norm_num)
  let ι := torusIncl T
  have h1 : T.exteriorInclusion (ι 1) = T.basePoint 0 := torusIncl_one T
  let F : C(Torus, ↥K.complement) := T.exteriorInclusion.comp ι
  have hF : ∀ p q, mapOfEq F h1 (torusBaseClass p q) =
      fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q)) :=
    T.mapOfEq_torusBaseClass_torusLoop F (T.coe_boundaryTorusHomeomorph ·) h1
  have hμ : T.meridianClass 0 ∈ (mapOfEq F h1).range := ⟨_, hF 1 0⟩
  have hμ' : Subgroup.zpowers (Abelianization.of (T.meridianClass 0)) = ⊤ :=
    T.zpowers_abelianization_meridian_complement (T.torusLoop 0 1 0) (T.coe_torusLoop_one_zero 0)
  suffices c ∈ (mapOfEq F h1).range by
    obtain ⟨α, rfl⟩ := this
    obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass α
    exact ⟨p, q, hF p q⟩
  by_cases hU : IsUnknotInSphere K.carrier
  · exact eq_top_of_abelianization hμ hμ' (.inl (Knot.commute_of_isUnknotInSphere hU)) ▸
      Subgroup.mem_top c
  by_contra hcP
  have hi := bijective_mapOfEq h1 (T.map_exteriorInclusion_bijective (ι 1))
  obtain ⟨g, hg⟩ := hi.2 c
  have hcomp : ∀ α, mapOfEq T.exteriorInclusion h1 (map ι 1 α) = mapOfEq F h1 α := fun α => by
    rw [mapOfEq_apply, mapOfEq_apply]
    exact congrArg (Path.Homotopic.Quotient.cast · h1.symm h1.symm)
      (Path.Homotopic.Quotient.map_comp (p := α)).symm
  have hirr := T.isIrreducible_exterior_other
  have hinj : ∀ a, Function.Injective (map ι a) := fun a => by
    let e : C(Torus, ↥(TopManifold.boundary 3 ↥T.exterior)) := T.boundaryTorusHomeomorph
    have he : ⇑(map ι a) = map ⟨Subtype.val, continuous_subtype_val⟩ (e a) ∘ map e a :=
      funext fun β => by induction β using Path.Homotopic.Quotient.ind with | mk l => rfl
    rw [he]
    exact (T.isPi1Injective_boundary_exterior_of_not_isUnknot hU _).comp
      (bijective_fundamentalGroup_map_homeomorph _ a).1
  have h2 := (hirr.1.index_eq_two_of_normalized_boundary
    (hirr.subsingleton_piTwo_of_manifoldBoundary_nonempty T.isOrientableManifold_exterior
      (range_torusIncl T ▸ range_nonempty _))
    (ι := ι) (IsEmbedding.subtypeVal.comp T.boundaryTorusHomeomorph.isEmbedding)
    (range_torusIncl T) hinj (a := 1) g (fun η hη => hcP ⟨η, (hcomp η).symm.trans
      ((congrArg (mapOfEq T.exteriorInclusion h1) hη).trans hg)⟩) fun β => ⟨β, by
      have h : Commute g (map ι 1 β) := hi.1 (by
        obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass β
        rw [map_mul, map_mul, hcomp, hg, hF]
        exact hc p q)
      exact h⟩).2 1
  have hP : (mapOfEq F h1).range = (map ι 1).range.map (mapOfEq T.exteriorInclusion h1) := by
    rw [← MonoidHom.range_comp]
    exact congrArg MonoidHom.range (MonoidHom.ext fun α => (hcomp α).symm)
  exact hcP (eq_top_of_abelianization hμ hμ'
    (.inr (hP ▸ (Subgroup.index_map_of_bijective hi _).trans h2)) ▸ Subgroup.mem_top c)

end FurtherProofs.HaydenSundberg
