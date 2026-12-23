/-
The fibres of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ThomAtlas
import Canon.Lemmas.OpenCochains.Thom.Sum

/-!
# The fibres of an orbibundle

The vectors with weights are an orbibundle over a point.  It maps to every orbibundle with these
weights as the fibre of a chart over its centre, and the Euler class of the homotopy quotient is
natural for this map.

## Main definitions

* `GromovWitten.pointBundle`: the orbibundle over a point.
* `GromovWitten.Orbibundle.fibreMap`: the map to the fibre.

## Main results

* `GromovWitten.Orbibundle.map_borelEuler`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- The chart of a point. -/
def pointChart : OrbifoldChart 0 Unit where
  G := Unit
  act := 1
  source := univ
  isOpen_source := isOpen_univ
  convex_source := convex_univ
  zero_mem := mem_univ _
  act_mem _ _ _ := mem_univ _
  toFun _ := ()
  continuousOn := continuousOn_const
  isOpen_image _ _ _ := isOpen_discrete _
  eq_iff _ _ _ _ := ⟨fun _ => ⟨(), Subsingleton.elim _ _⟩, fun _ => rfl⟩

variable {v : ℕ}

/-- The vectors with weights, as an orbibundle over a point. -/
def pointBundle (w : Fin v → ℕ) (hw : ∀ i, 0 < w i) :
    Orbibundle (fun _ : Unit => pointChart) w where
  Total := Fin v → ℂ
  proj := ⟨fun _ => (), continuous_const⟩
  zero := ⟨fun _ => 0, continuous_const⟩
  scale := weightScale w
  chartAt _ :=
    { source := univ
      isOpen_source := isOpen_univ
      convex_source := convex_univ
      zero_mem := mem_univ _
      source_subset := Subset.rfl
      act_mem := fun _ _ _ => mem_univ _
      rep := 1
      toFun := Prod.snd
      continuousOn := continuous_snd.continuousOn
      isOpen_image := fun O _ hO => isOpenMap_snd O hO
      eq_iff := fun _ _ _ _ _ _ => ⟨fun h => ⟨(), Subsingleton.elim _ _, h⟩, fun ⟨_, _, h⟩ => h⟩
      proj_apply := fun _ _ _ => rfl }
  apply_zero _ := rfl
  exists_eq x := ⟨x, rfl⟩
  zero_apply _ _ _ := rfl
  scale_apply _ _ _ _ _ := rfl
  exists_linear _ _ _ _ _ _ _ := ⟨ContinuousLinearEquiv.refl ℂ _, fun _ => rfl⟩
  weight_pos := hw

namespace Orbibundle

/-- The Euler class of the homotopy quotient. -/
def borelEuler {D m : ℕ} {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {chart : B → OrbifoldChart D B} {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w) :
    singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * (m + 1)) :=
  E.borelAtlas.euler ℂ E.borelZero

variable {D : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}
  (E : Orbibundle chart w) (b : B)

/-- The fibre of a chart over its centre. -/
def fibreMap : C((pointBundle w E.weight_pos).Total, E.Total) :=
  ⟨fun y => (E.chartAt b).toFun (0, y), (E.chartAt b).continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) fun _ => ⟨(E.chartAt b).zero_mem, mem_univ _⟩⟩

/-- The fibre is equivariant. -/
theorem fibreMap_smul (t : Unit → ℂˣ) (y : (pointBundle w E.weight_pos).Total) :
    E.fibreMap b (t • y) = t • E.fibreMap b y :=
  (E.scale_apply b 0 (E.chartAt b).zero_mem (t ()) y).symm

/-- A point of the base. -/
def pointMap (b : B) : C(Unit, B) :=
  ⟨fun _ => b, continuous_const⟩

/-- **The Euler class restricts to that of the fibres.** -/
theorem map_borelEuler {m : ℕ} {w : Fin (m + 1) → ℕ} [CompactSpace B] [Nonempty B]
    (E : Orbibundle chart w) (b : B) :
    singularCohomologyB.map ℂ ℂ _ (homotopyQuotientMap (P := Still Unit) (P' := Still B) id
      (pointMap b) fun _ _ => rfl) E.borelEuler = (pointBundle w E.weight_pos).borelEuler := by
  refine E.borelAtlas.map_euler _ (homotopyQuotientMap id (E.fibreMap b) (E.fibreMap_smul b))
    (fun z hz => ?_) (fun i x _ => ?_) (ContinuousMap.ext fun z => ?_)
  · obtain ⟨k, ⟨y, n⟩, rfl⟩ := exists_sliceMap z
    refine fun h => hz ((totalSlice_mem_range_borelZero (pointBundle w E.weight_pos) () k
      (q := (0, n)) (mem_univ _)).2 ?_)
    exact (E.totalSlice_mem_range_borelZero b k (q := (0, n)) (E.chartAt b).zero_mem).1 h
  · obtain ⟨j, y, hy, h⟩ := E.borelAtlas.cover (baseSlice chart b i.unpair.2 (0, x.2))
    obtain ⟨A, hA⟩ := E.exists_linear_totalSlice (E.chartAt b).zero_mem hy.1 h.symm
    exact ⟨j, y, hy, A, A.injective, hA⟩
  · obtain ⟨⟨c, e⟩, rfl⟩ := Quotient.mk_surjective z
    refine congrArg (fun x => toHomotopyQuotient (ι := Unit) (P := E.Total) (x, e)) ?_
    refine (E.zero_apply b 0 (E.chartAt b).zero_mem).symm.trans ?_
    exact congrArg E.zero (E.apply_zero b)

end Orbibundle

end GromovWitten
