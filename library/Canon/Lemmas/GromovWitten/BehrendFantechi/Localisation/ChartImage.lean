/-
The objects of a chart of an obstruction theory contract to fixed points.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.Localisation.FixedPoints

/-!
# The objects of a chart

Let the zeros of the section of a chart of an obstruction theory contract to the zero vectors by
scalars.  If this respects the objects that belong to the zeros, the objects of the chart contract
to fixed points.

## Main definitions

* `GromovWitten.ObstructionChart.objects`: the objects of a chart.

## Main results

* `GromovWitten.ObstructionChart.contractsToFixedPoints_objects`: they contract to fixed points.
-/

open Set Topology StableMappingClass.Recon StableMappingClass.Moduli MulAction

noncomputable section

namespace GromovWitten.ObstructionChart

attribute [local instance] nonzeroSeqAction

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)} (K : ObstructionChart aut chart i)

/-- Every scalar is a power. -/
theorem exists_pow_power_eq (t : Unit → ℂˣ) : ∃ u : Unit → ℂˣ, u ^ K.power = t := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (t () : ℂ) K.power_pos
  have h0 : u ≠ 0 := fun h => (t ()).ne_zero (by rw [← hu, h, zero_pow K.power_pos.ne'])
  exact ⟨fun _ => Units.mk0 u h0, funext fun _ => Units.ext hu⟩

/-- The objects that a chart describes. -/
def objects : SubMulAction (Unit → ℂˣ) M where
  carrier := range K.toSpace
  smul_mem' := by
    rintro t _ ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := K.exists_pow_power_eq t
    exact ⟨u • x, K.toSpace_smul u x⟩

variable {K} (hK : ∀ s : unitInterval, ∀ x ∈ K.domain,
    K.deformations.scale ((s : ℝ) : ℂ) x ∈ K.domain)

/-- **The objects of a chart contract to fixed points** if scalars respect them. -/
theorem contractsToFixedPoints_objects
    (hs : ∀ t s x, K.action.act t (K.deformations.scale s x) =
      K.deformations.scale s (K.action.act t x))
    (h : ∀ (s : unitInterval) (x y : K.domain), K.toSpace x = K.toSpace y →
      K.toSpace ⟨_, hK s x x.2⟩ = K.toSpace ⟨_, hK s y y.2⟩) :
    ContractsToFixedPoints K.objects := by
  let q : K.domain → K.objects := fun x => ⟨K.toSpace x, mem_range_self x⟩
  have hq : IsOpenQuotientMap q := by
    refine ⟨fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩, K.toSpace.continuous.subtype_mk _, ?_⟩
    exact K.isOpenMap_toSpace.subtype_mk _
  let c (s : unitInterval) (x : K.domain) : K.domain := ⟨_, hK s x x.2⟩
  let f (p : unitInterval × K.objects) : K.objects := q (c p.1 (hq.surjective p.2).choose)
  have hf (s x) : f (s, q x) = q (c s x) := Subtype.ext (h s _ _ (congrArg Subtype.val
    (hq.surjective (q x)).choose_spec))
  have hc : Continuous f := by
    refine (IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff.2 ?_
    refine (hq.continuous.comp (f := fun p : unitInterval × K.domain => c p.1 p.2) ?_).congr
      fun p => (hf p.1 p.2).symm
    exact Continuous.subtype_mk (K.deformations.continuous_scale.comp
      (f := fun p : unitInterval × K.domain => (((p.1 : ℝ) : ℂ), p.2.1)) (by fun_prop)) _
  refine ⟨⟨f, hc⟩, fun s t => hq.surjective.forall.2 fun x => ?_,
    hq.surjective.forall.2 fun x => ?_, hq.surjective.forall.2 fun x => ?_⟩
  · obtain ⟨u, rfl⟩ := K.exists_pow_power_eq t
    have h1 (x) : u ^ K.power • q x = q (u • x) := Subtype.ext (K.toSpace_smul u x).symm
    change f (s, _) = _ • f (s, _)
    rw [h1, hf, hf, h1]
    exact congrArg q (Subtype.ext (hs _ _ _).symm)
  · have h0 : K.toSpace (c 0 x) = i (K.deformations.proj x.1) :=
      (congrArg K.toSpace (Subtype.ext ((congrArg (K.deformations.scale · x.1)
        Complex.ofReal_zero).trans (K.deformations.zero_scale x.1)))).trans (K.toSpace_zero _)
    change f (0, _) ∈ _
    rw [hf]
    exact fun t => Subtype.ext ((congrArg (t • ·) h0).trans ((K.smul_apply t _).trans h0.symm))
  · refine (hf 1 x).trans (congrArg q (Subtype.ext ?_))
    exact (congrArg (K.deformations.scale · x.1) Complex.ofReal_one).trans
      (K.deformations.one_scale x.1)

end GromovWitten.ObstructionChart
