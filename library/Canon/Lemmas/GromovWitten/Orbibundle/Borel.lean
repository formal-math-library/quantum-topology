/-
The homotopy quotient of an orbibundle by the multiplicative group.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Parameter
import Canon.Lemmas.GromovWitten.Orbibundle.Topology

/-!
# The homotopy quotient of an orbibundle

The homotopy quotient of the total space of an orbibundle by the multiplicative group has a
projection to that of the base, and deforms onto the zero section.

## Main definitions

* `GromovWitten.Orbibundle.borelProj`, `GromovWitten.Orbibundle.borelZero`.

## Main results

* `GromovWitten.Orbibundle.borelZero_comp_borelProj`: the deformation.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

namespace Orbibundle

variable {D v : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} (E : Orbibundle chart w)

instance : MulAction (Unit → ℂˣ) E.Total where
  smul t x := E.scale (t ()) x
  one_smul x := E.one_scale x
  mul_smul s t x := E.mul_scale (s ()) (t ()) x

/-- The action on the vectors. -/
theorem smul_def (t : Unit → ℂˣ) (x : E.Total) : t • x = E.scale (t ()) x :=
  rfl

instance : ContinuousSMul (Unit → ℂˣ) E.Total :=
  ⟨E.continuous_scale.comp ((Units.continuous_val.comp ((continuous_apply ()).comp
    continuous_fst)).prodMk continuous_snd)⟩

/-- The zero vector at a point of the base of a chart. -/
theorem scale_zero (t : ℂ) (b : B) : E.scale t (E.zero b) = E.zero b := by
  have h := E.zero_apply b 0 (E.chartAt b).zero_mem
  rw [E.apply_zero] at h
  rw [h, E.scale_apply _ _ (E.chartAt b).zero_mem]
  congr 2
  exact funext fun i => by simp [weightScale]

/-- The projection of the homotopy quotients. -/
def borelProj : C(HomotopyQuotient Unit E.Total, HomotopyQuotient Unit (Still B)) :=
  homotopyQuotientMap id (toStill E.proj) fun t x => E.proj_scale (t ()) x

/-- The zero section of the homotopy quotients. -/
def borelZero : C(HomotopyQuotient Unit (Still B), HomotopyQuotient Unit E.Total) :=
  homotopyQuotientMap (P := Still B) id E.zero fun t b => (E.scale_zero (t ()) b).symm

/-- The zero section of the homotopy quotients is a section. -/
theorem borelProj_comp_borelZero : E.borelProj.comp E.borelZero = ContinuousMap.id _ := by
  ext u
  obtain ⟨⟨b, e⟩, rfl⟩ := Quotient.mk_surjective u
  exact congrArg (fun c : B => toHomotopyQuotient (ι := Unit) (P := Still B) (c, e)) (E.proj_zero b)

/-- The total space deforms onto the zero section. -/
theorem borelZero_comp_borelProj :
    (E.borelZero.comp E.borelProj).Homotopic (ContinuousMap.id _) := by
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval)
      (toHomotopyQuotient (ι := Unit) (P := E.Total))) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_toOrbitSpace _)
  let f : unitInterval × HomotopyQuotient Unit E.Total → HomotopyQuotient Unit E.Total := fun p =>
    Quotient.map' (fun a : E.Total × (Unit → NonzeroSeq) => (E.scale ((p.1 : ℝ) : ℂ) a.1, a.2))
      (fun a b hab => by
        obtain ⟨t, rfl⟩ := hab
        exact ⟨t, Prod.ext ((E.mul_scale _ _ _).symm.trans
          ((congrArg (fun c => E.scale c b.1) (mul_comm _ _)).trans (E.mul_scale _ _ _))) rfl⟩) p.2
  have hf : Continuous f := by
    refine hq.isQuotientMap.continuous_iff.2 ?_
    exact toHomotopyQuotient.continuous.comp ((E.continuous_scale.comp
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  refine ⟨⟨⟨f, hf⟩, fun u => ?_, fun u => ?_⟩⟩
  · obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective u
    refine congrArg (fun y => toHomotopyQuotient (ι := Unit) (P := E.Total) (y, e)) ?_
    change E.scale (((0 : unitInterval) : ℝ) : ℂ) x = E.zero (E.proj x)
    simp [E.zero_scale]
  · obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective u
    refine congrArg (fun y => toHomotopyQuotient (ι := Unit) (P := E.Total) (y, e)) ?_
    change E.scale (((1 : unitInterval) : ℝ) : ℂ) x = x
    simp [E.one_scale]

end Orbibundle

end GromovWitten
