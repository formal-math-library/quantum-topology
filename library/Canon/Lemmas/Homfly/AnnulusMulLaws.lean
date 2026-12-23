import Canon.Homfly.AnnulusSkein
import Canon.Lemmas.Homfly.Annulus.StackIsotopy

/-!
# The laws of the product of the skein of the annulus

The product `Homfly.Annulus.mul` on `Homfly.ClosedSkein Homfly.Annulus.region` is associative and
commutative, with the empty link as unit: these hold on framed links by
`Homfly.Annulus.mk_stack_assoc`, `Homfly.Annulus.mk_stack_comm` and
`Homfly.Annulus.mk_stack_empty`, and their classes span the skein.
-/

noncomputable section

namespace Homfly

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}

/-- The classes of framed links span the closed skein. -/
theorem ClosedSkein.induction_mk {F : Set ℂ} {p : ClosedSkein F x v z → Prop}
    (a : ClosedSkein F x v z) (zero : p 0) (add : ∀ a b, p a → p b → p (a + b))
    (smul : ∀ (r : R) D, p (r • ClosedSkein.mk x v z D)) : p a := by
  obtain ⟨u, rfl⟩ := ClosedSkein.proj_surjective F x v z a
  induction u using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single q c =>
    induction q using Quot.ind with
    | mk D =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      exact smul c D

/-- Two framed links in one isotopy class have one class in the closed skein. -/
theorem ClosedSkein.mk_congr {F : Set ℂ} {D E : ClosedLink F}
    (h : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) D = Quot.mk _ E) :
    ClosedSkein.mk x v z D = ClosedSkein.mk x v z E := by
  rw [ClosedSkein.mk, ClosedSkein.mk, h]

namespace Annulus

/-- The product is commutative. -/
theorem mul_comm' (a b : ClosedSkein region x v z) : mul x v z a b = mul x v z b a := by
  induction a using ClosedSkein.induction_mk with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul r D =>
    induction b using ClosedSkein.induction_mk with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul r' E =>
      simp only [map_smul, LinearMap.smul_apply, mul_mk, ClosedSkein.mk_congr (mk_stack_comm D E)]
      exact smul_comm _ _ _

/-- The empty link is a unit of the product. -/
theorem empty_mul (a : ClosedSkein region x v z) :
    mul x v z (ClosedSkein.mk x v z (ClosedLink.empty region)) a = a := by
  induction a using ClosedSkein.induction_mk with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | smul r D =>
    rw [map_smul, mul_comm', mul_mk, ClosedSkein.mk_congr (mk_stack_empty D)]

/-- The product is associative. -/
theorem mul_assoc' (a b c : ClosedSkein region x v z) :
    mul x v z (mul x v z a b) c = mul x v z a (mul x v z b c) := by
  induction a using ClosedSkein.induction_mk with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul r D =>
    induction b using ClosedSkein.induction_mk with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul r' E =>
      induction c using ClosedSkein.induction_mk with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | smul r'' G =>
        simp only [map_smul, LinearMap.smul_apply, mul_mk]
        rw [ClosedSkein.mk_congr (mk_stack_assoc D E G)]

end Annulus

end Homfly
