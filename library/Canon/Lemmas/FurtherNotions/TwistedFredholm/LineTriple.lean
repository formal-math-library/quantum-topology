import Canon.Lemmas.BandInsulator.FramePair
import Canon.Lemmas.BandInsulator.TwistedIso
import Canon.Lemmas.KTheory.AlgebraTwist

/-!
# Gradations of a line over a point

The line over a point without symmetries, with two signs as gradations.

## Main definitions

* `FurtherNotions.lineTriple`: the triple.
* `FurtherNotions.lineCoord`: the coordinate of the line.
-/

noncomputable section

open Bundle KTheory

namespace FurtherNotions

/-- The frame of a line over a point. -/
def lineFrame : TwistFrame (.ofSpace PUnit) Unit where
  U (z : Circle) := .const _ ((z : ℂ) • 1)
  unitary (z : Circle) x := by
    ext
    simp [← Circle.coe_inv_eq_conj]
  mul (z w : Circle) x := by
    ext
    simp [EquivariantTwist.antiFlag, mul_comm]
  inl _ _ := rfl
  lift _ _ := rfl

/-- A sign is a field of involutions. -/
lemma isSign_lineFrame (s : ℤˣ) : lineFrame.IsSign fun _ => ((s : ℤ) : ℂ) • 1 where
  odd := ⟨continuous_const, fun (z : Circle) x => by
    ext
    simp [EquivariantTwist.antiFlag, EquivariantTwist.parity]⟩
  herm x := by
    ext
    simp
  sq x := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- The line over a point with two signs as gradations. -/
def lineTriple (s t : ℤˣ) : GradationTriple (.ofSpace PUnit) :=
  lineFrame.fullBand.triple (isSign_lineFrame s).isOddField (isSign_lineFrame s).sq_band
    (isSign_lineFrame t).isOddField (isSign_lineFrame t).sq_band

variable {s t : ℤˣ} {x : PUnit.{1}}

/-- The coordinate of the line. -/
def lineCoord (s t : ℤˣ) (x : PUnit.{1}) : (lineTriple s t).toTwistedBundle.bundle.E x →ₗ[ℂ] ℂ :=
  (LinearMap.proj ()).comp (Submodule.subtype _)

lemma bijective_lineCoord : Function.Bijective (lineCoord s t x) :=
  ⟨fun _ _ h => Subtype.ext (funext fun _ => h), fun z => ⟨⟨fun _ => z, ⟨fun _ => z,
    Matrix.one_mulVec (fun _ : Unit => z)⟩⟩, rfl⟩⟩

lemma continuous_lineCoord : Continuous
    fun p : TotalSpace ℂ (lineTriple s t).toTwistedBundle.bundle.E => lineCoord s t p.proj p.snd :=
  (continuous_apply ()).comp (continuous_snd.comp (FreeFermion.rangeBundle_isInducing
    (P := lineFrame.fullBand.P) (hc := lineFrame.fullBand.P.continuous)
    (hP := lineFrame.fullBand.idem)).continuous)

private lemma smul_one_mulVec (a : ℂ) (v : Unit → ℂ) :
    (a • (1 : Matrix Unit Unit ℂ)).mulVec v () = a * v () := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

lemma lineCoord_op (z : Circle) (v) :
    lineCoord s t _ ((lineTriple s t).toTwistedBundle.op (x := x) z rfl v) =
      z * lineCoord s t x v :=
  (congrArg (lineCoord s t x) ((lineTriple s t).toTwistedBundle.op_inl z rfl v)).trans
    ((lineCoord s t x).map_smul (z : ℂ) v)

lemma lineCoord_first (v) :
    lineCoord s t x ((lineTriple s t).first.toFun x v) = (s : ℤ) * lineCoord s t x v :=
  smul_one_mulVec _ v.1

lemma lineCoord_second (v) :
    lineCoord s t x ((lineTriple s t).second.toFun x v) = (t : ℤ) * lineCoord s t x v :=
  smul_one_mulVec _ v.1

end FurtherNotions

end
