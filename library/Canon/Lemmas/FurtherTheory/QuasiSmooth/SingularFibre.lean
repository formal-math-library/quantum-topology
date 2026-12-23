import Canon.DerivedGeometry.QuasiSmooth.Sing

/-!
# The fibres of the scheme of singularities over a chart and their scaling

Over a point `b` of the classical scheme in a chart with values in `S`, the points of the
singularities are the maps from the classes of degree two to `S` that are linear along `b`.
Multiplying such a map by an element of `S` gives an action of the multiplicative monoid of `S`
on the points, which respects the steps between charts.

## Main results

* `FurtherTheory.QuasiSmooth.singularPoint_ext`, `existsUnique_singularPoint`: the fibre.
* `FurtherTheory.QuasiSmooth.scalePoint`: the action on the points over one chart.
* `FurtherTheory.QuasiSmooth.singularityStep_scalePoint`: it respects the steps.
-/

universe u

open CategoryTheory Opposite CommDGAlgCat

namespace FurtherTheory.QuasiSmooth

open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

section Chart

variable {k : Type u} [CommRing k] {Y : Prestack k} {y : AffineChart Y} {S : CommAlgCat.{u} k}

/-- A point of the singularities over a chart is determined by its point of the classical scheme
and its values on classes. -/
theorem singularPoint_ext {a a' : y.singularityAlgebra ⟶ S}
    (h : y.baseHom ≫ a = y.baseHom ≫ a') (hc : ∀ c, y.classValue a c = y.classValue a' c) :
    a = a' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact congrArg (fun f : y.classicalAlgebra ⟶ S => f.hom r) h
  | ι c => exact hc c
  | add x x' hx hx' =>
    exact (map_add a.hom x x').trans
      ((congrArg₂ (· + ·) hx hx').trans (map_add a'.hom x x').symm)
  | mul x x' hx hx' =>
    exact (map_mul a.hom x x').trans
      ((congrArg₂ (· * ·) hx hx').trans (map_mul a'.hom x x').symm)

/-- The values of a point on classes are additive. -/
theorem classValue_add (a : y.singularityAlgebra ⟶ S) (c c' : DG.DegreeTwoClass y.algebra.1) :
    y.classValue a (c + c') = y.classValue a c + y.classValue a c' :=
  (congrArg a.hom (map_add (SymmetricAlgebra.ι y.algebra.1.zeroHomology _) c c')).trans
    (map_add a.hom _ _)

/-- The values of a point on classes are linear along its point of the classical scheme. -/
theorem classValue_smul (a : y.singularityAlgebra ⟶ S) (r : y.algebra.1.zeroHomology)
    (c : DG.DegreeTwoClass y.algebra.1) :
    y.classValue a (r • c) = (y.baseHom ≫ a).hom r * y.classValue a c :=
  (congrArg a.hom ((map_smul (SymmetricAlgebra.ι y.algebra.1.zeroHomology _) r c).trans
    (Algebra.smul_def r _))).trans (map_mul a.hom _ _)

/-- A map on classes that is linear along a point `b` of the classical scheme extends to a point
of the singularities over `b`. -/
theorem exists_singularPoint (b : y.classicalAlgebra ⟶ S)
    (l : DG.DegreeTwoClass y.algebra.1 →+ S)
    (hl : ∀ (r : y.algebra.1.zeroHomology) c, l (r • c) = b.hom r * l c) :
    ∃ a : y.singularityAlgebra ⟶ S, y.baseHom ≫ a = b ∧ ∀ c, y.classValue a c = l c := by
  let iS : Algebra y.algebra.1.zeroHomology S := b.hom.toRingHom.toAlgebra
  let L : DG.DegreeTwoClass y.algebra.1 →ₗ[y.algebra.1.zeroHomology] S :=
    { l with map_smul' := fun r c => (hl r c).trans (Algebra.smul_def r (l c)).symm }
  let Φ : DG.SingularityRing y.algebra.1 →ₐ[y.algebra.1.zeroHomology] S :=
    SymmetricAlgebra.lift L
  let Ψ : DG.SingularityRing y.algebra.1 →ₐ[k] S :=
    { Φ.toRingHom with
      commutes' := fun z => (Φ.commutes (algebraMap k y.algebra.1.zeroHomology z)).trans
        (b.hom.commutes z) }
  exact ⟨CommAlgCat.ofHom Ψ, CommAlgCat.hom_ext (AlgHom.ext fun r => Φ.commutes r),
    fun c => SymmetricAlgebra.lift_ι_apply L c⟩

/-- **The fibre of the singularities over a point `b` of a chart** is the set of the maps on
classes that are linear along `b`. -/
theorem existsUnique_singularPoint (b : y.classicalAlgebra ⟶ S)
    (l : DG.DegreeTwoClass y.algebra.1 →+ S)
    (hl : ∀ (r : y.algebra.1.zeroHomology) c, l (r • c) = b.hom r * l c) :
    ∃! a : y.singularityAlgebra ⟶ S, y.baseHom ≫ a = b ∧ ∀ c, y.classValue a c = l c := by
  obtain ⟨a, ha, ha'⟩ := exists_singularPoint b l hl
  exact ⟨a, ⟨ha, ha'⟩, fun a' h => singularPoint_ext (h.1.trans ha.symm)
    fun c => (h.2 c).trans (ha' c).symm⟩

/-- The values of a point multiplied by `s` are additive. -/
def scaledValues (s : S) (a : y.singularityAlgebra ⟶ S) : DG.DegreeTwoClass y.algebra.1 →+ S :=
  AddMonoidHom.mk' (fun c => s * y.classValue a c)
    fun c c' => (congrArg (s * ·) (classValue_add a c c')).trans (mul_add _ _ _)

/-- The values of a point multiplied by `s` are linear along the same point of the chart. -/
theorem scaledValues_smul (s : S) (a : y.singularityAlgebra ⟶ S)
    (r : y.algebra.1.zeroHomology) (c : DG.DegreeTwoClass y.algebra.1) :
    scaledValues s a (r • c) = (y.baseHom ≫ a).hom r * scaledValues s a c :=
  (congrArg (s * ·) (classValue_smul a r c)).trans (mul_left_comm _ _ _)

/-- The point with the same image in the chart and the values on classes multiplied by `s`. -/
def scalePoint (s : S) (a : y.singularityAlgebra ⟶ S) : y.singularityAlgebra ⟶ S :=
  (exists_singularPoint (y.baseHom ≫ a) (scaledValues s a) (scaledValues_smul s a)).choose

/-- Scaling keeps the point of the classical scheme. -/
theorem baseHom_scalePoint (s : S) (a : y.singularityAlgebra ⟶ S) :
    y.baseHom ≫ scalePoint s a = y.baseHom ≫ a :=
  (exists_singularPoint _ _ (scaledValues_smul s a)).choose_spec.1

/-- Scaling multiplies the value on each class. -/
theorem classValue_scalePoint (s : S) (a : y.singularityAlgebra ⟶ S)
    (c : DG.DegreeTwoClass y.algebra.1) :
    y.classValue (scalePoint s a) c = s * y.classValue a c :=
  (exists_singularPoint _ _ (scaledValues_smul s a)).choose_spec.2 c

/-- Scaling by one does nothing. -/
theorem scalePoint_one (a : y.singularityAlgebra ⟶ S) : scalePoint 1 a = a :=
  singularPoint_ext (baseHom_scalePoint 1 a)
    fun c => (classValue_scalePoint 1 a c).trans (one_mul _)

/-- Scaling is an action of the multiplicative monoid. -/
theorem scalePoint_mul (s s' : S) (a : y.singularityAlgebra ⟶ S) :
    scalePoint (s * s') a = scalePoint s (scalePoint s' a) :=
  singularPoint_ext
    ((baseHom_scalePoint _ a).trans
      ((baseHom_scalePoint s' a).symm.trans (baseHom_scalePoint s _).symm))
    fun c => by rw [classValue_scalePoint, classValue_scalePoint, classValue_scalePoint, mul_assoc]

/-- Scaling by zero sends a point to the one over it with all values zero. -/
theorem classValue_scalePoint_zero (a : y.singularityAlgebra ⟶ S)
    (c : DG.DegreeTwoClass y.algebra.1) : y.classValue (scalePoint 0 a) c = 0 :=
  (classValue_scalePoint 0 a c).trans (zero_mul _)

/-- Scaling is natural in the algebra of values. -/
theorem scalePoint_comp {S' : CommAlgCat.{u} k} (g : S ⟶ S') (s : S)
    (a : y.singularityAlgebra ⟶ S) :
    scalePoint s a ≫ g = scalePoint (g.hom s) (a ≫ g) :=
  singularPoint_ext
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (baseHom_scalePoint s a))).trans
      ((Category.assoc _ _ _).trans (baseHom_scalePoint _ _).symm))
    fun c => ((congrArg g.hom (classValue_scalePoint s a c)).trans (map_mul g.hom _ _)).trans
      (classValue_scalePoint (g.hom s) (a ≫ g) c).symm

/-- Scaling respects the steps between charts. -/
theorem singularityStep_scalePoint {y' : AffineChart Y} {a : y.singularityAlgebra ⟶ S}
    {b : y'.singularityAlgebra ⟶ S} (h : SingularityStep a b) (s : S) :
    SingularityStep (scalePoint s a) (scalePoint s b) := by
  obtain ⟨f, hf, h₀, h₁⟩ := h
  refine ⟨f, hf, ?_, fun c c' hc => ?_⟩
  · exact (congrArg
      ((CommAlgCat.ofHom (zeroHomologyMap f) : y.classicalAlgebra ⟶ y'.classicalAlgebra) ≫ ·)
      (baseHom_scalePoint s b)).trans (h₀.trans (baseHom_scalePoint s a).symm)
  · rw [classValue_scalePoint, classValue_scalePoint, h₁ c c' hc]

end Chart

end

end FurtherTheory.QuasiSmooth
