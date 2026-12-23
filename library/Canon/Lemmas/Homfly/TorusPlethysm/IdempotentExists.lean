/-
The elements of Aiston and Morton over rings with an admissible parameter.
-/
import Canon.Homfly.IdempotentClosure
import Canon.Lemmas.Hecke.Seminormal.YoungScalarUnit
import Canon.Lemmas.Homfly.Annulus.ClosureHecke
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.Homfly.ClosedSkeinMap

/-!
# Closed idempotents over rings with an admissible parameter

Where `s ^ 2` is admissible, the element of Aiston and Morton squares to a unit multiple of
itself, so its closed idempotent exists.  A homomorphism of the coefficients carries the skein
algebras of braids, the elements and the closed idempotents to those of the image parameters.

## Main results

* `Homfly.exists_unit_smul_mul_self`: `e * e = α • e` with `α` a unit.
* `Homfly.Annulus.exists_isIdempotentClosure`: the closed idempotents exist.
* `Homfly.Annulus.IsIdempotentClosure.map`: their images are the closed idempotents.
* `Homfly.Annulus.IsIdempotentClosure.mem_closureSpan`: they are combinations of closed braids.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

noncomputable section

namespace Homfly

variable {R : Type*} [CommRing R]

/-- The class of a combination of braids, as the projection onto the skein algebra. -/
theorem mkAlgHom_eq_skeinClass (t z : R) (n : ℕ) :
    RingQuot.mkAlgHom R (skeinRel R t z n) = braidSkeinClass t z n :=
  ((MonoidAlgebra.lift R (SkeinAlgebra R t z n) _).apply_symm_apply
    (RingQuot.mkAlgHom R _)).symm

/-- **The quasi-idempotent law with a unit scalar.** -/
theorem exists_unit_smul_mul_self (x s : Rˣ) (ht : Admissible (s * s)) (μ : YoungDiagram) :
    ∃ α : Rˣ, aistonMortonElement x s μ * aistonMortonElement x s μ =
      (α : R) • aistonMortonElement x s μ := by
  have hz : (s : R) - ↑s⁻¹ = (s : R) - ((s⁻¹ : Rˣ) : R) := rfl
  have key : ∀ (n : ℕ) (h : μ.cells.card = n), ∃ α : Rˣ,
      braidSkeinClass ((x⁻¹ : Rˣ) : R) ((s : R) - ↑s⁻¹) n (aistonMortonAt x s μ h) *
          braidSkeinClass _ _ n (aistonMortonAt x s μ h) =
        (α : R) • braidSkeinClass _ _ n (aistonMortonAt x s μ h) := by
    intro n h
    cases n with
    | zero =>
      refine ⟨1, ?_⟩
      rw [aistonMortonAt, braidSkeinClass_aistonMortonAt_zero x s μ h, Units.val_one, one_smul, one_mul]
    | succ m =>
      obtain ⟨P, Q, β, Y, -, hPQ, hP, hQ, hβ, hY, he⟩ := exists_youngElt x s hz μ h
      refine ⟨(isUnit_youngScalar ht hP hQ hPQ hβ hY).unit, ?_⟩
      rw [IsUnit.unit_spec, aistonMortonAt, ← he, ← map_mul, ← rev_mul,
        youngElt_mul_self ht hP hQ hPQ β Y, map_smul, map_smul]
  obtain ⟨α, hα⟩ := key _ rfl
  refine ⟨α, ?_⟩
  rw [aistonMortonAt_self] at hα
  rw [aistonMortonElement, mkAlgHom_eq_skeinClass]
  exact hα

namespace SkeinAlgebra

variable {R' : Type*} [CommRing R'] {σ : R →+* R'} {x v : Rˣ} {z : R} {x' v' : R'ˣ} {z' : R'}

/-- The skein relation holds in the target after the change of coefficients. -/
theorem mapRingHom_skeinRel (h : ParamMap σ x v z x' v' z') {n : ℕ}
    ⦃a b : MonoidAlgebra R (Braid.BraidGroup n)⦄ (hab : skeinRel R (↑x⁻¹ : R) z n a b) :
    (RingQuot.mkAlgHom R' (skeinRel R' (↑x'⁻¹ : R') z' n)).toRingHom.comp
        (MonoidAlgebra.mapRingHom (Braid.BraidGroup n) σ) a =
      (RingQuot.mkAlgHom R' (skeinRel R' (↑x'⁻¹ : R') z' n)).toRingHom.comp
        (MonoidAlgebra.mapRingHom (Braid.BraidGroup n) σ) b := by
  obtain ⟨i, rfl, rfl⟩ := hab
  refine RingQuot.mkAlgHom_rel R' (?_ : skeinRel R' (↑x'⁻¹ : R') z' n _ _)
  refine ⟨i, ?_, ?_⟩ <;>
    simp [h.map_inv_x, h.map_x, h.map_z]

/-- **Change of coefficients** in the skein algebra of braids. -/
def mapCoeff (h : ParamMap σ x v z x' v' z') (n : ℕ) :
    SkeinAlgebra R (↑x⁻¹ : R) z n →+* SkeinAlgebra R' (↑x'⁻¹ : R') z' n :=
  RingQuot.lift ⟨_, mapRingHom_skeinRel h⟩

/-- The map on the class of a combination. -/
theorem mapCoeff_mk (h : ParamMap σ x v z x' v' z') {n : ℕ}
    (a : MonoidAlgebra R (Braid.BraidGroup n)) :
    mapCoeff h n (RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n) a) =
      RingQuot.mkAlgHom R' (skeinRel R' (↑x'⁻¹ : R') z' n)
        (MonoidAlgebra.mapRingHom (Braid.BraidGroup n) σ a) := by
  rw [← AlgHom.coe_toRingHom, RingQuot.mkAlgHom_coe]
  exact RingQuot.lift_mkRingHom_apply _ _ _

/-- The map is semilinear. -/
theorem mapCoeff_smul (h : ParamMap σ x v z x' v' z') {n : ℕ} (r : R)
    (y : SkeinAlgebra R (↑x⁻¹ : R) z n) : mapCoeff h n (r • y) = σ r • mapCoeff h n y := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ y
  refine ((congrArg (mapCoeff h n)
    (map_smul (RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) z n)) r a).symm).trans
      (mapCoeff_mk h _)).trans ?_
  refine (Eq.trans ?_ (map_smul (RingQuot.mkAlgHom R' (skeinRel R' (↑x'⁻¹ : R') z' n)) (σ r)
    (MonoidAlgebra.mapRingHom _ σ a))).trans (congrArg (σ r • ·) (mapCoeff_mk h a).symm)
  congr 1
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | single g c => simp

end SkeinAlgebra

variable {R' : Type*} [CommRing R'] {σ : R →+* R'} {x v s : Rˣ} {x' v' s' : R'ˣ}

/-- A change of coefficients carries the weighted sum over the permutations of rows to that of
the image weight. -/
theorem mapRingHom_rowSum (c : R) (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    MonoidAlgebra.mapRingHom (Braid.BraidGroup n) σ (rowSum c μ h) = rowSum (σ c) μ h := by
  simp [rowSum, map_sum]

/-- A change of coefficients carries the element of Aiston and Morton to that of the image
parameters. -/
theorem mapCoeff_aistonMortonElement
    (h : ParamMap σ x v ((s : R) - ↑s⁻¹) x' v' ((s' : R') - ↑s'⁻¹)) (hs : σ s = s')
    (μ : YoungDiagram) :
    SkeinAlgebra.mapCoeff h _ (aistonMortonElement x s μ) = aistonMortonElement x' s' μ := by
  have hs' : σ ↑s⁻¹ = ↑s'⁻¹ := by
    rw [← (Units.ext hs : Units.map (σ : R →* R') s = s')]
    rfl
  rw [aistonMortonElement, SkeinAlgebra.mapCoeff_mk, aistonMortonElement]
  congr 1
  simp [aistonMortonSum, mapRingHom_rowSum, h.map_inv_x, hs, hs']

namespace Annulus

/-- A change of coefficients commutes with the closure map. -/
theorem map_closure {z : R} {z' : R'} (h : ParamMap σ x v z x' v' z') {n : ℕ}
    (y : SkeinAlgebra R (↑x⁻¹ : R) z n) :
    ClosedSkein.map h (closure x v z n y) =
      closure x' v' z' n (SkeinAlgebra.mapCoeff h n y) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ y
  rw [closure_mk, map_closureLin, SkeinAlgebra.mapCoeff_mk, closure_mk]

/-- **The closed idempotents exist** where `s ^ 2` is admissible. -/
theorem exists_isIdempotentClosure (x v s : Rˣ) (ht : Admissible (s * s)) (μ : YoungDiagram) :
    ∃ Q, IsIdempotentClosure x v s μ Q := by
  obtain ⟨α, hα⟩ := exists_unit_smul_mul_self x s ht μ
  exact ⟨((α⁻¹ : Rˣ) : R) • closure x v _ μ.cells.card (aistonMortonElement x s μ), α, hα,
    by rw [smul_smul, Units.mul_inv, one_smul]⟩

/-- A closed idempotent is a combination of closed braids on as many strands as its diagram has
cells. -/
theorem IsIdempotentClosure.mem_closureSpan {x v s : Rˣ} {μ : YoungDiagram}
    {Q : ClosedSkein region x v ((s : R) - ((s⁻¹ : Rˣ) : R))} (hQ : IsIdempotentClosure x v s μ Q) :
    Q ∈ closureSpan x v ((s : R) - ((s⁻¹ : Rˣ) : R)) μ.cells.card := by
  obtain ⟨α, -, hQ⟩ := hQ
  rw [← one_smul R Q, ← Units.inv_mul α, mul_smul, hQ, ← range_closure]
  exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

/-- **A change of coefficients** carries closed idempotents to closed idempotents. -/
theorem IsIdempotentClosure.map
    (h : ParamMap σ x v ((s : R) - ↑s⁻¹) x' v' ((s' : R') - ↑s'⁻¹)) (hs : σ s = s')
    {μ : YoungDiagram} {Q}
    (hQ : IsIdempotentClosure x v s μ Q) :
    IsIdempotentClosure x' v' s' μ (ClosedSkein.map h Q) := by
  obtain ⟨α, hα, hQ⟩ := hQ
  have e₁ := congrArg (SkeinAlgebra.mapCoeff h μ.cells.card) hα
  rw [_root_.map_mul, SkeinAlgebra.mapCoeff_smul, mapCoeff_aistonMortonElement h hs] at e₁
  have e₂ : σ (α : R) • ClosedSkein.map h Q =
      closure x' v' _ μ.cells.card (aistonMortonElement x' s' μ) :=
    (LinearMap.map_smulₛₗ (ClosedSkein.map h) (α : R) Q).symm.trans
      ((congrArg (ClosedSkein.map h) hQ).trans ((map_closure h _).trans
        (congrArg _ (mapCoeff_aistonMortonElement h hs μ))))
  exact ⟨Units.map (σ : R →* R') α, e₁, e₂⟩

end Annulus

end Homfly
