import Canon.Lemmas.TensorCat.VecG.DegreeScalar
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Mathlib.CategoryTheory.Center.Linear

/-!
# Scalars that act on graded vector spaces through automorphisms of the field

On the category `Vec_G^ω` over a field `k` the scalars can act on the part of degree `g` through an
automorphism `σ g` of `k`. The category stays `k`-linear, and the endomorphisms of a line are still
exactly the scalars, but the tensor product is no longer bilinear when the automorphisms differ.

* `FurtherTheory.twistedLinear σ`: this linear structure.
* `FurtherTheory.bijective_algebraMap_twistedLinear`: the endomorphisms of a line are the scalars.
* `FurtherTheory.eq_of_monoidalLinear_twistedLinear`: where the tensor product is bilinear, all the
  automorphisms are equal.
-/

universe u v

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The linear structure of `Vec_G^ω` in which the scalars act on the part of degree `g` of every
object through the automorphism `σ g` of the field. -/
@[instance_reducible]
def twistedLinear (σ : G → k ≃+* k) : Linear k (VecG k ω) :=
  Linear.ofRingMorphism
    { toFun := fun c => degreeScalar fun g => σ g c
      map_one' := NatTrans.ext (funext fun X => VecG.hom_ext fun i j => by
        change mat ((degreeScalar fun g => σ g 1).app X) i j = mat (𝟙 X) i j
        rw [mat_degreeScalar_app, map_one, mat_id, Matrix.one_apply])
      map_mul' := fun c c' => NatTrans.ext (funext fun X => VecG.hom_ext fun i j => by
        change _ = mat ((degreeScalar fun g => σ g c').app X ≫ (degreeScalar fun g => σ g c).app X)
          i j
        rw [mat_degreeScalar_app, mat_comp_apply, Finset.sum_eq_single i
          (fun l _ h => by rw [mat_degreeScalar_app, if_neg h.symm, zero_mul])
          fun h => absurd (Finset.mem_univ i) h]
        simp [mat_degreeScalar_app, mul_comm])
      map_zero' := NatTrans.ext (funext fun X => VecG.hom_ext fun i j => by
        change mat ((degreeScalar fun g => σ g 0).app X) i j = 0
        simp [mat_degreeScalar_app])
      map_add' := fun c c' => NatTrans.ext (funext fun X => VecG.hom_ext fun i j => by
        change _ = mat ((degreeScalar fun g => σ g c).app X + (degreeScalar fun g => σ g c').app X)
          i j
        rw [mat_add, Matrix.add_apply]
        simp only [mat_degreeScalar_app, map_add]
        split_ifs <;> simp) }

/-- A scalar is, as an endomorphism of an object, the diagonal matrix of its values under the
automorphisms of the degrees. -/
theorem mat_algebraMap_twistedLinear (σ : G → k ≃+* k) (c : k) (X : VecG k ω) (i j : X.ι) :
    letI := twistedLinear (ω := ω) σ
    mat (algebraMap k (End X) c) i j = if i = j then σ (X.deg i) c else 0 := by
  let _ := twistedLinear (ω := ω) σ
  rw [Algebra.algebraMap_eq_smul_one]
  exact (congrArg (fun f : X ⟶ X => mat f i j)
    (Category.comp_id ((degreeScalar fun g => σ g c).app X))).trans (mat_degreeScalar_app _ X i j)

/-- The endomorphisms of a line are exactly the scalars, also when these act through
automorphisms of the field. -/
theorem bijective_algebraMap_twistedLinear (σ : G → k ≃+* k) (g : G) :
    letI := twistedLinear (ω := ω) σ
    Function.Bijective (algebraMap k (End (single k ω g))) := by
  let _ := twistedLinear (ω := ω) σ
  have h : ∀ c : k, mat (algebraMap k (End (single k ω g)) c) PUnit.unit PUnit.unit = σ g c :=
    fun c => (mat_algebraMap_twistedLinear σ c _ _ _).trans (if_pos rfl)
  refine ⟨fun c c' hc => (σ g).injective ?_, fun f => ⟨(σ g).symm (mat f PUnit.unit PUnit.unit),
    VecG.hom_ext fun i j => ?_⟩⟩
  · rw [← h, ← h, hc]
  · obtain ⟨⟩ : i = PUnit.unit := rfl
    obtain ⟨⟩ : j = PUnit.unit := rfl
    rw [h, RingEquiv.apply_symm_apply]

/-- If the tensor product is bilinear, the scalars act on all degrees through one automorphism. -/
theorem eq_of_monoidalLinear_twistedLinear (σ : G → k ≃+* k)
    (h : letI := twistedLinear (ω := ω) σ
      MonoidalLinear k (VecG k ω)) (g g' : G) : σ g = σ g' := by
  let _ := twistedLinear (ω := ω) σ
  have key : ∀ a b : G, σ a = σ (a * b) := fun a b => RingEquiv.ext fun c => by
    have h1 : (algebraMap k (End (single k ω a)) c) ▷ single k ω b =
        algebraMap k (End (single k ω a ⊗ single k ω b)) c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (h.smul_whiskerRight c (𝟙 _) _).trans (by rw [id_whiskerRight]; rfl)
    calc σ a c = mat ((algebraMap k (End (single k ω a)) c) ▷ single k ω b)
          (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) := by
          rw [mat_whiskerRight, if_pos rfl, mat_algebraMap_twistedLinear, if_pos rfl]
      _ = σ (a * b) c := by
          rw [h1, mat_algebraMap_twistedLinear, if_pos rfl]
          rfl
  rw [key g (g⁻¹ * g'), mul_inv_cancel_left]

end FurtherTheory
