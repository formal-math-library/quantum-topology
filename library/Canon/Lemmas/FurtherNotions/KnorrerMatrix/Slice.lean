import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Value
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.OblomkovRozansky.KnorrerSlice

/-!
# Restricting functions on `𝒳_2` to the reduced space

The points `(X, 1, g, 0, Y)` of `𝒳_2` form a copy of the reduced space.  Functions that are
invariant under `G` restrict to it with their weights and derivatives, and every function on the
reduced space is such a restriction.

## Main definitions

* `FurtherNotions.KnorrerMatrix.onSlice`: the restriction of a function.

## Main results

* `FurtherNotions.KnorrerMatrix.lie_onSlice`: the derivatives.
* `FurtherNotions.KnorrerMatrix.isWeaklyRegular_onSlice`: regular sequences of extended functions.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky FurtherTheory
open LinearAlgebraicGroup (regularFunctions)
open RingTheory.Sequence

namespace FurtherNotions.KnorrerMatrix

variable {n : ℕ}

/-- The point `(X, 1, g, 0, Y)` of `𝒳_2`. -/
def sliceZero (r : (reducedSpace n).Point) : (configurationSpace n 2).Point :=
  slicePoint r (0 : strictUpper n)

/-- The inclusion of the reduced space in `𝒳_2` is equivariant. -/
theorem sliceZero_smul (h : EquivGroup Unit n 2) (r : (reducedSpace n).Point) :
    sliceZero (h • r) = sliceHom n h • sliceZero r := by
  have e : h • (0 : strictUpper n) = 0 := Subtype.ext (by simp [coe_smul_strictUpper])
  exact (congrArg (slicePoint (h • r)) e.symm).trans (slicePoint_smul h r (0 : strictUpper n))

/-- The restriction of a function on `𝒳_2` to the points `(X, 1, g, 0, Y)`. -/
def onSlice : ((configurationSpace n 2).Point → ℂ) →ₐ[ℂ] (reducedSpace n).Point → ℂ where
  toFun f r := f (sliceZero r)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The restriction of a regular function invariant under `G` is regular. -/
theorem onSlice_mem {f : (configurationSpace n 2).Point → ℂ}
    (hf : f ∈ (configurationSpace n 2).leftInvariants) :
    onSlice f ∈ (reducedSpace n).leftInvariants := by
  refine mem_leftInvariants.2 ⟨regularMaps_complex.1 (linearMap_comp_mem_regularMaps
    (LinearMap.proj (0 : strictUpper n)) (curry_mem_regularMaps (comp_slicePoint_mem hf.1))),
    fun g z => congrArg _ (one_smul _ z)⟩

/-- The restriction of a function of weight `θ` has the restricted weight. -/
theorem hasWeight_onSlice {f : (configurationSpace n 2).Point → ℂ}
    {θ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} (hf : (configurationSpace n 2).HasWeight θ f) :
    (reducedSpace n).HasWeight (θ.comp (sliceStrong n)) (onSlice f) := fun s r =>
  (congrArg f (sliceZero_smul _ r)).trans (hf (sliceStrong n s) _)

/-- Restriction commutes with the derivatives along the unipotent radicals. -/
theorem lie_onSlice {f : (configurationSpace n 2).Point → ℂ}
    (hf : f ∈ (configurationSpace n 2).leftInvariants) (a : Root n 2) :
    (reducedSpace n).lie (1 : Representation ℂ (EquivGroup Unit n 2) ℂ) a (onSlice f) =
      onSlice ((configurationSpace n 2).lie
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ) a f) := by
  refine Eq.trans ?_ (curveDeriv_linearMap (onSlice (n := n)).toLinearMap
    (curve_mem (ρ := (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ))
      (fun w => const_mem_regularMaps w) a (regularMaps_complex.2 hf.1)))
  rw [BorelSpace.lie]
  congr 1
  funext t r
  show f (sliceZero ((rootSubgroup a t)⁻¹ • r)) = f ((rootSubgroup a t)⁻¹ • sliceZero r)
  rw [sliceZero_smul, map_inv, sliceHom_rootSubgroup, _root_.mul_inv_rev,
    SemigroupAction.mul_smul]
  exact hf.2 _ _

/-! ### Regular sequences -/

/-- The inverse of the determinant of the transition matrix is regular and invariant under `G`. -/
theorem transitionDet_inv_mem : (fun z => ((transition z).det)⁻¹) ∈
    (configurationSpace n 2).leftInvariants := by
  have e : (fun z => ((transition z).det)⁻¹) =
      fun z : ConfigPoint n 2 => (z.g 0).val.det * ((z.g 1).val.det)⁻¹ := by
    funext z
    simp [transition, Matrix.coe_units_inv, Matrix.det_nonsing_inv, mul_comm]
  exact mem_leftInvariants.2 ⟨e ▸ mul_mem (matrixDet_mem (g_mem_configRing 0))
    (detInv_mem_configRing 1), fun g z => by rw [transition_translate]⟩

/-- A regular function on the reduced space gives one on `𝒳_2` that is invariant under `G`. -/
theorem comp_reducedPart_mem {f : (reducedSpace n).Point → ℂ} (hf : f ∈ (reducedSpace n).ring) :
    (fun z : (configurationSpace n 2).Point => f (reducedPart z)) ∈
      (configurationSpace n 2).leftInvariants := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl) | ⟨p, rfl⟩
    · by_cases h : p.2 < p.1
      · rw [show (fun z : (configurationSpace n 2).Point => (reducedPart z).X p.1 p.2) = 0 from
          funext fun z => if_pos h]
        exact zero_mem _
      · rw [show (fun z : (configurationSpace n 2).Point => (reducedPart z).X p.1 p.2) =
          fun z => framedX z p.1 p.2 from funext fun z => if_neg h]
        exact framedX_mem p.1 p.2
    · exact transition_mem p.1 p.2
    · exact transitionDet_inv_mem
    · exact Y_mem 1 p.1 p.2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The reduced part of the point `(X, 1, g, 0, Y)` is the given point of the reduced space. -/
theorem reducedPart_sliceZero (r : (reducedSpace n).Point) : reducedPart (sliceZero r) = r := by
  refine ReducedPoint.ext (Matrix.ext fun i j => ?_) ?_ rfl
  · show (if j < i then 0 else
      ((1 : GL (Fin n) ℂ)⁻¹.val * r.X * (1 : GL (Fin n) ℂ).val) i j) = r.X i j
    split_ifs with h
    · exact (r.upper h).symm
    · simp
  · show (1 : GL (Fin n) ℂ)⁻¹ * r.g = r.g
    simp

/-- A retract of a module on which a sequence is weakly regular is one. -/
theorem isWeaklyRegular_of_retract {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {rs : List R} (h : IsWeaklyRegular M rs) (i : N →ₗ[R] M)
    (p : M →ₗ[R] N) (hpi : p ∘ₗ i = LinearMap.id) : IsWeaklyRegular N rs := by
  induction rs generalizing M N with
  | nil => exact .nil R N
  | cons r rs ih =>
    rw [isWeaklyRegular_cons_iff] at h ⊢
    refine ⟨h.1.of_injective i (Function.LeftInverse.injective (LinearMap.congr_fun hpi)), ?_⟩
    exact ih h.2 (QuotSMulTop.map r i) (QuotSMulTop.map r p) (by
      rw [← QuotSMulTop.map_comp, hpi, QuotSMulTop.map_id])

/-- Every function on the reduced space extends to `𝒳_2`. -/
def extendHom (n : ℕ) :
    (reducedSpace n).leftInvariants →+* (configurationSpace n 2).leftInvariants where
  toFun f := ⟨fun z => f.1 (reducedPart z), comp_reducedPart_mem f.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Functions that are extended from the slice restrict to a weakly regular sequence if they form
one. -/
theorem isWeaklyRegular_onSlice {ι : Type*} {row : ι → (configurationSpace n 2).Point → ℂ}
    (hrow : ∀ a, row a ∈ (configurationSpace n 2).leftInvariants)
    (hext : ∀ a z, row a (sliceZero (reducedPart z)) = row a z) {l : List ι}
    (h : IsWeaklyRegular (configurationSpace n 2).leftInvariants
      (l.map fun a => (⟨row a, hrow a⟩ : (configurationSpace n 2).leftInvariants))) :
    IsWeaklyRegular (reducedSpace n).leftInvariants (l.map fun a =>
      (⟨onSlice (row a), onSlice_mem (hrow a)⟩ : (reducedSpace n).leftInvariants)) := by
  let := (extendHom n).toAlgebra
  refine isWeaklyRegular_of_retract ((isWeaklyRegular_map_algebraMap_iff
    (configurationSpace n 2).leftInvariants (configurationSpace n 2).leftInvariants _).1 ?_)
    (Algebra.linearMap (reducedSpace n).leftInvariants (configurationSpace n 2).leftInvariants)
    { toFun := fun f => ⟨onSlice f.1, onSlice_mem f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun f g => Subtype.ext (funext fun r => ?_) }
    (LinearMap.ext fun f => Subtype.ext (funext fun r => congrArg f.1 (reducedPart_sliceZero r)))
  · rw [List.map_map]
    convert h using 2
    funext a
    exact Subtype.ext (funext fun z => hext a z)
  · exact congrArg (fun x => f.1 x * g.1 (sliceZero r)) (reducedPart_sliceZero r)

end FurtherNotions.KnorrerMatrix
