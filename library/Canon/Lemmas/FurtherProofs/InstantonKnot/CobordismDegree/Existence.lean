/-
Every bordism induces a map of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.ChainMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OfficialSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Basic

/-!
# The existence of induced maps

The numbers of the solutions on a bordism are the matrix of a chain map, which takes cycles to
cycles and boundaries to boundaries.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.exists_isInducedMap`: every bordism induces a map.
-/

open Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The differential in terms of its matrix. -/
theorem FloerSlice.differential_apply (N : FloerSlice) (z : N.Generator →₀ ℂ) (t : N.Generator) :
    N.orientation.differential ℂ z t = ∑ s, z s * N.differential s t := by
  conv_lhs => rw [← Finsupp.univ_sum_single z]
  simp only [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_one (z s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_one]
  rfl

namespace Bordism

variable {N N' : FloerSlice}

/-- For one incoming and one outgoing end no signs occur in the law of a chain map. -/
private theorem signedSum_unit {S : Type*} [Fintype S] (T : Matrix S S ℂ) (f : (Unit → S) → ℂ)
    (d : S → ZMod 2) (x : S) : signedSum (fun _ : Unit => T) f (fun _ => x) 0 (fun _ => d) =
      ∑ s, T x s * f fun _ => s := by
  have h (s : S) : update (fun _ : Unit => x) () s = fun _ => s := funext fun _ => update_self _ _ _
  simp [signedSum, degreeSign, h]

/-- **Every bordism induces a map** of instanton homology. -/
theorem exists_isInducedMap (X : Bordism (fun _ : Unit => N) fun _ : Unit => N') :
    ∃ F, X.IsInducedMap F := by
  obtain ⟨o, ho, hσ, -⟩ := exists_isOfficial
  have h0 : Injective (0 : Unit → ℕ) := injective_of_subsingleton _
  obtain ⟨c, hc⟩ := X.exists_isCount h0 h0 fun m => hσ m h0 h0
  have h1 := IsMatrix.differentialRight_eq (X := X) (r := 0) (r' := 0) ho (fun m => hσ m h0 h0)
    ⟨1, one_ne_zero, c, hc, (one_smul _ _).symm⟩
  let T : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ := Finsupp.linearCombination ℂ fun x =>
    Finsupp.equivFunOnFinite.symm fun y => c (fun _ => x) fun _ => y
  have hT (z : N.Generator →₀ ℂ) (y : N'.Generator) :
      T z y = ∑ x, z x * c (fun _ => x) fun _ => y := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finsupp.finsetSum_apply]
    exacts [rfl, fun _ => zero_smul _ _]
  have h2 (z : N.Generator →₀ ℂ) :
      N'.orientation.differential ℂ (T z) = T (N.orientation.differential ℂ z) := by
    ext w
    simp only [FloerSlice.differential_apply, hT, Finset.sum_mul]
    refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) Finset.sum_comm)
    have h4 := (signedSum_unit _ _ N.parity x).symm.trans
      ((congrFun₂ h1 (fun _ => x) fun _ => w).trans (signedSum_unit _ _ N'.parity w))
    simp only [mul_assoc, ← Finset.mul_sum, h4, Matrix.transpose_apply, mul_comm (c _ _)]
  have h3 (z : N.Generator →₀ ℂ) (hz : z ∈ LinearMap.ker N.orientation.differential) :
      T z ∈ LinearMap.ker N'.orientation.differential := by
    rw [LinearMap.mem_ker, h2, LinearMap.mem_ker.1 hz, map_zero]
  refine ⟨Submodule.mapQ _ _ (T.restrict h3) ?_, o, 0, 0, c, ho, hc, fun z =>
    ⟨T.restrict h3 z, hT z, rfl⟩⟩
  rintro z ⟨u, hu⟩
  exact ⟨T u, (h2 u).trans (congrArg T hu)⟩

end Bordism

end FurtherProofs.InstantonKnot
