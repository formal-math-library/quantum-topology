/-
Change of scale for the weight system of a structure tensor.
-/
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Lemmas.Jacobi.TensorColours.Series

/-!
# Change of scale for the weight system of a structure tensor

Multiplying a structure tensor and the matrices of a family by `c` gives again a structure tensor
and a family, and it multiplies the weight of a diagram with `d` chords by `c ^ (2 d)`.

## Main results

* `Jacobi.IsStructureTensor.const_mul`, `Jacobi.IsTensorFamily.const_smul`
* `Jacobi.tensorChordWeight_scale`, `Jacobi.tensorSeries_scale`
-/

noncomputable section

namespace Jacobi

open Finset ChordDiagram

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A multiple of a structure tensor is a structure tensor. -/
theorem IsStructureTensor.const_mul {f : ι → ι → ι → K} (hf : IsStructureTensor f) (c : K) :
    IsStructureTensor fun i j k => c * f i j k where
  swap12 i j k := by rw [hf.swap12, mul_neg]
  swap23 i j k := by rw [hf.swap23, mul_neg]
  jacobi i j k l := by
    have h : ∀ a b a' b', ∑ e, c * f e a b * (c * f e a' b') =
        c * c * ∑ e, f e a b * f e a' b' := fun a b a' b' => by
      rw [mul_sum]
      exact sum_congr rfl fun e _ => by ring
    rw [h, h, h, hf.jacobi, mul_add]

omit [DecidableEq ι] in
/-- The multiples of the matrices are a family for the multiple of the tensor. -/
theorem IsTensorFamily.const_smul {f : ι → ι → ι → K} {S : Type} {J : S → Type*}
    [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)] {X : ∀ s, ι → Matrix (J s) (J s) K}
    (hX : IsTensorFamily f X) (c : K) :
    IsTensorFamily (fun i j k => c * f i j k) fun s i => c • X s i := fun s a b => by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← hX s a b, smul_sum]
  exact sum_congr rfl fun e _ => by rw [smul_smul, smul_smul]; congr 1; ring

variable {p : ℕ} {f g : ι → ι → ι → K} (hf : IsStructureTensor f) (hg : IsStructureTensor g)
  {J : Fin p → Type*} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
  {X Y : ∀ s, ι → Matrix (J s) (J s) K} (hX : IsTensorFamily f X) (hY : IsTensorFamily g Y)

/-- **Change of scale**: matrices multiplied by `c` multiply the weight of the diagrams with `d`
chords by `c ^ (2 d)`. -/
theorem tensorChordWeight_scale (c : K) (hYX : ∀ s a, Y s a = c • X s a) {d : ℕ}
    {x : ChordDiagram.Space K p} (hx : x ∈ ChordDiagram.Space.degree K p d) :
    tensorChordWeight hg hY x = c ^ (2 * d) * tensorChordWeight hf hX x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, mul_add]
  | smul r y _ hy => rw [map_smul, map_smul, hy, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    obtain ⟨w, hw, rfl⟩ := OnCircles.exists_mk D
    have hlen : ∑ s, (w s).length = 2 * d := by
      rw [← hD, OnCircles.order_mk_eq_card hw, ← length_flat]
      have h := length_flat_restrict hw (Finset.Subset.refl (flat w).toFinset)
      rwa [restrict_toFinset_flat] at h
    rw [tensorChordWeight_of hg hY hw rfl, tensorChordWeight_of hf hX hw rfl, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have hprod : ∀ s, (stateFamily Y w σ s).prod =
        c ^ (w s).length • (stateFamily X w σ s).prod := fun s => by
      unfold stateFamily
      have hl : ∀ a ∈ w s, a ∈ (flat w).toFinset := fun a ha =>
        List.mem_toFinset.2 (mem_flat.2 ⟨s, ha⟩)
      revert hl
      induction w s with
      | nil => simp
      | cons a l ih =>
        intro hl
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.length_cons,
          ih fun a ha => hl a (List.mem_cons_of_mem _ ha), dif_pos (hl a (List.mem_cons_self ..)),
          dif_pos (hl a (List.mem_cons_self ..)), hYX, smul_mul_smul_comm, pow_succ']
    rw [prod_congr rfl fun s _ => congrArg Matrix.trace (hprod s)]
    simp only [Matrix.trace_smul, smul_eq_mul, prod_mul_distrib, prod_pow_eq_pow_sum, hlen]

/-- The weight series for the multiplied matrices is that of the others with `z` multiplied by
`c ^ 2`. -/
theorem tensorSeries_scale (c z : K) (hYX : ∀ s a, Y s a = c • X s a)
    (x : ChordDiagram.Space.Completed K p) :
    tensorSeries hg hY z x = tensorSeries hf hX (z * c ^ 2) x := by
  ext d
  rw [coeff_tensorSeries, coeff_tensorSeries, ChordDiagram.Space.Completed.term,
    tensorChordWeight_scale hf hg hX hY c hYX (x d).2,
    mul_pow, pow_mul, mul_assoc]

end Jacobi

end
