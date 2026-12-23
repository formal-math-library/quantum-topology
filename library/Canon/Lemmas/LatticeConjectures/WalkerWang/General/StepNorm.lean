import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.FusionTheory.WalkerWang.StepUnitary
import Canon.Lemmas.LatticeConjectures.Quantum.WeightedContraction

/-!
# The steps along a curve are contractions

Every step of the moving end is a contraction when a pair of junctions is weighted by the ratio
of the quantum dimensions at the waiting junction, provided that the passage is one, and so is
the product of the steps along a curve.

## Main definitions

* `LatticeConjectures.waitingWeight`: the weight of the waiting junction.

## Main results

* `LatticeConjectures.PlaquetteCurves.isWeightedContraction_stepMatrix`
* `LatticeConjectures.PlaquetteCurves.isWeightedContraction_transferMatrix`
-/

-- the steps act on states and pairs of junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

open Matrix

namespace LatticeConjectures

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The weight of a waiting junction in `V s x y`: the ratio `d_y / d_x`. -/
noncomputable def waitingWeight (ψ : Σ a b c, T.V a b c) : ℝ :=
  T.qdim ψ.2.2.1 / T.qdim ψ.2.1

/-- The weight of a waiting junction is positive. -/
theorem waitingWeight_pos (ψ : Σ a b c, T.V a b c) : 0 < waitingWeight T ψ :=
  div_pos (T.qdim_pos _) (T.qdim_pos _)

variable {T}

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}} {B : T.Braiding}
  (hΓ : Γ.IsTrivalent) (s : M) (d : D)

include hΓ in
/-- A slide is a contraction. -/
theorem isWeightedContraction_slideMatrix (B : T.Braiding) :
    IsWeightedContraction (fun _ => 1) (T.slideMatrix Γ b s d) := by
  refine isWeightedContraction_of_orthonormal_or_zero fun x => ?_
  by_cases hx : T.Fits Γ b s (d, true) x
  · exact Or.inl fun x₀ => conjTranspose_mul_slideMatrix_apply hΓ hx x₀ B
  · exact Or.inr fun y => by_contra fun h => hx (fits_of_slideMatrix_ne_zero hΓ h).1

/-- A swing is a contraction. -/
theorem isWeightedContraction_crossMatrix (top back : Bool) :
    IsWeightedContraction (fun _ => 1) (T.crossMatrix B Γ b s d top back) := by
  refine isWeightedContraction_of_orthonormal_or_zero fun j => ?_
  by_cases hj : T.stringLabel Γ b (d, false) j = s
  · exact Or.inl fun j₀ => conjTranspose_mul_crossMatrix_apply d top back j j₀ hj
  · refine Or.inr fun j' => ?_
    by_contra h
    refine hj ?_
    by_cases ho : b.1 (Γ.edge d) = d
    · simp only [crossMatrix, if_pos ho, Matrix.sum_apply, Matrix.single_apply] at h
      obtain ⟨x, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨u, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨ψ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨⟨-, rfl⟩, -⟩ := ite_ne_right_iff.1 h
      simp [stringLabel, ho]
    · simp only [crossMatrix, if_neg ho, Matrix.sum_apply, Matrix.single_apply] at h
      obtain ⟨x, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨u, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨ψ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨⟨-, rfl⟩, -⟩ := ite_ne_right_iff.1 h
      simp [stringLabel, ho]

namespace PlaquetteCurves

variable [DecidableEq V] {P : Type*} (L : PlaquetteCurves Γ P) (B)

/-- The weight of the states of the vertices of a curve and two junctions. -/
noncomputable def loopWeight (p : P)
    (Z : (L.plaquetteVertices p → Σ a b c, T.V a b c) ×
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) : ℝ :=
  waitingWeight T Z.2.2

/-- Every step along a curve is a contraction, if the passage is one. -/
theorem isWeightedContraction_stepMatrix (p : P)
    (hpass : ∀ down above,
      IsWeightedContraction (fun z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) =>
        waitingWeight T z.2) (passMatrix T B s down above)) (l : LoopStep D) :
    IsWeightedContraction (L.loopWeight p) (L.stepMatrix T B b p s l) := by
  rcases l with (d | ⟨d, top, back⟩) | (top | ⟨down, above⟩)
  · by_cases hd : Γ.vert d ∈ L.plaquetteVertices p
    · let e : ((L.plaquetteVertices p → Σ a b c, T.V a b c) ×
          ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) ≃
          (({w : L.plaquetteVertices p // w ≠ ⟨Γ.vert d, hd⟩} → Σ a b c, T.V a b c) ×
            (Σ a b c, T.V a b c)) × ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :=
        { toFun := fun Z => ((fun w => Z.1 w.1, Z.2.2), (Z.1 ⟨Γ.vert d, hd⟩, Z.2.1))
          invFun := fun z =>
            ((Equiv.funSplitAt (⟨Γ.vert d, hd⟩ : L.plaquetteVertices p) _).symm (z.2.1, z.1.1),
              (z.2.2, z.1.2))
          left_inv := fun Z => Prod.ext
            ((Equiv.funSplitAt (⟨Γ.vert d, hd⟩ : L.plaquetteVertices p) _).symm_apply_apply Z.1)
            rfl
          right_inv := fun z => by
            have h := (Equiv.funSplitAt (⟨Γ.vert d, hd⟩ : L.plaquetteVertices p)
              _).apply_symm_apply (z.2.1, z.1.1)
            have h₁ := congrArg Prod.fst h
            have h₂ := congrArg Prod.snd h
            exact Prod.ext (Prod.ext h₂ rfl) (Prod.ext h₁ rfl) }
      refine (isWeightedContraction_slideMatrix (b := b) L.trivalent s d B).lift e
        (a := fun r => waitingWeight T r.2) (fun _ => (waitingWeight_pos T _).le)
        (fun Z => (mul_one _).symm) fun Z' Z => ?_
      simp only [stepMatrix, Matrix.of_apply, dif_pos hd, e, Equiv.coe_fn_mk, Prod.mk.injEq,
        funext_iff, Subtype.forall]
    · refine (show L.stepMatrix T B b p s (Sum.inl (Sum.inl d)) = 0 from ?_) ▸
        isWeightedContraction_zero fun _ => (waitingWeight_pos T _).le
      ext Z' Z
      simp [stepMatrix, hd]
  · refine (isWeightedContraction_crossMatrix (b := b) (B := B) s d top back).lift
      (R := (L.plaquetteVertices p → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      { toFun := fun Z => ((Z.1, Z.2.2), Z.2.1)
        invFun := fun z => (z.1.1, (z.2, z.1.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (a := fun r => waitingWeight T r.2) (fun _ => (waitingWeight_pos T _).le)
      (fun Z => (mul_one _).symm) fun Z' Z => ?_
    simp [stepMatrix]
  · refine (isWeightedContraction_one _).smul ?_
    rw [Complex.normSq_eq_norm_sq]
    cases top <;> simp [B.norm_topologicalSpin]
  · refine (hpass down above).lift (Equiv.refl _) (a := fun _ => 1) (fun _ => zero_le_one)
      (fun Z => (one_mul _).symm) fun Z' Z => ?_
    simp only [stepMatrix, Matrix.of_apply, Equiv.refl_apply]
    exact if_congr Iff.rfl rfl rfl

variable [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- The product of the steps along a curve is a contraction. -/
theorem isWeightedContraction_transferMatrix (p : P)
    (hpass : ∀ down above,
      IsWeightedContraction (fun z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) =>
        waitingWeight T z.2) (passMatrix T B s down above)) :
    IsWeightedContraction (L.loopWeight p) (L.transferMatrix T B b p s) := by
  refine IsWeightedContraction.list_prod fun A hA => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hA)
  exact L.isWeightedContraction_stepMatrix B s p hpass l

end PlaquetteCurves

end LatticeConjectures
