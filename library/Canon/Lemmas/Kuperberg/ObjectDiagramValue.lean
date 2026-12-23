/-
The scalar of a framed Heegaard diagram for a Hopf object with integrals to the unit object.
-/
import Canon.Lemmas.Kuperberg.CircleOrder
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Kuperberg.TypedBridge
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# The scalar of a framed Heegaard diagram for integrals to the unit object

For integrals and cointegrals which are morphisms to and from the unit object, the scalar of a
framed Heegaard diagram is the scalar of Kuperberg's rule in any order of the circles.

## Main results

* `Kuperberg.Integrals.IsDiagramValue.IsCodeValue.comp_perm`: the scalar of the rule does not depend
  on the order of the circles.
* `Kuperberg.IsFramedHeegaardCode.perm`: the lower and the upper circles of a diagram have the same
  crossings.
* `Kuperberg.Integrals.isDiagramValue_iff`: the scalar of a diagram in the order of the indices.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe v u

namespace Kuperberg.Integrals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] {P : Integrals H} {k : Type*} [Field k] [Linear k C] {z : k}
  {g : ℕ}

/-- The scalar of Kuperberg's rule does not depend on the order of the circles, if no crossing
stands twice on the lower circles. -/
theorem IsDiagramValue.IsCodeValue.comp_perm {c : ℕ} {lower upper : Fin g → ℝ × List (Fin c)}
    {n t : Fin c → ℤ} (h : IsDiagramValue.IsCodeValue P.typed k lower upper n t z)
    (hl : (List.ofFn fun i => (lower i).2).flatten.Nodup) (a b : Equiv.Perm (Fin g)) :
    IsDiagramValue.IsCodeValue P.typed k (lower ∘ a) (upper ∘ b) n t z := by
  obtain ⟨hp, el, mu, hel, hmu, hz⟩ := P.isCodeValue_typed_iff.1 h
  refine P.isCodeValue_typed_iff.2 ⟨((a.ofFn_comp_perm fun i => (lower i).2).flatten.trans hp).trans
      (b.ofFn_comp_perm fun j => (upper j).2).symm.flatten, el ∘ a, mu ∘ b, fun i => hel (a i),
    fun j => hmu (b j), hz.trans ?_⟩
  refine (P.contraction_perm (a.ofFn_comp_perm fun i => (el i, (lower i).2)).symm
    (b.ofFn_comp_perm fun j => (mu j, (upper j).2)).symm ?_ _ t).symm
  rwa [List.flatMap_def, List.map_ofFn]

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {H₁ H₂ : Set M} {α β : Fin g → Circle → M}

/-- The lower and the upper circles of a framed Heegaard diagram have the same crossings. -/
theorem _root_.Kuperberg.IsFramedHeegaardCode.perm {X : Type*} {lower upper : Fin g → ℝ × List X}
    {n t : X → ℤ} (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    (List.ofFn fun i => (lower i).2).flatten.Perm (List.ofFn fun j => (upper j).2).flatten := by
  classical
  have h := isHeegaardCode_of_isFramedHeegaardCode h
  exact List.perm_iff_count.2 fun x => (h.count_lower x).trans (h.count_upper x).symm

/-- A scalar of a framed Heegaard diagram is the scalar of Kuperberg's rule in the order of the
indices of the circles. -/
theorem isDiagramValue_iff :
    IsDiagramValue P.typed k o F H₁ H₂ α β z ↔ CompactSpace M ∧ BoundarylessManifold I M ∧
      ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ),
        IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t ∧
          IsDiagramValue.IsCodeValue P.typed k lower upper n t z := by
  refine and_congr_right fun _ => and_congr_right fun _ => (and_iff_right_of_imp
    fun ⟨_, _, _, _, _, _, hc, _⟩ => hc.1).trans <| exists_congr fun c => exists_congr
    fun lower => exists_congr fun upper => exists_congr fun n => exists_congr fun t => ?_
  constructor
  · rintro ⟨σ, hc, hσ, h⟩
    refine ⟨hc, ?_⟩
    split_ifs at h with hD
    · exact h
    · obtain ⟨hp, el, mu, hel, hmu, h⟩ := P.isCodeValue_typed_iff.1 h
      refine P.isCodeValue_typed_iff.2 ⟨hp, el, mu, hel, hmu, ?_⟩
      rw [← h, mul_smul, smul_comm, smul_id_unit_of_braiding hσ]
  · rintro ⟨hc, h⟩
    refine ⟨1, hc, ?_, ?_⟩
    · rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, one_smul]
    · rwa [one_mul, ite_self]

end Kuperberg.Integrals
