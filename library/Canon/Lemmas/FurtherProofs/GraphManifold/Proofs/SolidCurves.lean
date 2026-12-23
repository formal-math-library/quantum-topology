/-
The curve of the solid torus in all parametrisations.
-/
import Canon.BorderedFloer.ImmersedCurve.Proofs.Isotopy
import Canon.Lemmas.BorderedFloer.CurveInvariant.Models
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.CurveBases
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.LensFilling

/-!
# The curve of the solid torus

In the basis of its boundary in which the meridian has slope one, the solid torus has the type D
structure of the diagonal.  The curves of one basis are those of all, so in every basis the solid
torus has one curve, the straight line in the direction of the meridian.

## Main results

* `FurtherProofs.GraphManifold.isTypeDOfCurves_comp`: the curves of one parametrisation are those
  of all.
* `FurtherProofs.GraphManifold.Code.HasCurves.exists_isStraight`: the curve of the solid torus.
-/

open scoped Manifold ContDiff Real MatrixGroups
open BorderedFloer BorderedFloer.PuncturedTorus BorderedFloer.CurveUniqueness HeegaardFloer
  FloerTheory.BorderedUniqueness FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness
open BorderedFloer.CurveInvariantModel (slopeOne slopeOne_isCFD diagonal displacement_eq
  isTypeDOfCurves_slopeOne)

noncomputable section

namespace FurtherProofs.GraphManifold

section bordered

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M}

/-- The curves of one parametrisation are those of all. -/
theorem isTypeDOfCurves_comp (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) {r : ℕ} {C : Fin r → DecoratedCurve}
    (hper : ∀ c, ¬ (C c).IsProperPower)
    (hne : Pairwise fun a b => ¬ IsParallel (C a).curve (C b).curve) {n₀ : ℕ} {N₀ : TypeD (Fin n₀)}
    (hN₀ : IsCFD ((𝓡∂ 3).boundary M) φ N₀) (hC : IsTypeDOfCurves N₀ C (.refl _))
    {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) {n : ℕ} {N : TypeD (Fin n)}
    (hN : IsCFD ((𝓡∂ 3).boundary M) (φ ∘ H) N) : IsTypeDOfCurves N C H := by
  refine hasCurves_of_twist (fun _ hH => exists_isCFD_comp ho hφ hH)
    (fun _ _ hH hH' e _ _ _ _ h h' =>
      isHomotopyEquivalent_of_isCFD ho (isCFD_comp_torusChange hH hH' e h) h')
    (fun _ _ _ _ h => Extend.isExtendable_of_isCFD ho h)
    (fun H T _ hT hlat n n' N N' h h' =>
      isHomotopyEquivalent_twist ho (φ ∘ H) T hT hlat n n' N N' h h')
    (fun H T _ hT hlat n n' N N' h h' =>
      LoopExchange.isHomotopyEquivalent_twistDual_of_twist (isHomotopyEquivalent_twist ho) hT hlat
        h h') hper hne (fun n N h => ?_) hH n N hN
  exact isTypeDOfCurves_of_isHomotopyEquivalent (isHomotopyEquivalent_of_isCFD ho h hN₀) hC

end bordered

/-- The diagonal is no proper power. -/
theorem not_isProperPower_diagonal : ¬ diagonal.IsProperPower := by
  rintro ⟨δ, n, hn, hδ, h⟩
  obtain ⟨p, hp⟩ := hδ.1.2.1
  have h1 := congrArg Prod.fst (displacement_eq h)
  have h2 := apply_add_intCast hp 0 n
  simp [diagonal] at h1
  simp [latticePoint] at h2
  rw [h2] at h1
  simp at h1
  have h3 : (1 : ℤ) = n * p.1 := by exact_mod_cast h1
  have h4 := Int.eq_one_or_neg_one_of_mul_eq_one' h3.symm
  omega

/-- The basis of the boundary torus of the solid torus in which the meridian has slope one. -/
def slopeBasis : SL(2, ℤ) :=
  ⟨!![1, 0; -1, 1], by simp⟩

/-- The solid torus has the type D structure of the diagonal, in the basis in which the meridian has
slope one. -/
theorem isCFD_solid {M : Type} [TopologicalSpace M] [T2Space M] {φ : Circle × Circle → M}
    {bd : Set M} (hM : Code.solid.Realises M φ)
    (hφ : IsBorderedStructure bd (φ ∘ torusPoint slopeBasis)) :
    IsCFD bd (φ ∘ torusPoint slopeBasis) slopeOne := by
  obtain ⟨e, he⟩ := hM
  have hb : ∀ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) 2 ↔
      Homeomorph.mulLeft₀ (1 / 2 : ℂ) (by norm_num) z ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    simp
    constructor <;> intro h <;> linarith
  refine DiagramTransport.isCFD_of_homeomorph
    ((((Homeomorph.mulLeft₀ (1 / 2 : ℂ) (by norm_num)).subtype hb).prodCongr
      (.refl Circle)).trans e) hφ (fun x => ?_) slopeOne_isCFD
  rw [Function.comp_apply, torusPoint, he]
  refine congrArg e (Prod.ext (Subtype.ext ?_) ?_)
  · simp [SolidDiagram.solidParam, SolidTorus.polar, Torus.monomialMap_apply, slopeBasis]
  · simp [SolidDiagram.solidParam, SolidTorus.polar, Torus.monomialMap_apply, slopeBasis, mul_sub,
      Circle.exp_sub, div_eq_inv_mul]

/-- The curve of the solid torus in all bases of its boundary: a straight line in the direction of
the meridian, with a local system of rank one. -/
private theorem exists_isStraight {g : SL(2, ℤ)} {W : SignedCurves}
    (h : Code.solid.HasCurves g W) : ∃ c₀, (∀ c, c = c₀) ∧ W.rank c₀ = 1 ∧
      (Words.IsStraight ![-g.1 1 0, g.1 1 1] (Words.line (W.word c₀)) ∨
        Words.IsStraight ![g.1 1 0, -g.1 1 1] (Words.line (W.word c₀))) := by
  obtain ⟨M, _, _, _, _, φ, ho, hM, hφ, hW⟩ := h
  obtain ⟨K, hK, hKφ, hKx⟩ := exists_isTorusChange_torusPoint slopeBasis g
  obtain ⟨n, N, hN, hNW⟩ := hW.exists_isCFD
  have hφ₀ : IsBorderedStructure ((𝓡∂ 3).boundary M) (φ ∘ torusPoint slopeBasis) := by
    have h := parametrisation_comp_torusChange (isTorusChange_symm hK)
      ⟨hφ.continuous, hφ.range_eq, hφ.apply_eq_iff⟩
    have e : (φ ∘ torusPoint g) ∘ K.symm = φ ∘ torusPoint slopeBasis := by
      rw [← hKφ]
      ext1 x
      simp
    rw [e] at h
    exact { hφ with continuous := h.1, range_eq := h.2.1, apply_eq_iff := h.2.2 }
  have hd : ∀ c : Fin 1, ¬ ((fun _ : Fin 1 => diagonal) c).IsProperPower :=
    fun _ => not_isProperPower_diagonal
  have hne : Pairwise fun a b : Fin 1 => ¬ IsParallel
      ((fun _ : Fin 1 => diagonal) a).curve
        ((fun _ : Fin 1 => diagonal) b).curve :=
    fun a b hab => absurd (Subsingleton.elim a b) hab
  obtain ⟨σ, hσ⟩ := W.exists_isParallel hd hne (isTypeDOfCurves_comp ho hφ₀ hd hne
    (isCFD_solid hM hφ₀) isTypeDOfCurves_slopeOne hK (N := N) (by
      rw [Function.comp_assoc, hKφ]
      exact hN)) hNW
  refine ⟨σ.symm 0, fun c => σ.injective (Subsingleton.elim _ _), (hσ _).1, ?_⟩
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := (Matrix.det_fin_two g.1).symm.trans g.2
  have hm : (g⁻¹ * slopeBasis).1 =
      !![g.1 1 1 + g.1 0 1, -g.1 0 1; -(g.1 1 0 + g.1 0 0), g.1 0 0] := by
    show g.1.adjugate * slopeBasis.1 = _
    rw [Matrix.adjugate_fin_two, slopeBasis, Matrix.mul_fin_two]
    congr! 3 <;> ring_nf
  have hline : ∀ t : ℝ, K.symm (diagonal.curve t) =
      ((-g.1 0 1 / 2, g.1 0 0 / 2) : ℝ × ℝ) + t • latticePoint (g.1 1 1, -g.1 1 0) := fun t => by
    rw [hKx, hm]
    ext <;> simp [diagonal, latticePoint] <;> ring
  have h := (hσ (σ.symm 0)).2
  simp only [hline] at h
  rcases h with h | h
  · exact Or.inl (Words.isStraight_line ⟨g.1 0 1, g.1 0 0, by simp; linear_combination hg⟩
      (W.isReducedWord _) h)
  · refine Or.inr (Words.isStraight_line ⟨-g.1 0 1, -g.1 0 0, by simp; linear_combination hg⟩
      (W.isReducedWord _) (x := (-g.1 0 1 / 2, g.1 0 0 / 2)) ?_)
    convert h using 3 with t
    simp [latticePoint]

/-- **The curve of the solid torus** in all bases of its boundary: one straight line in the
direction of the meridian, with a local system of rank one and multiplicity one or minus one. -/
theorem Code.HasCurves.exists_isStraight {g : SL(2, ℤ)} {W : SignedCurves}
    (h : Code.solid.HasCurves g W) : ∃ c₀, (∀ c, c = c₀) ∧ W.rank c₀ = 1 ∧ |W.mult c₀| = 1 ∧
      (Words.IsStraight ![-g.1 1 0, g.1 1 1] (Words.line (W.word c₀)) ∨
        Words.IsStraight ![g.1 1 0, -g.1 1 1] (Words.line (W.word c₀))) := by
  obtain ⟨c₀, hc, hr, hs⟩ := GraphManifold.exists_isStraight h
  refine ⟨c₀, hc, hr, le_antisymm ((W.abs_mult_le c₀).trans_eq (by rw [hr, Nat.cast_one]))
    (Int.one_le_abs fun h0 => ?_), hs⟩
  -- another solid torus makes it the three-sphere
  let A : Gluing := ⟨!![0, 1; 1, 0], by simp⟩
  let g' : SL(2, ℤ) := ⟨!![0, 1; 1, 0] * g.1 * !![0, 1; 1, 0], by
    rw [Matrix.det_mul, Matrix.det_mul, g.2]
    simp⟩
  have hA : A.1 * g'.1 = g.1 * !![0, 1; 1, 0] := by
    have hS : (!![0, 1; 1, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by decide
    show !![0, 1; 1, 0] * (!![0, 1; 1, 0] * g.1 * !![0, 1; 1, 0]) = _
    rw [← mul_assoc, ← mul_assoc, hS, one_mul]
  obtain ⟨W', hW'⟩ := Code.exists_hasCurves .solid g'
  have h1 := (h.noLSpace_iff hW' hA).not.1 (by rw [noLSpace_solid_iff]; simp [A])
  refine (not_not.1 h1).1.ne' ?_
  rw [SignedCurves.cross, Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun c _ => ?_,
    Int.natAbs_zero]
  rw [hc c, h0, mul_zero, zero_mul]

end FurtherProofs.GraphManifold
