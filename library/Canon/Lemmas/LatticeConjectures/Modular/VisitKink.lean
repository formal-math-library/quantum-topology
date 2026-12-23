/-
A pair that changes the order of its strings.
-/
import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingSwing
import Canon.Lemmas.LatticeConjectures.Modular.Mirror

/-!
# A pair that changes the order of its strings

The two creations of a pair of strings differ by a crossing and the topological spin: the first
string passed over the second one gives the conjugate spin, passed under it the spin.  The same
holds for the two annihilations.

## Main results

* `LatticeConjectures.Modular.labelCoevaluation_comp_braiding`
* `LatticeConjectures.Modular.labelCoevaluation_comp_braiding_inv`
* `LatticeConjectures.Modular.braiding_inv_comp_labelEvaluation`
* `LatticeConjectures.Modular.braiding_comp_adjointHom_labelCoevaluation`
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- A creation exchanged by matrices is the creation in the other order times its entry. -/
theorem labelCoevaluation_comp_exchange (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ) (s : M) :
    labelCoevaluation s ≫ exchange R (simpleObj T s) (simpleObj T (T.dual s)) =
      ((√(T.qdim s) : ℂ) * R s (T.dual s) T.one (T.cup s) (T.cupRev s) *
        star ((√(T.qdim s) : ℂ) * zigzagAmplitude T s)) • adjointHom (labelEvaluation s) := by
  have := T.subsingleton_V_one (T.dual s) s
  have hne : ((√(T.qdim s) : ℂ) * zigzagAmplitude T s) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (T.qdim_pos s))) (T.duality s)
  rw [labelCoevaluation, labelEvaluation, adjointHom_smul, adjointHom_adjointHom,
    Linear.smul_comp]
  erw [FusionTheory.Braiding.splitting_comp_exchange]
  rw [Fintype.sum_subsingleton _ (T.cupRev s)]
  erw [smul_smul, smul_smul]
  congr 1
  rw [star_inv₀, mul_assoc, mul_inv_cancel₀ (fun h => hne (star_eq_zero.1 h)), mul_one]

/-- The first string of a created pair passed over the second. -/
theorem labelCoevaluation_comp_braiding (s : M) :
    letI := B.braidedCategory
    labelCoevaluation s ≫ (β_ (simpleObj T s) (simpleObj T (T.dual s))).hom =
      star (T.topologicalSpin B s) • adjointHom (labelEvaluation s) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  refine Eq.trans ?_ ((labelCoevaluation_comp_exchange B.R s).trans (congrArg (· • _) ?_))
  · exact congrArg (_ ≫ ·) (B.crossing_hom true _ _)
  have h := B.topologicalSpin_mul_R (T.cup s) (T.cupRev s)
  have hz := T.norm_zigzag (T.cup s) (T.cupRev s)
  have hd := T.qdim_pos s
  have hθ : B.R s (T.dual s) T.one (T.cup s) (T.cupRev s) =
      star (T.topologicalSpin B s) * ((T.qdim s : ℂ) * zigzagAmplitude T s) := by
    rw [← h, ← mul_assoc, B.star_topologicalSpin_mul, one_mul]
  have hsq : (√(T.qdim s) : ℂ) * (√(T.qdim s) : ℂ) = (T.qdim s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
  have hzz : zigzagAmplitude T s * star (zigzagAmplitude T s) = (((T.qdim s)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    exact congrArg (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) hz
  rw [hθ, star_mul', show star (√(T.qdim s) : ℂ) = (√(T.qdim s) : ℂ) from Complex.conj_ofReal _]
  calc _ = star (T.topologicalSpin B s) * ((√(T.qdim s) : ℂ) * (√(T.qdim s) : ℂ) *
        (T.qdim s : ℂ) * (zigzagAmplitude T s * star (zigzagAmplitude T s))) := by ring
    _ = _ := by
      have hdC : (T.qdim s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
      rw [hsq, hzz]
      push_cast
      field_simp

/-- The first string of a created pair passed under the second. -/
theorem labelCoevaluation_comp_braiding_inv (s : M) :
    letI := B.braidedCategory
    labelCoevaluation s ≫ (β_ (simpleObj T (T.dual s)) (simpleObj T s)).inv =
      T.topologicalSpin B s • adjointHom (labelEvaluation s) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  refine Eq.trans ?_ ((labelCoevaluation_comp_exchange B.clockwise s).trans
    (congrArg (· • _) ?_))
  · exact congrArg (_ ≫ ·) (B.crossing_hom false _ _)
  have hR : B.clockwise s (T.dual s) T.one (T.cup s) (T.cupRev s) =
      star (B.R (T.dual s) s T.one (T.cupRev s) (T.cup s)) := rfl
  have hF := T.F_zigzag_star s
  have hz := T.norm_zigzag (T.cup s) (T.cupRev s)
  have hd := T.qdim_pos s
  have hθ : B.R (T.dual s) s T.one (T.cupRev s) (T.cup s) =
      star (T.topologicalSpin B s) * ((T.qdim s : ℂ) * star (zigzagAmplitude T s)) := by
    have h := B.topologicalSpin_mul_R (T.cupRev s) (T.cup s)
    rw [B.topologicalSpin_dual, qdim_dual, hF] at h
    rw [← h, ← mul_assoc, B.star_topologicalSpin_mul, one_mul]
  have hsq : (√(T.qdim s) : ℂ) * (√(T.qdim s) : ℂ) = (T.qdim s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
  have hzz : zigzagAmplitude T s * star (zigzagAmplitude T s) = (((T.qdim s)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    exact congrArg (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) hz
  rw [hR, hθ]
  simp only [star_mul', star_star, show ∀ x : ℝ, star (x : ℂ) = (x : ℂ) from Complex.conj_ofReal]
  calc _ = T.topologicalSpin B s * ((√(T.qdim s) : ℂ) * (√(T.qdim s) : ℂ) *
        (T.qdim s : ℂ) * (zigzagAmplitude T s * star (zigzagAmplitude T s))) := by ring
    _ = _ := by
      have hdC : (T.qdim s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
      rw [hsq, hzz]
      push_cast
      field_simp

/-- The annihilation of a pair with the first string passed over the second. -/
theorem braiding_comp_adjointHom_labelCoevaluation (s : M) :
    letI := B.braidedCategory
    (β_ (simpleObj T (T.dual s)) (simpleObj T s)).hom ≫ adjointHom (labelCoevaluation s) =
      star (T.topologicalSpin B s) • labelEvaluation s := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h := congrArg adjointHom (labelCoevaluation_comp_braiding_inv B s)
  rwa [adjointHom_comp, adjointHom_braiding_inv B, adjointHom_smul, adjointHom_adjointHom] at h

/-- The annihilation of a pair with the crossing before it: the exit below, the entry above. -/
theorem braiding_inv_comp_labelEvaluation (s : M) :
    letI := B.braidedCategory
    (β_ (simpleObj T (T.dual s)) (simpleObj T s)).inv ≫ labelEvaluation s =
      T.topologicalSpin B s • adjointHom (labelCoevaluation s) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [Iso.inv_comp_eq, Linear.comp_smul, braiding_comp_adjointHom_labelCoevaluation, smul_smul,
    mul_comm, B.star_topologicalSpin_mul, one_smul]

end LatticeConjectures.Modular
