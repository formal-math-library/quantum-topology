/-
The signs of the chosen bases for the product of a point and the line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FurtherParameter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OneEquation

/-!
# The signs of a point times the line

The chosen basis of the product of a point and the line is compared with that of the line, and with
the number one.

## Main result

* `FurtherProofs.InstantonKnot.productSign_mul_lastSign`: **both signs together** are the
  orientation of the line.
-/

open Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The sign of a basis of a line against another one. -/
private theorem sign_det_mul {W : Type*} [AddCommGroup W] [Module ℝ W] {n : ℕ} (hn : n = 1)
    (b c : Basis (Fin n) ℝ W) (f : W →ₗ[ℝ] ℝ) (i : Fin n) :
    (SignType.sign (b.det c) : ℤ) * SignType.sign (f (b i)) = SignType.sign (f (c i)) := by
  subst hn
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h : c 0 = b.det c • b 0 := by
    rw [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply]
    simpa using (b.sum_repr (c 0)).symm
  rw [h, map_smul, smul_eq_mul, sign_mul, SignType.coe_mul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sign of a basis of a point times the line against the number one. -/
private theorem det_eq_snd {p n : ℕ} (hp : p = 0) (e : V ≃L[ℝ] (Fin p → ℝ)) (h : n = p + 1)
    (b : Basis (Fin n) ℝ (V × ℝ)) (i : Fin n) :
    LinearMap.det (b.equivFunL.symm.trans ((e.prodCongr (.refl ℝ ℝ)).trans
      (h ▸ ((ContinuousLinearEquiv.refl ℝ (Fin p → ℝ)).prodCongr
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm).trans (append p 1)))).toLinearMap =
      (b i).2 := by
  subst hp h
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h1 : b.equivFunL.symm (Pi.single 0 1) = b 0 := (b.equivFun_symm_apply _).trans (by simp)
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_one, LinearMap.toMatrix'_apply]
  change append 0 1 (e (b.equivFunL.symm (Pi.single 0 1)).1,
    fun _ => (b.equivFunL.symm (Pi.single 0 1)).2) 0 = _
  rw [h1]
  exact Fin.append_right (e (b 0).1) (fun _ : Fin 1 => (b 0).2) 0

variable [FiniteDimensional ℝ V] [Subsingleton V]

/-- **Both signs of the basis of a point times the line** are together the orientation of the
line. -/
theorem productSign_mul_lastSign : productSign V ℝ * lastSign V = lineSign := by
  have h0 : finrank ℝ (V × ℝ) = finrank ℝ V + 1 := by
    rw [finrank_prod, finrank_self]
  have h1 : finrank ℝ V = 0 := finrank_zero_of_subsingleton
  have h2 : finrank ℝ (V × ℝ) = 1 := by rw [h0, h1]
  have i : Fin (finrank ℝ (V × ℝ)) := ⟨0, h2 ▸ one_pos⟩
  have h3 : lastSign V = SignType.sign (finBasis ℝ (V × ℝ) i).2 :=
    congrArg (fun x => (SignType.sign x : ℤ)) (det_eq_snd h1 (finBasis ℝ V).equivFunL h0 _ i)
  rw [h3, productSign]
  refine (sign_det_mul h2 _ _ (.snd ℝ V ℝ) i).trans ?_
  rw [Basis.reindex_apply]
  generalize (finSumFinEquiv.trans (finCongr _)).symm i = k
  rcases k with k | k
  · exact (Fin.cast h1 k).elim0
  have : Subsingleton (Fin (finrank ℝ ℝ)) := by
    rw [finrank_self]
    infer_instance
  have h4 : (finBasis ℝ ℝ).equivFun 1 k * finBasis ℝ ℝ k = 1 := by
    have h4 := (finBasis ℝ ℝ).sum_equivFun 1
    rwa [Fintype.sum_subsingleton _ k] at h4
  have h5 := congrArg SignType.sign h4
  rw [sign_mul, sign_one] at h5
  rw [lineSign, Fintype.prod_subsingleton _ k]
  have h6 (s t : SignType) (h : s * t = 1) : t = s := by decide +revert
  simp [h6 _ _ h5]

end FurtherProofs.InstantonKnot
