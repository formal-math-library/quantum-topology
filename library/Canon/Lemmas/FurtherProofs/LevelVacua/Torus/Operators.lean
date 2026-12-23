/-
The operators of the labels on the vacua of the torus.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Diagonal
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Gauge
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.NonZero
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.OperatorMatrix
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.PointEquiv

/-!
# The operators of the labels on the vacua of the torus

Every label acts on the vacua of the torus, by a pair of points with this label and its dual.  In a
basis of vacua which are supported on single labels of a cut, the matrices of these operators are
those of the fusion rules.  The quarter turns of the torus carry these vacua to common eigenvectors.

## Main results

* `LevelVacua.isPairLabelling_innerPair`: the labels of the pair of points.
* `LevelVacua.exists_torusOperators`: the operators.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks Manifold
open ModularFunctor (LabelSet)
open scoped TensorProduct

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ] [Fintype Λ] [DecidableEq Λ] (V : BordismB.ModularFunctor Λ)

omit [Fintype Λ] [DecidableEq Λ] in
/-- **The labels of the two points in the disc.** -/
theorem isPairLabelling_innerPair {κ : CapModel} {φ : CapChart (circleTorus ∅)}
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 1 x))
    {m : (circleTorus {1 / 2}).points} {c : _}
    {G : ((circleTorus {1 / 2}).union (κ.sphere innerPair)).Glueing (sumInl _ _ m)
      (sumInr _ _ (κ.point innerPair)) c (circleTorus {1 / 4, 3 / 4})}
    (hG : G.collapse = φ.collapse κ) {e : Fin 3 ≃ (κ.sphere innerPair).points}
    (h0 : e 0 = κ.point innerPair) (h1 : (e 1).1 = κ.opening !₂[-1 / 2, 0])
    (h2 : (e 2).1 = κ.opening !₂[1 / 2, 0]) (f : ℝ → Λ) :
    IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk _ (![LabelSet.one, f (1 / 4), f (3 / 4)] ∘ e.symm))
      (Z := circleLabeled _ f) G := by
  have hl : ∀ i, (![LabelSet.one, f (1 / 4), f (3 / 4)] ∘ e.symm) (e i) =
      ![LabelSet.one, f (1 / 4), f (3 / 4)] i := fun i => congrArg _ (e.symm_apply_apply i)
  refine label_eq_of_collapse G rfl ((congrArg _ h0.symm).trans ((hl 0).trans
    LabelSet.dual_one.symm)) fun y x hyx => ?_
  obtain ⟨z, hz, hy⟩ := (mem_points_circleTorus_iff_innerPair hφ y.1).1 y.2
  have hx : x.1 = Sum.inr (κ.opening z) := hyx.symm.trans ((congrFun hG y.1).trans
    ((congrArg _ hy.symm).trans (φ.collapse_of_lt_one κ (norm_lt_of_mem_innerPair hz).1)))
  have hv : FlatTorus.lift y.1 0 = squareChart 0 1 1 z 0 := by
    have h := (squareChart_mem one_pos 1 z).1
    rw [← hy, hφ, lift_proj_apply, Int.fract_eq_self.2 ⟨h.1.le, h.2⟩]
  rcases mem_innerPair.1 hz with rfl | rfl
  · obtain rfl : x = sumInr _ _ (e 1) := Subtype.ext (hx.trans (congrArg Sum.inr h1.symm))
    refine (congrArg f (hv.trans ?_)).trans (hl 1).symm
    have h : 2 * 1 * (-1 / 2 : ℝ) = -1 := by norm_num
    simp only [squareChart, Matrix.cons_val_zero, h, Real.arctan_neg, Real.arctan_one]
    field_simp
    norm_num
  · obtain rfl : x = sumInr _ _ (e 2) := Subtype.ext (hx.trans (congrArg Sum.inr h2.symm))
    refine (congrArg f (hv.trans ?_)).trans (hl 2).symm
    have h : 2 * 1 * (1 / 2 : ℝ) = 1 := by norm_num
    simp only [squareChart, Matrix.cons_val_zero, h, Real.arctan_one]
    field_simp
    norm_num

omit [DecidableEq Λ] in
/-- The vacua of the sphere with two dual labels in the disc are a line. -/
private theorem finrank_innerPair {κ : CapModel} (e : Fin 3 ≃ (κ.sphere innerPair).points) {a b : Λ}
    (hab : a = LabelSet.dual b) :
    Module.finrank ℂ (V.obj (Labeled.mk (κ.sphere innerPair) (![LabelSet.one, a, b] ∘ e.symm))) =
      1 := by
  have hS : Surface.IsOfType (κ.sphere innerPair).surface.carrier 0 0 0 :=
    Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
  refine (finrank_obj_three_unit V hS e (congrArg ![LabelSet.one, a, b]
    (e.symm_apply_apply 0))).1 ?_
  show ![LabelSet.one, a, b] (e.symm (e 1)) = LabelSet.dual (![LabelSet.one, a, b] (e.symm (e 2)))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact hab

/-- The centre of the square is off the images of the seam under the quarter turns. -/
private theorem matrixDiffeo_centre_notMem {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : A = quarterTurn ∨ A = quarterTurn⁻¹) (t : ℝ) (ht : t ∈ ({1 / 2} : Finset ℝ)) :
    FlatTorus.matrixDiffeo A⁻¹ (FlatTorus.proj !₂[t, 1 / 2]) ∉ Set.range seam := by
  have h := matrixDiffeo_squareChart_notMem (A := A⁻¹)
    (hA.symm.imp (fun h => by rw [h, inv_inv]) fun h => by rw [h]) 1 0
  rw [squareChart_zero] at h
  rw [Finset.mem_singleton.1 ht]
  norm_num at h ⊢
  exact h

/-- **Operators of the torus with the fusion matrices**, diagonal on the images of the lines of the
cut under the quarter turns. -/
theorem exists_torusOperators (hV : HasSymmetricUnion V) :
    ∃ (b : Module.Basis Λ ℂ (V.obj (torus Λ))) (X : Λ → Module.End ℂ (V.obj (torus Λ))),
      (∀ μ ν, ν ≠ μ → torusComponent V ν (b μ) = 0) ∧
      (∀ a, LinearMap.toMatrix b b (X a) = (fusionMatrix V a).map (Nat.cast : ℕ → ℂ)) ∧
      ∀ A, A = quarterTurn ∨ A = quarterTurn⁻¹ → ∀ a μ, ∃ c : ℂ,
        X a (V.map (torusHom Λ A) (b μ)) = c • V.map (torusHom Λ A) (b μ) := by
  obtain ⟨κ⟩ := nonempty_capModel
  obtain ⟨φ, hφ⟩ := exists_circleDisc one_pos
  let m : (circleTorus {1 / 2}).points :=
    ⟨FlatTorus.proj !₂[1 / 2, 1 / 2],
      mem_points_circleTorus.2 ⟨_, Finset.mem_singleton_self _, rfl⟩⟩
  obtain ⟨c, G, hG, -⟩ := exists_circleTorusGlueing κ one_pos hφ (P := innerPair)
    (M := {1 / 4, 3 / 4}) (fun x hx => norm_lt_of_mem_innerPair hx)
    (by rw [image_innerPair]; norm_num) (p := m)
  obtain ⟨e, h0, h1, h2⟩ := exists_numbering_innerPair κ
  let f : Λ → ℝ → Λ := fun a t => if t < 1 / 2 then LabelSet.dual a else a
  let f' : Λ → ℝ → Λ := fun a t => if t < 1 / 2 then a else LabelSet.dual a
  have hf₁ (a) : f a (1 / 4) = LabelSet.dual a := if_pos (by norm_num)
  have hf₂ (a) : f a (3 / 4) = a := if_neg (by norm_num)
  have hf₁' (a) : f' a (1 / 4) = a := if_pos (by norm_num)
  have hf₂' (a) : f' a (3 / 4) = LabelSet.dual a := if_neg (by norm_num)
  have h (a) := isPairLabelling_innerPair hφ hG h0 h1 h2 (f a)
  have h' (a) := isPairLabelling_innerPair hφ hG h0 h1 h2 (f' a)
  have ht (a) : ∃ t : V.obj (Labeled.mk (κ.sphere innerPair)
      (![LabelSet.one, f a (1 / 4), f a (3 / 4)] ∘ e.symm)), t ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.1
      ((finrank_innerPair V e ((hf₁ a).trans (congrArg _ (hf₂ a).symm))).symm ▸ one_pos)
  have hτ (a) : ∃ τ : Module.Dual ℂ (V.obj (Labeled.mk (κ.sphere innerPair)
      (![LabelSet.one, f' a (1 / 4), f' a (3 / 4)] ∘ e.symm))), τ ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.1 (Subspace.dual_finrank_eq.trans (finrank_innerPair V e
      ((hf₁' a).trans ((LabelSet.dual_dual a).symm.trans (congrArg _ (hf₂' a).symm)))) ▸ one_pos)
  choose t ht using ht
  choose τ hτ using hτ
  obtain ⟨b, u, v, w, hv, hw, hb, hX⟩ := exists_basis_toMatrix_shiftOperator V hV hφ hG hf₁ hf₂ hf₁'
    hf₂' h h' t τ
  obtain ⟨ε, hε, hεA⟩ := exists_pointEquiv V
  have hhalf : ∀ t ∈ ({1 / 2} : Finset ℝ), 0 < t ∧ t < 1 := fun t ht => by
    rw [Finset.mem_singleton.1 ht]
    norm_num
  have hcomp {μ ν : Λ} (hν : ν ≠ μ) : torusComponent V ν (ε.symm (b μ)) = 0 :=
    (hε hhalf _ ν).2 ((congrArg (fun z => V.glueIso (circleGlueing {1 / 2} hhalf)
      (fun _ => LabelSet.one) z ν) (ε.apply_symm_apply (b μ))).trans (hb hhalf μ ν hν))
  have hu (a) : u a ≠ 0 := fun hu => by
    have hy : ε (V.map (torusHom Λ quarterTurn) (ε.symm (b LabelSet.one))) ≠ 0 := fun h0 => by
      have h1 : V.map (torusHom Λ quarterTurn) (ε.symm (b LabelSet.one)) =
        V.map (torusHom Λ quarterTurn) 0 := (ε.injective (h0.trans (map_zero ε).symm)).trans
          (map_zero _).symm
      exact b.ne_zero LabelSet.one (ε.symm.injective
        (((bijective_map V _).injective h1).trans (map_zero ε.symm).symm))
    refine shiftOperator_apply_ne_zero V hφ hG (h a) (h' a) ((hf₁' a).trans (hf₂ a).symm)
      ((hf₂' a).trans (hf₁ a).symm) (ht a) (hτ a) (.inl rfl) (matrixDiffeo_centre_notMem (.inl rfl))
      hy (fun ν hν => hεA _ (.inl rfl) _ _ _ (hcomp hν)) ?_
    have h0 := (LinearMap.toMatrix b b).map_eq_zero_iff.1
      (Matrix.ext fun x y => (hX a x y).trans (by rw [hu, zero_mul, zero_mul, zero_mul]; rfl))
    exact LinearMap.congr_fun h0 _
  obtain ⟨b', X', hb', hX', hev⟩ := exists_basis_toMatrix_eq b _ (fusionMatrix_one V) hu hv hw hX
  have hcomp' {μ ν : Λ} (hν : ν ≠ μ) : torusComponent V ν (ε.symm (b' μ)) = 0 := by
    obtain ⟨c, hc⟩ := hb' μ
    exact (congrArg (torusComponent V ν) ((congrArg ε.symm hc).trans (map_smul ε.symm c _))).trans
      ((map_smul (torusComponent V ν) c _).trans
        ((congrArg (c • ·) (hcomp hν)).trans (smul_zero c)))
  refine ⟨b'.map ε.symm, fun a => ε.symm.conj (X' a), fun μ ν hν => hcomp' hν, fun a => ?_,
    fun A hA a μ => ?_⟩
  · rw [← hX' a]
    ext x y
    simp [LinearMap.toMatrix_apply]
  · obtain ⟨c, hc⟩ := hev (ε (V.map (torusHom Λ A) (ε.symm (b' μ)))) (fun a =>
      exists_shiftOperator_eq_smul V hA hφ hG (h a) (h' a) _ _ (t a) (τ a)
        (matrixDiffeo_centre_notMem hA) fun ν hν => hεA A hA _ _ ν (hcomp' hν)) a
    exact ⟨c, (congrArg ε.symm hc).trans ((map_smul ε.symm c _).trans
      (congrArg (c • ·) (ε.symm_apply_apply _)))⟩

end LevelVacua
