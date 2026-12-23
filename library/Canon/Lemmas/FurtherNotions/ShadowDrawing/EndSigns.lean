/-
The local signs of truncated tetrahedra that are joined by tubes.
-/
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Ends

/-!
# Orientations of balls joined by tubes

Truncated tetrahedra in an oriented 3-manifold are joined by tubes between their triangles.  Each of
them preserves or reverses the orientation, and along a tube these signs are related by the signs of
the permutations of corners at the two ends.

## Main results

* `FurtherNotions.ShadowDrawing.exists_mirror`: the signs of the tetrahedra.
-/

noncomputable section

open Metric Set Topology Filter

open FundamentalShadowLink (Block permBlock slab)

open scoped unitInterval Manifold

namespace FurtherNotions.ShadowDrawing

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
  (o : Manifold.Orientation J M)

/-- A truncated tetrahedron has the same local sign at all points inside. -/
theorem exists_sign_core {b : C(Block, M)} (hb : Function.Injective b)
    (e : EuclideanSpace ℝ (Fin 3) → M) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ y ∈ core, o.HasLocalSign (Function.extend blockCoord b e) y s := by
  have hc := (continuousOn_extend continuous_blockCoord injective_blockCoord b.continuous e).mono
    core_subset
  have hi := (injOn_extend injective_blockCoord hb e).mono core_subset
  have h0 : WithLp.toLp 2 (fun _ => 3 / 4) ∈ core := by
    refine ⟨fun k => ?_, ?_⟩
    · show (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 2
      norm_num
    · rw [Fin.sum_univ_three]
      show (1 : ℝ) < 3 / 4 + 3 / 4 + 3 / 4 ∧ (3 / 4 + 3 / 4 + 3 / 4 : ℝ) < 3
      norm_num
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o isOpen_core hc hi h0
  exact ⟨s, hs.eq_one_or_neg_one, fun y hy => hs.of_isPreconnected (by norm_num) isOpen_core hc hi
    convex_core.isPreconnected subset_rfl h0 hy⟩

variable {o}

/-- **The sign of a tube** that starts at a triangle of a truncated tetrahedron. -/
theorem sign_tube {b : C(Block, M)} (hb : Function.Injective b)
    {t : C(stdSimplex ℝ (Fin 3) × I, M)} (ht : Function.Injective t) {π : Equiv.Perm (Fin 4)}
    (h0 : ∀ w, t (w, 0) = b (permBlock π (slab 1 w)))
    (hbt : ∀ w h p, t (w, h) = b p → h = 0 ∨ h = 1) {e : EuclideanSpace ℝ (Fin 3) → M} {s r : ℤ}
    (hs : ∀ y ∈ core, o.HasLocalSign (Function.extend blockCoord b e) y s)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ nhd) (hz' : 0 < z 0)
    (hr : o.HasLocalSign (Function.extend prismCoord t e) z r) :
    r = -Equiv.Perm.sign π * s := by
  obtain ⟨f, hf, hf', h1, h2⟩ := exists_cross hb ht h0 hbt
  have hl : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0 := by fun_prop
  let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1 / 2, 1 / 3, 1 / 3]
  have ha0 : a 0 < 0 := show (-1 / 2 : ℝ) < 0 by norm_num
  have ha : a ∈ nhd := by
    show (-1 < (-1 / 2 : ℝ) ∧ (-1 / 2 : ℝ) < 1) ∧ 0 < (1 / 3 : ℝ) ∧ 0 < (1 / 3 : ℝ) ∧
      (1 / 3 + 1 / 3 : ℝ) < 1
    norm_num
  -- on the side of the tetrahedron
  have hsa : o.HasLocalSign f a (-Equiv.Perm.sign π * s) := by
    have h3 := hs _ (endMap_mem_core π ha ha0)
    have h4 : (endLinear π).det = ((-Equiv.Perm.sign π : ℤ) : ℝ) := det_endLinear π
    have h5 := Int.units_eq_one_or (Equiv.Perm.sign π)
    have hne : (endLinear π).det ≠ 0 := by
      rw [h4]
      rcases h5 with h | h <;> simp [h]
    let L := (endLinear π).toContinuousLinearEquivOfDetNeZero hne
    rw [endMap_eq] at h3
    refine (h3.comp_linear_add (d := -Equiv.Perm.sign π) L _ ?_).congr ?_
    · rw [show LinearMap.det L.toLinearEquiv.toLinearMap = ((-Equiv.Perm.sign π : ℤ) : ℝ) from h4]
      rcases h5 with h | h <;> simp [h]
    · filter_upwards [isOpen_nhd.mem_nhds ha, (isOpen_lt hl continuous_const).mem_nhds ha0]
        with y hy hy0
      obtain ⟨p, hp, -⟩ := exists_blockCoord_eq π hy (le_of_lt hy0)
      rw [h1 y hy (le_of_lt hy0) p hp, ← injective_blockCoord.extend_apply b e, hp]
      exact congrArg _ (endMap_eq π y).symm
  -- on the side of the tube
  have hrz : o.HasLocalSign f z r := hr.congr <| by
    filter_upwards [isOpen_nhd.mem_nhds hz, (isOpen_lt continuous_const hl).mem_nhds hz']
      with y hy hy0
    obtain ⟨w, k, -, rfl⟩ := exists_prismCoord_eq hy (le_of_lt hy0)
    rw [h2 _ hy, injective_prismCoord.extend_apply]
  exact hrz.unique isOpen_nhd hf hf' hz (hsa.of_isPreconnected (by norm_num) isOpen_nhd hf hf'
    convex_nhd.isPreconnected subset_rfl ha hz)

/-- A tube run backwards has the opposite sign. -/
theorem sign_reverse {t t' : C(stdSimplex ℝ (Fin 3) × I, M)}
    (h : ∀ w k, t' (w, k) = t (w, unitInterval.symm k)) {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℤ}
    (hr : o.HasLocalSign (Function.extend prismCoord t e) (WithLp.toLp 2 ![1 / 2, 1 / 3, 1 / 3])
      r) :
    o.HasLocalSign (Function.extend prismCoord t' e) (WithLp.toLp 2 ![1 / 2, 1 / 3, 1 / 3])
      (-1 * r) := by
  set a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 3, 1 / 3] with ha
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.diagonal ![-1, 1, 1])
  have hdet : A.det = -1 := by
    rw [Matrix.det_toEuclideanCLM, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  let L := A.toContinuousLinearEquivOfDetNeZero (by rw [hdet]; norm_num)
  have hL : ∀ y, L y + WithLp.toLp 2 ![1, 0, 0] = WithLp.toLp 2 ![1 - y 0, y 1, y 2] := fun y => by
    ext k
    show A y k + _ = _
    simp only [A, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    fin_cases k <;> simp
    ring
  have hLa : L a + WithLp.toLp 2 ![1, 0, 0] = a := by
    rw [hL]
    ext k
    fin_cases k <;> simp [ha]
    norm_num
  rw [← hLa] at hr
  refine (hr.comp_linear_add (d := -1) L _ (Or.inr ⟨rfl, ?_⟩)).congr ?_
  · have h2 : LinearMap.det L.toLinearEquiv.toLinearMap = -1 := hdet
    rw [h2]
    norm_num
  · have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0 := by fun_prop
    have ha1 : a ∈ nhd := by
      show (-1 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧ 0 < (1 / 3 : ℝ) ∧ 0 < (1 / 3 : ℝ) ∧
        (1 / 3 + 1 / 3 : ℝ) < 1
      norm_num
    filter_upwards [isOpen_nhd.mem_nhds ha1,
      (isOpen_lt continuous_const h0).mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy hy0
    obtain ⟨w, k, hk, rfl⟩ := exists_prismCoord_eq hy (le_of_lt hy0)
    have h3 : L (prismCoord (w, k)) + WithLp.toLp 2 ![1, 0, 0] =
        prismCoord (w, unitInterval.symm k) := by
      rw [hL]
      ext k
      fin_cases k <;> rfl
    rw [h3, injective_prismCoord.extend_apply, injective_prismCoord.extend_apply, h]

/-- **The orientations of truncated tetrahedra that are joined by tubes.**  Each preserves or
reverses the orientation of the manifold, and the permutations of corners at the two ends of a tube
have equal signs exactly if one tetrahedron preserves it and the other does not. -/
theorem exists_mirror (o : Manifold.Orientation J M) {V E : Type*} {b : V → C(Block, M)}
    (hb : ∀ v, Function.Injective (b v)) {t : E → C(stdSimplex ℝ (Fin 3) × I, M)}
    (ht : ∀ e, Function.Injective (t e)) {π π' : E → Equiv.Perm (Fin 4)} {v v' : E → V}
    (h0 : ∀ e w, t e (w, 0) = b (v e) (permBlock (π e) (slab 1 w)))
    (h1 : ∀ e w, t e (w, 1) = b (v' e) (permBlock (π' e) (slab 1 w)))
    (hbt : ∀ e w k x p, t e (w, k) = b x p → k = 0 ∨ k = 1) :
    ∃ m : V → Bool, ∀ e, Equiv.Perm.sign (π e) = Equiv.Perm.sign (π' e) ↔ m (v e) ≠ m (v' e) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x⟩⟩
  · exact ⟨isEmptyElim, fun e => isEmptyElim (v e)⟩
  let p : EuclideanSpace ℝ (Fin 3) → M := fun _ => b x ⟨fun _ => 1 / 4, by norm_num, by simp⟩
  choose s hs hs' using fun v => exists_sign_core o (hb v) p
  refine ⟨fun v => decide (s v = 1), fun e => ?_⟩
  let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 3, 1 / 3]
  have ha : a ∈ nhd := by
    show (-1 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧ 0 < (1 / 3 : ℝ) ∧ 0 < (1 / 3 : ℝ) ∧
      (1 / 3 + 1 / 3 : ℝ) < 1
    norm_num
  have ha0 : 0 < a 0 := one_half_pos
  have hU : IsOpen (nhd ∩ {y | 0 < y 0}) :=
    isOpen_nhd.inter (isOpen_lt continuous_const (by fun_prop))
  have hsub : nhd ∩ {y | 0 < y 0} ⊆ range prismCoord := fun y hy =>
    let ⟨w, k, _, hw⟩ := exists_prismCoord_eq hy.1 (le_of_lt hy.2)
    ⟨(w, k), hw⟩
  obtain ⟨r, hr⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o hU
    ((continuousOn_extend continuous_prismCoord injective_prismCoord (t e).continuous p).mono hsub)
    ((injOn_extend injective_prismCoord (ht e) p).mono hsub) ⟨ha, ha0⟩
  let t' : C(stdSimplex ℝ (Fin 3) × I, M) := (t e).comp ⟨fun x => (x.1, unitInterval.symm x.2), by
    fun_prop⟩
  have e1 := sign_tube (hb (v e)) (ht e) (h0 e) (fun w k q => hbt e w k _ q) (hs' _) ha ha0 hr
  have e2 := sign_tube (t := t') (π := π' e) (hb (v' e)) (fun x y h => ?_) (fun w => ?_)
    (fun w k q h => ?_) (hs' _) ha ha0 (sign_reverse (fun _ _ => rfl) hr)
  · rw [e1] at e2
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π e)) with h3 | h3 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign (π' e)) with h4 | h4 <;>
      rcases hs (v e) with h5 | h5 <;> rcases hs (v' e) with h6 | h6 <;>
      simp [h3, h4, h5, h6] at e2 ⊢
  · obtain ⟨h2, h3⟩ := Prod.mk.inj (ht e h)
    exact Prod.ext h2 (unitInterval.symm_bijective.injective h3)
  · rw [← h1]
    exact congrArg (fun k => t e (w, k)) unitInterval.symm_zero
  · rcases hbt e w _ _ q h with h2 | h2
    · exact Or.inr (unitInterval.symm_eq_zero.1 h2)
    · exact Or.inl (unitInterval.symm_eq_one.1 h2)

end FurtherNotions.ShadowDrawing
