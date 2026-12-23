import Canon.Lemmas.Links.Proofs.PlanarAlgebra.GradedForm
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.GradedProduct

/-!
# The algebras of the boxes of each level and the graded algebras

The boxes of level `k` of a presented planar algebra are lists of slices that lead from `k` points
to `2 n + k` points. They act on a Hilbert space with a vacuum vector, and the operators of their
combinations form a star-algebra with the vacuum state as its trace. This star-algebra is the graded
algebra `Gr_k` of the planar algebra.

## Main definitions

* `Published.Links.LevelBoxes.boxesEquiv`: the combinations of boxes of level `k`, modulo those of
  norm zero, are the graded space.
* `Published.Links.LevelBoxes.levEquiv`: so are the operators of these combinations.

## Main results

* `Published.Links.LevelBoxes.boxesEquiv_mk`: the first isomorphism on a combination of boxes.
* `Published.Links.LevelBoxes.levEquiv_mul`, `Published.Links.LevelBoxes.levEquiv_one`,
  `Published.Links.LevelBoxes.levEquiv_star`, `Published.Links.LevelBoxes.tr_eq_gradedTrace`: the
  second isomorphism respects products, units, adjoints and traces.
-/

noncomputable section

namespace Published.Links.LevelBoxes

open PlanarAlgebraB PlanarAlgebraB.GJS SharedLemmas.PresentedBoxes
open Published.PlanarAlgebra Published.Links.GradedBoxes
open scoped ComplexConjugate

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}

/-! ### The graded space -/

/-- Every list of slices without points above is, up to isotopy, a box of level `k` whose points
above are led around the right. -/
theorem exists_isotopic_nestCaps_append {k n : ℕ} {t : List (Slice L)}
    (ht : Valid false 0 t (2 * (n + k))) : ∃ w : List (Slice L), IsAt k w ∧ deg w = 2 * n ∧
      IsotopicB false 0 (2 * (n + k)) (nestCaps k ++ w) t := by
  have hk : Valid false k (t ++ (nestCups k).map (Slice.shift (2 * n + k))) (2 * n + k) := by
    refine (ht.add_right k).cast (Nat.zero_add k) rfl |>.append ?_
    exact ((valid_nestCups (shade false (2 * n + k)) 0 k).shift 0).cast (by omega) (by omega)
  have hd := deg_of_valid hk
  refine ⟨_, isAt_of_valid hk (by omega), by omega, ?_⟩
  have hv : Valid false 0 (t ++ (nestCaps k).map (Slice.shift (2 * (n + k))) ++
      (nestCups k).map (Slice.shift (2 * n + k))) (2 * (n + k)) := by
    refine (ht.append (b := 2 * (n + k)) (c := 2 * (n + k) + 2 * k) ?_).append ?_
    · exact ((valid_nestCaps (shade false (2 * (n + k))) 0 k).shift 0).cast (by omega) (by omega)
    · exact ((valid_nestCups (shade false (2 * n + k)) 0 k).shift k).cast (by omega) (by omega)
  have h1 := IsotopicB.interchange t ht (nestCaps k) 0 (2 * (n + k)) 0 (by omega) rfl []
    ((nestCups k).map (Slice.shift (2 * n + k)))
    (by simpa only [map_shift_zero, List.nil_append] using hv)
  have h2 := IsotopicB.zigzag_left k (2 * n + k) (2 * (n + k)) (by omega) t []
    (by simpa only [List.append_nil, List.append_assoc] using hv)
  simp only [map_shift_zero, List.nil_append, List.append_nil, List.append_assoc] at h1 h2 ⊢
  exact h1.symm.trans h2

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- Every element of the graded space belongs to a combination of boxes of level `k`. -/
theorem map_gradedBox (h : Std Φ δ) (k : ℕ) :
    (boxes k).map (gradedBox Φ k) = (⊤ : Submodule ℂ (GradedBoxes (Space Φ) k)) := by
  refine Submodule.eq_top_iff'.2 fun a => ?_
  induction a using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | of n z =>
    obtain ⟨z, hz⟩ := z
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have ht := valid_halfTurnWord hw
      obtain ⟨x, hx, hd, hi⟩ := exists_isotopic_nestCaps_append (k := k) ht
      refine ⟨WordCalc.wd x, Submodule.subset_span ⟨x, hx, rfl⟩, ?_⟩
      rw [gradedBox_eq h hx hd hi ht]
      exact congrArg _ (Subtype.ext (boxOf_isotopic h hw (IsotopicB.turn_eq hw).symm).symm)
    | zero => rw [show (⟨0, _⟩ : Space Φ (false, n + k)) = 0 from rfl, map_zero]; exact zero_mem _
    | add x y hx hy hx' hy' =>
      have e : (⟨x + y, add_mem hx hy⟩ : Space Φ (false, n + k)) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, map_add]
      exact add_mem hx' hy'
    | smul c x hx hx' =>
      have e : (⟨c • x, Submodule.smul_mem _ c hx⟩ : Space Φ (false, n + k)) = c • ⟨x, hx⟩ := rfl
      rw [e, ← DirectSum.lof_eq_of ℂ, map_smul]
      exact Submodule.smul_mem _ c hx'

/-- The element of a combination of boxes of level `k` is zero exactly when its norm is zero. -/
theorem gradedBox_eq_zero_iff (h : Std Φ δ) {k : ℕ} {u : V L} (hu : u ∈ boxes k) :
    gradedBox Φ k u = 0 ↔ gram Φ u u = 0 := by
  rw [GradedForm.gram_eq h hu hu]
  refine ⟨fun h0 => by rw [h0, gradedForm_zero_left], fun h0 => by_contra fun hn => ?_⟩
  obtain ⟨r, hr, e⟩ := gradedForm_self_pos (isSubfactor_planarAlgebra h) _ hn
  rw [h0] at e
  exact hr.ne (Complex.ofReal_eq_zero.1 e.symm).symm

/-- The combinations of boxes of level `k` of norm zero. -/
def null (h : Std Φ δ) (k : ℕ) : Submodule ℂ (boxes (L := L) k) where
  carrier := {u | gram Φ u u = 0}
  add_mem' := gram_add_self_eq_zero h
  zero_mem' := gram_zero_left _
  smul_mem' c u hu := by
    change gram Φ (c • u) (c • u) = 0
    rw [gram_smul_left, gram_smul_right, hu, mul_zero, mul_zero]

/-- These are the combinations whose element of the graded space is zero. -/
theorem ker_gradedBox (h : Std Φ δ) (k : ℕ) :
    LinearMap.ker ((gradedBox Φ k).domRestrict (boxes k)) = null h k := by
  ext u
  exact gradedBox_eq_zero_iff h u.2

/-- The space `PlanarAlgebraB.GJS.boxes` of the combinations of boxes of level `k`, modulo the
combinations of norm zero, is the graded space `Published.PlanarAlgebra.GradedBoxes`. -/
def boxesEquiv (h : Std Φ δ) (k : ℕ) :
    (boxes (L := L) k ⧸ null h k) ≃ₗ[ℂ] GradedBoxes (Space Φ) k :=
  Submodule.quotEquivOfEq _ _ (ker_gradedBox h k).symm ≪≫ₗ
    ((gradedBox Φ k).domRestrict (boxes k)).quotKerEquivOfSurjective (by
      rw [← LinearMap.range_eq_top, LinearMap.range_domRestrict, map_gradedBox h])

/-- **The graded space.** The isomorphism between the space `PlanarAlgebraB.GJS.boxes` of boxes of
level `k`, modulo the null space, and `Published.PlanarAlgebra.GradedBoxes` leads the points above a
box around its right side. -/
theorem boxesEquiv_mk (h : Std Φ δ) {k : ℕ} (u : boxes (L := L) k) :
    boxesEquiv h k (Submodule.Quotient.mk u) = gradedBox Φ k u :=
  rfl

/-! ### The algebra of a level -/

variable {k : ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

/-- The product of the operators of two combinations of boxes is the operator of a combination whose
element of the graded space is the product of the elements. -/
theorem gradedMul_gradedBox (R : IsRep Φ vec π) (h : Std Φ δ) {u v : V L} (hu : u ∈ boxes k)
    (hv : v ∈ boxes k) : ∃ w ∈ boxes k, piL π w = piL π u * piL π v ∧
      gradedBox Φ k w = gradedMul (planarAlgebra h) (gradedBox Φ k u) (gradedBox Φ k v) := by
  have hO := isSubfactor_planarAlgebra h
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y, hy, rfl⟩ := hv
      refine ⟨lmul x (WordCalc.wd y), ?_, ?_,
        GradedProduct.gradedBox_lmul h hx (Submodule.subset_span ⟨y, hy, rfl⟩)⟩
      · rw [lmul_wd x ⟨k, hy⟩]
        refine sum_mem fun i hi => Submodule.subset_span ⟨_, ?_, rfl⟩
        rw [Finset.mem_range] at hi
        exact isAt_mulW hx hy (by omega) (by omega)
      · rw [lmul_wd x ⟨k, hy⟩, map_sum, piL_wd, piL_wd, R.pi_mul h hx hy]
        exact Finset.sum_congr rfl fun i _ => piL_wd π _
    | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
    | add v v' _ _ hv hv' =>
      obtain ⟨w, hw, e, e'⟩ := hv
      obtain ⟨w', hw', f, f'⟩ := hv'
      exact ⟨w + w', add_mem hw hw', by rw [map_add, map_add, mul_add, e, f],
        by rw [map_add, map_add, gradedMul_add_right hO, e', f']⟩
    | smul c v _ hv =>
      obtain ⟨w, hw, e, e'⟩ := hv
      exact ⟨c • w, Submodule.smul_mem _ _ hw, by rw [map_smul, map_smul, mul_smul_comm, e],
        by rw [map_smul, map_smul, gradedMul_smul_right hO, e']⟩
  | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
  | add v v' _ _ hv hv' =>
    obtain ⟨w, hw, e, e'⟩ := hv
    obtain ⟨w', hw', f, f'⟩ := hv'
    exact ⟨w + w', add_mem hw hw', by rw [map_add, map_add, add_mul, e, f],
      by rw [map_add, map_add, gradedMul_add_left hO, e', f']⟩
  | smul c v _ hv =>
    obtain ⟨w, hw, e, e'⟩ := hv
    exact ⟨c • w, Submodule.smul_mem _ _ hw, by rw [map_smul, map_smul, smul_mul_assoc, e],
      by rw [map_smul, map_smul, gradedMul_smul_left hO, e']⟩

/-- The adjoint of the operator of a combination of boxes is the operator of a combination whose
element of the graded space is the adjoint of the element. -/
theorem dagger_gradedBox (R : IsRep Φ vec π) (h : Std Φ δ) {u : V L} (hu : u ∈ boxes k) :
    ∃ w ∈ boxes k, piL π w = star (piL π u) ∧
      gradedBox Φ k w = dagger (planarAlgebra h) (gradedBox Φ k u) := by
  have hO := isSubfactor_planarAlgebra h
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    exact ⟨_, Submodule.subset_span ⟨_, isAt_starW hx, rfl⟩,
      by rw [piL_wd, piL_wd, R.star_pi x ⟨k, hx⟩], GradedProduct.gradedBox_starW h hx⟩
  | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
  | add v v' _ _ hv hv' =>
    obtain ⟨w, hw, e, e'⟩ := hv
    obtain ⟨w', hw', f, f'⟩ := hv'
    exact ⟨w + w', add_mem hw hw', by rw [map_add, map_add, star_add, e, f],
      by rw [map_add, map_add, dagger_add hO, e', f']⟩
  | smul c v _ hv =>
    obtain ⟨w, hw, e, e'⟩ := hv
    exact ⟨conj c • w, Submodule.smul_mem _ _ hw, by rw [map_smul, map_smul, star_smul, e]; rfl,
      by rw [map_smul, map_smul, dagger_smul hO, e']⟩

/-- The operators of the combinations of boxes of level `k`. -/
def levMap (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) : boxes (L := L) k →ₗ[ℂ] R.lev h k where
  toFun u := ⟨R.elt h u, (R.mem_lev_iff h).2 ⟨u, u.2, rfl⟩⟩
  map_add' u v := Subtype.ext (R.elt_add h u.2 v.2)
  map_smul' c u := Subtype.ext (R.elt_smul h c u.2)

/-- Every operator of level `k` is the operator of a combination of boxes of level `k`. -/
theorem levMap_surjective (R : IsRep Φ vec π) (h : Std Φ δ) :
    Function.Surjective (levMap R h k) := fun a => by
  obtain ⟨u, hu, e⟩ := (R.mem_lev_iff h).1 a.2
  exact ⟨⟨u, hu⟩, Subtype.ext e.symm⟩

/-- Two operators of level `k` are equal when they are equal on the Hilbert space. -/
theorem lev_ext (R : IsRep Φ vec π) (h : Std Φ δ) {a b : R.lev h k}
    (e : ((a : (R.data h).alg) : K →L[ℂ] K) = ((b : (R.data h).alg) : K →L[ℂ] K)) : a = b :=
  Subtype.ext (Subtype.ext e)

/-- The operator of a combination of boxes is zero exactly when its element of the graded space is
zero. -/
theorem ker_levMap (R : IsRep Φ vec π) (h : Std Φ δ) :
    LinearMap.ker (levMap R h k) = LinearMap.ker ((gradedBox Φ k).domRestrict (boxes k)) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.domRestrict_apply,
    gradedBox_eq_zero_iff h u.2, ← R.inner_vec, inner_self_eq_zero, ← R.piL_eq_zero_iff h u.2,
    ← R.coe_elt h u.2]
  exact ⟨fun e => by rw [show R.elt h u = 0 from congrArg Subtype.val e]; rfl,
    fun e => lev_ext R h e⟩

/-- The algebra `PlanarAlgebraB.GJS.IsRep.lev` of the operators of level `k` is the graded space
`Published.PlanarAlgebra.GradedBoxes`. -/
def levEquiv (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) :
    R.lev h k ≃ₗ[ℂ] GradedBoxes (Space Φ) k :=
  ((levMap R h k).quotKerEquivOfSurjective (levMap_surjective R h)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_levMap R h) ≪≫ₗ
      ((gradedBox Φ k).domRestrict (boxes k)).quotKerEquivOfSurjective (by
        rw [← LinearMap.range_eq_top, LinearMap.range_domRestrict, map_gradedBox h])

/-- The operator of a combination of boxes corresponds to its element of the graded space. -/
theorem levEquiv_eq (R : IsRep Φ vec π) (h : Std Φ δ) {a : R.lev h k} {u : V L}
    (hu : u ∈ boxes k) (ha : ((a : (R.data h).alg) : K →L[ℂ] K) = piL π u) :
    levEquiv R h k a = gradedBox Φ k u := by
  obtain rfl : levMap R h k ⟨u, hu⟩ = a := lev_ext R h ((R.coe_elt h hu).trans ha.symm)
  have e : ((levMap R h k).quotKerEquivOfSurjective (levMap_surjective R h)).symm
      (levMap R h k ⟨u, hu⟩) = Submodule.Quotient.mk ⟨u, hu⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [levEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, e]
  rfl

/-- Every operator of level `k` is the operator of a combination of boxes of level `k`, on the
Hilbert space. -/
theorem exists_coe_eq (R : IsRep Φ vec π) (h : Std Φ δ) (a : R.lev h k) :
    ∃ u ∈ boxes k, ((a : (R.data h).alg) : K →L[ℂ] K) = piL π u := by
  obtain ⟨u, hu, e⟩ := (R.mem_lev_iff h).1 a.2
  exact ⟨u, hu, by rw [e, R.coe_elt h hu]⟩

/-- **The algebra of a level.** The isomorphism between the algebra `PlanarAlgebraB.GJS.IsRep.lev`
of the operators of level `k` and the graded space carries the product of operators to
`Published.PlanarAlgebra.gradedMul`. -/
theorem levEquiv_mul (R : IsRep Φ vec π) (h : Std Φ δ) (a b : R.lev h k) :
    levEquiv R h k (a * b) =
      gradedMul (planarAlgebra h) (levEquiv R h k a) (levEquiv R h k b) := by
  obtain ⟨u, hu, ea⟩ := exists_coe_eq R h a
  obtain ⟨v, hv, eb⟩ := exists_coe_eq R h b
  obtain ⟨w, hw, e, e'⟩ := gradedMul_gradedBox R h hu hv
  rw [levEquiv_eq R h hu ea, levEquiv_eq R h hv eb, ← e']
  refine levEquiv_eq R h hw (Eq.trans ?_ e.symm)
  rw [← ea, ← eb]
  rfl

/-- It carries the adjoint of an operator to `Published.PlanarAlgebra.dagger`. -/
theorem levEquiv_star (R : IsRep Φ vec π) (h : Std Φ δ) (a : R.lev h k) :
    levEquiv R h k (star a) = dagger (planarAlgebra h) (levEquiv R h k a) := by
  obtain ⟨u, hu, ea⟩ := exists_coe_eq R h a
  obtain ⟨w, hw, e, e'⟩ := dagger_gradedBox R h hu
  rw [levEquiv_eq R h hu ea, ← e']
  refine levEquiv_eq R h hw (Eq.trans ?_ e.symm)
  rw [← ea]
  rfl

/-- It carries the identity to the unit of the planar algebra. -/
theorem levEquiv_one (R : IsRep Φ vec π) (h : Std Φ δ) :
    levEquiv R h k 1 = DirectSum.of (fun n => Space Φ (false, n + k)) 0
      ((planarAlgebra h).unit false (0 + k)) := by
  have e := levEquiv_mul R h 1 ((levEquiv R h k).symm
    (DirectSum.of (fun n => Space Φ (false, n + k)) 0 ((planarAlgebra h).unit false (0 + k))))
  rw [one_mul, LinearEquiv.apply_symm_apply, gradedMul_one (isSubfactor_planarAlgebra h)] at e
  exact e.symm

/-- **The trace.** On the operators of level `k` the trace of `PlanarAlgebraB.GJS.IsRep.data`, the
vacuum state, is the trace `Published.PlanarAlgebra.gradedTrace` of the corresponding elements of
the graded space. -/
theorem tr_eq_gradedTrace (R : IsRep Φ vec π) (h : Std Φ δ) (a : R.lev h k) :
    (R.data h).tr a = gradedTrace (planarAlgebra h) (levEquiv R h k a) := by
  have hO := isSubfactor_planarAlgebra h
  obtain ⟨u, hu, ea⟩ := exists_coe_eq R h a
  have h1 : (1 : V L) ∈ boxes k := Submodule.subset_span ⟨[], isAt_nil k, rfl⟩
  have e1 : levEquiv R h k 1 = gradedBox Φ k 1 := levEquiv_eq R h h1 R.piL_one.symm
  have e2 := levEquiv_mul R h (star 1) a
  rw [levEquiv_star, star_one, one_mul] at e2
  rw [e2, gradedTrace_dagger_gradedMul hO, levEquiv_eq R h hu ea, e1, ← GradedForm.gram_eq h h1 hu,
    ← R.inner_vec, ← R.piL_vec_one hu, ← ea]
  rfl

/-- Every operator of `PlanarAlgebraB.GJS.IsRep.data` belongs to some level. -/
theorem exists_mem_lev (R : IsRep Φ vec π) (h : Std Φ δ) (a : (R.data h).alg) :
    ∃ k, a ∈ R.lev h k :=
  R.exists_mem_levelAlg h a.2

end Published.Links.LevelBoxes
