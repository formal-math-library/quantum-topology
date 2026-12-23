/-
The complement of the cylinders of a concordance in ℝ⁴ minus the origin.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionConvex
import Canon.Lemmas.Knot.ConcordanceComplement.EndTube
import Canon.Lemmas.SingularHomology.TubeCoreComplement
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complement of the cylinders of a concordance

The tubes around the cylinders give open embeddings into `ℝ⁴` minus the origin, whose cores are the
cylinders. The sphere minus either link enters the complement as a small or a large sphere, and
there the boundary torus of an end of a tube is homotopic to the torus around the cylinder.

## Main definitions and results

* `Knot.CylinderTubes.embedding`: the open tubes, the disc squeezed from the plane.
* `Knot.CylinderTubes.exists_height`: spheres far out on either side.
* `Knot.CylinderTubes.mem_core_of_smul_eq`: they meet the cylinders only in the cone over the link.
* `Knot.CylinderTubes.homotopic_torus`: their tori are homotopic to those of the cylinders.
-/

open Set Metric Topology
open scoped unitInterval

namespace Knot

namespace CylinderTubes

variable {m : ℕ} {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  (T : CylinderTubes C)

/-- The tube around the `i`-th cylinder as a map of the circle times the line times the plane into
`ℝ⁴` minus the origin. -/
noncomputable def embedding (i : Fin m) (x : Circle × ℝ × ℂ) :
    ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
  ⟨T.toFun i (x.1, x.2.1, (Homeomorph.unitBall x.2.2 : ℂ)),
    T.ne_zero i _ (mem_ball_zero_iff.1 (Homeomorph.unitBall x.2.2).2)⟩

/-- On the unit circle the squeezed disc coordinate is the scaled one. -/
theorem coe_unitBall_circle (w : Circle) :
    ((Homeomorph.unitBall (w : ℂ)) : ℂ) = (√2)⁻¹ • (w : ℂ) := by
  change (√(1 + ‖(w : ℂ)‖ ^ 2))⁻¹ • (w : ℂ) = _
  rw [Circle.norm_coe]
  norm_num

/-- The squeezed tubes are open embeddings. -/
theorem isOpenEmbedding_embedding (i : Fin m) : IsOpenEmbedding (T.embedding i) := by
  let g : Circle × ℝ × ℂ → Circle × ℝ × ℂ :=
    fun x => (x.1, x.2.1, (Homeomorph.unitBall x.2.2 : ℂ))
  have hg : IsOpenEmbedding g := IsOpenEmbedding.id.prodMap
    (IsOpenEmbedding.id.prodMap
      ((isOpen_ball.isOpenEmbedding_subtypeVal).comp Homeomorph.unitBall.isOpenEmbedding))
  have hlt : ∀ x, ‖(g x).2.2‖ < 1 := fun x => mem_ball_zero_iff.1 (Homeomorph.unitBall x.2.2).2
  have hval : (Subtype.val ∘ T.embedding i) = T.toFun i ∘ g := rfl
  have hc : Continuous (T.embedding i) :=
    ((T.continuous i).comp hg.continuous).subtype_mk _
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc (fun x y h => ?_) fun U hU => ?_
  · exact hg.injective (T.injective i i _ _ (hlt x) (hlt y) (congrArg Subtype.val h)).2
  · have h : T.embedding i '' U = Subtype.val ⁻¹' (T.toFun i '' (g '' U)) := by
      rw [← image_comp, ← hval, image_comp, preimage_image_eq _ Subtype.val_injective]
    rw [h]
    refine (T.isOpen_image i _ (hg.isOpenMap U hU) ?_).preimage continuous_subtype_val
    rintro _ ⟨x, -, rfl⟩
    exact hlt x

/-- Different tubes are disjoint. -/
theorem pairwise_disjoint_embedding :
    Pairwise (Function.onFun Disjoint fun i => range (T.embedding i)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hij (T.injective i j _ _ (mem_ball_zero_iff.1 (Homeomorph.unitBall x.2.2).2)
    (mem_ball_zero_iff.1 (Homeomorph.unitBall y.2.2).2) (congrArg Subtype.val hy.symm)).1

/-- The core of an embedding is the cylinder. -/
theorem embedding_core (i : Fin m) (t u : ℝ) :
    (T.embedding i (Circle.exp t, u, 0) : EuclideanSpace ℝ (Fin 4)) = C.toFun i (t, u) := by
  simp only [embedding, Homeomorph.coe_unitBall_apply_zero, T.core]

/-- The cylinders are closed in `ℝ⁴` minus the origin. -/
theorem isClosed_image_core (i : Fin m) : IsClosed (T.embedding i '' {x | x.2.2 = 0}) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  have hpos : 0 < ‖(y : EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.2 y.2
  set r := ‖(y : EuclideanSpace ℝ (Fin 4))‖
  set B := |Real.log r| + 2
  let K : Set ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    (fun x : Circle × ℝ => T.embedding i (x.1, x.2, 0)) '' (univ ×ˢ Icc (-B) B)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image
    ((T.isOpenEmbedding_embedding i).continuous.comp (by fun_prop))
  let N : Set ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    {v | r / 2 < ‖(v : EuclideanSpace ℝ (Fin 4))‖ ∧ ‖(v : EuclideanSpace ℝ (Fin 4))‖ < 2 * r}
  have hnc : Continuous fun v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) =>
      ‖(v : EuclideanSpace ℝ (Fin 4))‖ := continuous_subtype_val.norm
  have hN : IsOpen N := (isOpen_lt continuous_const hnc).inter (isOpen_lt hnc continuous_const)
  refine Filter.mem_of_superset ((hN.sdiff hK.isClosed).mem_nhds
    ⟨⟨by linarith, by linarith⟩, fun h => hy ?_⟩) fun v hv hv' => ?_
  · obtain ⟨⟨z, u⟩, -, rfl⟩ := h
    exact ⟨(z, u, 0), rfl, rfl⟩
  · obtain ⟨⟨z, u, w⟩, hw, rfl⟩ := hv'
    obtain rfl : w = 0 := hw
    refine hv.2 ⟨(z, u), ⟨trivial, ?_⟩, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨h1, h2⟩ := hv.1
    rw [T.embedding_core] at h1 h2
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp two_pos]
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hnorm : ∀ v, (v ≤ 0 ∨ 1 ≤ v) → ‖C.toFun i (t, v)‖ = Real.exp v := by
      rintro v (hv | hv)
      · rw [C.apply_of_lt i t v (hv.trans_lt C.ε_pos), norm_smul, C.norm_bottom, mul_one,
          Real.norm_of_nonneg (Real.exp_pos v).le]
      · rw [C.apply_of_gt i t v (by linarith [C.ε_pos]), norm_smul, C.norm_top, mul_one,
          Real.norm_of_nonneg (Real.exp_pos v).le]
    have hlr := le_abs_self (Real.log r)
    have hlr' := neg_abs_le (Real.log r)
    constructor <;> by_contra hu <;> push Not at hu
    · rw [hnorm u (Or.inl (by linarith [abs_nonneg (Real.log r)]))] at h1
      have := Real.log_lt_log (by positivity) h1
      rw [Real.log_exp, Real.log_div hpos.ne' two_ne_zero] at this
      linarith
    · rw [hnorm u (Or.inr (by linarith [abs_nonneg (Real.log r)]))] at h2
      have := Real.log_lt_log (Real.exp_pos u) h2
      rw [Real.log_exp, Real.log_mul two_ne_zero hpos.ne'] at this
      linarith

/-- Far out on either side there are spheres beyond the shrunk ends of all tubes. -/
theorem exists_height (u s : ℝ) (hs : s * s = 1) :
    ∃ a : ℝ, 0 < s * (a - u) ∧ ∀ i (x : Circle × Circle), 0 ≤ s *
      (a - Real.log ‖T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))‖) := by
  have h : ∀ i, ∃ B, ∀ x : Circle × Circle,
      |Real.log ‖T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))‖| ≤ B := by
    intro i
    have hc : Continuous fun x : Circle × Circle =>
        |Real.log ‖T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))‖| :=
      (((T.continuous i).comp (by fun_prop : Continuous fun x : Circle × Circle =>
        (x.1, u, (√2)⁻¹ • (x.2 : ℂ)))).norm.log fun x => norm_ne_zero_iff.2
          (T.ne_zero i _ (norm_inv_sqrt_two_smul_lt (Circle.norm_coe x.2).le))).abs
    obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
    exact ⟨B, fun x => hB ⟨x, rfl⟩⟩
  choose B hB using h
  refine ⟨u + s * (∑ i, |B i| + |u| + 1), ?_, fun i x => ?_⟩
  · rw [add_sub_cancel_left, ← mul_assoc, hs, one_mul]
    positivity
  · set l := Real.log ‖T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))‖
    have h1 := (hB i x).trans ((le_abs_self (B i)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i)))
    rw [mul_sub, mul_add, ← mul_assoc, hs, one_mul]
    have h2 : |s| = 1 := by
      rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> simp
    have h3 := le_abs_self (s * l)
    have h4 := neg_abs_le (s * u)
    rw [abs_mul, h2, one_mul] at h3 h4
    linarith

/-- A sphere far out on one side meets a cylinder only over the core of that end. -/
theorem mem_core_of_smul_eq {u s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) {a : ℝ}
    (ha : 0 < s * (a - u)) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {i : Fin m}
    {x : Circle × ℝ × ℂ} (hx : x.2.2 = 0)
    (h : (T.embedding i x : EuclideanSpace ℝ (Fin 4)) = Real.exp a • (y : EuclideanSpace ℝ (Fin 4))) :
    y ∈ range fun t => T.endTube i u (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  obtain ⟨z, v, w⟩ := x
  obtain rfl : w = 0 := hx
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  rw [T.embedding_core] at h
  refine ⟨t, Subtype.ext ?_⟩
  have hn := congrArg norm h
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos a).le, norm_eq_of_mem_sphere, mul_one] at hn
  have hb : v ≤ 0 → ‖C.toFun i (t, v)‖ = Real.exp v := fun hv => by
    rw [C.apply_of_lt i t v (hv.trans_lt C.ε_pos), norm_smul, C.norm_bottom, mul_one,
      Real.norm_of_nonneg (Real.exp_pos v).le]
  have ht : 1 ≤ v → ‖C.toFun i (t, v)‖ = Real.exp v := fun hv => by
    rw [C.apply_of_gt i t v (by linarith [C.ε_pos]), norm_smul, C.norm_top, mul_one,
      Real.norm_of_nonneg (Real.exp_pos v).le]
  have hsame : v = a := by
    rcases le_or_gt v 0 with hv | hv
    · rw [hb hv] at hn
      exact Real.exp_injective hn
    rcases le_or_gt 1 v with hv' | hv'
    · rw [ht hv'] at hn
      exact Real.exp_injective hn
    obtain ⟨h1, h2⟩ := C.norm_mem i t v hv hv'
    rw [hn, Real.one_lt_exp_iff] at h1
    rw [hn, Real.exp_lt_exp] at h2
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  subst hsame
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [C.apply_of_lt i t v (by linarith [C.ε_pos])] at h
    rw [T.endTube_core_zero]
    exact smul_right_injective _ (Real.exp_pos v).ne' h
  · rw [C.apply_of_gt i t v (by linarith [C.ε_pos])] at h
    rw [T.endTube_core_one]
    exact smul_right_injective _ (Real.exp_pos v).ne' h

/-- The boundary torus of an end, on a sphere far out, is homotopic to the torus of the cylinder
in every set that contains the punctured tube. -/
theorem homotopic_torus {u s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) {a : ℝ} {i : Fin m}
    (ha : ∀ x : Circle × Circle, 0 ≤ s *
      (a - Real.log ‖T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))‖))
    {Y : Set ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))}
    (hY : ∀ x : Circle × ℝ × ℂ, x.2.2 ≠ 0 → T.embedding i x ∈ Y)
    (f g : C(Circle × Circle, ↥Y))
    (hf : ∀ x, ((f x).1 : EuclideanSpace ℝ (Fin 4)) = Real.exp a •
      (T.endTube i u (torusInclusion x) : EuclideanSpace ℝ (Fin 4)))
    (hg : ∀ x, (g x).1 = T.embedding i (x.1, 0, x.2)) : f.Homotopic g := by
  let ρ : Circle × Circle → ℝ := fun x => ‖T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))‖
  have hρ : ∀ x, 0 < ρ x := fun x => norm_pos_iff.2
    (T.ne_zero i _ (norm_inv_sqrt_two_smul_lt (Circle.norm_coe x.2).le))
  have hρc : Continuous fun x => Real.log (ρ x) :=
    ((T.continuous i).comp (by fun_prop : Continuous fun x : Circle × Circle =>
      (x.1, u, (√2)⁻¹ • (x.2 : ℂ)))).norm.log fun x => (hρ x).ne'
  let H : C(I × (Circle × Circle), Circle × ℝ × ℂ) :=
    ⟨fun ξ => (ξ.2.1, (1 - (ξ.1 : ℝ)) * (u + (a - Real.log (ρ ξ.2))), ξ.2.2),
      (continuous_snd.fst).prodMk ((((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_const.add (continuous_const.sub (hρc.comp continuous_snd)))).prodMk
            (continuous_subtype_val.comp continuous_snd.snd))⟩
  refine ⟨⟨⟨fun ξ => ⟨T.embedding i (H ξ), hY _ (Circle.coe_ne_zero ξ.2.2)⟩,
    ((T.isOpenEmbedding_embedding i).continuous.comp H.continuous).subtype_mk _⟩, fun x => ?_,
    fun x => ?_⟩⟩
  · refine Subtype.ext (Subtype.ext ?_)
    have h1 : (1 - ((0 : I) : ℝ)) * (u + (a - Real.log (ρ x))) = u + (a - Real.log (ρ x)) := by
      simp
    change T.toFun i (x.1, (1 - ((0 : I) : ℝ)) * (u + (a - Real.log (ρ x))),
      (Homeomorph.unitBall (x.2 : ℂ) : ℂ)) = _
    rw [h1, coe_unitBall_circle, T.apply_add i hu
      (norm_inv_sqrt_two_smul_lt (Circle.norm_coe x.2).le) (ha x), hf x, Real.exp_sub,
      Real.exp_log (hρ x), div_eq_mul_inv, mul_smul]
    rfl
  · refine Subtype.ext ?_
    rw [hg]
    simp [H]

end CylinderTubes

end Knot
