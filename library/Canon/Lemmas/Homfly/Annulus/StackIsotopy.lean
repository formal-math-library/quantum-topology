/-
Isotopies between stacks of framed links in the thickened annulus.
-/
import Canon.Homfly.AnnulusSkein
import Canon.Lemmas.Homfly.Annulus.Radial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Stacks of links in the annulus up to isotopy

Two links in the halves of the annulus are exchanged in three steps: their heights are squeezed
into `(0, 1)` and `(-1, 0)`, then the halves pass each other, then the heights are restored.
Nested stacks are compared by moving the distances linearly.

## Main results

* `Homfly.Annulus.mk_stack_comm`, `Homfly.Annulus.mk_stack_assoc`: exchanging and regrouping.
* `Homfly.Annulus.mk_stack_empty`: stacking with the empty link.
-/

noncomputable section

namespace Homfly.Annulus

open Set Function
open scoped ContDiff Real

/-- The path from the identity of the line to a diffeomorphism onto an interval of length one
centred at `c`. -/
def squeeze (c u t : ℝ) : ℝ :=
  (1 - u) * t + u * (Real.arctan t / π + c)

/-- The squeezing path is smooth in both variables. -/
theorem contDiff_squeeze (c : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => squeeze c q.1 q.2 :=
  ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul (((Real.contDiff_arctan.comp contDiff_snd).div_const _).add contDiff_const))

/-- Each map of the squeezing path has positive derivative. -/
theorem deriv_squeeze_pos (c : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < deriv (squeeze c u) t := by
  have h : HasDerivAt (squeeze c u) ((1 - u) * 1 + u * (1 / (1 + t ^ 2) / π)) t :=
    ((hasDerivAt_id' t).const_mul (1 - u)).add
      ((((Real.hasDerivAt_arctan t).div_const π).add_const c).const_mul u)
  rw [h.deriv]
  rcases lt_or_eq_of_le hu.2 with h1 | h1
  · have : 0 ≤ u * (1 / (1 + t ^ 2) / π) :=
      mul_nonneg hu.1 (by positivity)
    linarith
  · subst h1
    simp only [sub_self, zero_mul, zero_add, one_mul]
    positivity

/-- The squeezing path starts at the identity. -/
theorem squeeze_zero (c : ℝ) : squeeze c 0 = id := by
  funext t
  simp [squeeze]

/-- The squeezed lines centred at `± 1 / 2` are disjoint. -/
theorem squeeze_one_ne (s t : ℝ) : squeeze (1 / 2) 1 s ≠ squeeze (-1 / 2) 1 t := by
  have h1 := div_lt_div_of_pos_right (Real.neg_pi_div_two_lt_arctan s) Real.pi_pos
  have h2 := div_lt_div_of_pos_right (Real.arctan_lt_pi_div_two t) Real.pi_pos
  rw [neg_div, div_right_comm, div_self Real.pi_ne_zero] at h1
  rw [div_right_comm, div_self Real.pi_ne_zero] at h2
  simp only [squeeze, sub_self, zero_mul, zero_add, one_mul, ne_eq]
  intro h
  linarith

/-- The framed points of a stack are the images of those of the two links. -/
theorem points_stack (D₁ D₂ : ClosedLink region) :
    (stack D₁ D₂).1.points = pushPoints (radialMap (1 / 2) 1 id) '' D₁.1.points ∪
      pushPoints (radialMap (1 / 2) (1 / 2) id) '' D₂.1.points := by
  refine (isEmbeddingFamily_halves.points_pushUnion fun i => (![D₁, D₂] i).2).trans ?_
  ext q
  simp only [mem_iUnion, Fin.exists_fin_two, mem_union, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [outerHalf, innerHalf, image_pushPoints_radialHalf, image_pushPoints_radialHalf,
    show (2 : ℝ) / 2 = 1 by norm_num]

/-- Two radial maps with images in the annulus that are separated in the height, or that are those
onto the two halves in one of the two orders, form an embedding family. -/
theorem isEmbeddingFamily_pair {b₀ b₁ : ℝ} {g₀ g₁ : ℝ → ℝ} (hb₀ : b₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hb₁ : b₁ ∈ Icc (1 / 2 : ℝ) 1) (hg₀ : ContDiff ℝ ∞ g₀) (hg₁ : ContDiff ℝ ∞ g₁)
    (hg₀' : ∀ t, 0 < deriv g₀ t) (hg₁' : ∀ t, 0 < deriv g₁ t)
    (h : 1 / 2 ≤ b₀ - b₁ ∨ 1 / 2 ≤ b₁ - b₀ ∨ ∀ s t, g₀ s ≠ g₁ t) :
    IsEmbeddingFamily (fun _ => region) region fun i => radialMap (1 / 2) (![b₀, b₁] i) (![g₀, g₁] i) := by
  refine isEmbeddingFamily_radialMap (fun _ => by norm_num) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun i t => ?_) fun i j hij x hx y hy s t e => ?_
  all_goals fin_cases i
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at *
  any_goals linarith [hb₀.1, hb₀.2, hb₁.1, hb₁.2]
  any_goals assumption
  any_goals apply hg₀'
  any_goals apply hg₁'
  all_goals
    fin_cases j
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      ne_eq, not_true_eq_false] at *
    rcases h with h | h | h
    · linarith [hx.1, hx.2, hy.1, hy.2]
    · linarith [hx.1, hx.2, hy.1, hy.2]
    · first
        | exact h _ _
        | exact Ne.symm (h _ _)

/-- **Exchanging.**  The two stacks of two links are isotopic. -/
theorem mk_stack_comm (D₁ D₂ : ClosedLink region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) (stack D₁ D₂) =
      Quot.mk _ (stack D₂ D₁) := by
  let G : Fin 2 → ℝ → ℝ → ℝ := ![squeeze (1 / 2), squeeze (-1 / 2)]
  have hG : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => G i q.1 q.2 := fun i => by
    fin_cases i <;> exact contDiff_squeeze _
  have hG1 : ∀ (i : Fin 2) u, ContDiff ℝ ∞ (G i u) := fun i u =>
    (hG i).comp (contDiff_const.prodMk contDiff_id)
  have hfam : ∀ {b₀ b₁ v : ℝ}, b₀ ∈ Icc (1 / 2 : ℝ) 1 → b₁ ∈ Icc (1 / 2 : ℝ) 1 →
      v ∈ Icc (0 : ℝ) 1 → (1 / 2 ≤ b₀ - b₁ ∨ 1 / 2 ≤ b₁ - b₀ ∨ v = 1) →
      IsEmbeddingFamily (fun _ => region) region fun i => radialMap (1 / 2) (![b₀, b₁] i) (G i v) := by
    intro b₀ b₁ v h₀ h₁ hv h
    have e : (fun i => G i v) = ![squeeze (1 / 2) v, squeeze (-1 / 2) v] := by
      funext i
      fin_cases i <;> rfl
    simp only [show ∀ i, G i v = ![squeeze (1 / 2) v, squeeze (-1 / 2) v] i from congrFun e]
    refine isEmbeddingFamily_pair h₀ h₁ (hG1 0 v) (hG1 1 v) (deriv_squeeze_pos _ hv)
      (deriv_squeeze_pos _ hv) (h.imp_right (Or.imp_right ?_))
    rintro rfl
    exact squeeze_one_ne
  have m1 : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have m2 : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have u1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let D : Fin 2 → ClosedLink region := ![D₁, D₂]
  let P := (hfam m1 m2 u1 (Or.inr (Or.inr rfl))).push D
  let Q := (hfam m2 m1 u1 (Or.inr (Or.inr rfl))).push D
  have hP : P.1.points =
      ⋃ i, pushPoints (radialMap (1 / 2) (![1, 1 / 2] i) (G i 1)) '' (D i).1.points :=
    (hfam m1 m2 u1 (Or.inr (Or.inr rfl))).points_pushUnion fun i => (D i).2
  have hQ : Q.1.points =
      ⋃ i, pushPoints (radialMap (1 / 2) (![1 / 2, 1] i) (G i 1)) '' (D i).1.points :=
    (hfam m2 m1 u1 (Or.inr (Or.inr rfl))).points_pushUnion fun i => (D i).2
  have hs : ∀ i, G i 0 = id := fun i => by fin_cases i <;> exact squeeze_zero _
  calc Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) (stack D₁ D₂)
      = Quot.mk _ P := mk_eq_radialMap (a := fun _ _ => (1 / 2 : ℝ))
          (b := fun i _ => ![(1 : ℝ), 1 / 2] i) (g := G) (fun _ => contDiff_const)
          (fun _ => contDiff_const) hG
          (fun u hu => hfam m1 m2 hu (Or.inl (by norm_num))) D _ P (by
            simp only [hs]
            rw [points_stack]
            ext q
            simp [D, Fin.exists_fin_two]) hP
    _ = Quot.mk _ Q := mk_eq_radialMap (a := fun _ _ => (1 / 2 : ℝ))
          (b := fun i u => ![1 - u / 2, 1 / 2 + u / 2] i) (g := fun i _ => G i 1)
          (fun _ => contDiff_const) (fun i => by
            fin_cases i <;> simp <;> fun_prop)
          (fun i => (hG1 i 1).comp contDiff_snd)
          (fun u hu => hfam ⟨by linarith [hu.2], by linarith [hu.1]⟩
            ⟨by linarith [hu.1], by linarith [hu.2]⟩ u1 (Or.inr (Or.inr rfl))) D P Q
          (by
            refine hP.trans (iUnion_congr fun i => ?_)
            fin_cases i <;> norm_num)
          (by
            refine hQ.trans (iUnion_congr fun i => ?_)
            fin_cases i <;> norm_num)
    _ = Quot.mk _ (stack D₂ D₁) := (mk_eq_radialMap (a := fun _ _ => (1 / 2 : ℝ))
          (b := fun i _ => ![(1 / 2 : ℝ), 1] i) (g := G) (fun _ => contDiff_const)
          (fun _ => contDiff_const) hG
          (fun u hu => hfam m2 m1 hu (Or.inr (Or.inl (by norm_num)))) D _ Q (by
            simp only [hs]
            rw [points_stack, union_comm]
            ext q
            simp [D, Fin.exists_fin_two]) hQ).symm

/-- **Regrouping.**  The two nested stacks of three links are isotopic. -/
theorem mk_stack_assoc (D₁ D₂ D₃ : ClosedLink region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) (stack (stack D₁ D₂) D₃) =
      Quot.mk _ (stack D₁ (stack D₂ D₃)) := by
  let a : Fin 3 → ℝ → ℝ :=
    ![fun u => 1 / 4 + u / 4, fun _ => 1 / 4, fun u => 1 / 2 - u / 4]
  let b : Fin 3 → ℝ → ℝ :=
    ![fun u => 3 / 2 - u / 2, fun u => 5 / 4 - u / 4, fun u => 1 / 2 + u / 4]
  have ha : ∀ i, ContDiff ℝ ∞ (a i) := fun i => by fin_cases i <;> simp [a] <;> fun_prop
  have hb : ∀ i, ContDiff ℝ ∞ (b i) := fun i => by fin_cases i <;> simp [b] <;> fun_prop
  refine mk_eq_radialMap (a := a) (b := b) (g := fun _ _ => id) ha hb (fun _ => contDiff_snd)
    (fun u hu => ?_) ![D₁, D₂, D₃] _ _ ?_ ?_
  · obtain ⟨h0, h1⟩ := hu
    refine isEmbeddingFamily_radialMap (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun _ => contDiff_id) (fun _ t => by rw [deriv_id]; exact one_pos)
      fun i j hij x hx y hy s t e => ?_
    all_goals fin_cases i
    any_goals (solve | (simp [a, b] <;> linarith) | norm_num [a, b])
    all_goals
      fin_cases j
      all_goals simp [a, b] at hij e
      all_goals nlinarith [hx.1, hx.2, hy.1, hy.2, mul_nonneg h0 (sub_nonneg.2 hx.1.le),
        mul_nonneg h0 (sub_nonneg.2 hy.1.le), mul_nonneg h0 (sub_nonneg.2 hx.2.le),
        mul_nonneg h0 (sub_nonneg.2 hy.2.le), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx.1.le),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy.1.le),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx.2.le),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy.2.le)]
  · rw [points_stack, points_stack, image_union,
      image_pushPoints_radialMap_radialMap (by norm_num) (by norm_num) contDiff_id contDiff_id,
      image_pushPoints_radialMap_radialMap (by norm_num) (by norm_num) contDiff_id contDiff_id]
    ext q
    simp [a, b, Fin.exists_fin_succ, or_assoc]
    norm_num
  · rw [points_stack, points_stack, image_union,
      image_pushPoints_radialMap_radialMap (by norm_num) (by norm_num) contDiff_id contDiff_id,
      image_pushPoints_radialMap_radialMap (by norm_num) (by norm_num) contDiff_id contDiff_id]
    ext q
    simp [a, b, Fin.exists_fin_succ]
    norm_num

/-- **The empty link.**  Stacking with the empty link changes nothing up to isotopy. -/
theorem mk_stack_empty (D : ClosedLink region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅))
      (stack D (ClosedLink.empty region)) = Quot.mk _ D := by
  refine mk_eq_radialMap (a := fun _ u => 1 / 2 + u / 2) (b := fun _ u => 1 - u)
    (g := fun _ _ => id) (fun _ => by fun_prop) (fun _ => by fun_prop) (fun _ => contDiff_snd)
    (fun u hu => ?_) (fun _ : Fin 1 => D) _ _ ?_ ?_
  · exact isEmbeddingFamily_radialMap (fun _ => by linarith [hu.1]) (fun _ => by linarith [hu.2])
      (fun _ => by linarith) (fun _ => contDiff_id) (fun _ t => by rw [deriv_id]; exact one_pos)
      fun i j hij => (hij (Subsingleton.elim i j)).elim
  · rw [points_stack]
    simp [ClosedLink.empty, FramedCurves.points, iUnion_const]
  · have he : EqOn (radialMap (1 / 2 + 1 / 2) (1 - 1) id) id (thickening region) := fun p hp => by
      have := (mem_thickening_region_axisDist.1 hp).1
      ext l
      fin_cases l <;> norm_num [radialMap]; rfl
    rw [iUnion_const, image_congr fun q hq => pushPoints_congr (isOpen_thickening _) he
      (IsEmbeddingFamily.fst_mem_thickening D.2 hq), pushPoints_id, image_id]

end Homfly.Annulus
