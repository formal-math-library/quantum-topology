/-
The degrees of the diagrams of Cautis and Lauda.
-/
import Canon.KacMoody.Grading
import Canon.Lemmas.FoamCategories.CautisLauda.Presentation
import Canon.Lemmas.KacMoody.KhovanovLaudaGraded

/-!
# The degrees of the diagrams of Cautis and Lauda

* `FoamCat.CautisLauda.deg`: the degrees of the pieces.
* `FoamCat.CautisLauda.grading`: the grading of the 2-category of diagrams.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat.CautisLauda

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k]

/-- The degree of a piece, with `a_ij = h i (α j)` and `λ_i = h i lam` for the weight `lam` of the
region on its right: a dot has degree `2`, a crossing of colours `i` and `j` the degree `-a_ij`, the
cup and the cap between `1` and `F_i E_i` have degree `1 + λ_i`, and those between `1` and `E_i F_i`
the degree `1 - λ_i`. -/
def deg (α : I → X) (h : I → X →+ ℤ) : Piece I × X → ℤ
  | (.dotE _, _) => 2
  | (.dotF _, _) => 2
  | (.crossE i j, _) => -h i (α j)
  | (.crossF i j, _) => -h i (α j)
  | (.cupFE i, lam) => 1 + h i lam
  | (.cupEF i, lam) => 1 - h i lam
  | (.capFE i, lam) => 1 + h i lam
  | (.capEF i, lam) => 1 - h i lam

variable {α : I → X} {h : I → X →+ ℤ}

/-- A diagram with one piece has the degree of the piece. -/
theorem layer_mem_homogeneousPart (lam : X) (u : List (Letter I)) (p : Piece I)
    (v : List (Letter I)) :
    layer k α lam u p v ∈ PreCell.homogeneousPart k (deg α h)
      (deg α h (p, wordAct (act α) v lam)) :=
  ι_mem_homogeneousPart (u, (p, wordAct (act α) v lam), v)

variable (hα : IsSimplyLaced α h)

/-- The clockwise bubble with `m` dots. -/
theorem cw_mem_homogeneousPart (lam : X) (i : I) (m : ℕ) :
    cw k α lam i m ∈ PreCell.homogeneousPart k (deg α h) (2 * (1 - h i lam + m)) := by
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (layer_mem_homogeneousPart lam [] (.cupEF i) [])
    (pow_mem_homogeneousPart (layer_mem_homogeneousPart lam [] (.dotE i) [(-1, i)]) m))
    (layer_mem_homogeneousPart lam [] (.capEF i) [])) ?_
  simp only [deg, wordAct_nil]
  ring

/-- The counterclockwise bubble with `m` dots. -/
theorem ccw_mem_homogeneousPart (lam : X) (i : I) (m : ℕ) :
    ccw k α lam i m ∈ PreCell.homogeneousPart k (deg α h) (2 * (1 + h i lam + m)) := by
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (layer_mem_homogeneousPart lam [] (.cupFE i) [])
    (pow_mem_homogeneousPart (layer_mem_homogeneousPart lam [(-1, i)] (.dotE i) []) m))
    (layer_mem_homogeneousPart lam [] (.capFE i) [])) ?_
  simp only [deg, wordAct_nil]
  ring

/-- A clockwise bubble, real or fake, has the degree that its name says. -/
theorem cwDeg_mem_homogeneousPart (lam : X) (i : I) (n : ℕ) :
    cwDeg k α h lam i n ∈ PreCell.homogeneousPart k (deg α h) (2 * n) := by
  rw [cwDeg]
  split_ifs with h0
  · refine mem_homogeneousPart_of_eq (cw_mem_homogeneousPart lam i _) ?_
    rw [Int.toNat_of_nonneg h0]
    ring
  · rw [← KLGraded.invSeries_one_eq_inverseCoeff (k := k)]
    refine invSeries_mem_homogeneousPart _ _ (fun b hb => ?_) _ _
    refine mem_homogeneousPart_of_eq (ccw_mem_homogeneousPart lam i _) ?_
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-- A counterclockwise bubble, real or fake, has the degree that its name says. -/
theorem ccwDeg_mem_homogeneousPart (lam : X) (i : I) (n : ℕ) :
    ccwDeg k α h lam i n ∈ PreCell.homogeneousPart k (deg α h) (2 * n) := by
  rw [ccwDeg]
  split_ifs with h0
  · refine mem_homogeneousPart_of_eq (ccw_mem_homogeneousPart lam i _) ?_
    rw [Int.toNat_of_nonneg h0]
    ring
  · rw [← KLGraded.invSeries_one_eq_inverseCoeff (k := k)]
    refine invSeries_mem_homogeneousPart _ _ (fun b hb => ?_) _ _
    refine mem_homogeneousPart_of_eq (cw_mem_homogeneousPart lam i _) ?_
    rw [Int.toNat_of_nonneg (by omega)]
    ring

include hα in
/-- The sideways crossing from `E_i F_j` to `F_j E_i` has degree zero. -/
theorem crossEF_mem_homogeneousPart (lam : X) (i j : I) :
    crossEF k α lam i j ∈ PreCell.homogeneousPart k (deg α h) 0 := by
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (layer_mem_homogeneousPart lam [] (.cupFE j) [(1, i), (-1, j)])
    (layer_mem_homogeneousPart lam [(-1, j)] (.crossE j i) [(-1, j)]))
    (layer_mem_homogeneousPart lam [(-1, j), (1, i)] (.capEF j) [])) ?_
  simp only [deg, wordAct_cons, wordAct_nil, act_one, act_neg_one, map_add, map_sub, hα.two]
  ring

include hα in
/-- The sideways crossing from `F_j E_i` to `E_i F_j` has degree zero. -/
theorem crossFE_mem_homogeneousPart (lam : X) (i j : I) :
    crossFE k α lam i j ∈ PreCell.homogeneousPart k (deg α h) 0 := by
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (layer_mem_homogeneousPart lam [(-1, j), (1, i)] (.cupEF j) [])
    (layer_mem_homogeneousPart lam [(-1, j)] (.crossE i j) [(-1, j)]))
    (layer_mem_homogeneousPart lam [] (.capFE j) [(1, i), (-1, j)])) ?_
  simp only [deg, wordAct_cons, wordAct_nil, act_one, act_neg_one, map_add, map_sub, hα.two,
    hα.symm i j]
  ring

include hα in
/-- The relations are homogeneous. -/
theorem Rel.homogeneous {t : I → I → kˣ} {lam : X} {x y : List (Letter I)}
    {m n : PreCell k (Letter I) (Piece I × X)} (hρ : Rel k α h t lam x y m n) :
    ∃ d, m - n ∈ PreCell.homogeneousPart k (deg α h) d := by
  have L := fun u p v => layer_mem_homogeneousPart (k := k) (α := α) (h := h) lam u p v
  have hσ := fun i j => crossEF_mem_homogeneousPart (k := k) hα lam i j
  have hσ' := fun i j => crossFE_mem_homogeneousPart (k := k) hα lam i j
  have h2 := hα.two
  have hs := hα.symm
  have two {a b : PreCell k (Letter I) (Piece I × X)} {d e f : ℤ}
      (ha : a ∈ PreCell.homogeneousPart k (deg α h) d)
      (hb : b ∈ PreCell.homogeneousPart k (deg α h) e) (he : d + e = f) :
      a * b ∈ PreCell.homogeneousPart k (deg α h) f :=
    mem_homogeneousPart_of_eq (mul_mem_homogeneousPart ha hb) he
  have eq {a : PreCell k (Letter I) (Piece I × X)} {d e : ℤ}
      (ha : a ∈ PreCell.homogeneousPart k (deg α h) d) (he : d = e) :
      a ∈ PreCell.homogeneousPart k (deg α h) e := mem_homogeneousPart_of_eq ha he
  have smul {a : PreCell k (Letter I) (Piece I × X)} {d : ℤ} (r : kˣ)
      (ha : a ∈ PreCell.homogeneousPart k (deg α h) d) :
      r • a ∈ PreCell.homogeneousPart k (deg α h) d := Submodule.smul_mem _ (r : k) ha
  have h1 : (1 : PreCell k (Letter I) (Piece I × X)) ∈ PreCell.homogeneousPart k (deg α h) 0 :=
    one_mem_homogeneousPart
  have hr (i : I) : curlRight k α lam i ∈ PreCell.homogeneousPart k (deg α h) (-2 * h i lam) :=
    two (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (L _ _ _) (by simp [deg, h2]; ring)
  have hl (i : I) : curlLeft k α lam i ∈
      PreCell.homogeneousPart k (deg α h) (2 * h i (lam + α i)) :=
    two (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (L _ _ _) (by simp [deg, h2]; ring)
  cases hρ with
  | zigzagE i =>
    exact ⟨0, sub_mem (two (L _ _ _) (L _ _ _) (by simp [deg, h2]; ring)) h1⟩
  | zigzagF i =>
    exact ⟨0, sub_mem (two (L _ _ _) (L _ _ _) (by simp [deg, h2]; ring)) h1⟩
  | zagzigE i =>
    exact ⟨0, sub_mem (two (L _ _ _) (L _ _ _) (by simp [deg, h2]; ring)) h1⟩
  | zagzigF i =>
    exact ⟨0, sub_mem (two (L _ _ _) (L _ _ _) (by simp [deg, h2]; ring)) h1⟩
  | dotF_left i =>
    exact ⟨_, sub_mem (L _ _ _) (two (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (L _ _ _)
      (by simp [deg, h2]; ring))⟩
  | dotF_right i =>
    exact ⟨_, sub_mem (L _ _ _) (two (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (L _ _ _)
      (by simp [deg, h2]; ring))⟩
  | crossF_left i j =>
    exact ⟨_, sub_mem (L _ _ _) (smul _ (two (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (L _ _ _)) (L _ _ _))
      (L _ _ _) (by simp [deg, h2, hs j i]; ring)))⟩
  | crossF_right i j =>
    exact ⟨_, sub_mem (L _ _ _) (smul _ (two (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (L _ _ _)) (L _ _ _))
      (L _ _ _) (by simp [deg, h2, hs j i]; ring)))⟩
  | double_self i => exact ⟨_, sub_mem (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (zero_mem _)⟩
  | dot_cross_self i =>
    exact ⟨0, sub_mem (sub_mem (two (L _ _ _) (L _ _ _) (by simp [deg, h2]))
      (two (L _ _ _) (L _ _ _) (by simp [deg, h2]))) h1⟩
  | cross_dot_self i =>
    exact ⟨0, sub_mem (sub_mem (two (L _ _ _) (L _ _ _) (by simp [deg, h2]))
      (two (L _ _ _) (L _ _ _) (by simp [deg, h2]))) h1⟩
  | double_far i j hij ha =>
    exact ⟨0, sub_mem (two (L _ _ _) (L _ _ _) (by simp [deg, ha, ← hs i j]))
      (algebraMap_mem_homogeneousPart _)⟩
  | double_near i j hij ha =>
    exact ⟨2, sub_mem (two (L _ _ _) (L _ _ _)
        (by simp [deg, ← hs i j, (hα.eq_zero_or hij).resolve_left ha]))
      (add_mem (smul _ (eq (L _ _ _) rfl)) (smul _ (eq (L _ _ _) rfl)))⟩
  | dot_cross i j hij =>
    exact ⟨_, sub_mem (mul_mem_homogeneousPart (L _ _ _) (L _ _ _))
      (two (L _ _ _) (L _ _ _) (by simp [deg, add_comm]))⟩
  | cross_dot i j hij =>
    exact ⟨_, sub_mem (mul_mem_homogeneousPart (L _ _ _) (L _ _ _))
      (two (L _ _ _) (L _ _ _) (by simp [deg, add_comm]))⟩
  | braid i j l hij =>
    exact ⟨_, sub_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart (L _ _ _) (L _ _ _))
        (L _ _ _)) (two (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (L _ _ _)
          (by simp only [deg]; ring))⟩
  | braid_near i j hij =>
    have hne : i ≠ j := fun e => by subst e; rw [h2] at hij; omega
    have ha := (hα.eq_zero_or hne).resolve_left hij.ne
    exact ⟨0, sub_mem (sub_mem
      (two (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (L _ _ _)
        (by simp [deg, ← hs i j, h2, ha]))
      (two (mul_mem_homogeneousPart (L _ _ _) (L _ _ _)) (L _ _ _)
        (by simp [deg, ← hs i j, h2, ha])))
      (algebraMap_mem_homogeneousPart _)⟩
  | mixedEF i j hij =>
    exact ⟨0, sub_mem (two (hσ i j) (hσ' i j) (add_zero 0)) (algebraMap_mem_homogeneousPart _)⟩
  | mixedFE i j hij =>
    exact ⟨0, sub_mem (two (hσ' j i) (hσ j i) (add_zero 0)) (algebraMap_mem_homogeneousPart _)⟩
  | cw_neg i m hm => exact ⟨_, sub_mem (cw_mem_homogeneousPart lam i m) (zero_mem _)⟩
  | cw_zero i m hm =>
    exact ⟨0, sub_mem (eq (cw_mem_homogeneousPart lam i m) (by rw [hm]; ring)) h1⟩
  | ccw_neg i m hm => exact ⟨_, sub_mem (ccw_mem_homogeneousPart lam i m) (zero_mem _)⟩
  | ccw_zero i m hm =>
    exact ⟨0, sub_mem (eq (ccw_mem_homogeneousPart lam i m) (by rw [hm]; ring)) h1⟩
  | curl_right_pos i hi => exact ⟨_, sub_mem (hr i) (zero_mem _)⟩
  | curl_right_zero i hi =>
    exact ⟨0, sub_mem (eq (hr i) (by rw [hi, mul_zero])) (neg_mem h1)⟩
  | curl_left_neg i hi => exact ⟨_, sub_mem (hl i) (zero_mem _)⟩
  | curl_left_zero i hi =>
    exact ⟨0, sub_mem (eq (hl i) (by rw [hi, mul_zero])) h1⟩
  | idEF i =>
    refine ⟨0, sub_mem h1 (add_mem (neg_mem (two (hσ i i) (hσ' i i)
      (add_zero 0))) (Submodule.sum_mem _ fun f hf => Submodule.sum_mem _ fun g hg => ?_))⟩
    rw [KLGraded.mem_dotSplits] at hf
    rw [Finset.mem_antidiagonal] at hg
    refine two (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (pow_mem_homogeneousPart (L _ _ _) _) (L _ _ _)) (ccwDeg_mem_homogeneousPart lam i g.1))
      (L _ _ _)) (pow_mem_homogeneousPart (L _ _ _) _) ?_
    simp only [deg, wordAct_nil]
    rw [← hg] at hf
    push_cast at hf
    linear_combination 2 * hf
  | idFE i =>
    refine ⟨0, sub_mem h1 (add_mem (neg_mem (two (hσ' i i) (hσ i i)
      (add_zero 0))) (Submodule.sum_mem _ fun f hf => Submodule.sum_mem _ fun g hg => ?_))⟩
    rw [KLGraded.mem_dotSplits] at hf
    rw [Finset.mem_antidiagonal] at hg
    refine two (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (pow_mem_homogeneousPart (L _ _ _) _) (L _ _ _)) (cwDeg_mem_homogeneousPart lam i g.1))
      (L _ _ _)) (pow_mem_homogeneousPart (L _ _ _) _) ?_
    simp only [deg, wordAct_nil]
    rw [← hg] at hf
    push_cast at hf
    linear_combination 2 * hf

/-- The grading of the 2-category of diagrams by the degrees of the pieces. -/
@[instance_reducible]
def grading (t : I → I → kˣ) (hα : IsSimplyLaced α h) : Bicategory.Grading (Diagrams k α h t) :=
  PresentedBicategory.grading (deg α h) fun _ _ _ _ ⟨_, _, hr, e⟩ _ => e ▸ hr.homogeneous hα

end FoamCat.CautisLauda
