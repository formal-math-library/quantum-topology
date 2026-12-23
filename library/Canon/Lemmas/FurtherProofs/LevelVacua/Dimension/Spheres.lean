/-
The dimensions of the spaces of spheres.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.UnitLabel

/-!
# The dimensions of the spaces of spheres

The spaces of a modular functor at spheres with labelled points are counted by products of fusion
matrices, whose entries are the dimensions for three points.

## Main definitions

* `LevelVacua.sphereRank V l`: the dimension for points with the labels `l`.
* `LevelVacua.fusionMatrix V a`: the fusion matrix of a label.

## Main results

* `LevelVacua.sphereRank_comp_perm`: the order of the labels does not matter.
* `LevelVacua.sphereRank_append`: two spheres glued at a point.
* `LevelVacua.sphereRank_eq_prod`: the dimension is an entry of the product of fusion matrices.
* `LevelVacua.commute_fusionMatrix`: fusion matrices commute.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- The dimension of the space of the standard sphere whose points carry the labels `l`. -/
def sphereRank {n : ℕ} (l : Fin n → Λ) : ℕ :=
  Module.finrank ℂ (V.obj (Labeled.mk (standardSphere n) (l ∘ (standardNumbering n).symm)))

/-- The fusion matrix of the label `a`: the entry at `x` and `z` is the dimension of the space of a
sphere with three points and the labels `a`, `x` and the dual of `z`. -/
def fusionMatrix (a : Λ) : Matrix Λ Λ ℕ :=
  fun x z => sphereRank V ![a, x, LabelSet.dual z]

variable {V} in
/-- The dimension of the space of a labelled standard sphere. -/
theorem finrank_standardSphere {n : ℕ} (l : (standardSphere n).points → Λ) :
    Module.finrank ℂ (V.obj (Labeled.mk (standardSphere n) l)) =
      sphereRank V fun j => l (standardNumbering n j) :=
  congrArg (fun l => Module.finrank ℂ (V.obj (Labeled.mk (standardSphere n) l)))
    (funext fun x => (congrArg l ((standardNumbering n).apply_symm_apply x)).symm)

/-- The order of the labels does not matter. -/
theorem sphereRank_comp_perm {n : ℕ} (l : Fin n → Λ) (σ : Equiv.Perm (Fin n)) :
    sphereRank V (l ∘ σ) = sphereRank V l := by
  obtain ⟨φ, hφ⟩ := exists_markedDiffeo_standardSphere (standardPoints n) (standardRay n)
    (σ.trans (standardNumbering n))
  let φ' : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n) := φ
  have h := LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    (V.map (pushHom φ' (l ∘ (standardNumbering n).symm) 0)).hom.hom (bijective_map V _))
  rw [finrank_standardSphere (pushLabel φ' _)] at h
  refine (congrArg (sphereRank V) (funext fun j => ?_)).trans h.symm
  exact (congrArg l ((standardNumbering n).symm_apply_apply (σ j))).symm.trans
    ((congrArg (pushLabel φ' (l ∘ (standardNumbering n).symm)) (Subtype.ext (hφ j))).symm.trans
      (pushLabel_apply φ' _ (standardNumbering n (σ j)))).symm

/-- The first two labels change places. -/
theorem sphereRank_swap {n : ℕ} (a b : Λ) (l : Fin n → Λ) :
    sphereRank V (Fin.cons a (Fin.cons b l) : Fin (n + 2) → Λ) =
      sphereRank V (Fin.cons b (Fin.cons a l) : Fin (n + 2) → Λ) := by
  rw [← sphereRank_comp_perm V (Fin.cons b (Fin.cons a l)) (Equiv.swap 0 1)]
  refine congrArg (sphereRank V) (funext fun j => ?_)
  rw [Function.comp_apply]
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) j
  · rw [Equiv.swap_apply_left]
    rfl
  · rw [show (0 : Fin (n + 1)).succ = 1 from rfl, Equiv.swap_apply_right]
    rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (show j.succ.succ ≠ 1 from fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))]
    rfl

/-- The number of points may be written in another way. -/
theorem sphereRank_comp_cast {m n : ℕ} (h : m = n) (l : Fin n → Λ) :
    sphereRank V (l ∘ Fin.cast h) = sphereRank V l := by
  subst h
  rfl

variable [Fintype Λ]

/-- **Glueing two spheres** at a point of each. -/
theorem sphereRank_append {m n : ℕ} (a : Fin m → Λ) (b : Fin n → Λ) :
    sphereRank V (Fin.append a b) = ∑ μ, sphereRank V (Fin.cons μ a : Fin (m + 1) → Λ) *
      sphereRank V (Fin.cons (LabelSet.dual μ) b : Fin (n + 1) → Λ) := by
  obtain ⟨c, hc⟩ := StandardSpheres.exists_isGlueingMap_pair (standardPoints (m + 1))
    (standardPoints (n + 1)) (standardRay (m + 1)) (standardRay (n + 1))
    (standardNumbering (m + 1) 0) (standardNumbering (n + 1) 0)
  obtain ⟨G, hG, hG'⟩ := StandardSpheres.exists_glueing_standardSphere_concat (m := m) (n := n) 0 0
    c hc
  set l : (standardSphere (m + n)).points → Λ := Fin.append a b ∘ (standardNumbering (m + n)).symm
    with hl
  have hln : ∀ j, l (standardNumbering (m + n) j) = Fin.append a b j := fun j =>
    congrArg (Fin.append a b) ((standardNumbering (m + n)).symm_apply_apply j)
  rw [sphereRank, ← hl, finrank_eq_sum_glueing G l]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hsum := (sumLabels_restrict (G.label l μ)).symm
  rw [LinearEquiv.finrank_eq (sumSplit V hsum), Module.finrank_tensorProduct,
    finrank_standardSphere, finrank_standardSphere]
  congr 2 <;> funext j <;> refine Fin.cases ?_ (fun s => ?_) j
  · exact G.label_left l μ
  · refine (G.label_collapse l μ (standardNumbering (m + n) (Fin.castAdd n s)) _ ?_).trans
      ((hln _).trans (Fin.append_left a b s))
    exact (hG s).trans (congrArg (fun k => Sum.inl (standardPoint (m + 1) k)) (zero_add s.succ))
  · exact G.label_right l μ
  · refine (G.label_collapse l μ (standardNumbering (m + n) (Fin.natAdd m s)) _ ?_).trans
      ((hln _).trans (Fin.append_right a b s))
    exact (hG' s).trans (congrArg (fun k => Sum.inr (standardPoint (n + 1) k)) (zero_add s.succ))

/-- A sphere is glued from a sphere with three points and one with a point less. -/
theorem sphereRank_cons_cons {n : ℕ} (a b : Λ) (l : Fin n → Λ) :
    sphereRank V (Fin.cons a (Fin.cons b l) : Fin (n + 2) → Λ) =
      ∑ μ, sphereRank V ![μ, a, b] *
        sphereRank V (Fin.cons (LabelSet.dual μ) l : Fin (n + 1) → Λ) := by
  refine Eq.trans ?_ (sphereRank_append V ![a, b] l)
  rw [← sphereRank_comp_cast V (Nat.add_comm 2 n)]
  refine congrArg (sphereRank V) (funext fun j => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    fin_cases i <;> rfl
  · rw [Fin.append_right, Function.comp_apply,
      show Fin.cast (Nat.add_comm 2 n) (Fin.natAdd 2 i) = i.succ.succ from
        Fin.ext (Nat.add_comm 2 i)]
    rfl

/-- Two points are joined to the others through a third label. -/
theorem sphereRank_cons_cons_eq_sum_fusionMatrix {n : ℕ} (a b : Λ) (l : Fin n → Λ) :
    sphereRank V (Fin.cons a (Fin.cons b l) : Fin (n + 2) → Λ) =
      ∑ μ, fusionMatrix V a b μ * sphereRank V (Fin.cons μ l : Fin (n + 1) → Λ) := by
  rw [sphereRank_cons_cons]
  refine Fintype.sum_equiv ⟨LabelSet.dual, LabelSet.dual, LabelSet.dual_dual,
    LabelSet.dual_dual⟩ _ _ fun μ => ?_
  show _ = sphereRank V ![a, b, LabelSet.dual (LabelSet.dual μ)] * _
  rw [LabelSet.dual_dual]
  refine congrArg (· * _) ((sphereRank_comp_perm V ![μ, a, b] (Equiv.addRight 1)).symm.trans
    (congrArg (sphereRank V) (funext fun j => ?_)))
  fin_cases j <;> rfl

variable [DecidableEq Λ]

omit [Fintype Λ] in
/-- The dimension for three points, one of which carries the unit. -/
theorem sphereRank_three_unit (l : Fin 3 → Λ) (i : Fin 3) (hi : l i = LabelSet.one) :
    sphereRank V l = if l (i + 1) = LabelSet.dual (l (i + 2)) then 1 else 0 := by
  have hl : ∀ j, (l ∘ (standardNumbering 3).symm) (standardNumbering 3 j) = l j := fun j =>
    congrArg l ((standardNumbering 3).symm_apply_apply j)
  have h := finrank_threeSphere_unit (V := V) (l ∘ (standardNumbering 3).symm) i ((hl i).trans hi)
  split_ifs with h1
  · exact h.1 ((hl _).trans (h1.trans (congrArg LabelSet.dual (hl _)).symm))
  · exact h.2 fun h2 => h1 ((hl _).symm.trans (h2.trans (congrArg LabelSet.dual (hl _))))

omit [Fintype Λ] in
/-- The fusion matrix of the unit. -/
theorem fusionMatrix_one : fusionMatrix V LabelSet.one = 1 := by
  ext x z
  refine (sphereRank_three_unit V ![LabelSet.one, x, LabelSet.dual z] 0 rfl).trans ?_
  show (if x = LabelSet.dual (LabelSet.dual z) then 1 else 0) = _
  rw [LabelSet.dual_dual, Matrix.one_apply]

omit [Fintype Λ] in
/-- The row of the unit in a fusion matrix. -/
theorem fusionMatrix_one_apply (a b : Λ) :
    fusionMatrix V a LabelSet.one b = if b = a then 1 else 0 := by
  refine (sphereRank_three_unit V ![a, LabelSet.one, LabelSet.dual b] 1 rfl).trans ?_
  show (if LabelSet.dual b = LabelSet.dual a then 1 else 0) = _
  exact if_congr (Function.LeftInverse.injective LabelSet.dual_dual).eq_iff rfl rfl

omit [Fintype Λ] in
/-- The column of the unit in a fusion matrix. -/
theorem fusionMatrix_apply_one (a b : Λ) :
    fusionMatrix V a b LabelSet.one = if b = LabelSet.dual a then 1 else 0 := by
  refine (sphereRank_three_unit V ![a, b, LabelSet.dual LabelSet.one] 2 LabelSet.dual_one).trans ?_
  show (if a = LabelSet.dual b then 1 else 0) = _
  exact if_congr ⟨fun h => by rw [h, LabelSet.dual_dual], fun h => by rw [h, LabelSet.dual_dual]⟩
    rfl rfl

omit [Fintype Λ] in
/-- The dimension for one point. -/
theorem sphereRank_one (l : Fin 1 → Λ) :
    sphereRank V l = if l 0 = LabelSet.one then 1 else 0 := by
  have hl : (l ∘ (standardNumbering 1).symm) (standardNumbering 1 0) = l 0 :=
    congrArg l ((standardNumbering 1).symm_apply_apply 0)
  have h := finrank_disc (V := V) (l ∘ (standardNumbering 1).symm)
  split_ifs with h1
  · exact h.1 (hl.trans h1)
  · exact h.2 fun h2 => h1 (hl.symm.trans h2)

/-- A point with the unit label does not count. -/
theorem sphereRank_cons_unit {n : ℕ} (l : Fin n → Λ) :
    sphereRank V (Fin.cons LabelSet.one l : Fin (n + 1) → Λ) = sphereRank V l := by
  have h := sphereRank_append V (Fin.elim0 : Fin 0 → Λ) l
  rw [Finset.sum_eq_single LabelSet.one] at h
  · rw [sphereRank_one, LabelSet.dual_one, Fin.cons_zero, if_pos rfl, one_mul] at h
    rw [← h, Fin.elim0_append, sphereRank_comp_cast]
  · intro μ _ hμ
    rw [sphereRank_one, Fin.cons_zero, if_neg hμ, zero_mul]
  · simp

/-- The column of the unit in a product of fusion matrices. -/
theorem prod_fusionMatrix_apply_one {n : ℕ} (l : Fin n → Λ) (x : Λ) :
    (List.ofFn fun j => fusionMatrix V (l j)).prod x LabelSet.one =
      sphereRank V (Fin.cons x l : Fin (n + 1) → Λ) := by
  induction n generalizing x with
  | zero =>
    rw [sphereRank_one, List.ofFn_zero, List.prod_nil, Matrix.one_apply, Fin.cons_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp only [ih (fun j => l j.succ)]
    rw [← sphereRank_cons_cons_eq_sum_fusionMatrix, sphereRank_swap]
    exact congrArg (fun l => sphereRank V (Fin.cons x l)) (Fin.cons_self_tail l)

/-- **The dimension of the space of a sphere** is an entry of the product of the fusion matrices of
its labels. -/
theorem sphereRank_eq_prod {n : ℕ} (l : Fin n → Λ) :
    sphereRank V l = (List.ofFn fun j => fusionMatrix V (l j)).prod LabelSet.one LabelSet.one := by
  rw [prod_fusionMatrix_apply_one, sphereRank_cons_unit]

omit [DecidableEq Λ] in
/-- **Fusion matrices commute.** -/
theorem commute_fusionMatrix (a b : Λ) : Commute (fusionMatrix V a) (fusionMatrix V b) := by
  have key : ∀ a b x z, (fusionMatrix V a * fusionMatrix V b) x z =
      sphereRank V ![a, x, b, LabelSet.dual z] := fun a b x z => by
    refine Eq.trans ?_ (sphereRank_cons_cons_eq_sum_fusionMatrix V a x ![b, LabelSet.dual z]).symm
    exact Finset.sum_congr rfl fun μ _ => congrArg (fusionMatrix V a x μ * ·)
      (sphereRank_swap V b μ ![LabelSet.dual z])
  ext x z
  rw [key, key, ← sphereRank_comp_perm V ![a, x, b, LabelSet.dual z] (Equiv.swap 0 2)]
  refine congrArg (sphereRank V) (funext fun j => ?_)
  fin_cases j <;> rfl

end LevelVacua
