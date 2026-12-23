/-
The slant product of singular cochains with the fundamental chain of a simplex.
-/
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.ChainFactorization.EilenbergZilber.Combinatorics
import Canon.Lemmas.SingularCohomology.Reindex

/-!
# The slant product with a simplex

Let `c : E × Δ^p → Y` be a continuous map.  A singular cochain `φ` of `Y` of degree `p + q` gives
a cochain `slant c φ` of `E` of degree `q`: its value on a simplex `σ` is the sum of the values of
`φ`, with signs, on the simplices of the triangulation by shuffles of `σ × Δ^p`.  The boundary
formula for the sum over shuffles says how this commutes with the coboundary.

## Main definitions

* `FurtherNotions.WeightFiltration.slant`: the cochain `slant c φ`.

## Main results

* `FurtherNotions.WeightFiltration.slant_coboundary`: the slant product and the coboundary.
-/

open CategoryTheory Simplicial Opposite
open AlgebraicTopology SingularSimplex Finset
open ChainFactorization.EilenbergZilber

universe u v w

namespace FurtherNotions.WeightFiltration

noncomputable section

/-- The affine map of standard simplices that a map of the vertices induces. -/
def simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩

/-- The map of a composite is the composite of the maps. -/
theorem simplexMap_comp {l m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (g : Fin (l + 1) → Fin (m + 1)) : (simplexMap f).comp (simplexMap g) = simplexMap (f ∘ g) :=
  ContinuousMap.ext fun t => stdSimplex.map_comp_apply g f t

variable {E E' Y Y' : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace Y]
  [TopologicalSpace Y']

/-- The singular simplex `t ↦ c (σ (b t), a t)` of `Y`. -/
def prism {n p q : ℕ} (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y))
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋q⦌) (a : Fin (n + 1) → Fin (p + 1))
    (b : Fin (n + 1) → Fin (q + 1)) : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ :=
  ofMap (c.comp (((toMap σ).comp (simplexMap b)).prodMk (simplexMap a)))

/-- The points of the simplex `prism c σ a b`. -/
theorem toMap_prism {n p q : ℕ} (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y))
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋q⦌) (a : Fin (n + 1) → Fin (p + 1))
    (b : Fin (n + 1) → Fin (q + 1)) (t : stdSimplex ℝ (Fin (n + 1))) :
    toMap (prism c σ a b) t = c (toMap σ (simplexMap b t), simplexMap a t) := by
  rw [prism, toMap_ofMap]
  rfl

/-- The faces of the simplex `prism c σ a b`. -/
theorem δ_prism {n p q : ℕ} (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y))
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋q⦌) (a : Fin (n + 2) → Fin (p + 1))
    (b : Fin (n + 2) → Fin (q + 1)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of Y)).δ i (prism c σ a b) =
      prism c σ (a ∘ i.succAbove) (b ∘ i.succAbove) := by
  rw [prism, δ_ofMap, prism, ← simplexMap_comp, ← simplexMap_comp]
  rfl

/-- The simplex `prism c σ a b` for a simplex `σ` with reindexed vertices. -/
theorem prism_reindex {n p q q' : ℕ} (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y))
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋q⦌) (a : Fin (n + 1) → Fin (p + 1))
    (b : Fin (n + 1) → Fin (q' + 1)) (g : Fin (q' + 1) → Fin (q + 1)) :
    prism c (reindex g σ) a b = prism c σ a (g ∘ b) := by
  refine ext_toMap fun t => ?_
  rw [toMap_prism, toMap_prism, ← simplexMap_comp, reindex, toMap_ofMap]
  rfl

/-- The simplex `prism c σ a b` for the restriction of `c` along a map of simplices. -/
theorem prism_comp_simplexMap {n p p' q : ℕ} (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y))
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋q⦌) (a : Fin (n + 1) → Fin (p' + 1))
    (b : Fin (n + 1) → Fin (q + 1)) (g : Fin (p' + 1) → Fin (p + 1)) :
    prism (c.comp ((ContinuousMap.id E).prodMap (simplexMap g))) σ a b = prism c σ (g ∘ a) b := by
  refine ext_toMap fun t => ?_
  rw [toMap_prism, toMap_prism, ← simplexMap_comp]
  rfl

/-- The face maps of the vertices, as functions of natural numbers. -/
theorem succAbove_val {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (i.succAbove j).val = EZ.skp i.val j.val := by
  rw [Fin.succAbove, EZ.skp]
  split_ifs <;> simp_all [Fin.lt_def]

/-- A cut off function on the vertices of a face. -/
theorem clamp_comp_succAbove {n p : ℕ} (a : ℕ → ℕ) (i : Fin (n + 2)) :
    clamp (n + 1) p a ∘ i.succAbove = clamp n p fun x => a (EZ.skp i.val x) := by
  funext j
  apply Fin.ext
  rw [Function.comp_apply, clamp_val, succAbove_val, clamp_val]

/-- A cut off function into the vertices of a face. -/
theorem succAbove_comp_clamp {n p : ℕ} {a : ℕ → ℕ} (ha : ∀ x ≤ n, a x ≤ p) (i : Fin (p + 2)) :
    i.succAbove ∘ clamp n p a = clamp n (p + 1) fun x => EZ.skp i.val (a x) := by
  funext j
  apply Fin.ext
  have hj := ha j.val (Nat.lt_succ_iff.1 j.isLt)
  rw [Function.comp_apply, succAbove_val, clamp_val, clamp_val, min_eq_left hj, min_eq_left]
  rw [EZ.skp]
  split_ifs <;> omega

variable (R : Type w) [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- The **slant product** of cochains of `Y` with the simplex `Δ^p` along `c : E × Δ^p → Y`. -/
def slant (n p q : ℕ) (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y)) :
    singularCochain Y A n →ₗ[R] singularCochain E A q where
  toFun φ σ := ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
    φ (prism c σ (clamp n p (EZ.lv S)) (clamp n q fun x => x - EZ.lv S x))
  map_add' φ ψ := by
    funext σ
    simp [sum_add_distrib]
  map_smul' r φ := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun S _ => smul_comm _ _ _

/-- The value of the slant product on a simplex. -/
theorem slant_apply (n p q : ℕ) (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y))
    (φ : singularCochain Y A n) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋q⦌) :
    slant R n p q c φ σ = ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
      φ (prism c σ (clamp n p (EZ.lv S)) (clamp n q fun x => x - EZ.lv S x)) :=
  rfl

/-- The boundary formula before the faces are read as slant products. -/
theorem slant_coboundary_apply {n p q : ℕ} (hpq : p + q = n + 1)
    (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y)) (φ : singularCochain Y A n)
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋q⦌) :
    slant R (n + 1) p q c (singularCoboundary R Y A n φ) σ =
      (if p = 0 then 0 else ∑ j ∈ range (p + 1), (-1 : ℤ) ^ j •
        ∑ S ∈ (range n).powersetCard (p - 1), EZ.sgn (p - 1) S •
          φ (prism c σ (clamp n p fun y => EZ.skp j (EZ.lv S y))
            (clamp n q fun y => y - EZ.lv S y))) +
      (-1 : ℤ) ^ p • (if q = 0 then 0 else ∑ j ∈ range (q + 1), (-1 : ℤ) ^ j •
        ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
          φ (prism c σ (clamp n p (EZ.lv S))
            (clamp n q fun y => EZ.skp j (y - EZ.lv S y)))) := by
  have key := EZ.shuffle_boundary n
    (F := fun a b => φ (prism c σ (clamp n p a) (clamp n q b)))
    (fun f f' g g' hf hg => by rw [clamp_congr hf, clamp_congr hg]) hpq
  rw [← key, slant_apply, EZ.P, sum_product]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_range, singularCoboundary]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_sum, smul_smul, EZ.w, δ_prism,
    clamp_comp_succAbove]

/-- The restriction of `c : E × Δ^(p + 1) → Y` to a face of the simplex. -/
def faceMap {p : ℕ} (c : C(E × stdSimplex ℝ (Fin (p + 2)), Y)) (i : Fin (p + 2)) :
    C(E × stdSimplex ℝ (Fin (p + 1)), Y) :=
  c.comp ((ContinuousMap.id E).prodMap (simplexMap i.succAbove))

/-- The part of the boundary formula on the faces of the simplex. -/
theorem sum_slant_faceMap {n p q : ℕ} (c : C(E × stdSimplex ℝ (Fin (p + 2)), Y))
    (φ : singularCochain Y A n) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋q⦌) :
    ∑ j ∈ range (p + 2), (-1 : ℤ) ^ j • ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
        φ (prism c σ (clamp n (p + 1) fun y => EZ.skp j (EZ.lv S y))
          (clamp n q fun y => y - EZ.lv S y)) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • slant R n p q (faceMap c j) φ σ := by
  rw [sum_range]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [slant_apply]
  refine sum_congr rfl fun S hS => congrArg _ (congrArg φ ?_)
  rw [faceMap, prism_comp_simplexMap, succAbove_comp_clamp]
  intro x _
  exact (EZ.lv_le_card S x).trans (mem_powersetCard.1 hS).2.le

/-- The part of the boundary formula on the faces of the simplices of `E`. -/
theorem sum_slant_δ {n p q : ℕ} (hpq : p + q = n) (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y))
    (φ : singularCochain Y A n) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋q + 1⦌) :
    ∑ j ∈ range (q + 2), (-1 : ℤ) ^ j • ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
        φ (prism c σ (clamp n p (EZ.lv S)) (clamp n (q + 1) fun y => EZ.skp j (y - EZ.lv S y))) =
      singularCoboundary R E A q (slant R n p q c φ) σ := by
  rw [sum_range, singularCoboundary]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [slant_apply]
  refine sum_congr rfl fun S hS => congrArg _ (congrArg φ ?_)
  rw [δ_eq_reindex, prism_reindex, succAbove_comp_clamp]
  intro x hx
  have h1 := EZ.lv_compl S x hx
  have h2 := EZ.lv_le_card (range n \ S) x
  rw [card_sdiff_of_subset (mem_powersetCard.1 hS).1, card_range, (mem_powersetCard.1 hS).2] at h2
  omega

/-- **The slant product and the coboundary.** -/
theorem slant_coboundary {n p q : ℕ} (hpq : p + q + 1 = n)
    (c : C(E × stdSimplex ℝ (Fin (p + 2)), Y)) (φ : singularCochain Y A n) :
    slant R (n + 1) (p + 1) (q + 1) c (singularCoboundary R Y A n φ) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • slant R n p (q + 1) (faceMap c j) φ +
        (-1 : ℤ) ^ (p + 1) • singularCoboundary R E A q (slant R n (p + 1) q c φ) := by
  funext σ
  rw [slant_coboundary_apply R (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel,
    sum_slant_faceMap R c φ σ, sum_slant_δ R (by omega) c φ σ]
  simp

/-- The slant product with a point and the coboundary. -/
theorem slant_coboundary_zero_left {n : ℕ}
    (c : C(E × stdSimplex ℝ (Fin 1), Y)) (φ : singularCochain Y A n) :
    slant R (n + 1) 0 (n + 1) c (singularCoboundary R Y A n φ) =
      singularCoboundary R E A n (slant R n 0 n c φ) := by
  funext σ
  rw [slant_coboundary_apply R (by omega), if_pos rfl, if_neg (by omega),
    sum_slant_δ R (by omega) c φ σ]
  simp

/-- The slant product and the coboundary, in degree zero on `E`. -/
theorem slant_coboundary_zero_right {n : ℕ}
    (c : C(E × stdSimplex ℝ (Fin (n + 2)), Y)) (φ : singularCochain Y A n) :
    slant R (n + 1) (n + 1) 0 c (singularCoboundary R Y A n φ) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • slant R n n 0 (faceMap c j) φ := by
  funext σ
  rw [slant_coboundary_apply R (by omega), if_neg (by omega), if_pos rfl, Nat.add_sub_cancel,
    sum_slant_faceMap R c φ σ]
  simp

/-- The slant product of a cochain that is pulled back. -/
theorem slant_singularCochainMap (n p q : ℕ) (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y))
    (g : C(Y, Y')) (φ : singularCochain Y' A n) :
    slant R n p q c (singularCochainMap R A n g φ) = slant R n p q (g.comp c) φ :=
  rfl

/-- The slant product along a map that is composed with a map of `E`. -/
theorem slant_comp (n p q : ℕ) (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y)) (g : C(E', E))
    (φ : singularCochain Y A n) :
    slant R n p q (c.comp (g.prodMap (ContinuousMap.id _))) φ =
      singularCochainMap R A q g (slant R n p q c φ) :=
  rfl

/-- The slant product vanishes for cochains that vanish on the simplices in the image. -/
theorem slant_eq_zero (n p q : ℕ) (c : C(E × stdSimplex ℝ (Fin (p + 1)), Y))
    {φ : singularCochain Y A n} {B : Set Y} (hφ : φ ∈ relativeCochains R Y A B n)
    (hc : ∀ x, c x ∈ B) : slant R n p q c φ = 0 := by
  funext σ
  rw [slant_apply]
  refine sum_eq_zero fun S _ => ?_
  rw [mem_relativeCochains_iff_forall.1 hφ _ fun t => by rw [toMap_prism]; exact hc _, smul_zero]

end

end FurtherNotions.WeightFiltration
